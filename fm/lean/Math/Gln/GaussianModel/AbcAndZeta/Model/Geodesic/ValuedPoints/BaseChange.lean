import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.Compactness
import Gln.ForMathlib.AsymptoticSpectrum.Tensor.RealPowers

open Finset Filter Real

namespace Tensor

open Classes

variable {O P V W A Ω : Type} [NormedDomain O] {v : ValuedPoint O} [Fintype A] [Fintype Ω]
  {κ : Partitions V Ω} {μ : Ω → O} {g : V → W} {τ : Partitions W A}

namespace ValuedPoint

variable (v)

omit [Fintype A] in
theorem images_comp : images κ (v.hom ∘ μ) g τ = (v.hom ∘ ·) '' images κ μ g τ := by
  simp [Tensor.images, Set.image_image, Function.comp_def, fibreSum]

theorem isSimulatedBy_comp {S T : WeightedSamples O V} (h : S ≤ T) :
    IsSimulatedBy S.partitions (v.hom ∘ S.weight) T.partitions (v.hom ∘ T.weight) :=
  fun _ _ g τ => by grw [images_comp, images_comp, h g τ]

noncomputable def baseChange : Classes O V →+ Classes v.Ω V where
  toFun := Quotient.map (fun T => ⟨T.partitions, v.hom ∘ T.weight⟩)
    fun _ _ => .imp v.isSimulatedBy_comp v.isSimulatedBy_comp
  map_zero' := classOf_congr (.refl _) (by simp) (by simp)
  map_add' := Quotient.ind₂ fun _ _ => classOf_congr (.refl _) (by simp) (by simp)

theorem baseChange_classOf [κ.HasFiniteSupport] :
    v.baseChange (classOf κ μ) = classOf κ (v.hom ∘ μ) := rfl

omit [Fintype A] in
theorem images_baseChange (a : Classes O V) :
    (v.baseChange a).images g τ = (v.hom ∘ ·) '' a.images g τ :=
  Quotient.inductionOn a fun _ => v.images_comp

@[simp] theorem baseChange_push (h : V → P) (a : Classes O V) :
    v.baseChange (.push h a) = .push h (v.baseChange a) :=
  Quotient.inductionOn a fun _ => rfl

@[simp] theorem baseChange_ghz [Finite P] : v.baseChange (V := P) (greenbergerHorneZeilinger A) = greenbergerHorneZeilinger A := by
  cases isEmpty_or_nonempty P <;> simp [ghz_eq_classOf, baseChange_classOf, Function.comp_def, Pi.one_def]

theorem abv_hom_le (z : O) : abv v.Ω (v.hom z) ≤ abv O z := by
  obtain rfl | hz := eq_or_ne z 0
  · simp
  · exact abv_eq_one hz ▸ v.mem_integers z

noncomputable abbrev boundBaseChange :
    Classes O V × ℝ →+ Classes v.Ω V × ℝ := v.baseChange.prodMap (.id ℝ)

variable {v} {p : Classes O V × ℝ} {B : Set (Classes O V × ℝ)}

theorem exists_abv_lt_of_imagesInHull {c e : ℝ} {S}
    (h : ImagesInHull c e (v.boundBaseChange p) (v.boundBaseChange '' B))
    (hS : S ∈ p.1.images g τ) :
    ∃ (J : Type) (_ : Fintype J) (q : J → Classes O V × ℝ) (R : J → A → O),
      Fintype.card J ≤ exp e ∧ (∀ j, q j ∈ B) ∧ (∀ j, R j ∈ (q j).1.images g τ) ∧
        ∀ φ x, (∀ j, (q j).2 ≤ x → φ ⬝ᵥ R j = 0) →
          abv v.Ω (v.hom (φ ⬝ᵥ S)) < exp (p.2 + e - x) := by
  obtain ⟨J, _, q', D, few, mem, image, bound⟩ :=
    h g τ (v.hom ∘ S) ((v.images_baseChange _).ge ⟨S, hS, rfl⟩)
  choose q mem eq using mem
  obtain rfl := funext eq
  choose R descended eq using fun j => (v.images_baseChange _).le (image j)
  refine ⟨J, _, q, R, few, mem, descended, fun φ x kills => ?_⟩
  have form : LogMassLE (v.hom ∘ φ) c := by simp [LogMassLE, v.height_eq, exp_nonneg]
  have term (j) : abv v.Ω (v.hom ∘ φ ⬝ᵥ D j) < exp ((q j).2 - x) := by
    grw [← eq, ← v.hom.map_dotProduct, abv_hom_le, abv_lt_exp, sub_pos]
    exact (le_or_gt ..).imp_left (kills j)
  simpa only [v.hom.map_dotProduct] using! bound _ form (-x) term

variable (v p B) in
def IsApproximated : Prop := v.boundBaseChange p ≼ v.boundBaseChange '' B

theorem IsApproximated.of_mem (h : p ∈ B) : v.IsApproximated p B := rel_of_mem ⟨_, h, rfl⟩

open scoped Pointwise in
theorem IsApproximated.add {p' B' C} (h : v.IsApproximated p B) (h' : v.IsApproximated p' B')
    (subset : B + B' ⊆ C) : v.IsApproximated (p + p') C := by
  have sum := Tensor.IsApproximated.add h h'
  rw [← map_add, ← Set.image_add] at sum
  exact sum.trans fun _ mem => rel_of_mem (Set.image_mono subset mem)

theorem IsApproximated.exists_finite (h : v.IsApproximated p B) :
    ∃ Z ⊆ B, Z.Finite ∧ ∀ C ⊇ Z, v.IsApproximated p C := by
  obtain ⟨Z, subset, finite, forced⟩ := Set.exists_subset_image_finite_and.1 h
  exact ⟨Z, subset, finite, fun C hC => ⟨_, Set.image_mono hC, finite.image _, forced⟩⟩

theorem IsApproximated.push {ρ : V → P} {C} (h : v.IsApproximated p B)
    (maps : ∀ q ∈ B, (.push ρ q.1, q.2) ∈ C) : v.IsApproximated (.push ρ p.1, p.2) C := by
  have lifted (q) (hq : q ∈ B) : (.push ρ (v.baseChange q.1), q.2) ∈ v.boundBaseChange '' C :=
    ⟨_, maps q hq, by simp⟩
  simpa [IsApproximated] using rel_push h (Set.forall_mem_image.2 lifted)

end ValuedPoint

end Tensor
