import Gln.AnabelianGeometry.TeichmullerForms.Theta.TheoremOfTheCube.Main
import Gln.AnabelianGeometry.TeichmullerForms.Theta.ZhangInequality.Approximation
import Gln.AnabelianGeometry.TeichmullerForms.Theta.ZhangInequality.Lagrangian
import Gln.AnabelianGeometry.TeichmullerForms.Theta.ZhangInequality.Neron
import Gln.AnabelianGeometry.TeichmullerForms.Theta.ZhangInequality.Transcendence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
open Filter MeasureTheory Module Nil Theta.Cube Topology

variable {p : ℕ} [Fact p.Prime] {U : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U] [FiniteDimensional ℚ_[p] U]
  {Λ : Embedding → Submodule ℚ (Dual ℚ_[p] U)} {ω : Embedding → Curvature p U} {P : U → Qbar}
  {L : IntermediateField Qbar (MomentField p U)} {t : ℕ} {ε : ℕ → ℚ_[p]}

omit [FiniteDimensional ℚ_[p] U] in
theorem periodic_slices {f : U × U → Qbar} (hf : IsFraction p f) : ∀ᶠ a in 𝓝 0, ∀ y x, f (y, x + a) = f (y, x) :=
  ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hf.periodic).mono fun _ h y x => by simpa using h (y, x)

theorem countable_range_of_periodic {U Y : Type} [NormedAddCommGroup U] [TopologicalSpace.SeparableSpace U]
    {f : U → Y} (h : ∀ᶠ a in 𝓝 0, Function.Periodic f a) : (Set.range f).Countable := by
  let _ : UniformSpace Y := ⊥
  exact TopologicalSpace.separableSpace_iff_countable.1 (Set.rangeFactorization_surjective.denseRange.separableSpace
    (uniformContinuous_of_periodic h).continuous.rangeFactorization)

variable (hP : HasCurvature Λ ω P) (h0 : ∀ᶠ y in conull U, P y ≠ 0) (hPL : ∀ a, (fun y => P (y + a) / P y) ∈ functions L)
include hP h0 hPL

theorem exists_systems : ∃ (S : U → Set (U → Qbar)) (C : ℝ), (∀ᶠ a in 𝓝 0, Function.Periodic S a) ∧
    (∀ x, (S x).Countable) ∧ (∀ x, S x ⊆ functions L) ∧
    (∀ᶠ x in conull U, ∀ R ⊆ S x, R.Finite → ∀ᶠ y in conull U, HeightLE (insert 1 ((· y) '' R)) C) ∧
    ∀ᵐ σ, ∀ n, Tendsto n atTop (bohr (Λ σ)) → ∀ z : ℕ → U → Qbar, ∀ η > 0,
      ∀ᶠ q in inDensity U atTop, Approx σ (S q.2) (z q.1) (character (contract (n q.1).2 (ω σ))) η := by
  have := FiniteDimensional.proper ℚ_[p] U
  have hPL (a b) : (fun y => P (y + a) / P (y + b)) ∈ functions L :=
    mem_functions_congr (div_mem_functions (hPL a) (hPL b)) ((hP.1.translate a).div (hP.1.translate b))
      (h0.mono fun _ h => (div_div_div_cancel_right₀ h ..).symm)
  have hA : ∀ f ∈ functions L ⊓ flat Λ, IsFraction p f := fun _ h => h.1.1
  obtain ⟨n, hn, hn0, d, hd, hd0, C, Z, hZ, hC⟩ := exists_hasBoundedSlices hA hP h0 fun a b c =>
    ⟨mem_of_eq (A := functions L) (mul_mem (mul_mem (hPL (c + a + b) (c + a)) (hPL c (c + b)))
      (const_mem _ (P a * P b / P (a + b)))) fun x => by simp only [cube, Pi.mul_apply, add_assoc]; ring,
      (hP.cube₁ a b).translate c⟩
  have hf := isFraction_of_mem_tensor hA hA n hn
  let s (z : U × U) := d z.2 * (P (z.1 + z.2) * n z)
  have hs : IsFraction p s := (hd.comp (.snd _ U U)).mul ((hP.1.comp (.coprod .id .id)).mul hf)
  have hs0 := slices_ne hs (by
    simp [s, hn0, tendsto_snd_conull.eventually hd0, tendsto_sum_conull.eventually h0])
  obtain ⟨ι, _, α, β, hα, hβ, e⟩ := hn
  let q (i) (z : U × U) := α i z.1 * β i z.2 / n z
  have hq (i) : IsFraction p (q i) := (((hA _ (hα i)).comp (.fst _ U U)).mul ((hA _ (hβ i)).comp (.snd _ U U))).div hf
  choose H hH using fun i => (hq i).exists_height_le
  refine ⟨fun x => (fun x' y => s (y, x') / s (y, x)) '' Z ∪ Set.range fun i y => q i (y, x), C + ∑ i, H i,
    ?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · filter_upwards [periodic_slices hs, eventually_all.2 fun i => periodic_slices (hq i)] with a hs hq x
    simp only [hs, hq]
  · exact ((countable_range_of_periodic ((periodic_slices hs).mono fun a h x => by simp only [h])).mono
      (Set.image_subset_range _ Z)).union (Set.countable_range _)
  · have h₁ (x i) : (fun y => α i y * β i x) ∈ functions L := fun_mul_mem (hα i).1 (const_mem ..)
    have h₂ (x) : (fun y => n (y, x)) ∈ functions L := e ▸ fun_sum_mem (h₁ x)
    rintro _ (⟨x', -, rfl⟩ | ⟨i, rfl⟩)
    · simp only [s, mul_div_mul_comm]
      exact fun_mul_mem (const_mem ..) (fun_mul_mem (hPL ..) (div_mem_functions (h₂ _) (h₂ _)))
    · exact div_mem_functions (h₁ x i) (h₂ x)
  · filter_upwards [hZ, hs0] with x hx hs0 R hRS hR
    obtain ⟨X, hXZ, hX, h⟩ := (hR.inter_of_left ((fun x' y => s (y, x') / s (y, x)) '' Z)).exists_subset_finite_image_eq
      Set.inter_subset_right
    filter_upwards [hC _ (Set.insert_subset hx hXZ) (hX.insert x), hs0] with y hC hy
    have h1 : 1 ∈ (· / s (y, x)) '' ((fun x => s (y, x)) '' insert x X) := ⟨_, ⟨x, .inl rfl, rfl⟩, div_self hy⟩
    refine ((hC.div hy).union_range h1 fun i => hH i (y, x)).subset
      (Set.insert_subset (.inl h1) (Set.image_subset_iff.2 fun r hr => ?_))
    obtain h' | ⟨i, rfl⟩ := hRS hr
    · obtain ⟨x', hx', rfl⟩ := h.ge ⟨hr, h'⟩
      exact .inl ⟨_, ⟨x', .inr hx', rfl⟩, rfl⟩
    · exact .inr ⟨i, rfl⟩
  · subst e
    filter_upwards [ae_isAlmostFixed hP, eventually_all.2 fun i => ae_isAlmostFixed (hβ i).2, hd.ae_boundedInDensity,
      hd.inv.ae_boundedInDensity] with σ hP hβ hd hd' n hn z η hη
    exact eventually_approx_character (α := α)
      (S := fun x => (fun x' y => s (y, x') / s (y, x)) '' Z ∪ Set.range fun i y => q i (y, x)) z (hP n hn)
      (hβ · n hn) hd hd' hs0 (eventually_of_mem hZ fun x' h x => .inl ⟨x', h, rfl⟩) (fun x i => .inr ⟨i, rfl⟩) hη

variable (hL : Algebra.trdeg Qbar L ≤ t) (hε : ∀ j, ε j ≠ 0) (hω : ∀ᵐ σ, Shrinks ε (Λ σ) (ω σ))
include hL hε hω

theorem eventually_isAlgebraic {ζ : U → Qbar} (hζ : HasCurvature Λ 0 ζ) :
    ∀ᶠ j in atTop, ∀ Z, IsGerm Z (fun y => ζ (ε j • y)) → IsAlgebraic L (Z : MomentField p U) := by
  have := FiniteDimensional.proper ℚ_[p] U
  obtain ⟨S, C, hper, hS, hSL, hC, h⟩ := exists_systems hP h0 hPL
  obtain ⟨H, hH⟩ := hζ.1.exists_height_le
  obtain ⟨η, hη, zhang⟩ := exists_isAlgebraic_of_approx hL (C + H)
  let φ (j) := LinearEquiv.smulOfNeZero ℚ_[p] U (ε j) (hε j)
  let Q (j σ x) := Approx σ (S x) (ζ ∘ φ j) (σ.hom ∘ ζ ∘ φ j) η
  have key : ∀ᵐ σ, ∀ᶠ q in inDensity U atTop, Q q.1 σ q.2 := by
    filter_upwards [h, hω, ae_exists_trigonometric hζ] with σ h hω hg
    obtain ⟨g, hg, hζ⟩ := hg _ (half_pos hη)
    refine (eventually_approx_of_mem_span (σ := σ) (S := fun q : ℕ × U => S q.2) (z := fun q => ζ ∘ φ q.1)
      (φ := fun q => φ q.1) ?_ hg (half_pos hη)).mono fun q hq =>
        ((hζ.comp (φ q.1).toAddMonoidHom (φ q.1).surjective).add hq).mono (fun _ => sub_add_cancel ..) (by simp)
    rintro _ ⟨ξ, hξ, rfl⟩ η hη
    obtain ⟨n, hn, e⟩ := hω ξ hξ
    exact (h n hn (ζ ∘ φ ·) η hη).mono fun q hq => hq.mono (by simp [e, character, φ]) le_rfl
  filter_upwards [eventually_lt_measure (t := 1 / 2) (l := atTop) (P := fun σ j => Mostly (Q j σ) (1 / 2))
    (lt_of_lt_of_eq (by norm_num) (measureReal_congr (eventuallyEqSet_univ.2 key)).symm)
    fun σ h => eventually_inDensity.1 h _ one_half_pos] with j hj Z hZ
  obtain ⟨x, hx, hC⟩ := ((frequently_lt_measure (P := Q j) hj (hper.mono fun a h σ x => by simp [Q, h x])
    fun _ h => h).and_eventually hC).exists
  rw [hZ.unique ⟨MomentField.coe_mk ⟨_, hζ.1.comp (φ j).toLinearMap⟩⟩]
  exact zhang (S x) _ (lt_of_eq_of_lt (by norm_num) hx) (hS x) (hSL x)
    fun R h₁ h₂ => (hC R h₁ h₂).mono fun y h => h.insert (.inl rfl) (hH _)

theorem trdeg_le {E : IntermediateField Qbar (MomentField p U)} [FinTrdeg Qbar E] (hE : E ≤ flatField Λ) :
    Algebra.trdeg Qbar E ≤ Algebra.trdeg Qbar L := by
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis Qbar E
  obtain ⟨j, hj⟩ := (eventually_all.2 fun ζ : s => eventually_isAlgebraic hP h0 hPL hL hε hω (hE ζ.1.2)).exists
  let φ := LinearEquiv.smulOfNeZero ℚ_[p] U (ε j) (hε j)
  exact hs.cardinalMk_eq_trdeg.ge.trans <| card_le_trdeg
    (hs.1.map' ((MomentField.pullback φ.toLinearMap φ.surjective 0).comp E.val).injective)
    fun ζ => hj ζ _ (.congr ⟨MomentField.coe_pullback φ.toLinearMap φ.surjective 0 _⟩ (by simp [φ]))

end MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
