import Gln.GaussianModel.AllRanks.Complexes.NullityRules

namespace Grand.GradedComplexes
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r r' : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R]

theorem good_congr {𝔸' : Axes 𝒜 r'} (h : 𝔸.NoZero (.range 𝔸'.x)) (k : 𝔸'.NoZero (.range 𝔸.x)) {M : GrMod 𝒜 (ModuleCat.{0} R)} {a} : 𝔸'.Good M a ↔ 𝔸.Good M a :=
  let f : AxesMap 𝔸' 𝔸 := ⟨.id G, .id B, fun _ _ => id, 𝔸'.central, h⟩
  have e : M ≅ (f.res R).obj M := Hom.isoMk' (fun _ => .refl _) fun _ _ _ m => (M.restrict_act _ _ f.mem m).symm
  .trans ⟨(·.of_iso (Functor.mapIso _ e)), (·.of_iso (Functor.mapIso _ e.symm))⟩ (AxesMap.Affine.good_iff (f := f) k)

theorem abs_chi_le [BigLength R] {E : 𝔸.Large R} (f : isFin _ E) (a) : .ofReal |E.chi a| ≤ ∑' j, E.hl a j := by
  obtain ⟨n, h⟩ := exists_degrees f a
  grw [chi, finsum_eq_sum_of_support_subset (s := .Icc (-n : ℤ) n) _ (Function.support_subset_iff'.2 fun j l => by
    simp [h j (not_le.1 (mt (Finset.mem_Icc.2 ∘ abs_le.1) l))]), Finset.abs_sum_le_sum_abs, ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  exact (Finset.sum_le_sum fun j _ => by simp [cohomologyLength_ne_top₂ f]).trans (ENNReal.sum_le_tsum _)

variable (𝔸)

theorem exists_shifts_le (c : AddMonoidAlgebra ℝ G) (g : G) (b : G → ℕ) :
    ∃ C ≥ 0, ∀ (f : G → ℝ) (w : ℝ), (∀ a, |f a| ≤ b a * w) → |Hilbert.shifts G c f g| ≤ C * w := by
  induction c using AddMonoidAlgebra.induction_on with
  | of a => exact ⟨b (g + a), by simp, fun f w h => by simpa using h (g + a)⟩
  | add _ _ a b =>
    obtain ⟨⟨C, _, a⟩, D, _, b⟩ := And.intro a b
    exact ⟨C + D, by positivity, fun f w h => by grw [map_add, add_mul, ← a f w h, ← b f w h]; exact abs_add_le ..⟩
  | smul c _ a =>
    obtain ⟨C, _, a⟩ := a
    exact ⟨|c| * C, by positivity, fun f w h => by grw [mul_assoc, ← a f w h]; simp⟩

variable {𝔸} in
theorem abs_le_norm [BigLength R] {E : 𝔸.Mod R} {x : ℝ} {C : ℕ} (h : .ofReal |x| ≤ C * esize E.obj) : |x| ≤ C * ‖E‖ := by
  simpa [FinPart.norm_def] using ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) E.property.ne) h

theorem exists_abs_le [FineAxes 𝔸] (ζ : MvPolynomial G ℝ) (g : G) :
    ∃ C ≥ 0, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Mod R), |(ζ • hilbert E) g| ≤ C * ‖E‖ := by
  obtain ⟨J, u, l⟩ := exists_unipotent 𝔸
  obtain ⟨c, e⟩ := Ideal.Quotient.mk_surjective (logMap J ζ)
  choose b k using 𝔸.exists_tsum_cohomologyLength_le
  refine (exists_shifts_le c g b).imp fun C => .imp_right fun h R _ _ E => ?_
  rw [PolyFun.smul_eq u (l R _ E.property) e]
  exact h _ _ fun a => abs_le_norm ((abs_chi_le E.property a).trans (k a R _))

end Grand.GradedComplexes
