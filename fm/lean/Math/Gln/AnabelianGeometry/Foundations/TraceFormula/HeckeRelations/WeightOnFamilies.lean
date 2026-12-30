import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.WeightedCosetSum
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.WeightedSumLemmas
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.Part01
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.ScalarMatrices
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open Cv.WhittakerUnfolding B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {V : P ka K} {j : ℤ} {N : B.HDiv ka K}

theorem isC0_map {φ : Fam ka K k → Om} (h : IsCuspFormWithoutCentralCharacter N φ) (l : Om →+ Om) : IsCuspFormWithoutCentralCharacter N fun g => l (φ g) := by
  refine ⟨h.1, fun g a γ => congrArg l (h.2.1 g a γ), fun g x a b => congrArg l (h.2.2.1 g x a b), fun j a b g c => ?_⟩
  obtain ⟨D₀, e⟩ := h.2.2.2 j a b g c
  exact ⟨D₀, fun D a R b nu c => by rw [← map_sum, e D a R b nu c, map_zero]⟩

theorem exists_isC0_central_invariant_extension (h1 : ∀ g : Fam ka K k, IsAdelicFamily g → ∃! d, IsDeg g d) (h2 : ∀ γ, IsDeg (cst γ : Fam ka K k) 0) {t : Kˣ} (ht : B.IsUnif V (t : K))
    (he : (k : ℤ) * V.deg ≠ 0) {χ : Fam ka K k → Om} (h : IsCuspFormWithoutCentralCharacter N χ) (d : ℤ) : ∃ χ' : Fam ka K k → Om, IsCuspFormWithoutCentralCharacter N χ' ∧ (∀ g, IsAdelicFamily g → χ' (CentralElementAtPlace V t 1 * g) = χ' g) ∧
      ∀ g, IsAdelicFamily g → IsDeg g d → χ' g = χ g := by
  have e1 : ∀ (g : Fam ka K k) d, IsAdelicFamily g → IsDeg g d → dg g = d := fun g d a b => (h1 g a).unique (epsilon_spec ⟨d, b⟩) b
  have e2 : ∀ x g : Fam ka K k, IsDeg x 0 → dg (x * g) = dg g := fun x g b => congrArg epsilon (funext fun d => propext
    ⟨fun c => by simpa using deg_mul (deg_inv b) c, fun c => by simpa using deg_mul b c⟩)
  have e3 : ∀ (m) (x g : Fam ka K k), CentralElementAtPlace V t m * (x * g) = x * (CentralElementAtPlace V t m * g) := fun m x g => by
    rw [← mul_assoc, centralElementAtPlace_mul_comm, mul_assoc]
  have e4 : ∀ (m) (g : Fam ka K k), IsAdelicFamily g → IsAdelicFamily (CentralElementAtPlace V t m * g) := fun m g => ad_mul (isAdelicFamily_centralElementAtPlace _ _ _)
  refine ⟨fun g => χ (CentralElementAtPlace V t (-((dg g - d) / (k * V.deg))) * g), ⟨h.1, fun g a γ => ?_, fun g x a b => ?_, fun j a b g c => ?_⟩, fun g a => ?_, fun g a b => ?_⟩
  · simp only [e2 _ _ (h2 γ), e3]
    exact h.2.1 _ (e4 _ _ a) γ
  · simp only [dg, isDeg_mul_of_mem_Kx g fun V => (b V).1, ← mul_assoc]
    exact h.2.2.1 _ x (e4 _ _ a) b
  · obtain ⟨D₀, e⟩ := h.2.2.2 j a b _ (e4 (-((dg g - d) / (k * V.deg))) _ c)
    refine ⟨D₀, fun D a R b nu c => Eq.trans (Finset.sum_congr rfl fun u _ => ?_) (e D a R b nu c)⟩
    simp only [e2 (nu u) g (deg_zero fun W => by rw [det_eq_one_of_un (c u), map_one]), e3 _ (nu u)]
  · obtain ⟨x, hx, -⟩ := h1 g a
    simp only [e1 _ _ (e4 1 g a) (deg_mul (isDeg_centralElementAtPlace V t ht 1) hx), e1 _ _ a hx, ← mul_assoc, centralElementAtPlace_add]
    rw [show (1 : ℤ) * k * V.deg + x - d = x - d + 1 * (k * V.deg) by ring, Int.add_mul_ediv_right _ _ he]
    congr 3; ring
  · simp [e1 _ _ a b, centralElementAtPlace_zero]

def LocalWeightOnFamilies (N : B.HDiv ka K) (V : P ka K) (j : ℤ) (y : Fam ka K k) : Om := if Function.update y V 1 ∈ AdelicCongruenceSubgroup k N then fj V j (y V) else 0

theorem localWeightOnFamilies_neg_inv (hj : j ≠ 0) (y : Fam ka K k) : (LocalWeightOnFamilies N V (-j) y⁻¹ : Om) = LocalWeightOnFamilies N V j y := by
  have : Function.update y⁻¹ V 1 = (Function.update y V 1)⁻¹ := by rw [← Function.update_inv, inv_one]
  simp only [LocalWeightOnFamilies, this, inv_mem_iff, Pi.inv_apply, fj_neg_inv hj]

variable (hJ : ∀ h, h ∈ AdelicCongruenceSubgroup k N ↔ IsInPrincipalCongruenceLevel N h)
include hJ

theorem localWeightOnFamilies_biinvariant (y h : Fam ka K k) (hh : h ∈ AdelicCongruenceSubgroup k N) :
    (LocalWeightOnFamilies N V j (h * y) : Om) = LocalWeightOnFamilies N V j y ∧ (LocalWeightOnFamilies N V j (y * h) : Om) = LocalWeightOnFamilies N V j y := by
  have e : ∀ a b : Fam ka K k, Function.update (a * b) V 1 = Function.update a V 1 * Function.update b V 1 := fun a b => by
    rw [← Function.update_mul, one_mul]
  have h1 : Function.update h V 1 ∈ AdelicCongruenceSubgroup k N := (hJ _).2 fun W => by
    by_cases e : W = V
    · subst e; simpa using cong_one _ _
    · simpa [e] using (hJ _).1 hh W
  have h2 := ((hJ _).1 hh V).1
  have h3 := fj_biinvariant (Om := Om) (j := j) (c := y V) h2 (one_mem _)
  have h4 := fj_biinvariant (Om := Om) (j := j) (c := y V) (one_mem _) h2
  rw [mul_one] at h3
  rw [one_mul] at h4
  simp only [LocalWeightOnFamilies, e, Subgroup.mul_mem_cancel_left _ h1, Subgroup.mul_mem_cancel_right _ h1, Pi.mul_apply, h3, h4, and_self]

theorem weightedCosetSum_localWeightOnFamilies_eq_hk (hV : N V = 0) (hf : {c : GL (Fin k) K ⧸ Kx k V | (fj V j c.out : Om) ≠ 0}.Finite) :
    {c : Fam ka K k ⧸ AdelicCongruenceSubgroup k N | (LocalWeightOnFamilies N V j c.out : Om) ≠ 0}.Finite ∧ ∀ f : Fam ka K k → Om, (∀ g, ∀ h ∈ AdelicCongruenceSubgroup k N, f (g * h) = f g) →
      ∀ g, WeightedCosetSum (AdelicCongruenceSubgroup k N) (LocalWeightOnFamilies N V j) f g = hk V j f g := by
  let e : GL (Fin k) K ⧸ Kx k V → Fam ka K k ⧸ AdelicCongruenceSubgroup k N := fun c => (Pi.mulSingle V c.out : Fam ka K k)
  have h1 : Function.Injective e := fun a b h => by
    have := ((hJ _).1 (QuotientGroup.eq.1 h) V).1
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same] at this
    simpa using QuotientGroup.eq.2 this
  have h2 : ∀ c, (LocalWeightOnFamilies N V j (e c).out : Om) = fj V j c.out := fun c => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (AdelicCongruenceSubgroup k N) (Pi.mulSingle V c.out : Fam ka K k)
    rw [e, (localWeightOnFamilies_biinvariant hJ _ _ h.2).2, LocalWeightOnFamilies, if_pos, Pi.mulSingle_eq_same]
    simp [Pi.mulSingle]
  have h3 : ∀ c : Fam ka K k ⧸ AdelicCongruenceSubgroup k N, (LocalWeightOnFamilies N V j c.out : Om) ≠ 0 → c ∈ Set.range e := fun c hc => by
    refine ⟨(c.out V : GL (Fin k) K), Eq.trans (QuotientGroup.eq.2 ((hJ _).2 fun W => ?_)) c.out_eq⟩
    by_cases e : W = V
    · subst e
      rw [hV]
      simpa using cong_zero (QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := Kx k W) (c.out W : GL (Fin k) K)))
    · have : Function.update c.out V 1 ∈ AdelicCongruenceSubgroup k N := by by_contra e; exact hc (if_neg e)
      simpa [e] using (hJ _).1 this W
  refine ⟨(hf.image e).subset fun c hc => ?_, fun f hf g => ?_⟩
  · obtain ⟨c, rfl⟩ := h3 c hc
    exact ⟨c, fun e => hc ((h2 c).trans e), rfl⟩
  · rw [WeightedCosetSum, ← finsum_mem_univ, finsum_mem_inter_support_eq _ _ (Set.range e), finsum_mem_range h1]
    · refine finsum_congr fun c => ?_
      obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (AdelicCongruenceSubgroup k N) (Pi.mulSingle V c.out : Fam ka K k)
      rw [h2, e, ← mul_assoc, hf _ _ h.2]
    · ext c
      exact ⟨fun h => ⟨h3 c (left_ne_zero_of_mul h.2), h.2⟩, fun h => ⟨trivial, h.2⟩⟩

theorem weightedCosetSum_sum_eq_sum_heckeOperator {I : Type} [Fintype I] (la : I → Om) (V : I → P ka K) (j : I → ℤ) (hV : ∀ i, N (V i) = 0)
    (hf : ∀ i, {c : GL (Fin k) K ⧸ Kx k (V i) | (fj (V i) (j i) c.out : Om) ≠ 0}.Finite) :
    {c : Fam ka K k ⧸ AdelicCongruenceSubgroup k N | ∑ i, la i * LocalWeightOnFamilies N (V i) (j i) c.out ≠ 0}.Finite ∧ ∀ f : Fam ka K k → Om, (∀ g, ∀ h ∈ AdelicCongruenceSubgroup k N, f (g * h) = f g) →
      WeightedCosetSum (AdelicCongruenceSubgroup k N) (fun y => ∑ i, la i * LocalWeightOnFamilies N (V i) (j i) y) f = ∑ i, la i • hk (V i) (j i) f := by
  have H := fun i => weightedCosetSum_localWeightOnFamilies_eq_hk hJ (hV i) (hf i)
  refine ⟨(Set.finite_iUnion fun i => (H i).1).subset fun c hc => ?_, fun f h => funext fun g => ?_⟩
  · obtain ⟨v, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    exact Set.mem_iUnion.2 ⟨v, right_ne_zero_of_mul e⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← fun i => (H i).2 f h g, WeightedCosetSum, Finset.sum_mul, mul_finsum, mul_assoc]
    exact finsum_sum_comm _ _ fun i _ => (H i).1.subset fun c hc e => hc (by simp [e])
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
