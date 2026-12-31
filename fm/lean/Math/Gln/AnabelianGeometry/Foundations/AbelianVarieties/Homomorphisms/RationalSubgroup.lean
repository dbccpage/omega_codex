import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedFields.AlgebraicOfFixed
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedFields.FrobeniusRootField
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.Saturation

noncomputable section

open Classical

namespace PadicSections.G.HomTorsionPoints

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.PointFieldHomFixed PadicSections.G.ReductionFixedConstant

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem one_pt {p h h' : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T T' : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'} (hu : u ∈ Hom k T T')
    (E : IntermediateField k Ω) (hE : IsFunField k E) {z : T.M} (hz : (T.fl z : Set Ω) ⊆ E)
    {y : T'.M} (hy : u (cl T z) = cl T' y) : ∃ e : ℕ, T'.fl (p ^ e • y) ≤ E.restrictScalars K := by
  have hC := c0_of p K k Ω hp hU
  obtain ⟨hK, -, hΩ, -⟩ := hU
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar Ω p := ExpChar.prime hp
  have hfix := fix_of_hom hT hT' hu E hz hy
  have hpow : ∀ a ∈ T'.fl y, ∃ n : ℕ, a ^ p ^ n ∈ E.restrictScalars K := by
    intro a ha
    have halg := PadicSections.G.AlgebraicOfFixed.alg_of_fix (fun L hL => hC.2.1 L hL) E hE.1 a
      (fun σ hσ => hfix σ hσ a ha)
    exact PadicSections.G.AlgebraicOfFixed.pow_mem_of_fix p hp (fun L a h1 h2 => hC.2.2.2 L a h1 h2) _ a halg
      (fun σ hσ => hfix σ (fun c hc => hσ c hc) a ha)
  obtain ⟨m, hm⟩ := PadicSections.G.FrobeniusSubfieldPowers.unif_pow p _ _ (hT'.o5a y) hpow
  exact PadicSections.G.FrobeniusSubfieldPowers.exists_fieldOfDefinition_pow_smul_le₂ T' p hT'.o5g _ m y hm

theorem exists_prime_pow_smul_mem_rationalSubgroup {p h h' : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T T' : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') {r : ℕ} (E : Fin r → IntermediateField k Ω)
    (z : Fin r → T.M) (hG : PointsGenerateAfterReduction k T E z) (u : ThetaQuotientGroup T →+ ThetaQuotientGroup T') (hu : u ∈ Hom k T T') :
    ∃ e : ℕ, p ^ e • u ∈ H₀ k T T' E z := by
  have hy : ∀ i, ∃ y : T'.M, u (cl T (z i)) = cl T' y := fun i =>
    (QuotientAddGroup.mk_surjective (u (cl T (z i)))).imp fun _ h => h.symm
  choose y hy using hy
  have he : ∀ i, ∃ e : ℕ, T'.fl (p ^ e • y i) ≤ (E i).restrictScalars K := fun i =>
    one_pt hp hU hT hT' hu (E i) (hG.1 i).1 (hG.1 i).2.1 (hy i)
  choose e he using he
  refine ⟨∑ i, e i, nsmul_mem_Hom hp hU hT hT' hu _, fun i y' hy' => ?_⟩
  have hle : e i ≤ ∑ j, e j := Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have h1 : cl T' y' = cl T' (p ^ (∑ j, e j) • y i) := by
    rw [← hy', AddMonoidHom.smul_apply, hy i, PadicSections.G.HomSaturation.cl_nsmul]
  have h2 := fieldOfDefinition_le_of_sub_mem_lattice hT' ((cl_eq_iff _ _).1 h1)
  rw [hd, pow_add, mul_comm, mul_smul] at h2
  exact sub_of_le (h2.trans ((fieldOfDefinition_nsmul_le₃ hT' _ _).trans (he i)))

theorem h0_of : H0 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' r E z l hG hl
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  exact ⟨sub_group hp hU hT hT' E z, fun u hu => exists_prime_pow_smul_mem_rationalSubgroup hp hU hT hT' E z hG u hu,
    fun u hu hc => const_zero hT' hk0 E z hG u hu hc,
    fun u hu hker => PadicSections.G.HomSaturation.sat hp hU hT hT' E z hG l hl u hu hker⟩

end PadicSections.G.HomTorsionPoints
