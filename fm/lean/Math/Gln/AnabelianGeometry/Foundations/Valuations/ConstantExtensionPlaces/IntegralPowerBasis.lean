import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.MinimalPolynomial

namespace PadicSections
namespace G

open Polynomial

theorem isIntegral_aeval_of_isIntegral {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {x : S}
    (h : IsIntegral R x) (p : R[X]) : IsIntegral R (aeval x p) := by
  have h1 : aeval x p ∈ Algebra.adjoin R {x} := Polynomial.aeval_mem_adjoin_singleton R x
  have h2 : Algebra.adjoin R {x} ≤ integralClosure R S :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ((mem_integralClosure_iff R S).2 h))
  exact h2 h1

theorem norm_mem_range_algebraMap_of_isIntegral {ka K Om : Type} [Field ka] [Field K] [Field Om] [Algebra ka K]
    [Algebra K Om] [Algebra ka Om] [IsScalarTower ka K Om] [IsAlgClosed Om]
    (hK : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K))
    (L : Type) [Field L] [Algebra K L] [Algebra ka L] [IsScalarTower ka K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (x : L) (hx : IsIntegral ka x) :
    Algebra.norm K x ∈ Set.range (algebraMap ka K) := by
  classical
  apply hK
  have h1 : IsIntegral ka (algebraMap K Om (Algebra.norm K x)) := by
    rw [Algebra.norm_eq_prod_embeddings K Om x]
    refine Subalgebra.prod_mem (integralClosure ka Om) ?_
    intro σ _
    have : IsIntegral ka ((σ.restrictScalars ka) x) := hx.map (σ.restrictScalars ka)
    exact this
  exact (isAlgebraic_algebraMap_iff (algebraMap K Om).injective).1 h1.isAlgebraic

end G
end PadicSections

namespace PadicSections
namespace G

open Polynomial

theorem isIntegral_of_monic_coeff_mem {K L : Type} [Field K] [Field L] [Algebra K L] (V : ValuationSubring K)
    [Algebra V L] [IsScalarTower V K L] {x : L} (q : K[X]) (hq : q.Monic) (hqV : ∀ i, q.coeff i ∈ V)
    (hx : aeval x q = 0) : IsIntegral V x := by
  have hl : q ∈ Polynomial.lifts (algebraMap V K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hqV n⟩, rfl⟩
  obtain ⟨q', hq', -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  refine ⟨q', hm, ?_⟩
  rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap K, hq']
  exact hx

theorem exists_coeff_mem_aeval_eq_of_monic {ka K Om : Type} [Field ka] [PerfectField ka] [Field K] [Field Om]
    [Algebra ka K] [Algebra K Om] [Algebra ka Om] [IsScalarTower ka K Om] [IsAlgClosed Om]
    (hK : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K))
    (V : ValuationSubring K) (hV : ∀ c : ka, algebraMap ka K c ∈ V) {b : Om}
    (hb : IsIntegral ka b) {z : Om} (hzL : z ∈ IntermediateField.adjoin K {b})
    (q : K[X]) (hq : q.Monic) (hqV : ∀ i, q.coeff i ∈ V) (hqz : aeval z q = 0) :
    ∃ p : K[X], (∀ i, p.coeff i ∈ V) ∧ aeval b p = z := by
  classical
  set L := IntermediateField.adjoin K {b}
  have hbK : IsIntegral K b := hb.tower_top
  haveI : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hbK
  have hsep : IsSeparable K b :=
    IsSeparable.tower_top K (PerfectField.separable_of_irreducible (minpoly.irreducible hb))
  haveI : Algebra.IsSeparable K L :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K Om).2 hsep
  letI : Algebra V L := RingHom.toAlgebra ((algebraMap K L).comp (algebraMap V K))
  haveI : IsScalarTower V K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := IntermediateField.adjoin.powerBasis hbK
  have hgen : B.gen = IntermediateField.AdjoinSimple.gen K b :=
    IntermediateField.adjoin.powerBasis_gen hbK
  let z' : L := ⟨z, hzL⟩
  have hval : ∀ (p : K[X]) (y : L), ((aeval y p : L) : Om) = aeval (y : Om) p := by
    intro p y
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K L Om) y p).symm
  have hz' : IsIntegral V z' := by
    refine isIntegral_of_monic_coeff_mem V q hq hqV ?_
    apply Subtype.ext
    rw [hval]; exact hqz
  have hmin : minpoly K b = (minpoly ka b).map (algebraMap ka K) := minpoly_eq_map_of_algebraicallyClosedIn hK hb
  have hgInt : IsIntegral V B.gen := by
    refine isIntegral_of_monic_coeff_mem V ((minpoly ka b).map (algebraMap ka K)) ((minpoly.monic hb).map _)
      (fun i => by rw [Polynomial.coeff_map]; exact hV _) ?_
    apply Subtype.ext
    rw [hval, hgen, IntermediateField.AdjoinSimple.coe_gen, Polynomial.aeval_map_algebraMap]
    simpa using minpoly.aeval ka b
  have hd := Algebra.discr_mul_isIntegral_mem_adjoin K (R := V) (B := B) hgInt hz'
  have hgb : ((B.gen : L) : Om) = b := by rw [hgen, IntermediateField.AdjoinSimple.coe_gen]
  haveI : IsScalarTower ka L Om := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply ka K L, IsScalarTower.algebraMap_apply ka K Om]; rfl)
  have hgka : IsIntegral ka B.gen :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ka L Om) Subtype.val_injective).1
      (by simpa [hgb] using hb)
  have hminG : minpoly K B.gen = (minpoly ka b).map (algebraMap ka K) := by
    rw [← hmin, ← minpoly.algHom_eq (IsScalarTower.toAlgHom K L Om) Subtype.val_injective B.gen]
    simp [hgb]
  have hxint : IsIntegral ka (aeval B.gen (derivative (minpoly K B.gen))) := by
    rw [hminG, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
    exact isIntegral_aeval_of_isIntegral hgka _
  have hdr : Algebra.discr K B.basis ∈ Set.range (algebraMap ka K) := by
    rw [Algebra.discr_powerBasis_eq_norm]
    obtain ⟨c, hc⟩ := norm_mem_range_algebraMap_of_isIntegral (Om := Om) hK L _ hxint
    exact ⟨(-1) ^ (Module.finrank K L * (Module.finrank K L - 1) / 2) * c, by simp [hc]; left; rfl⟩
  obtain ⟨c, hc⟩ := hdr
  have hd0 : Algebra.discr K B.basis ≠ 0 := Algebra.discr_not_zero_of_basis K B.basis
  have hinv : (Algebra.discr K B.basis)⁻¹ ∈ V := by
    rw [← hc, ← map_inv₀]; exact hV _
  have heq : (⟨_, hinv⟩ : V) • (Algebra.discr K B.basis • z') = z' := by
    rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
    change algebraMap K L ((Algebra.discr K B.basis)⁻¹) * algebraMap K L (Algebra.discr K B.basis) * z' = z'
    rw [← map_mul, inv_mul_cancel₀ hd0, map_one, one_mul]
  have hmem : z' ∈ Algebra.adjoin V {B.gen} := by
    have := Subalgebra.smul_mem _ hd (⟨_, hinv⟩ : V)
    rwa [heq] at this
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p', hp'⟩ := hmem
  refine ⟨p'.map (algebraMap V K), fun i => by rw [Polynomial.coeff_map]; exact (p'.coeff i).2, ?_⟩
  have h1 : aeval B.gen (p'.map (algebraMap V K)) = z' := by
    rw [Polynomial.aeval_map_algebraMap]; exact hp'
  rw [← hgb, ← hval, h1]

end G
end PadicSections
