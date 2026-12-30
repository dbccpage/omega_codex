import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.F8A_gauss

theorem extend_integral {B S K : Type} [CommRing B] [CommRing S] [IsDomain S] [Algebra B S]
    [Algebra.IsIntegral B S] (hinj : Function.Injective (algebraMap B S)) [Field K] [IsAlgClosed K]
    (ψ : B →+* K) : ∃ x : S →+* K, x.comp (algebraMap B S) = ψ := by
  classical
  have hk : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨P, -, hP, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker ψ) (⊥ : Ideal S) (by
    intro b hb
    have : algebraMap B S b = 0 := by simpa using hb
    rw [hinj (this.trans (map_zero _).symm)]
    exact zero_mem _)
  set q := P.comap (algebraMap B S) with hq
  have hq' : q.IsPrime := Ideal.comap_isPrime _ _
  let ψb : B ⧸ q →+* K := Ideal.Quotient.lift q ψ (fun a ha => by rw [hc] at ha; exact ha)
  have hψb : Function.Injective ψb := RingHom.lift_injective_of_ker_le_ideal q _ (by rw [hc])
  let _ : Algebra (B ⧸ q) K := ψb.toAlgebra
  have : Module.IsTorsionFree (B ⧸ q) K := Module.isTorsionFree_iff_algebraMap_injective.2 hψb
  have : Module.IsTorsionFree (B ⧸ q) (S ⧸ P) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.algebraMap_quotient_injective
  have : Algebra.IsAlgebraic (B ⧸ q) (S ⧸ P) := Algebra.IsIntegral.isAlgebraic
  let χ : (S ⧸ P) →ₐ[B ⧸ q] K := IsAlgClosed.lift
  refine ⟨χ.toRingHom.comp (Ideal.Quotient.mk P), ?_⟩
  ext b
  have h1 : Ideal.Quotient.mk P (algebraMap B S b) = algebraMap (B ⧸ q) (S ⧸ P) (Ideal.Quotient.mk q b) := rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, AlgHom.commutes]
  rfl


theorem extend_at {R S K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [IsDomain S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) [Field K] [IsAlgClosed K]
    (φ : R →+* K) (f : S) (r : K) (hr : (minpoly R f).eval₂ φ r = 0) :
    ∃ x : S →+* K, x.comp (algebraMap R S) = φ ∧ x f = r := by
  classical
  let _ : Algebra R K := φ.toAlgebra
  have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  let pb := Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral (R := R) f)
  have hgen : (pb.gen : S) = f := by simp [pb, Algebra.adjoin.powerBasis'_gen]
  have hmin : minpoly R pb.gen = minpoly R f := by
    rw [← minpoly.algHom_eq (Algebra.adjoin R {f}).val Subtype.val_injective pb.gen]
    exact congrArg _ hgen
  let ψ := pb.lift r (by rw [hmin, Polynomial.aeval_def]; exact hr)
  have : Algebra.IsIntegral (Algebra.adjoin R {f}) S := Algebra.IsIntegral.tower_top R
  obtain ⟨x, hx⟩ := extend_integral (B := Algebra.adjoin R {f}) (S := S) Subtype.val_injective ψ.toRingHom
  refine ⟨x, ?_, ?_⟩
  · ext a
    have h1 : algebraMap R S a = algebraMap (Algebra.adjoin R {f}) S (algebraMap R (Algebra.adjoin R {f}) a) := rfl
    rw [RingHom.comp_apply, h1, ← RingHom.comp_apply, hx]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    rfl
  · have h1 : f = algebraMap (Algebra.adjoin R {f}) S pb.gen := hgen.symm
    rw [h1, ← RingHom.comp_apply, hx]
    simp [ψ, PowerBasis.lift_gen]

theorem valuation_multiset_sum_le {K : Type} [Field K] (v : Valuation K NNReal) (l : Multiset K) (g : NNReal)
    (h : ∀ x ∈ l, v x ≤ g) : v l.sum ≤ g := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    rw [Multiset.sum_cons]
    exact le_trans (Valuation.map_add v _ _) (max_le (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)))

theorem exists_big_root {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] (v : Valuation K NNReal)
    (m : Polynomial R) (hm : m.Monic) (φ : R →+* K) (i : ℕ) (hi : i < m.natDegree) :
    ∃ r : K, (m.map φ).eval r = 0 ∧ v (φ (m.coeff i)) ≤ v r ^ (m.natDegree - i) := by
  classical
  set q := m.map φ with hq
  have hqm : q.Monic := hm.map φ
  have hdeg : q.natDegree = m.natDegree := hm.natDegree_map φ
  have hcard : q.roots.card = q.natDegree := (IsAlgClosed.splits q).natDegree_eq_card_roots.symm
  have hne : q.roots ≠ 0 := by
    intro h; rw [h, Multiset.card_zero, hdeg] at hcard; omega
  obtain ⟨r, hr, hmax⟩ := Multiset.exists_max_image (fun x => v x) hne
  refine ⟨r, (Polynomial.mem_roots hqm.ne_zero).1 hr, ?_⟩
  have hc : φ (m.coeff i) = q.coeff i := by rw [hq, Polynomial.coeff_map]
  rw [hc, Polynomial.coeff_eq_esymm_roots_of_card hcard (by omega), hqm.leadingCoeff, one_mul, map_mul, map_pow,
    Valuation.map_neg, map_one, one_pow, one_mul, hdeg]
  unfold Multiset.esymm
  refine valuation_multiset_sum_le v _ _ fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  rw [Multiset.mem_powersetCard] at ht
  rw [map_multiset_prod, ← ht.2, ← Multiset.card_map (fun x => v x) t]
  refine Multiset.prod_le_pow_card _ _ fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
  exact hmax z (Multiset.mem_of_le ht.1 hz)

end ArtinGaloisProofs.F8A_gauss
