import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.EtaleQuotient
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.DualBasisFormula
import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.Statement
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.ClassicalDensity
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.ComponentSeparation

section abs
variable {B R L : Type} [CommRing B] [CommRing R] [Algebra B R] [Field L]

theorem ev (σ : R) (y : R →+* L) (h : B[X]) : y (aeval σ h) = h.eval₂ (y.comp (algebraMap B R)) (y σ) := by
  rw [aeval_def, hom_eval₂]

theorem other_comp [IsNoetherianRing R] [Module.Finite B R] [IsAlgClosed L] (σ : R) (Q0 : Ideal R)
    (y0 : R →+* L) (huniq : ∀ Q ∈ minimalPrimes R, Q ≤ RingHom.ker y0 → Q = Q0)
    (hsep : ∀ y1 : R →+* L, y1.comp (algebraMap B R) = y0.comp (algebraMap B R) → y1 σ = y0 σ → y1 = y0) :
    ∃ G : B[X], y0 (aeval σ G) ≠ 0 ∧ ∀ y1 : R →+* L, ¬ Q0 ≤ RingHom.ker y1 → y1 (aeval σ G) = 0 := by
  classical
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  set S : Finset (Ideal R) := hfin.toFinset.filter (· ≠ Q0) with hS
  set J : Ideal R := S.inf id with hJ
  let φ : B[X] →+* R ⧸ J := (Ideal.Quotient.mk J).comp (aeval σ).toRingHom
  have hφ : ∀ G, φ G = Ideal.Quotient.mk J (aeval σ G) := fun _ => rfl
  have hmemJ : ∀ G ∈ RingHom.ker φ, aeval σ G ∈ J := fun G hG => by
    rw [RingHom.mem_ker, hφ, Ideal.Quotient.eq_zero_iff_mem] at hG; exact hG
  have hoff : ∀ y1 : R →+* L, ¬ Q0 ≤ RingHom.ker y1 → J ≤ RingHom.ker y1 := by
    intro y1 hy1
    have := RingHom.ker_isPrime y1
    obtain ⟨Q, hQ, hQle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := RingHom.ker y1) bot_le
    have hne : Q ≠ Q0 := fun h => hy1 (h ▸ hQle)
    have hQS : Q ∈ S := by
      rw [hS, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨hQ, hne⟩
    exact (Finset.inf_le (f := id) hQS).trans hQle
  have hex : ∃ G ∈ RingHom.ker φ, y0 (aeval σ G) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    let ψ0 : B[X] →+* L := y0.comp (aeval σ).toRingHom
    let f0 : B[X] ⧸ RingHom.ker φ →+* L := Ideal.Quotient.lift _ ψ0 (fun G hG => hcon G hG)
    let ι : B[X] ⧸ RingHom.ker φ →+* R ⧸ J := RingHom.kerLift φ
    have hιC : ∀ b : B, ι (Ideal.Quotient.mk _ (C b)) = Ideal.Quotient.mk J (algebraMap B R b) := fun b => by
      show φ (C b) = _
      rw [hφ, aeval_C]
    have hint : ι.IsIntegral := by
      intro w
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
      obtain ⟨p, hpm, hp⟩ := (Algebra.IsIntegral.isIntegral (R := B) r)
      refine ⟨p.map ((Ideal.Quotient.mk _).comp C), hpm.map _, ?_⟩
      rw [eval₂_map]
      have : ι.comp ((Ideal.Quotient.mk (RingHom.ker φ)).comp C) = (Ideal.Quotient.mk J).comp (algebraMap B R) :=
        RingHom.ext hιC
      rw [this, ← hom_eval₂, hp, map_zero]
    obtain ⟨z, hz⟩ := ArtinGaloisProofs.ClassicalPointsDense.exists_lift ι (RingHom.kerLift_injective φ) hint f0
    let y1 := z.comp (Ideal.Quotient.mk J)
    have hb : y1.comp (algebraMap B R) = y0.comp (algebraMap B R) := RingHom.ext fun b => by
      show z (Ideal.Quotient.mk J (algebraMap B R b)) = y0 (algebraMap B R b)
      rw [← hιC, ← RingHom.comp_apply, hz]
      show ψ0 (C b) = _
      simp [ψ0, aeval_C]
    have hv : y1 σ = y0 σ := by
      show z (Ideal.Quotient.mk J σ) = y0 σ
      have : ι (Ideal.Quotient.mk _ X) = Ideal.Quotient.mk J σ := by
        show φ X = _
        rw [hφ, aeval_X]
      rw [← this, ← RingHom.comp_apply, hz]
      show ψ0 X = _
      simp [ψ0, aeval_X]
    have heq := hsep y1 hb hv
    have hJle : J ≤ RingHom.ker y0 := by
      rw [← heq]
      intro a ha
      rw [RingHom.mem_ker]
      show z (Ideal.Quotient.mk J a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
    have : (RingHom.ker y0).IsPrime := RingHom.ker_isPrime y0
    obtain ⟨Q, hQS, hQle⟩ := (Ideal.IsPrime.inf_le' (s := S) (f := id) inferInstance).1 hJle
    rw [hS, Finset.mem_filter, Set.Finite.mem_toFinset] at hQS
    exact hQS.2 (huniq Q hQS.1 hQle)
  obtain ⟨G, hGk, hG0⟩ := hex
  refine ⟨G, hG0, fun y1 hy1 => ?_⟩
  exact hoff y1 hy1 (hmemJ G hGk)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
attribute [local instance] FractionRing.liftAlgebra in
theorem deg_eq {B Z : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [CommRing Z] [IsDomain Z] [Algebra B Z]
    [Module.Finite B Z] [FaithfulSMul B Z] (t : Z)
    (h : Module.finrank B Z / (minpoly B t).natDegree = 1) : (minpoly B t).natDegree = Module.finrank B Z := by
  let K := FractionRing B
  let L := FractionRing Z
  have hI : IsIntegral B t := IsIntegral.of_finite B t
  have hm : (minpoly B t).Monic := minpoly.monic hI
  have hd : 0 < (minpoly B t).natDegree := minpoly.natDegree_pos hI
  haveI : Algebra.IsAlgebraic B Z := Algebra.IsIntegral.isAlgebraic
  have hr : Module.finrank K L = Module.finrank B Z := IsFractionRing.finrank_eq B K Z L
  have hpos : 0 < Module.finrank B Z := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.zero_div] at h; exact absurd h (by norm_num)
  haveI : FiniteDimensional K L := Module.finite_of_finrank_pos (by rw [hr]; exact hpos)
  set x : L := algebraMap Z L t with hx
  have hIx : IsIntegral B x := hI.map (IsScalarTower.toAlgHom B Z L)
  have hmx : minpoly B x = minpoly B t := minpoly.algebraMap_eq (IsFractionRing.injective Z L) t
  have hKx : minpoly K x = (minpoly B t).map (algebraMap B K) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hIx, hmx]
  have h1 : Module.finrank K (IntermediateField.adjoin K {x}) = (minpoly B t).natDegree := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x), hKx, hm.natDegree_map]
  have htower := Module.finrank_mul_finrank K (IntermediateField.adjoin K {x}) L
  rw [h1, hr] at htower
  rw [← htower, Nat.mul_div_cancel_left _ hd] at h
  rw [← htower, h, mul_one]

theorem abs_sep [IsDomain B] [IsIntegrallyClosed B] [IsNoetherianRing B] [CharZero B]
    [IsNoetherianRing R] [IsReduced R] [Module.Finite B R] [IsAlgClosed L]
    (h11 : ArtinGalois.FA.CharpolyRootsAtPoint) (σ : R) (Q0 : Ideal R) (hQ0 : Q0 ∈ minimalPrimes R)
    (hinj : Function.Injective ((Ideal.Quotient.mk Q0).comp (algebraMap B R)))
    (y0 : R →+* L) (hle : Q0 ≤ RingHom.ker y0) (huniq : ∀ Q ∈ minimalPrimes R, Q ≤ RingHom.ker y0 → Q = Q0)
    (g : R) (hg : y0 g ≠ 0) (het : Algebra.FormallyEtale B (Localization.Away g))
    (hsep : ∀ y1 : R →+* L, y1.comp (algebraMap B R) = y0.comp (algebraMap B R) → y1 σ = y0 σ → y1 = y0) :
    ∃ e : R, y0 e ≠ 0 ∧ ∀ y' y1 : R →+* L, Q0 ≤ RingHom.ker y' → y' e ≠ 0 →
      y1.comp (algebraMap B R) = y'.comp (algebraMap B R) → y1 σ = y' σ → y1 = y' := by
  classical
  obtain ⟨G, hG0, hG⟩ := other_comp σ Q0 y0 huniq hsep
  haveI hQp : Q0.IsPrime := hQ0.1.1
  haveI : IsDomain (R ⧸ Q0) := Ideal.Quotient.isDomain Q0
  haveI : Module.Finite B (R ⧸ Q0) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ B Q0).toLinearMap Ideal.Quotient.mk_surjective
  have halg0 : ∀ b : B, algebraMap B (R ⧸ Q0) b = Ideal.Quotient.mk Q0 (algebraMap B R b) := fun _ => rfl
  haveI : FaithfulSMul B (R ⧸ Q0) := (faithfulSMul_iff_algebraMap_injective B (R ⧸ Q0)).2 fun a b h => hinj h
  set σ0 : R ⧸ Q0 := Ideal.Quotient.mk Q0 σ with hσ0
  let lift : ∀ y : R →+* L, Q0 ≤ RingHom.ker y → (R ⧸ Q0 →+* L) := fun y h => Ideal.Quotient.lift Q0 y h
  have hlift : ∀ (y : R →+* L) (h : Q0 ≤ RingHom.ker y) (a : R), lift y h (Ideal.Quotient.mk Q0 a) = y a :=
    fun y h a => Ideal.Quotient.lift_mk Q0 y h
  have hliftB : ∀ (y : R →+* L) (h : Q0 ≤ RingHom.ker y), (lift y h).comp (algebraMap B (R ⧸ Q0)) =
      y.comp (algebraMap B R) := fun y h => RingHom.ext fun b => by
    rw [RingHom.comp_apply, halg0, hlift]; rfl
  set z0 := lift y0 hle with hz0
  set x0 := y0.comp (algebraMap B R) with hx0
  haveI hPp : (RingHom.ker y0).IsPrime := RingHom.ker_isPrime y0
  have hetP : Algebra.IsEtaleAt B (RingHom.ker y0) := by
    have hsub := (Algebra.basicOpen_subset_etaleLocus_iff (R := B) (A := R) (f := g)).2 het
    exact hsub (show (⟨RingHom.ker y0, hPp⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen g by
      exact (PrimeSpectrum.mem_basicOpen _ _).2 fun h => hg (RingHom.mem_ker.1 h))
  haveI : (RingHom.ker z0).IsPrime := RingHom.ker_isPrime z0
  have hetQ : Algebra.IsEtaleAt B (RingHom.ker z0) :=
    ArtinGaloisProofs.FamilyInductionStep.etale_quot' (RingHom.ker y0) Q0 huniq hetP (Ideal.Quotient.mk Q0) Ideal.Quotient.mk_surjective
      (fun a => Ideal.Quotient.eq_zero_iff_mem) halg0 (RingHom.ker z0)
      (fun a => by rw [RingHom.mem_ker, RingHom.mem_ker, hz0, hlift])
  have H := h11 B (R ⧸ Q0) L σ0 x0
  simp only at H
  set m := minpoly B σ0 with hm
  set k := Module.finrank B (R ⧸ Q0) / m.natDegree with hk
  have hI : IsIntegral B σ0 := IsIntegral.of_finite B σ0
  have hmon : m.Monic := minpoly.monic hI
  have hzx : z0.comp (algebraMap B (R ⧸ Q0)) = x0 := hliftB y0 hle
  have hroot : ((m ^ k).map x0).IsRoot (z0 σ0) := (H.1 _).2 ⟨z0, hzx, rfl⟩
  have hmult : ((m ^ k).map x0).rootMultiplicity (z0 σ0) = 1 := by
    refine H.2 z0 hzx (fun y' hy' hv => ?_) (fun Q _ hQ => hQ ▸ hetQ)
    have e1 := hsep (y'.comp (Ideal.Quotient.mk Q0)) (RingHom.ext fun b => by
      have := RingHom.congr_fun hy' b
      simp only [RingHom.comp_apply] at this ⊢
      rw [← halg0, this]) (by
      simp only [RingHom.comp_apply]; rw [← hσ0, hv, hz0, hlift])
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a => ?_)
    have := RingHom.congr_fun e1 a
    simp only [RingHom.comp_apply] at this ⊢
    rw [this, hz0, hlift]
  have hmk : (m ^ k).map x0 = (m.map x0) ^ k := by rw [Polynomial.map_pow]
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Polynomial.map_one] at hroot
    simp at hroot
  have hrm : (m.map x0).IsRoot (z0 σ0) := by
    rw [hmk, IsRoot, eval_pow] at hroot
    exact pow_eq_zero_iff hk0 |>.1 hroot
  have hne0 : (m ^ k).map x0 ≠ 0 := ((hmon.pow k).map x0).ne_zero
  have hk1 : k = 1 := by
    have hdvd : (X - C (z0 σ0)) ^ k ∣ (m ^ k).map x0 := by
      rw [hmk]; exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.2 hrm) k
    have := (le_rootMultiplicity_iff hne0).2 hdvd
    rw [hmult] at this
    exact le_antisymm this (Nat.one_le_iff_ne_zero.2 hk0)
  have hdeg : m.natDegree = Module.finrank B (R ⧸ Q0) := deg_eq σ0 (by rw [← hk]; exact hk1)
  have hmult1 : (m.map x0).rootMultiplicity (z0 σ0) = 1 := by
    rw [hk1, pow_one] at hmult; exact hmult
  have hder : (derivative (m.map x0)).eval (z0 σ0) ≠ 0 := by
    intro h0
    have hm0 : m.map x0 ≠ 0 := (hmon.map x0).ne_zero
    have := (one_lt_rootMultiplicity_iff_isRoot hm0).2 ⟨hrm, h0⟩
    omega
  refine ⟨aeval σ (derivative m) * aeval σ G, ?_, ?_⟩
  · rw [map_mul]
    refine mul_ne_zero ?_ hG0
    rw [derivative_map, eval_map, hz0, hσ0, hlift] at hder
    rw [ev]
    exact hder
  intro y' y1 hle' he hb hv
  rw [map_mul] at he
  have hD' := left_ne_zero_of_mul he
  have hG' := right_ne_zero_of_mul he
  have hQ1 : Q0 ≤ RingHom.ker y1 := by
    by_contra hn
    have := hG y1 hn
    rw [ev, hb, hv, ← ev] at this
    exact hG' this
  have hval : ∀ (y : R →+* L) (h : Q0 ≤ RingHom.ker y) (p : B[X]),
      lift y h (aeval σ0 p) = p.eval₂ (y.comp (algebraMap B R)) (y σ) := by
    intro y h p
    rw [ev, hliftB, hσ0, hlift]
  refine RingHom.ext fun a => ?_
  obtain ⟨p, -, hp⟩ := ArtinGaloisProofs.F11_one.dual_formula σ0 hdeg
    (algebraMap (R ⧸ Q0) (FractionRing (R ⧸ Q0)) (Ideal.Quotient.mk Q0 a)) isIntegral_algebraMap
  have hp' : aeval σ0 (derivative m) * Ideal.Quotient.mk Q0 a = aeval σ0 p := by
    rw [← map_mul] at hp
    exact IsFractionRing.injective _ (FractionRing (R ⧸ Q0)) hp
  have e1 := congrArg (lift y1 hQ1) hp'
  have e2 := congrArg (lift y' hle') hp'
  rw [map_mul, hval, hval, hlift, hb, hv] at e1
  rw [map_mul, hval, hval, hlift] at e2
  have hD'' : (derivative m).eval₂ (y'.comp (algebraMap B R)) (y' σ) ≠ 0 := by rwa [ev] at hD'
  rw [← e2] at e1
  exact mul_left_cancel₀ hD'' e1

end abs
end ArtinGaloisProofs.ComponentSeparation
