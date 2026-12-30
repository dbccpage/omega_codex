import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedCompatibility.Main
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocityProof
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.ConjugateSelfDualDeterminant
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.WeightDivisibility
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.AlgebraicHeckeCharacter
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.ResidueField
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.HeckeCharacterUnits
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.HeckeCharacterExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.SmoothRestriction
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.FiniteOrderCharacter
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.RankOneCrystalline
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.UnramifiedDeterminant
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicCharacterWeight
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.InertiaTriviality
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.ConjugateSelfDualDeterminant
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.ResidueField
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.WeightDivisibility
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantTwistingCharacter.TwistingCharacterExistence₂
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount ArtinAllFieldsProofs.DeterminantTwistingCharacter ArtinAllFieldsProofs.DeterminantTwistingCharacter.Char1
open ArtinAllFieldsProofs.DeterminantTwistingCharacter.FiniteOrderTwistCharacter (FiniteOrderCharacterData ψ)
open ArtinAllFieldsProofs.DeterminantTwistingCharacter.CrystallineCharacter₂ (ψu θu H)

theorem near_one {p : ℕ} [Fact p.Prime] {z : PadicHodge.Qp p} {i : ℕ} (h : z ^ p ^ i = 1) : ‖z - 1‖ < 1 := by
  induction i generalizing z with
  | zero => simp [show z = 1 by simpa using h]
  | succ i ih =>
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have n1 : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) (pow_ne_zero _ hp.ne')).1 (by
      rw [← norm_pow, h, norm_one])
    have q : ‖z ^ p - 1‖ < 1 := ih (by rw [← pow_mul, ← pow_succ', h])
    have na := PadicAlgCl.isNonarchimedean p
    have u1 : ‖z - 1‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (na _ _).trans (max_le n1.le (by rw [norm_neg, norm_one]))
    have e : z ^ p = (z - 1 + 1) ^ p := by rw [sub_add_cancel]
    by_contra ne
    have big : ‖z - 1‖ = 1 := le_antisymm u1 (not_lt.1 ne)
    obtain ⟨m, hm⟩ : ∃ m : PadicHodge.Qp p, z ^ p - 1 = (z - 1) ^ p + (p : PadicHodge.Qp p) * m ∧ ‖m‖ ≤ 1 := by
      let y : AutomorphyLiftingStatement.Ol p := ⟨z - 1, (AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂).2 u1⟩
      obtain ⟨m, hm⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) y 1
      refine ⟨((y * 1 * m : AutomorphyLiftingStatement.Ol p) : PadicHodge.Qp p), ?_, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (y * 1 * m).2⟩
      have e2 := congrArg (fun a : AutomorphyLiftingStatement.Ol p => (a : PadicHodge.Qp p)) hm
      push_cast at e2 ⊢
      rw [e, e2]
      ring
    have sm : ‖(p : PadicHodge.Qp p) * m‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hm.2 (norm_nonneg _)).trans_lt (by rw [mul_one]; exact (by rw [show (p : PadicHodge.Qp p) = ((p : ℚ_[p]) : PadicHodge.Qp p) by norm_cast, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one))
    have : ‖(z - 1) ^ p‖ < 1 := by
      rw [show (z - 1) ^ p = (z ^ p - 1) + -((p : PadicHodge.Qp p) * m) by rw [hm.1]; ring]
      exact (na _ _).trans_lt (max_lt q (by rwa [norm_neg]))
    rw [norm_pow, big, one_pow] at this
    exact lt_irrefl _ this

theorem exists_exp {p M N : ℕ} (hp : p.Prime) (hM : 0 < M) (hN : ¬p ∣ 2 * N) :
    ∃ i m e : ℕ, M = p ^ i * m ∧ ¬p ∣ m ∧ 2 * N * e ≡ 1 [MOD p ^ i] ∧ m ∣ e := by
  obtain ⟨i, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM.ne' p hp.ne_one
  have co : Nat.Coprime (2 * N * m) (p ^ i) := Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.2 fun d =>
    (hp.dvd_mul.1 d).elim hN hm).symm)
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · exact ⟨0, m, 0, rfl, hm, by rw [pow_zero]; exact Nat.modEq_one, dvd_zero _⟩
  obtain ⟨c, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime co (Nat.one_lt_pow i0.ne' hp.one_lt)
  refine ⟨i, m, m * c, rfl, hm, ?_, dvd_mul_right _ _⟩
  rw [Nat.ModEq, ← mul_assoc, hc.2, Nat.mod_eq_of_lt (Nat.one_lt_pow i0.ne' hp.one_lt)]

variable {p : ℕ} [Fact p.Prime] {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ}
  {ι : PadicAlgCl p ≃+* ℂ} {f : RamanujanSelberg.Form k} {r : DworkFamily.St.Rep p C.N} {D : AlgebraicHeckeCharacterData.Data C k r w} (T : FiniteOrderCharacterData D)

def cj (g : GQ) : GQ := Qb.conj * g * Qb.conj

theorem galoisConj_galoisConj₃ (g : GQ) : cj (cj g) = g := by
  simp only [cj, mul_assoc, ConjugateSelfDualDeterminant.conj_sq, mul_one]
  rw [← mul_assoc, ConjugateSelfDualDeterminant.conj_sq, one_mul]

theorem galoisConj_mul (a b : GQ) : cj (a * b) = cj a * cj b := by
  simp only [cj, mul_assoc]
  rw [← mul_assoc Qb.conj Qb.conj, ConjugateSelfDualDeterminant.conj_sq, one_mul]

theorem continuous_galoisConj₂ : Continuous cj := (continuous_const.mul continuous_id).mul continuous_const

def χ (e : ℕ) (g : GQ) : (PadicHodge.Qp p)ˣ := (ψu T g / ψu T (cj g)) ^ e

theorem chi_mul (hL : Linked C k w ι f r) (e : ℕ) {a b : GQ} (ha : a ∈ DworkFamily.St.Gal k) (hb : b ∈ DworkFamily.St.Gal k) :
    χ T e (a * b) = χ T e a * χ T e b := by
  rw [χ, χ, χ, CrystallineCharacter₂.unitCharacter_mul T hL ha hb, galoisConj_mul,
    show ψu T (cj a * cj b) = ψu T (cj a) * ψu T (cj b) from CrystallineCharacter₂.unitCharacter_mul T hL (ConjugateSelfDualDeterminant.conj_mem ha) (ConjugateSelfDualDeterminant.conj_mem hb),
    mul_div_mul_comm, mul_pow]

theorem chi_cont (hL : Linked C k w ι f r) (e : ℕ) : ContinuousOn (fun g => (χ T e g : PadicHodge.Qp p)) (DworkFamily.St.Gal k) := by
  simp only [χ, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val]
  exact ((CrystallineCharacter₂.continuousOn_unitCharacter T hL).div ((CrystallineCharacter₂.continuousOn_unitCharacter T hL).comp continuous_galoisConj₂.continuousOn fun _ h => ConjugateSelfDualDeterminant.conj_mem h)
    fun g _ => Units.ne_zero _).pow e

theorem chi_cdual (e : ℕ) (g : GQ) : χ T e (cj g) = (χ T e g)⁻¹ := by
  rw [χ, χ, galoisConj_galoisConj₃, ← inv_pow, inv_div]

theorem chi_pow {M i m e : ℕ} (hM : M = p ^ i * m) (he : m ∣ e) (hψ : ∀ g ∈ DworkFamily.St.Gal k, ψu T g ^ M = 1) {g : GQ}
    (hg : g ∈ DworkFamily.St.Gal k) : χ T e g ^ p ^ i = 1 := by
  obtain ⟨c, rfl⟩ := he
  rw [χ, ← pow_mul, show m * c * p ^ i = M * c by rw [hM]; ring, pow_mul, div_pow, hψ g hg,
    (show ψu T (cj g) ^ M = 1 from hψ _ (ConjugateSelfDualDeterminant.conj_mem hg)), div_one, one_pow]

theorem twistingCharacter_pow_on_inertia (hk : IsGround C k) (hw : 2 * (p ^ 2 - 1) ∣ w) (hL : Linked C k w ι f r) {M i m e : ℕ} (hM : M = p ^ i * m)
    (hm : ¬p ∣ m) (h2 : 2 * C.N * e ≡ 1 [MOD p ^ i]) (hψ : ∀ g ∈ DworkFamily.St.Gal k, ψu T g ^ M = 1) (h : GQ) {s : PadicHodge.Γ p}
    (hs : s ∈ H C k h) (hd : PadicHodge.Deg s 0 0) :
    χ T e (C.B.toZ.loc h s) ^ C.N = ψu T (C.B.toZ.loc h s) ∧
      (ψu T (C.B.toZ.loc h s) = 1 → χ T e (C.B.toZ.loc h s) = 1) := by
  have c1 : ψu T (C.B.toZ.loc h s) * ψu T (cj (C.B.toZ.loc h s)) = 1 := CrystallineCharacter₂.psi_mul_conj_eq_one_on_inertia T hL h hs hd
  set a := ψu T (C.B.toZ.loc h s) with ha
  have c2 : ψu T (cj (C.B.toZ.loc h s)) = a⁻¹ := eq_inv_of_mul_eq_one_right c1
  have hn : ‖(a : PadicHodge.Qp p) - 1‖ < 1 := by
    rw [ha, CrystallineCharacter₂.unitCharacter_val]
    exact FiniteOrderTwistCharacter.norm_psi_sub_one_lt_one T hk hw hL (C.B.toZ.inducedPlace h).isMaximal (CrystallineCharacter₂.loc_mem_inertia_of_deg_zero hs hd)
  have hM' : (a : PadicHodge.Qp p) ^ M = 1 := by
    rw [← Units.val_pow_eq_pow_val]
    exact (congrArg Units.val (hψ _ hs)).trans Units.val_one
  have M0 : 0 < M := hM ▸ Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (Nat.pos_of_ne_zero fun z => hm (z ▸ dvd_zero p))
  obtain ⟨j, hj⟩ := CharacterOnLocalUnits.exists_pow_prime_pow_eq_one_of_norm_sub_one_lt₂ M0 hM' hn
  have oa : orderOf a ∣ p ^ i := by
    have d1 : orderOf a ∣ M := orderOf_dvd_of_pow_eq_one (hψ _ hs)
    obtain ⟨l, -, hl⟩ := (Nat.dvd_prime_pow Fact.out).1 (orderOf_dvd_of_pow_eq_one (x := a) (n := p ^ j)
      (Units.ext (by rw [Units.val_pow_eq_pow_val, hj, Units.val_one])))
    rw [hl] at d1 ⊢
    rw [hM] at d1
    exact ((Nat.Coprime.pow_left l ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm)).dvd_of_dvd_mul_right d1)
  have ch : χ T e (C.B.toZ.loc h s) = a ^ (2 * e) := by
    rw [χ, c2, ← ha, div_inv_eq_mul, ← sq, ← pow_mul]
  refine ⟨?_, fun q => by rw [ch, q, one_pow]⟩
  rw [ch, ← pow_mul, show 2 * e * C.N = 2 * C.N * e by ring]
  exact (pow_eq_pow_iff_modEq.2 (h2.of_dvd oa)).trans (pow_one a)

theorem galoisConj_mem_inertia_conjIdeal {P : Ideal DworkFamily.St.Zb} {g : GQ} (hg : g ∈ CharactersWithLocalConditions.Ine P) : cj g ∈ CharactersWithLocalConditions.Ine (ConjugateSelfDualDeterminant.cI P) := fun x => by
  refine ConjugateSelfDualDeterminant.mem_conjIdeal₂.2 ?_
  have := hg (Qb.conj • x)
  rw [smul_sub]
  simp only [cj, mul_smul, ConjugateSelfDualDeterminant.smul_smul_conj]
  exact this

theorem r_mul (hL : Linked C k w ι f r) {a b : GQ} (ha : a ∈ DworkFamily.St.Gal k) (hb : b ∈ DworkFamily.St.Gal k) :
    r (a * b) = r a * r b := by
  have key : ∀ {n m : ℕ} (e : m = n) (ρ : DworkFamily.St.Rep p n),
      ArtinGalois.BMid.castRepDimension e ρ (a * b) = ArtinGalois.BMid.castRepDimension e ρ a * ArtinGalois.BMid.castRepDimension e ρ b → ρ (a * b) = ρ a * ρ b := by
    intro n m e ρ; subst e; exact id
  exact key hL.rank r ((DeterminantWeightDivisibility.bel' hL).2.1.1 a ha b hb)

theorem wd_at (hk : IsGround C k) (hL : Linked C k w ι f r) {g : 𝔾 p} (hg : g ∈ C.B.LimitFieldOfE) (hm : C.Moves g) :
    ∃ rW, PadicHodge.IsWeilDeligneRepOf (H C k (toAbsoluteGalois p g)) (at' C r g) rW 0 := by
  obtain ⟨g₁, hg₁, hm₁, -, rW, w₁, -⟩ := hL.v1
  obtain ⟨s₂, a₂⟩ := hk.places g₁ hg₁ hm₁.1
  obtain ⟨s₁, a₁⟩ := hk.places g hg hm.1
  let t := s₁⁻¹ * s₂
  let a : 𝔾 p := (C.B.dec₀ s₂ * g₁)⁻¹ * (C.B.dec₀ s₁ * g)
  have ha : toAbsoluteGalois p a ∈ DworkFamily.St.Gal k := mul_mem (inv_mem a₂) a₁
  have e : ∀ γ, C.B.toZ.loc (toAbsoluteGalois p g) γ = (toAbsoluteGalois p a)⁻¹ * C.B.toZ.loc (toAbsoluteGalois p g₁) (t⁻¹ * γ * t) * toAbsoluteGalois p a := fun γ => by
    rw [← DeterminantWeightDivisibility.toAbsoluteGalois_decomposition_eq_loc, ← DeterminantWeightDivisibility.toAbsoluteGalois_decomposition_eq_loc, ← map_inv, ← map_mul, ← map_mul]
    refine congrArg _ ?_
    simp only [L.Base.dec_apply, a, t, map_mul, map_inv]
    group
  rw [CrystallineCharacter₂.localGaloisGroup_eq] at w₁
  have mx : ∀ γ ∈ H C k (toAbsoluteGalois p g), t⁻¹ * γ * t ∈ H C k (toAbsoluteGalois p g₁) := fun γ m => by
    have := mul_mem (mul_mem ha (CrystallineCharacter₂.mem_H.1 m)) (inv_mem ha)
    rw [e] at this
    refine CrystallineCharacter₂.mem_H.2 ?_
    simpa [mul_assoc] using this
  refine ⟨_, ((PadicHodge.local_admissibility_laws p).res _ _ _ _ (at' C r g) (r (toAbsoluteGalois p a)⁻¹) t (CrystallineCharacter₂.open_H _) mx fun γ m => ?_).2.2.2.2 _ _ w₁⟩
  have inv : (r (toAbsoluteGalois p a)⁻¹)⁻¹ = r (toAbsoluteGalois p a) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← r_mul hL (inv_mem ha) ha, inv_mul_cancel]
    have h1 := r_mul hL (one_mem (DworkFamily.St.Gal k)) (one_mem _)
    rw [one_mul] at h1
    exact left_eq_mul.1 h1
  rw [inv]
  simp only [at', DeterminantWeightDivisibility.toAbsoluteGalois_decomposition_eq_loc, e γ]
  rw [r_mul hL (mul_mem (inv_mem ha) (CrystallineCharacter₂.mem_H.1 (mx γ m))) ha, r_mul hL (inv_mem ha) (CrystallineCharacter₂.mem_H.1 (mx γ m))]

theorem exists_chi (hk : IsGround C k) (hw : 2 * (p ^ 2 - 1) ∣ w) (hp : p < C.N) (hL : Linked C k w ι f r)
    (T : FiniteOrderCharacterData D) : ∃ χ, TwChar C k r χ := by
  obtain ⟨M, M0, hψ⟩ := CrystallineCharacter₂.unitCharacter_finite_order T hL
  have pp : p.Prime := Fact.out
  have hN : ¬p ∣ 2 * C.N := fun d => by
    have h7 := C.B.seven_le
    rcases pp.dvd_mul.1 d with d | d
    · have := Nat.le_of_dvd two_pos d; omega
    · have := ((Nat.prime_dvd_prime_iff_eq pp C.prime).1 d)
      change p < 2 * C.b + 1 at hp
      omega
  obtain ⟨i, m, e, hM, hm, h2, he⟩ := exists_exp pp M0 hN
  refine ⟨χ T e, fun a ha b hb => chi_mul T hL e ha hb, chi_cont T hL e,
    ⟨p ^ i, pow_pos pp.pos i, fun g hg => chi_pow T hM he hψ hg⟩, fun g hg => ?_, fun P hP off g hg => ?_,
    fun g hg hs s m0 hd => ?_, fun g _ => chi_cdual T e g, fun g hg hmv => ?_⟩
  · exact near_one (i := i) (by rw [← Units.val_pow_eq_pow_val, chi_pow T hM he hψ hg, Units.val_one])
  · have z : ψu T g = 1 := Units.ext ((CrystallineCharacter₂.unitCharacter_val T g).trans (FiniteOrderTwistCharacter.psi_off T hL hP off hg))
    have hg' : cj g ∈ WeilDeligneTheory.LocalInertiaGroup k (ConjugateSelfDualDeterminant.cI P) := ⟨galoisConj_mem_inertia_conjIdeal hg.1, ConjugateSelfDualDeterminant.conj_mem hg.2⟩
    have z' : ψu T (cj g) = 1 := Units.ext ((CrystallineCharacter₂.unitCharacter_val T _).trans
      (FiniteOrderTwistCharacter.psi_off T hL (ConjugateSelfDualDeterminant.conjIdeal_isMaximal hP) (mt ConjugateSelfDualDeterminant.natCast_mem_conjIdeal.1 off) hg'))
    rw [χ, z, z', div_one, one_pow]
  · have hs' : s ∈ H C k (toAbsoluteGalois p g) := CrystallineCharacter₂.localGaloisGroup_eq (k := k) g ▸ m0
    rw [DeterminantWeightDivisibility.toAbsoluteGalois_decomposition_eq_loc]
    exact (twistingCharacter_pow_on_inertia T hk hw hL hM hm h2 hψ _ hs' hd).2 (CrystallineCharacter₂.psi_seven T hL hg hs m0 hd)
  · obtain ⟨rW, hW⟩ := wd_at hk hL hg hmv
    let G := toAbsoluteGalois p g
    let c : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ := fun s => χ T e (C.B.toZ.loc G s)
    have cl : Continuous fun s => C.B.toZ.loc G s := (C.B.toZ.locHom G).continuous
    have lm : ∀ a b : PadicHodge.Γ p, C.B.toZ.loc G (a * b) = C.B.toZ.loc G a * C.B.toZ.loc G b := map_mul (C.B.toZ.locHom G)
    have cm : ∀ a ∈ H C k G, ∀ b ∈ H C k G, c (a * b) = c a * c b := fun a ha b hb => by
      simp only [c, lm]; exact chi_mul T hL e (CrystallineCharacter₂.mem_H.1 ha) (CrystallineCharacter₂.mem_H.1 hb)
    have cc : ContinuousOn (fun s => (c s : PadicHodge.Qp p)) (H C k G) := (chi_cont T hL e).comp cl.continuousOn fun _ => id
    have et : ∀ s ∈ H C k G, (at' C (twist r (χ T e)) g s).val = (c s : PadicHodge.Qp p) • (at' C r g s).val := fun s _ => by
      simp only [at', twist, DeterminantWeightDivisibility.toAbsoluteGalois_decomposition_eq_loc, Units.val_mul, c, G]
      rw [Algebra.smul_def]
      rfl
    have cp : ∀ s ∈ H C k G, c s ^ p ^ i = 1 := fun s hs => chi_pow T hM he hψ (CrystallineCharacter₂.mem_H.1 hs)
    have W := Loc.wd_twist hW c cm cc (pow_pos pp.pos i) cp et
    rw [DetUnr, CrystallineCharacter₂.localGaloisGroup_eq]
    refine ⟨_, W, ?_⟩
    let d : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ := fun s => c s ^ C.N / ψu T (C.B.toZ.loc G s)
    refine Loc.det_unr W (CrystallineCharacter₂.crys_theta T G) d (fun a ha b hb => ?_) ?_ (Nat.mul_pos (pow_pos pp.pos i) M0) ?_ ?_ ?_
    · simp only [d, cm a ha b hb, mul_pow, lm]
      rw [show ψu T (C.B.toZ.loc G a * C.B.toZ.loc G b) = _ from CrystallineCharacter₂.unitCharacter_mul T hL (CrystallineCharacter₂.mem_H.1 ha) (CrystallineCharacter₂.mem_H.1 hb)]
      exact mul_div_mul_comm _ _ _ _
    · simp only [d, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
      exact (cc.pow _).div ((CrystallineCharacter₂.continuousOn_unitCharacter T hL).comp cl.continuousOn fun _ => id) fun s _ => Units.ne_zero _
    · intro s hs
      rw [div_pow, ← pow_mul, mul_left_comm, pow_mul, cp s hs, one_pow, mul_comm (p ^ i) M, pow_mul,
        hψ _ (CrystallineCharacter₂.mem_H.1 hs), one_pow, div_one]
    · intro s hs hd
      simp only [d, c, (twistingCharacter_pow_on_inertia T hk hw hL hM hm h2 hψ G hs hd).1, div_self']
    · intro s hs
      refine Units.ext ?_
      change (at' C (twist r (χ T e)) g s).val.det = _
      rw [et s hs, Matrix.det_smul, Fintype.card_fin]
      simp only [d, ψu, at', DeterminantWeightDivisibility.toAbsoluteGalois_decomposition_eq_loc, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val,
        Matrix.GeneralLinearGroup.val_det_apply, G]
      field_simp

end ArtinAllFieldsProofs.DeterminantTwistingCharacter.TwistingCharacterExistence₂
