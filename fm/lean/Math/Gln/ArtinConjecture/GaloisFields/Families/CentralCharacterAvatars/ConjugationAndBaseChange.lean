import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.PolarizationStatements
import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.SpecializationLeviOperators
import Gln.ArtinConjecture.GaloisFields.Families.Polarisation.Main
import Gln.ArtinConjecture.GaloisFields.Families.Polarization.EulerPolynomials
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.Matching
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8p_cen
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine IsFrob Rep IsRep qN)
open ArtinGalois.Fam ArtinGalois.Fam.F8_pol

variable {p : ℕ} [Fact p.Prime] {K K' : Fld}

theorem rep_one {ρ : Rep p 1} (h : IsRep K ρ) : ρ 1 = 1 := by
  have e := h.1 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at e
  exact left_eq_mul.1 e

theorem rep_inv {ρ : Rep p 1} (h : IsRep K ρ) {x : AbsGaloisRat} (hx : x ∈ Gal K) : ρ x⁻¹ = (ρ x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.1 _ (inv_mem hx) _ hx, inv_mul_cancel, rep_one h])

theorem gl_ext {R : Type} [CommRing R] {a b : GL (Fin 1) R} (h : a.val 0 0 = b.val 0 0) : a = b :=
  Units.ext (Matrix.ext fun i j => by rwa [Subsingleton.elim i 0, Subsingleton.elim j 0])

theorem m_mul {R : Type} [CommRing R] (a b : Matrix (Fin 1) (Fin 1) R) : (a * b) 0 0 = a 0 0 * b 0 0 := by
  simp [Matrix.mul_apply]

theorem m_pow {R : Type} [CommRing R] (a : Matrix (Fin 1) (Fin 1) R) (d : ℕ) : (a ^ d) 0 0 = a 0 0 ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, pow_succ, m_mul, ih]

theorem dense [NumberField K] {r : Rep p 1} (hr : IsRep K r) {Q : RamanujanSelberg.Pl K → Prop} (hQ : ∀ᶠ w in cofinite, Q w)
    (h : ∀ w P f, Q w → Lies P w → IsFrob K P f → r f = 1) : ∀ x ∈ Gal K, r x = 1 := by
  intro x hx
  obtain ⟨B, hB⟩ := ArtinGaloisProofs.b1_b91.ev_off hQ
  refine gl_ext (eq_of_forall_dist_le fun ε hε => ?_)
  rw [Units.val_one, Matrix.one_apply_eq]
  have h0 : {g : AbsGaloisRat | dist ((r g).val 0 0) 1 < ε} ∈ nhdsWithin (1 : AbsGaloisRat) (Gal K : Set AbsGaloisRat) := by
    have hc : ContinuousWithinAt (fun g : AbsGaloisRat => (r g).val 0 0) (Gal K) 1 :=
      ContinuousAt.comp_continuousWithinAt (g := fun m : Matrix (Fin 1) (Fin 1) (Ql p) => m 0 0) (f := fun g => (r g).val)
        ((continuous_apply 0).comp (continuous_apply 0)).continuousAt (hr.2 1 (one_mem _))
    refine hc.tendsto.eventually (Metric.ball_mem_nhds _ hε) |>.mono fun g hg => ?_
    simpa [rep_one hr] using hg
  obtain ⟨U, hU, hU1, hUs⟩ := mem_nhdsWithin.1 h0
  obtain ⟨E₀, hE₀, hE₀U⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb U).1 (hU.mem_nhds hU1)
  haveI := hE₀
  haveI : FiniteDimensional ℚ (K ⊔ E₀ : Fld) := IntermediateField.finiteDimensional_sup K E₀
  let N : Fld := IntermediateField.normalClosure ℚ (K ⊔ E₀ : Fld) Qb
  have hMN : K ⊔ E₀ ≤ N := IntermediateField.le_normalClosure _
  have hN : CharactersWithLocalConditions.GalOver K N := ⟨le_sup_left.trans hMN, fun g _ h hh => CharactersWithLocalConditions.mem_Gal.2 fun y hy => by
    show g (h (g⁻¹ y)) = y
    have : g⁻¹ y ∈ N := (IntermediateField.normal_iff_forall_map_le'.1 inferInstance g⁻¹) ⟨y, hy, rfl⟩
    rw [CharactersWithLocalConditions.mem_Gal.1 hh _ this]
    exact g.apply_symm_apply y⟩
  obtain ⟨P, hP, hoff, -, f, hf, hd⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ K N inferInstance hN x hx (B.filter Nat.Prime)
    fun q hq => (Finset.mem_filter.1 hq).2
  have hr1 := h (TotallyRealModularity.pl K P hP) P f (hB P hP fun q hq hqp => hoff q (Finset.mem_filter.2 ⟨hq, hqp⟩)) ⟨hP, rfl⟩ hf
  have hdN : f⁻¹ * x ∈ Gal N := hd
  have hdK : f⁻¹ * x ∈ Gal K := IntermediateField.fixingSubgroup_antitone hN.1 hdN
  have e : r x = r (f⁻¹ * x) := by
    conv_lhs => rw [← mul_inv_cancel_left f x, hr.1 _ hf.1 _ hdK, hr1, one_mul]
  rw [e]
  exact (hUs ⟨hE₀U (IntermediateField.fixingSubgroup_antitone (le_sup_right.trans hMN) hdN), hdK⟩).le

theorem qN_eq_absNorm_of_lies [NumberField K] {P : Ideal Zb} {w : RamanujanSelberg.Pl K} (h : Lies P w) : qN K P = Ideal.absNorm w.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← h.2]
  rfl

theorem smul_eq (g : AbsGaloisRat) (P : Ideal Zb) (y : Zb) : g • y ∈ g • P ↔ y ∈ P := Ideal.smul_mem_pointwise_smul_iff

theorem frob_conj [NumberField K] {g : AbsGaloisRat} (hg : ∀ x ∈ K, g x ∈ K) {P : Ideal Zb} {w u : RamanujanSelberg.Pl K}
    (hP : Lies P w) (hu : Lies (g • P) u) {f : AbsGaloisRat} (hf : IsFrob K P f) : IsFrob K (g • P) (g * f * g⁻¹) := by
  refine ⟨ArtinGaloisProofs.F8_pol.conj_mem hg hf.1, fun x => ?_⟩
  have hq : qN K (g • P) = qN K P := by rw [qN_eq_absNorm_of_lies hu, qN_eq_absNorm_of_lies hP, ArtinGaloisProofs.F8_pol.lies_norm hg hP hu]
  have e := (smul_eq g P _).2 (hf.2 (g⁻¹ • x))
  rw [smul_sub, smul_pow', smul_inv_smul] at e
  rwa [hq, mul_smul, mul_smul]

theorem frob_pow {P : Ideal Zb} {f : AbsGaloisRat} (hf : IsFrob K P f) :
    ∀ (d : ℕ) (x : Zb), f ^ d • x - x ^ qN K P ^ d ∈ P := by
  intro d
  induction d with
  | zero => intro x; simp
  | succ d ih =>
    intro x
    rw [pow_succ f, mul_smul]
    have h2 : (f • x) ^ (qN K P ^ d) - x ^ (qN K P ^ (d + 1)) ∈ P := by
      rw [pow_succ', pow_mul]
      exact Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) (hf.2 x)
    simpa using add_mem (ih (f • x)) h2

theorem isRep_of_isCentralCharacterAvatar {B : Base} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {ρ : Rep B.p 1} (h : IsCentralCharacterAvatar B φ ρ) :
    IsRep K ρ := by
  obtain ⟨φ1, h1, hz, sph, hrep, -⟩ := h
  exact hrep

theorem ne0 {B : Base} (ρ : Rep B.p 1) (x : AbsGaloisRat) : B.iC ((ρ x).val 0 0) ≠ 0 := by
  intro e
  have e1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) (Ql B.p) => M 0 0) (ρ x).mul_inv
  simp [Matrix.mul_apply, (map_eq_zero B.iC).1 e] at e1

theorem conj {B : Base} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {g : AbsGaloisRat} (hc : IsAlmostSphericalCuspForm φ)
    (hg : ∀ x ∈ K, g x ∈ K) (polarization_condition : PolSat g φ) {ρ : Rep B.p 1} (hρ : IsCentralCharacterAvatar B φ ρ) :
    ∀ x ∈ Gal K, ρ (g * x * g⁻¹) * ρ x = 1 := by
  have hr := isRep_of_isCentralCharacterAvatar hρ
  have hm : ∀ x ∈ Gal K, g * x * g⁻¹ ∈ Gal K := fun x hx => ArtinGaloisProofs.F8_pol.conj_mem hg hx
  let r : Rep B.p 1 := fun x => ρ (g * x * g⁻¹) * ρ x
  have hR : IsRep K r := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · show ρ (g * (a * b) * g⁻¹) * ρ (a * b) = ρ (g * a * g⁻¹) * ρ a * (ρ (g * b * g⁻¹) * ρ b)
      rw [show g * (a * b) * g⁻¹ = g * a * g⁻¹ * (g * b * g⁻¹) by group, hr.1 _ (hm a ha) _ (hm b hb),
        hr.1 _ ha _ hb]
      rw [mul_assoc (ρ (g * a * g⁻¹)), ← mul_assoc (ρ (g * b * g⁻¹)), ArtinGaloisProofs.F8_pol.glOne_mul_comm₂ (ρ (g * b * g⁻¹)) (ρ a),
        mul_assoc (ρ a), mul_assoc (ρ (g * a * g⁻¹))]
    · have hcj : Continuous fun x : AbsGaloisRat => g * x * g⁻¹ := by fun_prop
      exact ((hr.2.comp hcj.continuousOn hm).mul hr.2).congr fun x _ => Units.val_mul _ _
  have hav := ArtinGaloisProofs.FamilyPolarisation.prod_satake_eq_avatar_frobenius hc.1 hρ
  refine dense hR ((hc.2.and polarization_condition).and (hav.and (ArtinGaloisProofs.F8_pol.cof_image hg hav))) ?_
  rintro w P f ⟨⟨⟨a, ha⟩, hp⟩, h1, h2⟩ hP hf
  have hu : Lies (g • P) (TotallyRealModularity.pl K (g • P) (ArtinGaloisProofs.F8_pol.smul_max g hP.1)) := ⟨ArtinGaloisProofs.F8_pol.smul_max g hP.1, rfl⟩
  have e1 := h1 P f a hP hf ha
  have e2 := h2 P _ hP hu (g • P) (g * f * g⁻¹) _ hu (frob_conj hg hP hu hf) (hp P _ a hP hu ha)
  rw [Multiset.prod_map_inv', e1] at e2
  have e3 : r f⁻¹ = 1 := gl_ext (B.iC.injective (by
    show B.iC ((ρ (g * f⁻¹ * g⁻¹) * ρ f⁻¹).val 0 0) = B.iC ((1 : Matrix (Fin 1) (Fin 1) (Ql B.p)) 0 0)
    rw [Units.val_mul, m_mul, map_mul, show g * f⁻¹ * g⁻¹ = (g * f * g⁻¹)⁻¹ by group, ← e2,
      inv_mul_cancel₀ (ne0 ρ f⁻¹), Matrix.one_apply_eq, map_one]))
  have := rep_inv hR hf.1
  rw [e3] at this
  exact inv_eq_one.1 this.symm

theorem base {B : Base} [NumberField K] [NumberField K'] (hKK : K ≤ K') {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ}
    {φ' : RamanujanSelberg.G K' n → ℂ} (hbc : IsCuspidalBaseChange₃ φ φ') {ρ ρ' : Rep B.p 1} (hρ : IsCentralCharacterAvatar B φ ρ) (hρ' : IsCentralCharacterAvatar B φ' ρ') :
    ∀ x ∈ Gal K', ρ' x = ρ x := by
  letI := ArtinGaloisProofs.F8B_loc.alg hKK
  obtain ⟨hc, hc', hs, -, hb⟩ := hbc
  have hr := isRep_of_isCentralCharacterAvatar hρ
  have hr' := isRep_of_isCentralCharacterAvatar hρ'
  have hsub : Gal K' ≤ Gal K := IntermediateField.fixingSubgroup_antitone hKK
  let r : Rep B.p 1 := fun x => ρ' x * (ρ x)⁻¹
  have hR : IsRep K' r := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · show ρ' (a * b) * (ρ (a * b))⁻¹ = ρ' a * (ρ a)⁻¹ * (ρ' b * (ρ b)⁻¹)
      rw [hr'.1 _ ha _ hb, hr.1 _ (hsub ha) _ (hsub hb), mul_inv_rev, mul_assoc, mul_assoc,
        ArtinGaloisProofs.F8_pol.glOne_mul_comm₂ (ρ b)⁻¹, ← mul_assoc (ρ' b), ArtinGaloisProofs.F8_pol.glOne_mul_comm₂ (ρ' b)]
      simp [mul_assoc]
    · refine (hr'.2.mul ((hr.2.mono hsub).comp continuous_inv.continuousOn fun x hx => inv_mem hx)).congr
        fun x hx => ?_
      show (ρ' x * (ρ x)⁻¹).val = (ρ' x).val * (ρ x⁻¹).val
      rw [rep_inv hr (hsub hx), Units.val_mul]
  have hav := ArtinGaloisProofs.FamilyPolarisation.prod_satake_eq_avatar_frobenius hc hρ
  have hav' := ArtinGaloisProofs.FamilyPolarisation.prod_satake_eq_avatar_frobenius hc' hρ'
  intro x hx
  refine mul_inv_eq_one.1 (dense hR ((hb.and hav').and
    ((ArtinGaloisProofs.F8B_loc.ev_under hKK hav).and (ArtinGaloisProofs.F8B_loc.ev_under hKK hs))) ?_ x hx)
  rintro w' P f' ⟨⟨h1, h2⟩, h3, ⟨a, ha⟩⟩ hP hf'
  obtain ⟨d, hd⟩ := ArtinGaloisProofs.F8_pol.liesOver_degree_under hKK w'
  have hPw := ArtinGaloisProofs.F8_pol.under_lies hKK hP
  obtain ⟨f, hf⟩ := ArtinGaloisProofs.DescentsExistUnique.ex_frob hPw
  have e := h3 P f a hPw hf ha
  have e' := h2 P f' _ hP hf' (h1 _ d a hd ha)
  have hq : qN K' P = qN K P ^ d := by rw [qN_eq_absNorm_of_lies hP, qN_eq_absNorm_of_lies hPw, hd.2]
  have hpw : f ^ d ∈ Gal K := pow_mem hf.1 d
  have hiK : f' * (f ^ d)⁻¹ ∈ Gal K := mul_mem (hsub hf'.1) (inv_mem hpw)
  have hi : ∀ x : Zb, (f' * (f ^ d)⁻¹) • x - x ∈ P := fun x => by
    have a1 := hf'.2 ((f ^ d)⁻¹ • x)
    have a2 := frob_pow hf d ((f ^ d)⁻¹ • x)
    rw [smul_inv_smul] at a2
    rw [hq] at a1
    simpa [mul_smul] using sub_mem a1 a2
  have hfi : IsFrob K P (f * (f' * (f ^ d)⁻¹)) := by
    refine ⟨mul_mem hf.1 hiK, fun x => ?_⟩
    rw [mul_smul]
    have a1 := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ (qN K P)) (hi x)
    simpa using add_mem (hf.2 ((f' * (f ^ d)⁻¹) • x)) a1
  have e2 : ρ (f * (f' * (f ^ d)⁻¹))⁻¹ = ρ f⁻¹ :=
    gl_ext (B.iC.injective ((h3 P _ a hPw hfi ha).symm.trans e))
  have e3 : ρ (f' * (f ^ d)⁻¹)⁻¹ = 1 := by
    rw [mul_inv_rev f, hr.1 _ (inv_mem hiK) _ (inv_mem hf.1)] at e2
    exact mul_eq_right.1 e2
  have hpow : ∀ m : ℕ, ρ (f⁻¹ ^ m) = ρ f⁻¹ ^ m := fun m => by
    induction m with
    | zero => simp [rep_one hr]
    | succ m ih => rw [pow_succ, pow_succ, hr.1 _ (pow_mem (inv_mem hf.1) m) _ (inv_mem hf.1), ih]
  have e4 : ρ f'⁻¹ = ρ f⁻¹ ^ d := by
    rw [show f'⁻¹ = f⁻¹ ^ d * (f' * (f ^ d)⁻¹)⁻¹ by rw [inv_pow]; group,
      hr.1 _ (pow_mem (inv_mem hf.1) d) _ (inv_mem hiK), e3, mul_one, hpow]
  have e5 : ρ' f'⁻¹ = ρ f'⁻¹ := gl_ext (B.iC.injective (by
    rw [← e', Multiset.prod_map_pow, Multiset.map_id', e, e4, Units.val_pow_eq_pow_val,
      m_pow, map_pow]))
  show ρ' f' * (ρ f')⁻¹ = 1
  rw [rep_inv hr' hf'.1, rep_inv hr (hsub hf'.1), inv_inj] at e5
  rw [e5, mul_inv_cancel]

end ArtinGaloisProofs.F8p_cen

theorem ArtinGalois.Fam.F8_pol.cenConj_holds : ArtinGalois.Fam.F8_pol.CenConj := by
  unfold ArtinGalois.Fam.F8_pol.CenConj
  intro B K _ n φ g _ _ hc hg polarization_condition ρ hρ
  exact ArtinGaloisProofs.F8p_cen.conj hc hg polarization_condition hρ

theorem ArtinGalois.Fam.F8_pol.centralAvatarBaseChange_holds : ArtinGalois.Fam.F8_pol.CentralAvatarBaseChange := by
  unfold ArtinGalois.Fam.F8_pol.CentralAvatarBaseChange
  intro B K K' _ _ _ n φ φ' _ _ _ hreach hbc ρ ρ' hρ hρ'
  exact ArtinGaloisProofs.F8p_cen.base (ArtinGaloisProofs.F8_pol.reach_le hreach) hbc hρ hρ'
