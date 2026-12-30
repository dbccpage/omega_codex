import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.AutomorphismOnPlaces

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.DescentDualInvariance
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
open ArtinGalois.Fam
open ArtinGaloisProofs.DescentsExistUnique

variable {B : Base} {D : Datum B} (A : F0 D) {η : A.Wax →* (Ql B.p)ˣ} {K : Fld} [NumberField K]

def IsDescentAlmostEverywhere (η : A.Wax →* (Ql B.p)ˣ) (K : Fld) [NumberField K] (φ : RamanujanSelberg.G K D.N → ℂ) : Prop :=
  ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, ∀ P f a, Lies P w → IsFrob K P f → RamanujanSelberg.Sat w φ a →
    B.iC.symm a.prod = (J A η f⁻¹).val.det ∧
    hp B (a.map (· ^ (if A.ω f = 1 then 1 else 2))) = ((J A η f⁻¹).val ^ (if A.ω f = 1 then 1 else 2)).charpolyRev

theorem omega_conj (hK : A.Mid K) {g f : AbsGaloisRat} (hg : g ∈ Gal D.F) (hf : f ∈ Gal K) : A.ω (g * f * g⁻¹) = A.ω f := by
  have hF := mid_le_F A hK hf
  rw [A.ωmul _ (mul_mem hg hF) _ (inv_mem hg), A.ωmul _ hg _ hF, omega_inv A hg]
  rcases A.ωpm g with e | e <;> simp [e]

theorem ae_twist (hη : A.Ari η) (hK : A.Mid K) {g : AbsGaloisRat} (hgF : g ∈ Gal D.F) (hg : PreservesSubfield K g) {φ φ' : RamanujanSelberg.G K D.N → ℂ}
    (c : IsAlmostSphericalCuspForm φ) (c' : IsAlmostSphericalCuspForm φ') (h : IsDescentAlmostEverywhere A η K φ)
    (rel : ∀ᶠ w in cofinite, ∀ P w' a, Lies P w → Lies (g • P) w' → RamanujanSelberg.Sat w φ a →
      RamanujanSelberg.Sat w' φ' (if g ∈ Gal B.E then a else a.map (·⁻¹))) : IsDescentAlmostEverywhere A η K φ' := by
  filter_upwards [hg.ev_mv (h.and ((show ∀ᶠ w in cofinite, ∃ a, RamanujanSelberg.Sat w φ a from c.2).and rel))] with w' u P f' a' hP hf' ha'
  have l : Lies (g⁻¹ • P) (hg.inv.mv w') := hg.inv.mv_lies hP
  obtain ⟨u1, ⟨a, ha⟩, u3⟩ := u P hP _ l
  have t := u3 _ w' a l (by rwa [smul_inv_smul]) ha
  have ea : a' = if g ∈ Gal B.E then a else a.map (·⁻¹) := ArtinGaloisProofs.WeakTransferDataEquality.sat_unique c'.1.ne ha' t
  have hf : IsFrob K (g⁻¹ • P) (g⁻¹ * f' * g) := by simpa using hg.inv.frob hf'
  set f := g⁻¹ * f' * g with hfd
  obtain ⟨d1, d2⟩ := u1 _ f a l hf ha
  have ef : f' = g * f * g⁻¹ := by rw [hfd]; group
  have hw : A.ω f' = A.ω f := by rw [ef]; exact omega_conj A hK hgF hf.1
  set e := (if A.ω f = 1 then 1 else 2) with he
  have hk : f⁻¹ ∈ Gal D.kF := mem_gal_kF_of_mid A hK (inv_mem hf.1)
  have hk' : f'⁻¹ ∈ Gal D.kF := mem_gal_kF_of_mid A hK (inv_mem hf'.1)
  have ef' : f'⁻¹ = g * f⁻¹ * g⁻¹ := by rw [ef]; group
  have efe : f'⁻¹ ^ e = g * f⁻¹ ^ e * g⁻¹ := by rw [ef', conj_pow]
  have c1 := det_eq (charpoly_conj A hη hgF hk)
  have ce := charpolyRev_eq_of_charpoly_eq (charpoly_conj A hη hgF (pow_mem hk e))
  rw [← ef'] at c1
  rw [← efe] at ce
  rw [hw, ← he, ← indRep_pow A hη hk' e, c1, ce]
  rw [← indRep_pow A hη hk e] at d2
  have z := ArtinGaloisProofs.WeakTransferDataEquality.sat_zero c.1.ne ha
  by_cases hE : g ∈ Gal B.E
  · rw [if_pos hE] at ea
    rw [if_pos hE, if_pos hE, ea]
    exact ⟨d1, d2⟩
  · rw [if_neg hE] at ea
    rw [if_neg hE, if_neg hE, ea]
    refine ⟨?_, ?_⟩
    · rw [Multiset.prod_map_inv, Multiset.map_id', map_inv₀, d1, J_inv A hη hk, Matrix.coe_units_inv,
        Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    · have z' := zero_notMem_pow z e
      rw [show (a.map (·⁻¹)).map (· ^ e) = (a.map (· ^ e)).map (·⁻¹) by
          simp [Multiset.map_map, Function.comp_def, inv_pow],
        J_inv A hη (pow_mem hk e)]
      exact hp_inv z' _ d2

theorem baseChange_of_isDescentAlmostEverywhere (hη : A.Ari η) {K' : Fld} [NumberField K'] (hK : A.Mid K) (le : K ≤ K')
    (mem : ∀ g, g ∈ Gal K' ↔ g ∈ Gal K ∧ A.ω g = 1) {φ : RamanujanSelberg.G K D.N → ℂ} {φ'' : RamanujanSelberg.G K' D.N → ℂ}
    (c : IsAlmostSphericalCuspForm φ) (h : IsDescentAlmostEverywhere A η K φ) (c'' : IsAlmostSphericalCuspForm φ'') (h'' : IsDescentAlmostEverywhere A η K' φ'') : IsCuspidalBaseChange₃ φ φ'' := by
  refine ⟨c.1, c''.1, c.2, c''.2, ?_⟩
  filter_upwards [ev_up (K' := K') h, h'', c''.2, step (K' := K') le] with w' u1 u2 hs hst w d a hd ha
  obtain ⟨P, hPm, hP', hP⟩ := hd.1
  have l : Lies P w := ⟨hPm, hP⟩
  have l' : Lies P w' := ⟨hPm, hP'⟩
  obtain ⟨f, hf⟩ := ex_frob l
  obtain ⟨a'', ha''⟩ := hs
  set e := (if A.ω f = 1 then 1 else 2) with he
  have hfF := mid_le_F A hK hf.1
  have cases2 : e = 1 ∧ f ∈ Gal K' ∨ e = 2 ∧ f ∉ Gal K' ∧ f ^ 2 ∈ Gal K' := by
    rcases A.ωpm f with w1 | w1
    · exact Or.inl ⟨by simp [he, w1], (mem f).2 ⟨hf.1, w1⟩⟩
    · refine Or.inr ⟨by simp [he, w1], fun x => ?_, (mem _).2 ⟨pow_mem hf.1 2, ?_⟩⟩
      · have := ((mem f).1 x).2
        omega
      · rw [pow_two, A.ωmul f hfF f hfF, w1]; norm_num
  obtain ⟨q, hf'⟩ := hst P l' f hf e cases2
  have de := ovDeg_lies hd l l' q
  obtain ⟨-, p1⟩ := u1 P w l' l P f a l hf ha
  obtain ⟨-, p2⟩ := u2 P (f ^ e) a'' l' hf' ha''
  rw [if_pos ((mem _).1 hf'.1).2] at p2
  simp only [pow_one, Multiset.map_id'] at p2
  rw [← he] at p1
  rw [← inv_pow, indRep_pow A hη (mem_gal_kF_of_mid A hK (inv_mem hf.1)), ← p1] at p2
  rw [de, ← hp_inj (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero c''.1.ne ha'') (zero_notMem_pow (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero c.1.ne ha) e) p2]
  exact ha''

theorem uniq_ae [CanP] (hI : AutomorphicInputs) (hd : DescentsExistUnique) (hη : A.Ari η) (hK : A.Mid K) {φ φ' : RamanujanSelberg.G K D.N → ℂ}
    (c : IsAlmostSphericalCuspForm φ) (c' : IsAlmostSphericalCuspForm φ') (h : IsDescentAlmostEverywhere A η K φ) (h' : IsDescentAlmostEverywhere A η K φ') :
    ∀ᶠ w in cofinite, ∀ a a', RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w φ' a' → a = a' := by
  by_cases hω : ∀ g ∈ Gal K, A.ω g = 1
  · filter_upwards [h, h'] with w u u' a a' ha ha'
    obtain ⟨P, hP⟩ := exists_lies w
    obtain ⟨f, hf⟩ := ex_frob hP
    have p1 := (u P f a hP hf ha).2
    have p2 := (u' P f a' hP hf ha').2
    rw [if_pos (hω f hf.1)] at p1 p2
    simp only [pow_one, Multiset.map_id'] at p1 p2
    exact hp_inj (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero c.1.ne ha) (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero c'.1.ne ha') (p1.trans p2.symm)
  · push Not at hω
    obtain ⟨s, hs, hs1⟩ := hω
    have hs2 : A.ω s = -1 := (A.ωpm s).resolve_left hs1
    obtain ⟨K', nf, hK', cyc, mem⟩ := ex_quad A hK hs hs2
    obtain ⟨φ'', d''⟩ := (hd B D A η hη K' hK').1
    have b1 := baseChange_of_isDescentAlmostEverywhere A hη hK cyc.1 mem c h (of_descE A d'') d''.2.2
    have b2 := baseChange_of_isDescentAlmostEverywhere A hη hK cyc.1 mem c' h' (of_descE A d'') d''.2.2
    have := tc A hK
    have hsK : s ∉ Gal K' := fun x => hs1 ((mem s).1 x).2
    have hker : ∀ g : Gal K, omegaCharacter A hK g = 1 ↔ g.1 ∈ Gal K' := fun g => by
      rw [omegaCharacter_eq_one, mem]; exact ⟨fun x => ⟨g.2, x⟩, fun x => x.2⟩
    have hN : 0 < D.N := Nat.pos_of_ne_zero (p_ne B)
    obtain ⟨i, hi⟩ := (hI.bc K K' cyc.1 2 s (omegaCharacter A hK) Nat.prime_two cyc hs hsK hker D.N hN).2.2.1 φ φ' φ'' b1 b2
    filter_upwards [h, h', hi] with w u u' t a a' ha ha'
    obtain ⟨P, hP⟩ := exists_lies w
    obtain ⟨f, hf⟩ := ex_frob hP
    have ta := t P ⟨f, hf.1⟩ a hP hf ha
    have ea : a' = a.map (· * (((omegaCharacter A hK ^ i) ⟨f, hf.1⟩⁻¹ : ℂˣ) : ℂ)) := ArtinGaloisProofs.WeakTransferDataEquality.sat_unique c'.1.ne ha' ta
    have val : ((omegaCharacter A hK ^ i) ⟨f, hf.1⟩⁻¹ : ℂˣ) = (if A.ω f⁻¹ = 1 then (1 : ℂˣ) else -1) ^ i := rfl
    rw [val, omega_inv A (mid_le_F A hK hf.1)] at ea
    have one : ((((if A.ω f = 1 then (1 : ℂˣ) else -1) ^ i : ℂˣ)) : ℂ) = 1 := by
      rcases A.ωpm f with w1 | w1
      · simp [w1]
      · rcases Nat.even_or_odd i with ev | od
        · simp [w1, ev.neg_one_pow]
        · exfalso
          simp only [w1, show ((-1 : ℤ) = 1) ↔ False by decide, if_false, Units.val_pow_eq_pow_val, Units.val_neg,
            Units.val_one, od.neg_one_pow] at ea
          have e1 := (u P f a hP hf ha).1
          have e2 := (u' P f a' hP hf ha').1
          rw [ea, prod_map_neg, ha.1, (show Odd D.N from ⟨B.b, B.hp⟩).neg_one_pow, map_mul, map_neg, map_one, ← e1] at e2
          have z : B.iC.symm a.prod = 0 := CharZero.eq_neg_self_iff.1 (by linear_combination -e2)
          exact ArtinGaloisProofs.WeakTransferDataEquality.sat_zero c.1.ne ha (Multiset.prod_eq_zero_iff.1 (by simpa using z))
    rw [one] at ea
    simpa using ea.symm

end ArtinGaloisProofs.DescentDualInvariance
