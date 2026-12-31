import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PowerPolynomials
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.QuadraticStep

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.DescentsExistUnique
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
open ArtinGalois.Fam
open ArtinGalois.Fam.DescentsExistUnique (Good QuadraticDescentExists DescentUniqueUpToSpan)

variable {B : Base} {D : Datum B} (A : F0 D) {η : A.Wax →* (Ql B.p)ˣ}

theorem p_ne (B : Base) : B.p ≠ 0 := by have := B.h7; omega

theorem ite_omega_eq_one_or_two (f : AbsGaloisRat) : (if A.ω f = 1 then (1 : ℕ) else 2) = 1 ∨ (if A.ω f = 1 then (1 : ℕ) else 2) = 2 := by
  split <;> simp

theorem of_descE {K : Fld} [NumberField K] {φ : RamanujanSelberg.G K D.N → ℂ} (h : A.IsDescE η K φ) : IsAlmostSphericalCuspForm φ := by
  obtain ⟨w, hw⟩ := exists_place_of_eventually_cofinite (ev_off (K := K) B.p (p_ne B))
  exact ⟨h.1, (h.2.1 w hw).1⟩

theorem mem_gal_kF_of_mid {K : Fld} (hK : A.Mid K) {g : AbsGaloisRat} (hg : g ∈ Gal K) : g ∈ Gal D.kF :=
  IntermediateField.fixingSubgroup_antitone hK.1.1 hg

theorem descE_of_good (hη : A.Ari η) {K : Fld} [NumberField K] (hK : A.Mid K) {φ : RamanujanSelberg.G K D.N → ℂ}
    (h : Good A η K φ) : A.IsDescE η K φ := by
  refine ⟨h.1.1, fun w hw => ?_, ?_⟩
  · obtain ⟨a, ψ, h1, h2, h3⟩ := (h.2 w hw).1
    exact ⟨h.1.2, ψ, h1, h2, a, h3⟩
  · filter_upwards [ev_off (K := K) B.p (p_ne B)] with w hw P f a hP hf ha
    obtain ⟨h1, h2⟩ := (h.2 w hw).2 P f a hP hf (satAt_of_sat h.1 ha)
    exact ⟨h1, h2.trans (pol_pow A hη (mem_gal_kF_of_mid A hK (inv_mem hf.1)) _)⟩

theorem zero_notMem_pow {a : Multiset ℂ} (h : (0 : ℂ) ∉ a) (e : ℕ) : (0 : ℂ) ∉ a.map (· ^ e) := by
  intro h0
  obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 h0
  exact h (eq_zero_of_pow_eq_zero hx0 ▸ hx)

theorem baseChange_of_omega_trivial (hη : A.Ari η) {K K' : Fld} [NumberField K] [NumberField K'] (hK : A.Mid K) (le : K ≤ K')
    (mem : ∀ g, g ∈ Gal K' ↔ g ∈ Gal K ∧ A.ω g = 1) {φ : RamanujanSelberg.G K D.N → ℂ} {φ'' : RamanujanSelberg.G K' D.N → ℂ}
    (h : A.IsDescE η K φ) (h'' : A.IsDescE η K' φ'') : IsCuspidalBaseChange₃ φ φ'' := by
  have c := of_descE A h
  have c'' := of_descE A h''
  refine ⟨c.1, c''.1, c.2, c''.2, ?_⟩
  filter_upwards [ev_up (K' := K') h.2.2, h''.2.2, c''.2, step (K' := K') le] with w' u1 u2 hs hst w d a hd ha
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
  have z := zero_notMem_pow (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero c.1.ne ha) e
  have z'' := ArtinGaloisProofs.WeakTransferDataEquality.sat_zero c''.1.ne ha''
  rw [de, ← hp_inj z'' z p2]
  exact ha''

theorem prod_map_neg (a : Multiset ℂ) : (a.map (· * (-1 : ℂ))).prod = (-1) ^ a.card * a.prod := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ]; ring

theorem uniq_holds (hI : AutomorphicInputs) (hd : QuadraticDescentExists) : DescentUniqueUpToSpan := by
  intro B D A η hη K _ hK φ φ' h h'
  have c := of_descE A h
  have c' := of_descE A h'
  refine sp_eq c c' ?_
  by_cases hω : ∀ g ∈ Gal K, A.ω g = 1
  · filter_upwards [h.2.2, h'.2.2] with w u u' a a' ha ha'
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
    obtain ⟨φ'', g''⟩ := hd B D A η hη K' hK'
    have d'' := descE_of_good A hη hK' g''
    have b1 := baseChange_of_omega_trivial A hη hK cyc.1 mem h d''
    have b2 := baseChange_of_omega_trivial A hη hK cyc.1 mem h' d''
    have := tc A hK
    have hsK : s ∉ Gal K' := fun x => hs1 ((mem s).1 x).2
    have hker : ∀ g : Gal K, omegaCharacter A hK g = 1 ↔ g.1 ∈ Gal K' := fun g => by
      rw [omegaCharacter_eq_one, mem]; exact ⟨fun x => ⟨g.2, x⟩, fun x => x.2⟩
    have hN : 0 < D.N := Nat.pos_of_ne_zero (p_ne B)
    obtain ⟨i, hi⟩ := (hI.bc K K' cyc.1 2 s (omegaCharacter A hK) Nat.prime_two cyc hs hsK hker D.N hN).2.2.1 φ φ' φ'' b1 b2
    filter_upwards [h.2.2, h'.2.2, hi] with w u u' t a a' ha ha'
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

end ArtinGaloisProofs.DescentsExistUnique
