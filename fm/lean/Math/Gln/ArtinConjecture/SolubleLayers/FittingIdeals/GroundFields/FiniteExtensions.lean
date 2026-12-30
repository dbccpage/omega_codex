import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.Defs
noncomputable section
namespace ArtinSoluble.R.Construct
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal Gal_anti isOpen_Gal mem_of_fixed)
open ArtinGalois.Data (sqrtF I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum Kf)
variable {p : ℕ} [hp : Fact p.Prime] {g s : GQ} {A B : Fld} {a : ℚ}

theorem mem_sup : g ∈ Gal (A ⊔ B) ↔ g ∈ Gal A ∧ g ∈ Gal B := by rw [FrobeniusInertiaGalois₂.Gal_sup]; rfl
theorem agree (h : ∀ x ∈ A, g x = s x) : s⁻¹ * g ∈ Gal A := mem_Gal.2 fun x hx => by simp [h x hx]
theorem conj_mem (h : ∀ x ∈ A, s⁻¹ x ∈ A) (hg : g ∈ Gal A) : s * g * s⁻¹ ∈ Gal A := mem_Gal.2 fun x hx => by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Gal.1 hg _ (h x hx)]; simp
theorem mem_adjoin {S : Set Qb} : g ∈ Gal (IntermediateField.adjoin ℚ S) ↔ ∀ x ∈ S, g x = x :=
  mem_Gal.trans (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ g)
theorem index_Gal (A : Fld) : (Gal A).index = Module.finrank ℚ A := (IntermediateField.finrank_eq_fixingSubgroup_index ..).symm

theorem sq_spec (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = (a : Qb) := (IsAlgClosed.exists_pow_nat_eq (a : Qb) two_pos).choose_spec
theorem mem_gal_sqrtField_iff {x : Qb} (h : x ^ 2 = a) : g ∈ Gal (sqrtF a) ↔ g x = x := by
  rw [sqrtF, mem_adjoin]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (sq_spec a).symm) with rfl | rfl <;> simp

open Classical in
def quadChar (a : ℚ) : GQ →* ℤˣ := MonoidHom.mk' (fun g => if g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a then 1 else -1) fun g h => by
  have k : ∀ g : GQ, g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a ∨ g (ArtinGalois.Data.sq a) = -ArtinGalois.Data.sq a := fun g =>
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, sq_spec, map_ratCast])
  by_cases z : -ArtinGalois.Data.sq a = ArtinGalois.Data.sq a <;> rcases k g with e | e <;> rcases k h with f | f <;> simp [e, f, z]
theorem quadChar_eq_one : quadChar a g = 1 ↔ g ∈ Gal (sqrtF a) := by simp [quadChar, mem_gal_sqrtField_iff (sq_spec a)]
theorem quad_eq : ArtinGalois.Data.quad a g = quadChar a g := by
  by_cases h : g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a <;> simp [quadChar, ArtinGalois.Data.quad, h]
theorem quadChar_complexConjugation_eq_one_iff (h : GQ.IsComplexConjugation g) : quadChar a g = 1 ↔ 0 ≤ a := by
  obtain ⟨ι, h⟩ := h
  rw [quadChar_eq_one, mem_gal_sqrtField_iff (sq_spec a), ← ι.injective.eq_iff, h, Complex.conj_eq_iff_im, ← Complex.sq_nonneg_iff,
    ← map_pow, sq_spec, map_ratCast]
  simp [Complex.le_def]

theorem mem_cyc {n : ℕ} : g ∈ Gal (DworkFamily.St.cyc (p ^ n)) ↔ PadicInt.toZModPow n (Cheb.padicCyclotomicCharacter₂ p g : ℤ_[p]) = 1 := by
  refine mem_adjoin.trans ⟨fun h => ?_, fun h z hz => ?_⟩
  · obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ n)
    simpa using Cheb.toZModPow_padicCyclotomicCharacter (g := g) (a := 1) hz (by simpa using h z hz.pow_eq_one)
  · have : g z = z ^ (PadicInt.toZModPow n (Cheb.padicCyclotomicCharacter₂ p g : ℤ_[p])).val :=
      cyclotomicCharacter.spec p (MulSemiringAction.toRingAut GQ Qb g) z hz
    rw [this, h, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hz, pow_one]
theorem mem_cyc_one : g ∈ Gal (DworkFamily.St.cyc p) ↔ epsBar p g = 1 := by
  have := mem_cyc (p := p) (g := g) (n := 1)
  rw [← map_one (PadicInt.toZModPow 1), ← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, pow_one, pow_one,
    ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.sub_mem_ker_iff, map_one] at this
  rw [this, Units.ext_iff]; rfl

omit hp in
theorem isOver {v : QPlace} (h : v.char = p) : ArtinGalois.Data.Over p v.ideal := ⟨v.isMaximal, h ▸ v.char_mem⟩

variable {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8}

theorem mem_k (h : g ∈ Gal d2.kp) : g ∈ Gal d2.k ↔ quadChar (-(d2.q1 : ℚ)) g = 1 := by
  obtain ⟨h1, h2⟩ := mem_sup.1 h
  rw [quadChar_eq_one]
  refine ⟨fun h => (mem_sup.1 (mem_sup.1 h).1).1, fun h => mem_sup.2 ⟨mem_sup.2 ⟨h, ?_⟩, h2⟩⟩
  rw [mem_gal_sqrtField_iff (sq_spec _)] at h ⊢
  rw [mem_gal_sqrtField_iff (x := ArtinGalois.Data.sq (-(d2.q1 : ℚ)) * ArtinGalois.Data.sq (-(d2.q2 : ℚ))) (by simp [mul_pow, sq_spec]), map_mul, h] at h1
  exact mul_left_cancel₀ (ne_zero_pow two_ne_zero (by simp [sq_spec, d2.prime.1.ne_zero])) h1

theorem ω_eq (g) : d2.ω g = quadChar d2.l1 g := quad_eq
theorem mem_gal_iff_cocycle_zero_and_quadChar_one : g ∈ Gal d6.Mt ↔ g ∈ Gal d2.kp ∧ d6.c g = 0 ∧ quadChar d2.l1 g = 1 :=
  (d6.hMt g).trans (by rw [ω_eq, Units.val_eq_one]; rfl)

theorem base_le (d9 : I9 d8) : d7.frakKPlus ⊔ d1.Q' ≤ d9.F := by
  have : ∀ i ≤ d9.m, d7.frakKPlus ⊔ d1.Q' ≤ d9.t i := fun i => by
    induction i with
    | zero => exact fun _ => d9.tower.1.ge
    | succ i ih => exact fun h => (ih (by omega)).trans (d9.tower.2 i h).1.1
  exact this _ le_rfl
theorem field_le_largerField (d7 : I7 d6) : d2.kp ≤ d7.frakKPlus := d7.st2.1.1.trans le_sup_left

theorem isOpen_K1 (d7 : I7 d6) (h : IsOpen (Gal A : Set GQ)) : IsOpen (Gal (Kf d7 A ⊔ d6.Mt) : Set GQ) := by
  obtain ⟨N, hN, e⟩ := d6.cont
  have := d1.fdL
  have c1 : d6.c 1 = 0 := (mem_gal_iff_cocycle_zero_and_quadChar_one.1 (one_mem (Gal d6.Mt))).2.1
  have h1 : IsOpen (Gal d6.Mt : Set GQ) := Subgroup.isOpen_mono (H₁ := Gal d2.kp ⊓ (Gal N ⊓ Gal (sqrtF d2.l1)))
    (fun g h => mem_gal_iff_cocycle_zero_and_quadChar_one.2 ⟨h.1, by simpa [c1] using e 1 (one_mem _) g h.2.1, quadChar_eq_one.2 h.2.2⟩)
    ((isOpen_Gal _).inter ((isOpen_Gal _).inter (isOpen_Gal _)))
  have : Finite {z : Qb | z ^ p = 1} :=
    (Polynomial.nthRootsFinset p (1 : Qb)).finite_toSet.subset fun z h => (Polynomial.mem_nthRootsFinset hp.out.pos _).2 h
  have : FiniteDimensional ℚ (DworkFamily.St.cyc p) := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  simp only [Kf, FrobeniusInertiaGalois₂.Gal_sup]
  exact ((((isOpen_Gal _).inter (isOpen_Gal _)).inter h).inter (isOpen_Gal _)).inter h1

theorem le_locDeg (d7 : I7 d6) [FiniteDimensional ℚ A] (hA : d7.s3 ≤ A) {v : QPlace} (hv : v.char = p) :
    2 * p ≤ (Gal A).relIndex v.D := by
  have fi : ∀ (A : Fld) [FiniteDimensional ℚ A], (Gal A).FiniteIndex := fun A _ => ⟨by rw [index_Gal]; exact Module.finrank_pos.ne'⟩
  have := d7.st3.1.2.1
  have le := Gal_anti d7.st3.1.1
  refine le_trans ?_ (Subgroup.relIndex_le_of_le_left (Gal_anti hA) (Subgroup.FiniteIndex.index_ne_zero (H := (Gal A).subgroupOf v.D)))
  rw [← inf_of_le_left le, ← Subgroup.relIndex_inf_mul_relIndex, mul_comm]
  refine Nat.mul_le_mul ?_ ((Nat.two_le_iff _).2 ⟨Subgroup.FiniteIndex.index_ne_zero (H := (Gal d2.kp).subgroupOf v.D), fun h => ?_⟩)
  · have e := Subgroup.relIndex_mul_index le
    rw [index_Gal, index_Gal, d7.deg3] at e
    refine (d7.p_lt_n0.le.trans (Nat.eq_of_mul_eq_mul_right Module.finrank_pos e).ge).trans
      (Nat.card_le_card_of_surjective (Subgroup.quotientSubgroupOfEmbeddingOfLE (Gal d7.s3) (inf_le_left (a := Gal d2.kp) (b := v.D))) fun x => ?_)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g, hg, e⟩ := d7.inert3 _ (isOver hv) x x.2
    refine ⟨QuotientGroup.mk ⟨g, hg.2, v.D_eq.ge hg.1⟩, ?_⟩
    rw [Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk, eq_comm, QuotientGroup.eq]
    exact agree e
  · obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 (mem_of_fixed (k := ⊥) (x := ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2)) fun s _ => by
      obtain ⟨g, hg, e⟩ := d3.inert.2 _ v.isMaximal (isOver hv).2 s
      exact (e _ (IntermediateField.mem_adjoin_simple_self _ _)).symm.trans
        ((mem_gal_sqrtField_iff (sq_spec _)).1 (mem_sup.1 (Subgroup.relIndex_eq_one.1 h (v.D_eq.ge hg))).2))
    have e := sq_spec ((d2.l1 : ℚ) * d2.l2)
    rw [← hr, eq_ratCast, ← Rat.cast_pow, Rat.cast_inj] at e
    obtain ⟨n, hn⟩ := (Rat.isSquare_natCast_iff (n := d2.l1 * d2.l2)).1 ⟨r, by push_cast; rw [← e, pow_two]⟩
    obtain ⟨-, -, p1, p2⟩ := d2.prime
    have ne : d2.l1 ≠ d2.l2 := by have := d2.distinct; simp at this; tauto
    obtain rfl := Nat.isUnit_iff.1 ((Nat.squarefree_mul ((Nat.coprime_primes p1 p2).2 ne)).2 ⟨p1.squarefree, p2.squarefree⟩ n hn.symm.dvd)
    exact p1.ne_one (Nat.eq_one_of_mul_eq_one_right hn)

structure InOmega (d10 : AuxiliaryFieldDatum d9) (F : Fld) : Prop where
  claims1 : d1.Claims
  claims9 : d9.Claims
  fd : FiniteDimensional ℚ F
  ge : d9.F ≤ F
  le : F ≤ d10.Ω

theorem conj_Ω (d10 : AuxiliaryFieldDatum d9) (hs : s ∈ Gal d9.F) (hg : g ∈ Gal d10.Ω) : s * g * s⁻¹ ∈ Gal d10.Ω :=
  conj_mem (d10.hΩ.2.1 _ (inv_mem hs)) hg

namespace InOmega
variable {d10 : AuxiliaryFieldDatum d9} {F : Fld} (H : InOmega d10 F)
include H

theorem base : InOmega d10 d9.F :=
  have := H.fd
  ⟨H.claims1, H.claims9, .of_injective (IntermediateField.inclusion H.ge).toLinearMap (IntermediateField.inclusion_injective H.ge),
    le_rfl, d10.hΩ.1⟩
theorem kkp_le_field : d7.frakKPlus ≤ F := le_sup_left.trans ((base_le d9).trans H.ge)
theorem gal_le_gal_subfield : Gal F ≤ Gal d2.kp := Gal_anti ((field_le_largerField d7).trans H.kkp_le_field)
theorem le_Q' : Gal F ≤ Gal d1.Q' := Gal_anti (le_sup_right.trans ((base_le d9).trans H.ge))
theorem cx (h : GQ.IsComplexConjugation s) : s ∈ Gal F ∧ s ∉ Gal d1.L ∧ quadChar (-(d2.q1 : ℚ)) s = -1 ∧ quadChar d2.l1 s = 1 :=
  ⟨Gal_anti H.le (mem_Gal.2 (d10.hΩ.2.2.1 s h)), fun k => let ⟨x, hx, e⟩ := H.claims1.1 s h; e (mem_Gal.1 k x hx),
    (Int.units_eq_one_or _).resolve_left (by simp [quadChar_complexConjugation_eq_one_iff h, d2.prime.1.ne_zero]), by simp [quadChar_complexConjugation_eq_one_iff h]⟩

theorem approx (hg : g ∈ Gal d9.F) : ∃ k ∈ Gal (d9.K ⊔ d6.Mt), g * k ∈ Gal d10.Ω := by
  let U : Subgroup GQ :=
    { carrier := {g | g ∈ Gal d9.F ∧ ∃ k ∈ Gal (d9.K ⊔ d6.Mt), g * k ∈ Gal d10.Ω}
      one_mem' := ⟨one_mem _, 1, one_mem _, by simp⟩
      mul_mem' := fun ⟨a, k, b, c⟩ ⟨a', k', b', c'⟩ =>
        ⟨mul_mem a a', _, mul_mem b' b, by simpa [mul_assoc] using mul_mem (conj_Ω d10 a c') c⟩
      inv_mem' := fun ⟨a, k, b, c⟩ =>
        ⟨inv_mem a, _, inv_mem b, by simpa [mul_assoc] using conj_Ω d10 (inv_mem a) (inv_mem c)⟩ }
  have dj := d10.hΩ.2.2.2.2.1
  have h1 : Gal (d9.K ⊔ d6.Mt) ≤ U := fun g h => ⟨Gal_anti (dj.ge.trans inf_le_right) h, _, inv_mem h, by simp⟩
  have h2 : Gal d10.Ω ≤ U := fun g h => ⟨Gal_anti d10.hΩ.1 h, 1, one_mem _, by simpa using h⟩
  have := H.base.fd
  obtain ⟨N, -, e⟩ := GQ.exists_field (Subgroup.isOpen_mono h1 (isOpen_K1 d7 (isOpen_Gal d9.F)))
  have k : ∀ A, Gal A ≤ U → N ≤ A := fun A h x hx => mem_of_fixed fun g hg => mem_Gal.1 (e.ge (h hg)) x hx
  exact (e.le (Gal_anti ((le_inf (k _ h2) (k _ h1)).trans dj.le) hg)).2

theorem exists_galois_element_prescribed_characters (hs : s ∈ Gal F) (a : ZMod p) (e : ℤˣ) : ∃ g ∈ Gal F, g ∈ Gal d1.L ∧
    quadChar (-(d2.q1 : ℚ)) g = quadChar (-(d2.q1 : ℚ)) s ∧ epsBar p g = epsBar p s ∧ d6.c g = a ∧ quadChar d2.l1 g = e := by
  obtain ⟨t, t1, t2, t3⟩ := d6.onto a e (Int.isUnit_iff.1 e.isUnit)
  obtain ⟨g, g0, g1, g2, g3, g4⟩ := H.claims9.2.1 1 (one_mem _) s s (H.gal_le_gal_subfield hs) t t1
  obtain ⟨k, hk, hΩ⟩ := H.approx g0
  simp only [I9.K, Kf, mem_sup] at hk
  have m : ∀ {A : Fld} {s : GQ}, (∀ x ∈ A, g x = s x) → k ∈ Gal A → s⁻¹ * (g * k) ∈ Gal A := fun a b => by
    rw [← mul_assoc]; exact mul_mem (agree a) b
  obtain ⟨m1, m2, m3⟩ := mem_gal_iff_cocycle_zero_and_quadChar_one.1 (m g4 hk.2)
  have m4 := mem_cyc_one.1 (m g3 hk.1.2)
  have m5 := quadChar_eq_one.2 (mem_sup.1 (mem_sup.1 (m g2 hk.1.1.1.2)).1).1
  rw [map_mul, map_inv, inv_mul_eq_one] at m3 m4 m5
  exact ⟨g * k, Gal_anti H.le hΩ, by simpa using m g1 hk.1.1.1.1, m5.symm, m4.symm,
    by simpa [m2, t2] using d6.cocyc t t1 _ m1, m3.symm.trans (Units.ext ((ω_eq t).symm.trans t3))⟩

theorem mem_K : g ∈ Gal (Kf d7 F) ↔ g ∈ Gal F ∧ g ∈ Gal d1.L ∧ quadChar (-(d2.q1 : ℚ)) g = 1 ∧ epsBar p g = 1 := by
  have := fun h : g ∈ Gal F => mem_k (H.gal_le_gal_subfield h)
  simp only [Kf, mem_sup, mem_cyc_one]; tauto

theorem exists_c : ∃ c ∈ Gal F, c ∈ Gal d1.L ∧ quadChar (-(d2.q1 : ℚ)) c = -1 ∧ epsBar p c = -1 ∧ d6.c c = 0 ∧
    quadChar d2.l1 c = -1 := by
  obtain ⟨a, -, b, -⟩ := H.cx Setting.Aux.isComplexConjugation_conj₇
  have e : Cheb.padicCyclotomicCharacter₂ p (toAbsoluteGalois p (ofAbsGaloisRat p Qb.conj)) = -1 := eps_complexConjugation
  rw [toAbsGaloisRat_ofAbsGaloisRat] at e
  have e' : epsBar p Qb.conj = -1 := Units.ext (show PadicInt.toZMod (Cheb.padicCyclotomicCharacter₂ p Qb.conj : ℤ_[p]) = _ by simp [e])
  simpa only [b, e'] using H.exists_galois_element_prescribed_characters a 0 (-1)

def ground : Ground p where
  seven_le := d3.ge7
  L := Gal d1.L
  F := Gal F
  K := Gal (Kf d7 F)
  K1 := Gal (Kf d7 F ⊔ d6.Mt)
  η := quadChar (-(d2.q1 : ℚ))
  ω := quadChar d2.l1
  rot := d6.c
  v := ⟨d3.v0, d3.o0.1⟩
  c := H.exists_c.choose
  v_char := QPlace.char_eq_of_mem hp.out d3.o0.2
  η_split v hv g hg := quadChar_eq_one.2 (mem_sup.1 (mem_Gal.2 (d3.split _ v.isMaximal (isOver hv).2 g (v.D_eq.le hg) 1))).1
  K1_open := have := H.fd; isOpen_K1 d7 (isOpen_Gal F)
  mem_K := H.mem_K
  mem_K1 {g} := by
    have := fun h : g ∈ Gal (Kf d7 F) => H.gal_le_gal_subfield (H.mem_K.1 h).1
    rw [mem_sup, mem_gal_iff_cocycle_zero_and_quadChar_one]; tauto
  cx _ := H.cx
  L_normal _ hg _ := conj_mem (d1.gal _ (inv_mem (H.le_Q' hg)))
  L_pow g hg h := by
    let N := (Gal d1.L).subgroupOf (Gal d1.Q')
    have : N.Normal := ⟨fun x hx s => conj_mem (d1.gal _ (inv_mem s.2)) hx⟩
    have cop : p.Coprime N.index := d3.cop.coprime_dvd_right (index_Gal d1.L ▸ Subgroup.relIndex_dvd_index_of_le (Gal_anti d1.le))
    let x : Gal d1.Q' := ⟨g, H.le_Q' hg⟩
    exact (QuotientGroup.eq_one_iff (N := N) x).1
      ((pow_eq_one_iff_of_coprime cop).1 ⟨(QuotientGroup.eq_one_iff (x ^ p)).2 h, pow_card_eq_one'⟩)
  rot_mul g hg h hh := by rw [← ω_eq]; exact d6.cocyc g (H.gal_le_gal_subfield hg) h (H.gal_le_gal_subfield hh)
  onto a e := by
    obtain ⟨g, h1, h2, h3, h4, h⟩ := H.exists_galois_element_prescribed_characters (one_mem _) a e
    exact ⟨g, H.mem_K.2 ⟨h1, h2, h3.trans (map_one _), h4.trans (map_one _)⟩, h⟩
  c_F := H.exists_c.choose_spec.1
  c_L := H.exists_c.choose_spec.2.1
  η_c := H.exists_c.choose_spec.2.2.1
  eps_c := H.exists_c.choose_spec.2.2.2.1
  rot_c := H.exists_c.choose_spec.2.2.2.2.1
  ω_c := H.exists_c.choose_spec.2.2.2.2.2
  unram v g hg := by
    have h : g ∈ Gal F := hg.2
    have := mem_Gal.2 (d9.large.1 _ v.isMaximal g ⟨hg.1, Gal_anti H.ge h⟩)
    simp only [Kf, mem_sup] at this ⊢; tauto
  split v hv g hg := by
    have h : g ∈ Gal F := hg.2
    have := mem_Gal.2 (d9.large.2.1 _ (isOver hv) g ⟨v.D_eq.le hg.1, Gal_anti H.ge h⟩)
    simp only [Kf, mem_sup] at this ⊢; tauto
  locDeg _ := have := H.fd; le_locDeg d7 (le_sup_right.trans H.kkp_le_field)

end InOmega
end ArtinSoluble.R.Construct
