import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.Transfer
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.CyclotomicFields
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.KummerCocycles
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Krasner
noncomputable section
namespace ArtinSoluble.Cheb
open Filter Topology
variable {p : ℕ} {K : LimitField p} {w : Place p} {g x φ τ : 𝔾 p} {v : ℕ → QPlace}

theorem toAbsoluteGalois_mem_of_isClosed {U : ℕ → Subgroup GQ} {C : Subgroup GQ} (hC : IsClosed (C : Set GQ))
    (h : ∀ᶠ m in NatHyperfilter, U m ≤ C) (hg : g ∈ limSub p U) : toAbsoluteGalois p g ∈ C := by
  refine Subgroup.topologicalClosure_minimal _ (t := C.comap (toAbsoluteGalois p).toMonoidHom) ?_
    (hC.preimage (toAbsoluteGalois p).continuous) hg
  rintro _ ⟨s, hs, rfl⟩
  change toAbsoluteGalois p (ofSeq p s) ∈ C
  rw [toAbsGaloisRat_ofSeq]
  exact hC.mem_of_tendsto (tendsto_ultralimit s) ((h.and hs).mono fun m h => h.1 h.2)

def fixed (p : ℕ) (N : Subgroup GQ) (hN : IsOpen (N : Set GQ)) : LimitField p :=
  OpenSubgroup.comap (toAbsoluteGalois p).toMonoidHom (toAbsoluteGalois p).continuous ⟨N, hN⟩

theorem mem_fixed {N : Subgroup GQ} {hN} : g ∈ fixed p N hN ↔ toAbsoluteGalois p g ∈ N := Iff.rfl

theorem ofSeq_mem_fixed {N : Subgroup GQ} {hN} {s : ℕ → GQ} :
    ofSeq p s ∈ fixed p N hN ↔ ∀ᶠ m in NatHyperfilter, s m ∈ N := by
  rw [mem_fixed, toAbsGaloisRat_ofSeq]
  exact ⟨fun h => tendsto_ultralimit s (hN.mem_nhds h), (N.isClosed_of_isOpen hN).mem_of_tendsto (tendsto_ultralimit s)⟩

theorem mem_iff_of_near (h : x⁻¹ * g ∈ K) : x ∈ K ↔ g ∈ K :=
  ⟨fun hx => (mul_mem_cancel_left (inv_mem hx)).1 h, fun hg => inv_mem_iff.1 ((mul_mem_cancel_right hg).1 h)⟩

theorem eq_one_of_mem (h : ∀ M : GaloisSeq p, g ∈ M.field) : g = 1 := by
  simpa using (mem_closure_iff (A := {1}) (g := g)).2 fun M => ⟨1, rfl, by simpa using h M⟩

theorem index_ne_zero {U : Subgroup GQ} (h : IsOpen (U : Set GQ)) : U.index ≠ 0 :=
  have := U.quotient_finite_of_isOpen h
  U.index_ne_zero_of_finite

theorem char_eq_const {l : ℕ} : (Place.ofSeq p v).char = Germ.const l ↔ ∀ᶠ m in NatHyperfilter, (v m).char = l := by
  rw [Place.char_ofSeq]; exact Germ.coe_eq

theorem isMoving_iff : (Place.ofSeq p v).IsMoving ↔ ∀ n, ∀ᶠ m in NatHyperfilter, n < (v m).char := by
  refine ⟨fun h n => ?_, fun h ⟨l, hl⟩ => ?_⟩
  · by_contra hn
    exact h ((ae_bdd (B := n) (P := fun k m => (v m).char = k) ((Ultrafilter.eventually_not.2 hn).mono
      fun m hm => ⟨_, not_lt.1 hm, rfl⟩)).imp fun _ => char_eq_const.2)
  · obtain ⟨m, h1, h2⟩ := ((h l).and (char_eq_const.1 hl)).exists
    omega

theorem ae_char_ne (h : g • Place.ofSeq p v ∉ pPlaces p) : ∀ᶠ m in NatHyperfilter, (v m).char ≠ p :=
  Ultrafilter.eventually_not.2 fun h' => h (Place.smul_mem_pPlaces.2 (char_eq_const.2 h'))

theorem toAbsoluteGalois_eq_one_of_isMoving (h : w.IsMoving) (hg : g ∈ w.I) : toAbsoluteGalois p g = 1 := by
  obtain ⟨a, v, rfl⟩ := w.exists_eq_smul_ofSeq
  rw [Place.mem_I_smul, Place.I_ofSeq] at hg
  suffices toAbsoluteGalois p (a⁻¹ * g * a) = 1 by
    rwa [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one, right_eq_mul] at this
  ext z
  have ho := stabilizer_isOpen_of_isIntegral (K := ℚ) z
  obtain ⟨n, hn⟩ := QPlace.exists_ram_bound ho
  exact toAbsoluteGalois_mem_of_isClosed (Subgroup.isClosed_of_isOpen _ ho)
    ((isMoving_iff.1 (Place.isMoving_smul.1 h) n).mono fun m => hn _) hg

theorem exists_qPlace (h : w.IsFixed) : ∃ v : QPlace, w.char = Germ.const v.char ∧
    (∃ g, toAbsoluteGalois p g = 1 ∧ w = g • Place.ofQ p v) ∧ Set.BijOn (toAbsoluteGalois p) w.D v.D ∧ Set.BijOn (toAbsoluteGalois p) w.I v.I ∧
    ∀ φ, w.IsFrobQ φ → v.IsFrob (toAbsoluteGalois p φ) := by
  have hc : ∀ v : QPlace, (Place.ofQ p v).char = Germ.const v.char := fun v => Place.char_ofSeq _
  obtain ⟨v, a, ha, rfl⟩ : ∃ v g, toAbsoluteGalois p g = 1 ∧ w = g • Place.ofQ p v := by
    obtain ⟨l, hl⟩ := h
    obtain ⟨a, v, e⟩ := w.exists_eq_smul_ofSeq
    obtain ⟨m, rfl⟩ := ((char_eq_const (p := p) (v := v) (l := l)).1 (by rw [← hl, e, Place.char_smul])).exists
    obtain ⟨g, hg⟩ := Place.char_eq_iff.1 ((hc _).trans hl.symm)
    refine ⟨toAbsoluteGalois p g • v m, g * (ofAbsGaloisRat p (toAbsoluteGalois p g))⁻¹, by simp, ?_⟩
    rw [← show ofAbsGaloisRat p (toAbsoluteGalois p g) • Place.ofQ p (v m) = Place.ofQ p (toAbsoluteGalois p g • v m) from
      Place.ofSeq_smul _ _, mul_smul, inv_smul_smul, hg]
  have hinj : ∀ x ∈ (a • Place.ofQ p v).D, toAbsoluteGalois p x = 1 → x = 1 := fun x hx h1 => by
    rw [Place.mem_D_smul, Place.ofQ, Place.D_ofSeq] at hx
    suffices a⁻¹ * x * a = 1 by rwa [mul_assoc, inv_mul_eq_one, right_eq_mul] at this
    refine eq_one_of_mem fun M => ?_
    obtain ⟨B, hB⟩ := M.bdd_index
    obtain ⟨N, hN, H⟩ := ClassicalResults.krasner v B
    obtain ⟨s, hs, h2⟩ := approx_limSub hx (M.field ⊓ fixed p N hN)
    rw [OpenSubgroup.mem_inf] at h2
    have := ofSeq_mem_fixed.1 ((mem_iff_of_near h2.2).2 (by simp [mem_fixed, h1]))
    exact (mem_iff_of_near h2.1).1 ((M.ofSeq_mem_field s).2
      ((hs.and this).mono fun m hm => H _ (M.normal m) (M.isOpen m) (hB m) hm))
  have key : ∀ (H : Subgroup (𝔾 p)) (C : Subgroup GQ), IsClosed (C : Set GQ) → H ≤ (a • Place.ofQ p v).D →
      (∀ x, x ∈ H ↔ a⁻¹ * x * a ∈ limSub p fun _ => C) → Set.BijOn (toAbsoluteGalois p) H C := fun H C hC hle hH => by
    refine ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun x hx => ⟨a * ofAbsGaloisRat p x * a⁻¹, (hH _).2 ?_, by simp [ha]⟩⟩
    · simpa [ha] using toAbsoluteGalois_mem_of_isClosed hC (.of_forall fun _ => le_rfl) ((hH x).1 hx)
    · exact inv_mul_eq_one.1 (hinj _ (hle (H.mul_mem (H.inv_mem hx) hy)) (by simp [e]))
    · rw [show a⁻¹ * (a * ofAbsGaloisRat p x * a⁻¹) * a = ofAbsGaloisRat p x by group]
      exact mem_limSub (.of_forall fun _ => hx)
  have hI := key _ _ v.isClosed_I (Place.I_le_D _) fun x => by rw [Place.mem_I_smul, Place.ofQ, Place.I_ofSeq]
  refine ⟨v, by rw [Place.char_smul, hc], ⟨a, ha, rfl⟩, key _ _ v.isClosed_D le_rfl fun x => by
    rw [Place.mem_D_smul, Place.ofQ, Place.D_ofSeq], hI, fun φ hφ => ?_⟩
  obtain ⟨f, hf⟩ := v.exists_isFrob
  have h1 : (Place.ofQ p v).IsFrob ⊤ (ofAbsGaloisRat p f) := Place.isFrob_top.2 (Place.isFrobQ_ofSeq fun _ => hf)
  have := hI.mapsTo ((h1.smul (Subgroup.mem_top a)).isFrob_iff.1 (Place.isFrob_top.2 hφ)).1
  exact hf.isFrob_iff.2 (by simpa [ha] using this)

theorem tameGen_dense (h : (Place.ofSeq p v).IsMoving) {t : ℕ → GQ} (ht : ∀ m, (v m).IsTameGen (t m))
    (hg : g ∈ (Place.ofSeq p v).I) : g ∈ closure (Set.range fun k : ℕ => ofSeq p t ^ k) := by
  rw [Place.I_ofSeq] at hg
  refine mem_closure_iff.2 fun M => ?_
  obtain ⟨s, hs, h2⟩ := approx_limSub hg M.field
  obtain ⟨B, hB⟩ := M.bdd_index
  obtain ⟨k, hk⟩ := ae_bdd (B := B) (P := fun k m => (t m ^ k)⁻¹ * s m ∈ M.U m) (by
    filter_upwards [hs, isMoving_iff.1 h B] with m h3 h4
    have h0 := Nat.pos_of_ne_zero (index_ne_zero (M.isOpen m))
    obtain ⟨k, hk⟩ := (ht m).generates (M.isOpen m) (Nat.Coprime.coprime_dvd_left
      (Subgroup.relIndex_dvd_index_of_normal _ _)
      (Nat.coprime_of_lt_prime h0.ne' ((hB m).trans_lt h4) (v m).char_prime).symm) h3
    refine ⟨k % (M.U m).index, (Nat.mod_lt _ h0).le.trans (hB m), QuotientGroup.eq.1 ?_⟩
    rw [hk, QuotientGroup.mk_pow]; exact pow_mod_natCard _ _)
  exact ⟨_, ⟨k, rfl⟩, by simpa [mul_assoc] using mul_mem ((M.ofSeq_mem_field ((t ^ k)⁻¹ * s)).2 hk) h2⟩

variable [hp : Fact p.Prime]

theorem eps_apply (g : 𝔾 p) : eps p g = padicCyclotomicCharacter₂ p (toAbsoluteGalois p g) := rfl

theorem exists_mem_I_eps_eq (hw : w ∈ pPlaces p) (a : ℤ_[p]ˣ) : ∃ g ∈ w.I, eps p g = a := by
  obtain ⟨v, hv, -, -, hI, -⟩ := exists_qPlace (w := w) ⟨p, hw⟩
  obtain ⟨x, hx, rfl⟩ := padicCyclotomicCharacter_surjOn_inertia (Germ.const_inj.1 (hv.symm.trans hw)) a
  obtain ⟨g, hg, rfl⟩ := hI.surjOn hx
  exact ⟨g, hg, rfl⟩

theorem eps_I (hw : w ∉ pPlaces p) (hg : g ∈ w.I) : eps p g = 1 := by
  obtain ⟨a, v, rfl⟩ := w.exists_eq_smul_ofSeq
  rw [Place.mem_I_smul, Place.I_ofSeq] at hg
  have : eps p (a⁻¹ * g * a) = 1 := toAbsoluteGalois_mem_of_isClosed (C := (padicCyclotomicCharacter₂ p).toMonoidHom.ker)
    (isClosed_singleton.preimage (padicCyclotomicCharacter₂ p).continuous) ((ae_char_ne hw).mono fun m hm _ => padicCyclotomicCharacter_inertia hm) hg
  simpa using this

theorem norm_eq {c : ℕ → ℕ} (h : w.char = ↑c) {a : ℤ_[p]}
    (ha : Tendsto (fun m => (c m : ℤ_[p])) NatHyperfilter (𝓝 a)) (K : Subgroup (𝔾 p)) : w.norm K = a ^ w.resDeg K := by
  have h1 : ∀ᶠ m in NatHyperfilter, Quot.out w.char m = c m := Germ.coe_eq.1 ((Quot.out_eq w.char).trans h)
  exact congrArg (· ^ _) (tendsto_nhds_unique_of_eventuallyEq (tendsto_ultralimit _) ha
    (h1.mono fun m hm => congrArg Nat.cast hm))

theorem eps_mul_norm {K : Subgroup (𝔾 p)} (hw : w ∉ pPlaces p) (h : w.IsFrob K φ) : eps p φ * w.norm K = 1 := by
  obtain ⟨-, f, ⟨a, v, s, rfl, hs, h1⟩, h2⟩ := h
  have e1 := eps_I hw h1
  have e2 := eps_I hw h2
  rw [map_mul, map_inv, inv_mul_eq_one] at e1 e2
  have e3 : (eps p (ofSeq p s) : ℤ_[p]) * ulim (fun m => ((v m).char : ℤ_[p])) = 1 := by
    rw [eps_apply, toAbsGaloisRat_ofSeq]
    exact tendsto_nhds_unique_of_eventuallyEq
      ((((Units.continuous_val.comp (padicCyclotomicCharacter₂ p).continuous).tendsto _).comp (tendsto_ultralimit s)).mul (tendsto_ultralimit _))
      tendsto_const_nhds ((ae_char_ne hw).mono fun m hm => padicCyclotomicCharacter_frobenius hm (hs m))
  rw [norm_eq ((Place.char_smul _ _).trans (Place.char_ofSeq v)) (tendsto_ultralimit _), ← e2, map_pow, ← e1,
    map_mul, map_mul, map_inv, mul_inv_cancel_comm, Units.val_pow_eq_pow_val, ← mul_pow, e3, one_pow]

theorem isDeep_iff (hw : w ∉ pPlaces p) (h : w.IsFrob K φ) : w.IsDeep K ↔ eps p φ = 1 := by
  refine ⟨fun hd => hd.2 ⟨h.mem_D, h.mem⟩, fun e => ⟨fun hf => ?_,
    h.D_le (isClosed_singleton.preimage (eps p).continuous) (fun x hx => eps_I hw hx.1) e⟩⟩
  obtain ⟨v, hv, -⟩ := exists_qPlace hf
  have := eps_mul_norm hw h
  rw [e, norm_eq (c := fun _ => v.char) hv tendsto_const_nhds, Units.val_one, one_mul] at this
  exact (Nat.one_lt_pow (w.resDeg_pos K).ne' v.char_prime.one_lt).ne' (by exact_mod_cast this)

theorem norm_kummer {v : QPlace} {t : GQ} (hv : v.char ≠ p) (ht : v.IsTameGen t) :
    ‖Qb.kummer p v.char t‖ = 1 := by
  refine (PadicInt.norm_le_one _).eq_of_not_lt fun h => ?_
  have h1 := (Qb.toZModPow_kummer (p := p) v.char_prime.ne_zero (g := t) (n := 1) (k := 0)).1 (by
    rwa [Nat.cast_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one,
      ← PadicInt.norm_lt_one_iff_dvd])
  have h2 := Qb.root_pow (p := p) v.char 1
  refine (ht.2 _ (coprime_char hv 1) _ h2).ne_one (by simpa using hp.out.one_lt) ?_
  rw [h1, pow_zero, one_mul, div_self (FrobeniusInertiaGalois₂.root_ne v.char_prime (pow_pos hp.out.pos 1) h2)]

theorem norm_tame (hv : ∀ᶠ m in NatHyperfilter, (v m).char ≠ p) {t : ℕ → GQ} (ht : ∀ m, (v m).IsTameGen (t m)) :
    ‖(Place.ofSeq p v).tame (ofSeq p t)‖ = 1 := by
  rw [Place.tame_ofSeq]
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_ultralimit _).norm tendsto_const_nhds
    (hv.mono fun m hm => norm_kummer hm (ht m))

theorem tame_pow (w : Place p) (h : eps p τ = 1) (k : ℕ) : w.tame (τ ^ k) = k * w.tame τ := by
  induction k with
  | zero => have := w.tame_mul 1 1; simp only [map_one, Units.val_one, one_mul, left_eq_add] at this; simp [this]
  | succ k ih => rw [pow_succ', w.tame_mul, ih, h]; simp; ring

theorem exists_tame_eq_mul (w : Place p) (h : eps p τ = 1) {H : Subgroup (𝔾 p)}
    (hH : IsClosed (H : Set (𝔾 p))) (hτ : τ ∈ H) (a : ℤ_[p]) : ∃ σ ∈ H, w.tame σ = a * w.tame τ :=
  PadicInt.denseRange_natCast.induction_on (p := fun a => a * w.tame τ ∈ w.tame '' H) a
    ((hH.isCompact.image w.continuous_tame).isClosed.preimage (continuous_id.mul continuous_const))
    fun k => ⟨_, H.pow_mem hτ k, tame_pow w h k⟩

theorem tame_surjOn (hw : w ∉ pPlaces p) (a : ℤ_[p]) : ∃ τ ∈ w.I, w.tame τ = a := by
  obtain ⟨τ, hτ, u, hu⟩ : ∃ τ ∈ w.I, IsUnit (w.tame τ) := by
    obtain ⟨g, v, rfl⟩ := w.exists_eq_smul_ofSeq
    choose t ht using fun m => (v m).exists_isTameGen
    have h1 : ofSeq p t ∈ (Place.ofSeq p v).I := (Place.I_ofSeq v).ge (mem_limSub (.of_forall fun m => (ht m).1))
    refine ⟨_, Place.conj_mem_I_smul.2 h1, ?_⟩
    rw [Place.tame_smul, Place.tame_conj _ _ (eps_I (by simpa using hw) h1)]
    exact (Units.isUnit _).mul (PadicInt.isUnit_iff.2 (norm_tame (ae_char_ne hw) ht))
  simpa [← hu] using exists_tame_eq_mul w (eps_I hw hτ) w.isClosed_I hτ (a * ↑u⁻¹)

theorem isOpen_dvd (n : ℕ) : IsOpen {a : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ a} := by
  convert IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (r := (p : ℝ) ^ (-n : ℤ))
    (zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)) using 1
  ext a
  rw [mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]; rfl

theorem eq_one_of_tame (h : w.IsMoving) (hg : g ∈ w.I) (h0 : w.tame g = 0) : g = 1 := by
  obtain ⟨a, v, rfl⟩ := w.exists_eq_smul_ofSeq
  obtain ⟨g, rfl⟩ : ∃ x, a * x * a⁻¹ = g := ⟨a⁻¹ * g * a, by group⟩
  have hv := ae_char_ne h.not_mem_pPlaces
  rw [Place.conj_mem_I_smul] at hg
  rw [Place.isMoving_smul] at h
  rw [Place.tame_smul, Place.tame_conj _ _ (eps_I h.not_mem_pPlaces hg), Units.mul_right_eq_zero] at h0
  choose t ht using fun m => (v m).exists_isTameGen
  have h1 : ofSeq p t ∈ (Place.ofSeq p v).I := (Place.I_ofSeq v).ge (mem_limSub (.of_forall fun m => (ht m).1))
  refine conj_eq_one_iff.2 (eq_one_of_mem fun M => ?_)
  obtain ⟨n, hn⟩ := exists_pow_mem_of_toAbsGaloisRat_eq_one (toAbsoluteGalois_eq_one_of_isMoving h h1) M.field
  obtain ⟨_, ⟨h2, h3⟩, k, rfl⟩ := _root_.mem_closure_iff.1 (tameGen_dense h ht hg)
    {x | x⁻¹ * g ∈ M.field ∧ (p : ℤ_[p]) ^ n ∣ (Place.ofSeq p v).tame x}
    ((M.field.isOpen.preimage (f := fun x : 𝔾 p => x⁻¹ * g) (by fun_prop)).inter
      ((isOpen_dvd n).preimage (Place.continuous_tame _))) (by simp [h0])
  rw [tame_pow _ (eps_I h.not_mem_pPlaces h1), (PadicInt.isUnit_iff.2 (norm_tame hv ht)).dvd_mul_right] at h3
  obtain ⟨j, rfl⟩ : p ^ n ∣ k := by exact_mod_cast (PadicInt.pow_p_dvd_int_iff (p := p) n k).1 (by simpa using h3)
  exact (mem_iff_of_near h2).1 (by simpa only [pow_mul] using pow_mem hn j)

theorem tame_injOn (h : w.IsMoving) : Set.InjOn w.tame w.I := fun x hx y hy e =>
  inv_mul_eq_one.1 <| eq_one_of_tame h (w.I.mul_mem (w.I.inv_mem hx) hy) <| by
    simpa [e] using w.tame_mul x (x⁻¹ * y)

theorem exists_isTau (K : LimitField p) (w : Place p) : ∃ τ, w.IsTau K τ := by
  obtain ⟨_, ⟨τ, hτ, rfl⟩, H⟩ := (wellFounded_dvdNotUnit (α := ℤ_[p])).has_min
    (w.tame '' (w.I ⊓ K.toSubgroup : Subgroup _)) ⟨_, 1, Subgroup.one_mem _, rfl⟩
  refine ⟨τ, hτ, fun σ hσ => by_contra fun h => H _ ⟨σ, hσ, rfl⟩ ?_⟩
  exact dvdNotUnit_of_dvd_of_not_dvd ((ValuationRing.dvd_total _ _).resolve_left h) h

theorem tame_ne_zero (hw : w ∉ pPlaces p) (h : w.IsTau K τ) : w.tame τ ≠ 0 := fun e => by
  obtain ⟨σ, hσ, h1⟩ := tame_surjOn hw 1
  obtain ⟨n, hn, -, hK⟩ := Subgroup.exists_pow_mem_of_index_ne_zero K.finiteIndex.index_ne_zero σ
  simpa [e, tame_pow w (eps_I hw hσ), h1, hn.ne'] using h.2 _ ⟨pow_mem hσ n, hK⟩

theorem I_le (hw : w.IsMoving) {K H : Subgroup (𝔾 p)} (h : w.IsTau K τ)
    (hH : IsClosed (H : Set (𝔾 p))) (hτ : τ ∈ H) : w.I ⊓ K ≤ H := fun x hx => by
  obtain ⟨a, ha⟩ := h.2 x hx
  obtain ⟨σ, hσ, e⟩ := exists_tame_eq_mul w (eps_I hw.not_mem_pPlaces h.1.1) (H := w.I ⊓ H)
    (w.isClosed_I.inter hH) ⟨h.1.1, hτ⟩ a
  exact tame_injOn hw hσ.1 hx.1 (by rw [e, ha, mul_comm]) ▸ hσ.2

theorem commute (h : w.IsDeep K) (hg : g ∈ w.D ⊓ K) (hx : x ∈ w.D ⊓ K) : Commute g x := by
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  have key : ∀ g ∈ w.D ⊓ K, Commute φ g → ∀ x ∈ w.D ⊓ K, Commute x g := fun g hg hc x hx => by
    refine Subgroup.mem_centralizer_singleton_iff.1 (hφ.D_le (H := Subgroup.centralizer {g})
      (Set.isClosed_centralizer _) (fun y hy => ?_) (Subgroup.mem_centralizer_singleton_iff.2 hc) hx)
    rw [Subgroup.mem_centralizer_singleton_iff, ← eq_mul_inv_iff_mul_eq]
    refine tame_injOn h.1 hy.1 (Place.conj_mem_I hg.1 hy.1) ?_
    rw [w.tame_conj _ (eps_I h.1.not_mem_pPlaces hy.1), mem_epsKer.1 (h.2 hg)]; simp
  exact key x hx (key φ ⟨hφ.mem_D, hφ.mem⟩ rfl x hx).symm g hg

end ArtinSoluble.Cheb
