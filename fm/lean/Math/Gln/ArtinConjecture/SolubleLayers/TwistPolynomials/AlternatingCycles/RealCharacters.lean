import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.AlternatingCycles.LinkedLines
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent
noncomputable section
namespace ArtinSoluble.G.PlaceDescent
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' ι'' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {u v x : Place p} {S W Z F : Set (Place p)} {g : 𝔾 p}
variable {H : Set (Place p)} {e : Bool} [Fintype ι] [DecidableEq ι]

def hom (h : C.IsChar L η) : L.toSubgroup →* C.Oˣ := .mk' (fun g => η g) fun a b => h.map_mul _ a.2 _ b.2

theorem char_conj (h : C.IsChar L η) (hg : g ∈ L) {k} (hk : k ∈ L) : η (g * k * g⁻¹) = η k := by
  change hom h (⟨g, hg⟩ * ⟨k, hk⟩ * ⟨g, hg⟩⁻¹) = hom h ⟨k, hk⟩
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]

theorem char_pow (h : C.IsChar L η) (hg : g ∈ L) (n : ℕ) : η (g ^ n) = η g ^ n := map_pow (hom h) ⟨g, hg⟩ n

theorem unr_mul (h : C.Unr L χ v) (h' : C.Unr L η v) : C.Unr L (χ * η) v := fun g a b => by simp [h g a b, h' g a b]
theorem unr_pow (h : C.Unr L η v) (n : ℕ) : C.Unr L (η ^ n) v := fun g a b => by simp [h g a b]

theorem through_mul (t : C.Through L χ v) (h : C.Unr L η v) : C.Through L (χ * η) v ↔ η (C.mark L v).φ = 1 :=
  ⟨fun s => by simpa only [Pi.mul_apply, ← mul_assoc, t.eq, one_mul] using s.eq,
    fun e => ⟨t.1, t.2, unr_mul t.3 h, by rw [Pi.mul_apply, e, mul_one, t.eq]⟩⟩

theorem pow_bot {z : C.Oˣ} {n : ℕ} : (z : C.O) ^ n - 1 ∈ (⊥ : Ideal C.O) ↔ z ^ n = 1 := by
  rw [Ideal.mem_bot, sub_eq_zero]; exact Units.val_eq_one (a := z ^ n)

structure RealTwistOfOrderP (C : Ctx D) (L : LimitField p) (η : C.UnitValuedFunctions) (H F : Set (Place p)) : Prop where
  fld : IsFld D L
  line : ∀ v ∈ H ∪ F, Line D v ∧ v.I ≤ L
  nonempty : H.Nonempty
  twist : C.IsTwist L η
  real : C.IsReal L η
  pow : ∀ g, η g ^ p = 1
  unr : ∀ v ∈ H ∪ F, C.Unr L η v
  hub : ∀ v ∈ H, η (C.mark L v).φ = C.ζ
  free : ∀ v ∈ F, η (C.mark L v).φ = 1

def MovesWhereRamified (C : Ctx D) (L : LimitField p) (η χ : C.UnitValuedFunctions) : Prop := ∀ v ∉ D.pR, C.Unr L η v ∨ C.Moves L χ v

theorem exists_rChar (hL : IsFld D L) (hH : IsCStableLineSet D L H) (hF : IsCStableLineSet D L F) (dj : ∀ v ∈ F, v ∉ H) (ne : H.Nonempty) (r : C.Reg L χ) (r' : C.Reg L χ') :
    ∃ η, RealTwistOfOrderP C L η H F ∧ MovesWhereRamified C L η χ ∧ MovesWhereRamified C L η χ' := by
  classical
  obtain ⟨n, w, c, l, -, su⟩ := (hH.union hF).list
  have up (i) : (if w i ∈ H then C.ζ else 1) ^ p = 1 := by simp [C.ζ_prim.pow_eq_one]
  obtain ⟨η, t, val, m, -, re, ord⟩ := Ctx.exists_twist hL l (fun i => if w i ∈ H then C.ζ else 1)
    (fun i => Ctx.oneUnit_of_pow (k := 1) (by rw [pow_one]; exact congrArg Units.val (up i))) bdd_empty (χ := fun b => cond b χ' χ)
    (Bool.forall_bool.2 ⟨⟨r.isChar', r.nondeg⟩, r'.isChar', r'.nondeg⟩)
  have key (v) (hv : v ∈ H ∪ F) : C.Unr L η v ∧ η (C.mark L v).φ = if v ∈ H then C.ζ else 1 := by
    obtain ⟨i, g, hg, rfl⟩ := su v hv
    have hg' : g⁻¹ ∈ L := L.toSubgroup.inv_mem hg
    refine ⟨fun k a b => (char_conj t.1 hg' b).symm.trans ((val i).1 _ (by simpa using Place.mem_I_smul.1 a) (self_conj hg' k b)), ?_⟩
    rw [← mark_smul (l.line i) (hL.reached.le_K hg) (self_conj hg), Marked.smul_φ,
      char_conj t.1 hg (Ctx.mark_isDeep hL.reached.le_K (l.line i) (l.unram i)).isFrob.mem, (val i).2]
    simp only [hH.cSet.stable.smul_mem_iff hg]
  have cj (i) (m : w i ∈ H) : w (c i) ∈ H := hH.mem (mem_prime_symm (l.conj i)) (hH.cSet.2 _ m)
  exact ⟨η, ⟨hL, (hH.union hF).line, ne, t, re fun i => if_congr ⟨fun m => l.invol hL i ▸ cj _ m, cj i⟩ rfl rfl,
    fun g => pow_bot.1 (ord p ⊥ (fun i => pow_bot.2 (up i)) g), fun v m => (key v m).1, fun v m => (key v (.inl m)).2.trans (if_pos m),
    fun v m => (key v (.inr m)).2.trans (if_neg (dj v m))⟩, fun v _ => (m v).imp_right (·.2.2 false), fun v _ => (m v).imp_right (·.2.2 true)⟩

theorem MovesWhereRamified.cyc (h : MovesWhereRamified C L η χ) (hL : IsFld D L) : MovesWhereRamified C L (η * C.cyc) χ := fun v hv =>
  (h v hv).imp_left fun u => unr_mul u ((C.cyc_spec hL).2.2.2.1 v fun m => hv (.inl m))

theorem RealTwistOfOrderP.frob (h : RealTwistOfOrderP C L η H F) (m : v ∈ H ∪ F) : v.IsFrob L (C.mark L v).φ :=
  (Ctx.mark_isDeep h.fld.reached.le_K (h.line v m).1 (h.line v m).2).isFrob

theorem RealTwistOfOrderP.cyc (h : RealTwistOfOrderP C L η H F) : RealTwistOfOrderP C L (η * C.cyc) H F := by
  obtain ⟨t, -, re, u, -⟩ := C.cyc_spec h.fld
  have z {v} (m : v ∈ H ∪ F) := cyc_triv (C := C) h.fld (h.line v m).1 (h.frob m).mem_D (h.frob m).mem
  exact ⟨h.fld, h.line, h.nonempty, h.twist.mul t, fun g hg => congr($(h.real g hg) * $(re g hg)),
    fun g => by rw [Pi.mul_apply, mul_pow, h.pow, one_mul]; exact congrFun C.cyc_pow g,
    fun v m => unr_mul (h.unr v m) (u v (h.line v m).1.deep.1.not_mem_pPlaces),
    fun v m => by simp [h.hub v m, z (.inl m)], fun v m => by simp [h.free v m, z (.inr m)]⟩

structure RealTwistStep (C : Ctx D) (L L' : LimitField p) (η : C.UnitValuedFunctions) (H F : Set (Place p)) : Prop extends RealTwistOfOrderP C L η H F where
  mem : ∀ g, g ∈ L' ↔ g ∈ L ∧ η g = 1
  ext : RealExt D L L'
  dual : C.Dual L L' fun j : Fin p => η ^ (j : ℕ)

theorem RealTwistOfOrderP.exists_step (h : RealTwistOfOrderP C L η H F) : ∃ L', RealTwistStep C L L' η H F := by
  obtain ⟨v, hv⟩ := h.nonempty
  obtain ⟨L', a, b, d⟩ := exists_realField h.fld h.twist.1 h.real (k := 1) (by simp [h.pow])
    ⟨_, (h.frob (.inl hv)).mem, by rw [h.hub v hv, pow_one, ← C.ζ_prim.eq_orderOf]⟩
  exact ⟨L', h, a, b, by rwa [pow_one] at d⟩

namespace RealTwistStep
variable (s : RealTwistStep C L L' η H F)
include s
theorem fld' : IsFld D L' := s.ext.isFld s.fld
theorem index : L'.toSubgroup.relIndex L = p := by simp [← s.dual.card]
theorem unram (h : C.Unr L η v) : v.Unram L L' := fun g hg => (s.mem g).2 ⟨hg.2, h g hg.1 hg.2⟩
theorem I_le (m : v ∈ H ∪ F) : v.I ≤ L' := fun _ hg => s.unram (s.unr v m) ⟨hg, (s.line v m).2 hg⟩
theorem step : Step D L L' := ⟨s.fld, s.fld', gal_real s.ext, .inr s.index, fun v i => s.unram (s.twist.unr v i)⟩
theorem deg_eq (m : v ∈ H ∪ F) : deg L L' v = orderOf (η (C.mark L v).φ) := Nat.dvd_right_iff_eq.1 fun n => by
  rw [deg, ← (s.frob m).pow_mem_iff s.ext.le (s.unram (s.unr v m)), s.mem, orderOf_dvd_iff_pow_eq_one, char_pow s.twist.1 (s.frob m).mem]
  exact and_iff_right (L.toSubgroup.pow_mem (s.frob m).mem n)
theorem deg_eq_prime_of_mem (m : v ∈ H) : deg L L' v = p := by rw [s.deg_eq (.inl m), s.hub v m, ← C.ζ_prim.eq_orderOf]
theorem split (m : v ∈ F) : v.Split L L' := deg_eq_one.1 (by rw [s.deg_eq (.inr m), s.free v m, orderOf_one])
theorem movesOn (m : MovesWhereRamified C L η χ) : C.MovesOn L L' χ := fun v hv => (m v hv).imp_left s.unram
theorem reg (h : C.IsChar L χ) (r : C.Reg L χ) (m : MovesWhereRamified C L η χ) : C.Reg L' χ :=
  s.dual.reg h (s.movesOn m) r fun a b => (not_Kω s.ext.pPow a b).elim

theorem mem_prime_of_mem_prime_base (m : u ∈ H) (h : v ∈ u.prime L) : v ∈ u.prime L' := by
  obtain ⟨g, hg, rfl⟩ := h
  have φ := s.frob (.inl m)
  obtain ⟨n, -, hn⟩ := C.ζ_prim.eq_pow_of_mem_rootsOfUnity (ξ := (η g)⁻¹) (by simp [s.pow])
  have k := L.toSubgroup.pow_mem φ.mem n
  exact ⟨_, (s.mem _).2 ⟨L.toSubgroup.mul_mem hg k, by rw [s.twist.1.map_mul _ hg _ k, char_pow s.twist.1 φ.mem, s.hub u m, hn, mul_inv_cancel]⟩,
    by rw [mul_smul, Place.mem_D.1 (pow_mem φ.mem_D n)]⟩

theorem partition (h : C.Passes L χ w) (l : Lines D L w c) (hub : ∀ i, w i ∈ H) (m : MovesWhereRamified C L η χ) (hZ : Bdd Z) (e) (X : Finset ι) :
    ∃ θ a, C.Passes L' (χ * θ) w ∧ (∀ z ∈ Z, C.Unr L θ z) ∧ C.P L' C.inc (χ * θ) w e = scale (p : C.Ω) a ∧
      (Spec a fun J => C.P L C.red χ w e (J ∩ X) * C.P L C.red χ w e (J \ X)) ∧ (X = .univ → θ = 1 ∧ a = C.P L C.inc χ w e) := by
  have up (i) : (if i ∈ X then 1 else C.ζ⁻¹) ^ p = 1 := by simp [C.ζ_prim.pow_eq_one]
  obtain ⟨θ, t, val, mv, -, -, ord⟩ := Ctx.exists_twist s.fld l (fun i => if i ∈ X then 1 else C.ζ⁻¹)
    (fun i => Ctx.oneUnit_of_pow (k := 1) (by rw [pow_one]; exact congrArg Units.val (up i))) hZ (χ := fun _ : Unit => χ) fun _ => ⟨h.reg.isChar', h.reg.nondeg⟩
  have θp (g) : θ g ^ p = 1 := pow_bot.1 (ord p ⊥ (fun i => pow_bot.2 (up i)) g)
  have thr (j : ℕ) (hj : j < p) (i) : C.Through L (χ * θ * η ^ j) (w i) ↔ j = if i ∈ X then 0 else 1 := by
    rw [mul_assoc, through_mul (h.through i) (unr_mul (val i).1 (unr_pow (s.unr _ (.inl (hub i))) j)), Pi.mul_apply, Pi.pow_apply, (val i).2, s.hub _ (hub i)]
    split_ifs
    · exact ⟨fun e => C.ζ_prim.pow_inj hj hp.out.pos (by simpa using e), by rintro rfl; simp⟩
    · exact ⟨fun e => C.ζ_prim.pow_inj hj hp.out.one_lt (by simpa using (inv_mul_eq_one.1 e).symm), by rintro rfl; simp⟩
  have cong (j : ℕ) := h.reg.mul (η := θ * η ^ j) (t.1.mul (zpow_natCast η j ▸ s.twist.1.zpow j)) (RingHom.ker_ne_top C.red)
    (fun g _ => by simp [red_root' (θp g), red_root' (s.pow g)])
    fun v hv => (mv v).elim (fun a => (m v hv).imp_left fun b => unr_mul a (unr_pow b j)) fun a => .inr (a.2.2 ())
  simp only [← mul_assoc] at cong
  have m' : MovesWhereRamified C L η (χ * θ) := fun v hv => (m v hv).imp_right (h.reg.isChar'.moves_iff le_rfl ⟨.inl t.1, 1, by simp [pow_mul', θp]⟩).2
  have ps : C.Passes L' (χ * θ) w := ⟨(h.1.mul t).mono s.ext.le, s.reg (h.1.mul t).1 (by simpa using (cong 0).1) m', fun i => by
    have := through_up (cong _).1 s.ext.le ((w i).mem_prime_self _)
      ((thr _ (by split_ifs; exacts [hp.out.pos, hp.out.one_lt]) i).2 rfl) (s.I_le (.inl (hub i)))
    have k (g) (hg : g ∈ L') (j : ℕ) : (χ * θ * η ^ j) g = (χ * θ) g := by simp [((s.mem g).1 hg).2]
    exact ⟨this.1, this.2, fun g a b => (k g b _).symm.trans (this.3 g a b),
      k _ (Ctx.mark_isDeep s.fld'.reached.le_K this.1 this.2).isFrob.mem _ ▸ this.4⟩⟩
  have hb : C.IsArtinFormalismSituation L L' _ (χ * θ) w w id := ⟨s.dual, ⟨l.distinct, fun i j m => l.distinct i j (mem_prime_of_le s.ext.le m), fun _ => Place.mem_prime_self _ _,
    fun i v m => ⟨i, s.mem_prime_of_mem_prime_base (hub i) m⟩⟩, (h.1.mul t).1, s.movesOn m', ps.reg, ps.through⟩
  refine ⟨θ, fun J => C.P L C.inc (χ * θ * η ^ 0) w e (J ∩ X) * C.P L C.inc (χ * θ * η ^ 1) w e (J \ X), ps,
    fun z hz => (mv z).resolve_right fun a => a.2.1 z hz rfl, ev_injective fun t => (hb.artin C.inc e t).trans ?_, ?_, ?_⟩
  · have dn (j : Fin p) : C.down L L' (χ * θ * η ^ (j : ℕ)) w t = fun i => if (j : ℕ) = if i ∈ X then 0 else 1 then p * t i else 0 :=
      funext fun i => by simp only [Ctx.down, thr j j.2, s.deg_eq_prime_of_mem (hub i)]
    simp only [dn]
    rw [ev_scale, ev_split, Fintype.prod_eq_mul ⟨0, hp.out.pos⟩ ⟨1, hp.out.one_lt⟩ (by simp [Fin.ext_iff])]
    · simp
    rintro ⟨j, _⟩ hj
    simp only [ne_eq, Fin.mk.injEq] at hj
    simp only [show ∀ i, ¬ j = if i ∈ X then 0 else 1 by grind, if_false, Descent.ev_zero', Ctx.P, (cong j).1.A_empty, map_one]
  · refine (Spec.of_inj C.inc C.inc_injective C.red fun J => C.A L (χ * θ * η ^ 0) w e (J ∩ X) * C.A L (χ * θ * η ^ 1) w e (J \ X)).congr
      (fun J => map_mul ..) fun J => ?_
    have k (j) (hj : j < p) (J : Finset ι) (hJ : ∀ i ∈ J, j = if i ∈ X then 0 else 1) : C.red (C.A L (χ * θ * η ^ j) w e J) = C.P L C.red χ w e J :=
      (RingHom.sub_mem_ker_iff _).1 ((cong j).2 e _ (J.finite_toSet.image w) (Set.forall_mem_image.2 fun i hi => ⟨h.3 i, (thr j hj i).2 (hJ i hi)⟩))
    rw [map_mul, k 0 hp.out.pos _ (by simp), k 1 hp.out.one_lt _ (by simp)]
  rintro rfl
  obtain rfl : θ = 1 := funext fun g => by simpa using pow_bot.1 (ord 1 ⊥ (by simp) g)
  refine ⟨rfl, funext fun J => ?_⟩
  simp only [Ctx.P, show J \ .univ = ∅ by simp, (cong 1).1.A_empty]; simp

theorem fibre (h : C.Passes L χ fun _ : Unit => v) (ha : C.Anti L χ) (hi : Inert D L v) (hv : v ∈ F) (m : MovesWhereRamified C L η χ)
    (st : C.coef L (χ * η) e {v} ∣ C.ζ - 1) : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (y : κ → Place p),
      Fintype.card κ = p ∧ Lines D L' y id ∧ (∀ a, y a ∈ v.prime L) ∧ ¬ IsSym (C.P L' C.red χ y e) := by
  obtain ⟨Δ, _, _, _, Q, _⟩ := Descent.exists_quo ((hom s.twist.1).codRestrict (rootsOfUnity p C.O) fun g => s.pow g) s.ext.le
    (fun g => Subtype.ext_iff.trans ((s.mem g).trans (and_iff_right g.2)).symm) (k := 1) fun g => by rw [pow_one]; exact Subtype.ext (s.pow g)
  have l : Lines D L (fun _ : Unit => v) id := ⟨fun _ => (h.3 ()).1, fun _ => (h.3 ()).2, fun _ _ _ => rfl, fun _ => hi⟩
  have f : FreeInert D L L' _ _ _ := ⟨s.fld, s.ext, fun u hu => or_iff_not_imp_left.2 fun n =>
    ⟨(s.twist.deep hu).resolve_left (mt s.unram n), mt (s.step.unram u) n⟩, l, fun _ => s.split hv, Q.above l.distinct fun _ => s.split hv⟩
  obtain ⟨M, sk, hM⟩ := h.resid_alt ha f (s.reg h.1.1 h.2 m)
  obtain ⟨ν, hν⟩ := Q.factors s.twist.1.map_mul fun g hg => ((s.mem g).1 hg).2
  obtain ⟨a, T, -⟩ := Q.tower h s.fld'.reached l.distinct f.free (s.movesOn m) e (fun _ => (A_single _ _).trans (coef_inert s.fld h.1 h.2 ha (h.3 ()) hi e))
    (fun d => by rw [← Q.sec d, ← hν, s.pow]) hν fun _ => by rwa [A_single]
  have card := Q.card.symm.trans s.index
  have : Nontrivial Δ := Fintype.one_lt_card_iff_nontrivial.1 (card ▸ hp.out.one_lt)
  refine ⟨Unit × Δ, inferInstance, inferInstance, _, by simpa, f.lines', f.above.mem, ?_⟩
  rw [← (hM e).2]
  exact not_isSym D.p_odd Q.pGroup (by rw [(hM e).2]; exact T.map C.red) (Q.isInv (hM e).1) (sk.skew e)

end RealTwistStep

theorem not_dvd_iff {y z : C.O} (hz : z ≠ 0) : ¬ y ∣ z ↔ ∃ m, y = z * m ∧ C.red m = 0 := by
  have k (m) : ¬ z * m ∣ z ↔ C.red m = 0 := by
    rw [not_iff_comm, ← ne_eq, ← C.isUnit_iff, isUnit_iff_dvd_one, ← mul_dvd_mul_iff_left hz, mul_one]
  refine ⟨fun n => ?_, fun ⟨m, e, h⟩ => e ▸ (k m).2 h⟩
  obtain ⟨m, rfl⟩ := (ValuationRing.dvd_total y z).resolve_left n
  exact ⟨m, rfl, (k m).1 n⟩

theorem RealTwistOfOrderP.steep (s : RealTwistOfOrderP C L η H F) (r : C.Reg L χ) (t : C.Through L χ v) (hv : v ∈ F) (m : MovesWhereRamified C L η χ) (z : C.coef L χ e {v} = 0)
    (st : C.coef L (χ * C.cyc) e {v} ∣ C.ζ - 1) : C.coef L (χ * η) e {v} ∣ C.ζ - 1 ∨ C.coef L (χ * (η * C.cyc)) e {v} ∣ C.ζ - 1 := by
  obtain ⟨L₁, s₁⟩ := s.exists_step
  obtain ⟨L₂, s₂⟩ := s.cyc.exists_step
  have := Fintype.ofFinite (rootsOfUnity p C.O × rootsOfUnity p C.O)
  obtain ⟨a, ha⟩ := r.exists_groupRing (L' := L₁ ⊓ L₂) (w := fun _ : Unit => v) (Δ := rootsOfUnity p C.O × rootsOfUnity p C.O)
    (fun d => ⟨1, by rw [pow_one]; exact Prod.ext (Subtype.ext d.1.2) (Subtype.ext d.2.2)⟩)
    (.prod ((hom s.twist.1).codRestrict _ fun g => s.pow g) ((hom (C.cyc_spec s.fld).1.1).codRestrict _ fun g => congrFun C.cyc_pow g))
    (fun g hg => by
      have h1 := ((s₁.mem g).1 hg.1).2
      have h2 := ((s₂.mem g).1 hg.2).2
      rw [Pi.mul_apply, h1, one_mul] at h2
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    (fun u hu => (s₁.movesOn m u hu).elim (fun a => (s₂.movesOn (m.cyc s.fld) u hu).imp_left fun b => le_inf a b) .inr)
    (fun _ => ⟨t, le_inf (s₁.split hv) (s₂.split hv)⟩) e {()}
  simp only [A_single] at ha
  let ν₁ := (rootsOfUnity p C.O).subtype.comp (MonoidHom.fst _ (rootsOfUnity p C.O))
  let ν₂ := (rootsOfUnity p C.O).subtype.comp (MonoidHom.snd (rootsOfUnity p C.O) _)
  obtain ⟨b, hb⟩ : ((C.ζ : C.O) - 1) * (C.ζ - 1) ∣
      C.coef L (χ * (η * C.cyc)) e {v} - C.coef L (χ * η) e {v} - (C.coef L (χ * C.cyc) e {v} - C.coef L (χ * 1) e {v}) := by
    rw [ha (ν₁ * ν₂) (η * C.cyc) fun _ => rfl, ha ν₁ η fun _ => rfl, ha ν₂ C.cyc fun _ => rfl, ha 1 1 fun _ => rfl]
    simp only [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun d _ => (mul_dvd_mul (ζ_dvd d.1.2) (ζ_dvd d.2.2)).trans ⟨a d, by simp [ν₁, ν₂]; ring⟩
  by_contra! n
  simp only [not_dvd_iff (ζ_ne C)] at n
  obtain ⟨⟨x, h1, x0⟩, y, h2, y0⟩ := n
  rw [mul_one, z] at hb
  exact (not_dvd_iff (ζ_ne C)).2 ⟨y - x - (C.ζ - 1) * b, by linear_combination h2 - h1 - hb, by simp [x0, y0, red_ζ]⟩ st

end ArtinSoluble.G.PlaceDescent
