import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.Algebra
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Lemmas
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.FieldsChebotarev
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Unfolding

namespace ArtinSoluble.G.TwistRankBound
open R Charts Ctx PlaceDescent Function

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L : LimitField p} {ι κ σ K : Type} [Field K]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {χ η : C.UnitValuedFunctions} {w : ι → Place p} {u v : Place p}

theorem ev_slope (a : Finset ι → K) (t s : ι → K) : ev (slope a t) s = (ev a t)⁻¹ * ev a (t + s) := by
  rw [← ev_shift, ev, ev.eq_1 (shift a t)]; simp [slope, Finset.mul_sum, mul_assoc]

theorem slope_part {f : κ → ι} (hf : Injective f) (a : Finset ι → K) {t : ι → K} (ht : ∀ i ∉ Set.range f, t i = 0) :
    slope (part f a) (t ∘ f) = part f (slope a t) := ev_injective fun s => by
  obtain ⟨s, hs, rfl⟩ : ∃ s' : ι → K, (∀ i ∉ Set.range f, s' i = 0) ∧ s' ∘ f = s :=
    ⟨extend f s 0, fun i h => extend_apply' _ _ _ h, extend_comp hf _ _⟩
  rw [ev_part hf _ hs, ev_slope, ev_slope, ev_part hf _ ht, ← ev_part hf a (t := t + s) fun i h => by simp [ht i h, hs i h]]; rfl

theorem part_part (f : κ → ι) (g : σ → κ) (a : Finset ι → K) : part g (part f a) = part (f ∘ g) a := by
  ext; simp [part, Finset.image_image]

theorem two_unit (C : Ctx D) : IsUnit (2 : C.X.Λ) := by
  rw [← map_ofNat (algebraMap ℤ_[p] C.X.Λ) 2]
  exact .map _ (by_contra fun n => Fld.two_ne D ((map_ofNat PadicInt.toZMod 2).symm.trans (PadicInt.ker_toZMod.ge n)))

theorem two_ne (C : Ctx D) : (2 : C.κ) ≠ 0 := by
  simpa only [map_ofNat] using ((two_unit C).map (C.red.comp (algebraMap _ C.O))).ne_zero

theorem line_I (l : Line D v) : v.I ≤ D.K := fun x hx => D.K_fixed x (l.deep.1.toAbsoluteGalois_eq_one_of_mem_inertia hx)

theorem spec_red (x : σ → C.O) : Spec (fun s => C.inc (x s)) fun s => C.red (x s) :=
  .of_hom _ _ (fun a e => by rw [(map_eq_zero_iff _ C.inc_injective).1 e, map_zero]) x

variable (C L η) in
def IsPPowerOrderChar₂ : Prop := C.IsChar L η ∧ ∃ k : ℕ, ∀ g ∈ L, η g ^ p ^ k = 1

theorem IsPPowerOrderChar₂.isFin (h : IsPPowerOrderChar₂ C L η) : C.IsFin L η :=
  ⟨.inl h.1, h.2.imp fun k a g hg => by rw [pow_mul', a g hg, one_pow]⟩

theorem IsPPowerOrderChar₂.of (h : C.IsChar L η) (f : C.IsFin L η) : IsPPowerOrderChar₂ C L η := by
  refine ⟨h, f.2.imp fun k a g hg => Units.ext ?_⟩
  obtain ⟨R, -, x, hx, e⟩ := (h.zpow (p ^ k : ℕ)).oneUnit g hg
  rw [zpow_natCast, Pi.pow_apply] at e
  refine (sq_eq_one_iff.1 (by rw [← Units.val_pow_eq_pow_val, ← pow_mul', a g hg]; rfl)).resolve_right fun n => hx ?_
  rw [show x = -algebraMap C.X.Λ R 2 from Subtype.ext (by
    change _ = -algebraMap C.X.Λ C.O 2
    rw [map_ofNat]; linear_combination n - e)]
  exact ((two_unit C).map _).neg

theorem IsPPowerOrderChar₂.mul (h : IsPPowerOrderChar₂ C L χ) (h' : IsPPowerOrderChar₂ C L η) : IsPPowerOrderChar₂ C L (χ * η) := by
  obtain ⟨a, ha⟩ := h.2
  obtain ⟨b, hb⟩ := h'.2
  exact ⟨h.1.mul h'.1, a + b, fun g hg => by rw [Pi.mul_apply, mul_pow, pow_add, pow_mul, pow_mul', ha g hg, hb g hg]; simp⟩

theorem IsPPowerOrderChar₂.reg (h : IsPPowerOrderChar₂ C L η) (r : C.Reg L χ) (m : ∀ v ∉ D.pR, C.Unr L η v ∨ C.Moves L χ v) : C.Reg L (χ * η) ∧
    ∀ (σ : Type) (w : σ → Place p), (∀ i, C.Through L χ (w i) ∧ C.Through L (χ * η) (w i)) →
      C.P L C.red (χ * η) w = C.P L C.red χ w := by
  obtain ⟨k, hk⟩ := h.2
  obtain ⟨a, b⟩ := r.mul h.1 (RingHom.ker_ne_top C.red) (fun g hg => by simp [red_root (hk g hg)]) m
  exact ⟨a, fun σ w t => funext₂ fun e J => (RingHom.sub_mem_ker_iff _).1
    (b e (w '' J) (J.finite_toSet.image w) fun _ ⟨i, _, e⟩ => e ▸ t i)⟩

theorem unr_prime (h : C.IsChar L η) (m : v ∈ u.prime L) (a : C.Unr L η u) : C.Unr L η v := by
  obtain ⟨g, hg : g ∈ L, rfl⟩ := m
  intro x hx hL
  have k : g⁻¹ * x * g ∈ L := mul_mem (mul_mem (inv_mem hg) hL) hg
  have := h.map_mul g hg _ k
  rw [a _ (Place.mem_I_smul.1 hx) k, mul_assoc, mul_inv_cancel_left, h.map_mul x hL g hg] at this
  simpa using this

theorem unr_mul (a : C.Unr L χ v) (b : C.Unr L η v) : C.Unr L (χ * η) v := fun g h k => by simp [a g h k, b g h k]

theorem through_mul (t : C.Through L χ v) (a : C.Unr L η v) : C.Through L (χ * η) v ↔ η (C.mark L v).φ = 1 :=
  ⟨fun h => by simpa [← mul_assoc, t.eq] using h.eq, fun h => ⟨t.line, t.unram, unr_mul t.unr a, by simp [h, t.eq]⟩⟩

theorem primesOf_iff {w : σ → Place p} : v ∈ primesOf L (Set.range w) ↔ ∃ i, v ∈ (w i).prime L := Set.exists_range_iff

open Classical in
theorem unfold_spec (hL : IsFld D L) {z : κ → Place p} {c : κ → κ} (hw : Lines D L (Sum.elim w z) (Sum.map id c))
    (gd : ∀ y, D.Good (z y)) (h : C.Nice L χ (Sum.elim w z)) {θ : Bool → C.UnitValuedFunctions} (fin : ∀ b, IsPPowerOrderChar₂ C L (θ b))
    (m : ∀ b, ∀ v ∉ D.pR, C.Unr L (θ b) v ∨ C.Moves L χ v) (tw : ∀ b i, C.Through L (χ * θ b) (w i))
    (uz : ∀ b y, C.Unr L (θ b) (z y)) :
    ∃ ψ, C.Nice L ψ w ∧ C.Dominates L (primesOf L (Set.range w)) ψ χ ∧ ∀ (t : κ → C.O) (s : Bool → κ → C.κ),
      (∀ y, t (c y) = -t y) → (∀ b y, s b y = if C.Through L (χ * θ b) (z y) then C.red (t y) else 0) →
      (∀ b e, ev (C.P L C.red χ (Sum.elim w z) e) (Sum.elim 0 (s b)) ≠ 0) →
      Spec (fun x : Bool × Bool × Finset ι => C.P L C.inc (ψ * θ x.1) w x.2.1 x.2.2)
        fun x => part Sum.inl (slope (C.P L C.red χ (Sum.elim w z) x.2.1) (Sum.elim 0 (s x.1))) x.2.2 := by
  have hK := hL.reached.le_K
  have l1 : Lines D L w id := hw.comp Sum.inl_injective fun _ => rfl
  have l2 : Lines D L z c := hw.comp Sum.inr_injective fun _ => rfl
  set w' := Sum.elim w z
  have uq : ∀ {v i j}, v ∈ (w' i).prime L → v ∈ (w' j).prime L → i = j := fun a b => hw.distinct _ _ (mem_prime_trans (mem_prime_symm b) a)
  have mem : ∀ {v}, v ∈ primesOf L (Set.range w) ∪ primesOf L (Set.range z) ↔ ∃ i, v ∈ (w' i).prime L := by
    simp [primesOf_iff, w']
  have gZ : ∀ v ∈ primesOf L (Set.range z), D.Good v := by
    rintro _ ⟨_, ⟨y, rfl⟩, g, hg, rfl⟩; exact (D.good_smul (D.K_le_F (hK hg))).2 (gd y)
  obtain ⟨ψ, tψ, U, aψ, gψ, -⟩ := exists_unfolds True hL (l1.cSet hL) (l2.cSet hL) (Set.disjoint_left.2 (by
      rintro v ⟨_, ⟨i, rfl⟩, a⟩ ⟨_, ⟨y, rfl⟩, b⟩; exact Sum.inl_ne_inr (@uq v (.inl i) (.inr y) a b)))
    (fun v a => not_inert hK (.inr (gZ v a))) h.twist h.reg
    (fun v a => let ⟨i, a⟩ := mem.1 a; through_prime h.reg a (h.through i)) (fun _ => h.anti) bdd_empty
  obtain ⟨rψ, thψ, -⟩ := U.dominates.simple (w := w) le_rfl h.reg fun i =>
    ⟨mem_primesOf (Place.mem_prime_self _ _), h.through (.inl i)⟩
  refine ⟨ψ, ⟨⟨tψ, rψ, thψ⟩, gψ h.good gZ, aψ trivial⟩, U.dominates, fun t s ht hs n => ?_⟩
  obtain ⟨T, T1, T0⟩ : ∃ T : Place p → C.Ω, (∀ {v i}, v ∈ (w' i).prime L → T v = C.inc (Sum.elim 0 t i)) ∧
      ∀ v, (¬ ∃ i, v ∈ (w' i).prime L) → T v = 0 :=
    ⟨fun v => if h : ∃ i, v ∈ (w' i).prime L then C.inc (Sum.elim 0 t h.choose) else 0, fun {v i} a => by
      have h : ∃ i, v ∈ (w' i).prime L := ⟨i, a⟩
      exact (dif_pos h).trans (by rw [uq h.choose_spec a]), fun v a => dif_neg a⟩
  have cj : ∀ {v i}, v ∈ (w' i).prime L → D.c • v ∈ (w' (Sum.map id c i)).prime L := fun a =>
    mem_prime_trans (psmul hL.conj_mem a) (hw.conj _)
  have sT : Slopes D L True (primesOf L (Set.range z)) T := by
    refine ⟨fun v hv => ?_, fun g hg v => ?_, fun _ v => ?_⟩ <;> rcases _root_.em (∃ i, v ∈ (w' i).prime L) with ⟨i, a⟩ | a
    · rcases i with i | y
      · simp [T1 a]
      · exact (hv (primesOf_iff.2 ⟨y, a⟩)).elim
    · exact T0 v a
    · rw [T1 a, T1 (mem_prime_trans (smul_mem_prime hg v) a)]
    · rw [T0 v a, T0 _ fun ⟨i, b⟩ => a ⟨i, mem_prime_trans (mem_prime_symm (smul_mem_prime hg v)) b⟩]
    · rw [T1 a, T1 (cj a)]; cases i <;> simp [ht]
    · rw [T0 v a, neg_zero, T0 _ fun ⟨i, b⟩ => a ⟨_, mem_prime_trans (mem_prime_symm (Fld.cc hL v)) (cj b)⟩]
  let S : Sp C.Ω C.κ := ⟨C.O, C.inc, C.red, C.inc_injective, fun a => (C.isUnit_iff a).2⟩
  have r := fun b => (fin b).reg h.reg (m b)
  let X (b) := {i // C.Through L (χ * θ b) (w' i)}
  have s1 : ∀ b e (J : Finset (X b)), S.R (C.P L C.inc (χ * θ b) (w' ∘ Subtype.val) e J)
      (part Subtype.val (C.P L C.red χ w' e) J) := fun b e J => by
    rw [← P_comp, ← (r b).2 (X b) (w' ∘ Subtype.val) fun i => ⟨h.through i, i.2⟩]; exact ⟨_, rfl, rfl⟩
  have s2 : ∀ b (i : X b), S.R (T (w' i) / deg L L (w' i)) ((Sum.elim (0 : ι → C.κ) (s b) ∘ Subtype.val) i) := fun b i => by
    rw [deg_eq_one.2 inf_le_right, Nat.cast_one, div_one, T1 (Place.mem_prime_self _ _)]
    refine ⟨_, rfl, ?_⟩
    obtain ⟨i | y, hi⟩ := i
    exacts [map_zero _, ((hs b y).trans (if_pos hi)).symm]
  have s3 : ∀ b, ∀ i ∉ Set.range (Subtype.val : X b → _), Sum.elim (0 : ι → C.κ) (s b) i = 0 := by
    rintro b (i | y) hi
    exacts [rfl, (hs b y).trans (if_neg fun a => hi ⟨⟨.inr y, a⟩, rfl⟩)]
  have n' := fun b e => (ev_part Subtype.val_injective (C.P L C.red χ w' e) (s3 b)).trans_ne (n b e)
  refine (U.spec T sT (Bool × Bool × Finset ι) (fun _ => L) (θ ·.1) (·.2.1) (X ·.1) (fun _ => w' ∘ Subtype.val)
    (fun x => x.2.2.image fun i => ⟨.inl i, tw x.1 i⟩) (fun x => ?_) (fun x => ?_)
    (fun x => (Sp.ev (s1 x.1 x.2.1) (s2 x.1)).ne_zero (n' _ _))).trans
      (S.spec fun x => Sp.slope (s1 x.1 x.2.1) (s2 x.1) (n' _ _) _) |> (congrArg₂ Spec (funext fun x => ?_) (funext fun x => ?_)).mp
  · exact (congrFun (P_comp (w := w' ∘ (Subtype.val : X x.1 → _)) C.inc (fun i => ⟨.inl i, tw x.1 i⟩) x.2.1) x.2.2).symm
  · rw [slope_part Subtype.val_injective _ (s3 _), part, Finset.image_image]; rfl
  · refine ⟨le_rfl, (fin _).isFin, (r _).1, ?_, fun i j a => Subtype.ext (hw.distinct _ _ a),
      fun i => mem.2 ⟨i, Place.mem_prime_self _ _⟩, fun i => i.2, ?_⟩ <;> rintro v ⟨_, ⟨y, rfl⟩, a⟩
    · exact ⟨I_le_prime (gal_self L) a (l2.unram y), unr_prime (fin _).1 a (uz _ y)⟩
    · exact fun t => ⟨⟨.inr y, through_prime (r _).1 (mem_prime_symm a) t⟩, a⟩
  · exact Finset.forall_mem_image.2 fun i _ => mem_primesOf (Place.mem_prime_self _ (w i))

theorem separates (h : C.Ample L) (hL : IsLayer D L) (hw : Lines D L w id) (sp : ∀ i, (w i).Split D.K L)
    (en : enough (rk D L) ≤ Fintype.card ι) {η : Bool → C.UnitValuedFunctions} (fin : ∀ e, IsPPowerOrderChar₂ C L (η e))
    (uv : ∀ e, C.Unr L (η e) v ∧ C.Unr L (η e) (D.c • v)) (ui : ∀ e x, Inert D L x → C.Unr L (η e) x)
    (triv : ∀ e i, ∀ g ∈ (w i).D, g ∈ L → η e g = 1) (l : Line D v) (gd : D.Good v) (sv : v.Split D.K L)
    (ne : η false (C.mark L v).φ ≠ η true (C.mark L v).φ) :
    ∃ χ, C.Nice L χ w ∧ (∀ e, C.Reg L (χ * η e)) ∧ ¬ InC (rk D L) (fun e => C.P L C.inc (χ * η e) w e).uncurry ∧
      ∀ e, C.A L (χ * η false) w e ≠ C.A L (χ * η true) w e := by
  have hF := hL.isFld
  have hK := hF.reached.le_K
  let z (b : Bool) := cond b (D.c • v) v
  have lz : ∀ y, Line D (z y) := Bool.forall_bool.2 ⟨l, l.smul D.conjugation_mem_conjugationFixedField⟩
  have gz : ∀ y, D.Good (z y) := Bool.forall_bool.2 ⟨gd, (D.good_smul (D.basicData_Kc_le_F D.conjugation_mem_conjugationFixedField)).2 gd⟩
  have sz : ∀ y, (z y).Split D.K L := Bool.forall_bool.2 ⟨sv, ((Fld.nm_of_mem_Kc₂ D.conjugation_mem_conjugationFixedField).split (Fld.nm_c_of_isFld hF)).2 sv⟩
  have nz := fun y => not_inert hK (.inr (gz y))
  have hw' : Lines D L (Sum.elim w z) (Sum.map id not) := by
    refine ⟨Sum.forall.2 ⟨hw.line, lz⟩, Sum.forall.2 ⟨hw.unram, fun y => I_le_of_split (sz y) (line_I (lz y))⟩, ?_,
      Sum.forall.2 ⟨hw.conj, Bool.forall_bool.2 ⟨Place.mem_prime_self _ _, Fld.cc hF v⟩⟩⟩
    rintro (i | i) (j | j) a
    · rw [hw.distinct i j a]
    · exact (nz j (inert_prime hF a (hw.conj i))).elim
    · exact (nz i (inert_prime hF (mem_prime_symm a) (hw.conj j))).elim
    · cases i <;> cases j
      exacts [rfl, (nz false a).elim, (nz false (mem_prime_symm a)).elim, rfl]
  have uη : ∀ e i, C.Unr L (η e) (Sum.elim w z i) := fun e =>
    Sum.forall.2 ⟨fun i => ui e _ (hw.conj i), Bool.forall_bool.2 (uv e)⟩
  obtain ⟨U, hU⟩ := exists_univ (two_ne C) (hw'.invol hF) (rk D L)
  obtain ⟨χ, hχ, full, mv⟩ : ∃ χ, C.Nice L χ (Sum.elim w z) ∧ Spec (C.P L C.red χ (Sum.elim w z)).uncurry (polys U) ∧
      ∀ e x, C.Unr L (η e) x ∨ C.Moves L χ x := by
    obtain ⟨χ, hχ, full⟩ := h _ _ _ hw' (Sum.forall.2 ⟨sp, sz⟩)
    obtain ⟨ψ, t, -, d, a, g, m, -⟩ := exists_dominates (χ := fun _ : Unit => χ) hF hw'
      (fun _ => ⟨hχ.twist, hχ.reg.nondeg, hχ.through⟩) (M := {x | ∃ e, ¬ C.Unr L (η e) x})
      (by simp only [Bool.exists_bool]; exact bdd_union (fin false).1.bdd (fin true).1.bdd)
      (fun x ⟨e, n⟩ => ⟨mt (ui e x) n, fun i a => n (unr_prime (fin e).1 a (uη e i))⟩) bdd_empty
    obtain ⟨r, th, dom⟩ := (d ()).simple (w := Sum.elim w z) le_rfl hχ.reg fun i =>
      ⟨mem_primesOf (Place.mem_prime_self _ _), hχ.through i⟩
    exact ⟨ψ, ⟨⟨t, r, th⟩, g fun _ => hχ.good, a fun _ => hχ.anti⟩, (dom.spec C.red).trans (full U hU.1),
      fun e x => (em _).imp_right fun n => m x ⟨e, n⟩⟩
  obtain ⟨k, hk⟩ := (fin false).2
  let u : ι ⊕ Bool → C.Oˣ := Sum.elim 1 fun b => cond b (η false (C.mark L v).φ) (η false (C.mark L v).φ)⁻¹
  have hu : ∀ i, (u i : C.O) ^ p ^ k = 1 := fun i => by
    rw [← Units.val_pow_eq_pow_val, Units.val_eq_one]
    rcases i with i | _ | _ <;> simp [u, hk _ (mark_isDeep (C := C) hK l (hw'.unram (.inr false))).isFrob.1]
  obtain ⟨ν, tν, vν, mν, aν, -, oν⟩ := exists_twist (χ := fun _ : Unit => χ) hF hw' u (fun i => oneUnit_of_pow (hu i))
    bdd_empty fun _ => ⟨hχ.reg.isChar', hχ.reg.nondeg⟩
  have fν : IsPPowerOrderChar₂ C L ν := ⟨tν.isChar, k, fun g _ => Units.ext (sub_eq_zero.1 (oν _ ⊥ (fun i => sub_eq_zero.2 (hu i)) g))⟩
  have m1 : ∀ x ∉ D.pR, C.Unr L ν x ∨ C.Moves L χ x := fun x _ => (mν x).imp_right (·.2.2 ())
  have m2 : ∀ e, ∀ x ∉ D.pR, C.Unr L (ν * η e) x ∨ C.Moves L χ x := fun e x hx =>
    (m1 x hx).elim (fun a => (mv e x).imp_left (unr_mul a)) .inr
  have tw : ∀ {χ i}, C.Through L χ (w i) → C.Through L (χ * ν) (w i) := fun {_ i} t =>
    (through_mul t (vν (.inl i)).1).2 (vν (.inl i)).2
  obtain ⟨ψ, hψ, d, key⟩ := unfold_spec hF hw' gz hχ (fun e => fν.mul (fin e)) m2
    (fun e i => mul_assoc χ ν (η e) ▸ ((tw (hχ.through (.inl i))).mul_iff hK (.inl (fin e).1)).2 (triv e i))
    fun e y => unr_mul (vν (.inr y)).1 (uη e (.inr y))
  obtain ⟨m, hm, key⟩ : ∃ m : Bool → Bool → ℤ, (m false false : C.κ) ≠ m true false ∧ ∀ s : C.κ,
      (∀ e (m : Bool → ℤ), (den (U e) fun y => m y * s).det ≠ 0) → 
      Spec (fun x : Bool × Bool × Finset ι => C.P L C.inc (ψ * (ν * η x.1)) w x.2.1 x.2.2)
        fun x => pminor (sl (U x.2.1) fun y => m x.1 y * s) x.2.2 := by
    classical
    let m (b y : Bool) : ℤ := if C.Through L (χ * (ν * η b)) (z y) then cond y (-1) 1 else 0
    refine ⟨m, ?_, fun s n => ?_⟩
    · have : ∀ b, C.Through L (χ * (ν * η b)) (z false) ↔ η false (C.mark L v).φ = η b (C.mark L v).φ := fun b =>
        (through_mul (hχ.through (.inr false)) (unr_mul (vν _).1 (uη b _))).trans
          (by rw [Pi.mul_apply, (vν _).2]; exact inv_mul_eq_one)
      simp [m, this, ne]
    obtain ⟨x, gen⟩ := exists_generic (σ' := Unit) (C.P L C.red χ (Sum.elim w z)).uncurry
    obtain ⟨S, hS⟩ := Sp.of_spec (gen _ _ (fun _ => s) full)
    obtain ⟨t, ht⟩ := C.red_surjective (x ())
    have s1 : ∀ e J, S.R (C.P L C.red χ (Sum.elim w z) e J) (pminor (U e) J) := fun e J => hS (.inl (e, J))
    have s2 : ∀ b (i : ι ⊕ Bool), S.R (Sum.elim 0 (fun y => m b y * x ()) i) (Sum.elim 0 (fun y => m b y * s) i) := fun b =>
      Sum.forall.2 ⟨fun _ => .zero, fun y => (Sp.R.int _).mul (hS (.inr ()))⟩
    have n' := fun b e => (ev_eq (U e) _).trans_ne (n e (m b))
    refine (key (fun y => cond y (-t) t) (fun b y => m b y * x ()) (by simp) (fun b y => by cases y <;> simp [m, ht])
      fun b e => (Sp.ev (s1 e) (s2 b)).ne_zero (n' b e)).trans (S.spec fun x => ?_)
    rw [pminor_sl (n _ _)]
    exact Sp.slope (s1 _) (s2 _) (n' _ _) _
  have no := fun a => hm (slopes_eq (two_ne C) Bool.not_not (even_rk hK)
    ⟨en, by unfold enough at en; simp; omega⟩ hU m a false)
  refine ⟨ψ * ν, ⟨⟨hψ.twist.mul tν, d.reg L le_rfl ν fν.isFin (fν.reg hχ.reg m1).1, fun i => tw (hψ.through i)⟩,
    fun x a b => unr_mul (hψ.good x a b) ((mν x).resolve_right fun c => b c.1), fun g hg => ?_⟩, ?_⟩
  · rw [Pi.mul_apply, hψ.anti g hg, aν (by rintro (i | _ | _) <;> simp [u]) g hg, ← mul_inv]; rfl
  simp only [mul_assoc]
  refine ⟨fun e => d.reg L le_rfl _ (fν.mul (fin e)).isFin ((fν.mul (fin e)).reg hχ.reg (m2 e)).1,
    fun a => no fun s n => inC_of_spec a ((key s n).comp fun x : Bool × Finset ι => (x.1, x)), fun e a => no fun s n => ?_⟩
  obtain ⟨S, hS⟩ := Sp.of_spec (key s n)
  have q := fun J => (hS (false, e, J)).unique (hS (true, e, J)) (congrArg C.inc (congrFun a J))
  refine (congrArg (InC _) ?_).mp (inC_polys_of_rank_le (r := rk D L) (G := fun b => sl (U b) fun y => m (!e) y * s) ?_)
  · ext ⟨b, J⟩
    dsimp only at q
    cases e <;> cases b <;> simp only [polys, Bool.not_false, Bool.not_true, q]
  · rw [diff, sl_sub (n _ _) (n _ _)]
    exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_left _ _).trans hU.rank)

end ArtinSoluble.G.TwistRankBound
