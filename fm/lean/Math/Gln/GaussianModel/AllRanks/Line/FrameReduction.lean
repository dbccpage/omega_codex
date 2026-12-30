import Gln.GaussianModel.AllRanks.Line.Defs
import Gln.GaussianModel.AllRanks.Line.Cells
import Gln.GaussianModel.AllRanks.Line.VirtualPoints
import Gln.GaussianModel.AllRanks.Line.RanksAtInfinity

noncomputable section
namespace Grand.Line
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Copying Filter Topology
open Maass.Values (Big)

variable {k k' : Lin} [Tensor k] [Tensor k'] {G : HaarGroup} {P P' : Type} [MulAction G P] [Points G P] [MulAction G P'] [Points G P']
  {C : Maass.Curve k G P} {C' : Maass.Curve k' G P'} {T T' : Flagged k G P} {N : SubField k} {w e : ℝ}

theorem excess_inf_sup_eq_mul₂ {S : Set Site} {X N X' N' : k.Sub Unit} (x : On S X) (n : On S N) (x' : On Sᶜ X') (n' : On Sᶜ N') : exc (N ⊓ N') (X ⊔ X') = exc N X * exc N' X' := by
  have h := rk_sup_add_inf (X ⊓ N ⊓ N') (N ⊓ (X' ⊓ N'))
  have r {A B : k.Sub Unit} (a : On S A) (b : On Sᶜ B) := (On.indep_compl a b).rk_inf
  have a := (On S).inf x n; have b := (On Sᶜ).inf x' n'
  rw [show X ⊓ N ⊓ N' ⊓ (N ⊓ (X' ⊓ N')) = X ⊓ N ⊓ (X' ⊓ N') by ac_rfl, r a b, r a n', r n b] at h
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm _ (X ⊔ X'), sup_inf_eq x n x' n', r n n', inf_comm N X, inf_comm N' X']; linarith

theorem rankExcess_sup_inf_le_mul [Complete k] {S : Set Site} {X X' Y L M : k.Sub Unit} (x : On S X) (x' : On S X') (o : On Sᶜ L) (o' : On Sᶜ M) (l : L ≤ M) (h : Y ≤ X' ⊔ L) (h' : Y ≤ M) :
    exc Y (L ⊔ X ⊓ M) ≤ exc M L * exc X' X := by
  grw [le_inf h h', sup_comm X', sup_inf_assoc_of_le _ l, sup_comm, Values.excess_sup_eq_of_le le_sup_left, ← sup_inf_assoc_of_le _ l, Values.excess_inf_eq_of_le inf_le_right, sup_comm L,
    excess_inf_sup_eq_mul₂ x x' o o', mul_comm]

theorem rankExcess_K_zero_le_unit_mul {T : Frame k G P} {L} (l : L ≤ T.K 0) (p : 0 ≤ e) (r : rk L = T.unit * max (T.width - e) 0) : exc (T.K 0) L ≤ T.unit * e := by
  rw [excess_of_ge₂ l, r, T.rk_K, ← mul_sub, Divisor.mass_zero, mul_le_mul_iff_right₀ T.unit_pos]; grind

variable (G) in
theorem exists_disjoint_pair [NoncompactSpace G] {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : ∃ ψ φ : Profile G, ψ.mass = a ∧ φ.mass = b ∧ Disjoint ψ φ :=
  let ⟨φ, h⟩ := exists_profile_mass G q; let ⟨ψ, e, d⟩ := φ.exists_disjoint (1 : G) p; ⟨_, φ, by simpa, h, d⟩

def Flagged.value (T : Flagged k G P) {x : Maass.PPoint N k'} {o o'} {U : Frame k' G P'} (h : ValueAt x o o' T.toFrame U) (m : ∀ e, N (T.I e)) : Flagged k' G P' :=
  ⟨U, fun e => x (T.I e), fun _ _ l => x.mono (m _) (m _) (T.anti l), fun e => h.K_zero ▸ x.mono (m e) h.mem.K_zero (T.I_le e),
    fun e => h.sites ▸ x.on (m e) (T.on_I e), fun p => by rw [x.rk_eq (m _), T.rk_I p, h.unit, h.width]⟩

variable [Complete k]

variable (C) in
structure Family where
  set : Set (Flagged k G P)
  mem {T : _} : T ∈ set → T.toFrame ∈ C.frames
  move_mem {T : _} : T ∈ set → ∀ g, T.move g ∈ set
  widths {w : ℝ} : 0 < w → ∃ T ∈ set, T.width = w
  cross {T T' : _} : T ∈ set → T' ∈ set → Disjoint T.sites T'.sites → T.Cross T'

namespace Family
variable (𝓕 : Family C)

def Bezout : Prop := ∀ ⦃T T'⦄, T ∈ 𝓕.set → T' ∈ 𝓕.set → Disjoint T.sites T'.sites → T.Bezout T'

theorem exists_pair {w'} (p : 0 < w) (p' : 0 < w') : ∃ T ∈ 𝓕.set, ∃ T' ∈ 𝓕.set, T.width = w ∧ T'.width = w' ∧ Disjoint T.sites T'.sites :=
  let ⟨T, m, e⟩ := 𝓕.widths p; let ⟨T', m', e'⟩ := 𝓕.widths p'; let ⟨g, d⟩ := Site.exists_disjoint T'.countable T.countable
  ⟨T, m, _, 𝓕.move_mem m' g, e, e', d⟩

variable [IsRich k]

include 𝓕 in
theorem rk_D {T T' : Frame k G P} (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites) (ψ : Profile G) :
    rk (T.D T' ψ) = T.unit * T'.unit * (max (T.width - ψ.mass) 0 * max (T'.width - ψ.mass) 0) := by
  refine (rk_D_le d ψ).antisymm ?_
  obtain z | p := le_or_gt T.width 0
  · simp [z.trans ψ.mass_nonneg, rk_nonneg]
  obtain z | p' := le_or_gt T'.width 0
  · simp [z.trans ψ.mass_nonneg, rk_nonneg]
  obtain ⟨U, u, U', u', e, e', s⟩ := 𝓕.exists_pair p p'
  rw [← le_div_iff₀' (mul_pos T.unit_pos T'.unit_pos), ← Curve.rk_D_eq m m' d (𝓕.mem u) (𝓕.mem u') s e e', (𝓕.cross u u' s).rk_D, e, e',
    mul_div_cancel_left₀ _ (mul_pos U.unit_pos U'.unit_pos).ne']

theorem exists_pPoint (v : C.Var) (h : ∀ T ∈ 𝓕.set, T.Over v.const v.base ∧ ∀ e, v.const (T.I e)) : ∃ p : Maass.PPoint v.field k, p.Fixes v.const ∧
    (∀ (ι : Type) [Finite ι] (A : k.Sub ι), v.field A → v.const (p A)) ∧ ∀ T ∈ 𝓕.set, ∀ ψ : Profile G, p (T.K (ψ.about v.pt)) = T.I ψ.mass := by
  let cell {T} (m : T ∈ 𝓕.set) (ψ : Profile G) : Cell v := ⟨T.toFrame, ψ, T.I ψ.mass, ⟨𝓕.mem m, (h T m).1⟩, (h T m).2 _, T.I_le _, T.on_I _, T.rk_I ψ.mass_nonneg⟩
  refine (Cells.exists_point ⟨{c | ∃ T, ∃ m : T ∈ 𝓕.set, ∃ ψ, cell m ψ = c}, fun ⟨_, m, ψ, e⟩ g => e ▸ ⟨_, 𝓕.move_mem m g, ψ, rfl⟩, .of_forall fun α w => ?_, ?_⟩).imp
    fun p h => ⟨h.1, h.2.1, fun T m ψ => h.2.2 _ ⟨T, m, ψ, rfl⟩⟩
  · obtain ⟨T, m, e⟩ := 𝓕.widths (lt_max_of_lt_right (b := w) one_pos)
    exact ⟨_, ⟨T, m, α, rfl⟩, rfl, (le_max_left ..).trans e.ge⟩
  rintro _ ⟨T, m, α, rfl⟩ ε p
  filter_upwards [Values.thin_Ioo (div_pos p T.unit_pos)]
  rintro _ ⟨q, l⟩ _ ⟨U, u, β, rfl⟩ rfl (d : Disjoint T.sites U.sites)
  change 0 < β.mass at q; change β.mass < _ at l
  change exc (T.D U.toFrame α) (U.I β.mass ⊔ T.I α.mass ⊓ U.K 0) ≤ U.unit * β.mass * ε
  have b : T.D U.toFrame α ≤ T.I (max (α.mass - β.mass) 0) ⊔ U.I β.mass := by
    obtain z | z := le_total (α.mass - β.mass) 0
    · rw [T.I_of_nonpos (max_le z le_rfl)]; exact (T.D_le ..).trans (inf_le_left.trans le_sup_left)
    · rw [max_eq_left z]; exact (𝓕.cross m u d).box z q.le (by simp)
  have x : exc (T.I (max (α.mass - β.mass) 0)) (T.I α.mass) ≤ ε := by
    rw [excess_of_ge₂ (T.anti (by simp [q.le])), T.rk_I (le_max_right ..), T.rk_I α.mass_nonneg, ← mul_sub, ← le_div_iff₀' T.unit_pos]; grind
  have y := rankExcess_K_zero_le_unit_mul (U.I_le _) q.le (U.rk_I q.le)
  exact (rankExcess_sup_inf_le_mul (T.on_I _) (T.on_I _) (On.compl (U.on_I _) d) (On.compl (U.on_K 0) d) (U.I_le _) b ((T.D_le ..).trans inf_le_right)).trans
    (mul_le_mul y x (exc_nonneg ..) ((exc_nonneg ..).trans y))

section
variable [Complete k'] [IsRich k'] {x : Maass.PPoint N k'} {o : P} {o' : P'}

include 𝓕 in
theorem value_D {T T' U U'} (h : ValueAt x o o' T U) (h' : ValueAt x o o' T' U') (m : T ∈ C.frames) (m' : T' ∈ C.frames) (u : U ∈ C'.frames) (u' : U' ∈ C'.frames)
    (d : Disjoint T.sites T'.sites) (ψ) : x (T.D T' ψ) = U.D U' ψ :=
  x.eq_of_le (mem_D m m' d h.mem h'.mem ψ) (h.D_le h' m m' u u' d ψ) <|
    (rk_D_le (by rwa [h.sites, h'.sites]) ψ).trans (by rw [𝓕.rk_D m m' d, h.unit, h'.unit, h.width, h'.width])

def value (wide : ∀ w > 0, ∃ T ∈ 𝓕.set, T.width = w ∧ (∀ e, N (T.I e)) ∧ ∃ U ∈ C'.frames, ValueAt x o o' T.toFrame U) : Family C' where
  set := {U | U.toFrame ∈ C'.frames ∧ ∃ T ∈ 𝓕.set, ValueAt x o o' T.toFrame U.toFrame ∧ ∀ e, N (T.I e) ∧ U.I e = x (T.I e)}
  mem := And.left
  move_mem := fun ⟨u, _, m, h, i⟩ g => ⟨C'.move_mem u g, _, 𝓕.move_mem m g, h.move g, fun e => ⟨N.perm_mem g (i e).1, by simp [(i e).2, x.map_perm g (i e).1]⟩⟩
  widths p := let ⟨T, m, e, i, _, u, h⟩ := wide _ p; ⟨T.value h i, ⟨u, T, m, h, fun e => ⟨i e, rfl⟩⟩, h.width.trans e⟩
  cross := fun {U U'} ⟨u, T, m, h, i⟩ ⟨u', T', m', h', i'⟩ d => by
    rw [h.sites, h'.sites] at d
    have e := 𝓕.value_D h h' (𝓕.mem m) (𝓕.mem m') u u' d
    have n := mem_D (𝓕.mem m) (𝓕.mem m') d h.mem h'.mem
    refine ⟨fun ψ => by rw [← e, x.rk_eq (n ψ), (𝓕.cross m m' d).rk_D, h.unit, h'.unit, h.width, h'.width], fun {ψ a b} p q l => ?_⟩
    rw [← e, (i a).2, (i' b).2, ← x.map_sup_of_indep (i a).1 (i' b).1 (On.indep (T.on_I a) (T'.on_I b) d)]
    exact x.mono (n ψ) (N.sup (i a).1 (i' b).1) ((𝓕.cross m m' d).box p q l)

end

theorem exists_pt (b : Big C) : ∃ x : Pt b, (∀ g : G, g • x = x) ∧ ∀ T ∈ 𝓕.set, ∀ ψ : Profile G, x.K T.toFrame ψ = T.I ψ.mass := by
  obtain ⟨o⟩ := Points.nonempty G (P := P)
  have v {T} (m : T ∈ 𝓕.set) := valueAt_ext b.e (𝓕.mem m) o
  obtain ⟨p, f, c, h⟩ := (𝓕.value (C' := b.C') fun _ p => let ⟨T, m, e⟩ := 𝓕.widths p; ⟨T, m, e, fun _ => trivial, _, b.e.mem (𝓕.mem m), v m⟩).exists_pPoint b.u
    fun U ⟨u, T, _, h, i⟩ => ⟨((Curve.Ground.mem_frames_iff (b.rational o)).2 ⟨u, fun ψ => h.K ψ ▸ b.const _⟩).2, fun e => (i e).2 ▸ b.const _⟩
  have K (T) (m : T ∈ 𝓕.set) (ψ : Profile G) : (Pt.of p f c).K T.toFrame ψ = T.I ψ.mass :=
    (congrArg (back b ·) (h (T.value (v m) fun _ => trivial) ⟨b.e.mem (𝓕.mem m), T, m, v m, fun _ => ⟨trivial, rfl⟩⟩ ψ)).trans (back_emb b _)
  obtain ⟨T, m, e⟩ := 𝓕.widths one_pos
  exact ⟨_, fun g => Pt.eq_of_K (𝓕.mem m) (e ▸ one_pos) fun ψ => by rw [Pt.smul_K _ (𝓕.mem m), K T m, K T m, Divisor.mass_about], K⟩

theorem rk_D_inf (m : T ∈ 𝓕.set) (m' : T' ∈ 𝓕.set) (d : Disjoint T.sites T'.sites) (ψ : Profile G) (p : 0 ≤ e) :
    rk (T.D T'.toFrame ψ ⊓ T'.I e) = T.unit * T'.unit * (max (T.width - ψ.mass) 0 * max (T'.width - e - ψ.mass) 0) := by
  obtain ⟨x, -, h⟩ := 𝓕.exists_pt (Values.exists_big C).some
  obtain ⟨φ, rfl⟩ := exists_profile_mass G p
  rw [← h T' m', x.rk_D_inf (𝓕.mem m) (𝓕.mem m') d ψ φ (Points.nonempty G).some, 𝓕.rk_D (𝓕.mem m) (C.sub_mem (𝓕.mem m') _) d]; simp

variable {𝓕}

theorem Bezout.value [Complete k'] [IsRich k'] {x : Maass.PPoint N k'} {o : P} {o' : P'} (b : 𝓕.Bezout) (f : FaithfulSMul G P') (wide) :
    (𝓕.value (C' := C') (x := x) (o := o) (o' := o') wide).Bezout := fun U U' u u' s ψ φ l => by
  have z := (Divisor.mass_nonneg _).trans l
  have r := (𝓕.value wide).rk_D_inf u u' s (ψ ⊓ φ) (mul_nonneg two_pos.le z)
  obtain ⟨u, T, m, h, -⟩ := u; obtain ⟨u', T', m', h', i⟩ := u'
  have d : Disjoint T.sites T'.sites := by rwa [← h.sites, ← h'.sites]
  have e := 𝓕.value_D h h' (𝓕.mem m) (𝓕.mem m') u u' d
  have n := mem_D (𝓕.mem m) (𝓕.mem m') d h.mem h'.mem
  rw [h.width] at l z r ⊢
  rw [h.unit, h'.unit, h'.width, ← 𝓕.rk_D_inf m m' d _ (by positivity), ← e, (i _).2] at r
  rw [← e, ← e, ← e, (i _).2, ← x.map_inf_of_rk (n _) (i _).1 r.le, ← (x.map_inf_iff (n ψ) (n φ)).1 (x.map_inf_of_rk (n ψ) (n φ) ?_)]
  · exact x.mono (N.inf (n _) (i _).1) (N.sup (n ψ) (n φ)) (b m m' d l)
  · rw [e, e, ← (Curve.D_sup u u' s ψ φ).2 f, ← e, x.rk_eq (n _)]; exact rk_mono (Curve.D_sup (𝓕.mem m) (𝓕.mem m') d ψ φ).1

theorem Bezout.exists_infinity (b : 𝓕.Bezout) : ∃ I, C.IsInfinity I ∧ ∀ T ∈ 𝓕.set, I T.toFrame = T.I := by
  obtain ⟨x, -, h⟩ := 𝓕.exists_pt (Values.exists_big C).some
  obtain ⟨χ, one⟩ := exists_profile_mass G zero_le_one
  have I (T) (m : T ∈ 𝓕.set) (e : ℝ) : x.K T.toFrame (e • χ) = T.I e := by
    obtain l | l := le_total e 0 <;> simp [h T m, one, l, T.I_of_nonpos]
  let flag {T} (m : T ∈ C.frames) : Flagged k G P := ⟨T, fun e => x.K T (e • χ), fun _ _ l => x.K_anti (Divisor.le_def.2 fun g => by
    simpa using mul_le_mul_of_nonneg_right (max_le_max_right 0 l) (χ.nonneg g)), fun _ => x.K_le m _, fun _ => x.on_K m _, fun p => by simp [x.rk_K m, one, p]⟩
  have one {T U} (t : T ∈ 𝓕.set) (u : U ∈ C.frames) (z : 0 < T.width) (w : U.width = T.width) {J : Type} {f} (p : LatPoly f) (a : J → _) (V : Flagged k G P) (c : J → _)
      (d : Disjoint T.sites V.sites) (d' : Disjoint U.sites V.sites) :
      rk (f fun j => (flag u).ker (a j) ⊓ V.ker (c j)) / U.unit = rk (f fun j => T.ker (a j) ⊓ V.ker (c j)) / T.unit := by
    refine rk_poly p z w (fun _ => T.ker_le _) (fun _ => T.on_ker _) (fun _ => (flag u).on_ker _) V.countable (fun _ => V.on_ker _) d d' fun s δ q => ?_
    have e {T} (m : T ∈ C.frames) : ∀ a, (flag m).ker a = x.K (T.sub (a.elim id 0)) (a.elim 0 (· • χ)) := by
      simp [Flagged.ker, flag, x.K_zero (C.sub_mem m _)]
    have e' : T.ker = (flag (𝓕.mem t)).ker := by simp [Flagged.ker, flag, I T t]
    simp only [e', e]
    exact x.nearIso (C.ground (Points.nonempty G).some) ⟨𝓕.mem t, fun _ => trivial⟩ ⟨u, fun _ => trivial⟩ w _ _ q
  have key {U U'} (u : U ∈ C.frames) (u' : U' ∈ C.frames) (d : Disjoint U.sites U'.sites) : (∀ ψ, U.D U' ψ = ⊥) ∨ (flag u).Cross (flag u') ∧ (flag u).Bezout (flag u') := by
    obtain z | p := le_or_gt U.width 0
    · exact .inl fun ψ => bot_unique ((U.D_le U' ψ).trans (by simp [K_of_nonpos U z]))
    obtain z | p' := le_or_gt U'.width 0
    · exact .inl fun ψ => bot_unique ((U.D_le U' ψ).trans (by simp [K_of_nonpos U' z]))
    obtain ⟨T, m, T', m', w, w', s⟩ := 𝓕.exists_pair p p'
    obtain ⟨g, n⟩ := Site.exists_disjoint T.countable U'.countable
    replace s : Disjoint (T.move g).sites (T'.move g).sites := (Set.disjoint_image_iff g.injective).2 s
    replace m := 𝓕.move_mem m g; replace m' := 𝓕.move_mem m' g
    refine .inr (Flagged.Matches.transfer ⟨s, d, w.symm, w'.symm, fun _ mem => ?_⟩ (𝓕.cross m m' s) (b m m' s))
    obtain ⟨f, l, rfl⟩ := exists_latPoly mem
    have a := one m u (p.trans_eq w.symm) w.symm l Prod.fst (flag u') Prod.snd n.symm d
    have c := one m' u' (p'.trans_eq w'.symm) w'.symm l Prod.snd (T.move g) Prod.fst s.symm n
    simp only [inf_comm _ ((T.move g).ker _)] at c
    change _ / (U.unit * U'.unit) = _
    rw [← div_div, a, div_right_comm, c, div_right_comm, div_div]
  refine ⟨fun T e => x.K T (e • χ), ⟨fun m e _ => (flag m).I_le e, fun m e _ => (flag m).on_I e, fun m _ => (flag m).rk_I, fun m => (flag m).anti,
    fun m g _ => x.K_move m g _, fun m m' d _ _ _ => ?_, fun m m' d _ _ l => ?_⟩, fun T m => funext (I T m)⟩
  · exact (key m m' d).elim (fun h => by simp [h]) (·.1.box)
  · exact (key m m' d).elim (fun h => by simp [h]) (·.2 l)

end Family
end Grand.Line
