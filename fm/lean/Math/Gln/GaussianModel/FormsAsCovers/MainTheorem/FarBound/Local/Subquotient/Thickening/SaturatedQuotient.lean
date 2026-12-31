import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.Saturation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.LatticeQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.ProportionalRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.CoordinateRelation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.ThickRelations

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory RamanujanBound Finset Transport Diagonal PartialClassEmbedding
open Grand.Limit (Divisors)
open FormsAsCovers.Bound.Flat (Values)
open Robustness.Inner (shift)
open scoped ENNReal NNReal

variable {P V J : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {h : (convex P).Convex} {𝒱 : Values} [AddCommGroup V] [Module 𝒱.R V] {a b c : Deg h} {K o : ℕ}
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
local notation "𝐡" => Tests.Space.polar h
local notation "𝐀" => X.self.all.rich h

variable (V J X h 𝒱) in
structure Last where
  u : X.self.Fn → Module.End 𝒱.R V
  action : IsAction (secs X) u
  T : Bool → Submodule 𝒱.R V
  z : J → Deg h
  large : IsLarge h.1
  le : T false ≤ T true
  finite : 𝔤 (T true) ⊥ ≠ ∞
  nonneg (y) : 0 ≤ (z y).1

namespace Last
variable (S : Last V J X h 𝒱) (n : ℕ)

def row (j : Bool) (a : Deg h) := sat S.u (S.T j) (n • 𝐡 - a) ⊓ ⨅ y, sat S.u (S.T false) (n • 𝐡 - S.z y - a)

theorem le_true (j) : S.T j ≤ S.T true := by cases j; exacts [S.le, le_rfl]

theorem lattice (j) : IsLattice S.u (S.row n j) := fun _ _ _ m _ x => ⟨sat_keeps S.action (by rwa [sub_sub_sub_cancel_left]) x.1,
  (Submodule.mem_iInf _).2 fun y => sat_keeps S.action (by rwa [sub_sub_sub_cancel_left]) ((Submodule.mem_iInf _).1 x.2 y)⟩

theorem row_last (j) : S.row n j (n • 𝐡) ≤ S.T j := inf_le_left.trans (sub_self (n • 𝐡) ▸ sat_zero S.action)

theorem le_row {M : Bool → Deg h → _} (k : ∀ j, IsLattice S.u (M j)) (last : ∀ j, M j (n • 𝐡) ≤ S.T j) {j} (kills : ∀ y a, M j a ≤ M false (S.z y + a)) : M j ≤ S.row n j :=
  fun a => le_inf (fun v x => mem_sat.2 fun s m => last j (k j s m v x)) (le_iInf fun y v x => mem_sat.2 fun s m => last _ (k _ s (by rwa [← sub_sub]) v (kills y a x)))

def sub (j : Bool) : Robustness.Sub (X.self.all.deg h) (S.action.exact h 1).hom :=
  ⟨fun a => early S.u (S.T true) (n • 𝐡 - a) ⊓ S.row n j a, fun _ _ _ m v => (IsAction.keeps (N := fun a => early S.u (S.T true) (n • 𝐡 - a) ⊓ S.row n j a) _).2
    (fun _ _ _ m v x => ⟨early_keeps S.action (by rw [sub_sub_sub_cancel_left]; exact fn_mem m) x.1, S.lattice n j _ (fn_mem m) v x.2⟩) m v⟩

theorem finite_sub (j) : (S.sub n j).IsFinite := fun _ => ne_top_of_le_ne_top (finite_early S.action S.large S.finite _) (QuaternionForms.Gauge.mono_left _ inf_le_left)

theorem sub_le : S.sub n false ≤ S.sub n true := fun _ => inf_le_inf_left _ (inf_le_inf_right _ (sat_mono S.le))

theorem sub_keeps (j) {s} (m : s ∈ secs X (b - a).1) : (S.sub n j).row a ≤ ((S.sub n j).row b).comap (S.u s) := fun v x =>
  ⟨early_keeps S.action (by rwa [sub_sub_sub_cancel_left]) x.1, S.lattice n j s m v x.2⟩

theorem sub_row (j) (l : n • 𝐡 - a - d • 𝐡 ∈ (𝐀).nef) : (S.sub n j).row a = S.row n j a :=
  inf_of_le_right (inf_le_left.trans ((sat_mono (S.le_true j)).trans (sat_le_early S.action l)))

theorem kills {y} (l : a.1 + S.z y ≤ b.1) : (S.sub n true).row a ≤ (S.sub n false).row b := fun v x => by
  have := S.sub_keeps n true (a := a) (b := b) (one_mem_secs_of_nonneg (sub_nonneg.2 ((le_add_of_nonneg_right (S.nonneg y)).trans l))) x
  rw [S.action.one] at this
  exact ⟨this.1, sat_anti S.action (by rw [sub_sub, add_comm]; exact sub_le_sub_left l _) ((Submodule.mem_iInf _).1 x.2.2 y), this.2.2⟩

variable (o) in
def sheet : Sheet V X h 𝒱 where
  u := S.u
  action := S.action
  row a := ⟨(S.sub n true).row (a + o • 𝐡), (S.sub n false).row (a + o • 𝐡), (S.finite_sub n true).hasRows (S.sub n false) _⟩
  sends m := ⟨S.sub_keeps n _ (by rwa [add_sub_add_right_eq_sub]), S.sub_keeps n _ (by rwa [add_sub_add_right_eq_sub])⟩

set_option maxHeartbeats 1600000 in
theorem nonempty_iso : Nonempty ((S.sheet o n).mod.ground ≅ (shift (S.sub n true) (o • 𝐡)).sp (shift (S.sub n false) (o • 𝐡))) := by
  rw [Robustness.Sub.IsFinite.sp_eq (A := shift (S.sub n true) (o • 𝐡)) fun _ => S.finite_sub n true _]
  refine ⟨Axes.Hom.isoMk' (fun _ => .refl _) fun a b x m => (Category.comp_id _).trans (.trans ?_ (Category.id_comp _).symm)⟩
  refine (GrMod.mk'_act m).trans ((dite_eq_left ((S.sheet o n).sends (fn_mem (Tests.Filtration.value_mem m)))).trans (ObjectProperty.hom_ext _ ?_))
  refine congrArg (GenericFibreTheory.Rational.toQuot _).map (ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun v => Eq.symm ?_)))
  exact (Robustness.Sub.act_cls (A := shift (S.sub n true) (o • 𝐡)) (C := shift (S.sub n false) (o • 𝐡)) m v).trans
    (congrArg Submodule.Quotient.mk (Subtype.ext congr($((S.action.exact h 1).hom_eq m) v.1)))

theorem gap [Fintype J] (small : ∀ y, 𝐡 - S.z y ∈ (𝐀).nef) (l : n • 𝐡 - a - (d + 3) • 𝐡 ∈ (𝐀).nef) (θ : ℝ≥0) (j) :
    𝔤 (S.row n j a) (S.row n j (a - (θ : ℝ) • 𝐡)) ≤ (1 + Fintype.card J) * ((d + 1) ^ 2 * θ * 𝔤 (S.T true) ⊥) := by
  have each (j) {b : Deg h} (l) := (gap_sat (T := S.T j) (a := b) (θ := θ) S.action S.large l).trans
    (mul_le_mul' le_rfl (QuaternionForms.Gauge.mono_left _ (show S.T j ≤ S.T true from j.rec S.le le_rfl)))
  simp only [row, ← sub_add]
  grw [QuaternionForms.Gauge.inf_inf, QuaternionForms.Gauge.iInf_le_sum, each j (by convert add_mem l (show 𝐡 ∈ _ from (𝐀).mem) using 1; module),
    sum_le_sum fun y _ => (QuaternionForms.Gauge.mono_left _ (iInf_le _ y)).trans (each false (b := n • 𝐡 - S.z y - a) (by convert add_mem l (small y) using 1; module))]
  simp [add_mul]

end Last

structure IsNearlyRegularOnWindow (M : Line.SecMod 𝒱.R X h) (z : J → Deg h) (K : ℕ) (e L : ℝ) (ℓ : ℕ → ℝ) : Prop where
  flaw (𝔹) [Same (X.self.all.axes h) 𝔹] ⦃c : Deg h⦄ : (∀ k < d + 2, Ahead 𝐀 K (c + k • 𝔹.h)) → Robustness.Ranks.koszulHomologyLength₃ 𝔹 M.ground c ≤ e
  len_le ⦃c : Deg h⦄ : Ahead 𝐀 K c → len (M.obj c) ≤ L
  ray : ∀ n ≤ K, len (M.obj (n • 𝐡)) ≤ ℓ n + e
  thin ⦃c : Deg h⦄ ⦃θ : ℝ⦄ : 0 ≤ θ → Ahead 𝐀 K (c + θ • 𝐡) → isoError (M.act c (c + θ • 𝐡) 1) ≤ L * θ
  kill (y) ⦃a b : Deg h⦄ : a.1 + z y ≤ b.1 → M.act a b 1 = 0

def HasApproximateTest (M : Line.SecMod 𝒱.R X h) (T : PartialClassEmbedding.Test (X.self.all.axes h)) (o N : ℕ) (C e x : ℝ) : Prop :=
  ∀ ⦃E : (X.self.all.axes h).Mod 𝒱.R⦄ ⦃Z⦄ (u : Z ⟶ M.ground) (v : Z ⟶ Language.Thick.coh 0 E), Infinity.Thickness.Thick T.ξ E → ∀ ε ≥ e,
    (∀ n ∈ Icc 1 N, isoError (u.app (n • 𝐡)) + isoError (v.app (n • 𝐡)) + Transport.Frame.irreg E (n • 𝐡) ≤ ε) →
      |PartialClassEmbedding.value T.t ((Shear.tw _ _ (-(o • 𝐡))).obj E) - x| ≤ C * ε

theorem length_eq (U W : Submodule 𝒱.R V) : Words.length 𝒱 U W = 𝔤 U W :=
  (Robustness.Gauged.eq (ModuleCat.of 𝒱.R (U ⧸ W.comap U.subtype))).trans ((QuaternionForms.Gauge.top_bot_quotient ..).trans (QuaternionForms.Gauge.top_comap_subtype ..))

theorem isoError_pairs {p q : Words.Pair V 𝒱} {f : Module.End 𝒱.R V} (s : Line.Sends p q f) (one : f = 1) (x : 𝔤 q.hi ⊥ ≠ ∞) (y : 𝔤 q.lo ⊥ ≠ ∞) :
    isoError (Line.onPairs p q f) ≤ (𝔤 q.hi p.hi).toReal + (𝔤 q.lo p.lo).toReal := by
  subst one
  have a := len_coker s; have b := rank_pairs s; have c := real_split p.finite (show p.lo ≤ q.lo from s.2)
  rw [Line.isoError_eq_sub, len_pair p]
  simp only [length_eq, Module.End.one_eq_id, Submodule.map_id, Submodule.comap_id] at a b c ⊢
  linarith [ENNReal.toReal_mono (ne_top_of_le_ne_top x (QuaternionForms.Gauge.anti_right _ bot_le)) (QuaternionForms.Gauge.anti_right (𝔤) (X := q.hi) (le_sup_left (a := p.hi) (b := q.lo))),
    ENNReal.toReal_mono (ne_top_of_le_ne_top y (QuaternionForms.Gauge.anti_right _ bot_le)) (QuaternionForms.Gauge.mono_left (𝔤) (Y := p.lo) (inf_le_right (a := p.hi) (b := q.lo)))]

variable {T : PartialClassEmbedding.Test (X.self.all.axes h)} {e : ℝ≥0} {ℓ : Bool → ℕ → ℝ≥0} {x : Bool → ℝ}

set_option maxHeartbeats 800000 in
theorem Last.isRipe [Fintype J] (S : Last V J X h 𝒱) (small : ∀ y, 𝐡 - S.z y ∈ (𝐀).nef) {L : ℝ≥0} (size : 𝔤 (S.T true) ⊥ ≤ L)
    (good : ∀ j, IsRounded (S.action.exact h 1).hom T (K + d + 2) o (S.row (o + (K + d + 2) + 1) j) e (ℓ j) (x j)) :
    IsNearlyRegularOnWindow (S.sheet o (o + (K + d + 2) + 1)).mod S.z K (2 * (2 ^ (d + 1) * (d + 2) * (d + 3) * e)) (2 * (1 + Fintype.card J) * (d + 1) ^ 2 * L)
      fun n => ℓ true (n + o) - ℓ false (n + o) := by
  generalize top : o + (K + d + 2) + 1 = n at good ⊢
  have nef : 𝐡 ∈ (𝐀).nef := (𝐀).mem
  have room {c} (l : K • 𝐡 - c ∈ (𝐀).nef) {k : ℕ} (le : k ≤ d + 3) : n • 𝐡 - (c + o • 𝐡) - k • 𝐡 ∈ (𝐀).nef := by
    convert add_mem l (Robustness.Ranks.nef_sub nef le) using 1; rw [← top]; module
  have same {c} (l : K • 𝐡 - c ∈ (𝐀).nef) j := S.sub_row n j (room l (k := d) (by omega))
  obtain ⟨i⟩ := S.nonempty_iso (o := o) n
  have fin : (shift (S.sub n true) (o • 𝐡)).IsFinite := fun _ => S.finite_sub n true _
  have length c : len ((S.sheet o n).mod.obj c) = (𝔤 ((S.sub n true).row (c + o • 𝐡)) ((S.sub n false).row (c + o • 𝐡))).toReal :=
    (len_congr ((GrMod.eval _ _ c).mapIso i)).trans fin.len_sp_obj_eq_toReal
  refine ⟨fun 𝔹 _ c inside => ?_, fun c l => ?_, fun k le => ?_, fun c θ θ0 l => ?_, fun y a b l => ?_⟩
  · have each j : Robustness.Ranks.koszulHomologyLength₃ 𝔹 ((S.sub n j).sp (PartialClassEmbedding.none (l := stage X h ∅ 𝒱.R))) (c + o • 𝐡) ≤ 2 ^ (d + 1) * (d + 2) * (d + 3) * e := by
      obtain ⟨E, f, rounds, -, -, rows⟩ := (good j).has
      refine flaw_lattice_of_rounds (l := stage X h ∅ 𝒱.R) rounds (S.finite_sub n j) 𝔹 fun k lt => ?_
      have row := rows (c := c + k • 𝔹.h) ⟨(inside k lt).1, by convert add_mem (inside k lt).2 (nsmul_mem (𝐀).mem (d + 2)) using 1; module⟩
      rw [add_comm (o • _)] at row; rw [add_right_comm]
      exact ⟨row.1, row.2, row.3, (same (inside k lt).2 j).symm ▸ row.4, (same (inside k lt).2 j).symm ▸ row.5⟩
    obtain ⟨u, v, z, exact⟩ := sup_of_le_left (show PartialClassEmbedding.none (l := stage X h ∅ 𝒱.R) ≤ S.sub n false from fun _ => bot_le) ▸
      (S.finite_sub n true).exists_short (S.sub_le n) (PartialClassEmbedding.none (l := stage X h ∅ 𝒱.R))
    obtain ⟨j⟩ := Robustness.Inner.nonempty_shift (S.finite_sub n true) (S.sub n false) (o • 𝐡)
    rw [Robustness.Ranks.koszulHomologyLength_eq_of_iso (i ≪≫ j), Robustness.Hodge.koszulHomologyLength_twist, two_mul]
    exact (Robustness.Ranks.koszulHomologyLength_shortExact_le exact).2.1.trans (add_le_add (each true) (each false))
  · rw [length, same l.2]
    refine (ENNReal.toReal_le_coe_of_le_coe (b := (d + 1) * L) ((QuaternionForms.Gauge.mono _ inf_le_left bot_le).trans
      ((len_sat S.action ⟨1, one_pos, by simpa using! room l.2 (k := 1) (by omega)⟩ S.large).trans (by grw [size]; simp)))).trans ?_
    push_cast; gcongr; norm_cast; nlinarith [Nat.zero_le (Fintype.card J * (d + 1) ^ 2)]
  · have x := ENNReal.toReal_le_coe_of_le_coe ((good true).size (k + o) (by omega)).1
    have y := ((good false).size (k + o) (by omega)).2
    rw [add_smul, ← same (Robustness.Ranks.nef_sub nef le)] at x y
    replace y := ENNReal.toReal_le_add y (S.finite_sub n false _) (by simp)
    have finite j : 𝔤 ((S.sub n j).row (k • 𝐡 + o • 𝐡)) ⊥ ≠ ∞ := S.finite_sub n j _
    rw [← QuaternionForms.Gauge.add_of_le _ (S.sub_le n _) bot_le, ENNReal.toReal_add (ne_top_of_le_ne_top (finite true) (QuaternionForms.Gauge.anti_right _ bot_le)) (finite false)] at x
    have : (e : ℝ) ≤ 2 ^ (d + 1) * (d + 2) * (d + 3) * e := le_mul_of_one_le_left e.2 (mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
    rw [length]; simp only [ENNReal.coe_toReal, NNReal.coe_add] at x y; linarith
  · lift θ to ℝ≥0 using θ0
    have gap j := ENNReal.toReal_le_coe_of_le_coe (b := (1 + Fintype.card J) * ((d + 1) ^ 2 * θ * L)) ((S.gap n small (room l.2 le_rfl) θ j).trans (by grw [size]; simp))
    simp only [show c + (θ : ℝ) • 𝐡 + o • 𝐡 - (θ : ℝ) • 𝐡 = c + o • 𝐡 by abel, ← same l.2,
      ← same (c := c) (by convert add_mem (show K • 𝐡 - _ ∈ _ from l.2) ((𝐀).nef.smul_mem θ.coe_nonneg nef) using 1; abel)] at gap
    have sends := (S.sheet o n).sends (a := c) (b := c + (θ : ℝ) • 𝐡) (one_mem_secs_of_nonneg (by rw [add_sub_cancel_left]; exact smul_nonneg θ.coe_nonneg S.large.nonneg))
    exact (isoError_pairs sends S.action.one (S.finite_sub n true _) (S.finite_sub n false _)).trans ((add_le_add (gap true) (gap false)).trans_eq (by push_cast; ring))
  have sends := (S.sheet o n).sends (a := a) (b := b) (one_mem_secs_of_nonneg (sub_nonneg.2 ((le_add_of_nonneg_right (S.nonneg y)).trans l)))
  refine rank_eq_zero_iff.1 ((rank_pairs sends).trans ?_)
  rw [QuaternionForms.Gauge.eq_zero]; rfl
  rw [show (S.sheet o n).u 1 = 1 from S.action.one]
  exact S.kills n (y := y) ((add_right_comm ..).trans_le (add_le_add l le_rfl))

variable (d) in
theorem exists_hasApproximateTest : ∃ N : ℕ, ∀ o : ℕ, ∃ C ≥ (0 : ℝ), ∀ {P V J : Type} [Divisors P] {X : Summit.Model P d} {h 𝒱} [AddCommGroup V] [Module 𝒱.R V] (S : Last V J X h 𝒱)
    {T : PartialClassEmbedding.Test (X.self.all.axes h)} {K e} {ℓ : Bool → _} {x : Bool → ℝ}, N + d ≤ K → T.Suits (stage X h ∅ 𝒱.R) →
    (∀ j, IsRounded (S.action.exact h 1).hom T K o (S.row (o + K + 1) j) e (ℓ j) (x j)) → HasApproximateTest (S.sheet o (o + K + 1)).mod T o N C (2 * (d + 1) * e) (x true - x false) := by
  obtain ⟨N, back⟩ := exists_back d
  refine ⟨N, fun o => (back o).imp fun C => .imp_right fun back P V J _ X h 𝒱 _ _ S T K e ℓ x far suits good E Z u v thick ε small near => ?_⟩
  have has j : T.Has (S.action.exact h 1).hom (N + o) (S.sub (o + K + 1) j).row e (x j) := by
    obtain ⟨E, f, rounds, thick, test, -⟩ := (good j).has
    refine ⟨E, f, ((rounds.mono (by omega) le_rfl).near (δ := 0) fun n l => ?_).mono le_rfl (add_zero _).le, thick, test⟩
    rw [S.sub_row _ j (by rw [sub_sub]; exact (add_smul n d ((convex P).polar h)) ▸ Robustness.Ranks.nef_sub (X.self.all.rich h).mem (show n + d ≤ o + K + 1 by omega))]; simp
  obtain ⟨i⟩ := S.nonempty_iso (o := o) (o + K + 1)
  refine back suits (S.finite_sub _ true) (S.sub_le _) (has true) (has false) thick small ⟨Z, _, u ≫ i.hom, v, 𝟙 _, fun n m => ?_⟩
  have := near n m; have := isoError_nonneg (u.app (n • (convex P).polar h)); have := isoError_nonneg (v.app (n • (convex P).polar h))
  have := Transport.Frame.irreg_nonneg E (n • (convex P).polar h)
  refine ⟨(isoError_comp_le (u.app _) (i.hom.app _)).trans ?_, ?_, (isoError_of_isIso (𝟙 _)).trans_le ?_, ?_⟩
  · rw [isoError_of_isIso (i.hom.app _)]; dsimp only; linarith
  all_goals first | linarith | dsimp only; linarith

end FormsAsCovers.Summit.Far.Subquotient₃
