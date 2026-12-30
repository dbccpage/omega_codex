import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.SimpleZeroParameters
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup.IntegerAction
noncomputable section
open Matrix NumberField Filter Topology
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  [DecidableEq n] [DecidableEq n'] {F F' : (n → Af k) → ℂ_[p]} {L : Submodule ℤ (n × X.Φ → ℂ)} {G : (n × X.Φ → ℂ) → ℂ} {U : Set (n → Af k)} {r ε : ℝ}
set_option linter.unusedSectionVars false
namespace TowerGerms
open CMTypeData.TowerAvatar
open ResidueDiscFormalGroup (At Per Den)

variable (X n) in
def et : Filter (n → Af k) where
  sets := {s | ∃ U, X.IsTube U ∧ 0 ∈ U ∧ ∀ x ∈ U ∩ zeroAt X.conn, x ∈ s}
  univ_sets := by
    obtain ⟨c, h⟩ := ResidueDiscFormalGroup.exists_tube X.ι (ResidueDiscFormalGroup.zero_tors (L := stdLat X.Φ n))
    exact ⟨_, ⟨_, X.isLevel_std.tors, c, rfl⟩, by simpa [h] using CMTypeData.co_mem_tube X.isLevel_std.tors c 0, by simp⟩
  sets_of_superset := fun ⟨U, a, b, c⟩ h => ⟨U, a, b, fun x m => h (c x m)⟩
  inter_sets := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, a.inter a', ⟨b, b'⟩, fun x m => ⟨c x ⟨m.1.1, m.2⟩, c' x ⟨m.1.2, m.2⟩⟩⟩

theorem et_core : U ∩ zeroAt X.conn ⊆ X.core U := fun _ h => ⟨h.1, fun i w m => h.2 i w m.1⟩

theorem germ_of (t : X.IsTube U) (z : 0 ∈ U) (h : X.IsLimit U F) : Germ X F := ⟨U, t, z, limit_mono h Set.inter_subset_left fun _ _ => rfl⟩

theorem germ_sec {R} (t : X.IsTube U) (z : 0 ∈ U) (h : F ∈ X.sec R U) : Germ X F := ⟨U, t, z, limit_mono h.1 et_core fun _ _ => rfl⟩

theorem germ_both : Germ X F → Germ X F' → Germ X (F + F') ∧ Germ X (F * F') := fun ⟨U, a, b, c⟩ ⟨U', a', b', c'⟩ =>
  have c : X.IsLimit (U ∩ U' ∩ zeroAt X.conn) F := limit_mono c (fun _ m => ⟨m.1.1, m.2⟩) fun _ _ => rfl
  have c' : X.IsLimit (U ∩ U' ∩ zeroAt X.conn) F' := limit_mono c' (fun _ m => ⟨m.1.2, m.2⟩) fun _ _ => rfl
  ⟨⟨_, a.inter a', ⟨b, b'⟩, c.add c'⟩, _, a.inter a', ⟨b, b'⟩, c.mul c'⟩

variable (X n) in
def germs : Subalgebra ℂ_[p] ((n → Af k) → ℂ_[p]) where
  carrier := {F | Germ X F}
  mul_mem' a b := (germ_both a b).2
  add_mem' a b := (germ_both a b).1
  algebraMap_mem' _ := let ⟨_, t, z, _⟩ := (et X n).univ_mem; germ_sec t z (t.const_mem (R := ⊤) trivial)

theorem zero_tube (t : tors L = X.M n) {c : Chart X.ι L} : 0 ∈ X.tube c ↔ 0 ∈ c.tube := by simpa using CMTypeData.co_mem_tube t c 0

theorem ex_eq {x z} (h : ∀ᶠ y in fl X x, z = X.ι (G (emb X.Φ y))) : ex X G x = z := (tendsto_const_nhds.congr' h).limUnder_eq

theorem at_germ (t : tors L = X.M n) : At X.ι L 0 G → Germ X (ex X G) := fun ⟨_, c, z, d⟩ =>
  germ_of ⟨_, t, c, rfl⟩ ((zero_tube t).2 z) (Reg.alg_ex ⟨_, t, d.isFn.isReg⟩ t le_rfl).limit

variable (X n) in
structure LatticeWithClosure where
  S : Submodule (𝓞 k) (n → Af k)
  compact : IsCompact (S : Set (n → Af k))
  isOpen : IsOpen (S : Set (n → Af k))
  L : Submodule ℤ (n × X.Φ → ℂ)
  level : X.IsLevel L
  mem : ∀ x, emb X.Φ x ∈ L ↔ X.co x ∈ S
  conn : ∀ x, X.IsConn L x ↔ ∃ z ∈ S, X.co x - z ∈ zeroAt X.connᶜ

instance (l : LatticeWithClosure X n) : ResidueDiscFormalGroup.Gd X.ι l.L := ResidueDiscFormalGroup.gd X l.level.lat l.level.tors

variable (X n) in
theorem exists_level_eq_box {j : ℕ} (h : j ≠ 0) : ∃ l : LatticeWithClosure X n, box .univ 0 (j : k) = (l.S : Set (n → Af k)) := by
  obtain ⟨S, c, o, e⟩ := FrCM.exists_sub (n := n) (Nat.cast_ne_zero (R := k).2 h)
  obtain ⟨L, a, b, d⟩ := X.exists_level S c o
  exact ⟨⟨S, c, o, L, a, b, d⟩, e⟩

variable (X n) in
def lv (N : ℕ) : LatticeWithClosure X n := (exists_level_eq_box X n N.factorial_ne_zero).choose

theorem eventually_level_lattice_le (t : tors L = X.M n) : ∀ᶠ N in atTop, (lv X n N).L ≤ L := by
  obtain ⟨m, m0, h⟩ := ((hasBasis_box 0).comap _).mem_iff.1 (X.lat_mem_nhds t)
  filter_upwards [eventually_ge_atTop m] with N le z hz
  obtain ⟨y, rfl⟩ := (lv X n N).level.tors.le (show z ∈ tors _ from ⟨1, one_ne_zero, by simpa⟩)
  have := Ad.mem_box.1 ((exists_level_eq_box X n N.factorial_ne_zero).choose_spec.ge (((lv X n N).mem y).1 hz))
  exact h (Ad.mem_box.2 fun i w u => (this i w u).trans (Ad.v_dvd (Nat.cast_dvd_cast (Nat.dvd_factorial (Nat.pos_of_ne_zero m0) le))))

namespace LatticeWithClosure
variable (l : LatticeWithClosure X n)

theorem near (x) : ∀ᶠ y in fl X x, X.co y - x ∈ l.S :=
  (tendsto_sub_nhds_zero_iff.2 tendsto_comap).eventually_mem (l.isOpen.mem_nhds l.S.zero_mem)

theorem val (h : Per l.L G) {x y} (m : X.co y - x ∈ l.S) : ex X G x = X.ι (G (emb X.Φ y)) :=
  ex_eq ((l.near x).mono fun y' m' => congrArg _ (h.eq (by rw [← map_sub, l.mem]; simpa using sub_mem m m')))

theorem den_tube {c : Chart X.ι l.L} (h : Den c G) {x} (m : x ∈ X.tube c) : x ∈ X.tube h.chart ↔ ‖ex X G x‖ = 1 := by
  rw [ev_tube l.level.tors]
  refine (eventually_congr ((Reg.ev ⟨_, l.level.tors, h.isFn.isReg⟩ l.level.tors m).mono fun y e => ?_)).trans eventually_const
  simp [Chart.tube, Den.chart, ResidueDiscFormalGroup.normalizedValue_fun_mul, e.1.1, e.1.2, e.2]

end LatticeWithClosure

theorem limit_approx (h : X.IsLimit U F) (ε0 : 0 < ε) : ∀ᶠ N in atTop, ∃ (c : Chart X.ι (lv X n N).L) (G : _),
    IsReg (lv X n N).L c.gen G ∧ Per (lv X n N).L G ∧ U ⊆ X.tube c ∧ ∀ x ∈ U, ‖F x - ex X G x‖ ≤ ε := by
  obtain ⟨L, t, c, G, r, s, b⟩ := h ε ε0
  filter_upwards [eventually_level_lattice_le t] with N le
  generalize lv X n N = l at le
  obtain ⟨d, e, e'⟩ := exists_down t l.level.tors l.level.lat le c
  obtain ⟨H, o, θ, hθ, φ, hφ, q⟩ := r.mono l.level.lat le
  refine ⟨d, _, ⟨H, o, θ, hθ, φ, hφ, fun z m => ⟨(q z (e ▸ m)).1, rfl⟩⟩, ResidueDiscFormalGroup.per_div ‹_› ‹_›, e' ▸ s, fun x m => ?_⟩
  rw [ex_eq (z := ex X G x) ((Reg.ev ⟨_, t, r⟩ t (s m)).mono fun y h => by rw [h.2, (q _ (c.tube_subset_gen h.1)).2])]
  exact b x m

theorem le_iff {a b : ℂ_[p]} (h : ‖a - b‖ ≤ r) : ‖a‖ ≤ r ↔ ‖b‖ ≤ r := ⟨fun k => add_le (rev h) k _, fun k => add_le h k _⟩

theorem LatticeWithClosure.disc_le (l : LatticeWithClosure X n) {c : Chart X.ι l.L} (h : IsReg l.L c.gen G) (per : Per l.L G) (z : 0 ∈ X.tube c)
    (b : ∀ a ∈ zeroAt X.connᶜ, ‖ex X G a‖ ≤ r) : ∀ z ∈ c.tube, ‖X.ι (G z)‖ ≤ r :=
  X.norm_le_of_disc l.level c h (x := 0) (by simpa using (zero_tube l.level.tors).1 z) fun y m => by
    obtain ⟨s, m, a⟩ := (l.conn y).1 m
    rw [zero_add, ← l.val per (x := X.co y - s) (by simpa)]
    exact b _ a

section
variable (t : X.IsTube U) (z : 0 ∈ U) (h : X.IsLimit U F)
include t z h

theorem limit_le (b : ∀ a ∈ zeroAt X.connᶜ, ‖F a‖ ≤ r) {x} (m : x ∈ U) : ‖F x‖ ≤ r := le_of_forall_gt_imp_ge_of_dense fun ε lt => by
  obtain ⟨N, c, G, g, per, s, e⟩ := (limit_approx h (((norm_nonneg _).trans (b 0 fun _ _ _ => rfl)).trans_lt lt)).exists
  obtain ⟨y, i, q⟩ := (Reg.ev ⟨_, (lv X n N).level.tors, g⟩ (lv X n N).level.tors (s m)).exists
  rw [le_iff (e x m), q]
  exact LatticeWithClosure.disc_le _ g per (s z) (fun a m => (le_iff (e a (zero_add a ▸ t.add_mem z m))).1 ((b a m).trans lt.le)) _ i

theorem limit_at (b : ∀ a ∈ zeroAt X.connᶜ, ‖F a‖ ≤ 1) (ε0 : 0 < ε) :
    ∀ᶠ N in atTop, ∃ G, At X.ι (lv X n N).L 0 G ∧ ∀ x ∈ U, ‖F x - ex X G x‖ ≤ ε := by
  filter_upwards [limit_approx h (lt_min ε0 one_pos)] with N ⟨c, G, g, per, s, e⟩
  have T := (lv X n N).level.tors
  simp only [le_min_iff] at e
  refine ⟨_, ResidueDiscFormalGroup.at_of_fn ((ResidueDiscFormalGroup.facts _ _).fn c g (LatticeWithClosure.disc_le _ g per (s z) fun a m => ?_)) ((zero_tube T).1 (s z)) per, fun x m => (e x m).1⟩
  exact (le_iff (e a (zero_add a ▸ t.add_mem z m)).2).1 (b a m)

end

namespace LatticeWithClosure
variable (l : LatticeWithClosure X n)

def ring : Subring ((n × X.Φ → ℂ) → ℂ) := (ResidueDiscFormalGroup.stalkAt X.ι (ResidueDiscFormalGroup.zero_tors (L := l.L))).toSubring

theorem nss {I : Type} [Fintype I] (A : I → l.ring) (T : l.ring) (c : Chart X.ι l.L) (z : 0 ∈ c.tube)
    (h : ∀ x ∈ X.tube c ∩ zeroAt X.conn, ‖ex X T.1 x‖ = 1 → ∃ i, ‖ex X (A i).1 x‖ = 1) :
    ∃ (u : l.ring) (m : ℕ), u.1 0 = 1 ∧ u * T ^ m ∈ Ideal.span (insert (p : l.ring) (Set.range A)) := by
  have t := l.level.tors
  have fin := (Set.finite_range A).insert (p : l.ring)
  have all (s : Set l.ring) (f : s.Finite) : ∃ d : Chart X.ι l.L, 0 ∈ d.tube ∧ d.tube ⊆ c.tube ∧ ∀ G ∈ s, Den d G.1 := by
    induction s, f using Set.Finite.induction_on with
    | empty => exact ⟨c, z, le_rfl, by simp⟩
    | @insert G s _ _ ih =>
      obtain ⟨d, z, le, h⟩ := ih
      obtain ⟨d', z', h'⟩ := At.ex G.2
      exact ⟨d.mul d', by simp [z, z'], by simpa using Set.inter_subset_left.trans le, Set.forall_mem_insert.2 ⟨h'.right _, fun G m => (h G m).left _⟩⟩
  obtain ⟨d, z, le, D⟩ := all _ (fin.insert T)
  obtain ⟨DT, D⟩ := Set.forall_mem_insert.1 D
  obtain ⟨m, s, g, i, e⟩ := (ResidueDiscFormalGroup.facts _ _).nss (d.mul DT.chart) (fun G : ↥(insert (p : l.ring) (Set.range A)) => (D G G.2).chart)
    (fun x m => Set.mem_iUnion.2 ⟨⟨_, .inl rfl⟩, (Den.mem_gen _).2 ⟨ResidueDiscFormalGroup.p_ne (p := p), left_ne_zero_of_mul m⟩⟩) fun x m => by
      obtain ⟨y, rfl⟩ := t.le m.1
      obtain ⟨x, e, H⟩ := exists_etale (X := X) (X.co y)
      have H (c : Chart X.ι l.L) := (CMTypeData.co_mem_tube t c y).symm.trans (H _ ⟨_, t, c, rfl⟩)
      rw [Chart.tube_mul] at m
      obtain ⟨i, u⟩ := h x ⟨(H _).1 (le m.1), e⟩ ((l.den_tube DT ((H _).1 m.1)).1 ((H _).1 m.2))
      exact Set.mem_iUnion.2 ⟨⟨_, .inr ⟨i, rfl⟩⟩, (H _).2 ((l.den_tube _ ((H _).1 m.1)).2 u)⟩
  have fn (G) : d.IsFn fun z => (g G * d.θ) z / d.θ z ^ (m * 2) := ⟨m * 2, _, by
    convert (i G).mul d.int using 1
    simp only [Chart.mul, Den.chart]; module, fun _ _ => rfl⟩
  refine ⟨⟨_, ResidueDiscFormalGroup.at_ind (d.isFn_const (a := 1) (by simp)) z⟩, m, Set.indicator_of_mem (d.tube_subset_gen z) fun _ => (1 : ℂ), ?_⟩
  convert sum_mem fun G (_ : G ∈ s) => Ideal.mul_mem_left _ (⟨_, ResidueDiscFormalGroup.at_ind (fn G) z⟩ : l.ring) (Ideal.subset_span G.2)
  ext x
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  change d.gen.indicator _ x * T.1 x ^ m = ∑ G ∈ s, d.gen.indicator _ x * G.1.1 x
  by_cases u : x ∈ d.gen <;> simp only [Set.indicator, u, if_true, if_false, zero_mul, Finset.sum_const_zero, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff (pow_ne_zero _ u)]
  have := congrFun e x
  simp only [Chart.mul, Den.chart, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply] at this ⊢
  exact Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun _ _ => by ring))

end LatticeWithClosure

theorem param_germ {Z a} (hZ : X.IsFin Z) (ha : X.IsParam (n := n) Z a) {y} (hy : y ∈ Z ∩ zeroAt X.conn) :
    (∀ i, Germ X (fun x => a i (y + x)) ∧ ∀ᶠ x in et X n, ‖a i (y + x)‖ ≤ 1) ∧
      ∀ U, X.IsTube U → 0 ∉ U → ∀ᶠ x in et X n, x ∈ U → ∃ i, ‖a i (y + x)‖ = 1 := by
  obtain ⟨st, W, t, s, H⟩ := ha
  have C {U x} (m : x ∈ (· + y) ⁻¹' U ∩ zeroAt X.conn) : x + y ∈ X.core U :=
    et_core ⟨m.1, fun i w h => (congrArg₂ (· + ·) (m.2 i w h) (hy.2 i w h)).trans (add_zero _)⟩
  simp only [add_comm y]
  refine ⟨fun i => ⟨?_, _, t.translate y, by simpa using s hy.1, fun x m => (H _ (C m)).1 i⟩, fun U u z => ?_⟩
  · obtain ⟨U, t, s, h, -⟩ := st i
    exact ⟨_, t.translate y, by simpa using s hy.1, limit_mono (h.translate y) (fun _ => C) fun _ _ => rfl⟩
  have fin (A : Set (n → Af k)) (c : IsClopen A) (h : ∀ x z, x - z ∈ zeroAt X.connᶜ → (x ∈ A ↔ z ∈ A)) : X.IsFin (Z ∩ A) := by
    obtain ⟨Z, a, b, rfl⟩ := hZ
    exact ⟨Z ∩ A, a.inter_right c.1, b.inter c.2, Set.ext fun x =>
      ⟨fun ⟨⟨z, m, e⟩, a⟩ => ⟨z, ⟨m, (h _ _ e).1 a⟩, e⟩, fun ⟨z, m, e⟩ => ⟨⟨z, m.1, e⟩, (h _ _ e).2 m.2⟩⟩⟩
  have inv {U : Set (n → Af k)} (u : X.IsTube U) (x z) (m : x - z ∈ zeroAt X.connᶜ) : x ∈ U ↔ z ∈ U :=
    ⟨fun h => by simpa using u.add_mem h (neg_zeroAt m), fun h => by simpa using u.add_mem h m⟩
  have u := u.translate (-y)
  obtain ⟨W', t', s', d⟩ := CMTypeData.exists_tube (fin _ u.isClopen.compl fun x z m => (inv u x z m).not) (fin _ u.isClopen (inv u))
    (Set.disjoint_left.2 fun _ a b => a.2 b.2)
  exact ⟨_, (t.inter t').translate y, by simpa using ⟨s hy.1, s' ⟨hy.1, by simpa⟩⟩,
    fun x m i => (H _ (C ⟨m.1.1, m.2⟩)).2 fun j => Set.disjoint_left.1 d m.1.2 ⟨j, by simpa⟩⟩

end TowerGerms
end ArtinSoluble.Z.K.ResidueDiscCover
