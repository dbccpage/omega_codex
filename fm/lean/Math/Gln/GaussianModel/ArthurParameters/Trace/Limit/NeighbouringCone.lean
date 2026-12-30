import Gln.GaussianModel.ArthurParameters.Trace.Limit.Valuation
import Gln.GaussianModel.ArthurParameters.Trace.Limit.SplicedDegrees
import Gln.GaussianModel.ArthurParameters.Trace.Limit.PureClasses

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
namespace ArthurParameters.Limit
open Cartan Chevalley Word Function IsLocalRing RamanujanBound Variety Chow
open Trace (Mor unit ch hull)
open Satake (walk)
open scoped MatrixGroups LaurentSeries
variable {ι n k K : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] [Field K] [Algebra k K] {C : Cartan ι}
  {G : Chevalley C n} {w w' : List C.Node} {Z : Variety k} [Z.Projective] [Z.Integral] [IsDomain Z.A] [Fact (ringChar k).Prime]

section
open Cut.Jet
variable {T : Cut.Cone k} (ψ : Cut.Chart Z T)

theorem exists_value {R : Type} [CommRing R] [IsLocalRing R] [Algebra k R] {l : T.B.A →ₐ[k] R} (top : T.B.irr.map l = ⊤) (core : ∀ i, l (T.π i) = 0) :
    ∃ e : Z.A →ₐ[k] R, Z.irr.map e = ⊤ ∧ Matches ψ l e ∧ ∀ {a b u v}, ψ.jet 1 b * of T.core 1 u = ψ.jet 1 a * of T.core 1 v → e b * l u = e a * l v := by
  obtain ⟨y, a⟩ := exists_around top
  have hy : y ∈ T.B.zeros T.core := Cut.Cone.mem_core.2 fun i => not_not.1 (mt (a ⟨_, _, T.part_le _ (T.π_part i)⟩).1 (by simp [core]))
  obtain ⟨φ, h : ∀ a, _ = l a⟩ := exists_eval (I := T.core) (n := 1) l.toRingHom y (fun s => (a s).1)
    ((pow_one T.core).trans_le ((Ideal.span_le (I := RingHom.ker l)).2 (Set.range_subset_iff.2 core)))
  refine ⟨⟨φ.comp (ψ.jet 1), fun c => .trans (congrArg φ (by simp [of, ← IsScalarTower.algebraMap_apply])) ((h _).trans (l.commutes c))⟩,
    Around.relevant (x := ψ.pt y) fun b no => ?_, ⟨1, φ, h, fun _ => ⟨1, isUnit_one, fun _ _ => (one_mul _).symm⟩⟩, fun e => by simpa only [map_mul, h] using! congrArg φ e⟩
  obtain ⟨s, hs, v, m, f, i⟩ := ψ.exists_frac b.mem 1 y
  exact isUnit_of_dvd_unit (map_dvd φ (Dvd.intro_left _ f)) (h v ▸ (a ⟨_, v, m⟩).1 (mt (i y hy hs).2 no))

theorem exists_image (l : T.B.Coords K) (core : l.pt ∈ T.B.zeros T.core) : ∃ x : Z.Coords K, x.pt = ψ.pt l.pt ∧ field l ≤ field x ∧
    ∀ {a b u v}, ψ.jet 1 b * of T.core 1 u = ψ.jet 1 a * of T.core 1 v → x.eval b * l.eval u = x.eval a * l.eval v := by
  obtain ⟨e, top, m, h⟩ := exists_value ψ (l := l.eval) (Around.relevant (x := l.pt) fun s n => Ne.isUnit (mt (l.mem_pt s.mem).2 n))
    fun i => l.mem_zeros.1 core _ (Ideal.subset_span ⟨i, rfl⟩)
  have pt := (Matches.pt (l := l) (e := fibre top (.id k K)) m).2
  refine ⟨fibre top (.id k K), pt.symm, ?_, h⟩
  rintro _ ⟨g, u, hu, v, hv, ne, rfl⟩
  obtain ⟨y, le, max, no⟩ := l.pt.exists_isMax_notMem (mt (l.mem_pt hv).1 ne)
  obtain ⟨b, nb, a, ha, f⟩ := ψ.exists_ratio (mem_zeros_of_le core le) max 1 hu hv no
  have nz := mt ((fibre top (.id k K)).mem_pt b.mem).2 fun m => nb (pt.ge.trans (ψ.pt_mono core le) m)
  exact ⟨_, a, ha, _, b.mem, nz, (div_eq_div_iff nz ne).2 ((h f).symm.trans (mul_comm ..))⟩

end

variable (k G w) in
def inner : Set (G.B (w ++ w) k).Point := {y | y ∈ hull (fun y => ch w.length y = ch 0 y) ∧ (⟨_, G.wedge_mem (w ++ w) k _ le_rfl fun _ => G.top _ _⟩ : (G.B _ k).A) ∉ y.ideal}

theorem mem_inner {b : Gal K} : ((G.model (w ++ w) k).coords b).pt ∈ inner k G w ↔ Same G 1 (G.chamber (w ++ w) b w.length) ∧ ∃ p, G.Birkhoff (G.last (w ++ w) b) p := by
  have le : w.length ≤ (w ++ w).length := by simp
  refine and_congr (.trans ?_ (spread (k := k) b le le (fun _ => 1) (by simp) fun _ => .refl _).symm) ?_
  · have (m : Gal k) : ch w.length (Trace.pt G (w ++ w) m) = ch 0 (Trace.pt G (w ++ w) m) ↔ Same G 1 (G.chamber (w ++ w) m w.length) := by
      rw [Trace.chamber_point le, Same.iff_eq, eq_comm]; rfl
    exact ⟨fun h m l => (this m).1 (h _ l (by simp)), fun h y l c => by obtain ⟨m, rfl⟩ := Trace.exists_pt c; exact (this m).2 (h m l)⟩
  exact (Coords.mem_pt _ ((Basis.action k G _).part_le _ ((G.model _ k).mem_part (.id _) (G.wedge_mem_forms (w ++ w) k _ _)))).not.trans
    (isUnit_iff_ne_zero.symm.trans (G.birkhoff_iff (w ++ w) k _).symm)

variable (k G w) in
theorem exists_drop : ∃ (S : _) (f : (G.B (w ++ w) k).Point → (G.B w k).Point), IsMap S f ∧ inner k G w ⊆ S ∧
    (∀ z ∈ Chow.on S, ∀ Q, degree (push f z) Q = degree z (Chow.Sym.map (after w.length) Q)) ∧
    ∀ (K : Type) [Field K] [Algebra k K] (b m : Gal K), ((G.model (w ++ w) k).coords b).pt ∈ S →
      (∀ j ≤ w.length, Same G (G.chamber w m j) (G.chamber (w ++ w) b (w.length + j))) → push f (image ((G.model _ k).coords b)) = image ((G.model w k).coords m) := by
  have self (y) : (Basis.self (G := G) (k := k) (w := w ++ w)).toFun y = y := Variety.Map.pt_id y
  obtain ⟨f, m, e, pulls⟩ := Trace.exists_splice (G := G) w (p := fun y : (G.B (w ++ w) k).Point => ch w.length y = ch 0 y)
    (by simpa only [self] using Trace.isClosed_hull_chamber_eq (i := w.length) (by simp) (Nat.zero_le _) (Basis.self (G := G) (k := k) (w := w ++ w)) Basis.self)
    (fun j => ch (w.length + j)) (fun j => unit (w.length + j)) (fun _ _ => id) fun j l => ⟨_, Basis.self, w.length + j, false, by simpa, by simp, rfl, by simp [self, add_assoc]⟩
  refine ⟨_, f, m, fun _ => And.left, fun z o => m.degree_push (Chow.Sym.map (after w.length)) (fun g => cast (congrArg _ (Chow.Sym.map_c₁ ..).symm) (pulls g)) o, fun K _ _ b a mem h => ?_⟩
  obtain ⟨z, p, q⟩ := exists_couple ((G.model (w ++ w) k).coords b) ((G.model w k).coords a)
  rw [p, Coords.pt_map] at mem; rw [p, q]
  refine push_graph m z mem fun y le c => ?_
  obtain ⟨⟨b, hb⟩, a, ha⟩ := And.intro (Trace.exists_pt (Mor.fst.isMax c)) (Trace.exists_pt (Mor.snd.isMax c))
  have mem := m.upper (Variety.Map.pt_mono _ le) mem
  refine Trace.chamber_ext (m.isMax mem (Mor.fst.isMax c)) (Mor.snd.isMax c) fun j l => (e _ (Mor.fst.isMax c) (mem _ le_rfl (Mor.fst.isMax c)) j l).trans ?_
  change _ = ch j (Mor.snd.toFun y)
  rw [← hb, ← ha, Trace.chamber_point l, Trace.chamber_point (by simpa)]
  exact Same.iff_eq.1 ((spread_pair _ _ q p l (d := w.length + j) (by simpa) id (fun _ _ => rfl) id).1 (h j l) y le c a b ha hb).symm

namespace Pair
variable (P : Pair k G w w') {τ : K} (ne : τ ≠ 0) {s a : Gal K} {V : ValuationSubring K}

abbrev action := (G.model (w ++ w) k).action (P.F.q • P.F.ξ)

def family (a : Gal K) : Family (G.B (w ++ w) k) τ := (leading P.action).family ((G.model (w ++ w) k).coords a).eval ne

variable {P} (core : G.last w' (P.F'.gal s) ∈ G.I (loop K)) (sp : P.Spliced s a)
include core sp

variable (V) in
theorem Spliced.exists_integral [Algebra k V] [IsScalarTower k V K] : ∃ (m : Gal V) (χ : AddChar P.F'.cone.B.G K), G.last w' (P.F'.gal m) ∈ G.I (loop V) ∧
    P.Spliced (m.map V.subtype) a ∧ ∀ f : P.F'.cone.B.Form, evalAt P.F'.model m f.val = χ f.deg * evalAt P.F'.model s f.val := by
  obtain ⟨l, χ, top, e⟩ := exists_model (X := P.F'.cone.B) (P.F'.model.coords s) V
  obtain ⟨m, rfl⟩ := exists_evalAt P.F'.model top
  have len : w'.length = P.ℓ + P.ℓ := by simp [congrArg List.length P.word']
  have same : ∀ j ≤ w'.length, Same G (G.chamber w' (P.F'.gal s) j) (G.chamber w' (P.F'.gal (m.map V.subtype)) j) :=
    same_of_scale (k := k) (χ.compAddMonoidHom P.F'.map.deg) fun g f h => by
      rw [← P.F'.value_pull, ← P.F'.value_pull]
      exact (eval_map P.F'.model (IsScalarTower.toAlgHom k V K) m (P.F'.map.ring f)).trans (e ⟨_, _, P.F'.map.map_mem h⟩)
  refine ⟨m, χ, ?_, ⟨fun j l => (sp.back j l).trans (((same _ (by omega)).mul _).map _), fun j l => (sp.out j l).trans (.mul ?_ _)⟩, e⟩
  · simpa [Same] using Same.of_map (G := G) (g := 1) (h := G.last w' (P.F'.gal m)) V.subtype_injective
      (by rw [along_chamber, Twist.map_gal]; exact .trans (by simpa [Same]) (same _ le_rfl))
  exact .of_map (P.F'.frob (R := K)).injective (by simpa only [chamber_gal _ _ (l.trans P.len'.ge)] using same j (by omega))

theorem Spliced.exists_limit [Algebra k V] [IsScalarTower k V K] {t : V} (e : t = τ) (zero : residue V t = 0) : ∃ b : Gal V,
    (∀ j ≤ (w ++ w).length, Same G (turn G P.F.ξ (.mk0 τ ne ^ P.F.q) (along V.subtype (G.chamber (w ++ w) b j))) (G.chamber (w ++ w) a j)) ∧
    (P.family ne a).Tends V (.id _) ((G.model _ k).coords (b.map (residue V))) ∧
    Same G (G.affLift (loop _) (G.pos (loop k) P.g)) (G.chamber (w ++ w) (b.map (residue V)) (w.length + P.ℓ)) ∧
    ((∃ p, G.Birkhoff (G.last (w ++ w) (b.map (residue V))) p) → (∃ p, G.Birkhoff (G.last (w ++ w) b) p) ∧ Same G 1 (G.chamber (w ++ w) (b.map (residue V)) w.length)) := by
  subst e
  let π := IsScalarTower.toAlgHom k V (ResidueField V)
  obtain ⟨y, c, top, flows⟩ := exists_flows (V := V) P.action ((G.model (w ++ w) k).coords a) ne
  obtain ⟨b, rfl⟩ := exists_evalAt _ top
  have hu : V.subtype (t ^ P.F.q) = (Units.mk0 t.1 ne ^ P.F.q).1 := rfl
  have fl (j) (l : j ≤ (w ++ w).length) : Same G (turn G P.F.ξ (.mk0 t.1 ne ^ P.F.q) (along V.subtype (G.chamber (w ++ w) b j))) (G.chamber (w ++ w) a j) := by
    convert Flows.same (k := k) (G := G) (ξ := P.F.q • P.F.ξ) (τ := .mk0 t.1 ne) (c := c) (m := a) (y := b.map (IsScalarTower.toAlgHom k V K : V →+* K))
      (fun g n f m => by rw [eval_map]; exact flows g n f m) l using 1
    rw [← along_chamber]; ext; simp [coeff_turn, zpow_mul, -along_chamber]
  refine ⟨b, fl, tends_leading _ ne (evalAt _ b).toRingHom (eval_map _ π b) ((V.valuation_lt_one_iff t).1 ((residue_eq_zero_iff t).1 zero))
    fun g => ⟨c g, (c.val_isUnit g).ne_zero, flows g⟩, ?_, fun h => ?_⟩
  · obtain ⟨u, p, v, q, e⟩ := (G.pos_eq_iff (loop k) (by simpa using mul_mem (G.chamber_mem P.D P.r P.ℓ) P.reach.1 : P.g ∈ _)).1 rfl
    rw [← along_chamber]
    refine limit_cell P.F.contracts V.subtype_injective hu (g := P.base V) ⟨_, (Loop.maps (algebraMap k V)).mem_group G p, _, (Loop.maps (algebraMap k V)).mem_group G q, ?_⟩
      (P.along_base (IsScalarTower.toAlgHom k V K) ▸ ((fl _ (by simp [congrArg List.length P.word])).trans ((sp.back _ le_rfl).trans (P.back_last core))).symm :)
      (by simp [zero, P.F.q_ne_zero])
    rw [← (Loop.maps (algebraMap k V)).affLift G, ← map_mul, ← map_mul, ← e]; rfl
  obtain ⟨p, h⟩ := (G.birkhoff_iff (w ++ w) k _ (m := b)).2 ((isUnit_map_iff (residue V) _).1 (cast (congrArg IsUnit (map_value π b _).symm) ((G.birkhoff_iff _ k _).1 h)))
  obtain ⟨l, small, same, -⟩ := limit_frobenius P.F.contracts V.subtype_injective hu h (σ := P.σ) (σ' := P.σ) rfl P.lt (P.σ_apply _)
    ((((fl _ le_rfl).map _).trans sp.over).trans (fl _ (by simp)).symm)
  exact ⟨⟨p, h⟩, by simpa only [along_chamber, small.eq_one (f := residue V) (by simp [zero, P.F.q_ne_zero, (Nat.sub_pos_of_lt P.lt).ne'])] using same.map (residue V)⟩

theorem Spliced.mem_localised {y} (o : (P.family ne a).Over y V) : .single y 1 ∈ localised k G fun ε : Satake.Sub (w ++ w) =>
    walk ((w ++ w).take (w.length + P.ℓ)) ε.1 = G.pos (loop k) P.g ∧ (y ∈ inner k G w → walk w ε.1 = 1) ∧ (walk (w ++ w) ε.1 = 1 → y ∈ inner k G w) := by
  obtain ⟨_, _, t, e, zero⟩ := o.exists_algebra
  obtain ⟨b, -, t, mid, big⟩ := sp.exists_limit ne core e zero
  obtain rfl := t.unique trivial trivial o
  refine Limit.mem_localised _ fun ε p q => ⟨p _ (by simp [congrArg List.length P.word]) _ mid, fun m => ?_, fun e => mem_inner.2 ⟨(big (q e)).2, q e⟩⟩
  simpa using p w.length (by simp) 1 (.trans (by simpa [Same] using G.affLift_one (loop (ResidueField V))) (mem_inner.1 m).1)

open Cut.Jet in
theorem Overlap.share_eq {ψ : Cut.Chart Z P.F.cone} {ψ' N} (O : P.Overlap ψ ψ' N) (pr : Precise P.F N) {S} (site : IsSite ψ S) (sub : ψ'.core ⊆ S) {v : Cut.Sec Z →ₐ[k] K}
    (hv : ∀ {a b} {x y : P.F'.cone.B.A}, ψ'.jet 1 b * of (X := P.F'.cone.B) P.F'.cone.core 1 x = ψ'.jet 1 a * of (X := P.F'.cone.B) P.F'.cone.core 1 y
      → v (Cut.toSec Z b) * evalAt P.F'.model s x = v (Cut.toSec Z a) * evalAt P.F'.model s y)
    {f : (G.B (w ++ w) k).Point → (G.B w k).Point} (drop : ∀ (K : Type) [Field K] [Algebra k K] (b m : Gal K), ((G.model (w ++ w) k).coords b).pt ∈ inner k G w →
      (∀ j ≤ w.length, Same G (G.chamber w m j) (G.chamber (w ++ w) b (w.length + j))) → push f (image ((G.model _ k).coords b)) = image ((G.model w k).coords m))
    (t : Clears P.F.cone) {x : P.F.cone.B.Point} (ht : P.F.cone.unitForm.val ∉ x.ideal → t.val ∉ x.ideal) :
    ((site.leading t).family v ne).share {y | t.val ∉ y.ideal} (down P.F).pt ((down P.F).pt x) V = (P.family ne a).share (inner k G w) f ((down P.F).pt x) V := by
  by_cases! h : (∃ y, t.val ∉ y.ideal ∧ ((site.leading t).family v ne).Over y V) ∨ ∃ y ∈ inner k G w, (P.family ne a).Over y V
  swap
  · rw [Family.share_eq_zero (U := {y | t.val ∉ y.ideal}) _ h.1, Family.share_eq_zero _ h.2]
  obtain ⟨_, _, τ, rfl, zero⟩ := h.elim (fun ⟨_, _, o⟩ => o.exists_algebra) fun ⟨_, _, o⟩ => o.exists_algebra
  obtain ⟨b, fl, tends, -, big⟩ := sp.exists_limit ne core rfl zero
  obtain ⟨s', χ, core, sp, scale⟩ := sp.exists_integral V core
  obtain ⟨e, top, mat, he⟩ := exists_value ψ' (relevant_evalAt P.F'.model s') (P.F'.core_iff.2 core)
  have hv (a : Z.Form) : e a.val = χ.compAddMonoidHom ψ'.deg a.deg * v (Cut.toSec Z a.val) := by
    obtain ⟨d, no, u, m, f, -⟩ := ψ'.exists_frac a.mem 1 (P.F'.model.coords s).pt
    have f : ψ'.jet 1 1 * of _ 1 u = ψ'.jet 1 a.val * of _ 1 d.val := by simp [← f, mul_comm]
    have p := congrArg V.subtype (he f); have q := hv f; have r := scale ⟨_, u, m⟩
    simp only [map_one, one_mul, map_mul, χ.map_add_eq_mul, ValuationSubring.subtype_apply, scale d, AddChar.compAddMonoidHom_apply] at p q r ⊢
    exact mul_left_cancel₀ (a := χ d.deg * evalAt P.F'.model s d.val) (mul_ne_zero (χ.val_isUnit _).ne_zero (mt ((P.F'.model.coords s).mem_pt d.mem).2 no))
      (by linear_combination r - p - (e a.val).1 * scale d + χ d.deg * χ (ψ'.deg a.deg) * q)
  obtain ⟨p, birk⟩ : ∃ p, G.Birkhoff (G.last (w ++ w) b) p := by
    obtain ⟨y, u, o⟩ | ⟨y, m, o⟩ := h
    · exact O.converse pr site ne zero rfl core sp fl top mat hv sub (site.centred t ne u o)
    · exact (big (mem_inner.1 (tends.unique trivial trivial o ▸ m)).2).1
  have res : ∃ p, G.Birkhoff (G.last (w ++ w) (b.map (residue V))) p := ⟨_, along_chamber G _ (residue V) b _ ▸ birk.map (residue V)⟩
  have mem := (mem_inner (k := k)).2 ⟨(big res).2, res⟩
  obtain ⟨y, same, z, hz, conv⟩ := O.forward pr site ne zero rfl core sp fl top mat hv birk
  let c : P.F.cone.B.Coords (ResidueField V) := P.F.model.coords (y.map (residue V))
  replace hz (a) : z (P.F.cone.toSec a) = c.eval a := (hz a).trans (eval_map P.F.model (IsScalarTower.toAlgHom k V (ResidueField V)) y a).symm
  rw [tends.share_eq _ (Set.subset_univ _) mem, drop _ _ (P.F.gal (y.map (residue V))) mem (by simpa only [along_chamber, Twist.map_gal] using same),
    show (G.model w k).coords _ = c.map (down P.F) from Coords.ext (AlgHom.ext fun f => (P.F.value_pull _ f.1).symm), ← push_image]
  by_cases m : t.val ∈ c.pt.ideal
  swap
  · exact (site.tends t ne hz conv).share_eq _ le_rfl m
  rw [Family.share_eq_zero (U := {y | t.val ∉ y.ideal}) _ fun y u o => site.notMem t ne hz conv u (site.centred t ne u o) m]
  refine (not_not.1 fun no => ?_ : _ = (0 : ℂ)).symm
  obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 ((push_down ..).1 no)
  exact ht (mt (c.mem_pt P.F.cone.unitForm.mem).1 (hz _ ▸ (P.F.cone.isUnit_unitForm.map z).ne_zero)) m

end Pair
end ArthurParameters.Limit
