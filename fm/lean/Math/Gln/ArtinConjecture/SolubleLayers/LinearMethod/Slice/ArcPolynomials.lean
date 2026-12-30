import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.FreeCoefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Domination
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.AnticyclotomicRestriction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.AnticyclotomicArcs
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Fields
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceInductiveStep
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct part)
open G.TwistRankBound (Sp)
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O K ι κ σ : Type} [CommRing O] [Field K]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}
  {y : Gen X} {z : σ → Marked p} {T : SliceModulus D}
  {L : Fld D} {η : 𝔾 p → y.V.O} {W : ι → PlaceAboveAuxiliaryPrime D} {b : Bool}

theorem form_ev (a : Finset ι → K) (t Y : ι → K) : Expansion.form a (fun i => t i * Y i) Y = (∏ i, Y i) * G.ev a t := by
  rw [G.ev, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun J => ?_
  rw [Expansion.mono, Finset.prod_mul_distrib, ← Finset.prod_mul_prod_compl J Y]; ring

theorem ev_sum (a : Finset (ι ⊕ κ) → K) (s t) : G.ev a (Sum.elim s t) = G.ev (fun J => G.ev (fun J' => a (J.disjSum J')) t) s := by
  simpa [Expansion.form, Expansion.mono, G.ev] using KuriharaNumbers.BoundaryExpansions.form_sum a (Sum.elim s t) 1

theorem shift_inl (a : Finset (ι ⊕ κ) → K) (t) : part Sum.inl (G.shift a (Sum.elim 0 t)) = fun J => G.ev (fun J' => a (J.disjSum J')) t :=
  G.ev_injective fun s => (G.ev_part Sum.inl_injective _ (t := Sum.elim s 0) (by simp)).trans (by
    rw [G.ev_shift, ← Sum.elim_add_add, zero_add, add_zero, ev_sum])

theorem to_K (x : Pt X O) (η) : x.to .K η = x.tw.mul η := congrArg (fun f => (KuriharaNumbers.BoundaryTwist.mk x.T.lv f).mul η) (SliceDominantTwists.raise_self x)

theorem mark_K (q : Q) : (lnK Q q).mark (Fld.K (D := D)).U = q.1.toMarked := (PlaceAboveAuxiliaryPrime.mark_of_split inf_le_right).trans (one_smul (𝔾 p) _)

theorem red_root {u : y.V.O} {k : ℕ} (e : u ^ p ^ k = 1) : y.V.red u = 1 :=
  (iterateFrobenius y.V.κ p k).injective (by simp [iterateFrobenius_def, ← map_pow, e])

theorem distinct (s : (⊤ : D.Layer).Splits Q) (h : IsPairs T z) {T' : SliceModulus D} (m : ∀ i, (pairs D z i).w ∈ T'.S) : Distinct D.K fun i => (lines Q z i).w := by
  have : ∀ (q : Q) i, (pairs D z i).w ∉ q.1.w.prime D.K := fun q i ⟨g, k, e⟩ => PlaceAboveAuxiliaryPrime.notMem (q.1, ⟨g, k⟩) T' (by rw [PlaceAboveAuxiliaryPrime.w, e]; exact m i)
  rintro (i | i) (j | j) a
  exacts [congrArg _ (Subtype.ext (s.1 _ i.2 _ j.2 a)), (this i j a).elim, (this j i (G.PlaceDescent.mem_prime_symm a)).elim, congrArg _ (h.distinct i j a)]

theorem exists_pairs {P : Place p → Prop} (h : ∀ F, G.Bdd F → ∃ v, G.New F v ∧ G.Line D.toR v ∧ D.Good v ∧ P v) (T : SliceModulus D) (n : ℕ) :
    ∃ z : Fin n → Marked p, IsPairs T z ∧ (∀ i, G.Line D.toR (z i).w ∧ (z i).w.tame (z i).τ = 1) ∧ ∀ i, P (z i).w := by
  obtain ⟨v, a, inj⟩ := exists_seq_of_forall_finset_exists (fun v => v ∉ T.S ∧ G.Line D.toR v ∧ D.Good v ∧ P v) (·.char ≠ ·.char) fun s _ =>
    (h (T.S ∪ s) (G.PlaceDescent.bdd_union T.lv.level.finite (s.finite_toSet.image _))).imp fun v k =>
      ⟨⟨fun m => k.1 v (Or.inl m) rfl, k.2⟩, fun w m => k.1 w (Or.inr m)⟩
  choose out l gd hP using a
  choose τ I one using fun i => Place.tame_surjOn (gd i).1 1
  choose φ fr using fun i => (v i).exists_isFrob D.K
  refine ⟨fun i => ⟨v i, τ i, φ i⟩, ⟨fun i => ⟨⟨(l i).deep.1, ⟨⟨I i, G.TwistRankBound.line_I (l i) (I i)⟩, by simp [one]⟩, fr i⟩, (l i).deep⟩,
    (gd ·), (out ·), ?_⟩, fun i => ⟨l i, one i⟩, (hP ·)⟩
  have ch : ∀ {u w : Place p}, w ∈ u.prime D.K → u.char = w.char := fun ⟨_, _, e⟩ => by simp [← e]
  have ni := fun i => G.not_inert (D := D.toR) le_rfl (.inr (gd i))
  rintro (i | i) (j | j) a <;> obtain rfl : i = j := Fin.ext (Injective.of_lt_imp_ne (f := fun i => (v i).char) inj (by simpa [pairs] using ch a))
  exacts [rfl, (ni _ a).elim, (ni _ (G.PlaceDescent.mem_prime_symm a)).elim, rfl]

theorem euler_ne (hM : M.Laws) (h : At b L y.x η W) {q w φ} (ps : y.x.Passes q) (m : w ∈ q.w.prime D.K) (sp : w.Split D.K L.U) (fr : w.IsFrob L.U φ)
    (n : cond b (D.ω φ = -1 ∧ η φ = 1) (η φ ≠ 1)) (t) : (y.x.to L η).iwasawaTwist ((M.sys t b L).base.euler (y.x.to L η).T.S w φ) ≠ 0 := by
  obtain ⟨g, hg, rfl⟩ := m
  have fK := (sp.isFrob_iff L.le_K).1 fr
  have f0 := ps.deep.isFrob.smul hg
  have dp := ps.deep.deep.smul hg
  have out : g • q.w ∉ y.x.T.S := fun k => ps.notMem (by simpa using y.x.T.lv.level.stable _ (inv_mem hg) _ k)
  have o := mt (@SliceModulus.ramifiedPlaces_subset_sliceModulus _ _ _ y.x.T _) out
  have ch : y.x.tw.ch φ = y.x.tw.ch q.φ := by
    rw [← SliceEulerFactors.twistCharacter_conj _ hg q.φ, KuriharaNumbers.BoundaryTwist.ch, ← SliceEulerFactors.cl_eq_of f0.1 fK.1 (cl_eq_one_of_mem_I out (f0.isFrob_iff.1 fK).1)]; rfl
  have eH : M.H L (g • q.w) = X.H (g • q.w) := by
    obtain ⟨F, _, _, j, inj⟩ := SliceEulerFactors.exists_closure X
    obtain ⟨α, e⟩ := SliceEulerFactors.exists_roots hM j o
    have : (g • q.w).resDeg L.U = (g • q.w).resDeg D.K := by
      unfold Place.resDeg; congr 2; exact le_antisymm (inf_le_inf_left _ L.le_K) (le_inf inf_le_left sp)
    apply Polynomial.map_injective j inj
    rw [SliceEulerFactors.roots hM L o e, e, this, Nat.div_self (Place.resDeg_pos _ _)]; simp only [pow_one]
  rw [SliceEulerFactors.iw_euler_eq_eval, h.coef_to, h.ch_to_eq_mul fr.1, ch, show (M.sys t b L).H (g • q.w) = _ from
    D.eulerPoly_congr (ψ := ⟨φ, fK.1⟩) dp.1.not_mem_pPlaces (D.isFrob_someFrob _ _ _) fr _ _, D.eulerPoly_deep (dp.2 ⟨fK.mem_D, fK.1⟩), eH,
    hM.H_smul _ (fun k => ps.notMem (y.x.T.ramifiedPlaces_subset_sliceModulus k)) g hg]
  cases b
  swap; · simpa [R.Setting.branch, R.Setting.ωK, n.1, n.2, Polynomial.eval₂_comp] using ps.neg.ne_zero
  suffices (X.H q.w).eval₂ y.x.tw.coef (y.x.tw.ch q.φ * η φ) ≠ 0 by simpa [R.Setting.branch] using this
  obtain ⟨k, e⟩ := ((X.H q.w).map y.x.tw.coef).binomExpansion (y.x.tw.ch q.φ) (y.x.tw.ch q.φ * (η φ - 1))
  simp only [Polynomial.derivative_map, Polynomial.eval_map] at e
  rw [← mul_one_add, add_sub_cancel, ps.root, zero_add, sq, ← mul_assoc k, ← add_mul] at e
  rw [e]
  refine mul_ne_zero (ne_zero_of_map (f := y.V.red) ?_) (mul_ne_zero (SliceEulerFactors.isUnit_twistCharacter ..).ne_zero (sub_ne_zero.2 n))
  simpa [red_root (SliceEulerFactors.fin_pow h.fin fr.1).choose_spec] using (y.V.isUnit_iff _).1 ps.simple

variable (M y z) in
structure Arc (v : σ → y.Ω) where
  laws : M.Laws
  passes : ∀ i, y.x.Passes (pairs D z i)
  reg : M.Reg y.x
  T : SliceModulus D
  le : y.x.T ≤ T
  reg' : M.Reg (y.x.raise le)
  isPairs : IsPairs T z
  F : Pt X (PowerSeries y.Ω)
  level : F.T.S = T.S ∪ ⋃ i, (pairs D z i).w.prime D.K
  anti : F.Anti
  arc : (y.x.map y.V.inc).tw.IsArc F.tw (pairs D z) (fun i => Sum.elim v (-v) i * (Sum.elim 1 (-1) i : y.Ω)) (Sum.elim 1 (-1))
  Ω : Type
  [field : Field Ω]
  i : PowerSeries y.Ω →+* Ω
  inj : Injective i
attribute [instance] Arc.field

theorem val_raise (hM : M.Laws) (hb : b = true → L = .K) (t) (x : KuriharaNumbers.BoundaryTwist D.B L.U X.Λ O) (s : D.pR ⊆ x.T.S) {T} (le : x.T ≤ T) :
    (M.sys t b L).val (x.raise le) = (M.sys t b L).eul x (T.S \ x.T.S) * (M.sys t b L).val x := by
  obtain ⟨a, e, k⟩ := KuriharaNumbers.BoundaryExpansions.lower_meas (x := x) ((hM.normRel t b L hb).mono s) le_rfl le
  simp only [← k, KuriharaNumbers.Sys.val, RingHom.comp_apply, e, map_mul, KuriharaNumbers.BoundaryExpansions.lower_self]

theorem to_raise {x : Pt X O} {η} (h : At b L x η W) (le : x.T ≤ T) : (x.raise le).to L η = (x.to L η).raise (T := T.lv.res L.le_K) le :=
  (congrArg (·.mul η) (SliceEulerFactors.raise_res x.tw L.le_K (T := T.lv) le)).trans (KuriharaNumbers.BoundaryTwist.mul_raise (x := x.tw.res L.le_K) (T := T.lv.res L.le_K) h.fin le).symm

theorem exists_arc (hM : M.Laws) (a : y.x.Anti) (r : M.Reg y.x) (h : IsPairs T z) (ps : ∀ i, y.x.Passes (pairs D z i)) (v) : Nonempty (Arc M y z v) := by
  obtain ⟨T₁, _, le, k, -, lv, u, ex⟩ := hM.exists_arcs a (w := Empty.elim) (z := z) ⟨Sum.rec nofun h.deep, Sum.rec nofun h.good,
    Sum.rec nofun fun i => (ps (.inl i)).notMem, by simpa [Distinct, pairs] using h.distinct⟩
  obtain ⟨F, rfl, an, arc, -⟩ := ex _ y.V.inc v 1
  exact ⟨hM, ps, r, T₁, le, fun t b => (congrArg IsUnit (val_raise (L := .K) hM (fun _ => rfl) t y.x.tw y.x.T.ramifiedPlaces_subset_sliceModulus (T := T₁.lv) le)).mpr ((u t b).mul (r t b)),
    ⟨h.1, h.2, fun i => k.3 (.inr i), h.4⟩, F, lv, an, by convert arc using 2 with i; cases i <;> simp,
    FractionRing (PowerSeries y.Ω), _, IsFractionRing.injective _ _⟩

namespace Arc
variable {v : σ → y.Ω} (A : Arc M y z v)

instance : CharZero A.Ω := charZero_of_injective_ringHom (A.i.comp PowerSeries.C).injective
def j : y.V.O →+* A.Ω := A.i.comp (PowerSeries.C.comp y.V.inc)
abbrev x : Pt X A.Ω := A.F.map A.i
def S : Sp A.Ω y.Ω := ⟨_, A.i, PowerSeries.constantCoeff, A.inj, fun _ n => PowerSeries.isUnit_iff_constantCoeff.2 n.isUnit⟩

theorem j_inj : Injective A.j := A.inj.comp (PowerSeries.C_injective.comp Subtype.val_injective)
theorem nearF : A.F.Near := fun a n => by rw [(SliceEulerFactors.arc_iff.1 A.arc).2.2.1]; exact ((y.near a n).map y.V.inc).map _
theorem near : A.x.Near := fun a n => (A.nearF a n).map A.i
theorem arc_twist_anticyclotomic : A.x.Anti := let ⟨S, h, j, e⟩ := A.anti; ⟨S, h, A.i.comp j, congrArg A.i.comp e⟩

theorem atF (h : At b L y.x η W) : At b L A.F (PowerSeries.C ∘ y.V.inc ∘ η) W :=
  have k := ((h.raise (T := A.F.T) A.arc.le).map y.V.inc).map PowerSeries.C
  ⟨k.1, k.2, k.3, fun _ => A.anti.thru _ _ (Finset.mem_singleton_self _), k.5⟩

theorem atX (h : At b L y.x η W) : At b L A.x (A.j ∘ η) W := (A.atF h).map A.i

theorem eul_ne (h : At b L y.x η W) {Z} (hZ : IsStable L.U Z) (d : Disjoint A.T.S Z) (n : ∀ i, ∀ w ∈ (pairs D z i).w.prime D.K, w ∉ Z →
    w.Split D.K L.U ∧ ∀ φ, w.IsFrob L.U φ → cond b (D.ω φ = -1 ∧ η φ = 1) (η φ ≠ 1)) (t) :
    (M.sys t b L).eul (y.x.to L η) (A.F.T.S \ (y.x.T.S ∪ Z)) ≠ 0 := by
  have u : IsUnit ((M.sys t b L).val ((y.x.raise A.le).to L η)) := A.laws.isUnit (y := y.raise A.le) A.reg' t (h.raise A.le)
  rw [to_raise h, val_raise A.laws h.1 t (y.x.to L η) y.x.T.ramifiedPlaces_subset_sliceModulus (T := A.T.lv.res L.le_K) A.le] at u
  have : A.F.T.S \ (y.x.T.S ∪ Z) = A.T.S \ y.x.T.S ∪ (A.F.T.S \ A.T.S) \ Z := by
    have : y.x.T.S ⊆ A.T.S := A.le
    ext w; have a := @this w; have b := fun m : w ∈ A.T.S => Set.disjoint_left.1 d m
    simp only [A.level, Set.mem_union, Set.mem_diff]; clear * - a b; tauto
  rw [this, KuriharaNumbers.Sys.eul, System.eul_union (K := L.U) (h := (KuriharaNumbers.BoundaryExpansions.ps A.T.lv y.x.T.lv).mono L.le_K) (h' := ((KuriharaNumbers.BoundaryExpansions.ps A.F.T.lv A.T.lv).mono L.le_K).diff hZ)
    (hd := Set.disjoint_left.2 fun _ a b => b.1.2 a.1), map_mul]
  refine mul_ne_zero (left_ne_zero_of_mul u.ne_zero) (nonZeroDivisors.ne_zero (Submonoid.mem_comap.1 ?_))
  apply System.eul_mem
  intro w m φ fr
  obtain ⟨i, k⟩ := Set.mem_iUnion.1 (Or.resolve_left (A.level.le m.1.1) m.1.2)
  exact mem_nonZeroDivisors_of_ne_zero (euler_ne A.laws h (A.passes i) k (n i w k m.2).1 fr ((n i w k m.2).2 φ fr) t)

theorem frozen (h : At b L y.x η W) (n : ∀ i, ∀ w ∈ (pairs D z i).w.prime D.K,
    w.Split D.K L.U ∧ ∀ φ, w.IsFrob L.U φ → cond b (D.ω φ = -1 ∧ η φ = 1) (η φ ≠ 1)) (t) :
    (M.sys t b L).val (A.x.to L (A.j ∘ η)) ≠ 0 ∧ ∀ J, A.S.R (M.A t b L A.x (A.j ∘ η) W J) (M.A t b L (y.x.map y.V.inc) (y.V.inc ∘ η) W J) := by
  have le : y.x.T ≤ A.F.T := A.arc.le
  have e1 : A.F.map PowerSeries.constantCoeff = (y.x.raise le).map y.V.inc := congrArg (Pt.mk _) (RingHom.ext A.arc.const)
  have e2 : PowerSeries.constantCoeff ∘ PowerSeries.C ∘ y.V.inc ∘ η = y.V.inc ∘ η := rfl
  have ne := A.eul_ne h (Z := ∅) (fun _ _ _ => id) (by simp) (fun i w m _ => n i w m) t
  rw [Set.union_empty] at ne
  have u : IsUnit ((M.sys t b L).val (((y.x.raise le).map y.V.inc).to L (y.V.inc ∘ η))) := by
    rw [(h.raise le).to_map, to_raise h]
    exact ((map_ne_zero_iff y.V.inc Subtype.val_injective).2 ((val_raise A.laws h.1 t (y.x.to L η) y.x.T.ramifiedPlaces_subset_sliceModulus (T := A.F.T.lv.res L.le_K) le).trans_ne
      (mul_ne_zero ne (A.laws.isUnit A.reg t h).ne_zero))).isUnit
  have uF : IsUnit ((M.sys t b L).val (A.F.to L (PowerSeries.C ∘ y.V.inc ∘ η))) := by
    rw [← e1, ← e2, (A.atF h).to_map] at u; exact PowerSeries.isUnit_iff_constantCoeff.2 u
  refine ⟨(congrArg _ ((A.atF h).to_map A.i)).trans_ne (uF.map A.i).ne_zero, fun J =>
    ⟨_, (congrFun (A.laws.A_map A.nearF (A.atF h) t uF A.i fun _ => (map_eq_one_iff _ A.inj).1) J).symm, ?_⟩⟩
  have := A.laws.A_map A.nearF (A.atF h) t uF PowerSeries.constantCoeff fun _ e => (congrArg PowerSeries.C e).trans (map_one _)
  rw [e1, e2] at this
  exact congrFun (this.symm.trans (A.laws.A_raise (x := y.x.map y.V.inc) (fun a n => (y.near a n).map y.V.inc) (h.map _) t le u)) J

variable (s : (⊤ : D.Layer).Splits Q) (h : At false .K y.x η (lnK Q)) (one : ∀ q : Q, η q.1.φ = 1) (e : κ ↪ σ ⊕ σ)
  (he : ∀ i, η (pairs D z i).φ = 1 ↔ ∃ a, e a = i) (t : Bool)
include A s h

theorem through_all : (M.sys t false .K).Through y.x.tw (lines Q z) :=
  A.laws.through_K (Sum.rec (fun q => A.laws.passes_toMarked_of_ch_eq_one y.near (h.thru q)) A.passes) (distinct s A.isPairs (T' := A.F.T) A.arc.mem) (by simp) t

include one he

theorem through : (M.sys t false .K).Through (y.x.to .K η) (Sum.elim (fun q : Q => q.1.toMarked) fun i => pairs D z (e i)) := by
  have k : (M.sys t false .K).Through y.x.tw (Sum.elim (fun q : Q => q.1.toMarked) fun i => pairs D z (e i)) := by
    convert (A.through_all s h t).comp (.sumMap (.refl Q) e) using 1; exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have o : ∀ i, η (Sum.elim (fun q : Q => q.1.toMarked) (fun i => pairs D z (e i)) i).φ = 1 := Sum.rec one fun i => (he _).2 ⟨i, rfl⟩
  refine ⟨k.1, A.laws.kuriharaRichHypotheses_base (L := .K) (y.x.to .K η) y.x.T.R_subset (fun _ => rfl) t, k.2.deep, k.2.notMem, k.2.inj, fun i => ?_, fun i => ?_⟩
  · rw [SliceEulerFactors.iw_euler_eq_eval, h.coef_to, h.ch_to_eq_mul (k.2.deep i).isFrob.1, o, mul_one, ← SliceEulerFactors.iw_euler_eq_eval]; exact k.2.root i
  · rw [SliceEulerFactors.iw_cofactor_eq_derivative_eval, h.coef_to, h.ch_to_eq_mul (k.2.deep i).isFrob.1, o, mul_one, ← SliceEulerFactors.iw_cofactor_eq_derivative_eval]; exact k.2.simple i

theorem moving {a} (ha : a = y.V.inc ∘ (M.sys t false .K).poly (y.x.to .K η) (Sum.elim (fun q : Q => q.1.toMarked) fun i => pairs D z (e i)))
    {u : Q ⊕ κ → y.Ω} (hu : u = Sum.elim (0 : Q → y.Ω) fun i => Sum.elim v (-v) (e i)) (n : G.ev a u ≠ 0) : (M.sys t false .K).val (A.x.to .K (A.j ∘ η)) ≠ 0 ∧
    ∀ J, A.S.R (M.A t false .K A.x (A.j ∘ η) (lnK Q) J) (part Sum.inl (G.slope a u) J) := by
  have th := A.through s h one e he t
  have arc := SliceEulerFactors.arc_comp (SliceEulerFactors.arc_mul (η := y.V.inc ∘ η) A.arc (fun i => (A.passes i).deep) (h.map y.V.inc).fin) e
  rw [← to_K, ← to_K, h.to_map] at arc
  obtain ⟨tF, ex⟩ := (th.map y.V.inc).unfold arc (fun q => by simpa [PlaceAboveAuxiliaryPrime.w, lnK] using PlaceAboveAuxiliaryPrime.notMem (lnK Q q) A.F.T) fun q => by
    rw [← h.to_map, ← mark_K, (A.atF h).ch_to_mark_eq, (h.map _).ch_to_mark_eq]; rfl
  choose g g1 g2 using ex
  have ne := A.eul_ne h (Z := ⋃ i, (pairs D z (e i)).w.prime D.K) (fun g m _ => by simpa using fun i k => ⟨i, G.PlaceDescent.mem_prime_trans (G.PlaceDescent.smul_mem_prime m _) k⟩)
    (KuriharaNumbers.BoundaryExpansions.disj (T := A.T.lv) fun i => by
      rcases e i with i | i
      · exact A.isPairs.3 i
      obtain ⟨g, m, k⟩ := G.PlaceDescent.mem_prime_symm (G.Fld.cc (G.IsLayer.isFld (D := D.toR) (.inl rfl)) (z i).w)
      exact fun c => A.isPairs.3 i (k ▸ A.T.lv.level.stable g m _ (A.T.cStable _ c)))
    (fun i w m n => ⟨inf_le_right, fun φ fr k => by
      suffices η (pairs D z i).φ = η φ by obtain ⟨i, rfl⟩ := (he i).1 (this.trans k); exact n (Set.mem_iUnion.2 ⟨i, m⟩)
      obtain ⟨ν, _, -, hν⟩ := h.fin
      obtain ⟨g, hg, q⟩ := G.PlaceDescent.mem_prime_symm m
      have f := fr.smul hg
      have f0 := (A.passes i).deep.isFrob
      rw [q] at f
      rw [← hν _ f0.1, ← hν _ fr.1]
      refine congrArg ν ((SliceEulerFactors.cl_eq_of f0.1 f.1 (cl_eq_one_of_mem_I (A.passes i).notMem (f0.isFrob_iff.1 f).1)).trans ?_)
      rw [cl_mul (mul_mem hg fr.1) (inv_mem hg), mul_comm, ← cl_mul (inv_mem hg) (mul_mem hg fr.1), inv_mul_cancel_left]; rfl⟩) t
  obtain ⟨c, c0, hc⟩ : ∃ c ≠ 0, ∀ J, A.S.R (A.i (g J)) (c * part Sum.inl (G.shift a u) J) := by
    have un := A.laws.isUnit A.reg t h
    have : ∀ J, (y.V.inc ∘ (M.sys t false .K).kurihara₂ (y.x.to .K η) (Sum.elim (fun q : Q => q.1.toMarked) fun i => pairs D z (e i))) J =
      y.V.inc ((M.sys t false .K).val (y.x.to .K η)) * a J := fun J => by rw [ha, comp_apply, comp_apply, ← map_mul, KuriharaNumbers.Sys.poly, Ring.mul_inverse_cancel_left _ _ un]
    have y0 : ∏ i, (Sum.elim 1 (-1) (e i) : y.Ω) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by cases e i <;> simp
    refine ⟨_, mul_ne_zero (mul_ne_zero (mul_ne_zero ((map_ne_zero_iff y.V.inc Subtype.val_injective).2 ne)
      (KuriharaNumbers.BoundaryExpansions.cof_unit ((th.map y.V.inc).comp .inr) .univ).ne_zero) y0) (un.map y.V.inc).ne_zero, fun J => ⟨g J, rfl, (g2 J).trans ?_⟩⟩
    rw [form_ev, th.kuriharaNumber_map, hu, shift_inl]
    simp only [this, G.ev, mul_assoc, ← Finset.mul_sum]; rfl
  have h0 : A.S.R (A.i (g ∅)) (c * G.ev a u) := by simpa [part, G.shift, G.ev] using hc ∅
  have x0 : A.i (.X ^ Fintype.card κ) ≠ 0 := (map_ne_zero_iff _ A.inj).2 (pow_ne_zero _ PowerSeries.X_ne_zero)
  rw [A.laws.A_eq A.near (A.atX h) t fun q => by rw [mark_K, comp_apply, one, map_one], funext mark_K,
    show A.x.to .K (A.j ∘ η) = _ from (A.atF h).to_map A.i]
  unfold KuriharaNumbers.Sys.poly
  rw [← (tF.map A.i).kuriharaNumber_empty, tF.kuriharaNumber_map]
  simp only [comp_apply, g1, map_mul, Ring.inverse_eq_inv, inv_mul_eq_div, mul_div_mul_left _ _ x0, part, G.slope]
  exact ⟨mul_ne_zero x0 (h0.ne_zero (mul_ne_zero c0 n)), fun J => by simpa only [mul_div_mul_left _ _ c0, part] using (hc J).div h0 (mul_ne_zero c0 n)⟩

end Arc

theorem eventually_specialises_polynomials (hM : M.Laws) (am : M.Ample) [CharZero K] {x : Pt X K} (a : x.Anti) (n : x.Near) :
    ∀ᶠ y : Gen X in big X, M.Reg y.x ∧ ∃ ε : K → y.V.O, ε 1 = 1 ∧
      (∀ u v, (∃ k : ℕ, u ^ p ^ k = 1) → (∃ k : ℕ, v ^ p ^ k = 1) → ε (u * v) = ε u * ε v ∧ (ε u = ε v → u = v)) ∧
      ∃ S : Sp y.Ω K, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] t b L η (W : ι → PlaceAboveAuxiliaryPrime D), At b L x η W →
        (∀ i, y.x.tw.ch (W i).1.φ = 1) → (M.sys t b L).val (x.to L η) ≠ 0 →
        At b L y.x (ε ∘ η) W ∧ ∀ J, S.R ((y.V.inc ∘ M.A t b L y.x (ε ∘ η) W) J) (M.A t b L x η W J) := by
  filter_upwards [hM.eventually_reg am, hM.eventually_spec a n] with y r ⟨ε, one, mul, S, h⟩
  refine ⟨r, ε, one, fun u v ⟨k, a⟩ ⟨l, b⟩ => mul (k + l) u v (by rw [pow_add, pow_mul, a, one_pow]) (by rw [pow_add, pow_mul', b, one_pow]),
    S, fun ι _ _ t b L η W c d e => ?_⟩
  have k := h ι t b L η W c d e
  rwa [hM.A_map y.near k.1 t (hM.isUnit r t k.1) _ fun _ => (map_eq_one_iff y.V.inc Subtype.val_injective).1] at k

end ArtinSoluble.L.SliceTheory.SliceInductiveStep
