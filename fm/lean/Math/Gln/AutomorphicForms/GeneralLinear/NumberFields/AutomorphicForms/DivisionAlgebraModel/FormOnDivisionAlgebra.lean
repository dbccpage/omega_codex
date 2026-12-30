import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.DivisionAlgebraModel.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Lemmas

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology Polynomial
open scoped Classical Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions SteinbergForms.Statement
open SteinbergRankThree.Statement (Adeles adeleAt)

section
variable {V ι : Type} [AddCommGroup V] [Module ℂ V]
theorem eigen_one (T : Module.End ℂ V) (Q : V → Prop) (hQ : ∀ (c : ℂ) u, Q u → Q (T u - c • u)) (d : ℕ) :
    ∀ (p : ℂ[X]) u, p.Monic → p.natDegree = d → Q u → u ≠ 0 → aeval T p u = 0 → ∃ u ≠ 0, Q u ∧ ∃ c : ℂ, T u = c • u := by
  induction d with
  | zero => intro p u hp hd _ hu e; rw [hp.natDegree_eq_zero.1 hd] at e; exact absurd (by simpa using e) hu
  | succ d ih =>
    intro p u hp hd q hu e
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 hc
    have hr := (monic_X_sub_C c).of_mul_monic_left hp
    by_cases h : T u - c • u = 0
    · exact ⟨u, hu, q, c, sub_eq_zero.1 h⟩
    · rw [(monic_X_sub_C c).natDegree_mul hr, natDegree_X_sub_C] at hd
      exact ih r _ hr (by omega) (hQ c u q) h (by rw [mul_comm, map_mul] at e; simpa using e)

theorem eigen_all (T : ι → Module.End ℂ V) (hT : ∀ i j u, T i (T j u) = T j (T i u)) {n : ℕ} (hn : n ≠ 0) (s : Finset ι) :
    ∀ Q : V → Prop, (∀ i (c : ℂ) u, Q u → Q (T i u - c • u)) → (∀ i u, Q u → (T i ^ n) u = u) → (∃ u ≠ 0, Q u) →
      ∃ u ≠ 0, Q u ∧ ∀ i ∈ s, ∃ c : ℂ, T i u = c • u := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s _ ih =>
    rintro Q h e ⟨u, hu, q⟩
    obtain ⟨u, hu, q, c, hc⟩ := eigen_one (T i) Q (h i) _ _ u (monic_X_pow_sub_C 1 hn) rfl q hu (by simp [e i u q])
    obtain ⟨u, hu, q, hs⟩ := ih (fun u => Q u ∧ T i u = c • u)
      (fun j d u q => ⟨h j d u q.1, by rw [map_sub, map_smul, hT, q.2, map_smul, smul_sub, smul_comm]⟩) (fun j u q => e j u q.1) ⟨u, hu, q, hc⟩
    exact ⟨u, hu, q.1, Finset.forall_mem_insert .. |>.2 ⟨⟨c, q.2⟩, hs⟩⟩
end

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {S : Finset (Pl k)}

theorem nu_of (N : IwahoriNormaliserMapRules n S) {y : AwayPartTimesOrders n S} (h : y.2 = 1) : nu n S y.1.1 = y := by
  have e := (N.off _).2.2.1 y.1.2
  refine Prod.ext (Subtype.ext ((Main.Top.adelicAnalysis_aux_three_holds k n).ext _ _ (N.off _).1 fun v => ((N.off _).2.1 v).trans ?_)) ?_
  · split_ifs with hv; exacts [(e v hv).symm, rfl]
  · rw [h]; exact nu_snd N (j := 0) fun v hv => by simp [e v hv]

theorem nu_pow (N : IwahoriNormaliserMapRules n S) (o) : ∃ z, nu n S (blockScalarDiagonal n z) = (1, o ^ n) := by
  obtain ⟨g, -, hg⟩ := N.ovr.onto (1, o)
  have h1 : off S g = 1 := congrArg (·.1.1) hg
  have e : ∀ {B : Type} [CommRing B] (f : Ad k →+* B), GeneralLinearGroup.map f g = 1 → GeneralLinearGroup.map f (blockScalarDiagonal n g.det : G k n) = 1 := fun f h => by
    have : f g.val.det = 1 := (f.map_det _).trans ((congrArg (·.val.det) h).trans det_one)
    rw [map_scalarMatrix]; exact Units.ext (by simp [scalarUnit_val_eq_smul_one, this])
  refine ⟨g.det, Prod.ext (nu_fst N (e _ ?_) fun v hv => e _ ?_) ?_⟩
  · simpa [h1] using! (N.off g).1.symm
  · simpa [h1, hv] using! ((N.off g).2.1 v).symm
  · have : GeneralLinearGroup.det (blockScalarDiagonal n g.det : G k n) = g.det ^ n := Units.ext (by simp [scalarUnit_val_eq_smul_one])
    exact (congrArg (ordersOn₂ S) this).trans ((map_pow ..).trans (congrArg (·.2 ^ n) hg))

theorem component (hn : n ≠ 0) (N : IwahoriNormaliserMapRules n S) {w : AwayPartTimesOrders n S → ℂ} (h0 : w ≠ 0) (hc : Continuous w) (hz : ∀ z y, w (nu n S (blockScalarDiagonal n z) * y) = w y) :
    ∃ u ≠ 0, (Continuous u ∧ (∀ a, (∀ y, w (a * y) = w y) → ∀ y, u (a * y) = u y) ∧ Like (.id _) (w ∘ nu n S) ((nu n S).comp (.id _)) u) ∧
      ∀ t : AwayPartTimesOrders n S, t.1 = 1 → ∃ c, ∀ y, u (y * t) = c * u y := by
  have := N.locallyCompactBorelGroups.2
  have cm (o) (y : AwayPartTimesOrders n S) : y * (1, o) = (1, o) * y := Prod.ext (by simp) (mul_comm ..)
  have fx (o) (y : AwayPartTimesOrders n S) : w ((1, o ^ n) * y) = w y := by obtain ⟨z, e⟩ := nu_pow N o; rw [← e, hz]
  let T (o : S → ℤ) : Module.End ℂ (AwayPartTimesOrders n S → ℂ) := .funLeft ℂ ℂ fun y => (1, .ofAdd o) * y
  have pw (o u m) (y : AwayPartTimesOrders n S) : (T o ^ m) u y = u ((1, .ofAdd o ^ m) * y) := by
    induction m generalizing y with
    | zero => simp [← Prod.one_eq_mk]
    | succ m ih => rw [pow_succ', Module.End.mul_apply]; exact (ih _).trans (by simp [← mul_assoc, pow_succ])
  refine (eigen_all T (fun i j u => funext fun y => congrArg u (by beta_reduce; rw [← mul_assoc, cm, mul_assoc])) hn (Fintype.piFinset fun _ => .Ico 0 n)
    (fun u => Continuous u ∧ (∀ a, (∀ y, w (a * y) = w y) → ∀ y, u (a * y) = u y) ∧ Like (.id _) (w ∘ nu n S) ((nu n S).comp (.id _)) u)
    (fun o c u q => ⟨(q.1.comp (continuous_const_mul _)).sub (q.1.const_smul c), fun a ha y => ?_, fun B hB g => ?_⟩)
    (fun o u q => funext fun y => (pw ..).trans (q.2.1 _ (fx _) y)) ⟨w, h0, hc, fun _ => id, fun B hB g => ?_⟩).imp
    fun u ⟨hu, q, e⟩ => ⟨hu, q, fun t ht => ?_⟩
  rotate_right
  · obtain ⟨c, hc⟩ := e (fun v => t.2.toAdd v % n) (by simp [Int.emod_nonneg, Int.emod_lt_of_pos, hn, Nat.pos_of_ne_zero hn])
    refine ⟨c, fun y => .trans ?_ ((q.2.1 _ (fx (.ofAdd fun v => t.2.toAdd v / n)) _).trans (congrFun hc y))⟩
    rw [← mul_assoc, Prod.mk_mul_mk 1, one_mul, ← cm]
    congr 2
    exact Prod.ext ht (funext fun v => (Int.mul_ediv_add_emod (t.2.toAdd v) n).symm)
  · change u (_ * (a * y)) - c * u (a * y) = u (_ * y) - c * u y
    rw [← mul_assoc, ← cm, mul_assoc, q.2.1 a ha, q.2.1 a ha]
  · have := congrArg₂ (· - c * ·) (q.2.2 B hB ((1, .ofAdd o) * g)) (q.2.2 B hB g)
    simpa [T, Finsupp.sum, Finset.mul_sum, mul_sub, mul_assoc, mul_left_comm c] using this
  · obtain ⟨x, -, rfl⟩ := N.ovr.onto g
    simpa using hB x

theorem at_mul (v : Pl k) (x) (a : Ad k) : adeleAt v x * a = adeleAt v (x * pv v a) :=
  Prod.ext (zero_mul _) (Subtype.ext (funext fun u => by
    change Pi.single (M := fun u : Pl k => u.adicCompletion k) v x u * a.2 u = Pi.single (M := fun u : Pl k => u.adicCompletion k) v (x * a.2 v) u
    by_cases h : u = v
    · subst h; simp
    · simp [h]))

theorem at_cut (N : IwahoriNormaliserMapRules n S) {v : Pl k} (hv : v ∉ S) (x) : adeleAt v x * cut S 1 = adeleAt v x := by
  rw [at_mul, (N.cut 1).2.1, ite_eq_right hv, map_one, mul_one]

variable {D : Type} [DivisionRing D] [Algebra k D] (N : IwahoriNormaliserMapRules n S) (X : Model n S D) {v : Pl k}

def spl (hv : v ∉ S) : Splitting n v D where
  emb :=
    { toFun m := X.σ (m.map (RamanujanBound.Statement.adeleAt v))
      map_zero' := by simp
      map_add' x y := by rw [Matrix.map_add _ (map_add _), map_add]
      map_mul' x y := by rw [Matrix.map_mul, X.mul.2] }
  scalar x := by
    have : (scalar (Fin n) x).map (RamanujanBound.Statement.adeleAt v) = adeleAt v x • 1 := by
      rw [scalar_apply, diagonal_map (map_zero _), smul_one_eq_diagonal]; rfl
    change X.σ _ = _
    rw [this, map_smul, X.one.2, smul_smul, at_cut N hv, Algebra.algebraMap_eq_smul_one]

theorem r_unit (hv : v ∉ S) (x) : X.r ((spl N X hv).unit x) = nu n S (finitePlaceEmbedding v x) := by
  have c : cut S 1 • (x.val - 1).map (RamanujanBound.Statement.adeleAt v) = (x.val - 1).map (RamanujanBound.Statement.adeleAt v) :=
    Matrix.ext fun a b => (mul_comm ..).trans (at_cut N hv _)
  have e : ((spl N X hv).unit x).val - 1 = X.σ ((x.val - 1).map (RamanujanBound.Statement.adeleAt v)) := add_sub_cancel_left ..
  rw [← nu_of N (X.snd _ (by rw [e, ← map_smul, c]))]
  exact congrArg _ (Units.ext (by rw [X.fst, e, X.inv.1, c]; rfl))

theorem s_form (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k] : St_nu k → St_like k → St_form k := by
  rintro nu' like n S D _ _ X w α ad odd h0 hc hl hz ⟨M, hM⟩ hs
  have hn := ad.three_le
  have N := nu' n (by omega) S
  obtain ⟨u, hu, ⟨uc, ul, uk⟩, ue⟩ := component (by omega) N h0 hc hz
  have out {v} (h : v ∉ S ∪ hs.toFinset) : v ∉ S ∧ RamanujanBound.Statement.HasSatake v (u ∘ nu n S) (α v) := by
    rw [Finset.mem_union, not_or] at h
    exact ⟨h.1, like n v _ _ _ (not_not.1 (hs.mem_toFinset.not.1 h.2)).1 (uk.comp (finitePlaceEmbedding v))⟩
  have key {v} (h : v ∉ S) (g) : ∃ g', X.r g = nu n S g' ∧ ∀ x, u (X.r (g * (spl N X h).unit x)) = (u ∘ nu n S) (g' * RamanujanBound.Statement.matrixAt v x) := by
    obtain ⟨g', -, e⟩ := N.ovr.onto (X.r g)
    exact ⟨g', e.symm, fun x => by rw [map_mul, r_unit, ← e, ← map_mul]; rfl⟩
  refine ⟨n, D, _, _, ⟨u ∘ X.r, fun h => hu (funext fun y => ?_), uc.comp X.cont, fun δ g => (congrArg u (map_mul ..)).trans (ul _ (hl δ) _), 1, fun z g => ?_, ?_,
    S ∪ hs.toFinset, fun v h => spl N X (out h).1, fun x => ?_, fun v h g κ hκ => ?_, α, fun v h ϖ hϖ j h1 hj g => ?_⟩, ad,
    ⟨rfl, fun v hv κ hκ => ?_, fun T _ hT hD κ hκ _ g => ?_⟩, hs.mono fun _ => (·.2), rfl⟩
  · obtain ⟨x, rfl⟩ := X.onto y; exact congrFun h x
  · rw [Function.comp_apply, map_mul, X.scal, ul _ (hz z)]; exact (one_mul _).symm
  · have t := X.cont.tendsto' 1 1 (map_one _)
    filter_upwards [((continuous_subtype_val.comp continuous_fst).tendsto 1).comp t ((Main.Top.adelicAnalysis_aux_three_holds k n).opn 1 M one_pos),
      (continuous_snd.tendsto 1).comp t ((isOpen_discrete {1}).mem_nhds rfl)] with κ h1 h2 h g
    have e : (glInfiniteComponent (X.r κ).1.1).val - 1 = 0 := by
      obtain ⟨a, o, h⟩ : ∃ a : Ad k, pinf a = 1 ∧ a • (κ.val - 1) = 0 := ⟨(1, 0), (pinf (k := k)).map_one, (Algebra.smul_def ..).trans h⟩
      have h' := (map_smul X.θ ..).symm.trans ((congrArg _ h).trans (map_zero _))
      change pinf.mapMatrix (X.r κ).1.1.val - 1 = 0
      rw [X.fst, map_add, map_one, add_sub_cancel_left]
      exact Matrix.ext fun a b => by simpa [o] using congrArg (pinf <| · a b) h'
    have := uk.fix (X.r κ).1.1 (fun y => (congrArg w (map_mul ..)).trans (hM (X.r κ).1.1 ⟨by rw [e, norm_zero], h1.2⟩ _)) (X.r g)
    simpa [nu_of N h2] using this
  · filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (X.θ (Adeles.of k D x) i j).2.2] with v hv h
    refine ⟨(X.θ (Adeles.of k D x)).map (pv v), hv, .trans (congrArg X.σ (?_ : _ = adeleAt v 1 • X.θ (Adeles.of k D x))) ?_⟩
    · exact Matrix.ext fun a b => ((at_mul v 1 _).trans (congrArg _ (one_mul _))).symm
    · rw [map_smul, X.inv.2, smul_smul, at_cut N (out h).1]
  · obtain ⟨g', e, e'⟩ := key (out h).1 g
    exact (e' κ).trans (((out h).2.1 κ hκ g').trans (congrArg u e.symm))
  · obtain ⟨g', e, e'⟩ := key (out h).1 g
    simp only [SteinbergRankThree.Statement.hecke, Function.comp_apply (g := X.r), e', e]
    exact (out h).2.2 ϖ hϖ j h1 hj g'
  · have hS : v ∈ S := by_contra fun h => hv.false (spl N X h)
    refine (ue (X.r κ) (Subtype.ext (Units.ext ?_))).imp fun c hc g => (congrArg u (map_mul ..)).trans (hc _)
    have z : adeleAt v 0 = 0 := (RamanujanBound.Statement.adeleAt v).map_zero
    rw [X.fst, ← hκ, map_smul, ← one_mul (κ.val - 1), X.mul.1, X.one.1, smul_mul_assoc, smul_smul, at_mul, (N.cut 1).2.1, ite_eq_left hS, mul_zero, z,
        zero_smul, add_zero]; rfl
  · obtain rfl : T = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => (hD v hv).false (spl N X fun h => odd v h ((hT v).1 hv))
    obtain rfl : κ = 1 := Units.ext (sub_eq_zero.1 (hκ.symm.trans (by simp)))
    rw [mul_one]

end GeneralLinearForms.JacquetLanglandsSteinberg
