import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.GrowingCells

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
variable {v : Win c.F} {σ τ : Type} [Fintype σ] [Fintype τ] {N m M R R' D s s₀ μ μ' : ℕ → ℕ} {ν : σ → ℕ → ℕ} {B : σ → Prop} {h : c.IntegralMapPair} {p : σ → LetterRow g δ × ℕ}
  {X : Set ℕ} {f : ℕ → ℕ} {b i a i' a' x x' o J : ℕ} {y y' : Lt} {e e' e₀ : BoxSides c.b c.V} {w w' : c.S.X (P v)} {q : SignedMove} {S : Set (c.S.X (P v))} {cp : ℕ × TT g → ℕ} {ε : ℝ}
variable (H : TwoLevelData v)
abbrev TwoLevelData.T (X : Set ℕ) (b a : ℕ) := Tm v H.e' (sh c X (sp b a) 1)
def IsPointOnFirstCopies (t : CarrierSpace v H.e') : Prop := (∀ X b a, (∀ x ∈ X, 2 ≤ x ∧ x < b) → H.T X b a t = t) ∧ ∀ y y' D, SignedMove.IsAdmissibleMove δ [(1, y, y')] → y'.c ≠ y.c → 2 ≤ y'.c →
  ScaleComparison c 0 (c.wt (Rc.pw v 1)) D → ScaleComparison c 4 D H.u → IsFixedByMove₂ v H.e' [(1, y, y')] D t
variable {H} (𝒯 : Set (CarrierSpace v H.e'))
def AdmissiblePoints : Set (CarrierSpace v H.e') := {y | Fam H.e' y} ∩ {y | ∀ t ∈ 𝒯, 0 ≤ ip t y}
def HigherCopyPoints (b : ℕ) : Set (CarrierSpace v H.e') := AdmissiblePoints 𝒯 ∩ {y | ∀ x < 2, ∀ a, H.T {x} b a y = y}
variable {𝒯} {𝒟 : Set (CarrierSpace v H.e)} {ρ : CarrierSpace v H.e → CarrierSpace v H.e'} {F : c.S.X (P v) → CarrierSpace v H.e'}
variable (H 𝒟 ρ) in
def Tw' : Prop := See 𝒟 ρ ∧ ∀ y ∈ 𝒟, Fam H.e' (ρ y) ∧ (∀ h, IntegralMapPairCondition h → Tm v H.e h y ∈ 𝒟 ∧ ρ (Tm v H.e h y) = Tm v H.e' h (ρ y)) ∧ ∀ (q : SignedMove) D a, q.IsAdmissibleMove δ → ScaleComparison c 0 (c.wt (Rc.pw v 1)) D →
    ScaleComparison c 4 D H.u → (∀ j i, a j i ≤ D j) → ht v H.e q D a y ∈ 𝒟 ∧ ρ (ht v H.e q D a y) = ht v H.e' q D a (ρ y)
variable (𝒟) in
def Sd' : Set (c.S.X (P v)) := {w | w ∈ CarrierDomain v H.e H.u H.M ∧ cr H.e H.u H.M w ∈ 𝒟}
variable (𝒯 𝒟 ρ) in
def SourcePoints : Set (c.S.X (P v)) := {w | w ∈ Sd' 𝒟 ∧ ρ (cr H.e H.u H.M w) ∈ AdmissiblePoints 𝒯}
omit [Fact l.Prime] in
theorem cone_preimage {X Y : Type*} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y] {K : Set X} {r : X → Y} (s : See K r) {T : Set Y} (k : IsClosedUnderAddSmul T) :
    IsClosedUnderAddSmul {x | x ∈ K ∧ r x ∈ T} := ⟨⟨s.cn.zero, s.isoOn.zero s.cn ▸ k.zero⟩, fun t x a => ⟨s.cn.smul t a.1, s.isoOn.1 t x a.1 ▸ k.smul t a.2⟩,
  fun _ a _ b => ⟨s.cn.box a.1 b.1, map_box_of_mem₂ s a.1 b.1 ▸ k.box a.2 b.2⟩⟩
omit [Fact l.Prime] in
theorem cl_nonneg {X : Type*} [MetricSpace X] [Hadamard X] [HCone X] (A : Set X) : IsClosed {y | ∀ t ∈ A, 0 ≤ ip t y} :=
  (IsClosedConvex.all fun t => IsClosedConvex.all fun _ : t ∈ A => by simpa only [coneInner_comm t] using closedConvex_setOf_le_inner₂ t 0).1
theorem ps_of {f} (i : Iso f) (k : ∀ t ∈ 𝒯, f t = t) {y} (m : y ∈ AdmissiblePoints 𝒯) (n : Fam H.e' (f y)) : f y ∈ AdmissiblePoints 𝒯 := ⟨n, fun t a => by rw [← k t a, i.cone_inner_map_map]; exact m.2 t a⟩
variable (z : CarrierHypotheses v)
include z
theorem membership_set_isClosed_and_condition : IsClosed (AdmissiblePoints 𝒯) ∧ IsClosedUnderAddSmul (AdmissiblePoints 𝒯) := ⟨(z.Mo.cone _ _ H.L'.1).2.inter (cl_nonneg 𝒯),
  (z.Mo.cone _ _ H.L'.1).1.inter (isCone_inner_nonneg₂ 𝒯)⟩
theorem membership_condition_of_two_le (l : 2 ≤ b) : IsClosedConvex (HigherCopyPoints 𝒯 b) := (IsClosedConvex.of (membership_set_isClosed_and_condition z).1 (membership_set_isClosed_and_condition z).2).inter
  (.all fun x => .all fun (o : x < 2) => .all fun a => cc_eq (transport_isometry (shear_unimodular_of_lt (lt_of_mem_singleton_of_lt (o.trans_le l)) a)) Iso.id)
theorem fam_T (o : ∀ x ∈ X, x < b) {y} (m : Fam H.e' y) : Fam H.e' (H.T X b a y) := ((tl z H.L'.l0).cen _ (sh_cen boundedMultiplier_one (spareCopy_notMem o))).2.1.1 m
theorem isPointOnFirstCopies_of_lt_two (r : IsCellRepresentation S F s M H.N R) (l : ScaleComparison c 0 H.u s) (j : Injective p) (n : ∀ᶠ j in c.UU, ∀ α, ν α j ∣ H.N j) (m : kw v H.N ν p B ∈ S) (o : ∀ α, (p α).2 < 2) : IsPointOnFirstCopies H (F (kw v H.N ν p B)) :=
  ⟨fun _ _ _ k => r.off z j m boundedMultiplier_one (spareCopy_notMem fun x a => (k x a).2) fun α a => (o α).not_ge (k _ a).1, fun _ _ D k a b d d' =>
    r.fx _ D _ m k d (lt' d' l) (fixed_by_move z.H z.I z.Mo (H.pw z) j a r.num.1 r.num.2 n fun α _ e => ((o α).not_ge (e ▸ b)).elim)⟩
theorem mem_higherCopyPoints_of_two_le (r : Rl S F s M) (l : 2 ≤ b) (j : Injective p) (m : kw v N ν p B ∈ S) (k : F (kw v N ν p B) ∈ AdmissiblePoints 𝒯) (o : ∀ α, 2 ≤ (p α).2) : F (kw v N ν p B) ∈ HigherCopyPoints 𝒯 b :=
  ⟨k, fun _ n _ => r.off z j m boundedMultiplier_one (spareCopy_notMem (lt_of_mem_singleton_of_lt (n.trans_le l))) fun α (e : _ = _) => n.not_ge (e ▸ o α)⟩
theorem perp1 (r : Rl S F s M) (l : 2 ≤ b) (n : x < 2) (m : k1 v H.N μ i a x True ∈ S) (k : F (k1 v H.N μ i a x True) ∈ 𝒯) {A₁} (o : ∀ y ∈ A₁, (∀ a, H.T {x} b a y = y) ∧
    0 ≤ ip (F (k1 v H.N μ i a x True)) y) : Perp {F (k1 v H.N μ i a x True)} (A₁ ∪ HigherCopyPoints 𝒯 b) :=
  InClosedConvexHull.perp (fun a => transport_isometry (shear_unimodular_of_lt (lt_of_mem_singleton_of_lt (n.trans_le l)) a)) (r.free z p1_inj m (H.pw z) (lt_of_mem_singleton_of_lt (n.trans_le l)) fun _ => rfl) fun y a => a.elim (o y) fun a => ⟨a.2 x n, a.1.2 _ k⟩
variable (W : Tw' H 𝒟 ρ)
include W
theorem membership_relation_twist : Rl (Sd' 𝒟) (fun w => ρ (cr H.e H.u H.M w)) H.u H.M := have r := rl0 z H.L.l0
  ⟨⟨(r.see.pre (.of W.1.cl W.1.cn)).1, cone_preimage r.see W.1.cn, fun w m => (W.1.nrm _ m.2).trans (r.see.nrm w m.1), fun w m w' m' => (W.1.iso _ m.2 _ m'.2).trans (r.see.iso w m.1 w' m'.1)⟩,
    fun _ m => (W.2 _ m.2).1, fun h w m o k => have a := r.cen h w m.1 o k; have b := (W.2 _ m.2).2.1 h o.1; ⟨⟨a.1, a.2 ▸ b.1⟩, (congrArg ρ a.2).trans b.2⟩,
    fun q D w m o d d' u _ ⟨a, p, e⟩ => e ▸ ((W.2 _ m.2).2.2 q D a o d d' p).2.symm.trans (congrArg ρ (r.fx q D w m.1 o d d' u _ ⟨a, p, rfl⟩))⟩
theorem membership_second_set_condition : IsClosedUnderAddSmul (SourcePoints 𝒯 𝒟 ρ) := cone_preimage (membership_relation_twist z W).see (membership_set_isClosed_and_condition z).2
theorem average_mem_and_map_average {q : τ → SignedMove} (o : ∀ t, (q t).IsAdmissibleMove δ) (d : ScaleComparison c 0 (c.wt (Rc.pw v 1)) D) (d' : ScaleComparison c 4 D H.u) {y} (m : y ∈ 𝒟) :
    (hE v H.e q D).av y ∈ 𝒟 ∧ ρ ((hE v H.e q D).av y) = (hE v H.e' q D).av (ρ y) :=
  have := W.1.av (E := hE v H.e q D) (E' := hE v H.e' q D) m (fun _ ⟨_, t, a, p, e⟩ y n => have k := (W.2 y n).2.2 _ D a (o t) d d' p
    ⟨e ▸ k.1, _, ⟨(((tl z H.L'.l0).hat _ D (o t) d (lt' d' H.le.1)).2 _ ⟨a, p, rfl⟩).1, t, a, p, rfl⟩, e ▸ k.2⟩) fun _ ⟨_, t, a, p, e⟩ y n =>
    ⟨_, ⟨(((tl z H.L.l0).hat _ D (o t) d d').2 _ ⟨a, p, rfl⟩).1, t, a, p, rfl⟩, e ▸ ((W.2 y n).2.2 _ D a (o t) d d' p).2⟩
  ⟨this.1, this.2.1⟩
variable (hT : ∀ t ∈ 𝒯, IsPointOnFirstCopies H t)
include hT
omit W in
theorem ps_T (o : ∀ x ∈ X, 2 ≤ x ∧ x < b) {y} (m : y ∈ AdmissiblePoints 𝒯) : H.T X b a y ∈ AdmissiblePoints 𝒯 :=
  ps_of (transport_isometry (shear_unimodular_of_lt (fun x k => (o x k).2) a)) (fun t k => (hT t k).1 X b a o) m (fam_T z (fun x k => (o x k).2) m.1)
omit W in
theorem transform_mem_higherCopyPoints (l : 2 ≤ b) (o : ∀ x ∈ X, 2 ≤ x ∧ x < b) {y} (m : y ∈ HigherCopyPoints 𝒯 b) : H.T X b a y ∈ HigherCopyPoints 𝒯 b := ⟨ps_T z hT o m.1, fun x n a' =>
  have o' := fun x k => (o x k).2; have n' := lt_of_mem_singleton_of_lt (n.trans_le l)
  (shear_actions_commute_of_lt n' o' y).trans (congrArg _ (m.2 x n a'))⟩
theorem mem_sourcePoints_and_chain (j : Injective p) (m : kw v N ν p B ∈ SourcePoints 𝒯 𝒟 ρ) (o : ∀ x ∈ X, 2 ≤ x ∧ x < b) (t : InClosedConvexHull (fun a => km v N ν (ra c p) B (sh c X (sp b a) 1)) w) :
    w ∈ SourcePoints 𝒯 𝒟 ρ ∧ InClosedConvexHull (fun a => H.T X b a (ρ (cr H.e H.u H.M (kw v N ν p B)))) (ρ (cr H.e H.u H.M w)) :=
  have k := (membership_relation_twist z W).ch z j m.1 boundedMultiplier_one (fun x a => (o x a).2) t
  ⟨⟨k.1, k.2 _ (.of (membership_set_isClosed_and_condition z).1 (membership_set_isClosed_and_condition z).2) fun _ => ps_T z hT o m.2⟩, k.2⟩
variable (ok : ∀ x x', x ≠ x' → SignedMove.IsAdmissibleMove δ [(1, ⟨i, a, x⟩, ⟨i', a', x'⟩)]) (d : ScaleComparison c 0 (c.wt (Rc.pw v 1)) D) (d' : ScaleComparison c 4 D H.u) (ci : Injective cp) (cx : ∀ t, x < cp t) (x2 : 2 ≤ x)
include ok d d' cx x2
omit W in
theorem preservesSet_moves : PreservesSet (hE v H.e' (mU i a i' a' x J cp) D) (AdmissiblePoints 𝒯) ∧ (x < b → PreservesSet (hE v H.e' (mU i a i' a' x J cp) D) (HigherCopyPoints 𝒯 b)) :=
  have k : PreservesSet (hE v H.e' (mU i a i' a' x J cp) D) (AdmissiblePoints 𝒯) := fun f ⟨j, _, m⟩ _ n => ps_of j (fun t k => (hT t k).2 _ _ D (ok _ _ (cx _).ne') (cx _).ne x2 d d' f m) n
    ((((tl z H.L'.l0).hat _ D (ok _ _ (cx _).ne') d (lt' d' H.le.1)).2 f m).2.1.1 n.1)
  ⟨k, fun l f ⟨j, t, m⟩ y n => ⟨k f ⟨j, t, m⟩ y n.1, fun x' o a => (hat_sh z H.L'.l0 (ok _ _ (cx _).ne') d (lt' d' H.le.1) (lt_of_mem_singleton_of_lt (by omega)) l
    (fun e : _ = _ => by have := cx (t.1, t.2); simp only at e; omega) m a n.1.1).symm.trans (congrArg f (n.2 x' o a))⟩⟩
omit z W hT ok d d' in
theorem ex_b (J : ℕ) : ∃ b, ∀ α, 2 ≤ (upwardIndexFamily g δ i a i' a' x J cp α).2 ∧ (upwardIndexFamily g δ i a i' a' x J cp α).2 < b + x + 1 :=
  let ⟨b, w⟩ := (Set.finite_range fun α => (upwardIndexFamily g δ i a i' a' x J cp α).2).bddAbove
  ⟨b, fun α => ⟨by rcases α with α | α; exacts [x2, x2.trans (cx _).le], Nat.lt_succ_of_le ((w ⟨α, rfl⟩).trans (Nat.le_add_right _ _))⟩⟩
include ci
omit W hT ok d d' x2 in
theorem membership_step_drop (w : ∀ α, (upwardIndexFamily g δ i a i' a' x J cp α).2 < b) : InClosedConvexHull (fun n => km v H.N (Sum.elim (fun _ => μ') fun _ => μ) (ra c (upwardIndexFamily g δ i a i' a' x J cp))
    (Sum.elim (fun _ => True) fun _ => True) (sh c (Set.Ioo x b) (sp b n) 1)) (k1 v H.N μ' i' a' x True) :=
  drop (ν := Sum.elim (fun _ => μ') fun _ => μ) (B := Sum.elim (fun _ => True) fun _ => True) (X := Set.Ioo x b) (p := upwardIndexFamily g δ i a i' a' x J cp) (i₁ := Sum.inl) (i₂ := Sum.inr)
    z.H z.I lr (H.pw z) (upwardPosition_injective ci fun t => (cx t).ne') w (fun _ a => a.2) (fun _ a => a.1.false) fun α => ⟨cx _, w (.inr α)⟩
variable (m₀ : ∀ x ≥ 2, k1 v H.N μ i a x True ∈ SourcePoints 𝒯 𝒟 ρ) (m₁ : k1 v H.N 1 i' a' x True ∈ SourcePoints 𝒯 𝒟 ρ) (U : ∀ ε > 0, ∃ J,
  dist ((hE v H.e (mU i a i' a' x J cp) D).av (cr H.e H.u H.M (wU v H.N 1 μ i a i' a' x J cp))) (cr H.e H.u H.M (wU v H.N μ' μ i a i' a' x J cp)) ≤ ε)
include m₀ m₁ U
theorem mem_step (m₂ : k1 v H.N μ' i' a' x True ∈ CarrierDomain v H.e H.u H.M) : k1 v H.N μ' i' a' x True ∈ SourcePoints 𝒯 𝒟 ρ := by
  have k := W.1.pre (.of (membership_set_isClosed_and_condition (𝒯 := 𝒯) z).1 (membership_set_isClosed_and_condition z).2)
  have cx' := fun t => (cx t).ne'
  have := near_mem (x := cr H.e H.u H.M (k1 v H.N μ' i' a' x True)) k.1 fun ε p => by
    obtain ⟨J, u⟩ := U ε p
    obtain ⟨b, w⟩ := ex_b (i := i) (a := a) (i' := i') (a' := a') (δ := δ) cx x2 J
    have s := cellSum_mem_cone (J := J) z (membership_second_set_condition z W) ci cx' m₁ fun t => m₀ _ (x2.trans (cx t).le)
    obtain ⟨a₁, a₂⟩ := average_mem_and_map_average (q := mU i a i' a' x J cp) z W (fun t => ok _ _ (cx' _)) d d' s.1.2
    have a₃ := a₂ ▸ P3 (.of (membership_set_isClosed_and_condition z).1 (membership_set_isClosed_and_condition z).2) s.2 (preservesSet_moves (b := 0) z hT ok d d' cx x2).1
    refine ((rl0 z H.L.l0).ch z (upwardPosition_injective ci cx') (cellSum_mem_cone z (rl0 z H.L.l0).see.cn ci cx' m₂ fun t => (m₀ _ (x2.trans (cx t).le)).1.1) boundedMultiplier_one (fun _ a => a.2)
      (membership_step_drop z ci cx fun α => (w α).2)).2 _ (cc_near k ⟨_, a₁, a₃⟩ ε) fun n => ?_
    have t := shear_unimodular_of_lt (c := c) (X := Set.Ioo x (b + x + 1)) (fun _ a => a.2) n
    have r := (W.2 _ a₁).2.1 _ t
    exact ⟨_, ⟨r.1, r.2 ▸ ps_T z hT (fun _ a => ⟨x2.trans a.1.le, a.2⟩) a₃⟩, ((transport_isometry t).dist_eq _ _).trans_le u⟩
  exact ⟨⟨m₂, this.1⟩, this.2⟩

end TranscendenceDegreeOne.E.Ca
