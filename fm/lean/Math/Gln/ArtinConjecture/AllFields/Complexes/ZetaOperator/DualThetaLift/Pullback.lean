import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.AmalgamCorrespondence
import Gln.ArtinConjecture.AllFields.Chains.PullbackLatticeHomotopy
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FlagsOfPairs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamBasic
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.DualThetaLift
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
variable [NeZero n] (a : GA K n × GA K 1) (b : Bool)

theorem fib_ok_map_relabel {r : List (FibreVertex₂ K n × Fin (n + 1))} (h : ∀ x ∈ r, ∀ y ∈ r, x.2.1 ≤ y.2.1 + 1) (o : (fib K n (n + 1)).ok (r.map Prod.fst)) :
    (fib K n n).ok (r.map fun x => relabel x.2 x.1) := by
  intro j lo hi
  by_cases c : ∀ x ∈ r, j ≤ x.2
  · exact (o j lo (by omega)).imp fun F s => List.forall_mem_map.2 fun x m => ⟨(F, j), s _ (List.mem_map_of_mem m), Prod.ext rfl (if_pos (c x m))⟩
  push Not at c
  obtain ⟨y, k, l⟩ := c
  exact (o (j + 1) (by omega) (by omega)).imp fun F s => List.forall_mem_map.2 fun x m =>
    ⟨(F, j + 1), s _ (List.mem_map_of_mem m), Prod.ext rfl (if_neg (by have := h x m y k; omega))⟩

theorem relabel_bd {r : List (FibreVertex₂ K n × Fin (n + 1))} (o : (fib K n (n + 1)).bd (r.map Prod.fst)) : (fib K n n).bd (r.map fun x => relabel x.2 x.1) := 
  o.imp fun F => .imp (.imp_right fun s => List.forall_mem_map.2 fun _ m => ⟨(F, 0), s _ (List.mem_map_of_mem m), rfl⟩)
    (.imp_right fun s => List.forall_mem_map.2 fun x m => ⟨(F, n + 1), s _ (List.mem_map_of_mem m), Prod.ext rfl (if_neg x.2.2.not_ge)⟩)

theorem atEnd_toBig {r : List (FibreVertex₂ K n × AmalgamFibre.AmalgamVertex n K)} (o : (fib K n (n + 1)).ok (r.map Prod.fst)) (e : AmalgamFibre.AtEnd b (r.map Prod.snd)) :
    (fib K n n).bd ((r.map toBig).map (·.1.1)) ∨ AtEnd b ((r.map toBig).map Prod.snd) := by
  have pos := NeZero.pos n
  simp only [fib, Shares, AmalgamFibre.AtEnd, AtEnd, List.forall_mem_map] at o e ⊢
  cases b
  · replace e (x) (m : x ∈ r) : x.2.k.1 = 0 := congrArg Fin.val (e x m)
    obtain ⟨F, s⟩ := o 1 one_pos (by omega)
    refine (ne_or_eq F ⊥).imp (fun ne => ⟨F, .inl ⟨ne, fun x m => ⟨_, s x m, Prod.ext rfl (if_neg (by simp [e x m]))⟩⟩⟩) ?_
    rintro rfl x m
    refine Submodule.eq_top_iff'.2 fun l F k le z i => ?_
    rw [e x m] at le
    obtain h | h := x.1.chain.total k.1 (s x m)
    · rw [show z = 0 from h.1 i, dotProduct_zero]
    · exact absurd (h.2.trans le) (by simp)
  · replace e (x) (m : x ∈ r) : x.2.k.1 = n := congrArg Fin.val (e x m)
    obtain ⟨F, s⟩ := o n pos (by omega)
    refine (ne_or_eq F ⊤).imp (fun ne => ⟨F, .inr ⟨ne, fun x m => ⟨_, s x m, Prod.ext rfl (if_pos (e x m).ge)⟩⟩⟩) ?_
    rintro rfl x m
    have k : Module.finrank K (⊤ : CoordSubspace K n) = n := by simp
    exact (Submodule.eq_bot_iff _).2 fun l h => dotProduct_eq_zero _ fun z =>
      h (⊤, ⊤) ⟨by dsimp only; rw [k]; exact s x m, .inr (.inl rfl)⟩ (k.trans (e x m).symm).le z trivial

theorem AmalgamCorrespondence.toBig_move (γ : GeneralLinearOver K n) (g : AmalgamFibre.Aff n K) (x : FibreVertex₂ K n × AmalgamFibre.AmalgamVertex n K) :
    toBig (γ • x.1, x.2.move g) = (big n R X).move (Grp.ofMirror (γ, g)) (toBig x) := by
  refine Prod.ext (Prod.ext (show Vx.map _ _ (Vx.map _ _ _) = Vx.map _ _ (Vx.map _ _ _) by ext1 <;> simp [Set.image_image, Prod.map]; rfl) rfl)
    (Prod.ext (FramedSubspacePoint.ext rfl (Submodule.ext fun l => .trans ?_ (Kron.mem_map_gl (AmalgamFibre.onW (γ, g.m.2)) l (rowSub x)).symm) (by simp)) rfl)
  change (∀ F ∈ (pairUp ((γ, g.m.1).1 • x.1, (γ, g.m.1).2 • x.2.v)).fl, _) ↔ ∀ F ∈ _, _
  rw [Tr.pairUp_act]
  refine Set.forall_mem_image.trans (forall₂_congr fun F _ => imp_congr ?_ (Set.forall_mem_image.trans (forall₂_congr fun z _ => ?_)))
  · exact (Submodule.equivMapOfInjective g.m.1.val.mulVecLin (mulVec_injective_of_isUnit g.m.1.isUnit) F.2).finrank_eq ▸ Iff.rfl
  · rw [← map_inv, show (AmalgamFibre.onW (γ, g.m.2)⁻¹).val = (GeneralLinearGroup.det g.m.2⁻¹).val • γ.valᵀ from rfl, smul_mulVec, smul_dotProduct, mulVec_transpose,
      ← dotProduct_mulVec, smul_eq_mul, Units.mul_right_eq_zero]
    rfl

theorem AmalgamCorrespondence.mem_sub {a : GA K n × GA K 1} {Γ r x} : x ∈ (mirrorCorrespondence R X S a Γ).sub r ↔
    x = 0 ∨ ((fib K n (n + 1)).ok (r.map Prod.fst) ∧ AmalgamFibre.Ok X S a .univ (r.map Prod.snd)) ∧ IsSch ((big n R X).dom p S) x := by
  dsimp only [mirrorCorrespondence]
  split_ifs with k
  · exact ⟨fun m => .inr ⟨k, m⟩, fun m => m.elim (· ▸ zero_mem _) (·.2)⟩
  · simp only [k, false_and, or_false, Submodule.mem_bot]

theorem AmalgamCorrespondence.idem_le {T T' : Set (Pl K)} (l : T ⊆ T') {w w' : Fin n → Af K} (e : idem T' • w = idem T' • w') : idem T • w = idem T • w' := by
  have : idem T * idem T' = idem T := ArtinSoluble.Z.K.Ad.ev_ext fun v => by
    by_cases m : v ∈ T
    exacts [by simp [ArtinSoluble.Z.K.Ad.ev_idem, m, l m], by simp [ArtinSoluble.Z.K.Ad.ev_idem, m]]
  rw [← this, mul_smul, e, mul_smul]

theorem AmalgamCorrespondence.half_le (lev : IsLev p S) : (if b then S \ X.P else X.P) ⊆ S := by cases b; exacts [X.nonempty.2.1.trans lev.wild, Set.diff_subset]

variable (lev : IsLev p S) (Γ : Subgroup (AmalgamFibre.grp X S a))
include lev

theorem isMap_toBig : (mirrorCorrespondence R X S a Γ).IsMap ((big n R X).sys X S) (fun g => Grp.ofMirror (g.1, g.2.1.1)) toBig id := by
  have fst (r : List (FibreVertex₂ K n × AmalgamFibre.AmalgamVertex n K)) : (r.map toBig).map (·.1.1) = (r.map fun x => (x.1, x.2.k)).map fun x => relabel x.2 x.1 := by simp
  refine ⟨fun g => AmalgamCorrespondence.toBig_move (R := R) (X := X) g.1 g.2.1.1, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl,
    fun r _ x m => ?_, fun r _ x m v z ⟨nb, c⟩ => by_contra fun ne => ?_⟩
  · refine Dat.mem_sub.2 ((AmalgamCorrespondence.mem_sub.1 m).imp_right (.imp_left fun ⟨o, k⟩ => ?_))
    replace k (x) (m : x ∈ r) (y) (l : y ∈ r) := (k _ (List.mem_map_of_mem m)).2.2 _ (List.mem_map_of_mem l)
    refine ⟨fst r ▸ fib_ok_map_relabel (List.forall_mem_map.2 fun x m => List.forall_mem_map.2 fun y l => (k x m y l).1) (by rwa [List.map_map]), or_iff_not_imp_left.2 fun nb => ?_⟩
    simp only [big_allowed, Allowed, List.forall_mem_map]
    exact fun x m y l => (k x m y l).2.imp (.imp (⟨·, rfl⟩) fun e => (atEnd_toBig _ o e).resolve_left nb) (.imp (⟨·, rfl⟩) fun e => (atEnd_toBig _ o e).resolve_left nb)
  obtain ⟨⟨o, -⟩, s⟩ := (AmalgamCorrespondence.mem_sub.1 m).resolve_left fun e => ne (congrFun e z)
  have i : z.2.1 ∈ invOn n S := s.sub ne
  refine ne (v z ⟨fun h => nb (fst r ▸ relabel_bd (by rwa [List.map_map])), i, fun b e => ?_⟩)
  obtain ⟨_, m, h⟩ := c b ((atEnd_toBig b o e).resolve_left nb)
  rw [List.map_map] at m
  obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
  refine ⟨_, List.mem_map_of_mem m', ?_⟩
  rw [smul_sub, sub_eq_zero] at h ⊢
  rw [slope, ← smul_vecMul, AmalgamCorrespondence.idem_le (by cases b; exacts [le_rfl, fun _ h => h.2]) h,
    AmalgamCorrespondence.idem_le (w' := Kron.pt X.P x.2.t ᵥ* (onS S z.2.1).val) (AmalgamCorrespondence.half_le b lev) (by simp [shift, ← vecMul_smul, AmalgamCorrespondence.idem_smul_eq_idem_smul_onS lev i])]
  simp [smul_vecMul, -coe_units_inv]

theorem valid_mirrorCorrespondence : (mirrorCorrespondence R X S a Γ).Valid := by
  have o : (big n R X).Ok X := big_system_ok
  have w := o.valid (S := S)
  have v : (fib K n (n + 1)).Valid := Cut.valid_fib
  have fst (g r) : (List.map ((mirrorCorrespondence R X S a Γ).act g) r).map Prod.fst = (r.map Prod.fst).map (g.1 • ·) := by simp only [List.map_map]; rfl
  have snd (g r) : (List.map ((mirrorCorrespondence R X S a Γ).act g) r).map Prod.snd = (r.map Prod.snd).map (.move g.2.1.1) := by simp only [List.map_map]; rfl
  refine ⟨fun i => Prod.ext (one_smul _ _) (ParabolicAmalgam.move_one _), fun _ _ i => Prod.ext (mul_smul ..) (ParabolicAmalgam.move_mul _),
    fun g i e => Prod.ext (v.free _ _ (congrArg (·.1) e)) (Subtype.ext (Subtype.ext (ParabolicAmalgam.move_free (congrArg (·.2) e)))), fun _ => w.lin _, w.ρ_one,
    fun g h x => .trans (by rw [← map_mul]; rfl) (w.ρ_mul (Grp.ofMirror (g.1, g.2.1.1)) (Grp.ofMirror (h.1, h.2.1.1)) x),
    fun t s _ l x m => AmalgamCorrespondence.mem_sub.2 ((AmalgamCorrespondence.mem_sub.1 m).imp_right (.imp_left (.imp (v.admissibleAnti₂ (List.map_subset _ l)) (ParabolicAmalgam.admissible_mono (List.map_subset _ l))))),
    fun t s _ l x m z k => m z ⟨mt (v.bd_anti (List.map_subset _ l)) k.1, k.2.1, ParabolicAmalgam.supp_mono (List.map_subset _ l) k.2.2⟩,
    fun g r x m => AmalgamCorrespondence.mem_sub.2 ((AmalgamCorrespondence.mem_sub.1 m).imp (by rintro rfl; exact funext fun _ => mul_zero _) (.imp ?_ (o.isSch_ρ _))), fun g r x m z k => ?_⟩
  · rw [fst, snd]; exact .imp (v.admissibleAct _ _) (ParabolicAmalgam.ok_map_move_of_mem_grp g.2.1.2)
  rw [fst, snd] at k
  refine mul_eq_zero_of_right _ (m _ ⟨mt (v.bd_act _ _) k.1, (o.mvPt_dom _ z).2 k.2.1, fun b e => ?_⟩)
  have s := k.2.2
  rw [← ParabolicAmalgam.mv_inv (X := X) (g := g.2.1.1) (w := slope S z.2), ParabolicAmalgam.mv_mem_supp] at s
  refine (s b e).imp fun x => .imp_right (.trans ?_)
  rw [smul_sub, smul_sub, ← map_inv, ← AmalgamCorrespondence.idem_le (AmalgamCorrespondence.half_le b lev) (AmalgamCorrespondence.slope_mv (R := R) lev k.2.1 g.1⁻¹ _)]
  rfl

omit lev in
theorem AmalgamCorrespondence.isS {a : GA K n × GA K 1} {s φ} (m : φ ∈ (AmalgamFibre.uni (R := R) X S 1 a .univ).sub s) : ParabolicAmalgam.IsSchwartzOnS S φ :=
  (ParabolicAmalgam.mem_ite_bot.1 m).elim (· ▸ .zero) (ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.1 ·.2)

theorem AmalgamCorrespondence.piece (nil : IsNilpotent (p : R)) (b' s φ) (m : φ ∈ (AmalgamFibre.uni (R := R) X S 1 a .univ).sub s) (A A' r) (ne : r ≠ [])
    (o : (fib K n (n + 1)).ok (r.map Prod.fst)) (l : r.map Prod.snd ⊆ s) :
    let x := {z | s.map (mirrorLattices X S b · z) = A ∧ s.map (mirrorLattices X S b' · z) = A'}.indicator (quotientKernelSection X S a φ)
    x ∈ (mirrorCorrespondence R X S a Γ).sub r ∧ ((fib K n (n + 1)).bd (r.map Prod.fst) ∨ φ ∈ (AmalgamFibre.uni (R := R) X S 1 a .univ).null s → x ∈ (mirrorCorrespondence R X S a Γ).null r) :=
  ⟨AmalgamCorrespondence.mem_sub.2 ((ParabolicAmalgam.mem_ite_bot.1 m).imp (fun e => funext fun _ => Set.indicator_apply_eq_zero.2 fun _ => mul_eq_zero_of_right _ (congrFun e _))
    fun k => ⟨⟨o, ParabolicAmalgam.admissible_mono l k.1⟩, AmalgamCorrespondence.isSch_indicator_quotientKernelSection lev nil (AmalgamCorrespondence.isS m) b b' (by rintro rfl; simp [ne] at l) A A'⟩),
    fun h z k => Set.indicator_apply_eq_zero.2 fun _ => mul_eq_zero_of_right _ (h.resolve_left k.1 _ (ParabolicAmalgam.supp_mono l k.2.2))⟩

variable (nil : IsNilpotent (p : R))
include nil

theorem isPull_mirrorCorrespondence : (fib K n (n + 1)).IsPull X.latAct X.good ((AmalgamFibre.uni X S 1 a .univ).res Γ.subtype) (mirrorCorrespondence R X S a Γ)
    (fun g => (big n R X).mvPt X S (Grp.ofMirror (g.1, g.2.1.1))) (quotientKernelSection X S a) (mirrorLattices X S b) := by
  have o : (big n R X).Ok X := big_system_ok
  have P (s φ m A) := AmalgamCorrespondence.piece a b lev Γ nil b s φ m A A
  simp only [and_self] at P
  refine ⟨ParabolicAmalgam.uni_valid.res _ Subtype.val_injective, valid_mirrorCorrespondence a lev Γ, fun _ => rfl, o.mvPt_one, fun g h z => by rw [← o.mvPt_mul, ← map_mul]; rfl,
    fun g z => ⟨.smulOfUnit ((big n R X).wt (Grp.ofMirror (g.1, g.2.1.1))), fun x => ?_⟩,
    fun _ _ => ⟨fun _ _ _ _ => funext fun _ => mul_add .., fun _ _ _ => funext fun _ => mul_left_comm ..⟩, fun g j φ m => funext fun z => ?_,
    fun j φ _ z ne => ⟨?_, fun g => AmalgamCorrespondence.mirrorLattices_move b j g.1 g.2.1.1⟩, fun s _ φ m => AmalgamCorrespondence.mirrorLattices_fin lev (AmalgamCorrespondence.isS (X := X) (a := a) (s := s) m) b s,
    fun s φ m A r ne o l => (P s φ m A r ne o l).1, fun s φ m A r ne o l => (P s φ m A r ne o l).2⟩
  · simp only [mirrorCorrespondence, Dat.sys, ← o.mvPt_mul, inv_mul_cancel, o.mvPt_one]; rfl
  · refine (AmalgamCorrespondence.quotientKernelSection_move lev (AmalgamCorrespondence.isS (X := X) (a := a) (s := [j]) m) g.1 g.2.1).symm.trans ?_
    rw [← o.mvPt_mul, mul_inv_cancel, o.mvPt_one]; rfl
  · rw [AmalgamCorrespondence.mirrorLattices_eq lev (AmalgamCorrespondence.quotientKernelSection_ne ne).1]; exact ((AmalgamCorrespondence.rel_coset lev ..).smul _).good

omit nil in
theorem AmalgamCorrespondence.isMap_cov : (mirrorCorrespondence R X S a (AmalgamFibre.fibGrp X S a)).IsMap ((big n R X).cov X S) (fun g => ⟨Grp.ofMirror (g.1, g.2.1.1), g.2.2⟩) toBig id :=
  have h := isMap_toBig (R := R) a lev (AmalgamFibre.fibGrp X S a)
  ⟨h.act, h.lin, h.eqv, h.sub, h.null⟩

theorem AmalgamCorrespondence.amalgamPullback_eq : amalgamPullback R X S a b = (mirrorCorrespondence R X S a (AmalgamFibre.fibGrp X S a)).map _ toBig id ∘ₗ
    Sys.desc _ fun s φ => (fib K n (n + 1)).pull (dimX K n) (X.fund n (n + 1)) (mirrorLattices X S b) (Sys.of _) s (quotientKernelSection X S a φ) :=
  ((isPull_mirrorCorrespondence a b lev _ nil).isCo (X.isFund n (n + 1)).1 ((AmalgamCorrespondence.isMap_cov a lev).isCo (Sys.isCo_of _))).2

theorem isCo_pullCo : (AmalgamFibre.cover (R := R) X S 1 a .univ).IsCo (pullCo R X S a b) := 
  (isPull_mirrorCorrespondence a b lev _ nil).isCo_pull (X.isFund n (n + 1)).1 ((AmalgamCorrespondence.isMap_cov a lev).isCo (Sys.isCo_of _))

theorem isHom_amalgamPullback : IsHom (dimX K n) (amalgamPullback R X S a b) := by
  have f := (AmalgamCorrespondence.isMap_cov (R := R) (X := X) a lev).isHom (valid_mirrorCorrespondence a lev _) big_system_ok.valid_cov
  have g := (isPull_mirrorCorrespondence a b lev (AmalgamFibre.fibGrp X S a) nil).isHom (X.isFund n (n + 1)).1
  rw [AmalgamCorrespondence.amalgamPullback_eq a b lev nil]
  exact ⟨fun k x m => by have := f.deg (g.deg m); rwa [add_zero] at this, fun x => by simp only [LinearMap.comp_apply, f.comm, g.comm]⟩

theorem amalgamPullback_deck (g : AmalgamFibre.grp X S a) (x) : amalgamPullback R X S a b (Sys.deck _ _ g x) = Sys.deck _ _ (Grp.ofMirror (1, g.1)) (amalgamPullback R X S a b x) := by
  refine Sys.Ch.ind (fun s φ m => ?_) (fun x y a b => by simp only [map_add, a, b]) x
  have P := isPull_mirrorCorrespondence (X := X) a b lev ⊤ nil
  have F := (X.isFund n (n + 1)).1
  have C := isCo_pullCo (X := X) a b lev nil
  rw [ParabolicAmalgam.cover_deck, amalgamPullback, C.desc_of m, C.desc_of (s := s.map (.move g.1)) (ParabolicAmalgam.uni_valid.sub_act g s φ m)]
  refine (P.pull_act F (s := s) (b := φ) m ⟨g, trivial⟩).trans (.trans ?_ (P.map_pull F (s := s) (b := φ) m _ fun _ => Sys.of_zero).symm)
  have k := ((big_system_ok (n := n) (R := R) (X := X)).valid (S := S)).deck_of (big n R X).ker.subtype (by rw [Subgroup.range_subtype]; exact MonoidHom.normal_ker _)
  simp only [k, List.map_map, Function.comp_def, (isMap_toBig (R := R) (X := X) a lev ⊤).act]
  rfl

theorem amalgamPullback_mem_above {V x} (h : x ∈ Sys.chainsOnVertices _ {x : AmalgamFibre.AmalgamVertex n K | x.v ∈ V}) : amalgamPullback R X S a b x ∈ (big n R X).above X S V := by
  refine (Submodule.span_le (p := .comap (amalgamPullback R X S a b) ((big n R X).above X S V))).2 ?_ h
  rintro _ ⟨s, φ, l, rfl⟩
  by_cases m : φ ∈ (AmalgamFibre.cover (R := R) X S 1 a .univ).sub s
  swap
  · rw [Sys.of_eq_zero (.inr (.inl m))]; exact zero_mem _
  rw [SetLike.mem_coe, Submodule.mem_comap, amalgamPullback, (isCo_pullCo a b lev nil).desc_of m]
  exact (isPull_mirrorCorrespondence a b lev _ nil).pull_mem (X.isFund n (n + 1)).1 m (fun _ => Sys.of_zero) fun r _ _ k _ _ =>
    Submodule.subset_span ⟨_, _, List.forall_mem_map.2 fun i m => l _ (k (List.mem_map_of_mem m)), rfl⟩

theorem amalgamPullback_homotopic : Htpy R (dimX K n) (amalgamPullback R X S a true) (amalgamPullback R X S a false) := by
  have f := (AmalgamCorrespondence.isMap_cov (R := R) (X := X) a lev).isHom (valid_mirrorCorrespondence a lev _) big_system_ok.valid_cov
  have fin (j φ) (m : φ ∈ (AmalgamFibre.uni (R := R) X S 1 a .univ).sub [j]) (A) : (mirrorLattices X S false j '' {z | quotientKernelSection X S a φ z ≠ 0 ∧ mirrorLattices X S true j z = A}).Finite := by
    have := bdd_finite (ℓ := mirrorLattices X S false j) (AmalgamCorrespondence.quotientKernelSection_bdd (X := X) (a := a) lev (AmalgamCorrespondence.isS m) true j A) fun z h => AmalgamCorrespondence.mirrorLattices_eventually (z := z) lev h false j
    rwa [Set.support_indicator, Set.inter_comm] at this
  have g := ((isPull_mirrorCorrespondence a true lev (AmalgamFibre.fibGrp X S a) nil).htpy (isPull_mirrorCorrespondence a false lev (AmalgamFibre.fibGrp X S a) nil) (X.isFund n (n + 1)).1 fin
    (AmalgamCorrespondence.piece a true lev (AmalgamFibre.fibGrp X S a) nil false)).left f
  rw [add_zero] at g
  rw [AmalgamCorrespondence.amalgamPullback_eq a true lev nil, AmalgamCorrespondence.amalgamPullback_eq a false lev nil, LinearMap.coe_comp, LinearMap.coe_comp]
  exact g

end ArtinAllFields.Zeta.DualThetaLift
