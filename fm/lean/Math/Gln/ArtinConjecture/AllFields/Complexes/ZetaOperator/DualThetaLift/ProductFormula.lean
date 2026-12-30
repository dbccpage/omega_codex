import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.BlockSchwartzFunctions
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FlagsOfPairs
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.DualThetaLift.BlockSchwartzKernel
open Matrix Ch ArtinAllFields.Cx Lc Topology Function
open Kron (IsTest IsDist sumVec actVx actRat pt aff)
open Kron.AffineCocycles hiding split pull Normal ad
attribute [-simp] coe_units_inv
variable {p n : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K} {S : Set (Pl K)}
  {b : Bool} {t τ s s' : Kron.Rat K (Fin n)}
variable [Fact p.Prime] [Algebra ℤ_[p] R] (κ : X.KroneckerData R) {χ : Kˣ →* R} {r : List (FlagBorelPoint n K (ShearedFramedSubspace n K))} {U : Set (MatrixRowPair n K)}

theorem img {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {U : Set Y} (h : IsTest .univ U) (e : Y ≃ₜ Z) : IsTest .univ (e '' U) :=
  h.image e (Set.mapsTo_univ _ _)

theorem kerAt_eq : kerAt κ t τ r U = κ.c _ (r.map (recenteredHomVertex t τ)) (ch X t τ '' U) := by simp only [ch_eq_un_stack_sub_shift]; rfl

theorem kerAt_τ (h : Allowed (r.map Prod.snd)) (u : IsTest .univ U) (s) : kerAt κ t τ r U = kerAt κ t s r U := by
  rw [kerAt_eq, kerAt_eq, ← (κ.cocycle _).sym _ (.inr ⟨sumRat (rows n) 0 (τ - s), rfl⟩) _ _ (allowed_map_recenteredHomVertex h) (img u _), List.map_map, Set.image_image]
  refine (one_mul _).trans (congrArg₂ _ (List.map_congr_left fun x _ => ?_) (Set.image_congr' fun y => (Kron.AffineCocycles.split (rows n)).injective ?_))
  · simp [recenteredHomVertex_eq, add_sumRat]
  · simp [ch_eq_sumVec, split_add, split_pt, shift, Kron.pt_sub]; abel

theorem kerAt_t (h : Allowed (r.map Prod.snd)) (u : IsTest .univ U) (e : AtEnd b (r.map Prod.snd)) {x} (m : x ∈ r)
    (k : ∀ x ∈ r, Dir b (x.2.2 - t) ∧ Dir b (x.2.1.τ - τ)) (D : Dir b (t - s)) : kerAt κ t τ r U = kerAt κ s τ r U := by
  let γ := homSpaceRep ((1 : GeneralLinearOver K n), AmalgamFibre.mat (t - s))
  have vx : (r.map (recenteredHomVertex t τ)).map (Prod.map (actVx γ) (actRat γ)) = r.map (recenteredHomVertex s τ) := List.map_map.trans <| List.map_congr_left fun x m => by
    simp only [Function.comp, recenteredHomVertex_eq, Prod.map, actVx, γ, D.fix (k x m).2, e _ (List.mem_map_of_mem m), D.fix_sub, ← map_mul, Prod.mk_mul_mk, one_mul,
      ← mul_assoc, D.mul (k x m).1, sub_add_sub_cancel']
  have det : γ.det = 1 := by simp [γ, RankOneMeasure.det_homSpaceRep, D.mat]
  rw [kerAt_eq, kerAt_eq, ← (κ.cocycle _).sym _ (.inl ⟨γ, rfl⟩) _ _ (allowed_map_recenteredHomVertex h) (img u _)]
  simp only [vx, det, map_one, one_mul]
  refine supp_congr (κ.cocycle _).1 (allowed_map_recenteredHomVertex h) (img (img u _) (Kron.actHomeo _ _)) (img u _) ((ch X s τ).surjective.forall.2 fun y hy => ?_)
  have z : idem (if b then X.Pᶜ else X.P) • (y.2 - shift X t τ y.1) = 0 := by
    rw [show y.2 - shift X t τ y.1 = y.2 - shift X s x.2.1.τ y.1 + pt X.P (x.2.1.τ - τ) - pt X.P (t - s) ᵥ* y.1 by
      simp only [shift, Kron.pt_sub, sub_vecMul]; abel, smul_sub, smul_add, (supp_big hy m).2 b e, (k x m).2.pt, ← smul_vecMul, D.pt]
    simp
  have : ch X s τ y = Kron.act X.P γ (ch X t τ y) := by
    rw [ch_eq_un_stack_sub_shift, ch_eq_un_stack_sub_shift, ← un_mvMat, Side.mvMat, D.stack z, map_one, inv_one, Units.val_one, Matrix.mul_one]
    congr 3; simp only [shift, Kron.pt_sub, sub_vecMul]; abel
  rw [(ch X s τ).injective.mem_set_image, this, (Kron.act_injective _ _).mem_set_image, (ch X t τ).injective.mem_set_image]

theorem bigKer_eq [NeZero n] {x : ShearedFramedSubspace n K} (h : Allowed (x :: r.map Prod.snd)) (u : IsTest .univ U) : bigKer κ r U = kerAt κ x.2 x.1.τ r U := by
  have a := h.anti (List.subset_cons_self ..)
  obtain - | ⟨y, r⟩ := r
  · exact (congrFun (κ.cocycle _).nil _).symm
  refine (kerAt_τ κ a u x.1.τ).trans ?_
  obtain k | ⟨b, e, k⟩ := allowed_cases h
  · rw [k x (by simp) y.2 (by simp)]
  exact (kerAt_t κ a u (fun x m => e x (.tail _ m)) (.head _) (fun z m => k _ (.tail _ (List.mem_map_of_mem m)) _ (.head _))
    (k x (by simp) y.2 (by simp)).1).symm

theorem homVertex_act (γ : GeneralLinearOver K n × GeneralLinearOver K n) (x : FibreVertex₂ K n × SubspaceFlagVertex K n) : homVertex (pairUp (γ.1 • x.1, γ.2 • x.2)) = actVx (homSpaceRep γ) (homVertex (pairUp x)) := by
  rw [ArtinAllFields.Cx.Tr.pairUp_act]; exact RankOneMeasure.homVertex_map ..

theorem ori_emb_eq_eps_det (γ : GeneralLinearOver K n × GeneralLinearOver K n) : X.orientationGenerator R (X.emb γ.1) (X.emb γ.2) = ((Units.coeHom R).comp ((eps p X.P R).comp princ)) (homSpaceRep γ).det := by
  simp [Side.orientationGenerator, RankOneMeasure.det_homSpaceRep, X.cls_emb]

theorem kerAt_move (h : Allowed (r.map Prod.snd)) (u : IsTest .univ U) (g : Grp n K) : X.orientationGenerator R (X.emb g.γ) (X.emb g.m.1) * (big n R X).wt g *
    kerAt κ (g.t + AmalgamFibre.onRat g.m t) (g.τ + AmalgamFibre.onRat (g.γ, g.m.2) τ) (r.map ((big n R X).move g)) ((big n R X).mv g '' U) = kerAt κ t τ r U := by
  rw [kerAt_eq, kerAt_eq]
  refine Eq.trans (congrArg₂ (· * ·) ?_ (congrArg₂ (κ.c _) ?_ ?_)) ((κ.cocycle _).sym _ (.inl ⟨homSpaceRep (g.γ, levi g.m), rfl⟩) _ _ (allowed_map_recenteredHomVertex h) (img u _))
  · dsimp only; rw [homSpaceRep_levi, det_sum, map_mul, ← ori_emb_eq_eps_det]; rfl
  · rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp, recenteredHomVertex_eq, Prod.map, actVx, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← map_mul, Prod.mk_mul_mk, ← mul_assoc, levi_mat, mul_assoc, ← map_mul, map_sub, ← add_sub_add_left_eq_sub (AmalgamFibre.onRat _ _) _ g.t]; rfl
    · rw [homSpaceRep_levi, map_sumSub, Dat.move, homVertex_act]; rfl
    · rw [homSpaceRep_levi, actRat_sum, Kron.actRat_zero, Kron.actRat_sub, ← add_sub_add_left_eq_sub (actRat _ _) _ g.τ]; rfl
  · rw [Set.image_image, Set.image_image]
    refine Set.image_congr' fun y => ?_
    simp only [ch_eq_sumVec, big_mv, shift_add, add_sub_add_left_eq_sub, ← act_shift, un_mvMat, homSpaceRep_levi, act_sum, Kron.act_sub, Grp.lin_apply]

theorem isCocycle_bigKer [NeZero n] : ((big n R X).site X).IsCocycle (deg K * n * (n + 1)) (bigKer κ) := by
  have c := κ.cocycle (Fin (n + 1) × Fin n)
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro (- | ⟨x, r⟩) a
    · exact .zero
    exact ((c.dist _ (allowed_map_recenteredHomVertex a)).image _ (Set.mapsTo_univ _ _)).congr fun _ _ => kerAt_eq κ
  · rintro (- | ⟨x, r⟩) U a u dj
    · rfl
    refine (kerAt_eq κ).trans (c.supp _ _ (allowed_map_recenteredHomVertex a) (img u _) (Set.disjoint_left.2 ?_))
    rintro _ ⟨y, m, rfl⟩ h
    have := supp_big h (.head _)
    exact Set.disjoint_left.1 dj m ⟨fun b e => ⟨_, .head _, this.2 b e⟩, this.1⟩
  · rintro _ ⟨g, rfl⟩ (- | ⟨x, r⟩) U a u
    · exact mul_zero _
    exact kerAt_move κ a u g
  · rintro (- | ⟨x, r⟩) l
    · rfl
    exact funext fun _ => congrFun (c.deg _ (by simpa [mul_comm, mul_left_comm, mul_assoc] using l)) _
  · rintro (- | ⟨x, r⟩) U a u
    · rfl
    refine Eq.trans ?_ (c.closed _ _ (allowed_map_recenteredHomVertex (t := x.2.2) (τ := x.2.1.τ) a) (img u (ch X x.2.2 x.2.1.τ)))
    rw [ArtinSoluble.Z.K.cob_map]
    exact ArtinSoluble.Z.K.cob_congr fun t l _ => (bigKer_eq κ (x := x.2) (Allowed.anti a (List.cons_subset.2 ⟨.head _, List.map_subset _ l⟩)) u).trans (kerAt_eq κ)

variable {r : List (FlagBorelPoint n K (FramedSubspacePoint n K))}

theorem allowed_map_rowVertex (h : (small n R X).allowed (r.map Prod.snd)) : (aff _ X.P χ).allowed (r.map rowVertex) := by
  simp only [aff, List.forall_mem_map]
  exact fun x m y k => along h (List.mem_map_of_mem (List.mem_map_of_mem m)) (List.mem_map_of_mem (List.mem_map_of_mem k))

theorem supp_row (ne : r ≠ []) {y : MatrixRowPair n K} (h : y.2 ∈ (aff _ X.P χ).supp (r.map rowVertex)) : y ∈ (small n R X).cell (r.map Prod.snd) := fun b e => by
  obtain ⟨x, m⟩ := List.exists_mem_of_ne_nil r ne
  exact ⟨_, List.mem_map_of_mem (List.mem_map_of_mem m), stable_end e (by simpa [shift, comp_def, rowVertex] using h _ (List.mem_map_of_mem m))⟩

theorem rowVertex_move (g x) : rowVertex ((small n R X).move g x) = (actVx (AmalgamFibre.onW g.1.m) (rowVertex x).1, g.1.t + actRat (AmalgamFibre.onW g.1.m) (rowVertex x).2) :=
  Prod.ext (Prod.ext (map_mul AmalgamFibre.onW g.1.m (_, _)) rfl) rfl

theorem mv_small (g y) : (small n R X).mv g y = (X.mvMat ((small n R X).q g) y.1, g.1.mv X y.2) := by simp [shift, AmalgamFibre.Aff.mv]

theorem isCocycle_rowCap : ((small n R X).sys X S).IsCocycle ((flat n R X).sys X S) (small n R X).q (·.1, ()) (deg K * n) (rowCap S κ) := by
  have c := κ.cocycle (Fin n)
  have o := isValidActionData_small (n := n) (R := R) (X := X)
  have sc {r h} (m : h ∈ ((small n R X).sys X S).sub r) := (Dat.isSch m).precomp (Homeomorph.prodAssoc _ _ _).isClosedEmbedding
  have sl {r h} (m : h ∈ ((small n R X).sys X S).sub r) (z : AdelicLatticeSpace p n S × Mat K n n) : IsSch .univ fun y => h (z.1, z.2, y) := isSchwartz_slice₃ (sc m) z
  have zero (r) {h} {z : AdelicLatticeSpace p n S × Mat K n n} (e : ∀ y, h (z.1, z.2, y) = 0) : rowCap S κ r h z = 0 :=
    ite_eq_right_iff.2 fun a => by simp only [e]; exact integ_zero (c.dist _ (allowed_map_rowVertex a)).empty
  refine ⟨⟨fun _ _ => rfl, fun r _ => ⟨fun f a g b => funext fun z => ?_, fun x f a => funext fun z => ?_⟩, fun g r _ h m => funext fun z => ?_,
    fun s r _ _ h m => ?_, fun s r le l h m k z hz => ?_⟩, fun s r le _ h m z hz => ?_⟩
  · simp only [rowCap, Pi.add_apply]; split_ifs with h
    exacts [integ_add (c.dist _ (allowed_map_rowVertex h)) (sl a z) (sl b z), (add_zero _).symm]
  · simp only [rowCap, Pi.smul_apply]; split_ifs with h
    exacts [integ_smul (c.dist _ (allowed_map_rowVertex h)) (sl a z) _, (smul_zero _).symm]
  · have al : (small n R X).allowed ((r.map ((small n R X).move g)).map Prod.snd) ↔ (small n R X).allowed (r.map Prod.snd) := by
      rw [Dat.map_snd]
      exact ⟨fun h => by simpa only [List.map_map, comp_def, ← o.act_mul, inv_mul_cancel, o.act_one] using o.allowed_act g⁻¹ _ h, o.allowed_act _ _⟩
    refine (if_ctx_congr al (fun a => ?_) fun _ => rfl).trans (one_mul _).symm
    let e := (Kron.actHomeo X.P (AmalgamFibre.onW g.1.m)).trans (.addLeft (pt X.P g.1.t))
    have ds := (c.dist _ (allowed_map_rowVertex (al.2 a))).image e (Set.mapsTo_univ _ .univ)
    refine Eq.trans ?_ (integ_congr (μ := fun U => (small n R X).wt g * κ.c _ ((r.map ((small n R X).move g)).map rowVertex) (e '' U)) (sl m _) fun U u _ => ?_)
    · rw [integ_mul_left ds.empty (sl m _), ← integ_smul ds (sl m _), ← integ_image e.surjective]
      refine congrArg _ (funext fun y => congrArg (_ * h ·) ?_)
      rw [Dat.mvPt, mv_small, map_inv]
      exact Prod.ext rfl (Prod.ext rfl (by simp [AmalgamFibre.Aff.mv, e, Kron.pt_neg, pt_onRat, Kron.act_add]))
    rw [← c.sym _ (.inl ⟨AmalgamFibre.onW g.1.m, rfl⟩) _ _ (allowed_map_rowVertex a) u]
    refine congrArg₂ _ rfl (Eq.trans ?_ (c.sym _ (.inr ⟨g.1.t, rfl⟩) _ _ (allowed_map_act (allowed_map_rowVertex a) _) (img u (Kron.actHomeo _ _))))
    simp only [List.map_map, comp_def, rowVertex_move, one_mul, Set.image_image]; rfl
  · by_cases a : (small n R X).allowed (r.map Prod.snd); swap
    · exact Dat.mem_sub.2 (.inl (funext fun _ => if_neg a))
    have : IsSch .univ (rowCap S κ r h) := by unfold rowCap; simp only [if_pos a]; exact isSchwartz_integ₂ (sc m) (c.dist _ (allowed_map_rowVertex a)).empty
    refine Dat.mem_sub.2 ((Dat.mem_sub.1 m).imp (fun e => funext fun _ => zero r fun _ => congrFun e _) fun k =>
      ⟨⟨by rw [List.map_map]; exact k.1.1, .inr trivial⟩, this.1, this.2, fun z ne => by_contra fun x => ne (zero r fun y => ?_)⟩)
    exact by_contra fun ne => x (k.2.sub ne)
  · have ne := List.ne_nil_of_length_eq_add_one l
    exact ite_eq_right_iff.2 fun a => integ_eq_zero (sl m z) fun U u sp => c.supp _ _ (allowed_map_rowVertex a) u (Set.disjoint_left.2 fun y i j => sp i
      (k (z.1, z.2, y) ⟨by have := hz.1; rwa [List.map_map] at this, o.mono (by simpa) (List.map_subset _ le) (supp_row ne j)⟩))
  change cob (rowCap S κ · h) r z = 0
  rw [ArtinSoluble.Z.K.cob_apply]
  obtain e | k := Dat.mem_sub.1 m
  · exact (ArtinSoluble.Z.K.cob_congr fun t _ _ => zero t fun _ => congrFun e _).trans ArtinSoluble.Z.K.cob_zero
  have a (t) (l : t ⊆ r) := o.anti (List.map_subset _ (List.Subset.trans l le)) (k.1.2.resolve_left (by have := hz.1; rwa [List.map_map] at this))
  refine (ArtinSoluble.Z.K.cob_congr fun t l _ => if_pos (a t l)).trans ?_
  rw [← integ_cob (fun t l => c.dist _ (allowed_map_rowVertex (a t l))) (sl m z)]
  exact integ_eq_zero (sl m z) fun U u _ => (ArtinSoluble.Z.K.cob_map _ (κ.c _ · U) r).symm.trans (c.closed _ _ (allowed_map_rowVertex (a r fun _ => id)) u)

def pv (x : FlagBorelPoint n K (FramedSubspacePoint n K)) : Kron.Vx K (Fin n × Fin n) × Kron.Vx K (Fin n) := ((homVertex (pairUp x.1), 0), rowVertex x)
def un₂ : MatrixRowPair n K ≃ₜ (Fin n × Fin n → Af K) × (Fin n → Af K) := un.prodCongr (.refl _)

theorem allowed_prod_map {V : Type} {r : List V} (f : V → Kron.LVx K (Fin n × Fin n)) {g} (h : (aff (Fin n) X.P χ).allowed (r.map g)) :
    ((aff _ X.P χ).prod (aff _ X.P χ)).allowed (r.map fun x => ((f x, 0), g x)) :=
  ⟨by simp only [aff, List.forall_mem_map]; simp [Kron.along], by rwa [List.map_map]⟩

theorem isCochain_comp_pv (e : χ = (Units.coeHom R).comp ((eps p X.P R).comp princ)) {h} (c : ((aff _ X.P χ).prod (aff _ X.P χ)).IsCochain h) :
    ((small n R X).site X).IsCochain fun r U => h (r.map pv) (un₂ '' U) := by
  have ts {U} (u : IsTest .univ U) : IsTest ((aff (Fin n × Fin n) X.P χ).prod (aff (Fin n) X.P χ)).dom U := u.of_sub fun _ _ => ⟨trivial, trivial⟩
  refine ⟨funext fun _ => congrFun c.nil _, fun r a => (c.dist _ (allowed_prod_map _ (allowed_map_rowVertex a))).image _ fun _ _ => ⟨trivial, trivial⟩, ?_, ?_⟩
  · rintro (- | ⟨x, r⟩) U a u dj
    · exact congrFun c.nil _
    refine c.supp _ _ (allowed_prod_map _ (allowed_map_rowVertex a)) (ts (img u _)) (Set.disjoint_left.2 ?_)
    rintro _ ⟨y, m, rfl⟩ ⟨i, j⟩
    rw [List.map_map] at j
    refine Set.disjoint_left.1 dj m ⟨supp_row (by simp) j, fun F => RankOneMeasure.stable_of X (y := un y.1) ?_⟩
    simpa [pv, comp_def, un₂] using i _ (.head _)
  rintro _ ⟨g, rfl⟩ r U a u
  let γ := homSpaceRep ((small n R X).q g)
  have u₁ := img u un₂
  have u₂ := img u₁ ((Kron.actHomeo X.P γ).prodCongr (.refl _))
  have u₃ := img u₂ (.prodCongr (.refl _) (Kron.actHomeo X.P (AmalgamFibre.onW g.1.m)))
  have h₁ := c.sym _ (.inl ⟨_, .inl ⟨γ, rfl⟩, rfl⟩) _ _ (allowed_prod_map (fun x => homVertex (pairUp x.1)) (allowed_map_rowVertex a)) (ts u₁)
  have h₂ := c.sym _ (.inr ⟨_, .inl ⟨AmalgamFibre.onW g.1.m, rfl⟩, rfl⟩) _ _ (allowed_prod_map (fun x => actVx γ (homVertex (pairUp x.1))) (allowed_map_rowVertex a)) (ts u₂)
  have a' := allowed_map_act (allowed_map_rowVertex (X := X) (χ := χ) a) (AmalgamFibre.onW g.1.m)
  rw [List.map_map] at a'
  have h₃ := c.sym _ (.inr ⟨_, .inr ⟨g.1.t, rfl⟩, rfl⟩) _ _ (allowed_prod_map (fun x => actVx γ (homVertex (pairUp x.1))) a') (ts u₃)
  unfold pv
  simp only [List.map_map, comp_def, Set.image_image, un₂, Homeomorph.coe_prodCongr, Prod.map, Kron.coe_actHomeo, Homeomorph.refl_apply, id,
    Kron.actRat_zero, one_mul, rowVertex_move, mv_small, un_mvMat] at h₁ h₂ h₃ ⊢
  rw [← h₁, ← h₂, ← h₃, ori_emb_eq_eps_det, mul_assoc, e]
  simp only [Dat.move, homVertex_act]; rfl

theorem bigKer_prod [NeZero n] : ∃ (u : ℤˣ) (b : _), ((small n R X).site X).IsCochain b ∧
    ∀ r : List (FlagBorelPoint n K (FramedSubspacePoint n K)), (small n R X).allowed (r.map Prod.snd) → ∀ F : MatrixRowPair n K → W, IsSch .univ F → integ (bigKer κ (r.map up)) F =
      (u : ℤ) • (integ (kernel κ n n ((r.take (dimX K n + 1)).map (pairUp ·.1))) fun y => integ (κ.c _ ((r.drop (dimX K n)).map rowVertex)) fun w => F (y, w)) +
        cob (fun t => integ (b t) F) r := by
  obtain ⟨u, h, c, e⟩ := κ.prod _ _ _ (rows n)
  replace c := isCochain_comp_pv rfl c
  refine ⟨u, _, c, fun r a F hF => ?_⟩
  have an {t} (l : t ⊆ r) := isValidActionData_small.anti (List.map_subset _ l) a
  have a' : Allowed ((r.map up).map Prod.snd) := by simpa [comp_def, up] using a
  have d₀ := (isCocycle_bigKer κ).dist _ a'
  have d₁ := (RankOneMeasure.kernel_cocycle X κ).dist ((r.take (dimX K n + 1)).map (pairUp ·.1)) trivial
  have d₂ := (κ.cocycle _).dist _ (allowed_map_rowVertex (an (r.drop_subset (dimX K n))))
  apply box_induction hF
  · intro f g hf hg i j
    simp only [fun y => integ_add d₂ (isSchwartz_slice₃ hf y) (isSchwartz_slice₃ hg y)]
    rw [integ_add d₀ hf hg, integ_add d₁ (isSchwartz_integ₂ hf d₂.empty) (isSchwartz_integ₂ hg d₂.empty), ArtinSoluble.Z.K.cob_congr fun t l _ => integ_add (c.dist t (an l)) hf hg,
      ArtinSoluble.Z.K.cob_add, i, j, smul_add, add_add_add_comm]
  intro U V w hU hV
  have inner (μ : Set (Fin n → Af K) → R) (e : μ ∅ = 0) : (fun y => integ μ fun z => (U ×ˢ V).indicator (fun _ => w) (y, z)) = U.indicator fun _ => μ V • w := by
    funext y; by_cases m : y ∈ U <;> simp [Set.indicator_apply, m, integ_zero e, integ_ite e]
  have big : bigKer κ (r.map up) (U ×ˢ V) = kerAt κ 0 0 (r.map up) (U ×ˢ V) := by
    cases r; exacts [(congrFun (κ.cocycle _).nil _).symm, kerAt_τ κ a' (hU.prod hV).univ 0]
  have bx : (un '' U) ×ˢ V = un₂ '' U ×ˢ V := by rw [un₂, Homeomorph.coe_prodCongr, Set.prodMap_image_prod]; simp
  have := e (r.map pv) _ V (allowed_prod_map _ (allowed_map_rowVertex a)) (img hU un) hV
  rw [bx, show Fintype.card (Fin n × Fin n) * deg K = dimX K n by simp [dimX]; ring, ArtinSoluble.Z.K.cob_map, ← List.map_take, ← List.map_drop, un.image_eq_preimage_symm] at this
  simp only [List.map_map] at this
  rw [inner _ d₂.empty, integ_ind d₀.empty, integ_ind d₁.empty, ArtinSoluble.Z.K.cob_congr fun t l _ => integ_ind (c.dist t (an l)).empty (U ×ˢ V) w, big, kerAt_eq]
  refine (congrArg (· • w) ((congrArg₂ (κ.c _) ?_ ?_).trans this)).trans ?_
  · exact List.map_map.trans (List.map_congr_left fun x _ => by simp [recenteredHomVertex, up, mat_zero, Prod.mk_one_one]; rfl)
  · rw [Set.image_image]; exact Set.image_congr' (by simp [ch_eq_sumVec, shift, un₂, Prod.map])
  · simp only [add_smul, mul_smul, Int.cast_smul_eq_zsmul, kernel, List.map_map]
    exact congrArg₂ _ rfl (ArtinSoluble.Z.K.map_cob (LinearMap.toSpanSingleton R W w) _ _)

end ArtinAllFields.Zeta.DualThetaLift.BlockSchwartzKernel
