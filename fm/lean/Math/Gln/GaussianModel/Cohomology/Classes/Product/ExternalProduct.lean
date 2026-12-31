import Gln.GaussianModel.Cohomology.Classes.Product.NaiveProduct
import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.PullbackPushforward
import Gln.GaussianModel.Cohomology.Motive.ProductMaps

noncomputable section
namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety Rep Filter Function CategoryTheory

variable {k : Type} [Field k] {W X Y Z : Variety k} [W.Projective] [X.Projective] [Y.Projective] [Z.Projective] {R S T N N' M : Type}
  [Ring R] [Algebra k R] [Norm R] [Neumann R] [Ring S] [Algebra k S] [Norm S] [Neumann S] [Ring T] [Algebra k T] [Norm T] [Neumann T]
  [Ring N] [Algebra k N] [Norm N] [Neumann N] [Ring N'] [Algebra k N'] [Norm N'] [Neumann N'] [Ring M] [Algebra k M] [Norm M] [Neumann M]
  (P : Pairing k R S N) {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

def IsOperator (f : ClassSpace X R → B) : Prop := ∃ A : ClassSpace X R →L[ℝ] B, A = f

theorem IsOperator.id : IsOperator fun x : ClassSpace X R => x := ⟨.id .., rfl⟩

theorem IsOperator.comp {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] (A : B →L[ℝ] C) {f : ClassSpace X R → B} (h : IsOperator f) :
    IsOperator fun x => A (f x) := by obtain ⟨f, rfl⟩ := h; exact ⟨A.comp f, rfl⟩

theorem IsOperator.box {f : ClassSpace W T → ClassSpace X R} (y : ClassSpace Y S) (h : IsOperator f) : IsOperator fun x => box P (f x) y := h.comp ((ClassSpace.box P).flip y)

macro "is_operator" : tactic => `(tactic| (intros; repeat with_reducible first | exact IsOperator.id | apply IsOperator.box | apply IsOperator.comp))

theorem eq_of_sheaves {f g : ClassSpace X R → B} (d : ℕ) (H : ∀ E : X.Rep R, E.Syzygy d → f E.cl = g E.cl) (a : IsOperator f := by is_operator)
    (b : IsOperator g := by is_operator) : ∀ x, f x = g x := by
  obtain ⟨f, rfl⟩ := a; obtain ⟨g, rfl⟩ := b; exact DFunLike.congr_fun (ext_syzygy d H)

theorem eq_of_pairs {f g : ClassSpace X R → ClassSpace Y S → B} (p : X.G) (q : Y.G)
    (H : ∀ (E : X.Rep R) (F : Y.Rep S), E.RegularFrom X.pol p → F.RegularFrom Y.pol q → E.IsSheaf → F.IsSheaf → f E.cl F.cl = g E.cl F.cl)
    (a : ∀ x, IsOperator fun y => f x y := by is_operator) (b : ∀ x, IsOperator fun y => g x y := by is_operator)
    (c : ∀ y, IsOperator fun x => f x y := by is_operator) (d : ∀ y, IsOperator fun x => g x y := by is_operator) : ∀ x y, f x y = g x y := by
  have key {X : Variety k} [X.Projective] {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] {f g : ClassSpace X R → B} (a : IsOperator f) (b : IsOperator g)
      (p) (H : ∀ E : X.Rep R, E.RegularFrom X.pol p → E.IsSheaf → f E.cl = g E.cl) (x) : f x = g x := by
    obtain ⟨f, rfl⟩ := a; obtain ⟨g, rfl⟩ := b; exact DFunLike.congr_fun (ext_regular (.inr X.ample_pol) p 0 fun E s r => H E r s) x
  exact fun x y => key (c y) (d y) p (fun E r s => key (a _) (b _) q (fun F r' s' => H E F r r' s s') y) x

theorem twist_box (g : X.G) (h : Y.G) : ∀ (x : ClassSpace X R) (y : ClassSpace Y S), twist (X := X.prod Y) (g, h) (box P x y) = box P (twist g x) (twist h y) :=
  eq_of_pairs 0 0 fun E F _ _ s t => by rw [box_cl P s t, twist_cl, twist_cl, twist_cl, box_cl P (s.twist g) (t.twist h), (P.like_box_twist E F g h).cl]

@[simp] theorem chi_box : ∀ (x : ClassSpace X R) (y : ClassSpace Y S), chi (box P x y) = chi x * chi y := by
  refine eq_of_pairs 0 0 (fun E F r r' s t => ?_) (b := fun x => ⟨chi x • chi, rfl⟩) (d := fun y => ⟨chi.smulRight (chi y), rfl⟩)
  rw [box_cl P s t, chi_cl (isSheaf_box P s t), chi_cl s, chi_cl t, r.fine.chi, r'.fine.chi]
  exact (P.regularFrom_box X.polarises_pol X.generated_pol Y.polarises_pol Y.generated_pol r r').fine.chi.trans
    (P.dimH_box X.polarises_pol X.generated_pol Y.polarises_pol Y.generated_pol r r')

theorem map_box (φ : N →ₐ[k] M) : ∀ (x : ClassSpace X R) (y : ClassSpace Y S), map φ (box P x y) = box (P.map φ) x y := eq_of_pairs 0 0 fun E F _ _ s t => by
  obtain ⟨_, B⟩ := P.exists_boxes E F
  rw [box_cl P s t, map_cl φ (isSheaf_box P s t), (B.map (Q := P.map φ) (isMap _ φ) (fun _ => rfl) fun _ => rfl).cl s t]

theorem box_map (φ : T →ₐ[k] R) (ψ : M →ₐ[k] S) : ∀ (x : ClassSpace X T) (y : ClassSpace Y M), box P (map φ x) (map ψ y) = box (P.comap φ ψ) x y :=
  eq_of_pairs 0 0 fun E F _ _ s t => by
    obtain ⟨_, B⟩ := P.exists_boxes (E.map φ) (F.map ψ)
    rw [map_cl φ s, map_cl ψ t, box_cl P (s.map φ) (t.map ψ), (B.comap (isMap ..) (isMap ..)).cl s t]

theorem change_box {K R' S' N' : Type} [Field K] [Ring R'] [Algebra K R'] [Norm R'] [Neumann R'] [Ring S'] [Algebra K S'] [Norm S'] [Neumann S']
    [Ring N'] [Algebra K N'] [Norm N'] [Neumann N'] (P' : Pairing K R' S' N') {X' Y' : Variety K} [X'.Projective] [Y'.Projective] {f : Map X' X} {g : Map Y' Y}
    {p : Map (X'.prod Y') (X.prod Y)} {φ : R →+* R'} {ψ : S →+* S'} {χ : N →+* N'} (hf : f.Changes φ) (hg : g.Changes ψ) (hp : p.Changes χ)
    (e : (X.fst Y).comp p = f.comp (X'.fst Y')) (e' : (X.snd Y).comp p = g.comp (X'.snd Y')) (l : ∀ r, χ (P.left r) = P'.left (φ r))
    (r : ∀ s, χ (P.right s) = P'.right (ψ s)) : ∀ (x : ClassSpace X R) (y : ClassSpace Y S), change p χ (box P x y) = box P' (change f φ x) (change g ψ y) := by
  refine eq_of_pairs 0 0 (fun E F _ _ s t => ?_) (d := fun y => (IsOperator.id.comp (change f φ)).comp ((box P').flip (change g ψ y)))
  obtain ⟨E', u, hu⟩ := exists_change hf E
  obtain ⟨F', v, hv⟩ := exists_change hg F
  obtain ⟨b, B⟩ := P.exists_boxes E F
  obtain ⟨b', B'⟩ := P'.exists_boxes E' F'
  have T : IsTensor (χ.comp (P.left : R →+* N)) (χ.comp (P.right : S →+* N)) fun m n => b' (u m) (v n) := by
    rw [show χ.comp (P.left : R →+* N) = .comp P'.left φ from RingHom.ext l, show χ.comp (P.right : S →+* N) = .comp P'.right ψ from RingHom.ext r]
    exact B'.tensor.comap hu.induces.induced hv.induces.induced P'.commute
  obtain ⟨w, hw, smul, mem⟩ := B.exists_over p χ _ T.1 (fun _ _ _ => by rw [hu.smul, e]; exact B'.left ..) (fun _ _ _ => by rw [hv.smul, e']; exact B'.right ..)
    fun {d d' _ _} a c => Mod.mem_of_eq _ (B'.mem (hu.mem a) (hv.mem c)) <| (Prod.fst_add_snd _).symm.trans <|
      (congrArg₂ (· + ·) congr(($e).deg d) congr(($e').deg d')).symm.trans <| (p.deg.map_add ..).symm.trans (congrArg p.deg (Prod.fst_add_snd (d, d')))
  rw [box_cl P s t, hu.cl s, hv.cl t, box_cl P' (hu.isSheaf s) (hv.isSheaf t)]
  exact IsChange.cl (u := w) ⟨hp, smul, mem _ _, w.map_add, w.map_smulₛₗ, B.tensor.isInduced T (fun _ => rfl) (fun _ => rfl) w hw⟩ (isSheaf_box P s t)

theorem box_ord {V : X.Mod} {V' : Y.Mod} (c : X.Coherent V) (c' : Y.Coherent V') : box P (ord R V) (ord S V') = ord N (V.box V') :=
  (box_cl P (isSheaf_times R c) (isSheaf_times S c')).trans <| Like.cl <| (P.product_congr (Line.like_pull_times ..) (Line.like_pull_times ..)).trans <|
    (P.like_product_times ..).trans <| ((Pairing.like_times_tensor ..).symm.map _).trans (like_map_times _ _ (.self _))

theorem pull_cl_of_bijective {f : Map Y X} [f.Linear] (f' : Map X Y) (e : f.comp f' = .id X) (e' : f'.comp f = .id Y) {E : X.Rep R} {F : Y.Rep R}
    (s : E.IsSheaf) (g : E →ₗ[R] F) (b : Bijective g) (smul : ∀ a z, g (a • z) = f.ring a • g z) (mem : ∀ d, ∀ z ∈ E.deg d, g z ∈ F.deg (f.deg d)) :
    pull f E.cl = F.cl := by
  have i : Bijective f.ring := bijective_iff_has_inverse.2 ⟨f'.ring, fun a => congr(($e).ring a), fun a => congr(($e').ring a)⟩
  have := Map.FiniteTor.of_bijective i
  have onto : Surjective (f.toPull E) := fun z => by
    induction z using Map.Pull.induction with
    | of m => exact ⟨m, rfl⟩
    | add _ _ a b => obtain ⟨m, rfl⟩ := a; obtain ⟨n, rfl⟩ := b; exact ⟨m + n, map_add ..⟩
    | smul c _ a => obtain ⟨m, rfl⟩ := a; obtain ⟨c, rfl⟩ := i.2 c; exact ⟨c • m, LinearMap.map_smulₛₗ ..⟩
  obtain ⟨w, hw⟩ : ∃ w : f.pull E.toMod ⟶ F.toMod, ∀ m, w (f.toPull E m) = g m := ⟨f.pullDesc _ _ ⟨g.toAddHom, smul⟩ mem, f.descLin_toPull _⟩
  refine (pull_cl f s (Map.FlatOn.acyclic (fun _ _ _ h => .of_injective (f.pullLin_injective (.of_bijective i) h)) _)).trans (Like.cl ?_)
  exact like_of_bijective ⟨w, fun r => onto.forall.2 fun m => (hw (r • m)).trans ((g.map_smul r m).trans (congrArg (r • ·) (hw m).symm))⟩
    ⟨.of_comp_right (funext hw ▸ b.1 : Function.Injective fun m => w (f.toPull E m)) onto, fun z => let ⟨m, e⟩ := b.2 z; ⟨_, (hw m).trans e⟩⟩

theorem box_comm : ∀ (x : ClassSpace X R) (y : ClassSpace Y S), pull ((Y.snd X).pair (Y.fst X)) (box P x y) = box P.symm y x := eq_of_pairs 0 0 fun E F _ _ s t => by
  obtain ⟨b, B⟩ := P.exists_boxes E F
  obtain ⟨c, C⟩ := P.symm.exists_boxes F E
  obtain ⟨g, e, smul, mem⟩ := B.exists_over ((Y.snd X).pair (Y.fst X)) (.id N) _ C.tensor.symm.1 (fun _ _ _ => by rw [Map.fst_pair, C.right])
    (fun _ _ _ => by rw [Map.snd_pair, C.left]) fun {d e _ _} a c => Mod.mem_of_eq _ (C.mem c a) (Prod.ext (zero_add e).symm (add_zero d).symm)
  rw [box_cl P s t, box_cl P.symm t s]
  exact pull_cl_of_bijective ((X.snd Y).pair (X.fst Y)) (by simp) (by simp) (isSheaf_box P s t) g (B.tensor.bijective C.tensor.symm g e) smul mem

theorem box_assoc (Q : Pairing k N T M) (P' : Pairing k S T N') (Q' : Pairing k R N' M) (a : Q.left.comp P.left = Q'.left)
    (b : Q.left.comp P.right = Q'.right.comp P'.left) (c : Q.right = Q'.right.comp P'.right) (x : ClassSpace X R) (y : ClassSpace Y S) (z : ClassSpace Z T) :
    box Q (box P x y) z = pull (((X.fst Y).comp ((X.prod Y).fst Z)).pair ((X.snd Y).prodMap (.id Z))) (box Q' x (box P' y z)) := by
  revert z; refine eq_of_sheaves 0 fun G (u : G.IsSheaf) => ?_
  revert x y; refine eq_of_pairs 0 0 fun E F _ _ s t => ?_
  rw [box_cl P s t, box_cl P' t u, box_cl Q (isSheaf_box P s t) u, box_cl Q' s (isSheaf_box P' t u)]
  replace a (r) : Q.left (P.left r) = Q'.left r := congr($a r)
  replace b (r) : Q.left (P.right r) = Q'.right (P'.left r) := congr($b r)
  replace c (r) : Q.right r = Q'.right (P'.right r) := congr($c r)
  obtain ⟨p, A⟩ := P.exists_boxes E F
  obtain ⟨q, B⟩ := Q.exists_boxes (P.box E F) G
  obtain ⟨p', A'⟩ := P'.exists_boxes F G
  obtain ⟨q', B'⟩ := Q'.exists_boxes E (P'.box F G)
  obtain ⟨g, e⟩ := A'.tensor.exists_triple B'.tensor.symm Q'.symm.commute (fun n l m => q (p m n) l)
    (fun _ => ⟨by simp [A.1.1.2, B.1.1.1], by simp [B.1.1.2], by simp [A.1.1.4, B.1.1.3, b], by simp [B.1.1.4, c]⟩)
    (by simp [A.1.1.1, B.1.1.1]) (by simp [A.1.1.3, B.1.1.3, a])
  obtain ⟨g', e'⟩ := A.tensor.exists_triple B.tensor Q.commute (fun m n l => q' m (p' n l))
    (fun _ => ⟨by simp [B'.1.1.1], by simp [A'.1.1.1, B'.1.1.2], by simp [B'.1.1.3, a], by simp [A'.1.1.3, B'.1.1.4, b]⟩)
    (by simp [A'.1.1.2, B'.1.1.2]) (by simp [A'.1.1.4, B'.1.1.4, c])
  set f₁ := (X.fst Y).comp ((X.prod Y).fst Z)
  let f₂ := (X.snd Y).prodMap (.id Z)
  let row (m : E) : P'.box F G →ₛₗ[(Q'.right : N' →+* M)] Q.box (P.box E F) G := ⟨⟨fun z => g (q' m z), by simp [B'.1.1.2]⟩, by simp [B'.1.1.4]⟩
  have hr (m n l) : row m (p' n l) = q (p m n) l := e n l m
  refine (pull_cl_of_bijective (((Map.id X).prodMap (Y.fst Z)).pair ((Y.snd Z).comp (X.snd _))) (by simp [f₁]) (by simp [f₁])
    (isSheaf_box Q' s (isSheaf_box P' t u)) g (bijective_iff_has_inverse.2 ⟨g', ?_, ?_⟩) (B'.map_smul _ g (fun a m z => ?_) fun a m z => ?_)
    fun _ _ => B'.map_mem _ g fun d _ m hm _ hz => ?_).symm
  · exact A'.tensor.ext_triple B'.tensor.symm (f := g' ∘ₗ g) (g := .id) (by simp [e, e'])
  · exact A.tensor.ext_triple B.tensor (f := g ∘ₗ g') (g := .id) (by simp [e, e'])
  · refine .trans ?_ (congrArg (fun f => f.ring a • _) (f₁.fst_pair f₂)).symm
    refine A'.tensor.induction z (fun n l => by rw [e, e, A.left, B.left]; rfl) (by simp +contextual [B'.1.1.2]) fun r z h => ?_
    rw [B'.1.1.4, B'.1.1.4, g.map_smul, g.map_smul, h]; exact smul_comm ..
  · refine (A'.map_smul f₂.ring (row m) (fun a n l => ?_) (fun a n l => ?_) a z).trans (congrArg (fun f => f.ring a • _) (f₁.snd_pair f₂)).symm
    · rw [hr, hr, A.right, B.left]; exact (congrArg (fun f => f.ring a • q (p m n) l) (show (Y.fst Z).comp f₂ = _ from Map.fst_pair ..)).symm
    · rw [hr, hr, B.right]; exact (congrArg (fun f => f.ring a • q (p m n) l) (show (Y.snd Z).comp f₂ = _ from Map.snd_pair ..)).symm
  · refine A'.map_mem (fun e => f₁.deg d + f₂.deg e) (row m) (fun e e' n hn l hl => hr m n l ▸ Mod.mem_of_eq _ (B.mem (A.mem hm hn) hl) ?_) hz
    exact (by simp : (((d, e), e') : (X.G × Y.G) × Z.G) = ((d, 0), 0) + (((0, e), 0) + (0, e')))

theorem eventually_pull_box_cl (f : Map W X) (g : Map W Y) [f.Linear] [g.Linear] [t : (f.pair g).FiniteTor] (h : g.FlatOn .univ) :
    ∀ᶠ d in atTop, ∀ (R S N : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] [Ring S] [Algebra k S] [Norm S] [Neumann S]
      [Ring N] [Algebra k N] [Norm N] [Neumann N] (P : Pairing k R S N) (E : X.Rep R) (F : Y.Rep S), E.Syzygy d → F.IsSheaf →
        (P.product (E.pull f) (F.pull g)).IsSheaf ∧ pull (f.pair g) (box P E.cl F.cl) = (P.product (E.pull f) (F.pull g)).cl := by
  obtain ⟨n, z⟩ := t.out
  filter_upwards [eventually_ge_atTop n] with d le R S N _ _ _ _ _ _ _ _ _ _ _ _ P E F s t
  have a : (f.pair g).Acyclic .univ (P.box E F).toMod := fun i => Set.univ_disjoint.2 (P.null_tor_box F (by rwa [Map.snd_pair]) s fun _ => z _ _ (by omega)).supp_eq
  have b := isSheaf_box P s.isSheaf t
  exact ⟨(P.like_pull_box ..).isSheaf (b.pull _ a), by rw [box_cl P s.isSheaf t, pull_cl _ b a, (P.like_pull_box ..).cl]⟩

theorem pull_box_left (f : Map W X) [f.Linear] [f.FiniteTor] (x : ClassSpace X R) (y : ClassSpace Y S) : pull (f.prodMap (.id Y)) (box P x y) = box P (pull f x) y := by
  obtain ⟨d, a, b⟩ := ((eventually_pull_box_cl (f.comp (W.fst Y)) ((Map.id Y).comp (W.snd Y)) Pairing.flat_second).and (eventually_syzygy f 0)).exists
  revert x; refine eq_of_sheaves d fun E s => ?_
  revert y; refine eq_of_sheaves 0 fun F t => ?_
  rw [(a R S N P E F s t).2, pull_cl f s.isSheaf (b R E s).1, box_cl P (b R E s).2 t]
  exact (P.product_congr (Pairing.like_pull_twice E f _ rfl) (.refl _)).cl

theorem pull_box (f : Map W X) (g : Map Z Y) [f.Linear] [g.Linear] [f.FiniteTor] [g.FiniteTor] (x : ClassSpace X R) (y : ClassSpace Y S) :
    pull (f.prodMap g) (box P x y) = box P (pull f x) (pull g y) := by
  have (X Y : Variety k) : ((Y.snd X).pair (Y.fst X)).FiniteTor := .of_inverse (e := (X.snd Y).pair (X.fst Y)) (by simp) (by simp)
  refine .trans ?_ (box_comm P.symm ..)
  rw [← pull_box_left, ← box_comm P (pull f x), ← pull_box_left, pull_pull, pull_pull, pull_pull]
  congr 2; simp [Map.prodMap]

theorem box_one : ∀ x : ClassSpace X R, box P x (1 : ClassSpace Y S) = pull (X.fst Y) (map P.left x) := by
  obtain ⟨d, h⟩ := (eventually_syzygy (X.fst Y) 0).exists
  refine eq_of_sheaves d fun E s => (box_cl P s.isSheaf (isSheaf_times S (M := Y.O) .of_finite)).trans ?_
  rw [← map_pull, pull_cl _ s.isSheaf (h R E s).1, map_cl _ (h R E s).2]
  refine Like.cl <| (P.product_congr (.refl _) (Line.like_pull_times ..)).trans <| (P.like_product_times ..).trans (Like.map ?_ _)
  generalize E.pull (X.fst Y) = G
  exact (like_of_isoOn (Rep.tensorMap (𝟙 G) (X.snd Y).pullStructureSheafIso.hom) ((IsoOn.of_bijective (Mod.equiv (X.snd Y).pullStructureSheafIso).bijective).lTensor (Q := G))).trans <|
    like_of_bijective ⟨G.tensorRid.hom, fun r z => z.inductionOn (fun m a => ((G.act r).map_smul a m).symm) fun _ _ a b => by simp only [map_add, a, b]⟩
      (Mod.equiv G.tensorRid).bijective

theorem one_box (y : ClassSpace Y S) : box P (1 : ClassSpace X R) y = pull (X.snd Y) (map P.right y) := by
  have : ((X.snd Y).pair (X.fst Y)).FiniteTor := .of_inverse (e := (Y.snd X).pair (Y.fst X)) (by simp) (by simp)
  refine (box_comm P.symm ..).symm.trans ?_
  rw [box_one, pull_pull, Map.fst_pair]; rfl

omit [W.Projective] [X.Projective] [Y.Projective] [Z.Projective] [Norm R] [Neumann R] [Norm S] [Neumann S] [Norm N] [Neumann N] in
theorem exists_box_push (f : Map X W) (g : Map Y Z) [f.Linear] [g.Linear] (E : X.Rep R) (F : Y.Rep S) :
    ∃ w : P.box (E.push f) (F.push g) ⟶ (P.box E F).push (f.prodMap g), ∀ d, Bijective (w.part d) := by
  let action {V : Variety k} {Λ : Type} [Ring Λ] [Algebra k Λ] (G : V.Rep Λ) : Module Λ G := inferInstance
  let _ := action (E.push f)
  let _ := action (F.push g)
  obtain ⟨b, B⟩ := P.exists_boxes (E.push f) (F.push g)
  obtain ⟨c, C⟩ := P.exists_boxes E F
  generalize P.box (E.push f) (F.push g) = G at b B
  generalize P.box E F = H at c C
  have deg (d e) : ((f.deg d, g.deg e) : (X.prod Y).G) = (f.prodMap g).deg (d, e) := (Prod.fst_add_snd _).symm
  obtain ⟨u, e, smul, mem⟩ := B.exists_over (f.prodMap g) (.id N) (fun m n => c (f.fromPush _ m) (g.fromPush _ n))
    ⟨by simp [C.1.1.1], by simp [C.1.1.2], fun r m _ => (congrArg (c · _) (E.fromPush_act f r m)).trans (C.1.1.3 r ..),
      fun r _ n => (congrArg (c _) (F.fromPush_act g r n)).trans (C.1.1.4 r ..)⟩
    (fun _ _ _ => by rw [Map.fst_pair, LinearMap.map_smulₛₗ]; exact C.left ..) (fun _ _ _ => by rw [Map.snd_pair, LinearMap.map_smulₛₗ]; exact C.right ..)
    fun a b => deg .. ▸ C.mem (f.fromPush_mem a) (g.fromPush_mem b)
  obtain ⟨w, hw⟩ := (f.prodMap g).exists_pushLift H.toMod G.toMod ⟨u.toAddHom, smul⟩ mem
  let v : G ⟶ H.push (f.prodMap g) := ⟨w, fun r m => congr($(show G.op r ≫ w = w ≫ (f.prodMap g).pushMap (H.op r) from
    Map.push_ext _ fun m => by simpa [hw] using show u (G.act r m) = H.act r (u m) from u.map_smul r m).hom m)⟩
  refine ⟨v, fun ⟨d, d'⟩ => ?_⟩
  let i := H.pushPart (f.prodMap g) (d, d') ≪≫ₗ H.partCongr (deg d d').symm
  exact (i.bijective.of_comp_iff' _).1 <| (B.part d d').bijective ((C.part (f.deg d) (g.deg d')).comap (j := (E.pushPart f d).toLinearMap)
    (j' := (F.pushPart g d').toLinearMap) (.of_bijective surjective_id (E.pushPart f d).bijective) (.of_bijective surjective_id (F.pushPart g d').bijective) P.commute)
    (i.toLinearMap ∘ₗ v.part (d, d')) fun m n => Rep.Part.ext ((hw _).trans (e m.1 n.1))

variable (R) in
theorem exists_quadrant {e : X.G} (he : X.Generated e) : ∃ g, ∀ E : X.Rep R, E.RegularFrom X.pol g → ∀ m : ℕ, E.RegularFrom X.pol (m • e) := by
  obtain ⟨a, h⟩ := (eventually_regularFrom X.ample_pol X.ample_pol (.inl he) 0 0).exists
  refine ⟨-(a • X.pol), fun E r m n => ?_⟩
  convert fine_twist.1 (h R (E.twist (-(a • X.pol) + n • X.pol)) (regularFrom_twist.2 (by simpa using r.add n)) m) using 1
  abel

theorem push_box (f : Map X W) (g : Map Y Z) [f.Linear] [g.Linear] : ∀ (x : ClassSpace X R) (y : ClassSpace Y S),
    push (f.prodMap g) (box P x y) = box P (push f x) (push g y) := by
  obtain ⟨a, ha⟩ := exists_quadrant R (W.generated_pol.comap f)
  obtain ⟨b, hb⟩ := exists_quadrant S (Z.generated_pol.comap g)
  refine eq_of_pairs a b fun E F r r' s t => ?_
  have p : E.RegularFrom (f.deg W.pol) (f.deg 0) := fun n => by simpa using (ha E r n).fine
  have q : F.RegularFrom (g.deg Z.pol) (g.deg 0) := fun n => by simpa using (hb F r' n).fine
  have deg (n : ℕ) : (f.prodMap g).deg (0 + n • ((W.pol, Z.pol) : (W.prod Z).G)) = (n • f.deg W.pol, n • g.deg Z.pol) :=
    (Prod.fst_add_snd (f.deg (0 + n • W.pol), g.deg (0 + n • Z.pol))).trans (by simp)
  have l := P.box_congr E.like_H F.like_H
  have good (n) := (P.regular_box X.polarises_pol X.generated_pol Y.polarises_pol Y.generated_pol (ha E r n) (hb F r' n)).good
  obtain ⟨w, hw⟩ := exists_box_push P f g (E.H 0) (F.H 0)
  rw [box_cl P s t, l.cl, push_cl f s W.polarises_pol p, push_cl g t Z.polarises_pol q,
    box_cl P (isSheaf_push f W.polarises_pol p) (isSheaf_push g Z.polarises_pol q)]
  have u := l.isSheaf (isSheaf_box P s t)
  generalize P.box (E.H 0) (F.H 0) = G at good w hw u
  replace good (n) : G.Good _ := (congrArg G.Good (deg n)).mpr (good n)
  refine (push_cl (g := 0) _ u (W.polarises_pol.prod Z.polarises_pol) fun n => ?_).trans
    (like_of_ray (g := 0) (w ≫ Rep.pushMap G.toH _) (W.ample_pol.prod Z.ample_pol) fun n => ?_).cl.symm
  · rw [← map_nsmul, ← map_add]; exact u.fine (good n).higher
  · refine (((G.H 0).pushPart (f.prodMap g) _).bijective.of_comp_iff' _).1 <| (congrArg Bijective (funext fun m => ?_)).mpr <|
      ((bijective_toCohomology_part (good n)).comp (G.pushPart (f.prodMap g) _).bijective).comp (hw _)
    exact Rep.Part.ext (Map.fromPush_pushMap _ G.toMod.toH (w m.1))

end GaussianCohomology.ClassSpace
