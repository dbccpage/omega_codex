import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.StandardCorank.KernelSize
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.RowModule
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.HeartExistence

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Standard

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational CochainComplex
open scoped ENNReal Pointwise

attribute [local instance] Abelian.hasFiniteBiproducts

variable {R : Type} [Ring R] [BigLength R]

scoped notation "𝔤" => Grand.ParametrisedFamilies.gauge _

section
variable {P Q W : Type} [AddCommGroup W] [Module R W] {S : P → ModuleCat.{0} R} {T : Q → ModuleCat.{0} R} (u : ∀ p q, S p ⟶ T q)

def rk : ℝ≥0∞ := 𝔤 (⨆ p, (LinearMap.pi (u p · |>.hom)).range) ⊥

variable {u} in
theorem rk_eq (i : ∀ p, S p →ₗ[R] W) (o : ∀ q, W →ₗ[R] T q) (e : ∀ p q v, u p q v = o q (i p v)) : rk u = 𝔤 (⨆ p, (i p).range) (⨅ q, (o q).ker) := by
  rw [← LinearMap.ker_pi, ← QuaternionForms.Gauge.map_bot, Submodule.map_iSup, rk]
  congr! 3 with p
  rw [← LinearMap.range_comp]; exact congrArg _ (LinearMap.ext fun v => funext (e p · v))

variable [Fintype P] [Fintype Q] {κ : P → Type} {μ : Q → Type} {S' : ∀ p, κ p → ModuleCat.{0} R} {T' : ∀ q, μ q → ModuleCat.{0} R}

theorem rk_frames (i : ∀ p k, S' p k ⟶ S p) (o : ∀ q l, T q ⟶ T' q l) : letI x := rk fun (p : Σ p, κ p) (q : Σ q, μ q) => i p.1 p.2 ≫ u p.1 q.1 ≫ o q.1 q.2
    x ≤ rk u ∧ rk u ≤ x + (∑ p, 𝔤 ⊤ (⨆ k, (i p k).hom.range) + ∑ q, 𝔤 (⨅ l, (o q l).hom.ker) ⊥) := by
  let f p := LinearMap.pi (u p · |>.hom)
  rw [rk_eq (fun p : Σ p, κ p => f p.1 ∘ₗ (i p.1 p.2).hom) (fun q : Σ q, μ q => (o q.1 q.2).hom ∘ₗ .proj (φ := (T ·)) q.1) fun _ _ _ => rfl,
    show ⨅ q : Σ q, μ q, ((o q.1 q.2).hom ∘ₗ .proj (φ := (T ·)) q.1).ker = .pi .univ fun q => ⨅ l, (o q l).hom.ker by ext; simp [Sigma.forall]]
  rw [show ⨆ p : Σ p, κ p, (f p.1 ∘ₗ (i p.1 p.2).hom).range = ⨆ p, (⨆ k, (i p k).hom.range).map (f p) by simp only [iSup_sigma, LinearMap.range_comp, Submodule.map_iSup]]
  refine ⟨QuaternionForms.Gauge.mono _ (iSup_mono fun _ => LinearMap.map_le_range) bot_le, ?_⟩
  rw [add_left_comm]
  refine (QuaternionForms.Gauge.triangle ..).trans (add_le_add ?_ ((QuaternionForms.Gauge.triangle ..).trans (add_le_add le_rfl (by rw [← Submodule.pi_univ_bot, QuaternionForms.Gauge.pi]))))
  exact (QuaternionForms.Gauge.iSup_le_sum ..).trans (Finset.sum_le_sum fun p _ => le_trans (QuaternionForms.Gauge.mono _ (Submodule.map_top _).ge (le_iSup_of_le p le_rfl)) (QuaternionForms.Gauge.map_le _ (f p) ..))

theorem rk_split [∀ p, Fintype (κ p)] [∀ q, Fintype (μ q)] (i : ∀ p k, S' p k ⟶ S p) (o : ∀ q l, T q ⟶ T' q l) (i' : ∀ p k, _) (o' : ∀ q l, _)
    (a : ∀ p, ∑ k, i' p k ≫ i p k = 𝟙 _) (b : ∀ q, ∑ l, o q l ≫ o' q l = 𝟙 _) {w : ∀ (p : Σ p, κ p) (q : Σ q, μ q), S' p.1 p.2 ⟶ T' q.1 q.2}
    (e : ∀ p k q l, i p k ≫ u p q ≫ o q l = w ⟨p, k⟩ ⟨q, l⟩) : rk u = rk w := by
  have x p : ⨆ k, (i p k).hom.range = ⊤ := top_unique fun v _ =>
    (show ∑ k, i p k (i' p k v) = v by simpa using congr($(a p) v)) ▸ Submodule.sum_mem_iSup fun _ => ⟨_, rfl⟩
  have y q : ⨅ l, (o q l).hom.ker = ⊥ := bot_unique fun v m => by simpa [show ∀ l, o q l v = 0 by simpa using m] using congr($(b q) v).symm
  exact le_antisymm_iff.2 (by simpa [x, y, e] using (rk_frames u i o).symm)

end

variable {G B S α β : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {D : Type*} [Category D] [Preadditive D] {X Y : D} {T U : Set G} {N s : ℕ}

variable (𝒜) in
structure Block (α : Type) : Type 1 where
  {P Q : Type}
  [left : Fintype P]
  [right : Fintype Q]
  src : P → α × G
  tgt : Q → α × G
  entry : P → Q → B
  mem (p q) : entry p q ∈ 𝒜 ((tgt q).2 - (src p).2)

attribute [instance] Block.left Block.right

def two (f : X ⟶ Y) : ∀ i j, cond i Y X ⟶ cond j Y X | false, false | true, true => 𝟙 _ | false, true => f | true, false => 0

def link (K : CochainComplex D ℤ) (m n : ℤ) : K.X m ⟶ K.X n := if h : m = n then (K.XIsoOfEq h).hom else K.d m n

@[simp] theorem app_sum {ι : Type} (s : Finset ι) {M N : GrMod 𝒜 (ModuleCat.{0} R)} (f : ι → (M ⟶ N)) (c) : (∑ i ∈ s, f i).app c = ∑ i ∈ s, (f i).app c :=
  (GrMod.eval 𝒜 _ c).map_sum f s

namespace Block
variable (m : Block 𝒜 α)

def IsIn (T : Set G) (N : ℕ) : Prop := (∀ p, (m.src p).2 ∈ T) ∧ (∀ q, (m.tgt q).2 ∈ T) ∧ Fintype.card m.P ≤ N ∧ Fintype.card m.Q ≤ N

theorem card_le {P : Type} {κ : P → Type} [Fintype P] [∀ p, Fintype (κ p)] (h : Fintype.card P ≤ N) (k : ∀ p, Fintype.card (κ p) ≤ s) : Fintype.card (Σ p, κ p) ≤ N * s :=
  Fintype.card_sigma.trans_le ((Finset.sum_le_card_nsmul _ _ _ fun p _ => k p).trans (Nat.mul_le_mul_right s h))

def rank {M : α → GrMod 𝒜 (ModuleCat.{0} R)} (f : ∀ a b, M a ⟶ M b) : ℝ≥0∞ :=
  rk fun p q => (M (m.src p).1).act (m.src p).2 (m.tgt q).2 (m.entry p q) ≫ (f _ (m.tgt q).1).app _

theorem exists_pad (h : m.IsIn T N) (o : α × G) (i : o.2 ∈ T) : ∃ (src tgt : Fin N → α × G) (x : _) (mem : _), (∀ p, (src p).2 ∈ T ∧ (tgt p).2 ∈ T) ∧
    ∀ {R : Type} [Ring R] [BigLength R] {M : α → GrMod 𝒜 (ModuleCat.{0} R)} (f : ∀ a b, M a ⟶ M b), m.rank f = rank ⟨src, tgt, x, mem⟩ f := by
  by_cases ne : Nonempty m.P ∧ Nonempty m.Q
  · obtain ⟨⟨_, _⟩, p, q, a, b⟩ := And.intro ne h
    have onto {P : Type} [Fintype P] [Nonempty P] (l : Fintype.card P ≤ N) : ∃ u : Fin N → P, u.Surjective :=
      ⟨_, Function.invFun_surjective ((Fin.castLE_injective l).comp (Fintype.equivFin P).injective)⟩
    obtain ⟨⟨u, a⟩, v, b⟩ := And.intro (onto a) (onto b)
    refine ⟨m.src ∘ u, m.tgt ∘ v, _, fun p q => m.mem (u p) (v q), fun _ => ⟨p _, q _⟩, fun {R _ _ M} f => ?_⟩
    let y p := LinearMap.pi fun q => ((M (m.src p).1).act (m.src p).2 (m.tgt q).2 (m.entry p q) ≫ (f _ (m.tgt q).1).app _).hom
    let z q := LinearMap.proj (R := R) (φ := fun q => (M (m.tgt q).1).obj (m.tgt q).2) q
    refine (rk_eq y z fun _ _ _ => rfl).trans (.trans ?_ (rk_eq (y <| u ·) (z <| v ·) fun _ _ _ => rfl).symm)
    rw [← a.iSup_comp, ← b.iInf_comp]
  refine ⟨fun _ => o, fun _ => o, 0, fun _ _ => zero_mem _, fun _ => ⟨i, i⟩, fun {R} _ _ _ _ => (rk_eq (W := R) 0 0 fun p q => (ne ⟨⟨p⟩, ⟨q⟩⟩).elim).trans
    (.trans (by simp) (rk_eq (W := R) 0 0 (by simp)).symm)⟩

theorem exists_split {κ : Type} [Fintype κ] (v : α → κ → β) (e : α → α → κ → κ → ℤ) (h : m.IsIn T N) : ∃ n : Block 𝒜 β, n.IsIn T (N * Fintype.card κ) ∧
    ∀ {R : Type} [Ring R] [BigLength R] {M : α → GrMod 𝒜 (ModuleCat.{0} R)} {N : β → GrMod 𝒜 (ModuleCat.{0} R)} {f : ∀ a b, M a ⟶ M b} {g : ∀ a b, N a ⟶ N b}
      (i : ∀ a k, N (v a k) ⟶ M a) (o : ∀ a k, M a ⟶ N (v a k)), (∀ a, ∑ k, o a k ≫ i a k = 𝟙 _) → (∀ a b k l, i a k ≫ f a b ≫ o b l = e a b k l • g _ _) → m.rank f = n.rank g := by
  refine ⟨⟨fun p : Σ _ : m.P, κ => (v (m.src p.1).1 p.2, (m.src p.1).2), fun q : Σ _ : m.Q, κ => (v (m.tgt q.1).1 q.2, (m.tgt q.1).2),
    fun p q => e (m.src p.1).1 (m.tgt q.1).1 p.2 q.2 • m.entry p.1 q.1, fun _ _ => zsmul_mem (m.mem ..) _⟩, ⟨(h.1 ·.1), (h.2.1 ·.1), h.2.2.imp (card_le · fun _ => le_rfl) (card_le · fun _ => le_rfl)⟩, fun i o one comp => ?_⟩
  have t a c : ∑ k, (o a k).app c ≫ (i a k).app c = 𝟙 _ := (app_sum _ _ c).symm.trans (GrMod.congr_app (one a) c)
  refine rk_split _ (fun p k => (i (m.src p).1 k).app (m.src p).2) (fun q l => (o (m.tgt q).1 l).app (m.tgt q).2) _ _ (fun _ => t _ _) (fun _ => t _ _) fun p k q l => ?_
  dsimp only
  rw [Category.assoc, ← (i _ k).comm_assoc, ← GrMod.comp_app, ← GrMod.comp_app, comp, map_zsmul, Preadditive.zsmul_comp, ← Preadditive.comp_zsmul]
  exact _ ≫= (GrMod.eval 𝒜 _ (m.tgt q).2).map_zsmul

theorem exists_tensor (A : α → Mat_ (Deg 𝒜)) (y : ∀ a b, A a ⟶ A b) (v : α → β) (t : ∀ a k, ((A a).X k).g ∈ T) (c : ∀ a, Fintype.card (A a).ι ≤ s) (h : m.IsIn U N) :
    ∃ n : Block 𝒜 β, n.IsIn (U + T) (N * s) ∧
    ∀ {R : Type} [Ring R] [BigLength R] {M : _ → GrMod 𝒜 (ModuleCat.{0} R)} (f : ∀ a b, M a ⟶ M b),
      m.rank (fun a b => ((onModules 𝒜 R).map (y a b)).app (M (v a)) ≫ ((onModules 𝒜 R).obj (A b)).map (f _ (v b))) = n.rank f := by
  refine ⟨⟨fun p : Σ p, (A (m.src p).1).ι => (v (m.src p.1).1, (m.src p.1).2 + ((A _).X p.2).g), fun q : Σ q, (A (m.tgt q).1).ι => (v (m.tgt q.1).1, (m.tgt q.1).2 + ((A _).X q.2).g),
    fun p q => (y _ _ p.2 q.2).1.1 * m.entry p.1 q.1, fun p q => by rw [add_sub_add_comm, add_comm]; exact SetLike.mul_mem_graded (A := 𝒜) (y _ _ p.2 q.2).2 (m.mem ..)⟩,
    ⟨fun _ => Set.add_mem_add (h.1 _) (t ..), fun _ => Set.add_mem_add (h.2.1 _) (t ..), h.2.2.imp (card_le · fun _ => c _) (card_le · fun _ => c _)⟩, fun {R} _ _ M f => ?_⟩
  let F a k := (twists 𝒜 R).obj ((A a).X k)
  have t a c : ∑ k, ((biproduct.π (F a) k).app (M (v a))).app c ≫ ((biproduct.ι (F a) k).app _).app c = 𝟙 _ := by
    simpa only [NatTrans.app_sum, app_sum] using! GrMod.congr_app (NatTrans.congr_app (biproduct.total (f := F a)) (M (v a))) c
  refine rk_split _ (fun p k => ((biproduct.ι (F (m.src p).1) k).app (M (v (m.src p).1))).app (m.src p).2)
    (fun q l => ((biproduct.π (F (m.tgt q).1) l).app (M (v (m.tgt q).1))).app (m.tgt q).2) _ _ (fun _ => t _ _) (fun _ => t _ _) fun p k q l => ?_
  have e a b k l : (biproduct.ι (F a) k).app _ ≫ (((onModules 𝒜 R).map (y a b)).app (M (v a)) ≫ ((onModules 𝒜 R).obj (A b)).map (f _ (v b))) ≫ (biproduct.π (F b) l).app _ =
      ((twists 𝒜 R).map (y a b k l)).app _ ≫ (F b l).map (f _ _) := by
    rw [Category.assoc]; erw [(biproduct.π (F b) l).naturality]
    rw [← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc, Category.assoc]; erw [biproduct.matrix_π, biproduct.ι_desc]
  rw [Category.assoc]; erw [← ((biproduct.ι (F _) k).app _).comm_assoc]; rw [← GrMod.comp_app, ← GrMod.comp_app, e]
  exact (Category.assoc ..).symm.trans ((M _).act_comp (by rw [add_sub_add_right_eq_sub]; exact m.mem p q) _ _ =≫ _)

theorem exists_cone (m : Block 𝒜 ℤ) (h : m.IsIn T N) : ∃ n : Block 𝒜 (Bool × ℤ), n.IsIn T (N * 2) ∧ ∀ {R : Type} [Ring R] [BigLength R] (K : Bool → GradedComplex 𝒜 R) (f : ∀ i j, K i ⟶ K j),
    (∀ i, f i i = 𝟙 _) → m.rank (link (mappingCone (f false true))) = n.rank fun a b => (f a.1 b.1).f a.2 ≫ link (K b.1) a.2 b.2 := by
  refine (m.exists_split (fun n i => (i, cond i n (n + 1))) 
    (fun a b i j => cond i (cond j 1 0) (cond j (if a + 1 = b then 1 else 0) (if a = b then 1 else -1))) h).imp fun _ => .imp_right fun k R _ _ K f one => ?_
  refine k (fun | n, true => (mappingCone.inr _).f n | n, false => (mappingCone.inl (f false true)).v (n + 1) n (by omega))
    (fun | n, true => (mappingCone.snd _).v n n (add_zero n) | n, false => (mappingCone.fst (f false true)).1.v n (n + 1) rfl)
    (fun n => by simpa [add_comm] using mappingCone.id_X (f false true) n _ rfl) fun a b i j => ?_
  obtain rfl | x := eq_or_ne a b
  · cases i <;> cases j <;> simp [link, one] <;> rfl
  obtain rfl | y := eq_or_ne (a + 1) b
  · cases i <;> cases j <;> simp [link, one, mappingCone.d_fst_v _ a _ _ rfl rfl, mappingCone.d_snd_v _ a _ rfl] <;> rfl
  · cases i <;> cases j <;> simp [link, one, x, y]

theorem exists_product (m : Block 𝒜 ℤ) (h : m.IsIn U N) {V : Ordinary 𝒜} (v : V.IsIn T) (w : Narrow V s) : ∃ n : Block 𝒜 ℤ, n.IsIn (U + V.length • T) (N * (2 * s) ^ V.length) ∧
    ∀ {R : Type} [Ring R] [BigLength R] (K : GradedComplex 𝒜 R), m.rank (link ((V.operation 𝔸 R).F.obj K)) = n.rank (link K) := by
  induction V with
  | nil => exact ⟨m, by simpa, fun _ => rfl⟩
  | cons x V ih =>
    obtain ⟨t, v⟩ := List.forall_mem_cons.1 v
    obtain ⟨k, w⟩ := List.forall_mem_cons.1 w
    obtain ⟨m, h, a⟩ := ih v w
    obtain ⟨m, h, b⟩ := m.exists_cone h
    obtain ⟨n, h, c⟩ := m.exists_tensor (T := T) (s := s) _ (fun a b => two x.hom a.1 b.1) Prod.snd (by rintro ⟨_ | _, _⟩; exacts [t.1, t.2])
      (by rintro ⟨_ | _, _⟩; exacts [k.1, k.2]) h
    refine ⟨n, by rwa [List.length_cons, succ_nsmul, ← add_assoc, pow_succ, ← mul_assoc, ← mul_assoc], fun K => (a _).trans (.trans ?_ (c (link K)))⟩
    refine (b _ (fun i j => (onComplex K).map (two x.hom i j)) (by rintro (_ | _) <;> exact (onComplex K).map_id _)).trans 
      (congrArg (Block.rank m) (funext₂ ?_))
    rintro ⟨_, a⟩ ⟨_, b⟩
    refine _ ≫= ?_
    obtain rfl | ne := eq_or_ne a b
    exacts [by simp [link], by simp [link, ne]]

open HomologicalComplex in
theorem exists_modules (m : Block 𝒜 ℤ) (h : m.IsIn U N) {V : Ordinary 𝒜} (v : V.IsIn T) (w : Narrow V s) :
    ∃ n : Block 𝒜 Bool, n.IsIn (U + V.length • T) (N * (2 * s) ^ V.length * 2 * 1) ∧
    ∀ {R : Type} [Ring R] [BigLength R] {M : _ → GrMod 𝒜 (ModuleCat.{0} R)} (f : ∀ i j, M i ⟶ M j), (∀ i, f i i = 𝟙 _) →
      m.rank (link ((V.operation 𝔸 R).F.obj (mappingCone ((single _ _ 0).map (f false true))))) = n.rank f := by
  obtain ⟨m, h, a⟩ := m.exists_product (𝔸 := 𝔸) h v w
  obtain ⟨m, h, b⟩ := m.exists_cone h
  obtain ⟨m, h, c⟩ := m.exists_split (fun a (_ : Unit) => a.1) (fun a b _ _ => if a.2 = 0 ∧ b.2 = 0 then 1 else 0) h
  refine ⟨m, h, fun {R _ _ M} f one => (a _).trans ((b _ (fun i j => (single _ _ 0).map (f i j)) (by simp [one])).trans ?_)⟩
  refine c (fun a _ => if h : a.2 = 0 then (singleObjXIsoOfEq _ _ _ _ h).inv else 0) (fun a _ => if h : a.2 = 0 then (singleObjXIsoOfEq _ _ _ _ h).hom else 0) (fun a => ?_) ?_
  · by_cases h : a.2 = 0
    exacts [by simp [h], (isZero_single_obj_X _ _ _ _ h).eq_of_src ..]
  rintro ⟨i, a⟩ ⟨j, b⟩ _ _
  obtain rfl | x := eq_or_ne a 0
  · obtain rfl | y := eq_or_ne b 0
    exacts [by simp [link, single_map_f_self, singleObjXSelf], by simp [y]]
  · simp [x]

end Block

def unit (a b : ℤ) (c : G) : Block 𝒜 ℤ := ⟨fun _ : Unit => (a, c), fun _ : Unit => (b, c), 1, fun _ _ => by simpa using SetLike.one_mem_graded 𝒜⟩

theorem rank_unit (K : GradedComplex 𝒜 R) (a b c) : (unit a b c).rank (link K) = erank ((link K a b).app c) :=
  (rk_eq (fun _ => ((link K a b).app c).hom) (fun _ => .id) fun _ _ _ => by simp [unit]).trans (by simp [Transport.Frame.erank_eq, unit])

theorem homology_eq (K : GradedComplex 𝒜 R) (n c) : (unit (n - 1) n c).rank (link K) + elen ((PartCohomology 𝒜 R c n).obj K) + (unit n (n + 1) c).rank (link K) = (unit n n c).rank (link K) := by
  rw [objectLength_congr (show (PartCohomology 𝒜 R c n).obj K ≅ _ from HomologicalComplex.homologyIsoSc' _ (n - 1) n (n + 1) (by simp) (by simp))]
  simpa [rank_unit, link, imageLength_of_epi] using! imageLength_add_elen_homology (((part 𝒜 R c).obj K).sc' (n - 1) n (n + 1))

end FormsAsCovers.Summit.Far.Standard
