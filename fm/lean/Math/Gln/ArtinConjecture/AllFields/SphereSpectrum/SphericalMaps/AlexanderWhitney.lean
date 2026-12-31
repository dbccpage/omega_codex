import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.ShuffleProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  [Fact p.Prime] {V V₁ V₂ Q : Type} [AddCommGroup Q]
  {A : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Mean p (A j)] [∀ j, Module (ZMod p) (A j)]
  {A₁ : J → Type} [∀ j, AddCommGroup (A₁ j)] [∀ j, Mean p (A₁ j)] [∀ j, Module (ZMod p) (A₁ j)]
  {A₂ : J → Type} [∀ j, AddCommGroup (A₂ j)] [∀ j, Mean p (A₂ j)] [∀ j, Module (ZMod p) (A₂ j)]
open ArtinSoluble.Z.K hiding ExactAt cob
open Shuffle (AlexanderWhitney map_alexanderWhitney₂ AW_mem_addSubgroup AW_fun_sub AW_list_map AW_cob_eq_cob_AW_add_sub)

namespace IsTensPair
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module (ZMod p) M] [Module (ZMod p) N] [Module (ZMod p) P]
  {μ : M →ₗ[ZMod p] N →ₗ[ZMod p] P} {S₁ Z₁ : AddSubgroup M} {S₂ Z₂ : AddSubgroup N} {S Z : AddSubgroup P} (h : IsTensPair μ S₁ Z₁ S₂ Z₂ S Z)
include h

theorem ind {R : P → Prop} (of : ∀ a ∈ S₁, ∀ b ∈ S₂, R (μ a b)) (add : ∀ x ∈ S, ∀ y ∈ S, R x → R y → R (x + y)) : ∀ x ∈ S, R x := fun x m => by
  have k {a b} (m n) := And.intro (h.mem a m b n) (of a m b n)
  refine (AddSubgroup.closure_induction'' (p := fun x _ => x ∈ S ∧ R x) ?_ ?_ (by simpa using k (zero_mem _) (zero_mem _))
    (fun x y _ _ a b => ⟨add_mem a.1 b.1, add x a.1 y b.1 a.2 b.2⟩) (h.span m)).2 <;> rintro _ ⟨a, m, b, n, rfl⟩
  exacts [k m n, by simpa using k m (neg_mem n)]

theorem exists_sum : ∀ x ∈ S, ∃ (ι : Type) (_ : Fintype ι) (a : ι → S₁) (b : ι → S₂), x = ∑ i, μ (a i) (b i) :=
  h.ind (fun a m b n => ⟨Unit, inferInstance, fun _ => ⟨a, m⟩, fun _ => ⟨b, n⟩, by simp⟩) fun _ _ _ _ ⟨ι, _, a, b, e⟩ ⟨κ, _, a', b', e'⟩ =>
    ⟨ι ⊕ κ, inferInstance, Sum.elim a a', Sum.elim b b', by simp [e, e']⟩

theorem exists_desc [Module (ZMod p) Q] (m : M →ₗ[ZMod p] N →ₗ[ZMod p] Q) (z : ∀ a ∈ S₁, ∀ b ∈ S₂, a ∈ Z₁ ∨ b ∈ Z₂ → m a b = 0) :
    ∃ g : P →ₗ[ZMod p] Q, (∀ x ∈ Z, g x = 0) ∧ ∀ a ∈ S₁, ∀ b ∈ S₂, g (μ a b) = m a b := by
  let T := AddSubgroup.toZModSubmodule p (.closure {z | ∃ a ∈ S₁, ∃ b ∈ S₂, a ⊗ₜ[ZMod p] b = z})
  let q := (AddSubgroup.toZModSubmodule p Z).mkQ
  let α := q ∘ₗ TensorProduct.lift μ ∘ₗ T.subtype
  have le : α.ker ≤ (TensorProduct.lift m ∘ₗ T.subtype).ker := fun x k =>
    (AddSubgroup.closure_le (TensorProduct.lift m).toAddMonoidHom.ker).2 (by rintro _ ⟨a, ha, b, hb, o, rfl⟩; exact z a ha b hb o)
      (h.ker x x.2 ((Submodule.Quotient.mk_eq_zero _).1 k))
  obtain ⟨r, hr⟩ := (α.ker.liftQ α le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  refine ⟨α.ker.liftQ _ le ∘ₗ r ∘ₗ q, fun x k => by simp [show q x = 0 from (Submodule.Quotient.mk_eq_zero _).2 k], fun a ha b hb => ?_⟩
  exact congrArg (α.ker.liftQ _ le) (LinearMap.congr_fun hr (Submodule.Quotient.mk ⟨a ⊗ₜ b, AddSubgroup.subset_closure ⟨a, ha, b, hb, rfl⟩⟩))

theorem exists_germ [Mean p M] [Mean p N] [Mean p P] (h₁ : MeanPair p (S₁ : Set M) Z₁) (h₂ : MeanPair p (S₂ : Set N) Z₂) (me : IsMean₂ p fun a b => μ a b) :
    ∃ g : P →ₗ[ZMod p] h₁.Q ⊗[ZMod p] h₂.Q, (∀ x ∈ Z, g x = 0) ∧ (∀ a ∈ S₁, ∀ b ∈ S₂, g (μ a b) = h₁.germ a ⊗ₜ h₂.germ b) ∧
      ∀ v : Fin p → P, (∀ k, v k ∈ S) → g (mean v) = mean fun k => g (v k) := by
  obtain ⟨g, z, e⟩ := h.exists_desc ((TensorProduct.mk _ _ _).compl₁₂ h₁.germ h₂.germ) fun a m b n o => by
    obtain o | o := o
    exacts [by simp [(h₁.germ_eq_zero m).2 o], by simp [(h₂.germ_eq_zero n).2 o]]
  refine ⟨g, z, e, fun v m => ?_⟩
  choose ι _ a b k using fun k => h.exists_sum _ (m k)
  obtain rfl := funext k
  simp only [map_sum, mean_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← me, e _ (h₁.1.1 _ fun _ => Subtype.prop _) _ (h₂.1.1 _ fun _ => Subtype.prop _)]
  simp only [e _ (Subtype.prop _) _ (Subtype.prop _), LinearMap.compl₁₂_apply, h₁.germ_mean fun _ => Subtype.prop _, h₂.germ_mean fun _ => Subtype.prop _]
  exact IsMean₂.tmul _ _

end IsTensPair

abbrev Act.objectSimplexFunctor (T : Act J V) (U : Act J V₁) (π : V → V₁) (h : ∀ {i j} (φ : i ⟶ j) x, π (T.act φ x) = U.act φ (π x)) : T.El ⥤ U.El where
  obj x := ⟨x.j, x.l.map π, by simpa using x.ne⟩
  map φ := ⟨φ.1, by simpa only [List.map_map, comp_def, h] using List.map_subset π φ.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem alexanderWhitney_congr {m m' : List V → List V → Q} {s} (h : ∀ t ⊆ s, ∀ u ⊆ s, t ≠ [] → u ≠ [] → m t u = m' t u) : AlexanderWhitney m s = AlexanderWhitney m' s := by
  induction s generalizing m m' with
  | nil => rfl
  | cons x s ih => exact congrArg₂ (· + ·) (h _ (by simp) _ (by simp) (by simp) (by simp)) (ih fun t a u b _ => h _ (by simp [a]) _ (by simp [b]) (by simp))

namespace Fam
variable {F : Fam p V A} {F₁ : Fam p V₁ A₁} {F₂ : Fam p V₂ A₂} {μ : ∀ j, A₁ j →ₗ[ZMod p] A₂ j →ₗ[ZMod p] A j} {Z : Cx p J} {j : J} {π₁ : V → V₁} {π₂ : V → V₂}

theorem sub_face {s t : List V} {a} (m : a ∈ F₁.sub j (s.map π₁)) (n : t ≠ []) (le : t ⊆ s) : a ∈ F₁.sub j (t.map π₁) :=
  F₁.sub_anti j (by simpa) (List.map_subset _ le) m

theorem apply_alexanderWhitney {M : Type} [AddCommGroup M] {s : List V} {a b} (ha : a ∈ F₁.sub j (s.map π₁)) (hb : b ∈ F₂.sub j (s.map π₂)) (f : M → Q)
    (add : ∀ x y, f (x + y) = f x + f y) {m} (m') (h : ∀ t u : List V, a ∈ F₁.sub j (t.map π₁) → b ∈ F₂.sub j (u.map π₂) → f (m t u) = m' t u) :
    f (AlexanderWhitney m s) = AlexanderWhitney m' s := (map_alexanderWhitney₂ (.mk' f add) m s).trans (alexanderWhitney_congr fun t l u k n n' => h t u (sub_face ha n l) (sub_face hb n' k))

variable (F) in
theorem exists_lin_of (j s) : ∃ f : A j →ₗ[ZMod p] F.FamilyChains j, ∀ a ∈ F.sub j s, f a = F.of j s a :=
  ((F.sys j).isCo_of.lin s).lm.exists_extend.imp fun _ h a m => LinearMap.congr_fun h ⟨a, m⟩

namespace IsProd
variable (h : F.IsProd F₁ F₂ π₁ π₂ μ)
include h

theorem ext (f g : F.FamilyChains j → Q) (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y)
    (k : ∀ s, s ≠ [] → ∀ a ∈ F₁.sub j (s.map π₁), ∀ b ∈ F₂.sub j (s.map π₂), μ j a b ∈ F.sub j s → f (F.of j s (μ j a b)) = g (F.of j s (μ j a b))) :
    ∀ x, f x = g x := Fam.ext f g hf hg fun s n =>
  (h.stalk j s n).ind (fun a ha b hb => k s n a ha b hb ((h.stalk j s n).mem a ha b hb)) fun x m y n a b => by rw [of_add m n, hf, hg, a, b]

theorem exists_lin (β : F₁.cx.Tens F₂.cx Z) (j) : ∃ f : F.FamilyChains j →ₗ[ZMod p] Z.M j, ∀ s, ∀ a ∈ F₁.sub j (s.map π₁), ∀ b ∈ F₂.sub j (s.map π₂),
    f (F.of j s (μ j a b)) = AlexanderWhitney (fun t u => β.mul j (F₁.of j (t.map π₁) a) (F₂.of j (u.map π₂) b)) s := by
  choose f₁ e₁ using F₁.exists_lin_of j
  choose f₂ e₂ using F₂.exists_lin_of j
  have e {s : List V} {a b} (ha : a ∈ F₁.sub j (s.map π₁)) (hb : b ∈ F₂.sub j (s.map π₂)) :
      AlexanderWhitney (fun t u => (β.mul j).compl₁₂ (f₁ (t.map π₁)) (f₂ (u.map π₂))) s a b = AlexanderWhitney (fun t u => β.mul j (F₁.of j (t.map π₁) a) (F₂.of j (u.map π₂) b)) s :=
    apply_alexanderWhitney ha hb (fun m : A₁ j →ₗ[ZMod p] A₂ j →ₗ[ZMod p] Z.M j => m a b) (fun _ _ => rfl) _ fun t u x y => by simp [e₁ _ a x, e₂ _ b y]
  choose g z eg using fun s n => (h.stalk j s n).exists_desc _ fun a ha b hb o => (e ha hb).trans <|
    (alexanderWhitney_congr (m' := fun _ _ => 0) fun t l u k n n' => by
      obtain o | o := o
      · simp [of_null (F₁.null_anti j (by simpa) (List.map_subset _ l) o)]
      · simp [of_null (F₂.null_anti j (by simpa) (List.map_subset _ k) o)]).trans (AW_mem_addSubgroup (S := ⊥) (by simp))
  obtain ⟨f, ef⟩ := F.exists_desc (fun s n => g s n) (by simp) fun s n a _ => z s n a
  refine ⟨f, fun s a ha b hb => ?_⟩
  by_cases n : s = []
  · simp [n, AlexanderWhitney]
  · rw [ef s n _ ((h.stalk j s n).mem a ha b hb), eg s n a ha b hb, e ha hb]

theorem exists_map (β : F₁.cx.Tens F₂.cx Z) : ∃ f : ∀ j, F.FamilyChains j → Z.M j, IsMap (𝟭 J) F.cx Z 0 f ∧ ∀ j s, ∀ a ∈ F₁.sub j (s.map π₁), ∀ b ∈ F₂.sub j (s.map π₂),
    f j (F.of j s (μ j a b)) = AlexanderWhitney (fun t u => β.mul j (F₁.of j (t.map π₁) a) (F₂.of j (u.map π₂) b)) s := by
  choose f e using h.exists_lin β
  refine ⟨fun j => f j, ⟨⟨fun j => (f j).map_add, fun j k x => Sys.mem_of_deg (f j) fun s a m l => ?_, fun {i j} φ => ?_⟩, fun j => ?_⟩, e⟩
  · by_cases n : s = []; · simp [n]
    refine (h.stalk j s n).ind (R := fun a => f j (F.of j s a) ∈ DifferentialGrading.X (k + 0)) (fun a ha b hb => ?_) (fun x m y n => by rw [of_add m n, map_add]; exact add_mem) a m
    rw [e j s a ha b hb]
    refine AW_mem_addSubgroup fun t _ u _ _ _ => ?_
    rw [show k + 0 = t.length - 1 + (u.length - 1) by omega]
    exact β.deg j (Sys.of_mem (by simp)) (Sys.of_mem (by simp))
  · refine h.ext (fun x => f j (F.push φ x)) (fun x => Z.map φ (f i x)) (by simp) (by simp) fun s n a ha b hb m => ?_
    have l₁ (s : List V) : (s.map (F.act φ)).map π₁ = (s.map π₁).map (F₁.act φ) := by simp [h.act₁]
    have l₂ (s : List V) : (s.map (F.act φ)).map π₂ = (s.map π₂).map (F₂.act φ) := by simp [h.act₂]
    rw [push_of φ m, h.nat, e i s a ha b hb, e j _ _ (l₁ s ▸ F₁.sub_act φ _ (by simpa) a ha) _ (l₂ s ▸ F₂.sub_act φ _ (by simpa) b hb), AW_list_map]
    exact (apply_alexanderWhitney ha hb _ (by simp) _ fun t u x y => by rw [β.nat, push_of φ x, push_of φ y, l₁, l₂]).symm
  · refine h.ext (fun x => d (f j x)) (fun x => f j (d x)) (by simp) (by simp) fun s n a ha b hb m => ?_
    rw [e j s a ha b hb, d_of m, map_cob, apply_alexanderWhitney ha hb d (by simp)
      (fun t u => Shuffle.cob₂ (fun t u => β.mul j (F₁.of j (t.map π₁) a) (F₂.of j (u.map π₂) b)) t u), AW_cob_eq_cob_AW_add_sub]
    · simp only [List.map_nil, Sys.of_nil, map_zero, LinearMap.zero_apply, smul_zero, add_zero, sub_zero]
      exact cob_congr' m (by simp [AlexanderWhitney]) fun t n le _ => (e j t a (sub_face ha n le) b (sub_face hb n le)).symm
    · intro t u x y
      rw [β.d_mul j _ (Sys.of_mem (n := t.length - 1) (by simp)), d_of x, d_of y, ← (β.mul j).flip_apply, map_cob, map_cob, cob_map, cob_map, Shuffle.cob₂]
      simp [Int.negOnePow_sub, Units.smul_def, ← sub_eq_add_neg, Int.coe_negOnePow_natCast]

abbrev el₁ : F.El ⥤ F₁.El := F.objectSimplexFunctor _ π₁ h.act₁
abbrev el₂ : F.El ⥤ F₂.El := F.objectSimplexFunctor _ π₂ h.act₂

theorem star : F.star.IsProd (F₁.star.comap h.el₁) (F₂.star.comap h.el₂) π₁ π₂ fun x => μ x.j :=
  ⟨fun φ => h.act₁ φ.1, fun φ => h.act₂ φ.1, fun φ => h.nat φ.1, fun _ => h.mean _, fun x s n => by simpa using h.stalk x.j (x.l ++ s) (by simp [n])⟩

theorem exists_sph [StableData p] [Stable p] (β : F₁.cx.Tens F₂.cx Z) : ∃ f : ∀ j, F.FamilyChains j → Z.M j, Sph (𝟭 J) F.lift (tens β F₁.lift F₂.lift) 0 f ∧
    ∀ j s, ∀ a ∈ F₁.sub j (s.map π₁), ∀ b ∈ F₂.sub j (s.map π₂),
      f j (F.of j s (μ j a b)) = AlexanderWhitney (fun t u => β.mul j (F₁.of j (t.map π₁) a) (F₂.of j (u.map π₂) b)) s := by
  obtain ⟨f, mf, ef⟩ := h.exists_map β
  obtain ⟨W, ⟨γ⟩⟩ : ∃ W, Nonempty ((F₁.star.comap h.el₁).cx.Tens (F₂.star.comap h.el₂).cx W) := ⟨_, ⟨Cx.tensorTens _ _⟩⟩
  obtain ⟨g, mg, eg⟩ := h.star.exists_map γ
  suffices s : Sph (𝟭 _) F.starLift (tens γ (F₁.starLift.comap h.el₁) (F₂.starLift.comap h.el₂)) 0 g by
    obtain ⟨k, sk, ek⟩ := γ.exists_sph (u := F.pr) (e := 0) β ((F₁.starLift.sph_comap h.el₁).comp F₁.inc_sph) ((F₂.starLift.sph_comap h.el₂).comp F₂.inc_sph)
    refine ⟨f, F.isKan_inc.sph F.inc_sph mf ((sk.pre s).congr fun x =>
      h.star.ext (fun z => k x (g x z)) _ ((sk.pre s rfl).isMap.add x) ((F.inc_isMap.comp mf rfl).add x) fun s n a ha b hb m => ?_), ef⟩
    rw [eg x s a ha b hb, F.inc_of m, ef _ s a (F₁.star_right (by simpa) ha) b (F₂.star_right (by simpa) hb)]
    exact apply_alexanderWhitney ha hb _ (sk.isMap.add x) _ fun t u y z => (ek _ _ _).trans (congrArg₂ (fun y z => β.mul x.j y z) (F₁.inc_of y) (F₂.inc_of z))
  have s₁ := F₁.aug_sph.comap h.el₁
  have s₂ := F₂.aug_sph.comap h.el₂
  rw [MeanDiagram.comap_lift] at s₁ s₂
  obtain ⟨k, sk, ek⟩ := γ.exists_sph ((F₁.stalks.comap h.el₁).tensorTens (F₂.stalks.comap h.el₂)) s₁ s₂
  rw [MeanDiagram.tensor_lift] at sk
  choose δ z eδ me using fun x : F.El => (h.stalk x.j x.l x.ne).exists_germ (F₁.at (h.el₁.obj x)) (F₂.at (h.el₂.obj x)) (h.mean _)
  obtain ⟨l, sl, el⟩ := F.exists_stalks_sph (𝟭 _) ((F₁.stalks.comap h.el₁).tensor (F₂.stalks.comap h.el₂)) (fun x => δ x) (fun x a _ b _ => (δ x).map_add a b)
    (fun x a _ => z x a) (fun x y φ => (h.stalk x.j x.l x.ne).ind (fun a ha b hb => by
      rw [h.nat, eδ x a ha b hb, eδ y _ (F₁.map_mem_sub_of_hom (h.el₁.map φ) ha) _ (F₂.map_mem_sub_of_hom (h.el₂.map φ) hb)]
      exact (congrArg₂ (· ⊗ₜ[ZMod p] ·) (F₁.stalks_map (h.el₁.map φ) ha) (F₂.stalks_map (h.el₂.map φ) hb)).symm)
      fun _ _ _ _ a b => by simp only [map_add, a, b]) me
  refine sk.cancel_target (n := 0) (fun x => γ.qis _ s₁.isMap s₂.isMap sk.isMap (ek x) (F₁.augmentation_quasiIso₂ _) (F₂.augmentation_quasiIso₂ _)) mg (sl.congr fun x =>
    h.star.ext (l x) _ (l x).map_add ((mg.comp sk.isMap rfl).add x) fun s n a ha b hb m => ?_)
  rw [el x s _ m, eg x s a ha b hb, eδ x a (F₁.star_left ha) b (F₂.star_left hb)]
  refine Eq.trans ?_ (apply_alexanderWhitney ha hb (k x) (sk.isMap.add x) _ fun t u y z => (ek _ _ _).trans (congrArg₂ (· ⊗ₜ[ZMod p] ·) (F₁.aug_of y) (F₂.aug_of z))).symm
  rw [Shuffle.alexanderWhitney_eq_ite 0 (by simp +contextual), if_pos (List.length_pos_iff.2 n)]
  by_cases l : s.length = 1 <;> simp [aw, l]

end IsProd
end Fam
end ArtinAllFields.SphereSpectrum
