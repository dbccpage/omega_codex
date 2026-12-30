import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part01
noncomputable section
open Filter Topology Set
namespace PadicSections.GrothendieckTeichmullerTheory.T

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
theorem discretePathClass_refl₄ (x : X) : discretePathClass (Path.refl x) = 1 := by
  have h := ucls_path_trans (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)
theorem discretePathClass_symm₃ {x y : X} (p : Path x y) : discretePathClass p.symm = (discretePathClass p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← ucls_path_trans, ucls_eq_of_homotopic (Path.Homotopic.trans_symm p), discretePathClass_refl₄]
theorem discretePathClass_congr₃ {x y x' y' : X} (p : Path x y) (q : Path x' y') (h : ∀ s, p s = q s) :
    discretePathClass p = discretePathClass q := by
  obtain rfl : x = x' := by rw [← p.source, h, q.source]
  obtain rfl : y = y' := by rw [← p.target, h, q.target]
  rw [show p = q from Path.ext (funext h)]
theorem discretePathMap_discretePathClass₂ (f : C(X, Y)) {x y : X} (p : Path x y) :
    umap f (discretePathClass p) = discretePathClass (p.map f.continuous) := PathGroupoidUniversalGroup.lift_apply_ucls _ _ _ p
theorem one_mem_discretePathClasses (x : X) : 1 ∈ DiscretePathClasses x x := ⟨_, discretePathClass_refl₄ x⟩
theorem mul_mem_discretePathClasses₃ {x y z : X} {p q : PathGroupoidUniversalGroup X} (hq : q ∈ DiscretePathClasses y z) (hp : p ∈ DiscretePathClasses x y) : q * p ∈ DiscretePathClasses x z := by
  obtain ⟨p, rfl⟩ := hp; obtain ⟨q, rfl⟩ := hq; exact ⟨_, ucls_path_trans p q⟩
theorem inv_mem_discretePathClasses₃ {x y : X} {p : PathGroupoidUniversalGroup X} (hp : p ∈ DiscretePathClasses x y) : p⁻¹ ∈ DiscretePathClasses y x := by
  obtain ⟨p, rfl⟩ := hp; exact ⟨_, discretePathClass_symm₃ p⟩
theorem umap_mem_ud (f : C(X, Y)) {x y : X} {p : PathGroupoidUniversalGroup X} (hp : p ∈ DiscretePathClasses x y) : umap f p ∈ DiscretePathClasses (f x) (f y) := by
  obtain ⟨p, rfl⟩ := hp; exact ⟨_, (discretePathMap_discretePathClass₂ f p).symm⟩
theorem mem_ui_iff_mem_ud {x : X} {g : PathGroupoidUniversalGroup X} : g ∈ DiscreteFundamentalGroup x ↔ g ∈ DiscretePathClasses x x :=
  ⟨fun h => Subgroup.closure_induction (fun _ h => h) (one_mem_discretePathClasses x) (fun _ _ _ _ a b => mul_mem_discretePathClasses₃ a b)
    (fun _ _ a => inv_mem_discretePathClasses₃ a) h, fun h => Subgroup.subset_closure h⟩
theorem monoidHom_ext_discretePathClass {H : Type} [Group H] {f g : PathGroupoidUniversalGroup X →* H}
    (h : ∀ x y (p : Path x y), f (discretePathClass p) = g (discretePathClass p)) : f = g :=
  PresentedGroup.ext fun a => h a.1 a.2.1 a.2.2
theorem discretePathMap_comp₂ {Z : Type} [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (u : PathGroupoidUniversalGroup X) :
    umap (g.comp f) u = umap g (umap f u) :=
  DFunLike.congr_fun (monoidHom_ext_discretePathClass (f := umap (g.comp f)) (g := (umap g).comp (umap f)) fun _ _ p => by
    simp only [MonoidHom.comp_apply, discretePathMap_discretePathClass₂]; rfl) u
theorem hat_map_of₂ {A B : Type} [Group A] [Group B] (f : A →* B) (a : A) :
    Hat.map f (Hat.of a) = Hat.of (f a) := Hat.lift_of _ a
theorem P_eq_closure_image_discretePathClasses (x y : X) : P x y = closure (Hat.of '' DiscretePathClasses x y) := by
  rw [P, PathClassesBetween, DiscretePathClasses, ← range_comp]; rfl
theorem of_mem_P_of_mem_discretePathClasses {x y : X} {u : PathGroupoidUniversalGroup X} (h : u ∈ DiscretePathClasses x y) : Hat.of u ∈ P x y := by
  obtain ⟨p, rfl⟩ := h; exact cls_mem p
theorem hat_map_image_closure_of_image {A B : Type} [Group A] [Group B] (f : A →* B) (S : Set A) :
    Hat.map f '' closure (Hat.of '' S) = closure (Hat.of '' (f '' S)) := by
  have hc : Continuous (Hat.map f) := map_continuous _
  rw [← hc.isClosedMap.closure_image_eq_of_continuous hc, image_image, image_image]
  simp only [hat_map_of₂]
theorem discretePathClass_eq_of_simplyConnected [SimplyConnectedSpace X] {x y : X} (p q : Path x y) : discretePathClass p = discretePathClass q :=
  ucls_eq_of_homotopic (SimplyConnectedSpace.paths_homotopic p q)
def pathInSubset {V : Set X} {x y : X} (p : Path x y) (h : range p ⊆ V) :
    Path (⟨x, h ⟨0, p.source⟩⟩ : V) ⟨y, h ⟨1, p.target⟩⟩ :=
  ⟨⟨fun s => ⟨p s, h ⟨s, rfl⟩⟩, by fun_prop⟩, Subtype.ext p.source, Subtype.ext p.target⟩
theorem umap_sv_ucls {V : Set X} {x y : X} (p : Path x y) (h : range p ⊆ V) :
    umap (sv V) (discretePathClass (pathInSubset p h)) = discretePathClass p := by
  rw [discretePathMap_discretePathClass₂]; exact discretePathClass_congr₃ _ _ fun _ => rfl
theorem map_ucls_eq_of_kil_of_range_subset {H : Type} [Group H] {k : PathGroupoidUniversalGroup X →* H} {V : Set X} (h : KillsLoopsIn k V) {x y : X} (p q : Path x y)
    (hp : range p ⊆ V) (hq : range q ⊆ V) : k (discretePathClass p) = k (discretePathClass q) := by
  have := h x (p.trans q.symm) (by rw [Path.trans_range, Path.symm_range]; exact union_subset hp hq)
  rw [ucls_path_trans, discretePathClass_symm₃, map_mul, map_inv, inv_mul_eq_one] at this
  exact this.symm
theorem apply_one_eq_apply_zero_of_eventually_eq {A : Type} (F : unitInterval → A) (h : ∀ t, ∀ᶠ s in 𝓝 t, F s = F t) : F 1 = F 0 :=
  ((IsLocallyConstant.iff_eventually_eq F).2 h).apply_eq_of_preconnectedSpace 1 0
open Classical in
theorem exists_hom_extending_partial_path_functor {H : Type} [Group H] (S : X → Prop) (hS : ∀ x y, Joined x y → S x → S y)
    (φ : ∀ x y : X, S x → S y → Path x y → H)
    (h1 : ∀ x y z a b c p q, φ x z a c (p.trans q) = φ y z b c q * φ x y a b p)
    (h2 : ∀ x y a b p q, p.Homotopic q → φ x y a b p = φ x y a b q) :
    ∃ k : PathGroupoidUniversalGroup X →* H, ∀ x y (p : Path x y), (∀ a b, k (discretePathClass p) = φ x y a b p) ∧ (¬ S x → k (discretePathClass p) = 1) := by
  refine ⟨PathGroupoidUniversalGroup.lift (fun x y p => if h : S x then φ x y h (hS x y ⟨p⟩ h) p else 1) ?_ ?_, fun x y p => ?_⟩
  · intro x y z p q
    by_cases h : S x
    · rw [dif_pos h, dif_pos h, dif_pos (hS x y ⟨p⟩ h)]; exact h1 ..
    · rw [dif_neg h, dif_neg h, dif_neg fun k => h (hS y x ⟨p.symm⟩ k), mul_one]
  · intro x y p q H
    by_cases h : S x
    · rw [dif_pos h, dif_pos h]; exact h2 _ _ _ _ _ _ H
    · rw [dif_neg h, dif_neg h]
  · rw [PathGroupoidUniversalGroup.lift_apply_ucls]
    exact ⟨fun a b => dif_pos a, fun a => dif_neg a⟩
open CategoryTheory in
theorem homotopic_of_discretePathClass_eq {x y : X} (p q : Path x y) (h : discretePathClass p = discretePathClass q) : p.Homotopic q := by
  let A : ∀ {u v : X}, Path u v → (FundamentalGroupoid.mk u ⟶ FundamentalGroupoid.mk v) :=
    fun r => Path.Homotopic.Quotient.mk r
  have hA : ∀ {u v w : X} (r : Path u v) (s : Path v w), A (r.trans s) = A r ≫ A s := fun _ _ => rfl
  obtain ⟨k, hk⟩ := exists_hom_extending_partial_path_functor (H := FundamentalGroup X x) (Joined x) (fun _ _ a b => b.trans a)
    (fun _ _ a b r => A a.somePath ≫ A r ≫ Groupoid.inv (A b.somePath))
    (fun _ _ _ a b c r s => by
      rw [hA, End.mul_def]; simp only [Category.assoc, Groupoid.inv_eq_inv, IsIso.inv_hom_id_assoc])
    (fun _ _ a b r s H => by rw [show A r = A s from Path.Homotopic.Quotient.eq.2 H])
  have := congrArg k h
  rw [(hk x y p).1 (Joined.refl x) ⟨p⟩, (hk x y q).1 (Joined.refl x) ⟨p⟩] at this
  exact Path.Homotopic.Quotient.eq.1 ((cancel_mono _).1 ((cancel_epi _).1 this))
end

theorem pathClassGroup_basics_holds : UBas := fun X _ => by
  classical
  refine ⟨fun x => Set.ext fun _ => mem_ui_iff_mem_ud, fun _ _ => homotopic_of_discretePathClass_eq, fun x => ?_⟩
  let t : X → PathGroupoidUniversalGroup X := fun y => if y = x then 1 else if h : Joined x y then discretePathClass h.somePath else 1
  have ht : ∀ y, Joined x y → t y ∈ DiscretePathClasses x y := fun y h => by
    by_cases e : y = x
    · subst e; simp only [t, if_true]; exact one_mem_discretePathClasses _
    · simp only [t, if_neg e, dif_pos h]; exact ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := exists_hom_extending_partial_path_functor (H := DiscreteFundamentalGroup x) (Joined x) (fun _ _ a b => b.trans a)
    (fun y z a b p => ⟨(t z)⁻¹ * discretePathClass p * t y, mem_ui_iff_mem_ud.2 (mul_mem_discretePathClasses₃ (mul_mem_discretePathClasses₃ (inv_mem_discretePathClasses₃ (ht z b)) ⟨p, rfl⟩) (ht y a))⟩)
    (fun _ _ _ a b c r s => Subtype.ext (by simp only [ucls_path_trans, Subgroup.coe_mul]; group))
    (fun _ _ a b r s H => Subtype.ext (by simp only [ucls_eq_of_homotopic H]))
  refine ⟨k, t, if_pos rfl, ?_⟩
  rintro y z _ ⟨p, rfl⟩
  exact ⟨fun h => ⟨ht y h, congrArg Subtype.val ((hk y z p).1 h (h.trans ⟨p⟩))⟩, (hk y z p).2⟩

theorem convex_statement_holds : Cvx := fun V _ _ c K hK hc x γ h => by
  have := hK.contractibleSpace ⟨x.1, h ⟨0, γ.source⟩⟩
  let i : C(K, Subtype c) := ⟨fun v => ⟨v.1, hc _ v.2⟩, by fun_prop⟩
  let x' : K := ⟨x.1, h ⟨0, γ.source⟩⟩
  let p : Path x' x' := ⟨⟨fun s => ⟨(γ s).1, h ⟨s, rfl⟩⟩, by fun_prop⟩,
    Subtype.ext (Subtype.ext_iff.1 γ.source :), Subtype.ext (Subtype.ext_iff.1 γ.target :)⟩
  have e := congrArg (umap i) (discretePathClass_eq_of_simplyConnected p (Path.refl _))
  rw [discretePathClass_refl₄, map_one, discretePathMap_discretePathClass₂] at e
  exact e

theorem discretePathClass_square_comm₂ {Y : Type} [TopologicalSpace Y] (F : C(unitInterval × unitInterval, Y)) {a b c d : Y}
    (l : Path a b) (t : Path b d) (u : Path a c) (r : Path c d)
    (h : ∀ s, l s = F (0, s) ∧ t s = F (s, 1) ∧ u s = F (s, 0) ∧ r s = F (1, s)) :
    discretePathClass r * discretePathClass u = discretePathClass t * discretePathClass l := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let i : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  have e := congrArg (umap F) (discretePathClass_eq_of_simplyConnected ((i.prod (Path.refl 0)).trans ((Path.refl 1).prod i))
    (((Path.refl 0).prod i).trans (i.prod (Path.refl 1))))
  simp only [ucls_path_trans, map_mul, discretePathMap_discretePathClass₂] at e
  refine (congrArg₂ (· * ·) ?_ ?_).trans (e.trans (congrArg₂ (· * ·) ?_ ?_))
  exacts [discretePathClass_congr₃ _ _ fun s => (h s).2.2.2, discretePathClass_congr₃ _ _ fun s => (h s).2.2.1,
    discretePathClass_congr₃ _ _ fun s => (h s).2.1.symm, discretePathClass_congr₃ _ _ fun s => (h s).1.symm]

theorem homotopy_statement_holds : HomotopyStatement := fun X Y _ _ f g F x y => by
  have h : ∀ p : Path x y, umap g (discretePathClass p) * discretePathClass (F.evalAt x) = discretePathClass (F.evalAt y) * umap f (discretePathClass p) :=
    fun p => by
      rw [discretePathMap_discretePathClass₂, discretePathMap_discretePathClass₂]
      exact discretePathClass_square_comm₂ ⟨fun w => F (w.1, p w.2), by fun_prop⟩ _ _ _ _ fun s =>
        ⟨(F.apply_zero _).symm, congrArg (fun z => F (s, z)) p.target.symm,
          congrArg (fun z => F (s, z)) p.source.symm, (F.apply_one _).symm⟩
  refine ⟨by rintro _ ⟨p, rfl⟩; exact h p, fun p hp => P.eqOn (f := fun p => profinitePathMap g p * cls (F.evalAt x))
    (g := fun p => cls (F.evalAt y) * profinitePathMap f p) (by fun_prop) (by fun_prop) (fun q => ?_) hp⟩
  have := congrArg Hat.of (h q)
  rw [map_mul, map_mul, discretePathMap_discretePathClass₂, discretePathMap_discretePathClass₂] at this
  simp only [gmap_cls_eq_cls_map]; exact this

theorem initial_lemma_holds : Ini := fun X _ x y γ => by
  refine ⟨fun t => discretePathClass (γ.subpath 0 t), by simp [discretePathClass_refl₄], discretePathClass_congr₃ _ _ (by simp), fun t =>
    ⟨⟨(γ.subpath 0 t).cast γ.source.symm rfl, discretePathClass_congr₃ _ _ fun _ => rfl⟩, fun U hU => ?_⟩⟩
  filter_upwards [ordConnectedComponent_mem_nhds.2 (γ.continuous.continuousAt.preimage_mem_nhds hU)]
    with s hs
  exact ⟨γ.subpath t s, by rw [Path.range_subpath]; exact image_subset_iff.2 hs, by
    rw [← ucls_path_trans, ucls_eq_of_homotopic ⟨Path.Homotopy.subpathTransSubpath γ 0 t s⟩]⟩

theorem holonomy_implication_of_initial (ini_holds : Ini) : HolOf := by
  rintro X H L _ _ _ φ h k ρ t hh hl x y _ ⟨γ, rfl⟩
  obtain ⟨⟨ψ, hψ⟩, h2⟩ := hh x y γ
  obtain ⟨κ, k0, k1, hκ⟩ := ini_holds X x y γ
  have := apply_one_eq_apply_zero_of_eventually_eq (fun s => (t (γ s) * ρ (ψ s))⁻¹ * k (κ s)) fun s => by
    obtain ⟨U, hU, h3⟩ := hl (γ s)
    filter_upwards [hψ s, (hκ s).2 U hU] with r a ⟨δ, b, c⟩
    rw [a, c, map_mul, map_mul, h3 _ δ b]; group
  simp only [k0, k1, γ.source, γ.target, map_one] at this
  rw [h2 ψ hψ, map_mul, map_inv, eq_mul_of_inv_mul_eq this]; group

theorem holonomyNatural_holds : HolNat := by
  rintro X Y H L _ _ _ _ φ φ' h h' f ρ t hh hh' hl x y _ ⟨γ, rfl⟩
  obtain ⟨⟨ψ, hψ⟩, h2⟩ := hh x y γ
  rw [discretePathMap_discretePathClass₂, (hh' _ _ _).2 (fun s => t (γ s) * ρ (ψ s)) fun s => ?_, h2 ψ hψ, γ.source, γ.target,
    map_mul, map_inv]
  · group
  · filter_upwards [hψ s, γ.continuous.continuousAt.eventually (hl (γ s))] with r a b
    show _ = φ' (f (γ s)) (f (γ r)) * _
    rw [a, b, map_mul]; group

end PadicSections.GrothendieckTeichmullerTheory.T
