import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.DegreeBockstein
import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.DegreeSums
import Gln.ArtinConjecture.AllFields.GammaSpaces.FibrantReplacement.SpecialGroups
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory CartesianMonoidalCategory Function
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual.DegreeExistence
variable {p : ℕ} [Fact p.Prime] {A : SSet.{0} ⥤ ModuleCat.{0} ℤ_[p]} {R Z : GSp}

def HasDeg (A : SSet.{0} ⥤ ModuleCat.{0} ℤ_[p]) (T : GSp ⥤ SSet.{0} ⥤ ModuleCat.{0} ℤ_[p]) (h : GSp ⥤ ModuleCat.{0} ℤ) (R : GSp) : Prop :=
  ∀ (r : h.obj R) (l : h.obj R →+ ℤ_[p]), ∃ (σ : A ⟶ T.obj R) (τ : T.obj R ⟶ A),
    ∀ (Z : GSp) (f s : R ⟶ Z), IsEqv (ZMod p) s → ∀ a : ℕ, ∃ r' y, h.map f r = h.map s r' + p ^ a • y ∧
      ∀ B x v, p ^ a • x = 0 → (T.map s).app B v = (T.map f).app B (σ.app B x) → τ.app B v = l r' • x

theorem HasDeg.push {T T' h h'} (d : HasDeg A T h R) (α : T ⟶ T') (β : h ⟶ h') (_ : IsIso (β.app R)) (_ : IsIso (α.app R))
    (hα : ∀ Z (s : R ⟶ Z), IsEqv (ZMod p) s → IsIso (α.app Z)) : HasDeg A T' h' R := fun r l => by
  obtain ⟨r, rfl⟩ := (ConcreteCategory.bijective_of_isIso (β.app R)).2 r
  obtain ⟨σ, τ, d⟩ := d r (l.comp (AddMonoidHom.mk' (β.app R) (map_add _)))
  refine ⟨σ ≫ α.app R, inv (α.app R) ≫ τ, fun Z f s e a => ?_⟩
  obtain ⟨r', y, e1, e2⟩ := d Z f s e a
  have := hα Z s e
  refine ⟨β.app _ r', β.app _ y, by simpa using congrArg (β.app Z) e1, fun B x v hx hv => e2 B x ((inv (α.app R)).app B v) hx ?_⟩
  have n1 : inv (α.app R) ≫ T.map s = T'.map s ≫ inv (α.app Z) := by rw [IsIso.inv_comp_eq, ← α.naturality_assoc, IsIso.hom_inv_id, Category.comp_id]
  have n2 : α.app R ≫ T'.map f ≫ inv (α.app Z) = T.map f := by rw [← α.naturality_assoc, IsIso.hom_inv_id, Category.comp_id]
  exact (ConcreteCategory.congr_hom (congr_app n1 B) v).trans ((congrArg ((inv (α.app Z)).app B) hv).trans
    (ConcreteCategory.congr_hom (congr_app n2 B) (σ.app B x)))

theorem zero_abs {K : SSet.{0} ⥤ GSp ⥤ ModuleCat.{0} ℤ_[p]} (g : ∀ B, Good p (K.obj B)) {h : GSp ⥤ ModuleCat.{0} ℤ} (u : h.obj sphere)
    (gen : ∀ Z (M : AddSubgroup (h.obj Z)), (∀ z, h.map z u ∈ M) → ∀ v, v ∈ M)
    (un : ∀ Z (V : Type) [AddCommGroup V] (g : (sphere ⟶ Z) → V), IsDeg g → ∃ φ : h.obj Z →+ V, ∀ z, φ (h.map z u) = g z)
    {I : Type} (z : I → (sphere ⟶ R)) (e : IsEqv (ZMod p) (Sigma.desc z))
    (su : ∀ Z (s : R ⟶ Z), IsEqv (ZMod p) s → ∀ w, ∃ r ∈ AddSubgroup.closure (.range fun i => h.map (z i) u), ∃ y, w = h.map s r + p • y) :
    HasDeg (K.flip.obj sphere) K.flip h R := fun r l => by
  choose φ hφ using fun B x Z => un Z _ (fun z => (K.obj B).map z x)
    ⟨fun f => by
      rw [← mm, ← mm]
      exact congrArg _ (((g B).bij (isEqv_simplex _ 1 sphere)).1 (by rw [mm, mm]; rfl)), fun f => by simp [(g B).diag (X := sphere) (fun _ => ⟨inferInstanceAs (Unique (Option Empty))⟩) base]⟩
  have ex : ∀ {V : Type} [AddCommGroup V] (a b : h.obj R → V), (∀ v w, a (v + w) = a v + a w) → (∀ v w, b (v + w) = b v + b w) →
      (∀ z, a (h.map z u) = b (h.map z u)) → ∀ v, a v = b v := fun a b ha hb => gen R ((AddMonoidHom.mk' a ha).eqLocus (.mk' b hb))
  have nat : ∀ B x Z (f : R ⟶ Z) v, φ B x Z (h.map f v) = (K.obj B).map f (φ B x R v) := fun B x Z f =>
    ex _ _ (by simp) (by simp) fun z => by rw [mm, hφ, hφ, mm]
  have add : ∀ B x y v, φ B (x + y) R v = φ B x R v + φ B y R v := fun B x y => ex _ _ (by simp) (by simp [add_add_add_comm]) (by simp [hφ])
  have smul : ∀ B (c : ℤ_[p]) x v, φ B (c • x) R v = c • φ B x R v := fun B x y => ex _ _ (by simp) (by simp) (by simp [hφ])
  have natB : ∀ B B' (f : B ⟶ B') x v, φ B' ((K.map f).app _ x) R v = (K.map f).app _ (φ B x R v) := fun B B' f x =>
    ex _ _ (by simp) (by simp) (by simp [hφ])
  choose τ hτ using fun B => (g B).desc (coproductIsCoproduct fun _ : I => sphere) e fun i => l (h.map (z i) u)
  have natτ : ∀ B B' (f : B ⟶ B'), (K.map f).app R ≫ τ B' = τ B ≫ (K.map f).app _ := fun B B' f =>
    (((g B).gen (coproductIsCoproduct fun _ : I => sphere)).comp _ ((g B).bij e).2).ext fun i => by
      rw [NatTrans.naturality_assoc, hτ, ← Category.assoc, hτ]; simp
  simp only [Sigma.ι_desc] at hτ
  refine ⟨⟨fun B => ModuleCat.ofHom (⟨⟨fun x => φ B x R r, fun x y => add B x y r⟩, fun c x => smul B c x r⟩ : (K.obj B).obj sphere →ₗ[ℤ_[p]] (K.obj B).obj R),
    fun B B' f => ConcreteCategory.hom_ext _ _ fun x => natB B B' f x r⟩, ⟨τ, natτ⟩, fun Z f s es a => ?_⟩
  obtain ⟨r', m, y, E⟩ : ∃ r' ∈ AddSubgroup.closure (.range fun i => h.map (z i) u), ∃ y, h.map f r = h.map s r' + p ^ a • y := by
    induction a with
    | zero => exact ⟨0, zero_mem _, h.map f r, by simp⟩
    | succ a ih =>
      obtain ⟨r1, m1, y, E⟩ := ih
      obtain ⟨r2, m2, y, rfl⟩ := su Z s es y
      exact ⟨r1 + p ^ a • r2, add_mem m1 (nsmul_mem m2 _), y, by rw [E, map_add, map_nsmul, smul_add, pow_succ, mul_smul, add_assoc]⟩
  suffices ∀ B x v, p ^ a • x = 0 → (K.obj B).map s v = (K.obj B).map f (φ B x R r) → τ B v = l r' • x from ⟨r', y, E, this⟩
  intro B x v hx hv
  have t : p ^ a • φ B x Z y = 0 := gen Z (p ^ a • φ B x Z).ker (fun z => by
    change p ^ a • φ B x Z _ = 0; rw [hφ, ← map_nsmul, hx, map_zero]) y
  rw [← nat, E, map_add, map_nsmul, t, add_zero, nat] at hv
  rw [((g B).bij es).1 hv]
  clear hv E
  induction m using AddSubgroup.closure_induction with
  | mem _ m => obtain ⟨i, rfl⟩ := m; rw [hφ]; exact ConcreteCategory.congr_hom (hτ B i) x
  | zero => simp
  | add _ _ _ _ a b => simp [a, b, add_smul]
  | neg _ _ a => simp [a]

theorem exists_cells {h : GSp ⥤ ModuleCat.{0} ℤ} (k : ℕ → GSp ⥤ ModuleCat.{0} (ZMod p)) (u : h.obj sphere) (ρ : ∀ Z, h.obj Z →+ (k 0).obj Z)
    (gen : ∀ Z (M : AddSubgroup (h.obj Z)), (∀ z, h.map z u ∈ M) → ∀ v, v ∈ M)
    (nat : ∀ {X Y} (f : X ⟶ Y) x, ρ Y (h.map f x) = (k 0).map f (ρ X x)) (su : ∀ Z, Surjective (ρ Z)) (ke : ∀ Z x, ρ Z x = 0 → ∃ y, p • y = x)
    (g : ∀ i, Good p (k i)) (zS : ∀ i, IsZero ((k (i + 1)).obj sphere)) (zR : ∀ i, IsZero ((k (i + 1)).obj R)) :
    ∃ (I : Type) (z : I → (sphere ⟶ R)), (∀ i, IsIso ((k i).map (Sigma.desc z))) ∧
      ∀ Z (s : R ⟶ Z), IsEqv (ZMod p) s → ∀ w, ∃ r ∈ AddSubgroup.closure (.range fun i => h.map (z i) u), ∃ y, w = h.map s r + p • y := by
  have gen' : ∀ Z (M : Submodule (ZMod p) ((k 0).obj Z)), (∀ z, (k 0).map (vert z) (ρ _ u) ∈ M) → ∀ v, v ∈ M := fun Z M hM =>
    (su Z).forall.2 (gen Z (M.toAddSubgroup.comap (ρ Z)) fun z => by simpa [nat, vert_pt] using hM (pt z))
  obtain ⟨I, z, li, sp⟩ : ∃ (I : Type) (z : I → (sphere ⟶ R)), LinearIndependent (ZMod p) (fun i => (k 0).map (z i) (ρ _ u)) ∧
      ∀ M : Submodule (ZMod p) ((k 0).obj R), (∀ i, (k 0).map (z i) (ρ _ u) ∈ M) → ∀ v, v ∈ M := by
    obtain ⟨I, z, -, sp, li⟩ := exists_linearIndependent' (ZMod p) fun z => (k 0).map (vert (Z := R) z) (ρ _ u)
    exact ⟨I, fun i => vert (z i), li, fun M hM => gen' R M
      (Set.range_subset_iff.1 (Submodule.span_le.1 (sp.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 hM)))))⟩
  have G := fun i => (g i).gen (coproductIsCoproduct fun _ : I => sphere)
  refine ⟨I, z, ?_, fun Z s e w => ?_⟩
  · rintro (_ | n)
    · let b := fun i => (k 0).map (Sigma.ι (fun _ : I => sphere) i) (ρ _ u)
      have hb : ∀ i, (k 0).map (Sigma.desc z) (b i) = (k 0).map (z i) (ρ _ u) := fun i => by rw [mm, Sigma.ι_desc]
      refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨LinearMap.injective_of_linearIndependent (f := ((k 0).map (Sigma.desc z)).hom) (v := b) ?_
        (by rw [← funext hb] at li; exact li), sp (LinearMap.range ((k 0).map (Sigma.desc z)).hom) fun i => ⟨_, hb i⟩⟩
      refine Submodule.eq_top_iff'.2 (G 0 _ fun i => gen' _ ((Submodule.span _ (.range b)).comap ((k 0).map (Sigma.ι (fun _ : I => sphere) i)).hom) fun o => ?_)
      obtain rfl | rfl : o = pt (toUnit _ ≫ base) ∨ o = pt (𝟙 _) := by rcases o with _ | _; exacts [.inl rfl, .inr rfl]
      · simp [vert_pt, (g 0).null]
      · rw [vert_pt, (k 0).map_id]; exact Submodule.subset_span ⟨i, rfl⟩
    · have := subsingleton_of_forall_eq 0 (G (n + 1) ⊥ fun i x => by
        rw [(ModuleCat.subsingleton_of_isZero (zS n)).elim x 0]; simp)
      exact (ModuleCat.isZero_of_subsingleton _).isIso (zR n) _
  · obtain ⟨v, hv⟩ := ((g 0).bij e).2 (ρ Z w)
    obtain ⟨r, m, hr : ρ R r = v⟩ := sp (AddSubgroup.toZModSubmodule p ((AddSubgroup.closure (.range fun i => h.map (z i) u)).map (ρ R)))
      (fun i => ⟨_, AddSubgroup.subset_closure ⟨i, rfl⟩, nat _ _⟩) v
    obtain ⟨y, hy⟩ := ke Z (w - h.map s r) (by rw [map_sub, nat, hr, hv, sub_self])
    exact ⟨r, m, y, by rw [hy, add_sub_cancel]⟩

theorem good_H (i) : Good p (H (ZMod p) i) :=
  ⟨fun e => (isEqv_iff_isIso _ _).1 e i, ModuleCat.subsingleton_of_isZero (acyclic_point _ i), fun c => gen_of_preserves _ c⟩

theorem deg_zero {K : SSet.{0} ⥤ GSp ⥤ ModuleCat.{0} ℤ_[p]} (g : ∀ B, Good p (K.obj B)) (zR : ∀ i, IsZero ((H (ZMod p) (i + 1)).obj R)) :
    HasDeg (K.flip.obj sphere) K.flip (H ℤ 0) R := by
  obtain ⟨u, hu⟩ := exists_one ℤ
  have gen : ∀ Z (M : AddSubgroup ((H ℤ 0).obj Z)), (∀ z, (H ℤ 0).map z u ∈ M) → ∀ v, v ∈ M := fun Z M =>
    (hu Z).1 (@Submodule.mk ℤ _ _ _ ((H ℤ 0).obj Z).isModule M.toAddSubmonoid fun c x hx =>
      (congrArg (· ∈ M) (int_smul_eq_zsmul ((H ℤ 0).obj Z).isModule c x)).mpr (M.zsmul_mem hx c))
  obtain ⟨I, z, e, su⟩ := exists_cells (H (ZMod p)) u (red p 0) gen (red_map p 0) (fun Z => (bockstein_sequence p Z).1) (fun Z => ((bockstein_sequence p Z).2 0).1)
    good_H (isZero_sphere _) zR
  exact zero_abs g u gen (fun Z V _ => (hu Z).2 V) z ((isEqv_iff_isIso _ _).2 e) su

theorem bij_of_eqv (z : IsZero ((H ℤ 0).obj R)) {s : R ⟶ Z} (e : IsEqv (ZMod p) s) : Bijective fun x : (H ℤ 0).obj Z => p • x := by
  have z := ModuleCat.subsingleton_of_isZero z
  have s1 := ((bockstein_sequence p R).2 0).2.2 fun _ _ => z.elim _ _
  have s2 := ((bockstein_sequence p Z).2 0).2.1 fun w => by
    obtain ⟨w, rfl⟩ := ((good_H _).bij e).2 w
    obtain ⟨w, rfl⟩ := s1 w
    exact ⟨_, red_map p _ s w⟩
  refine ⟨fun x y h => sub_eq_zero.1 (s2 _ (by rw [smul_sub]; exact sub_eq_zero.2 h)), fun x => ((bockstein_sequence p Z).2 0).1 x ?_⟩
  obtain ⟨w, hw⟩ := ((good_H _).bij e).2 (red p 0 Z x)
  obtain ⟨w, rfl⟩ := (bockstein_sequence p R).1 w
  rw [← hw, z.elim w 0, map_zero, map_zero]

variable (S : StableTheory p)

theorem nonempty_smash_suspension_iso (j : ℤ) : Nonempty ((sm S j).flip ≅ susp 1 ⋙ (sm S (j + 1)).flip) := by
  have ex := exists_δ S j (SSet.boundary 1).ι
  have g := good_smash_obj S j
  have g' := good_smash_obj S (j + 1)
  rw [susp]
  generalize sm S j = K, sm S (j + 1) = K', smashPair (SSet.boundary 1).ι = T at ex g g' ⊢
  obtain ⟨δ, nX, nB, ex⟩ := ex
  have w : ∀ X i, ends X i ≫ cst.map (SSet.boundary 1).ι ▷ X ≫ snd _ _ = 𝟙 X := fun _ _ => rfl
  have inj : ∀ B X, Injective (δ B X) := fun B X => (ex B X).2 fun v =>
    ⟨(K'.obj B).map (ends X 0) ((K'.obj B).map (snd _ _) v), ((g' B).bij (isEqv_simplex _ 1 X)).1 (by rw [mm, mm, w]; simp)⟩
  have m := fun B X => (ModuleCat.mono_iff_injective _).2 (inj B X)
  choose a ha using fun B X => (g B).ker_fold (ends_colimit X) _ (isEqv_simplex _ 1 X) (w X) (δ B X) (inj B X) (ex B X).1
  have n1 : ∀ X B B' (f : B ⟶ B'), (K.map f).app X ≫ (a B' X).hom = (a B X).hom ≫ (K'.map f).app _ := fun X B B' f => by
    rw [← cancel_mono (δ B' X), Category.assoc, Category.assoc, ← nB, ha, reassoc_of% ha]; simp
  have n2 : ∀ B X Y (f : X ⟶ Y), (K.obj B).map f ≫ (a B Y).hom = (a B X).hom ≫ (K'.obj B).map (T.map f) := fun B X Y f => by
    rw [← cancel_mono (δ B Y), Category.assoc, Category.assoc, ← nX, ha, reassoc_of% ha]
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, ← Functor.map_comp]; rfl
  exact ⟨NatIso.ofComponents (fun X => NatIso.ofComponents (a · X) (n1 X _ _)) fun f => NatTrans.ext (funext fun B => n2 B _ _ f)⟩

theorem exists_cmp {C : Type*} [Category* C] {F G : GSp ⥤ C} {T Q Ω : GSp ⥤ GSp} (q : 𝟭 _ ⟶ Q) (ε : Ω ⋙ T ⟶ Q) (e : F ≅ T ⋙ G)
    (h : ∀ X, IsIso (G.map (q.app X))) : ∃ α : Ω ⋙ F ⟶ G, ∀ X, IsIso (G.map (ε.app X)) → IsIso (α.app X) := by
  have i : G ≅ Q ⋙ G := NatIso.ofComponents (fun X => asIso (G.map (q.app X))) fun f => (Functor.whiskerRight q G).naturality f
  exact ⟨Functor.whiskerLeft Ω e.hom ≫ Functor.whiskerRight ε G ≫ i.inv, fun X _ =>
    (e.app (Ω.obj X) ≪≫ asIso (G.map (ε.app X)) ≪≫ (i.app X).symm).isIso_hom⟩

theorem main (N : ℕ) (R : GSp) (hc : ∀ i < N, IsZero ((H ℤ i).obj R)) (hm : ∀ i, N < i → IsZero ((H (ZMod p) i).obj R)) :
    ∃ j, HasDeg ((sm S 0).flip.obj sphere) (sm S j).flip (H ℤ N) R := by
  induction N generalizing R with
  | zero => exact ⟨0, deg_zero (good_smash_obj S 0) fun i => hm _ i.succ_pos⟩
  | succ N ih =>
    obtain ⟨Q, Ω, q, ε, _, L⟩ := exists_loop
    have z := hc 0 N.succ_pos
    have eR : IsEqv ℤ (ε.app R) := (L R).2.2.2 0 (have := ModuleCat.subsingleton_of_isZero z; bijective_of_subsingleton _)
    have eZ := fun Z (s : R ⟶ Z) (e : IsEqv (ZMod p) s) => (L Z).2.2.2 p (bij_of_eqv z e)
    have qp := fun X => (L X).1.of_algebra ℤ (ZMod p)
    have ep := eR.of_algebra ℤ (ZMod p)
    choose β hβ using fun i => exists_cmp q ε (HSuspIso ℤ 1 i).symm fun X => (isEqv_iff_isIso _ _).1 (L X).1 _
    choose γ hγ using fun i => exists_cmp q ε (HSuspIso (ZMod p) 1 i).symm fun X => (good_H _).iso (qp X)
    have iβ := fun i => hβ i R ((isEqv_iff_isIso _ _).1 eR _)
    have iγ := fun i => hγ i R ((good_H _).iso ep)
    obtain ⟨j, d⟩ := ih (Ω.obj R) (fun i _ => (hc (i + 1) (by omega)).of_iso (asIso ((β i).app R)))
      fun i _ => (hm (i + 1) (by omega)).of_iso (asIso ((γ i).app R))
    have iS : ∀ {X Y} {f : X ⟶ Y}, IsEqv (ZMod p) f → IsIso ((sm S (j + 1)).flip.map f) := fun e =>
      (NatTrans.isIso_iff_isIso_app _).2 fun B => (good_smash_obj S _ B).iso e
    obtain ⟨α, hα⟩ := exists_cmp q ε (nonempty_smash_suspension_iso S j).some fun X => iS (qp X)
    refine ⟨j + 1, HasDeg.push (fun r l => ?_) α (β N) (iβ N) (hα R (iS ep)) fun Z s e => hα Z (iS (eZ Z s e))⟩
    obtain ⟨σ, τ, d⟩ := d r l
    refine ⟨σ, τ, fun Z f s e => d _ (Ω.map f) (Ω.map s) ((isEqv_iff_isIso _ _).2 fun i => ?_)⟩
    have := hγ i Z ((good_H _).iso (eZ Z s e))
    have := (good_H (i + 1)).iso e
    have := IsIso.of_isIso_fac_right ((γ i).naturality s)
    exact this
end ArtinAllFields.GammaSpaceModel.Dual.DegreeExistence
