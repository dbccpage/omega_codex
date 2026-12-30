import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison.AugmentedKoszul
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsIsogeny
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.KoszulBaseChange
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.ChartFlagComparison
open CategoryTheory Limits MonoidalCategory _root_.ArtinAllFields.Cx Function
variable {R ι G : Type} [CommRing R] [Group G] {u : R} {b n : ℕ}

theorem tot_upto {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] (Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R) [Φ.Additive] {A B C : CochainComplex 𝒞 ℤ} (α : A ⟶ B) (β : B ⟶ C) (bd : Within b B)
    (h : ∀ a j z, ((Φ.map (β.f a)).f j).hom z = 0 → ∃ w, u • z = ((Φ.map (α.f a)).f j).hom w) (n z) (hz : (((tot Φ).map β).f n).hom z = 0) :
    ∃ w, u • z = (((tot Φ).map α).f n).hom w := by
  have (V : CochainComplex 𝒞 ℤ) (a) : ∃ q, totOf Φ V a (n - a) n ≫ q = 𝟙 _ ∧ ∀ a' ≠ a, totOf Φ V a' (n - a') n ≫ q = 0 :=
    ⟨totDesc Φ n fun a' j => if e : a' = a ∧ j = n - a then eqToHom (by rw [e.1, e.2]) else 0, by simp [totOf_desc], fun _ h => by simp [totOf_desc, h]⟩
  choose q q₁ q₀ using this
  have ex {M} {f g : ((tot Φ).obj B).X n ⟶ M} (h : ∀ a, totOf Φ B a (n - a) n ≫ f = totOf Φ B a _ n ≫ g) : f = g :=
    tot_ext fun a j e => by obtain rfl := eq_sub_of_add_eq' e; exact h a
  have nat (a) : q B a ≫ (Φ.map (β.f a)).f _ = ((tot Φ).map β).f n ≫ q C a := ex fun a' => by
    rw [totOf_map_assoc, ← Category.assoc]
    rcases eq_or_ne a' a with rfl | ne
    · simp [q₁]
    · simp [q₀ _ _ _ ne]
  have sum : 𝟙 _ = ∑ a ∈ Finset.Icc (-b : ℤ) b, q B a ≫ totOf Φ B a _ n := ex fun a => by
    rw [Preadditive.comp_sum, Finset.sum_eq_single a (fun c _ ne => by simp [reassoc_of% q₀ B _ _ ne.symm])
      fun m => (Tot.isZero_obj (bd a (by rw [Finset.mem_Icc] at m; omega))).eq_of_src _ _, reassoc_of% q₁, Category.comp_id]
  choose w hw using fun a => h a _ ((q B a).hom z) (by simpa [hz] using congr($(nat a).hom z))
  refine ⟨∑ a ∈ Finset.Icc (-b : ℤ) b, (totOf Φ A a _ n).hom (w a), congr(u • $(sum).hom z).trans ?_⟩
  rw [ModuleCat.hom_sum, LinearMap.sum_apply, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ← map_smul, hw]
  exact congr($(totOf_map (Φ := Φ) (a := a) (b := n - a) (n := n) α).hom (w a)).symm

abbrev tensNat {M P : Rep.{0} R G} (φ : M ⟶ P) : onComplexes (tensorRight M) ⟶ onComplexes (tensorRight P) := NatTrans.mapHomologicalComplex ((tensoringRight _).map φ) _

def tens (V : RepCochainComplex R G) : Rep.{0} R G ⥤ RepCochainComplex R G where
  obj M := (onComplexes (tensorRight M)).obj V
  map φ := (tensNat φ).app V
  map_id M := HomologicalComplex.hom_ext _ _ fun k => (tensorLeft (V.X k)).map_id M
  map_comp f g := HomologicalComplex.hom_ext _ _ fun k => (tensorLeft (V.X k)).map_comp f g

instance (V : RepCochainComplex R G) : (tens V).Additive := ⟨fun {_ _ f g} => HomologicalComplex.hom_ext _ _ fun k => (tensorLeft (V.X k)).map_add (f := f) (g := g)⟩
instance (V : RepCochainComplex R G) : (tens V).Linear R := ⟨fun f r => HomologicalComplex.hom_ext _ _ fun k => (tensorLeft (V.X k)).map_smul r f⟩

theorem within_one (M : Rep.{0} R G) : Within b (one.obj M) := fun _ l => HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)

theorem isog_swap (Φ : Rep.{0} R G ⥤ ArtinAllFields.OperatorCalculus.Cx R) [Φ.Additive] (F : Rep.{0} R G ⥤ RepCochainComplex R G) [F.Additive] {M P} {U : ι → (M ⟶ M)} {g : M ⟶ P} {c z l}
    (h : Isog u ((tot (F ⋙ tot Φ)).map (Aug.cones (Z := ⟨one.obj M, fun a => one.map (U a), c⟩) ⟨one.map g, z⟩ l).1))
    {U'} (e : ∀ a, U' a = F.map (U a)) (c' z') : Isog u ((tot Φ).map (Aug.cones (Z := ⟨F.obj M, U', c'⟩) ⟨F.map g, z'⟩ l).1) := by
  obtain rfl := funext e
  exact (Aug.isog_tot ..).2 (Aug.isog_congr _ ((Aug.isog_tot ..).1 h) ((totOne (F ⋙ tot Φ)).app M) ((totOne (F ⋙ tot Φ)).app P)
    (fun a => (totOne (F ⋙ tot Φ)).hom.naturality (U a)) ((totOne (F ⋙ tot Φ)).hom.naturality g))

variable {N N' : ℕ} {K : Type} [Field K] [NumberField K] {T T' : Set (Pl K)} {Φ : Rep.{0} R (GA K N) ⥤ ArtinAllFields.OperatorCalculus.Cx R} {M P : Rep.{0} R (GA K N)}

theorem isAt_of (h : IsMod T M) : IsAt T M := ⟨h.1, h.3⟩

theorem isMod_mono (h : IsMod T M) (le : T ⊆ T') : IsMod T' M := ⟨h.1, h.2, fun g => by rw [← h.3, ArtinAllFields.Cx.part_part, Set.inter_eq_left.2 le, h.3]⟩

theorem isSmoothRep_tensor [TopologicalSpace G] {M P : Rep.{0} R G} (h : IsSmoothRep M) (k : IsSmoothRep P) : IsSmoothRep (M ⊗ P) := fun v => by
  change ∀ᶠ g in nhds 1, TensorProduct.map (M.ρ g) (P.ρ g) v = v
  induction v using TensorProduct.induction_on with
  | zero => exact .of_forall fun _ => map_zero _
  | tmul x y => exact ((h x).and (k y)).mono fun _ e => congrArg₂ (· ⊗ₜ[R] ·) e.1 e.2
  | add x y a b => exact (a.and b).mono fun _ e => (map_add _ x y).trans (congrArg₂ (· + ·) e.1 e.2)

theorem isAt_tensor (h : IsAt T M) (k : IsAt T P) : IsAt T (M ⊗ P) := ⟨isSmoothRep_tensor h.1 k.1, fun g => congrArg₂ TensorProduct.map (h.2 g) (k.2 g)⟩

theorem isMod_tensor (h : IsMod T M) (k : IsMod T P) : IsMod T (M ⊗ P) :=
  have := h.2; have := k.2
  ⟨isSmoothRep_tensor h.1 k.1, inferInstanceAs (Module.Free R (TensorProduct R M P)), (isAt_tensor (isAt_of h) (isAt_of k)).2⟩

theorem isMod_one (h : IsMod T M) (k) : IsMod T ((one.obj M).X k) := by
  rcases eq_or_ne k 0 with rfl | n; exact h
  have := An.KosBC.subsingleton M n
  exact ⟨fun _ => .of_forall fun _ => Subsingleton.elim .., inferInstance, fun _ => Subsingleton.elim ..⟩

open An.KosBC in
theorem isMod_cone {V : RepCochainComplex R (GA K N)} (h : ∀ k, IsMod T (V.X k)) (f : V ⟶ V) (k) : IsMod T ((CochainComplex.mappingCone f).X k) := by
  obtain ⟨s, _, t⟩ := h (k + 1)
  obtain ⟨s', _, t'⟩ := h k
  exact ⟨(E f k).surjective.forall.2 fun v => ((s v.1).and (s' v.2)).mono fun g h => by rw [ρ_E, h.1, h.2], .of_equiv (E f k),
    fun g => LinearMap.ext ((E f k).surjective.forall.2 fun v => by rw [ρ_E, ρ_E, t, t'])⟩

theorem isMod_cones (Z : Kos ι (Rep.{0} R (GA K N))) (h : ∀ k, IsMod T (Z.C.X k)) (l) : ∀ k, IsMod T (((Kos.cones l).obj Z).C.X k) := by
  induction l with
  | nil => exact h
  | cons a l ih => exact isMod_cone ih (((Kos.cones l).obj Z).U a)

variable (h : IsEx T Φ)
include h

theorem isEx_comp (F : Rep.{0} R (GA K N') ⥤ Rep.{0} R (GA K N)) [F.Linear R] (md : ∀ V, IsMod T' V → IsMod T (F.obj V)) (at_ : ∀ V, IsAt T' V → IsAt T (F.obj V))
    (ex : ∀ {U V W : Rep.{0} R (GA K N')} (f : U ⟶ V) (g : V ⟶ W), IsSmoothRep U → IsSmoothRep V → Exact f.hom g.hom → Exact (F.map f).hom (F.map g).hom) : IsEx T' (F ⋙ Φ) :=
  ⟨have := h.linear; inferInstance, fun _ => h.nonpos _, fun V m => h.free _ (md V m), fun f g a b c e => h.exact _ _ (at_ _ a) (at_ _ b) (at_ _ c) (ex f g a.1 b.1 e)⟩

theorem isEx_left (m : IsMod T M) : IsEx T (tensorLeft M ⋙ Φ) := have := m.2
  isEx_comp h _ (fun _ => isMod_tensor m) (fun _ => isAt_tensor (isAt_of m)) fun f g _ _ e => Module.Flat.lTensor_exact M (f := f.hom.toLinearMap) (g := g.hom.toLinearMap) e

theorem isEx_right (m : IsMod T M) : IsEx T (tensorRight M ⋙ Φ) := have := m.2
  isEx_comp h _ (fun _ k => isMod_tensor k m) (fun _ k => isAt_tensor k (isAt_of m)) fun f g _ _ e => Module.Flat.rTensor_exact M (f := f.hom.toLinearMap) (g := g.hom.toLinearMap) e

theorem isog_tens [Φ.Additive] {V A A' : RepCochainComplex R (GA K N)} (bv : Within b V) (mv : ∀ i, IsMod T (V.X i)) {f : A ⟶ A'} (q : IsIsogenyQuasiIsoUpToScalar u f) (bd : Within n A) (bd' : Within n A')
    (md : ∀ i, IsMod T (A.X i)) (md' : ∀ i, IsMod T (A'.X i)) : Isog (u ^ (4 * n + 4)) ((tot (tens V ⋙ tot Φ)).map f) := by
  suffices ∀ (Ψ : Rep.{0} R (GA K N) ⥤ ArtinAllFields.OperatorCalculus.Cx R) [Ψ.Additive], (∀ M, IsMod T M → ∀ j, Module.Projective R ((Ψ.obj M).X j)) →
      (∀ {A B C}, IsAt T A → IsAt T B → IsAt T C → ∀ (α : A ⟶ B) (β : B ⟶ C), (∀ z, β.hom z = 0 → ∃ w, u • z = α.hom w) →
        ∀ j z, ((Ψ.map β).f j).hom z = 0 → ∃ w, u • z = ((Ψ.map α).f j).hom w) → Isog (u ^ (4 * n + 4)) ((tot Ψ).map f) by
    refine this _ (fun M m => ?_) fun a b c α β e => tot_upto Φ ((tens V).map α) ((tens V).map β) (fun i l => (tensorRight _).map_isZero (bv i l))
      fun i => ExactFreeChains.exact_upto (isEx_left h (mv i)) a b c e
    have pr {V} (m : IsMod T V) (j) : Projective ((Φ.obj V).X j) := by have := h.free V m j; infer_instance
    have (i j : ℤ) : Projective ((((onComplexes Φ).obj ((tens V).obj M)).X i).X j) := pr (isMod_tensor (mv i) m) j
    exact ExactFreeChains.projective_total ((onComplexes Φ).obj ((tens V).obj M))
  intro Ψ _ pr ex
  have pr {V} (m : IsMod T V) (j) : Projective ((Ψ.obj V).X j) := by have := pr V m j; infer_instance
  have (i j : ℤ) : Projective ((((onComplexes Ψ).obj A).X i).X j) := pr (md i) j
  have (i j : ℤ) : Projective ((((onComplexes Ψ).obj A').X i).X j) := pr (md' i) j
  have z {V} (z : IsZero V) (j) (y : (Ψ.obj V).X j) : y = 0 := congr(($((Ψ.map_isZero z).eq_of_src (𝟙 _) 0).f j).hom y)
  have a (i j) : IsAt T (A.X i ⊞ A'.X j) := ExactFreeChains.isAt_biprod (isAt_of (md i)) (isAt_of (md' j))
  refine ExactFreeChains.isog_total ((onComplexes Ψ).map f) u (fun i l => z (bd i l)) (fun i l => z (bd' i l)) fun i j => ?_
  have r (Ψ : Rep.{0} R (GA K N) ⥤ ModuleCat.{0} R) [Ψ.Additive] := ExactFreeChains.row_iff Ψ (A.d i (i + 1)) (A.d _ (i + 1 + 1)) (A'.d (i - 1) i) (A'.d i (i + 1)) (f.f _) (f.f _) u
  exact (r (Ψ ⋙ HomologicalComplex.eval _ _ j)).2 (ex (a _ _) (a _ _) (a _ _) _ _ ((r (forget₂ _ _)).1 (q i)) j)

end ArtinAllFields.EF.Sh.ChartFlagComparison
