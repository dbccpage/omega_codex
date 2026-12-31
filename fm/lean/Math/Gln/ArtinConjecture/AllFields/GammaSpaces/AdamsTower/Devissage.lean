import Gln.ArtinConjecture.AllFields.GammaSpaces.AdamsTower.Tower
open CategoryTheory Limits Pretriangulated Triangulated HomologicalComplex AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.AdamsTower
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {B : Type*} [Category* B] [Abelian B]

def pathComplexObj (K : ChainComplex B ℕ) : ℕ → B
  | 0 => K.X 1
  | n + 1 => K.X (n + 1) ⊞ K.X (n + 2)

def pathComplexDiff (K : ChainComplex B ℕ) : ∀ n, pathComplexObj K (n + 1) ⟶ pathComplexObj K n
  | 0 => biprod.fst
  | _ + 1 => biprod.fst ≫ biprod.inr

def pathComplexProj (K : ChainComplex B ℕ) : ∀ n, pathComplexObj K n ⟶ K.X n
  | 0 => K.d 1 0
  | _ + 1 => biprod.desc (𝟙 _) (K.d _ _)

lemma exists_path (K : ChainComplex B ℕ) (h : K.ExactAt 0) : ∃ (P : ChainComplex B ℕ) (f : P ⟶ K), Epi f ∧ ∀ i, P.ExactAt i := by
  let P : ChainComplex B ℕ := .of (pathComplexObj K) (pathComplexDiff K) (by rintro (_ | n) <;> simp [pathComplexDiff])
  have hd (n : ℕ) : P.d (n + 1) n = pathComplexDiff K n := by simp [P]
  refine ⟨P, ⟨pathComplexProj K, ?_⟩, epi_of_epi_f _ ?_, ?_⟩
  · rintro _ n rfl
    rw [hd]
    rcases n with _ | n <;> apply biprod.hom_ext' <;> simp [pathComplexDiff, pathComplexProj]
    rfl
  · rintro (_ | n)
    · exact ((K.exactAt_iff' 1 0 0 (by simp) (by simp)).1 h).epi_f (K.shape 0 0 (by simp))
    · exact epi_of_epi_fac (biprod.inl_desc (𝟙 _) _)
  · rintro (_ | n)
    · rw [P.exactAt_iff_exact_up_to_refinements (0 + 1) 0 0 (by simp) (by simp), hd]
      exact fun A x _ => ⟨A, 𝟙 A, inferInstance, biprod.lift x 0, (Category.id_comp _).trans (biprod.lift_fst _ _).symm⟩
    · rw [P.exactAt_iff_exact_up_to_refinements (n + 1 + 1) (n + 1) n (by simp) (by simp), hd, hd]
      intro A (x : A ⟶ K.X (n + 1) ⊞ K.X (n + 2)) hx
      have : x ≫ biprod.fst = 0 := by
        rcases n with _ | n
        · exact hx
        · exact zero_of_comp_mono biprod.inr ((Category.assoc _ _ _).trans hx)
      exact ⟨A, 𝟙 A, inferInstance, x ≫ biprod.snd ≫ biprod.inl, by apply biprod.hom_ext <;> simp [pathComplexDiff, this]⟩

lemma exists_toSingle (K : ChainComplex B ℕ) :
    ∃ f : K ⟶ (ChainComplex.single₀ B).obj (K.opcycles 0), Epi f ∧ Mono (homologyMap f 0) := by
  obtain ⟨f, hf⟩ : ∃ f : K ⟶ (ChainComplex.single₀ B).obj (K.opcycles 0), f.f 0 = K.pOpcycles 0 :=
    ⟨(K.toSingle₀Equiv _).symm ⟨K.pOpcycles 0, by simp⟩, by simp⟩
  refine ⟨f, epi_of_epi_f _ ?_, ?_⟩
  · rintro (_ | n)
    · rw [hf]; exact inferInstanceAs (Epi (K.pOpcycles 0))
    · exact (isZero_single_obj_X (.down ℕ) 0 (K.opcycles 0) (n + 1) (by simp)).epi _
  · rw [mono_homologyMap_iff_up_to_refinements f 1 0 0 (by simp) (by simp)]
    intro A x _ y hy
    exact (K.comp_pOpcycles_eq_zero_iff_up_to_refinements x 1 (by simp)).1 (by simpa [hf] using hy)

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

structure IsExact (Ψ : B ⥤ DerivedCategory A) : Prop where
  tri {S : ShortComplex B} : S.ShortExact → ∃ δ, Triangle.mk (Ψ.map S.f) (Ψ.map S.g) δ ∈ distTriang _
  le (K : B) : (Ψ.obj K).IsLE 0

lemma kerSES {K L : B} (f : K ⟶ L) [Epi f] : (ShortComplex.mk _ _ (kernel.condition f)).ShortExact :=
  ⟨ShortComplex.exact_kernel f⟩

section
variable {Ψ : ChainComplex B ℕ ⥤ DerivedCategory A} [Ψ.PreservesZeroMorphisms] (h : IsExact Ψ)
  (hq : ∀ {K L} (f : K ⟶ L), QuasiIso f → IsIso (Ψ.map f))
include h hq

lemma IsExact.step {K L : ChainComplex B ℕ} (f : K ⟶ L) [Epi f] [Mono (homologyMap f 0)] (hL : ∀ i, L.ExactAt (i + 1)) :
    ∃ K' : ChainComplex B ℕ, (∀ i, Nonempty (K.homology (i + 1) ≅ K'.homology i)) ∧
      Nonempty (Ψ.obj (kernel f) ≅ (Ψ.obj K')⟦(1 : ℤ)⟧) := by
  have hS := kerSES f
  have (i : ℕ) : Mono (homologyMap (kernel.ι f) i) := (hS.homology_exact₁ (i + 1) i rfl).mono_g ((hL i).isZero_homology.eq_of_src _ _)
  have (i : ℕ) : Epi (homologyMap (kernel.ι f) (i + 1)) := (hS.homology_exact₂ (i + 1)).epi_f ((hL i).isZero_homology.eq_of_tgt _ _)
  have (i : ℕ) := isIso_of_mono_of_epi (homologyMap (kernel.ι f) (i + 1))
  obtain ⟨P, g, _, hP⟩ := exists_path (kernel f) ((exactAt_iff_isZero_homology _ _).2
    (IsZero.of_mono_eq_zero (homologyMap (kernel.ι f) 0 ≫ homologyMap f 0) (by rw [← homologyMap_comp]; simp)))
  obtain ⟨δ, hδ⟩ := h.tri (kerSES g)
  have := hq (0 : P ⟶ P) ⟨fun i => (quasiIsoAt_iff_exactAt _ _ (hP i)).2 (hP i)⟩
  have : IsIso δ := (Triangle.isZero₂_iff_isIso₃ _ hδ).1 (IsZero.of_mono_eq_zero (Ψ.map (0 : P ⟶ P)) (Ψ.map_zero _ _) :)
  exact ⟨kernel g, fun i => ⟨(asIso (homologyMap (kernel.ι f) (i + 1))).symm ≪≫
    (kerSES g).δIso (i + 1) i rfl (hP _).isZero_homology (hP _).isZero_homology⟩, ⟨asIso δ⟩⟩

variable [HasLimitsOfShape (Discrete ℕ) A] [HasExactLimitsOfShape (Discrete ℕ) A]

lemma IsExact.van (Z : DerivedCategory A) (a : ℤ) (K : ChainComplex B ℕ)
    (hK : ∀ i, Van Z ((ChainComplex.single₀ B ⋙ Ψ).obj (K.homology i)) a) : Van Z (Ψ.obj K) a := by
  refine van_of_devissage (fun M => ∃ K : ChainComplex B ℕ, Ψ.obj K = M ∧ ∀ i, Van Z ((ChainComplex.single₀ B ⋙ Ψ).obj (K.homology i)) a)
    Z a ?_ ?_ _ ⟨K, rfl, hK⟩
  · rintro _ ⟨K, rfl, -⟩; exact h.le K
  rintro _ ⟨K, rfl, hK⟩
  obtain ⟨f, _, _⟩ := exists_toSingle K
  obtain ⟨δ, hδ⟩ := h.tri (kerSES f)
  obtain ⟨K', e, e'⟩ := h.step hq f fun i => ChainComplex.exactAt_succ_single_obj _ i
  exact ⟨_, hδ, rfl, (hK 0).iso ((ChainComplex.single₀ B ⋙ Ψ).mapIso K.isoHomologyι₀), _,
    ⟨K', rfl, fun i => (hK (i + 1)).iso (Functor.mapIso _ (e i).some)⟩, e'⟩

lemma IsExact.fib {K L : ChainComplex B ℕ} (f : K ⟶ L) [Epi f] [Mono (homologyMap f 0)] (hL : ∀ i, L.ExactAt (i + 1))
    (N : DerivedCategory A) (hK : ∀ i Z a, Van Z N a → Van Z ((ChainComplex.single₀ B ⋙ Ψ).obj (K.homology i)) a) :
    Fib DerivedCategory.TStructure.t (Ψ.map f) N 1 := by
  obtain ⟨δ, hδ⟩ := h.tri (kerSES f)
  obtain ⟨K', e, ⟨e'⟩⟩ := h.step hq f hL
  have := h.le K'
  have := DerivedCategory.TStructure.t.isLE_shift (Ψ.obj K') 0 1 (-1)
  exact ⟨_, _, δ, hδ, DerivedCategory.TStructure.t.isLE_of_iso e'.symm _, fun Z a hv =>
    ((h.van hq Z a K' fun i => (hK (i + 1) Z a hv).iso (Functor.mapIso _ (e i).some)).shift 1 _ (by omega)).iso e'.symm⟩
end

lemma Van.sigma (G : B ⥤ DerivedCategory A) [G.Additive] {Z : DerivedCategory A} {a : ℤ} {V : B} (h : Van Z (G.obj V) a) (k : ℕ) :
    Van Z (G.obj (∐ fun _ : Fin k => V)) a := by
  have : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  refine Van.iso (fun n hn φ => ?_) (G.mapIso (biproduct.isoCoproduct fun _ : Fin k => V))
  have e : φ = φ ≫ (G.map (𝟙 _))⟦n⟧' := by simp
  rw [e, ← biproduct.total, Functor.map_sum, Functor.map_sum, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, h n hn (φ ≫ _), zero_comp]

lemma exists_quasiIso_alternatingFaceMapComplex_const (V : B) :
    ∃ f : (alternatingFaceMapComplex B).obj ((Functor.const _).obj V) ⟶ (ChainComplex.single₀ B).obj V, QuasiIso f :=
  ⟨_, (SimplicialObject.Augmented.ExtraDegeneracy.const V).homotopyEquiv.quasiIso_hom⟩

variable [HasLimitsOfShape (Discrete ℕ) A] [HasExactLimitsOfShape (Discrete ℕ) A]

theorem IsExact.fib_simplicial {Φ : SimplicialObject B ⥤ DerivedCategory A} [Φ.Additive] (h : IsExact Φ)
    (hq : ∀ {K L} (f : K ⟶ L), QuasiIso ((alternatingFaceMapComplex B).map f) → IsIso (Φ.map f))
    {F : SimplicialObject B} {V : B} (ε : F ⟶ (Functor.const _).obj V) (hε : ∀ n, Epi (ε.app n)) (hV : ∀ e : V ⟶ V, Epi e → Mono e)
    (hF : ∀ i, ∃ a : ℕ, (i = 0 → a = 1) ∧ Nonempty (((alternatingFaceMapComplex B).obj F).homology i ≅ ∐ fun _ : Fin a => V)) :
    Fib DerivedCategory.TStructure.t (Φ.map ε) (Φ.obj ((Functor.const _).obj V)) 1 := by
  obtain ⟨E, j, hj⟩ : ∃ (E : SimplicialObject B ≌ ChainComplex B ℕ) (j : E.functor ⟶ alternatingFaceMapComplex B), ∀ X, QuasiIso (j.app X) :=
    ⟨Abelian.DoldKan.equivalence, inclusionOfMooreComplex B, fun X =>
      (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := X)).quasiIso_hom⟩
  have h' : IsExact (E.inverse ⋙ Φ) := ⟨fun hS => h.tri (hS.map_of_exact E.inverse), fun _ => h.le _⟩
  have hq' {K L} (f : K ⟶ L) (hf : QuasiIso f) : IsIso ((E.inverse ⋙ Φ).map f) := hq _ <| by
    rw [← quasiIso_iff_comp_left (j.app _), ← j.naturality, quasiIso_iff_comp_right, E.fun_inv_map]
    infer_instance
  have (X : SimplicialObject B) : IsIso ((Functor.whiskerRight j (E.inverse ⋙ Φ)).app X) := hq' _ (hj X)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight j (E.inverse ⋙ Φ))
  have e : alternatingFaceMapComplex B ⋙ E.inverse ⋙ Φ ≅ Φ :=
    (asIso (Functor.whiskerRight j (E.inverse ⋙ Φ))).symm ≪≫ E.funInvIdAssoc Φ
  choose c hc using exists_quasiIso_alternatingFaceMapComplex_const (B := B)
  have (n : ℕ) : Epi (((alternatingFaceMapComplex B).map ε).f n) := hε _
  have := epi_of_epi_f _ this
  have : Epi (homologyMap ((alternatingFaceMapComplex B).map ε) 0) := epi_homologyMap_of_epi_of_not_rel _ _ (by simp)
  have : Mono (homologyMap ((alternatingFaceMapComplex B).map ε) 0) := by
    obtain ⟨a, ha, ⟨u⟩⟩ := hF 0
    obtain rfl := ha rfl
    have u' : _ ≅ V := u ≪≫ coproductUniqueIso _
    have v : _ ≅ V := isoOfQuasiIsoAt (c V) 0 ≪≫ singleObjHomologySelfIso _ _ _
    simpa using hV (u'.inv ≫ homologyMap ((alternatingFaceMapComplex B).map ε) 0 ≫ v.hom) inferInstance
  refine (h'.fib hq' ((alternatingFaceMapComplex B).map ε) (fun i => (exactAt_iff_of_quasiIsoAt (c V) _).2
    (ChainComplex.exactAt_succ_single_obj _ i)) _ fun i Z a hv => ?_).iso (e.app _) (e.app _) (Iso.refl _) (e.hom.naturality ε)
  obtain ⟨k, -, ⟨u⟩⟩ := hF i
  have : (Functor.const SimplexCategoryᵒᵖ : B ⥤ _).Additive := ⟨rfl⟩
  have := hq' _ (hc (((alternatingFaceMapComplex B).obj F).homology i))
  exact (Van.sigma (Functor.const _ ⋙ Φ) hv k).iso (Functor.mapIso _ u.symm ≪≫ (e.app _).symm ≪≫ @asIso _ _ _ _ _ this)

end ArtinAllFields.GammaSpaceModel.AdamsTower
