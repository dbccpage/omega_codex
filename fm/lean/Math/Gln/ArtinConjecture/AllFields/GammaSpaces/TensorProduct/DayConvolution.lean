import Gln.ArtinConjecture.AllFields.GammaSpaces.TensorProduct.Complexes
import Gln.ArtinConjecture.AllFields.GammaSpaces.DayConvolution.Monoidal
import Gln.ArtinConjecture.AllFields.GammaSpaces.Simplicial.EilenbergZilber
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
open CategoryTheory MonoidalCategory Simplicial
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum SphericalLifts EilenbergZilber

variable {p : ℕ} {I : Type} [SmallCategory I]

def FlatGammaDiagram.res : (I ⥤ GSp) ⥤ FlatGammaDiagram I where
  obj A := FlatGammaDiagram.of (A ⋙ flatResolution) fun _ => flat_flatResolution _
  map f := FlatGammaDiagram.hom ((each I flatResolution).map f)
  map_id A := FlatGammaDiagram.hom_ext fun i n => congr_app (flatResolution.map_id (A.obj i)) n
  map_comp f g := FlatGammaDiagram.hom_ext fun i n => congr_app (flatResolution.map_comp (f.app i) (g.app i)) n

def FlatGammaDiagram.eval (A : FlatGammaDiagram I) : FlatGammaDiagram.res.obj (FlatGammaDiagram.ι.obj A) ⟶ A := FlatGammaDiagram.hom (Functor.whiskerLeft (FlatGammaDiagram.ι.obj A) flatResolutionEval)

namespace LiftTensorProduct
section
variable (R : Type) [CommRing R]

abbrev sl : (SimplexCategoryᵒᵖ ⥤ FlatGammaSet) ⥤ SimplicialObject (ModuleCat.{0} R) := each _ FlatGammaSet.ι ⋙ underivedChains R

def dayPair (A B : SimplexCategoryᵒᵖ ⥤ FlatGammaSet) : Pair ((sl R).obj A) ((sl R).obj B) ((sl R).obj (A ⊗ B)) :=
  ⟨fun n => DayConvolution₂.mul R (A.obj n).X (B.obj n).X, fun θ => DayConvolution₂.map_mul R (A.map θ).f (B.map θ).f⟩

theorem bijective_pt : Function.Bijective fun r : R => r • linMk R DayConvolution₂.pt := by
  obtain ⟨φ, h⟩ := DayConvolution₂.exists_lin R (X := GammaSet₂.unit) (fun x => Option.elim x 0 fun _ => (1 : R)) (by
    rintro K f g k s (_ | x)
    · exact (add_zero 0).symm
    · change (f.fn x).elim _ _ = (g.fn x).elim _ _ + (k.fn x).elim _ _
      rcases s x with h | h <;> simp [h])
  refine ⟨fun a b e => by simpa [show φ (linMk R DayConvolution₂.pt) = 1 from h _] using congrArg φ e, fun z => ?_⟩
  induction z using DayConvolution₂.lin_ind with
  | zero => exact ⟨0, zero_smul ..⟩
  | add r x z ih =>
    obtain ⟨s, rfl⟩ := ih
    obtain e | rfl : linMk R x = 0 ∨ x = DayConvolution₂.pt := by
      obtain _ | _ := x
      exacts [.inl (left_eq_add.1 (DayConvolution₂.linMk_split R (f := 𝟙 _) (h := FinPt.null _ _) (fun _ => .inl ⟨rfl, rfl⟩) DayConvolution₂.pt)), .inr rfl]
    exacts [⟨s, by simp [e]⟩, ⟨r + s, add_smul ..⟩]

variable {R}
theorem const_tot (V : ModuleCat.{0} R) : (∀ y (v : V), d y = sof ((Functor.const _).obj V) 0 v → v = 0) ∧
    ∀ y, d y = 0 → ∃ (v : V) (z : _), sof ((Functor.const _).obj V) 0 v = y + d z := by
  let A : SimplicialObject (ModuleCat R) := (Functor.const _).obj V
  let s (n : ℕ) : V →ₗ[R] MooreTotalModule A := sof A n
  have ds (n v) : d (s (n + 1) v) = if Even n then 0 else s n v := (d_sof (A := A) n v).trans (by
    change ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 • s n v = _
    rw [← Finset.sum_smul, Fin.sum_neg_one_pow]
    by_cases e : Even n <;> simp [e, Nat.even_add])
  have d0 (v) : d (s 0 v) = 0 := Tot.d_of_zero _
  have ex {M : Type} [AddCommGroup M] [Module R M] (f : ℕ → V →ₗ[R] M) : ∃ F : MooreTotalModule A →ₗ[R] M, ∀ n v, F (s n v) = f n v :=
    ⟨simplicialTotalDesc (A := A) f, simplicialTotalDesc_sof (A := A) f⟩
  have ind {P : MooreTotalModule A → Prop} (o : ∀ n v, P (s n v)) (a : ∀ x y, P x → P y → P (x + y)) (x) : P x := simplicialTotal_induction x o a
  change (∀ (y : MooreTotalModule A) v, d y = s 0 v → v = 0) ∧ ∀ y : MooreTotalModule A, d y = 0 → ∃ v z, s 0 v = y + d z
  clear_value s
  obtain ⟨ε, hε⟩ := ex fun n => if n = 0 then .id else 0
  obtain ⟨h, hh⟩ := ex fun n => s (n + 1)
  have a : ∀ y, ε (d y) = 0 := ind (by rintro (_ | _ | n) v <;> simp only [d0, ds, apply_ite ε, hε] <;> simp) fun _ _ a b => by simp [a, b]
  have b : ∀ y, y = s 0 (ε y) + d (h y) + h (d y) := ind (by
    rintro (_ | n) v <;> simp only [d0, ds, hh, hε]
    · simp
    · by_cases e : Even n <;> simp [e, Nat.even_add_one, hh]) fun _ _ a b => by simp only [map_add]; linear_combination (norm := abel) a + b
  refine ⟨fun y v e => by simpa [e, hε] using a y, fun y e => ⟨ε y, -h y, ?_⟩⟩
  rw [map_neg]
  exact eq_add_neg_of_add_eq (by simpa [e] using (b y).symm)
end

variable (p) {A B C A' B' : FlatGammaDiagram I}

def lc (A : FlatGammaDiagram I) : Cx p I := underivedChainComplex p (FlatGammaDiagram.ι.obj A)
def lf (φ : A ⟶ B) (i) : (lc p A).M i → (lc p B).M i := linFn p (FlatGammaDiagram.ι.map φ) i

theorem isChainMapOverId_flat_chain_map (φ : A ⟶ B) : IsChainMapOverId _ _ 0 (lf p φ) := isMap_linFn p (FlatGammaDiagram.ι.map φ)

@[simp] theorem lf_id_apply (i x) : lf p (𝟙 A) i x = x :=
  (congrArg (Tot.map · x) ((sl (ZMod p) ⋙ AlgebraicTopology.alternatingFaceMapComplex _).map_id (A.obj i))).trans (Tot.map_id x)

theorem lf_comp_apply (φ : A ⟶ B) (ψ : B ⟶ C) (i x) : lf p (φ ≫ ψ) i x = lf p ψ i (lf p φ i x) :=
  (congrArg (Tot.map · x) ((sl (ZMod p) ⋙ AlgebraicTopology.alternatingFaceMapComplex _).map_comp (φ.app i) (ψ.app i))).trans (Tot.map_comp _ _ x)

def sh (A B : FlatGammaDiagram I) (i) : (auxComplex (lc p A) (lc p B)).M i → (lc p (A ⊗ B)).M i := TensorProduct.lift (dayPair (ZMod p) (A.obj i) (B.obj i)).shuffle

theorem dayPair_nat {R : Type} [CommRing R] {A B A' B' : SimplexCategoryᵒᵖ ⥤ FlatGammaSet} (f : A ⟶ A') (g : B ⟶ B') (x y) :
    smap ((sl R).map (f ⊗ₘ g)) ((dayPair R A B).shuffle x y) = (dayPair R A' B').shuffle (smap ((sl R).map f) x) (smap ((sl R).map g) y) :=
  Pair.map_shuffle _ _ _ _ _ (fun n => DayConvolution₂.map_mul R (f.app n).f (g.app n).f) x y

theorem isDiagramQuasiIso_sh (A B : FlatGammaDiagram I) : IsDiagramQuasiIso _ _ (sh p A B) :=
  have h (i) := (dayPair (ZMod p) (A.obj i) (B.obj i)).isEquiv fun _ => DayConvolution₂.isTensorProduct ..
  ⟨mp_of (X := lc p A) (Y := lc p B) (Z := lc p (A ⊗ B)) (fun i => TensorProduct.lift (dayPair (ZMod p) (A.obj i) (B.obj i)).shuffle)
    (fun i => (h i).1) fun φ _ _ x y _ _ => (dayPair_nat (A.map φ) (B.map φ) x y).symm, fun i => (h i).qis⟩

theorem sh_nat (f : A ⟶ A') (g : B ⟶ B') (i x y) : lf p (f ⊗ₘ g) i (sh p A B i (x ⊗ₜ y)) = sh p A' B' i (lf p f i x ⊗ₜ lf p g i y) :=
  dayPair_nat (f.app i) (g.app i) x y

theorem sh_whisker (A : FlatGammaDiagram I) (g : B ⟶ B') (i x y) : lf p (A ◁ g) i (sh p A B i (x ⊗ₜ y)) = sh p A B' i (x ⊗ₜ lf p g i y) := by
  rw [← id_tensorHom, sh_nat, lf_id_apply]

theorem sh_swap (A B : FlatGammaDiagram I) : ∀ i z, lf p (β_ A B).hom i (sh p A B i z) = sh p B A i (swp _ _ i z) :=
  ext_hom (isMap_comp (isDiagramQuasiIso_sh p A B).1 (isChainMapOverId_flat_chain_map p _) rfl) (isMap_comp mp_tensorSwap (isDiagramQuasiIso_sh p B A).1 rfl) fun i m n x a y b => by
    rw [swp, tensorSwapLinear_tmul a b]
    exact ((dayPair (ZMod p) (A.obj i) (B.obj i)).swap_shuffle (dayPair _ _ _) ((sl _).map (β_ _ _).hom) (fun _ => DayConvolution₂.swap_mul _) a b).trans
      (map_zsmul (lm (isDiagramQuasiIso_sh p B A).1.1 i) _ (y ⊗ₜ x)).symm

theorem sh_assoc (A B C : FlatGammaDiagram I) (i x y z) :
    lf p (α_ A B C).hom i (sh p _ _ i (sh p _ _ i (x ⊗ₜ y) ⊗ₜ z)) = sh p _ _ i (x ⊗ₜ sh p _ _ i (y ⊗ₜ z)) :=
  (dayPair (ZMod p) (A.obj i) (B.obj i)).assoc_shuffle (dayPair _ _ (C.obj i)) (dayPair _ _ _) (dayPair _ _ _) ((sl _).map (α_ _ _ _).hom)
    (fun _ => DayConvolution₂.assoc_mul _) x y z

def fund (i : I) : (lc p (𝟙_ (FlatGammaDiagram I))).M i := sof ((sl (ZMod p)).obj (𝟙_ _)) 0 (linMk _ DayConvolution₂.pt)

theorem sh_unit (A : FlatGammaDiagram I) (i x) : lf p (λ_ A).hom i (sh p _ _ i (fund p i ⊗ₜ x)) = x := by
  have (A : SimplexCategoryᵒᵖ ⥤ FlatGammaSet) (v) (hv : ∀ n θ, ((sl (ZMod p)).obj (𝟙_ _)).map (Y := n) θ v = linMk _ DayConvolution₂.pt) (x) :
      smap ((sl (ZMod p)).map (λ_ A).hom) ((dayPair _ _ A).shuffle (sof _ 0 v) x) = x := by
    induction x using simplicialTotal_induction with
    | of n x => rw [Pair.shuffle_vertex _ (SimplexCategory.const _ _ 0), smap_sof_eq_sof_app, hv]; exact congrArg _ (DayConvolution₂.unit_mul _ x)
    | add x y a b => simp only [map_add, a, b]
  exact this (A.obj i) _ (fun _ _ => DayConvolution₂.lin_map_mk _ (𝟙 _) DayConvolution₂.pt) x

theorem fund_mem (i : I) : fund p i ∈ DifferentialGrading.X 0 := sof_mem 0 _
theorem d_fund (i : I) : d (fund p i) = 0 := Tot.d_of_zero _
theorem map_fund {i j : I} (φ : i ⟶ j) : (lc p _).map φ (fund p i) = fund p j := lf_id_apply p (A := 𝟙_ (FlatGammaDiagram I)) j (fund p j)

theorem fund_spec (i : I) : (∀ y (r : ZMod p), d y = r • fund p i → r = 0) ∧ ∀ y, d y = 0 → ∃ (r : ZMod p) (z : _), r • fund p i = y + d z := by
  have (A : SimplicialObject (ModuleCat.{0} (ZMod p))) (V) (e : A = (Functor.const _).obj V) (v) (b : Function.Bijective fun r : ZMod p => r • (v : A _⦋0⦌)) :
      (∀ y (r : ZMod p), d y = r • sof A 0 v → r = 0) ∧ ∀ y, d y = 0 → ∃ (r : ZMod p) (z : _), r • sof A 0 v = y + d z := by
    simp only [← map_smul]
    subst e
    refine ⟨fun y r e => b.1 (((const_tot V).1 y _ e).trans (zero_smul _ _).symm), fun y e => ?_⟩
    obtain ⟨w, h⟩ := (const_tot V).2 y e
    obtain ⟨r, rfl⟩ := b.2 w
    exact ⟨r, h⟩
  exact this ((sl (ZMod p)).obj (𝟙_ _)) ((lin _).obj GammaSet₂.unit) (Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq ((lin (ZMod p)).map_id _)) _ (bijective_pt _)

theorem quasiIso_lf_eval (A : FlatGammaDiagram I) (i) : IsQuasiIsomorphism (lf p (FlatGammaDiagram.eval A) i) := (Tot.totMap_quasiIso_iff _).2 (quasiIso_resolvedToUnderivedChains (ZMod p) (FlatGammaDiagram.flat A i))

theorem eval_nat (φ : A ⟶ B) : FlatGammaDiagram.res.map (FlatGammaDiagram.ι.map φ) ≫ FlatGammaDiagram.eval B = FlatGammaDiagram.eval A ≫ φ :=
  FlatGammaDiagram.hom_ext fun i n => congr_app (flatResolutionEval.naturality ((FlatGammaDiagram.ι.map φ).app i)) n

variable {p}
theorem quasiIso_iff_of_comm_square {X Y X' Y' : Cx p I} {u v f g} (hu : IsDiagramQuasiIso X X' u) (hv : IsDiagramQuasiIso Y Y' v) (hf : IsChainMapOverId X Y 0 f) (hg : IsChainMapOverId X' Y' 0 g)
    (h : ∀ i x, g i (u i x) = v i (f i x)) (i) : IsQuasiIsomorphism (f i) ↔ IsQuasiIsomorphism (g i) :=
  have e : lm hg.1 i ∘ₗ lm hu.1.1 i = lm hv.1.1 i ∘ₗ lm hf.1 i := LinearMap.ext (h i)
  ⟨fun q => IsQuasiIsomorphism.of_comp_right (e ▸ IsQuasiIsomorphism.comp (hv.2 i) q (SphericalLifts.isHom hv.1 i) (SphericalLifts.isHom hf i)) (hu.2 i) (SphericalLifts.isHom hg i) (SphericalLifts.isHom hu.1 i),
    fun q => IsQuasiIsomorphism.of_comp_left (e ▸ IsQuasiIsomorphism.comp q (hu.2 i) (SphericalLifts.isHom hg i) (SphericalLifts.isHom hu.1 i)) (hv.2 i) (SphericalLifts.isHom hv.1 i) (SphericalLifts.isHom hf i)⟩

theorem stableHomologyEquivalences_iff_quasiIso (φ : A ⟶ B) : stableHomologyEquivalences p I (FlatGammaDiagram.ι.map φ) ↔ ∀ i, IsQuasiIsomorphism (lf p φ i) := by
  have n {F G : GSp ⥤ ChainComplex (ModuleCat.{0} (ZMod p)) ℕ} (η : F ⟶ G) {A B} (φ : A ⟶ B) (a : QuasiIso (η.app A)) (b : QuasiIso (η.app B)) :
      QuasiIso (F.map φ) ↔ IsQuasiIsomorphism (Tot.map (G.map φ)) := by
    rw [Tot.totMap_quasiIso_iff, ← quasiIso_iff_comp_right _ (η.app B), η.naturality, quasiIso_iff_comp_left]
  have k {A B : I ⥤ GSp} (φ : A ⟶ B) (a : ∀ i, GSp.Flat (A.obj i)) (b : ∀ i, GSp.Flat (B.obj i)) : stableHomologyEquivalences p I φ ↔ ∀ i, IsQuasiIsomorphism (linFn p φ i) :=
    forall_congr' fun i => n (Functor.whiskerRight (resolvedToUnderivedChains (ZMod p)) (AlgebraicTopology.alternatingFaceMapComplex _)) (φ.app i)
      (quasiIso_resolvedToUnderivedChains _ (a i)) (quasiIso_resolvedToUnderivedChains _ (b i))
  exact k _ (FlatGammaDiagram.flat A) (FlatGammaDiagram.flat B)

theorem weakEquiv_dayTensorHom [Fact p.Prime] {f : A ⟶ A'} {g : B ⟶ B'} (hf : stableHomologyEquivalences p I (FlatGammaDiagram.ι.map f)) (hg : stableHomologyEquivalences p I (FlatGammaDiagram.ι.map g)) : stableHomologyEquivalences p I (FlatGammaDiagram.ι.map (f ⊗ₘ g)) :=
  have m := mp_tensorMap (isChainMapOverId_flat_chain_map p f) (isChainMapOverId_flat_chain_map p g)
  (stableHomologyEquivalences_iff_quasiIso _).2 fun i => (quasiIso_iff_of_comm_square (isDiagramQuasiIso_sh p A B) (isDiagramQuasiIso_sh p A' B') m (isChainMapOverId_flat_chain_map p _)
    (ext_tmul (isMap_comp (isDiagramQuasiIso_sh p A B).1 (isChainMapOverId_flat_chain_map p _) rfl) (isMap_comp m (isDiagramQuasiIso_sh p A' B').1 rfl) (sh_nat p f g)) i).1
    (quasiIso_tensorMap (isChainMapOverId_flat_chain_map p f) (isChainMapOverId_flat_chain_map p g) ((stableHomologyEquivalences_iff_quasiIso f).1 hf) ((stableHomologyEquivalences_iff_quasiIso g).1 hg) i)

end LiftTensorProduct
end ArtinAllFields.GammaSpaceModel
