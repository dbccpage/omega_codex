import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.LimitAndHecke
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.MatrixHomotopies
set_option autoImplicit false
open CategoryTheory Matrix ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalModelInverseLimit

section tr
variable {A : Type} [CommRing A] {rk rk' : ℕ → ℕ}
  {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A} {dd : ∀ i, d (i + 1) * d i = 0}
  {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) A} {dd' : ∀ i, d' (i + 1) * d' i = 0}

def mHom (g : ∀ i, Matrix (Fin (rk i)) (Fin (rk' i)) A) (hc : ∀ i, d i * g i = g (i + 1) * d' i) :
    toCC rk' d' dd' ⟶ toCC rk d dd :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom (g i).mulVecLin)
    (fun i => by
      simp only [toCC, CochainComplex.of_d]
      rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hc i])

theorem mHom_f (g : ∀ i, Matrix (Fin (rk i)) (Fin (rk' i)) A) (hc : ∀ i, d i * g i = g (i + 1) * d' i) (i : ℕ)
    (x : Fin (rk' i) → A) : ((mHom (dd := dd) (dd' := dd') g hc).f i).hom x = g i *ᵥ x := rfl

theorem toCCHom_f (t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A) (ht : IsChain d t) (i : ℕ) (x : Fin (rk i) → A) :
    ((toCCHom rk d dd t ht).f i).hom x = t i *ᵥ x := rfl

theorem nonempty_homotopy_of_chainHomotopic {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A} (ht : IsChain d t) (ht' : IsChain d t')
    (h : ChainHomotopic d t t') : Nonempty (Homotopy (toCCHom rk d dd t ht) (toCCHom rk d dd t' ht')) :=
  ArtinGaloisProofs.ResCorHomologicalComparison.ScalarRestrictionHomotopy.homotopy (ArtinGaloisProofs.ResCorHomologicalComparison.elementHomotopy_of_chainHomotopic (RingHom.id A) dd ht ht' h)

end tr

theorem chainHomotopic_symm {R : Type} [CommRing R] {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R}
    {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h : ChainHomotopic d t t') : ChainHomotopic d t' t := by
  obtain ⟨H, h0, hs⟩ := h
  refine ⟨fun i => -H i, ?_, fun i => ?_⟩
  · rw [Matrix.neg_mul, ← h0, neg_sub]
  · rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, ← hs i, neg_sub]

section tr2
variable {A : Type} [CommRing A] {rk rk' : ℕ → ℕ}
  {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A} {dd : ∀ i, d (i + 1) * d i = 0}
  {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) A} {dd' : ∀ i, d' (i + 1) * d' i = 0}

theorem chain_conj (g : ∀ i, Matrix (Fin (rk i)) (Fin (rk' i)) A) (g' : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) A)
    (h1 : ∀ i, g' i * g i = 1) (h2 : ∀ i, g i * g' i = 1) (hc : ∀ i, d i * g i = g (i + 1) * d' i)
    {t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A} (ht : IsChain d t) :
    IsChain d' (fun i => g' i * t i * g i) := by
  have hc' : ∀ i, d' i * g' i = g' (i + 1) * d i := fun i => by
    calc d' i * g' i = g' (i + 1) * (g (i + 1) * d' i) * g' i := by
          rw [← Matrix.mul_assoc (g' (i + 1)), h1, Matrix.one_mul]
      _ = g' (i + 1) * d i * (g i * g' i) := by rw [← hc i]; simp only [Matrix.mul_assoc]
      _ = g' (i + 1) * d i := by rw [h2, Matrix.mul_one]
  intro i
  calc d' i * (g' i * t i * g i) = g' (i + 1) * (d i * t i) * g i := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc' i]; simp only [Matrix.mul_assoc]
    _ = g' (i + 1) * t (i + 1) * (d i * g i) := by rw [ht i]; simp only [Matrix.mul_assoc]
    _ = g' (i + 1) * t (i + 1) * g (i + 1) * d' i := by rw [hc i]; simp only [Matrix.mul_assoc]

theorem matches_tr (g : ∀ i, Matrix (Fin (rk i)) (Fin (rk' i)) A) (g' : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) A)
    (h1 : ∀ i, g' i * g i = 1) (h2 : ∀ i, g i * g' i = 1) (hc : ∀ i, d i * g i = g (i + 1) * d' i)
    {X : CochainComplex (ModuleCat A) ℕ} {ι κ Ω : Type} {Uops : ι → (X ⟶ X)} {Nops : κ → (X ⟶ X)}
    (t : Ω → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A) (ht : ∀ ω, IsChain d (t ω)) (opX : Ω → (X ⟶ X))
    (opQ : Ω → (toCC rk' d' dd' ⟶ toCC rk' d' dd'))
    (hQ : ∀ ω, ∃ (t' : ∀ i, Matrix (Fin (rk' i)) (Fin (rk' i)) A) (ht' : IsChain d' t'),
      opQ ω = toCCHom rk' d' dd' t' ht' ∧ ChainHomotopic d' (fun i => g' i * t ω i * g i) t')
    (hM : Matches (toCC rk d dd) X ι κ Uops Nops Ω (fun ω => toCCHom rk d dd (t ω) (ht ω)) opX) :
    Matches (toCC rk' d' dd') X ι κ Uops Nops Ω opQ opX := by
  have hc' : ∀ i, d' i * g' i = g' (i + 1) * d i := fun i => by
    calc d' i * g' i = g' (i + 1) * (g (i + 1) * d' i) * g' i := by
          rw [← Matrix.mul_assoc (g' (i + 1)), h1, Matrix.one_mul]
      _ = g' (i + 1) * d i * (g i * g' i) := by rw [← hc i]; simp only [Matrix.mul_assoc]
      _ = g' (i + 1) * d i := by rw [h2, Matrix.mul_one]
  let φ : toCC rk' d' dd' ⟶ toCC rk d dd := mHom g hc
  let ψ : toCC rk d dd ⟶ toCC rk' d' dd' := mHom g' hc'
  have e1 : φ ≫ ψ = 𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun (x : Fin (rk' i) → A) => ?_)
    show g' i *ᵥ (g i *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have e2 : ψ ≫ φ = 𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun (x : Fin (rk i) → A) => ?_)
    show g i *ᵥ (g' i *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  let e : toCC rk' d' dd' ≅ toCC rk d dd := ⟨φ, ψ, e1, e2⟩
  obtain ⟨f, hf, hop⟩ := hM
  refine ⟨φ ≫ f, fun i => ?_, fun ω => ?_⟩
  · let eh := (HomologicalComplex.homologyFunctor (ModuleCat A) (ComplexShape.up ℕ) i).mapIso e
    have hb : Function.Bijective (HomologicalComplex.homologyMap φ i).hom :=
      (eh.toLinearEquiv).bijective
    rw [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp]
    refine ⟨(hf i).1.comp hb.1, ?_⟩
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hb.2)]
    exact (hf i).2
  · obtain ⟨t', ht', hq, hh⟩ := hQ ω
    have hch := chain_conj g g' h1 h2 hc (ht ω)
    obtain ⟨H1⟩ := nonempty_homotopy_of_chainHomotopic (dd := dd') ht' hch (chainHomotopic_symm hh)
    obtain ⟨H2⟩ := hop ω
    have e3 : toCCHom rk' d' dd' (fun i => g' i * t ω i * g i) hch ≫ φ = φ ≫ toCCHom rk d dd (t ω) (ht ω) := by
      refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun (x : Fin (rk' i) → A) => ?_)
      show g i *ᵥ ((g' i * t ω i * g i) *ᵥ x) = t ω i *ᵥ (g i *ᵥ x)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    rw [hq]
    refine ⟨((H1.compRight (φ ≫ f)).trans (Homotopy.ofEq ?_)).trans ((H2.compLeft φ).trans (Homotopy.ofEq ?_))⟩
    · rw [← Category.assoc, e3, Category.assoc]
    · rw [Category.assoc]
end tr2
end ArtinGaloisProofs.LocalModelInverseLimit
