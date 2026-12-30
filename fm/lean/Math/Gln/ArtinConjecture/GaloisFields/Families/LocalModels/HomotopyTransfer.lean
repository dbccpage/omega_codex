import Gln.ArtinConjecture.GaloisFields.Families.LocalModels.ChainMapMatrix
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ChainMapMatrix
open ArtinGalois.Fam
section tr
variable {R : Type} [CommRing R] {X : CochainComplex (ModuleCat R) ℕ} {ι κ Ω : Type}
  {Uops : ι → (X ⟶ X)} {Nops : κ → (X ⟶ X)} {opX : Ω → (X ⟶ X)} {rk rkP : ℕ → ℕ}
  {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R} {dd : ∀ i, d (i + 1) * d i = 0}
  {dP : ∀ i, Matrix (Fin (rkP (i + 1))) (Fin (rkP i)) R} {ddP : ∀ i, dP (i + 1) * dP i = 0}
theorem transfer (s : Ω → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) (hs : ∀ ω, IsChain d (s ω))
    (I : toCC rkP dP ddP ⟶ toCC rk d dd) (Pr : toCC rk d dd ⟶ toCC rkP dP ddP)
    (h1 : Homotopy (I ≫ Pr) (𝟙 _)) (h2 : Homotopy (Pr ≫ I) (𝟙 _))
    (hM : Matches (toCC rk d dd) X ι κ Uops Nops Ω (fun ω => toCCHom rk d dd (s ω) (hs ω)) opX) :
    Matches (toCC rkP dP ddP) X ι κ Uops Nops Ω
      (fun ω => toCCHom rkP dP ddP (mat (I ≫ toCCHom rk d dd (s ω) (hs ω) ≫ Pr)) (isChain_mat _)) opX := by
  obtain ⟨f, hf, hh⟩ := hM
  refine ⟨I ≫ f, fun i => ?_, fun ω => ?_⟩
  · have e1 : HomologicalComplex.homologyMap I i ≫ HomologicalComplex.homologyMap Pr i = 𝟙 _ := by
      rw [← HomologicalComplex.homologyMap_comp, h1.homologyMap_eq, HomologicalComplex.homologyMap_id]
    have e2 : HomologicalComplex.homologyMap Pr i ≫ HomologicalComplex.homologyMap I i = 𝟙 _ := by
      rw [← HomologicalComplex.homologyMap_comp, h2.homologyMap_eq, HomologicalComplex.homologyMap_id]
    have hc : (HomologicalComplex.homologyMap (I ≫ f) i).hom =
        (HomologicalComplex.homologyMap f i).hom ∘ₗ (HomologicalComplex.homologyMap I i).hom := by
      rw [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp]
    have hinj : Function.Injective (HomologicalComplex.homologyMap I i).hom := by
      intro a b hab
      have := congrArg (HomologicalComplex.homologyMap Pr i).hom hab
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, e1] at this
      simpa using this
    have hsurj : Function.Surjective (HomologicalComplex.homologyMap I i).hom := by
      intro a
      refine ⟨(HomologicalComplex.homologyMap Pr i).hom a, ?_⟩
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e2]
      simp
    rw [hc]
    refine ⟨(hf i).1.comp hinj, ?_⟩
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
    exact (hf i).2
  · dsimp only
    rw [toCCHom_mat]
    obtain ⟨H⟩ := hh ω
    refine ⟨?_⟩
    have s1 : Homotopy ((I ≫ toCCHom rk d dd (s ω) (hs ω) ≫ Pr) ≫ I ≫ f) (I ≫ toCCHom rk d dd (s ω) (hs ω) ≫ f) := by
      have k := (h2.compRight f).compLeft (I ≫ toCCHom rk d dd (s ω) (hs ω))
      refine (Homotopy.ofEq ?_).trans (k.trans (Homotopy.ofEq ?_))
      · simp only [Category.assoc]
      · simp only [Category.assoc, Category.id_comp]
    refine s1.trans ((H.compLeft I).trans (Homotopy.ofEq ?_))
    simp only [Category.assoc]
end tr
theorem localMinimalModelExists_of (hQ : LocalFiniteModelExists) (hM : MinRed) : LocalMinimalModelExists := by
  intro B D c W0 hN hS πU hU n 𝔞 h𝔞
  obtain ⟨rk, d, dd, hb, s, hs, c0, hc⟩ := hQ B D c W0 hN hS πU hU n 𝔞 h𝔞
  obtain ⟨P, I, Pr, ⟨h1⟩, ⟨h2⟩⟩ := hM _ rk d dd hb
  refine ⟨P, fun ω => mat (I ≫ toCCHom rk d dd (s ω) (hs ω) ≫ Pr), fun ω => isChain_mat _, c0, ?_⟩
  intro cc hcc ψT ψI ψH ψU ψP ψM ψG h1' h2' h3' h4' h5' h6' h7'
  exact transfer s hs I Pr h1 h2 (hc cc hcc ψT ψI ψH ψU ψP ψM ψG h1' h2' h3' h4' h5' h6' h7')
theorem localFiniteModelExists_of (hF : FinModelM) (hS : Sum3) (hC : SummandModelIndependentOfLevel) : LocalFiniteModelExists := by
  intro B D c W0 hN hNS πU hU n 𝔞 h𝔞
  obtain ⟨c1, h1⟩ := hF B D c W0 hN hNS n 𝔞 h𝔞
  obtain ⟨c2, h2⟩ := hS B D c W0 hN hNS πU hU n 𝔞 h𝔞
  obtain ⟨c3, h3⟩ := hC B D c W0 hN hNS πU hU n 𝔞 h𝔞
  obtain ⟨rk, d, dd, hb, ⟨e⟩⟩ := h1 (max c1 (max c2 c3)) (le_max_left _ _)
  obtain ⟨rk', d', dd', hb', t, ht, hM⟩ := h2 (max c1 (max c2 c3)) (le_trans (le_max_left _ _) (le_max_right _ _))
    rk d dd hb ⟨e⟩
  refine ⟨rk', d', dd', hb', t, ht, max c1 (max c2 c3), fun cc hcc => ?_⟩
  induction cc, hcc using Nat.le_induction with
  | base => exact hM
  | succ k hk ih => exact h3 k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk) _ _ _ _ _ ih
end ArtinGaloisProofs.ChainMapMatrix
