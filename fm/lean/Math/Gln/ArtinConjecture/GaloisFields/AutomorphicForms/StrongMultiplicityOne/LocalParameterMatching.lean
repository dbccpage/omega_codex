import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalParameters.BlockMap
set_option autoImplicit false
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.sameFam
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)

variable {F : Type} [Field F] [NumberField F]

theorem near_sat (f g : RamanujanSelberg.Form F) (hf : Sph f.φ) (hg : Sph g.φ) (hN : ArtinGalois.Pair.Near f g) :
    ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a ∧ RamanujanSelberg.Sat v g.φ a := by
  have hN' : ∀ᶠ v in cofinite, ∀ m, 0 < m → cuspFormDatum f v m = cuspFormDatum g v m := hN
  filter_upwards [hf, hg, hN'] with v hfa hgb hv
  obtain ⟨a, ha⟩ := hfa
  obtain ⟨b, hb⟩ := hgb
  refine ⟨a, ha, ?_⟩
  have e : a = b := ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero f.cusp.ne ha) (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero g.cusp.ne hb)
    fun m hm => by
      have := hv m hm
      simp only [cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq g hb] at this
      exact this
  exact e ▸ hb

theorem near_n (f g : RamanujanSelberg.Form F) (hf : Sph f.φ) (hg : Sph g.φ) (hN : ArtinGalois.Pair.Near f g) : g.n = f.n := by
  have : Infinite (RamanujanSelberg.Pl F) := ArtinGaloisProofs.e_e51.infinite_places₄ F
  obtain ⟨v, a, ha, hb⟩ := (near_sat f g hf hg hN).exists
  exact hb.1.symm.trans ha.1

theorem loc_of {n : ℕ} {v : RamanujanSelberg.Pl F} {φ φ' : RamanujanSelberg.G F n → ℂ} (hs : Sph φ)
    (H : ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u φ' a) {σ : LocalCorrespondence.Irr (lf v) n} (h : Loc v φ' σ) :
    Loc v φ σ := by
  obtain ⟨-, T, hT0, hTe, hTy⟩ := h
  refine ⟨hs, T, hT0, hTe, fun y hy => ⟨(hTy y hy).1, ?_⟩⟩
  filter_upwards [H, (hTy y hy).2] with u h1 h2 a ha
  exact h2 a (h1 a ha)

theorem localParameter_of_near (r : LocalCorrespondence.Rec) (v : RamanujanSelberg.Pl F) (f g : RamanujanSelberg.Form F) (hf : Sph f.φ) (hg : Sph g.φ)
    (hN : ArtinGalois.Pair.Near f g) (hn : g.n = f.n) (W : LocalCorrespondence.WD (lf v) g.n) (h : HasFiniteLocalParameter r v g.φ W) :
    HasFiniteLocalParameter r v f.φ (hn ▸ W : LocalCorrespondence.WD (lf v) f.n) := by
  have H := near_sat f g hf hg hN
  obtain ⟨n, p, φ, c⟩ := f
  obtain ⟨m, p', φ', c'⟩ := g
  simp only at hn
  subst hn
  obtain ⟨σ, hσ, hI⟩ := h
  refine ⟨σ, loc_of hf ?_ hσ, hI⟩
  filter_upwards [H] with u ⟨b, hb, hb'⟩ a ha
  rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_unique c.ne ha hb]
  exact hb'

theorem isSum_reindex {x : LocalCorrespondence.LF} {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {d : ι → ℕ}
    (V : ∀ i, LocalCorrespondence.WD x (d i)) (s : ι → ℂ) {n : ℕ} (U : LocalCorrespondence.WD x n) (h : LocalCorrespondence.WD.IsSum V s U) :
    LocalCorrespondence.WD.IsSum (fun k => V (e k)) (fun k => s (e k)) U := by
  obtain ⟨hn, j, hj, hN⟩ := h
  refine ⟨hn.trans (e.sum_comp d).symm, fun k => j (e k), ?_, fun k => hN (e k)⟩
  rw [← hj]; exact e.iSup_comp (g := fun i => LinearMap.range (j i).mulVecLin)

theorem sumParameter_of_strong_multiplicity_one (r : LocalCorrespondence.Rec) (v : RamanujanSelberg.Pl F) (S S' : RamanujanSelberg.RealIsobaricSum F) (hS : ∀ i, Sph (S.f i).φ)
    (hS' : ∀ i, Sph (S'.f i).φ) (e : Fin S.r ≃ Fin S'.r)
    (he : ∀ i, S'.x (e i) = S.x i ∧ ArtinGalois.Pair.Near (S.f i) (S'.f (e i))) {m : ℕ} (V : LocalCorrespondence.WD (lf v) m)
    (h : IsobaricHasFiniteParameter r v S' V) : IsobaricHasFiniteParameter r v S V := by
  obtain ⟨U, hU, hV⟩ := h
  have hn : ∀ i, (S'.f (e i)).n = (S.f i).n := fun i => near_n _ _ (hS i) (hS' (e i)) (he i).2
  refine ⟨fun i => (hn i ▸ U (e i) : LocalCorrespondence.WD (lf v) (S.f i).n),
    fun i => localParameter_of_near r v _ _ (hS i) (hS' (e i)) (he i).2 (hn i) (U (e i)) (hU (e i)), ?_⟩
  have h1 := isSum_reindex e U (fun j => (S'.x j : ℂ)) V hV
  have hx : (fun i => ((S'.x (e i) : ℝ) : ℂ)) = fun i => (S.x i : ℂ) := funext fun i => by rw [(he i).1]
  rw [hx] at h1
  exact (ArtinGaloisProofs.SumParameterDictionary.isSum_cast hn (fun i => U (e i)) V).1 h1

end ArtinGaloisProofs.sameFam
