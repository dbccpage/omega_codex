import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceBaseChange
open ArtinGalois.Par ArtinGalois.Pair ArtinGalois.Aut

theorem fin_cast {F : Type} [Field F] [NumberField F] {n m : ℕ} (h : n = m) (ψ : AutomorphicRepresentation.Fam F n) (v : RamanujanSelberg.Pl F) :
    (h ▸ ψ).fin v = h ▸ (ψ.fin v) := by subst h; rfl

theorem finite_parameter_cast {k : CharactersWithLocalConditions.Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K) (v : RamanujanSelberg.Pl K)
    {n m : ℕ} (h : n = m) (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (φ : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v)) :
    WeilDeligneDictionary.FinPar σ v (h ▸ V) φ ↔ WeilDeligneDictionary.FinPar σ v V φ := by subst h; rfl

theorem complex_parameter_cast {F : Type} [Field F] [NumberField F] {n m : ℕ} (h : n = m) (ψ : AutomorphicRepresentation.Fam F n) (τ : F →+* ℂ) (P : ComplexParameter₅) :
    HasComplexParameter₂ ((h ▸ ψ).inf τ) P ↔ HasComplexParameter₂ (ψ.inf τ) P := by subst h; rfl

theorem co_congr {F : Type} [Field F] [NumberField F] (θ : Fam F) {w1 w2 : InfinitePlace F} (e : w1 = w2)
    (h1 : w1.IsComplex) (h2 : w2.IsComplex) : θ.co w1 h1 = θ.co w2 h2 := by subst e; rfl

theorem isReal_comp {k K : Type} [Field k] [Field K] (σ : k ≃+* K) (τ : K →+* ℂ) :
    ComplexEmbedding.IsReal (τ.comp σ.toRingHom) ↔ ComplexEmbedding.IsReal τ := by
  constructor
  · intro h
    have := h.comp σ.symm.toRingHom
    rwa [RingHom.comp_assoc, show σ.toRingHom.comp σ.symm.toRingHom = RingHom.id K from by ext; simp,
      RingHom.comp_id] at this
  · intro h; exact h.comp _

theorem sum_single {n : ℕ} (l : Fin n → ℤ) (u : Fin n → ℂ) :
    (∑ i, ({(l i, u i)} : Multiset (ℤ × ℂ))) = Finset.univ.val.map fun i => (l i, u i) := by
  show (Finset.univ.val.map fun i => ({(l i, u i)} : Multiset (ℤ × ℂ))).sum = _
  rw [show (fun i => ({(l i, u i)} : Multiset (ℤ × ℂ))) = (fun x => {x}) ∘ (fun i => (l i, u i)) from rfl,
    ← Multiset.map_map, Multiset.sum_map_singleton]

theorem cusp_family_at_embedding {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (t : k →+* ℂ) :
    AdmissibleField.In.atEm (AutomorphicRepComparison.famC π) t = π.parameterAtEmbedding t := rfl

theorem lift_form (L2 : ArtinGalois.LocalGlobalInputs.Lent2) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F : Type} [Field F] [NumberField F] (k : CharactersWithLocalConditions.Fld) [NumberField k] (s : k ≃+* F) (f : RamanujanSelberg.Form F) (θ : Fam F)
    (hf : OfForm r f θ) :
    ∃ π' : AutomorphicRepresentationsGL.Cusp k (Fin f.n), π'.Unitary ∧
      (∀ v, WeilDeligneDictionary.FinPar s v (θ.fin v) (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE s v)) π')) ∧
      (∀ w hw, θ.co w hw = π'.parameterAtEmbedding (w.embedding.comp s.toRingHom)) ∧
      (∀ᶠ v in Filter.cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a ∧ (π'.loc (AutomorphicRepresentationsGL.plE s v)).Sph ∧
        AutomorphicTensorProduct.sat (π'.loc (AutomorphicRepresentationsGL.plE s v)) = a) := by
  obtain ⟨h, π, ψ, hRep, hRec, hX⟩ := hf
  obtain ⟨π', hLk⟩ := (L2.liftC a ε r hL k F s f.n).1 π hRep.1
  have hFP := (hLk.rc ψ).1 hRec
  refine ⟨π', hLk.uni.1 hRep.2.1, fun v => ?_, fun w hw => ?_, ?_⟩
  · have h1 : WeilDeligneDictionary.FinPar s v ((h ▸ ψ).fin v) (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE s v)) π') := by
      rw [fin_cast, finite_parameter_cast]; exact hFP.1 v
    have h2 : (θ.fin v).Iso ((h ▸ ψ).fin v) := hX.1 v
    generalize (h ▸ ψ).fin v = V at h1 h2
    have G := L2.auxiliaryHypotheses₃.df.ex k F s v θ.n
    obtain ⟨⟨φ0, h0⟩, H⟩ := G.2 (θ.fin v)
    have h3 : WeilDeligneDictionary.FinPar s v V φ0 := ((H φ0 h0).2.2 V).2 h2
    have e := (G.2 V).2 φ0 h3
    rw [← e.2.1 _ h1]; exact h0
  · have key : ∀ (τ : F →+* ℂ) (hw' : (InfinitePlace.mk τ).IsComplex), τ = (InfinitePlace.mk τ).embedding →
        θ.co (InfinitePlace.mk τ) hw' = π'.parameterAtEmbedding (τ.comp s.toRingHom) := by
      intro τ hw' hτ
      have hC := hX.2.2 τ hw'
      rw [if_pos hτ, complex_parameter_cast] at hC
      obtain ⟨b, l, u, hWt, hP⟩ := hC
      have hre : ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp s.toRingHom)).IsReal := by
        rw [InfinitePlace.isReal_mk_iff, isReal_comp]
      have hE := ((L2.auxiliaryHypotheses₃.di.ex k F τ (τ.comp s.toRingHom) f.n (AutomorphicRepComparison.famC π') hre).2 (ψ.inf τ) (hFP.2 τ)).2.2 b l u hWt
      rw [hP, sum_single, ← hE, cusp_family_at_embedding]
    have := key w.embedding (by rw [InfinitePlace.mk_embedding]; exact hw) (by rw [InfinitePlace.mk_embedding])
    rw [← this]; exact co_congr θ (InfinitePlace.mk_embedding w).symm _ _
  · filter_upwards [hRep.2.2] with v hv
    obtain ⟨a, hS, hπ⟩ := hv
    obtain ⟨h1, h2⟩ := (hLk.sat v a).1 hπ
    exact ⟨a, hS, h1, h2⟩

end ArtinGaloisProofs.SplitPlaceBaseChange
