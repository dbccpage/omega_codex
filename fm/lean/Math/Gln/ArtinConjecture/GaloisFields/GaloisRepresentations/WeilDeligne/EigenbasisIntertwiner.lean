import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.RankOneCharacter
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.locFin
open ArtinGaloisProofs.SmallParameterLocalFactorBounds
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem sum_rng {m : ℕ} {χ : Fin m → WD x 1} {V : WD x m} (h : WD.IsSum χ 0 V) :
    ∃ j : Fin m → Matrix (Fin m) (Fin 1) ℂ, ⨆ i, LinearMap.range (j i).mulVecLin = ⊤ ∧
      ∀ i, V.N * j i = 0 ∧ LinearMap.range (j i).mulVecLin ≤ eig V (chr (χ i)) := by
  obtain ⟨-, j, hsp, hj⟩ := h
  refine ⟨j, hsp, fun i => ⟨by rw [(hj i).1, monodromy_eq_zero_of_rank_one, Matrix.mul_zero], ?_⟩⟩
  rintro _ ⟨b, rfl⟩
  rw [mem_eig]
  intro w
  simp only [Matrix.mulVecLin_apply]
  rw [Matrix.mulVec_mulVec, (hj i).2 w, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, mulVec11,
    Matrix.mulVec_smul, chr_val]
  simp [LocalCorrespondence.LF.nrm]

theorem N_zero_of {m : ℕ} {V : WD x m} (j : Fin m → Matrix (Fin m) (Fin 1) ℂ)
    (hsp : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤) (hN : ∀ i, V.N * j i = 0) : V.N = 0 := by
  have hk : LinearMap.ker V.N.mulVecLin = ⊤ := by
    rw [eq_top_iff, ← hsp]
    refine iSup_le fun i => ?_
    rintro _ ⟨b, rfl⟩
    simp [Matrix.mulVec_mulVec, hN i]
  apply mat_ext
  intro a
  have : a ∈ LinearMap.ker V.N.mulVecLin := hk ▸ Submodule.mem_top
  simpa using this

theorem eig_ne_bot {m : ℕ} {V : WD x m} {μ : Fin m → x.W →* ℂˣ} (j : Fin m → Matrix (Fin m) (Fin 1) ℂ)
    (hsp : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤) (hr : ∀ i, LinearMap.range (j i).mulVecLin ≤ eig V (μ i))
    (ν : x.W →* ℂˣ) (hν : eig V ν ≠ ⊥) : ∃ i, ν = μ i := by
  by_contra hc
  push_neg at hc
  apply hν
  have h1 : ⊤ ≤ ⨆ j, ⨆ (_ : j ≠ ν), eig V j := by
    rw [← hsp]
    exact iSup_le fun i => (hr i).trans (le_iSup₂_of_le (μ i) (Ne.symm (hc i)) le_rfl)
  exact disjoint_top.1 ((eig_indep V ν).mono_right h1)

theorem eig_top {m : ℕ} {V : WD x m} {μ : Fin m → x.W →* ℂˣ} (j : Fin m → Matrix (Fin m) (Fin 1) ℂ)
    (hsp : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤) (hr : ∀ i, LinearMap.range (j i).mulVecLin ≤ eig V (μ i)) :
    ⨆ ν, eig V ν = ⊤ := by
  rw [eq_top_iff, ← hsp]
  exact iSup_le fun i => (hr i).trans (le_iSup (eig V) (μ i))

theorem exists_bases {m : ℕ} (V X : WD x m) (hint : DirectSum.IsInternal (eig V))
    (hle : ∀ ν, Module.finrank ℂ (eig V ν) ≤ Module.finrank ℂ (eig X ν)) :
    ∃ (ι : Type) (bV : Module.Basis ι ℂ (Fin m → ℂ)) (lab : ι → x.W →* ℂˣ) (bX : ι → Fin m → ℂ),
      (∀ k, bV k ∈ eig V (lab k)) ∧ (∀ k, bX k ∈ eig X (lab k)) ∧ LinearIndependent ℂ bX := by
  refine ⟨Σ ν : x.W →* ℂˣ, Fin (Module.finrank ℂ (eig V ν)),
    hint.collectedBasis fun ν => Module.finBasis ℂ (eig V ν), fun k => k.1,
    fun k => (Module.finBasis ℂ (eig X k.1) (Fin.castLE (hle k.1) k.2) : Fin m → ℂ),
    fun k => hint.collectedBasis_mem _ k, fun k => (Module.finBasis ℂ (eig X k.1) _).2, ?_⟩
  refine linearIndependent_iUnion_finite
    (f := fun ν k => (Module.finBasis ℂ (eig X ν) (Fin.castLE (hle ν) k) : Fin m → ℂ)) ?_ ?_
  · intro ν
    exact ((Module.finBasis ℂ (eig X ν)).linearIndependent.comp _ (Fin.castLE_injective _)).map'
      (eig X ν).subtype (Submodule.ker_subtype _)
  · intro ν t _ hν
    refine ((eig_indep X).disjoint_biSup hν).mono ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact (Module.finBasis ℂ (eig X ν) _).2
    · refine iSup₂_mono fun ν' _ => ?_
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact (Module.finBasis ℂ (eig X ν') _).2

theorem mk_M {m : ℕ} (V X : WD x m) {ι : Type} (bV : Module.Basis ι ℂ (Fin m → ℂ)) (lab : ι → x.W →* ℂˣ)
    (bX : ι → Fin m → ℂ) (hbV : ∀ k, bV k ∈ eig V (lab k)) (hbX : ∀ k, bX k ∈ eig X (lab k))
    (hli : LinearIndependent ℂ bX) :
    ∃ M : LocalCorrespondence.Mat m, IsUnit M ∧ (∀ k, M *ᵥ bV k = bX k) ∧ ∀ w, X.ρ w * M = M * V.ρ w := by
  set T := bV.constr ℂ bX
  have hTb : ∀ k, T (bV k) = bX k := fun k => bV.constr_basis ℂ bX k
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have e : T a = Finsupp.linearCombination ℂ bX (bV.repr a) := by
      rw [Module.Basis.constr_apply, Finsupp.linearCombination_apply]
    rw [e] at ha
    have := linearIndependent_iff.1 hli _ ha
    simpa using this
  have hMa : ∀ a, LinearMap.toMatrix' T *ᵥ a = T a := fun a => LinearMap.toMatrix'_mulVec T a
  refine ⟨LinearMap.toMatrix' T, Matrix.mulVec_injective_iff_isUnit.1 fun a b hab => hTinj (by
    rw [← hMa, ← hMa]; exact hab), fun k => by rw [hMa, hTb], fun w => mat_ext_b bV fun k => ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mem_eig.1 (hbV k) w, Matrix.mulVec_smul]
  simp only [hMa, hTb, mem_eig.1 (hbX k) w]

end ArtinGaloisProofs.locFin
