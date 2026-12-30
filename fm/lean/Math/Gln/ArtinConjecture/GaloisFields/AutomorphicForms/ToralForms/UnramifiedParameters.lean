import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralForms.LevelSets
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.F8B_lev
open DworkFamily.St (Fld)
open LocalCorrespondence (lf)
open ArtinGalois.Fam
open ArtinGalois.Fam.F8B_lev

variable {B : Base} {D : Datum B}

theorem congruenceSet_subset_integralPoints (w : RamanujanSelberg.Pl D.K) : Ucg (D := D) w ⊆ RamanujanSelberg.KO w D.N := by
  rintro k ⟨h1, h2, -⟩
  let f := (w.adicCompletionIntegers D.K).subtype
  let A : Matrix (Fin D.N) (Fin D.N) (w.adicCompletionIntegers D.K) :=
    Matrix.of fun i j => ⟨k.val i j, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (h1 i j)⟩
  let A' : Matrix (Fin D.N) (Fin D.N) (w.adicCompletionIntegers D.K) :=
    Matrix.of fun i j => ⟨k⁻¹.val i j, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (h2 i j)⟩
  have hA : A.map f = k.val := by ext; rfl
  have hA' : A'.map f = k⁻¹.val := by ext; rfl
  have inj : Function.Injective fun M : Matrix (Fin D.N) (Fin D.N) (w.adicCompletionIntegers D.K) => M.map f :=
    Matrix.map_injective Subtype.val_injective
  have e1 : A * A' = 1 := inj (by
    simp only
    rw [Matrix.map_mul, hA, hA', Matrix.map_one _ (map_zero f) (map_one f)]
    exact k.mul_inv)
  have e2 : A' * A = 1 := inj (by
    simp only
    rw [Matrix.map_mul, hA, hA', Matrix.map_one _ (map_zero f) (map_one f)]
    exact k.inv_mul)
  exact ⟨⟨A, A', e1, e2⟩, Units.ext hA⟩

theorem deg0_le {a : LocalCorrespondence.ArtinMapFamily} (hA : LocalCorrespondence.IsArt a) (x : LocalCorrespondence.LF) (u : x.W) (hu : LocalCorrespondence.LF.deg u = 0) :
    Valued.v (((a x u : x.Kˣ) : x.K) - 1) ≤ 1 := by
  have h := (hA x).2.1 u
  rw [hu, zpow_zero] at h
  have hm : ((a x u : x.Kˣ) : x.K) ∈ x.v.adicCompletionIntegers x.F := (RamanujanSelberg.HeckeCosetSatake.nle _).1 h.le
  have hv := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 hm
  calc Valued.v (((a x u : x.Kˣ) : x.K) - 1) ≤ max (Valued.v ((a x u : x.Kˣ) : x.K)) (Valued.v (1 : x.K)) :=
        Valuation.map_sub _ _ _
    _ ≤ 1 := max_le hv (by rw [map_one])

theorem eq_zero_of_span {n : ℕ} {ι : Type} (j : ι → Matrix (Fin n) (Fin 1) ℂ)
    (hs : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤) (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i, A * j i = 0) :
    A = 0 := by
  have h : ∀ v, A *ᵥ v = 0 := by
    intro v
    have hv : v ∈ ⨆ i, LinearMap.range (j i).mulVecLin := hs ▸ Submodule.mem_top
    refine Submodule.iSup_induction (fun i => LinearMap.range (j i).mulVecLin) (motive := fun v => A *ᵥ v = 0) hv
      (fun i v hv => ?_) (Matrix.mulVec_zero _) (fun a b ha hb => by rw [Matrix.mulVec_add, ha, hb, add_zero])
    obtain ⟨c, rfl⟩ := hv
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hA i, Matrix.zero_mulVec]
  ext a b
  have := congrFun (h (Pi.single b 1)) a
  simpa [Matrix.mulVec_single] using this

theorem eq_zero_of_isNilpotent_fin_one₃ (N : Matrix (Fin 1) (Fin 1) ℂ) (h : IsNilpotent N) : N = 0 := by
  obtain ⟨k, hk⟩ := h
  have e : N.det ^ k = 0 := by rw [← Matrix.det_pow, hk, Matrix.det_zero]
  have h0 : N 0 0 = 0 := by rw [Matrix.det_fin_one] at e; exact pow_eq_zero_iff'.1 e |>.1
  ext a b
  fin_cases a; fin_cases b
  simpa using h0

theorem unr_of {x : LocalCorrespondence.LF} {n : ℕ} {V : LocalCorrespondence.WD x n} {U : Fin n → LocalCorrespondence.WD x 1} (h : LocalCorrespondence.WD.IsSum U 0 V)
    (hu : ∀ (u : x.W) i, LocalCorrespondence.LF.deg u = 0 → (U i).ρ u 0 0 = 1) : V.Unr := by
  obtain ⟨-, j, hs, hj⟩ := h
  refine ⟨eq_zero_of_span j hs _ fun i => by rw [(hj i).1, eq_zero_of_isNilpotent_fin_one₃ _ (U i).nil, Matrix.mul_zero], ?_⟩
  rw [eq_top_iff]
  intro v _
  simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker]
  intro u hu0
  have hρ : ∀ i, (U i).ρ u = 1 := fun i => by
    ext a b
    fin_cases a; fin_cases b
    simpa using hu u i hu0
  have e : V.ρ u - 1 = 0 := eq_zero_of_span j hs _ fun i => by
    rw [Matrix.sub_mul, (hj i).2 u, hρ i, Matrix.mul_one, Matrix.one_mul]
    simp [LocalCorrespondence.LF.nrm]
  simp [e]

theorem rho_one {x : LocalCorrespondence.LF} {n : ℕ} {V : LocalCorrespondence.WD x n} (hV : V.Unr) {g : x.W} (hg : LocalCorrespondence.LF.deg g = 0) : V.ρ g = 1 := by
  have h : ∀ v, (V.ρ g - 1) *ᵥ v = 0 := fun v => by
    have hv : v ∈ V.inv := hV.2 ▸ Submodule.mem_top
    simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker] at hv
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simpa using hv g hg
  rw [← sub_eq_zero]
  ext a b
  have := congrFun (h (Pi.single b 1)) a
  simpa [Matrix.mulVec_single] using this

theorem rho_eq {x : LocalCorrespondence.LF} {n : ℕ} {V : LocalCorrespondence.WD x n} (hV : V.Unr) {Φ Φ' : x.W} (h : LocalCorrespondence.LF.deg Φ = -1)
    (h' : LocalCorrespondence.LF.deg Φ' = -1) : V.ρ Φ' = V.ρ Φ := by
  have hd : LocalCorrespondence.LF.deg (Φ⁻¹ * Φ') = 0 := by
    simp only [LocalCorrespondence.LF.deg] at h h' ⊢
    simp [h, h']
  have e : Φ' = Φ * (Φ⁻¹ * Φ') := by group
  rw [e, map_mul, rho_one hV hd, mul_one]

end ArtinGaloisProofs.F8B_lev
