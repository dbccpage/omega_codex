import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.RestrictionCharacters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeepRestriction.CommonEigenvectors
set_option autoImplicit false
noncomputable section
open Matrix
namespace ArtinGaloisProofs.deepRes

theorem q_ne_zero (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by
  have h : x.q ≠ 0 := by
    unfold LocalCorrespondence.LF.q
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact x.v.ne_bot
  exact_mod_cast h

theorem nrm_ne_zero {x : LocalCorrespondence.LF} (t : ℂ) (w : x.W) : LocalCorrespondence.LF.nrm t w ≠ 0 := by
  unfold LocalCorrespondence.LF.nrm
  rw [Complex.cpow_def_of_ne_zero (q_ne_zero x)]
  exact Complex.exp_ne_zero _

theorem nrm_neg {x : LocalCorrespondence.LF} (t : ℂ) (w : x.W) : LocalCorrespondence.LF.nrm (-t) w = (LocalCorrespondence.LF.nrm t w)⁻¹ := by
  unfold LocalCorrespondence.LF.nrm
  rw [mul_neg, Complex.cpow_neg]

theorem nrm_deg0 {x : LocalCorrespondence.LF} (t : ℂ) (w : x.W) (h : LocalCorrespondence.LF.deg w = 0) : LocalCorrespondence.LF.nrm t w = 1 := by
  unfold LocalCorrespondence.LF.nrm
  rw [h]
  simp

theorem inj_of_isSum {z : LocalCorrespondence.LF} {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} {Us : ∀ i, LocalCorrespondence.WD z (d i)}
    {s : ι → ℂ} {U : LocalCorrespondence.WD z n} (h : LocalCorrespondence.WD.IsSum Us s U) :
    ∃ j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ, (∀ i, Function.Injective (j i).mulVecLin) ∧
      ∀ i w, U.ρ w * j i = LocalCorrespondence.LF.nrm (s i) w • (j i * (Us i).ρ w) := by
  classical
  obtain ⟨hn, j, hsp, hj⟩ := h
  refine ⟨j, fun i => ?_, fun i w => (hj i).2 w⟩
  let Φ : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] (Fin n → ℂ) := ∑ i, (j i).mulVecLin ∘ₗ LinearMap.proj i
  have hΦ : ∀ i (x : Fin (d i) → ℂ), Φ (Pi.single i x) = j i *ᵥ x := by
    intro i x
    show (∑ k, (j k).mulVecLin ∘ₗ LinearMap.proj k) (Pi.single i x) = _
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, mulVecLin_apply]
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, mulVec_zero]) (by simp),
      Pi.single_eq_same]
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hsp]
    refine iSup_le fun i => ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨Pi.single i x, by rw [hΦ]; rfl⟩
  have hinj : Function.Injective Φ := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hsurj
    · rw [Module.finrank_pi_fintype, Module.finrank_fin_fun]
      simp only [Module.finrank_fin_fun]
      exact hn.symm
  intro x y hxy
  have h1 : Φ (Pi.single i x) = Φ (Pi.single i y) := by
    rw [hΦ, hΦ]
    exact hxy
  exact Pi.single_injective i (hinj h1)

def weilDeligneOfCharacter {z : LocalCorrespondence.LF} (θ : z.W →* ℂˣ) (hs : IsOpen {w | θ w = 1}) : LocalCorrespondence.WD z 1 where
  ρ := (Matrix.scalar (Fin 1) : ℂ →+* LocalCorrespondence.Mat 1).toMonoidHom.comp ((Units.coeHom ℂ).comp θ)
  N := 0
  smooth := by
    convert hs using 1
    ext w
    simp only [Set.mem_setOf_eq, MonoidHom.coe_comp, Function.comp_apply, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe, Units.coeHom_apply]
    constructor
    · intro h
      have h2 := congrFun (congrFun h 0) 0
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h2
      exact Units.ext h2
    · intro h
      rw [h]
      simp
  nil := IsNilpotent.zero
  rel := fun w => by simp
  ss := fun w => by
    have h1 : (Matrix.scalar (Fin 1) ((θ w : ℂˣ) : ℂ)).mulVecLin =
        ((θ w : ℂˣ) : ℂ) • (LinearMap.id : Module.End ℂ (Fin 1 → ℂ)) := by
      ext v j
      simp [Matrix.mulVecLin_apply, Pi.single_apply]
    simp only [MonoidHom.coe_comp, Function.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      Units.coeHom_apply]
    rw [h1]
    exact Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id

theorem weilDeligneOfCharacter_rho {z : LocalCorrespondence.LF} (θ : z.W →* ℂˣ) (hs : IsOpen {w | θ w = 1}) (w : z.W) :
    (weilDeligneOfCharacter θ hs).ρ w = ((θ w : ℂˣ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  simp [weilDeligneOfCharacter, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

def ss0 {z : LocalCorrespondence.LF} {m : ℕ} (V : LocalCorrespondence.WD z m) : LocalCorrespondence.WD z m := ⟨V.ρ, 0, V.smooth, IsNilpotent.zero, fun w => by simp, V.ss⟩

theorem aW_eq_aW_ss0_of_inv_eq_bot {z : LocalCorrespondence.LF} {m : ℕ} (ε : LocalCorrespondence.EpsilonFactorFunction) (V : LocalCorrespondence.WD z m) (hinv : V.inv = ⊥) :
    ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (ss0 V) := by
  have h1 : V.inertiaInvariantsKerMonodromy = (ss0 V).inertiaInvariantsKerMonodromy := by
    simp only [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy]
    rw [show (ss0 V).inv = V.inv from rfl, hinv]
    simp
  have hfun : LocalCorrespondence.WD.eps ε V = LocalCorrespondence.WD.eps ε (ss0 V) := by
    funext Φ ψ s
    unfold LocalCorrespondence.WD.eps
    rw [h1]
    rfl
  unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
  rw [hfun]

end ArtinGaloisProofs.deepRes
