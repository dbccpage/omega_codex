import Gln.ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
set_option autoImplicit false
open scoped Matrix Classical
noncomputable section
namespace ArtinGaloisProofs.LocalParameterComposite
open LocalCorrespondence (WD)
open ArtinGalois.Par

variable {x : LocalCorrespondence.LF} {n : ℕ}

def chr (c : WD x 1) : x.W →* ℂˣ :=
  MonoidHom.toHomUnits ((Matrix.detMonoidHom : LocalCorrespondence.Mat 1 →* ℂ).comp c.ρ)

theorem chr_apply (c : WD x 1) (w : x.W) : (chr c w : ℂ) = c.ρ w 0 0 := Matrix.det_fin_one _

theorem rho_one (c : WD x 1) (w : x.W) : c.ρ w = (chr c w : ℂ) • (1 : LocalCorrespondence.Mat 1) := by
  ext i j; fin_cases i; fin_cases j; simp [chr_apply]

theorem chr_open (c : WD x 1) : IsOpen {w | chr c w = 1} := by
  have e : {w | chr c w = 1} = {w | c.ρ w = 1} := by
    ext w
    simp only [Set.mem_setOf_eq, Units.ext_iff, chr_apply, Units.val_one]
    constructor
    · intro h; ext i j; fin_cases i; fin_cases j; simpa using h
    · intro h; simp [h]
  rw [e]; exact c.smooth

def eig (V : WD x n) (μ : x.W →* ℂˣ) : Submodule ℂ (Fin n → ℂ) :=
  ⨅ w, LinearMap.ker (V.ρ w - (μ w : ℂ) • (1 : LocalCorrespondence.Mat n)).mulVecLin

theorem mem_eig {V : WD x n} {μ : x.W →* ℂˣ} {a : Fin n → ℂ} :
    a ∈ eig V μ ↔ ∀ w, V.ρ w *ᵥ a = (μ w : ℂ) • a := by
  simp [eig, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    Matrix.smul_mulVec, sub_eq_zero]

theorem mult_eq (V : WD x n) (μ : x.W →* ℂˣ) : mult V μ = Module.finrank ℂ (eig V μ) := rfl

theorem sum_mult_le_n (V : WD x n) (s : Finset (x.W →* ℂˣ)) : ∑ c ∈ s, mult V c ≤ n := by
  have hli : LinearIndependent ℂ (fun c : s => (((Units.coeHom ℂ).comp (c : x.W →* ℂˣ) : x.W →* ℂ) : x.W → ℂ)) :=
    (linearIndependent_monoidHom x.W ℂ).comp (fun c : s => (Units.coeHom ℂ).comp (c : x.W →* ℂˣ))
      (fun a b hab => Subtype.ext (MonoidHom.ext fun w => Units.ext (DFunLike.congr_fun hab w)))
  let g : (∀ c : s, eig V (c : x.W →* ℂˣ)) →ₗ[ℂ] (Fin n → ℂ) :=
    ∑ c : s, (eig V (c : x.W →* ℂˣ)).subtype.comp (LinearMap.proj c)
  have hga : ∀ a, g a = ∑ c : s, (a c : Fin n → ℂ) := fun a => by simp [g, LinearMap.sum_apply]
  have hg : Function.Injective g := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun a ha => funext fun c => Subtype.ext (funext fun k => ?_))
    rw [hga] at ha
    have h0 : ∀ w, ∑ c : s, ((c : x.W →* ℂˣ) w : ℂ) • (a c : Fin n → ℂ) = 0 := fun w => by
      have h1 := congrArg (V.ρ w *ᵥ ·) ha
      simp only [Matrix.mulVec_sum, Matrix.mulVec_zero] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun c _ => (mem_eig.1 (a c).2 w).symm
    have h2 := Fintype.linearIndependent_iff.1 hli (fun c => (a c : Fin n → ℂ) k) (funext fun w => by
      have h := congrFun (h0 w) k
      rw [Finset.sum_apply, Pi.zero_apply] at h
      rw [Finset.sum_apply, Pi.zero_apply, ← h]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [mul_comm]) c
    simpa using h2
  have := LinearMap.finrank_le_finrank_of_injective hg
  rw [Module.finrank_pi_fintype, Module.finrank_fin_fun] at this
  rwa [← Finset.sum_coe_sort]

theorem finrank_iSup_le' {ι : Type} (s : Finset ι) (p : ι → Submodule ℂ (Fin n → ℂ)) :
    Module.finrank ℂ (⨆ i ∈ s, p i : Submodule ℂ (Fin n → ℂ)) ≤ ∑ i ∈ s, Module.finrank ℂ (p i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.iSup_insert, Finset.sum_insert hj]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

theorem mult_all {y : LocalCorrespondence.LF} (E : LocalCorrespondence.Ext x y) (hs : ∀ g', ∃ g, E.Im g' g) {m : ℕ} (χ : Fin m → WD x 1)
    (X : WD x m) (hX : WD.IsSum χ 0 X) (U P : WD y m) (hU : WD.IsRes E X U)
    (hP : ∀ (μ : x.W →* ℂˣ) (μ' : y.W →* ℂˣ), IsOpen {g | μ g = 1} → (∀ g' g, E.Im g' g → μ' g' = μ g) →
      mult P μ' = mult U μ') (ν : y.W →* ℂˣ) : mult P ν = mult U ν := by
  choose c hc using fun i => ArtinGaloisProofs.LocalParameterResInd.res_ex E (χ i)
  have hcomp : ∀ i g' g, E.Im g' g → chr (c i) g' = chr (χ i) g := by
    intro i g' g hg
    obtain ⟨Y, -, hY⟩ := hc i
    have h := hY g' g hg
    rw [rho_one (c i), rho_one (χ i)] at h
    have h2 := congrFun (congrFun h 0) 0
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
      smul_eq_mul] at h2
    have hne : (Y : LocalCorrespondence.Mat 1) 0 0 ≠ 0 := by
      have h3 := ((Matrix.isUnit_iff_isUnit_det _).1 Y.isUnit).ne_zero
      rwa [Matrix.det_fin_one] at h3
    exact Units.ext (mul_right_cancel₀ hne h2)
  have hPi : ∀ i, mult P (chr (c i)) = mult U (chr (c i)) := fun i =>
    hP (chr (χ i)) (chr (c i)) (chr_open (χ i)) (hcomp i)
  obtain ⟨-, j, hj, hjj⟩ := hX
  obtain ⟨T, -, hT⟩ := hU
  have hsub : ∀ i, LinearMap.range ((T : LocalCorrespondence.Mat m) * j i).mulVecLin ≤ eig U (chr (c i)) := by
    rintro i _ ⟨v, rfl⟩
    rw [mem_eig]
    intro g'
    obtain ⟨g, hg⟩ := hs g'
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc, hT g' g hg, Matrix.mul_assoc, (hjj i).2 g, rho_one (χ i), ← hcomp i g' g hg]
    simp [LocalCorrespondence.LF.nrm, Matrix.mul_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  set C : Finset (y.W →* ℂˣ) := Finset.univ.image fun i => chr (c i)
  have hge : m ≤ ∑ c' ∈ C, mult U c' := by
    have htop : (⊤ : Submodule ℂ (Fin m → ℂ)) ≤ ⨆ c' ∈ C, eig U c' := by
      have e1 : (⊤ : Submodule ℂ (Fin m → ℂ)) = (⨆ i, LinearMap.range (j i).mulVecLin).map (T : LocalCorrespondence.Mat m).mulVecLin := by
        rw [hj, Submodule.map_top, eq_comm, LinearMap.range_eq_top]
        intro yv
        exact ⟨(T⁻¹ : GL (Fin m) ℂ).val *ᵥ yv, by simp [Matrix.mulVec_mulVec]⟩
      rw [e1, Submodule.map_iSup]
      refine iSup_le fun i => ?_
      rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul]
      exact (hsub i).trans (le_biSup (fun c' => eig U c') (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have h1 := Submodule.finrank_mono htop
    rw [finrank_top, Module.finrank_fin_fun] at h1
    exact h1.trans (finrank_iSup_le' C _)
  have hCeq : ∀ c' ∈ C, mult P c' = mult U c' := by
    intro c' hc'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc'
    exact hPi i
  by_cases hν : ν ∈ C
  · exact hCeq ν hν
  · have hPs := sum_mult_le_n P (insert ν C)
    have hUs := sum_mult_le_n U (insert ν C)
    rw [Finset.sum_insert hν] at hPs hUs
    rw [Finset.sum_congr rfl hCeq] at hPs
    have hge' : m ≤ C.sum (mult U) := hge
    omega

end ArtinGaloisProofs.LocalParameterComposite
