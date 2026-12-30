import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
set_option autoImplicit false
open scoped Classical Kronecker
noncomputable section
namespace ArtinGaloisProofs.e_swap0
open LocalCorrespondence (WD)
open Matrix

def dOn {M : Type*} [AddCommGroup M] [Module ℂ M] (f : Module.End ℂ M) (S : Submodule ℂ M) : ℂ :=
  if h : ∀ a ∈ S, f a ∈ S then LinearMap.det (f.restrict h) else 0

theorem detOn_eq {n : ℕ} (A : LocalCorrespondence.Mat n) (S : Submodule ℂ (Fin n → ℂ)) : LocalCorrespondence.detOn A S = dOn A.mulVecLin S := rfl

theorem dOn_conj {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : Module.End ℂ M) (g : Module.End ℂ N) (e : M ≃ₗ[ℂ] N) (hfg : ∀ a, e (f a) = g (e a))
    (S : Submodule ℂ M) : dOn g (S.map (e : M →ₗ[ℂ] N)) = dOn f S := by
  have key : (∀ a ∈ S.map (e : M →ₗ[ℂ] N), g a ∈ S.map (e : M →ₗ[ℂ] N)) ↔ ∀ a ∈ S, f a ∈ S := by
    constructor
    · intro h a ha
      have := h (e a) ⟨a, ha, rfl⟩
      rw [← hfg] at this
      obtain ⟨b, hb, hbe⟩ := this
      have : b = f a := e.injective hbe
      exact this ▸ hb
    · rintro h _ ⟨a, ha, rfl⟩
      exact ⟨f a, h a ha, (hfg a)⟩
  unfold dOn
  by_cases h : ∀ a ∈ S, f a ∈ S
  · rw [dif_pos h, dif_pos (key.2 h)]
    let e' := e.submoduleMap S
    have : g.restrict (key.2 h) = (e' : S →ₗ[ℂ] _) ∘ₗ f.restrict h ∘ₗ (e'.symm : _ →ₗ[ℂ] S) := by
      ext ⟨y, hy⟩
      obtain ⟨a, ha, rfl⟩ := hy
      simp only [LinearMap.restrict_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      have h1 : e'.symm ⟨e a, ⟨a, ha, rfl⟩⟩ = ⟨a, ha⟩ := by
        apply e'.injective; rw [LinearEquiv.apply_symm_apply]; ext; simp [e']
      rw [h1]; simp [e', hfg]
    rw [this, LinearMap.det_conj]
  · rw [dif_neg h, dif_neg (fun h' => h (key.1 h'))]

theorem dOn_bot {M : Type*} [AddCommGroup M] [Module ℂ M] (f : Module.End ℂ M) : dOn f ⊥ = 1 := by
  unfold dOn
  rw [dif_pos (by intro a ha; rw [Submodule.mem_bot] at ha; subst ha; simp)]
  exact LinearMap.det_eq_one_of_subsingleton _

variable {x : LocalCorrespondence.LF}

def gInv {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : x.W → Matrix ι ι ℂ) : Submodule ℂ (ι → ℂ) :=
  ⨅ w, ⨅ _ : LocalCorrespondence.LF.deg w = 0, LinearMap.ker (ρ w - 1).mulVecLin
def inertiaMonodromyInvariants {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : x.W → Matrix ι ι ℂ) (N : Matrix ι ι ℂ) : Submodule ℂ (ι → ℂ) :=
  gInv ρ ⊓ LinearMap.ker N.mulVecLin
def gL {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : x.W → Matrix ι ι ℂ) (N : Matrix ι ι ℂ) (Φ : x.W) (s : ℂ) : ℂ :=
  dOn (1 - (x.q : ℂ) ^ (-s) • ρ Φ).mulVecLin (inertiaMonodromyInvariants ρ N)
def gR {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : x.W → Matrix ι ι ℂ) (N : Matrix ι ι ℂ) (Φ : x.W) (s : ℂ) : ℂ :=
  dOn (-(x.q : ℂ) ^ (-s) • ρ Φ).mulVecLin (gInv ρ) / dOn (-(x.q : ℂ) ^ (-s) • ρ Φ).mulVecLin (inertiaMonodromyInvariants ρ N)

theorem inv_eq {n : ℕ} (V : WD x n) : V.inv = gInv (fun w => V.ρ w) := rfl
theorem invN_eq_inertiaMonodromyInvariants {n : ℕ} (V : WD x n) : V.inertiaInvariantsKerMonodromy = inertiaMonodromyInvariants (fun w => V.ρ w) V.N := rfl
theorem invLFactor_eq_matrix_factor {n : ℕ} (V : WD x n) (Φ : x.W) (s : ℂ) : V.WeilDeligneLFactorInv Φ s = gL (fun w => V.ρ w) V.N Φ s := rfl
theorem eps_eq {n : ℕ} (ε : LocalCorrespondence.EpsilonFactorFunction) (V : WD x n) (Φ : x.W) (ψ : AddChar x.K Circle) (s : ℂ) :
    V.eps ε Φ ψ s = ε x ψ (V.tr * LocalCorrespondence.LF.nrm s) * gR (fun w => V.ρ w) V.N Φ s := rfl

def IntertwinesMatrices {ι κ : Type*} [Fintype ι] [Fintype κ] (e : (ι → ℂ) ≃ₗ[ℂ] (κ → ℂ)) (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : Prop :=
  ∀ f, e (A *ᵥ f) = B *ᵥ e f

set_option linter.unusedSectionVars false
section intw
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (e : (ι → ℂ) ≃ₗ[ℂ] (κ → ℂ))

theorem IntertwinesMatrices.one : IntertwinesMatrices e (1 : Matrix ι ι ℂ) 1 := by intro f; simp
theorem IntertwinesMatrices.smul {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (h : IntertwinesMatrices e A B) (c : ℂ) : IntertwinesMatrices e (c • A) (c • B) := by
  intro f; rw [Matrix.smul_mulVec, Matrix.smul_mulVec, map_smul, h]
theorem IntertwinesMatrices.sub {A A' : Matrix ι ι ℂ} {B B' : Matrix κ κ ℂ} (h : IntertwinesMatrices e A B) (h' : IntertwinesMatrices e A' B') :
    IntertwinesMatrices e (A - A') (B - B') := by
  intro f; rw [Matrix.sub_mulVec, Matrix.sub_mulVec, map_sub, h, h']
theorem IntertwinesMatrices.ker {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (h : IntertwinesMatrices e A B) :
    LinearMap.ker B.mulVecLin = (LinearMap.ker A.mulVecLin).map (e : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) := by
  ext y
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · intro hy; refine ⟨e.symm y, ?_, by simp⟩
    apply e.injective; rw [h, LinearEquiv.apply_symm_apply, hy, map_zero]
  · rintro ⟨f, hf, rfl⟩; rw [← h, hf, map_zero]

theorem IntertwinesMatrices.gInv {ρ1 : x.W → Matrix ι ι ℂ} {ρ2 : x.W → Matrix κ κ ℂ} (h : ∀ w, IntertwinesMatrices e (ρ1 w) (ρ2 w)) :
    gInv ρ2 = (gInv ρ1).map (e : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) := by
  ext y
  rw [Submodule.mem_map_equiv]
  simp only [ArtinGaloisProofs.e_swap0.gInv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine forall_congr' fun w => forall_congr' fun _ => ?_
  have := ((h w).sub e (IntertwinesMatrices.one e)) (e.symm y)
  rw [LinearEquiv.apply_symm_apply] at this
  rw [← this]
  exact ⟨fun h0 => e.injective (by rw [h0, map_zero]), fun h0 => by rw [h0, map_zero]⟩

theorem IntertwinesMatrices.inertiaMonodromyInvariants_eq_map {ρ1 : x.W → Matrix ι ι ℂ} {ρ2 : x.W → Matrix κ κ ℂ} {N1 : Matrix ι ι ℂ} {N2 : Matrix κ κ ℂ}
    (h : ∀ w, IntertwinesMatrices e (ρ1 w) (ρ2 w)) (hN : IntertwinesMatrices e N1 N2) :
    inertiaMonodromyInvariants ρ2 N2 = (inertiaMonodromyInvariants ρ1 N1).map (e : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) := by
  unfold ArtinGaloisProofs.e_swap0.inertiaMonodromyInvariants
  rw [Submodule.map_inf _ e.injective, IntertwinesMatrices.gInv e h, hN.ker e]

theorem IntertwinesMatrices.dOn {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (h : IntertwinesMatrices e A B) (S : Submodule ℂ (ι → ℂ)) :
    ArtinGaloisProofs.e_swap0.dOn B.mulVecLin (S.map (e : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))) = ArtinGaloisProofs.e_swap0.dOn A.mulVecLin S :=
  dOn_conj _ _ e (fun a => h a) S

theorem IntertwinesMatrices.gL {ρ1 : x.W → Matrix ι ι ℂ} {ρ2 : x.W → Matrix κ κ ℂ} {N1 : Matrix ι ι ℂ} {N2 : Matrix κ κ ℂ}
    (h : ∀ w, IntertwinesMatrices e (ρ1 w) (ρ2 w)) (hN : IntertwinesMatrices e N1 N2) (Φ : x.W) (s : ℂ) : gL ρ2 N2 Φ s = gL ρ1 N1 Φ s := by
  unfold ArtinGaloisProofs.e_swap0.gL
  rw [IntertwinesMatrices.inertiaMonodromyInvariants_eq_map e h hN]
  exact ((IntertwinesMatrices.one e).sub e ((h Φ).smul e _)).dOn e _

theorem IntertwinesMatrices.gR {ρ1 : x.W → Matrix ι ι ℂ} {ρ2 : x.W → Matrix κ κ ℂ} {N1 : Matrix ι ι ℂ} {N2 : Matrix κ κ ℂ}
    (h : ∀ w, IntertwinesMatrices e (ρ1 w) (ρ2 w)) (hN : IntertwinesMatrices e N1 N2) (Φ : x.W) (s : ℂ) : gR ρ2 N2 Φ s = gR ρ1 N1 Φ s := by
  unfold ArtinGaloisProofs.e_swap0.gR
  rw [IntertwinesMatrices.inertiaMonodromyInvariants_eq_map e h hN, IntertwinesMatrices.gInv e h, ((h Φ).smul e _).dOn e, ((h Φ).smul e _).dOn e]

omit [DecidableEq ι] [DecidableEq κ] in
theorem trace_mulVecLin {μ : Type*} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ ℂ) :
    LinearMap.trace ℂ _ M.mulVecLin = M.trace := by
  rw [← Matrix.toLin'_apply', LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ μ), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']

theorem IntertwinesMatrices.trace {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (h : IntertwinesMatrices e A B) : B.trace = A.trace := by
  have hc : B.mulVecLin = e.conj A.mulVecLin := by
    refine LinearMap.ext fun y => ?_
    simp only [Matrix.mulVecLin_apply, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, LinearEquiv.apply_symm_apply]
  rw [← trace_mulVecLin B, ← trace_mulVecLin A, hc, LinearMap.trace_conj']

theorem IntertwinesMatrices.det {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (h : IntertwinesMatrices e A B) : B.det = A.det := by
  have hc : B.mulVecLin = (e : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) ∘ₗ A.mulVecLin ∘ₗ (e.symm : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)) := by
    refine LinearMap.ext fun y => ?_
    simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, LinearEquiv.apply_symm_apply]
  rw [← LinearMap.det_toLin', ← LinearMap.det_toLin', Matrix.toLin'_apply', Matrix.toLin'_apply', hc, LinearMap.det_conj]
end intw
