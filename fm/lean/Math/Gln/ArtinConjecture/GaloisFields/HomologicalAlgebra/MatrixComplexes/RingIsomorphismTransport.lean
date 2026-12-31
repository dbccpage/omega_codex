import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.OpenLevel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelGluing
open ArtinGalois.Fam
section tr
variable {R R' : Type} [CommRing R] [CommRing R'] (e : R ≃+* R') {rk : ℕ → ℕ}

theorem mv_map {a b : ℕ} (M : Matrix (Fin a) (Fin b) R) (x : Fin b → R) :
    M.map e *ᵥ (fun k => e (x k)) = fun k => e ((M *ᵥ x) k) := by
  funext k
  exact (RingHom.map_mulVec (e : R →+* R') M x k).symm

theorem eq_of_comp_ringEquiv_eq {a : ℕ} (x y : Fin a → R) (h : (fun k => e (x k)) = fun k => e (y k)) : x = y := by
  funext k; exact e.injective (congrFun h k)

theorem ringEquiv_apply_symm_apply_vec {a : ℕ} (y : Fin a → R') : (fun k => e ((fun k => e.symm (y k)) k)) = y := by
  funext k; simp

variable (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R)

theorem map_mem_cycles_iff (i : ℕ) (x : Fin (rk i) → R) :
    (fun k => e (x k)) ∈ Cy (fun i => (d i).map e) i ↔ x ∈ Cy d i := by
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  rw [mv_map]
  constructor
  · intro h; exact eq_of_comp_ringEquiv_eq e _ _ (by rw [h]; funext k; simp)
  · intro h; rw [h]; funext k; simp

theorem bd_iff (i : ℕ) (x : Fin (rk i) → R) :
    (fun k => e (x k)) ∈ Bd (fun i => (d i).map e) i ↔ x ∈ Bd d i := by
  cases i with
  | zero =>
    simp only [Bd, Submodule.mem_bot]
    constructor
    · intro h; exact eq_of_comp_ringEquiv_eq e _ _ (by rw [h]; funext k; simp)
    · intro h; rw [h]; funext k; simp
  | succ j =>
    simp only [Bd, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨fun k => e.symm (y k), eq_of_comp_ringEquiv_eq e _ _ ?_⟩
      rw [← mv_map, ringEquiv_apply_symm_apply_vec, hy]
    · rintro ⟨y, rfl⟩
      exact ⟨fun k => e (y k), mv_map e _ _⟩

def cyE (i : ℕ) : Cy d i →ₛₗ[(e : R →+* R')] Cy (fun i => (d i).map e) i where
  toFun x := ⟨fun k => e (x.1 k), (map_mem_cycles_iff e d i x.1).2 x.2⟩
  map_add' x y := by ext k; simp
  map_smul' r x := by ext k; simp

def trE (i : ℕ) : MatrixComplexCohomology d i →ₛₗ[(e : R →+* R')] MatrixComplexCohomology (fun i => (d i).map e) i :=
  Submodule.mapQ _ _ (cyE e d i) (by
    intro x hx
    simp only [Submodule.mem_comap, Submodule.coe_subtype] at hx ⊢
    exact (bd_iff e d i x.1).2 hx)

theorem trE_bijective (i : ℕ) : Function.Bijective (trE e d i) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using Submodule.Quotient.induction_on with
    | H x =>
    rw [trE, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    rw [Submodule.Quotient.mk_eq_zero]
    simp only [Submodule.mem_comap, Submodule.coe_subtype] at hz ⊢
    exact (bd_iff e d i x.1).1 hz
  · intro z
    induction z using Submodule.Quotient.induction_on with
    | H y =>
    have hy : (fun k => e ((fun k => e.symm (y.1 k)) k)) ∈ Cy (fun i => (d i).map e) i := by
      rw [ringEquiv_apply_symm_apply_vec]; exact y.2
    refine ⟨Submodule.Quotient.mk ⟨fun k => e.symm (y.1 k), (map_mem_cycles_iff e d i _).1 hy⟩, ?_⟩
    rw [trE, Submodule.mapQ_apply]
    congr 1
    ext k
    simp [cyE]

theorem trE_hmapF {rk' : ℕ → ℕ} {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) R}
    {F : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) R} (hF : IsCM d d' F) (i : ℕ) (z : MatrixComplexCohomology d i) :
    trE e d' i (cohomologyMapOfChainMap hF i z) = cohomologyMapOfChainMap (IsCM.map hF (e : R →+* R')) i (trE e d i z) := by
  induction z using Submodule.Quotient.induction_on with
  | H x =>
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  ext k
  show e ((F i *ᵥ x.1) k) = ((F i).map e *ᵥ fun k => e (x.1 k)) k
  rw [mv_map]
end tr
end ArtinGaloisProofs.FiniteModelGluing
