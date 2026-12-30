import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.Semisimplification
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.Traces.CharpolyRootsAnnihilate
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfA
variable {K G : Type} [Field K] [Group G]
def MatrixRepresentation₂.ofHom {d : ℕ} (f : G →* Matrix (Fin d) (Fin d) K) : MatrixRepresentation₂ K G := ⟨d, f.toHomUnits⟩
def MatrixRepresentation₂.tw (τ : MatrixRepresentation₂ K G) (χ : G →* Kˣ) : MatrixRepresentation₂ K G := MatrixRepresentation₂.ofHom (d := τ.1)
  { toFun := fun g => (χ g : K) • (τ.2 g).val
    map_one' := by simp
    map_mul' := fun g h => by simp [smul_smul, mul_comm] }
theorem MatrixRepresentation₂.tw_val (τ : MatrixRepresentation₂ K G) (χ : G →* Kˣ) (g : G) : ((τ.tw χ).2 g).val = (χ g : K) • (τ.2 g).val := rfl
theorem MatrixRepresentation₂.tw_tr (τ : MatrixRepresentation₂ K G) (χ : G →* Kˣ) (g : G) : (τ.tw χ).tr g = χ g * τ.tr g :=
  Matrix.trace_smul (χ g : K) (τ.2 g).val
theorem MatrixRepresentation₂.tw_in {S : Subalgebra K (G → K)} {τ : MatrixRepresentation₂ K G} {χ : G →* Kˣ} (h : τ.HasCoefficientsInSubalgebra S) (hχ : (fun g => (χ g : K)) ∈ S) :
    (τ.tw χ).HasCoefficientsInSubalgebra S := fun u v => S.mul_mem hχ (h u v)
theorem MatrixRepresentation₂.tw_irr {τ : MatrixRepresentation₂ K G} (χ : G →* Kˣ) (h : τ.Irr) : (τ.tw χ).Irr := by
  refine ⟨h.1, ?_⟩
  change Submodule.span K (Set.range fun g => (χ g : K) • (τ.2 g).val) = ⊤
  rw [eq_top_iff, ← h.2, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  have := Submodule.smul_mem _ ((χ g : K)⁻¹) (Submodule.subset_span (R := K)
    (s := Set.range fun g => (χ g : K) • (τ.2 g).val) ⟨g, rfl⟩)
  simpa [smul_smul] using this
theorem MatrixRepresentation₂.tr_mem {S : Subalgebra K (G → K)} {τ : MatrixRepresentation₂ K G} (h : τ.HasCoefficientsInSubalgebra S) : τ.tr ∈ S := by
  have : τ.tr = ∑ u, fun g => (τ.2 g).val u u := by funext g; simp [MatrixRepresentation₂.tr, Matrix.trace]
  rw [this]; exact S.sum_mem fun u _ => h u u
def MatrixRepresentation₂.charpolyRoots₂ (τ : MatrixRepresentation₂ K G) (g : G) : Multiset K := (τ.2 g).val.charpoly.roots
theorem MatrixRepresentation₂.tr_pow [IsAlgClosed K] (τ : MatrixRepresentation₂ K G) (g : G) (j : ℕ) : τ.tr (g ^ j) = ((τ.charpolyRoots₂ g).map (· ^ j)).sum := by
  rw [MatrixRepresentation₂.tr, map_pow, Units.val_pow_eq_pow_val, TracePowersEigenvalues.mat_trace_pow]; rfl
theorem MatrixRepresentation₂.zero_not [IsAlgClosed K] (τ : MatrixRepresentation₂ K G) (g : G) : 0 ∉ τ.charpolyRoots₂ g := fun h => by
  have := (Matrix.isUnits_det_units (τ.2 g)).ne_zero
  rw [Matrix.det_eq_prod_roots_charpoly] at this
  exact this (Multiset.prod_eq_zero h)
theorem MatrixRepresentation₂.eig [IsAlgClosed K] (τ : MatrixRepresentation₂ K G) (g : G) : ∃ (n : ℕ) (la : Fin n → Kˣ), ∀ j, τ.tr (g ^ j) = ∑ k, (la k : K) ^ j := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep (τ.charpolyRoots₂ g)
  have hl : τ.charpolyRoots₂ g = (l : Multiset K) := hl.symm
  refine ⟨l.length, fun k => Units.mk0 l[k] fun h => τ.zero_not g (by rw [hl, ← h]; simp), fun j => ?_⟩
  simp only [Units.val_mk0]
  rw [τ.tr_pow, hl, Multiset.map_coe, Multiset.sum_coe]
  exact (Fin.sum_univ_fun_getElem l (· ^ j)).symm
def Has (S : Subalgebra K (G → K)) (B : G → Multiset K) : Prop := ∃ τ : MatrixRepresentation₂ K G, τ.HasCoefficientsInSubalgebra S ∧ ∀ g, τ.charpolyRoots₂ g = B g
theorem Has.zero (S : Subalgebra K (G → K)) : Has S 0 :=
  ⟨⟨0, 1⟩, fun u => u.elim0, fun g => by simp [MatrixRepresentation₂.charpolyRoots₂, Matrix.charpoly]⟩
theorem Has.add {S : Subalgebra K (G → K)} {B B' : G → Multiset K} (h : Has S B) (h' : Has S B') : Has S (B + B') := by
  obtain ⟨τ, a, b⟩ := h
  obtain ⟨τ', a', b'⟩ := h'
  refine ⟨MatrixRepresentation₂.ofHom (d := τ.1 + τ'.1)
    { toFun := fun g => Matrix.reindexAlgEquiv K K finSumFinEquiv (Matrix.fromBlocks (τ.2 g).val 0 0 (τ'.2 g).val)
      map_one' := by simp
      map_mul' := fun g h => by rw [← map_mul, Matrix.fromBlocks_multiply]; simp }, fun u v => ?_, fun g => ?_⟩
  · change (fun g => Matrix.fromBlocks (τ.2 g).val 0 0 (τ'.2 g).val (finSumFinEquiv.symm u) (finSumFinEquiv.symm v)) ∈ S
    rcases finSumFinEquiv.symm u with u | u <;> rcases finSumFinEquiv.symm v with v | v
    · exact a u v
    · exact S.zero_mem
    · exact S.zero_mem
    · exact a' u v
  · change (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (τ.2 g).val 0 0 (τ'.2 g).val)).charpoly.roots = _
    rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂, Polynomial.roots_mul
      ((Matrix.charpoly_monic _).mul (Matrix.charpoly_monic _)).ne_zero, Pi.add_apply, ← b, ← b']; rfl
theorem Has.sum {S : Subalgebra K (G → K)} {ι : Type} [Fintype ι] (τ : ι → MatrixRepresentation₂ K G) (h : ∀ i, (τ i).HasCoefficientsInSubalgebra S) (n : ι → ℕ) :
    Has S fun g => ∑ i, n i • (τ i).charpolyRoots₂ g := by
  let M : AddSubmonoid (G → Multiset K) := { carrier := {B | Has S B}, zero_mem' := Has.zero S, add_mem' := Has.add }
  have : (∑ i, n i • (τ i).charpolyRoots₂) ∈ M := M.sum_mem fun i _ => M.nsmul_mem ⟨τ i, h i, fun _ => rfl⟩ _
  have e : (fun g => ∑ i, n i • (τ i).charpolyRoots₂ g) = ∑ i, n i • (τ i).charpolyRoots₂ := by funext g; simp
  rw [e]; exact this
theorem reps {ι : Type} [Fintype ι] (s : Setoid ι) : ∃ (N : ℕ) (r : Fin N → ι) (c : ι → Fin N),
    (∀ i, s i (r (c i))) ∧ ∀ a b, s (r a) (r b) → a = b := by
  let e := Fintype.equivFin (Quotient s)
  refine ⟨_, fun a => (e.symm a).out, fun i => e ⟦i⟧, fun i => ?_, fun a b h => ?_⟩
  · simp only [Equiv.symm_apply_apply]; exact s.symm (Quotient.mk_out i)
  · apply e.symm.injective
    rw [← (e.symm a).out_eq, ← (e.symm b).out_eq]; exact Quotient.sound h
end PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfA
