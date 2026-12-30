import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.Integrability
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.CompactMeans.Normalised
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AW ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.SliceCentralCharacter
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)

section eig
variable {n : ℕ} {sp : Prop}

theorem roots_of_char {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ} {e : Fin (2 * n + 1) → ℂ}
    (h : M.charpoly = ∏ i, (X - C (e i))) : M.charpoly.roots = Finset.univ.val.map e := by
  rw [h, Finset.prod_eq_multiset_prod]
  have : (Multiset.map (fun i => X - C (e i)) Finset.univ.val) = (Finset.univ.val.map e).map (fun a => X - C a) := by
    rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]

theorem trace_pow_eig {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ} {e : Fin (2 * n + 1) → ℂ}
    (h : M.charpoly = ∏ i, (X - C (e i))) (d : ℕ) : (M ^ d).trace = ∑ i, e i ^ d := by
  rw [AutomorphicRepresentationsGL.tr_pow, roots_of_char h, Multiset.map_map, Finset.sum_eq_multiset_sum]; rfl

theorem unit_smul (ζ : Circle) (o : grp n sp) : (ζ : ℂ) • o.val.val ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ := by
  have hU := o.val.2
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU]
  have : (ζ : ℂ) * star (ζ : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
  rw [this, one_smul]

theorem eig_ne (ζ : Circle) (o : grp n sp) {e : Fin (2 * n + 1) → ℂ}
    (h : ((ζ : ℂ) • o.val.val).charpoly = ∏ i, (X - C (e i))) (i : Fin (2 * n + 1)) : e i ≠ 0 := by
  intro h0
  have hd := Matrix.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _) (B := (ζ : ℂ) • o.val.val)
  rw [roots_of_char h, ← Finset.prod_eq_multiset_prod] at hd
  have hz : ∏ i, e i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
  rw [hz] at hd
  have hu := unit_smul ζ o
  have : IsUnit ((ζ : ℂ) • o.val.val).det := by
    have := Matrix.UnitaryGroup.det_isUnit ⟨_, hu⟩
    simpa using this
  exact this.ne_zero hd

theorem trace_le (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (hM : M ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ) :
    ‖M.trace‖ ≤ 2 * n + 1 := by
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖M.diag i‖ ≤ ∑ _i : Fin (2 * n + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary hM i i
    _ = 2 * n + 1 := by simp

theorem xLoc_le (ζ : Circle) (p : Bool × ℕ+) (o : grp n sp) : ‖xLoc n sp ζ p o‖ ≤ 2 * n + 2 := by
  have hU : ∀ d : ℕ, ((ζ : ℂ) • o.val.val) ^ d ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ := fun d =>
    pow_mem (unit_smul ζ o) d
  have hU2 : ∀ d : ℕ, o.val.val ^ d ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ := fun d => pow_mem o.val.2 d
  have hs : (1 : ℝ) ≤ Real.sqrt (p.2 : ℕ) := Real.one_le_sqrt.2 (by exact_mod_cast p.2.pos)
  unfold xLoc
  rw [norm_div, div_le_iff₀ (by rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; linarith)]
  have hnum : ‖((if sp then (if p.1 then (starRingEnd ℂ) ((((ζ : ℂ) • o.val.val) ^ (p.2 : ℕ)).trace)
      else (((ζ : ℂ) • o.val.val) ^ (p.2 : ℕ)).trace) else (o.val.val ^ (p.2 : ℕ)).trace) -
      (if ¬ sp ∧ Odd (p.2 : ℕ) then 1 else 0) : ℂ)‖ ≤ 2 * n + 2 := by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖((if sp then (if p.1 then (starRingEnd ℂ) ((((ζ : ℂ) • o.val.val) ^ (p.2 : ℕ)).trace)
        else (((ζ : ℂ) • o.val.val) ^ (p.2 : ℕ)).trace) else (o.val.val ^ (p.2 : ℕ)).trace) : ℂ)‖ ≤ 2 * n + 1 := by
      split_ifs
      · rw [Complex.norm_conj]; exact trace_le _ (hU _)
      · exact trace_le _ (hU _)
      · exact trace_le _ (hU2 _)
    have h2 : ‖((if ¬ sp ∧ Odd (p.2 : ℕ) then 1 else 0) : ℂ)‖ ≤ 1 := by split_ifs <;> simp
    linarith
  have : (0 : ℝ) ≤ 2 * n + 2 := by positivity
  calc _ ≤ (2 * n + 2 : ℝ) := hnum
    _ ≤ (2 * n + 2) * ‖((Real.sqrt (p.2 : ℕ) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact le_mul_of_one_le_right this hs

theorem locMono_le (ζ : Circle) (ν : (Bool × ℕ+) →₀ ℕ) : ∃ C : ℝ, ∀ o : grp n sp, ‖locMono n sp ζ ν o‖ ≤ C := by
  refine ⟨ν.prod fun _ e => ((2 * n + 2 : ℝ)) ^ e, fun o => ?_⟩
  unfold locMono Finsupp.prod
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (xLoc_le ζ p o) _

theorem sym_loc (hsp : sp) (ζ : Circle) (o : grp n sp) {e : Fin (2 * n + 1) → ℂ}
    (h : ((ζ : ℂ) • o.val.val).charpoly = ∏ i, (X - C (e i))) (ν : (Bool × ℕ+) →₀ ℕ) :
    symMono sp e (fun i => (starRingEnd ℂ) (e i)) ν = locMono n sp ζ ν o := by
  unfold symMono locMono
  refine Finsupp.prod_congr fun p _ => ?_
  congr 1
  unfold xLoc
  rw [if_pos hsp]
  congr 2
  split_ifs with hp
  · rw [trace_pow_eig h, map_sum]; simp [map_pow]
  · rw [trace_pow_eig h]
end eig
end ArtinGaloisProofs.SplitUnramifiedTestFunctions
