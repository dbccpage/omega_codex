import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.ExtensionByDensity
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open ArtinSoluble.Z.K (padicEmb idem Induces)
open ArtinSoluble.Z.K.Ad
open ArtinSoluble.X.Katz ArtinSoluble.X.Katz.MatrixCoordinates₂
open scoped Classical
namespace ArtinAllFieldsLemmas.FourierVariablePoint
variable {k K n : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [Fintype n] [DecidableEq n] {N : ℕ}

theorem exists_den (x : k) : ∃ m : ℕ, m ≠ 0 ∧ IsIntegral ℤ ((m : k) * x) := by
  obtain ⟨y, y0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ k).2 (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  refine ⟨y.natAbs, by simpa using y0, ?_⟩
  rw [zsmul_eq_mul] at hy
  rcases Int.natAbs_eq y with h | h <;> rw [h] at hy
  · simpa using hy
  · simpa using hy.neg

theorem exists_den_map {M : Type} [AddCommGroup M] [Module.Finite ℤ M] (f : M →+ k) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ a, IsIntegral ℤ ((D : k) * f a) := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ M).FG)
  choose m m0 hm using fun a : M => exists_den (f a)
  refine ⟨∏ a ∈ s, m a, Finset.prod_ne_zero_iff.2 fun a _ => m0 a, fun a => ?_⟩
  induction (show a ∈ Submodule.span ℤ (s : Set M) by rw [hs]; trivial) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_coe.1 hx)
    rw [hc, Nat.cast_mul, mul_comm (m x : k), mul_assoc]
    exact ((isIntegral_algebraMap (R := ℤ) (A := k) (x := (c : ℤ))).mul (hm x) : _) |> (by simpa using ·)
  | zero => simpa using isIntegral_zero
  | add x y _ _ hx hy => rw [map_add, mul_add]; exact hx.add hy
  | smul z x _ hx => rw [map_zsmul, zsmul_eq_mul, mul_left_comm]; exact (isIntegral_algebraMap (R := ℤ) (x := z)).mul hx

variable (k n) in
def diag : (n → k) →+ (n → ArtinGalois.Z.FiniteAdeles₈ k) := (algebraMap k (ArtinGalois.Z.FiniteAdeles₈ k)).toAddMonoidHom.compLeft n

variable (K N) in
def adelicMatrixHom : SquareMatrix₂ N K →+ SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K) := (algebraMap K (ArtinGalois.Z.FiniteAdeles₈ K)).toAddMonoidHom.mapMatrix

theorem dense_diag : DenseRange (diag k n) := DenseRange.piMap fun _ : n => denseRange_algebraMap

theorem denseRange_dmat : DenseRange (adelicMatrixHom K N) :=
  DenseRange.piMap (f := fun (_ : Fin N) (v : Fin N → K) => fun j => algebraMap K (ArtinGalois.Z.FiniteAdeles₈ K) (v j))
    fun _ : Fin N => DenseRange.piMap fun _ : Fin N => denseRange_algebraMap

theorem lin_apply (b : Module.Basis n k (SquareMatrix₂ N K)) (x : n → ArtinGalois.Z.FiniteAdeles₈ k) :
    lin b x = ∑ i, up k K (x i) • (b i).map (algebraMap K (ArtinGalois.Z.FiniteAdeles₈ K)) := rfl

theorem continuous_lin (b : Module.Basis n k (SquareMatrix₂ N K)) : Continuous (lin b) :=
  continuous_finsetSum _ fun i _ => ((continuous_up k K).comp (continuous_apply i)).smul continuous_const

theorem lin_smul (b : Module.Basis n k (SquareMatrix₂ N K)) (c : ArtinGalois.Z.FiniteAdeles₈ k) (x : n → ArtinGalois.Z.FiniteAdeles₈ k) :
    lin b (c • x) = up k K c • lin b x := by
  simp only [lin_apply, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul, up_mul]

theorem lin_diag (b : Module.Basis n k (SquareMatrix₂ N K)) (l : SquareMatrix₂ N K) : lin b (diag k n (b.repr l)) = adelicMatrixHom K N l := by
  conv_rhs => rw [← b.sum_repr l, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Matrix.ext fun r s => ?_
  show up k K (algebraMap k _ (b.repr l i)) * algebraMap K _ (b i r s) = algebraMap K _ ((b.repr l i • b i) r s)
  rw [up_alg, Matrix.smul_apply, Algebra.smul_def, map_mul]

theorem lin_entry (b : Module.Basis n k (SquareMatrix₂ N K)) (x : n → ArtinGalois.Z.FiniteAdeles₈ k) (r s : Fin N) :
    lin b x r s = ∑ i, up k K (x i) * algebraMap K _ (b i r s) := by
  simp [lin_apply, Matrix.sum_apply]

theorem exists_inv (b : Module.Basis n k (SquareMatrix₂ N K)) : ∃ G : SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K) →+ (n → ArtinGalois.Z.FiniteAdeles₈ k), Continuous G ∧
    (∀ x, G (lin b x) = x) ∧ ∀ y, lin b (G y) = y := by
  let ι₀ : Matrix (Fin N) (Fin N) (𝓞 K) →+ SquareMatrix₂ N K := (algebraMap (𝓞 K) K).toAddMonoidHom.mapMatrix
  choose D D0 hD using fun i : n => exists_den_map (k := k)
    (((Pi.evalAddMonoidHom (fun _ : n => k) i).comp b.equivFun.toLinearMap.toAddMonoidHom).comp ι₀)
  obtain ⟨G, cG, eG⟩ := ext_exists (adelicMatrixHom K N) denseRange_dmat ((diag k n).comp b.equivFun.toLinearMap.toAddMonoidHom) (by
    intro U hU
    obtain ⟨m, m0, hm⟩ := absorb (S := Set.univ.pi fun _ : n => (integralFiniteAdeles₈ k : Set (ArtinGalois.Z.FiniteAdeles₈ k)))
      (isCompact_univ_pi fun _ => isCompact_integral_finiteAdeles) hU
    set E : ℕ := m * ∏ i, D i with hE
    have E0 : E ≠ 0 := mul_ne_zero m0 (Finset.prod_ne_zero_iff.2 fun i _ => D0 i)
    refine mem_map.2 (mem_comap.2 ⟨{L : SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K) | ∀ r s, algebraMap K _ ((E : K)⁻¹) * L r s ∈ integralFiniteAdeles₈ K}, ?_, fun l hl => ?_⟩)
    · exact eventually_all.2 fun r => eventually_all.2 fun s =>
        ((continuous_apply_apply r s).tendsto' (0 : SquareMatrix₂ N (ArtinGalois.Z.FiniteAdeles₈ K)) 0 rfl).eventually (mem_nhds_scaled K _)
    · simp only [mem_preimage, mem_ofPred_eq] at hl
      have hl' : ∀ r s, algebraMap K (ArtinGalois.Z.FiniteAdeles₈ K) ((E : K)⁻¹ * l r s) ∈ integralFiniteAdeles₈ K := fun r s => by
        rw [map_mul]; exact hl r s
      choose a ha using fun r s => of_alg_mem (hl' r s)
      have el : l = E • ι₀ (Matrix.of a) := by
        ext r s
        simp [ι₀, ha, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 E0 : (E : K) ≠ 0)]
      have := hm (fun i => algebraMap k _ ((∏ j, D j : ℕ) * b.equivFun (ι₀ (Matrix.of a)) i)) fun i _ => by
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem D (Finset.mem_univ i)
        have hi : IsIntegral ℤ (((∏ j, D j : ℕ) : k) * b.equivFun (ι₀ (Matrix.of a)) i) := by
          rw [hc, Nat.cast_mul, mul_comm (D i : k), mul_assoc]
          exact ((isIntegral_algebraMap (R := ℤ) (A := k) (x := (c : ℤ))).mul (hD i (Matrix.of a))) |> (by simpa using ·)
        exact alg_mem (k := k) ⟨_, hi⟩
      show (diag k n) (b.equivFun l) ∈ U
      convert this using 1
      funext i
      show algebraMap k (ArtinGalois.Z.FiniteAdeles₈ k) (b.equivFun l i) = m • algebraMap k (ArtinGalois.Z.FiniteAdeles₈ k) _
      rw [el, map_nsmul, Pi.smul_apply, hE, mul_smul, map_nsmul, nsmul_eq_mul (∏ j, D j)])
  refine ⟨G, cG, fun x => ?_, fun y => ?_⟩
  · refine dense_diag.induction_on x (isClosed_eq (cG.comp (continuous_lin b)) continuous_id) fun a => ?_
    have h := lin_diag b (b.equivFun.symm a)
    have e : (b.repr (b.equivFun.symm a) : n → k) = a := b.equivFun.apply_symm_apply a
    rw [e] at h
    rw [h, eG]
    exact congrArg (diag k n) e
  · refine denseRange_dmat.induction_on y (isClosed_eq ((continuous_lin b).comp cG) continuous_id) fun l => ?_
    rw [eG]
    exact lin_diag b l

end ArtinAllFieldsLemmas.FourierVariablePoint
