import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Defs
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Model.Laws
import Gln.ForMathlib.ValuedLattice.RealFiltration.IntegerJumps

open NumberField IsDedekindDomain RankModule ValuedModule PlaceModule CatZeroCone EuclideanCone
  RealFiltration
open scoped NNReal

noncomputable section

variable {K G : Type} [Field K] [NumberField K] [Monoid G] {M : RankModule K}
  {𝒟 : M.toValuedModule.SubspaceFamily}

variable {action : M.Action G} {L : GlobalLattices action}
  {ι κ : Type} [Fintype ι] [Fintype κ] {s : Finset (HeightOneSpectrum (𝓞 K))}

theorem GlobalLattices.mapsLattices_pow (t : Matrix Unit ι (𝓞 K)) (S) (x : _ → M.Filtration) :
    L.MapsLattices s t 1 S (x · |>.pow ι) x :=
  ⟨t, by simp, fun _ _ => (L _).mapsReesLattice_pow t S _⟩

variable (L s) in
def GlobalLattices.pair (y : M.Filtration) (x : HeightOneSpectrum (𝓞 K) → M.Filtration) : ℝ :=
  ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * (L 𝔭).pairing.pair y (x 𝔭)

theorem GlobalLattices.pair_translate {y : M.Filtration} {R : ℕ} (hy : y.HasIntegerJumps R) (x) :
    L.pair s (y.translate R) x =
      ∑ j ∈ Finset.range (2 * R), L.degreeChange s x (y.step (R - j)) := by
  have volumes (P : FiltrationPairing (M.Sub Unit) 1) (z) : P.pair (y.translate R) z =
      ∑ j ∈ Finset.range (2 * R), P.degreeChange z (y.step (R - j)) := by
    rw [P.translate_left, P.eq_lovasz hy.isFinite]
    exact eq_sub_iff_add_eq.1 (hy.lovasz_eq_sum (P.degreeChange_bot _))
  simp only [pair, degreeChange, volumes, Finset.mul_sum, Finset.sum_comm (s := s)]

namespace SubspaceHeight

variable (d : SubspaceHeight L 𝒟)

theorem slope_inequality_row {S : M.Sub ι} {U : M.Sub Unit} (hS : S ∈ 𝒟 ι) (hU : U ∈ 𝒟 Unit)
    {ϱ : ι → ℝ} (pos : ∀ i, 0 < ϱ i) {r : Matrix Unit ι (𝓞 K)} {n b : ℝ}
    (norm_le : ∑ i, house (r () i : K) * ϱ i ≤ n * b.exp) {c x z}
    (maps : L.MapsLattices s r c S x z) : letI V := S.mapSup (r.mapAlgebraMap K) U
    letI Z := S.infComap (r.mapAlgebraMap K) U
    d.boxDeg ϱ S + L.degreeChange s x S + (d.deg U + L.degreeChange s z U) ≤
      d.boxDeg ϱ Z + L.degreeChange s x Z + (d.deg V + L.degreeChange s z V) +
        (b - meanLogAbs (c : K)) * (dim V - dim U) + (4 + Real.log (1 + n)) := by
  set V := S.mapSup (r.mapAlgebraMap K) U
  set Z := S.infComap (r.mapAlgebraMap K) U
  have nonneg : 0 ≤ n := nonneg_of_mul_nonneg_left ((Finset.sum_nonneg fun i _ =>
    mul_nonneg (house_nonneg _) (pos i).le).trans norm_le) b.exp_pos
  have radii (j) : ∑ i, house (r j i : K) * ϱ i + b.exp * 1 ≤ (1 + n) * b.exp * 1 := by linarith
  have exact : d.boxDeg ϱ S + L.degreeChange s x S +
      (d.boxDeg (b.exp • 1) U + L.degreeChange s z U) + meanLogAbs (c : K) * (dim V - dim U) ≤
        d.boxDeg ϱ Z + L.degreeChange s x Z +
          (d.boxDeg (((1 + n) * b.exp) • 1) V + L.degreeChange s z V) :=
    d.slope_inequality hS hU pos (by simp [b.exp_pos]) radii maps
  have hV : V ∈ 𝒟 Unit := d.isClosedUnderMatrices.mapSup hS _ hU
  rw [boxDeg_smul hU (by simp) b.exp_pos, boxDeg_smul hV (by simp) (by positivity),
    Real.log_mul (by positivity) b.exp_ne_zero, Real.log_exp] at exact
  have le_one : Real.log (1 + n) * dim V ≤ Real.log (1 + n) := mul_le_of_le_one_right
    (Real.log_nonneg (by linarith)) (by simpa [dim_top] using dim_mono (le_top (a := V)))
  linear_combination exact + le_one + (d.boxDeg_sub_deg_mem hU).1 + (d.boxDeg_sub_deg_mem hV).2 +
    Real.log_two_lt_d9

theorem approx_supermodular_deg_add_sum_degreeChange (x : _ → M.Filtration) :
    let χ (U : M.Sub Unit) := d.deg U + L.degreeChange s x U
    ∀ U ∈ 𝒟 Unit, ∀ V ∈ 𝒟 Unit, χ U + χ V ≤ χ (U ⊔ V) + χ (U ⊓ V) + 8 := by
  intro χ U hU V hV
  have slope : d.boxDeg 1 U + L.degreeChange s x U + χ V ≤
      d.boxDeg 1 (U ⊓ V) + L.degreeChange s x (U ⊓ V) + χ (U ⊔ V) + (4 + Real.log 2) := by
    have maps : L.MapsLattices s 1 1 U x x := ⟨1, by simp, fun i _ _ _ _ => by simp⟩
    simpa [one_add_one_eq_two] using! d.slope_inequality_row hU hV (ϱ := 1) (by simp)
      (b := 0) (n := 1) (by simp [house]) maps
  have meet : U ⊓ V ∈ 𝒟 Unit := by simpa using d.isClosedUnderMatrices.infComap hU 1 hV
  simp only [χ] at slope ⊢
  linarith [(d.boxDeg_sub_deg_mem hU).1, (d.boxDeg_sub_deg_mem meet).2, Real.log_two_lt_d9]

end SubspaceHeight

def AdelicModel.pairing {F : Type} [Field F] [NumberField F] (A : AdelicModel F) (u : 𝓞 F) :
    FiltrationPairing (A.M.Sub Unit) (meanLogAbs (u : F)) :=
  .sum (primeSupport u)
    (fun 𝔭 => (A.lattices 𝔭).pairing.scale (𝔭.nnord u) 𝔭.normalizedLogNorm_pos.le (mul_one _).symm)
    (meanLogAbs_eq_sum u)
