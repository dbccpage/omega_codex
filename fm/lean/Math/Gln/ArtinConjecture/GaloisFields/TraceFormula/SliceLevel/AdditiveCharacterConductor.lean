import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.BlockEmbedding
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AutomorphicAnalyticInputs

theorem no_small' (a : ℂ) (h : ∀ n : ℕ, ‖a ^ n - 1‖ ≤ 1 / 2) : a = 1 := by
  have hk : ∀ j : ℕ, (3 / 2 : ℝ) ^ j * ‖a - 1‖ ≤ ‖a ^ (2 ^ j) - 1‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      set u := a ^ (2 ^ j) - 1 with hu
      have e : 2 * u = (a ^ (2 ^ (j + 1)) - 1) - u * u := by
        rw [hu, pow_succ 2 j, pow_mul]; ring
      have h2 : 2 * ‖u‖ ≤ ‖a ^ (2 ^ (j + 1)) - 1‖ + ‖u‖ * ‖u‖ := by
        have := congrArg norm e
        rw [norm_mul, Complex.norm_two] at this
        rw [this]
        exact (norm_sub_le _ _).trans (by rw [norm_mul])
      have hu2 : ‖u‖ * ‖u‖ ≤ ‖u‖ * (1 / 2) := mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
      rw [pow_succ (3 / 2 : ℝ) j]
      nlinarith [mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 3 / 2 by norm_num), norm_nonneg u]
  by_contra hne
  have hpos : 0 < ‖a - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((1 / 2) / ‖a - 1‖) (show (1 : ℝ) < 3 / 2 by norm_num)
  have := (hk j).trans (h _)
  rw [div_lt_iff₀ hpos] at hj
  linarith

section
variable {k : Type} [Field k] [NumberField k]

theorem norm_absNorm_lt_one (v : RamanujanSelberg.Pl k) : ‖((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion k)‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff]
  have h1 := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (R := 𝓞 k) (v := v) ((Ideal.absNorm v.asIdeal : ℕ) : k)
  have e : (((Ideal.absNorm v.asIdeal : ℕ) : k) : v.adicCompletion k) = ((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion k) :=
    map_natCast (algebraMap k (v.adicCompletion k)) _
  rw [e] at h1
  rw [h1, show ((Ideal.absNorm v.asIdeal : ℕ) : k) = algebraMap (𝓞 k) k ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 k) by simp,
    HeightOneSpectrum.valuation_lt_one_iff_mem]
  exact Ideal.absNorm_mem _

theorem valuation_natCast_le_one₂ (v : RamanujanSelberg.Pl k) (n : ℕ) : Valued.v ((n : ℕ) : v.adicCompletion k) ≤ 1 :=
  (natCast_mem (v.adicCompletionIntegers k) n : _)

def infiniteAdeleProjection : RamanujanSelberg.Ad k →+* InfiniteAdeleRing k :=
  { toFun := fun a => a.1, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }

def evK (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+* w.adicCompletion k :=
  { toFun := fun a => a.2 w, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem psi_D (ψ : AddChar (RamanujanSelberg.Ad k) Circle) (hψ : Continuous ψ) : ∃ D : ℕ, 0 < D ∧ ∀ y : RamanujanSelberg.Ad k, y.1 = 0 →
    (∀ v : RamanujanSelberg.Pl k, Valued.v (y.2 v) ≤ Valued.v ((D : ℕ) : v.adicCompletion k)) → ψ y = 1 := by
  set W : Set (RamanujanSelberg.Ad k) := {y | ‖((ψ y : Circle) : ℂ) - 1‖ < 1 / 2} with hWd
  have hcont : Continuous fun y : RamanujanSelberg.Ad k => ‖((ψ y : Circle) : ℂ) - 1‖ :=
    ((continuous_subtype_val.comp hψ).sub continuous_const).norm
  have hW : W ∈ 𝓝 (0 : RamanujanSelberg.Ad k) := (isOpen_lt hcont continuous_const).mem_nhds (by simp [hWd])
  have hW' : W ∈ 𝓝 (((0 : InfiniteAdeleRing k), (0 : FiniteAdeleRing (𝓞 k) k)) :
      InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k) := hW
  obtain ⟨U1, hU1, U2, hU2, hsub⟩ := mem_nhds_prod_iff.1 hW'
  have hopen : ∀ v : RamanujanSelberg.Pl k, IsOpen ((v.adicCompletionIntegers k : Set (v.adicCompletion k))) :=
    fun v => Valued.isOpen_valuationSubring _
  let P := RestrictedProduct (fun v : RamanujanSelberg.Pl k => v.adicCompletion k)
      (fun v => ((v.adicCompletionIntegers k : ValuationSubring _) : Set (v.adicCompletion k))) cofinite
  let U2' : Set P := U2
  have hU2' : U2' ∈ 𝓝 (RestrictedProduct.structureMap (fun v : RamanujanSelberg.Pl k => v.adicCompletion k)
      (fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) cofinite 0) := hU2
  rw [RestrictedProduct.nhds_zero_eq_map_structureMap (R := fun v : RamanujanSelberg.Pl k => v.adicCompletion k)
    (B := fun v => v.adicCompletionIntegers k) hopen, Filter.mem_map, nhds_pi, Filter.mem_pi] at hU2'
  obtain ⟨I, hI, t, ht, hIt⟩ := hU2'
  have hb : ∀ v : RamanujanSelberg.Pl k, ∃ ε > (0 : ℝ), ∀ a : v.adicCompletionIntegers k, ‖(a : v.adicCompletion k)‖ < ε → a ∈ t v := by
    intro v
    obtain ⟨u, hu, hut⟩ := (mem_nhds_subtype _ _ _).1 (ht v)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
    refine ⟨ε, hε, fun a ha => hut (hball ?_)⟩
    simpa [Metric.mem_ball, dist_zero_right] using ha
  choose ε hε hεt using hb
  choose m hm using fun v => exists_pow_lt_of_lt_one (hε v) (norm_absNorm_lt_one v)
  set F := hI.toFinset with hF
  set D := ∏ v ∈ F, (Ideal.absNorm v.asIdeal) ^ m v with hD
  have hnl : ∀ (v : RamanujanSelberg.Pl k) (n : ℕ), ‖((n : ℕ) : v.adicCompletion k)‖ ≤ 1 :=
    fun v n => Valued.toNormedField.norm_le_one_iff.2 (valuation_natCast_le_one₂ v n)
  have hDpos : 0 < D := Finset.prod_pos fun v _ =>
    pow_pos (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v)) _
  have hDn : ∀ v ∈ I, ‖((D : ℕ) : v.adicCompletion k)‖ < ε v := by
    intro v hv
    have hvF : v ∈ F := hI.mem_toFinset.2 hv
    rw [hD, Nat.cast_prod, norm_prod, ← Finset.mul_prod_erase F _ hvF]
    refine lt_of_le_of_lt ?_ (hm v)
    calc ‖((Ideal.absNorm v.asIdeal ^ m v : ℕ) : v.adicCompletion k)‖ *
          ∏ w ∈ F.erase v, ‖((Ideal.absNorm w.asIdeal ^ m w : ℕ) : v.adicCompletion k)‖
        ≤ ‖((Ideal.absNorm v.asIdeal : ℕ) : v.adicCompletion k)‖ ^ m v * 1 := by
          apply mul_le_mul (by rw [Nat.cast_pow, norm_pow])
            (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun w _ => hnl v _))
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
      _ = _ := mul_one _
  have inW : ∀ y : RamanujanSelberg.Ad k, y.1 = 0 → (∀ v : RamanujanSelberg.Pl k, Valued.v (y.2 v) ≤ Valued.v ((D : ℕ) : v.adicCompletion k)) →
      y ∈ W := by
    intro y hy1 hy2
    apply hsub
    refine ⟨?_, ?_⟩
    · show y.1 ∈ U1
      rw [hy1]; exact mem_of_mem_nhds hU1
    · let a : ∀ v : RamanujanSelberg.Pl k, v.adicCompletionIntegers k := fun v => ⟨y.2 v, (hy2 v).trans (valuation_natCast_le_one₂ v D)⟩
      have ha : a ∈ I.pi t := by
        intro v hv
        apply hεt v
        calc ‖((a v : v.adicCompletionIntegers k) : v.adicCompletion k)‖ = ‖y.2 v‖ := rfl
          _ ≤ ‖((D : ℕ) : v.adicCompletion k)‖ := Valued.toNormedField.norm_le_iff.2 (hy2 v)
          _ < ε v := hDn v hv
      exact hIt ha
  refine ⟨D, hDpos, fun y hy1 hy2 => ?_⟩
  have hall : ∀ n : ℕ, ‖((ψ y : Circle) : ℂ) ^ n - 1‖ ≤ 1 / 2 := by
    intro n
    have hn := inW ((n : RamanujanSelberg.Ad k) * y)
      (by change infiniteAdeleProjection ((n : RamanujanSelberg.Ad k) * y) = 0; rw [map_mul]; change _ * y.1 = 0; rw [hy1, mul_zero])
      (by
        intro v
        change Valued.v (evK v ((n : RamanujanSelberg.Ad k) * y)) ≤ _
        rw [map_mul, map_natCast, Valuation.map_mul]
        exact (mul_le_of_le_one_left' (valuation_natCast_le_one₂ v n)).trans (hy2 v))
    have e : ψ ((n : RamanujanSelberg.Ad k) * y) = ψ y ^ n := by rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    simp only [hWd, Set.mem_ofPred_eq, e] at hn
    rw [← Circle.coe_pow]
    exact hn.le
  have h1 := no_small' _ hall
  exact Subtype.ext (by simpa using h1)

end

end ArtinGaloisProofs.SliceLevelBound
