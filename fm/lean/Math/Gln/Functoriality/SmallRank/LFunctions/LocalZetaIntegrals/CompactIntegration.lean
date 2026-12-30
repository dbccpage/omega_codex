import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.FlatSectionStatements
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LC
open AdelicSymplecticBasics
theorem int_fin {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsProbabilityMeasure μ] (J : Subgroup K)
    (hJ : IsOpen (J : Set K)) : ∃ (m : ℕ) (k : Fin m → K) (w : Fin m → ℂ), ∀ f : K → ℂ,
      (∀ x, ∀ j ∈ J, f (x * j) = f x) →
      ∫ x, f x ∂μ = ∑ i, w i * f (k i) ∧ ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ∑ i, ‖f (k i)‖ₑ := by
  have : Finite (K ⧸ J) := J.quotient_finite_of_isOpen hJ
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (K ⧸ J)
  let S : Fin m → Set K := fun i => {x | e (x : K ⧸ J) = i}
  have : DiscreteTopology (K ⧸ J) := QuotientGroup.discreteTopology hJ
  have hS : ∀ i, MeasurableSet (S i) := fun i =>
    ((isOpen_discrete {c | e c = i}).preimage QuotientGroup.continuous_mk).measurableSet
  refine ⟨m, fun i => (e.symm i).out, fun i => μ.real (S i), fun f hf => ?_⟩
  have h1 : ∀ x : K, f (e.symm (e x)).out = f x := fun x => by
    obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J x
    rw [e.symm_apply_apply, hj, hf x j j.2]
  constructor
  · have : f = fun x => ∑ i, (S i).indicator (fun _ => f (e.symm i).out) x := funext fun x => by
      rw [Finset.sum_eq_single (e x) (fun i _ hi => Set.indicator_of_notMem (s := S i) (Ne.symm hi) _)
        (by simp), Set.indicator_of_mem (by simp [S]), h1]
    conv_lhs => rw [this]
    rw [integral_finsetSum _ fun i _ => (integrable_const _).indicator (hS i)]
    simp [integral_indicator_const _ (hS _)]
  · refine (lintegral_mono (g := fun _ => ∑ i, ‖f (e.symm i).out‖ₑ) fun x => ?_).trans (by simp)
    rw [← h1 x]
    exact Finset.single_le_sum (f := fun i => ‖f (e.symm i).out‖ₑ) (fun _ _ => zero_le)
      (Finset.mem_univ _)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem δinv_pos (μ : Fin n → ℤ) : 0 < δinv n v μ :=
  Finset.prod_pos fun _ _ => zpow_pos (residueCard_pos₃ v) _
theorem red {Z : Type} (G : Z → Sp n (Fv F v) → ℂ) (hG : ∀ᶠ h in nhds 1, ∀ z, rt h (G z) = G z) :
    ∃ (m : ℕ) (k : Fin m → Kv n v) (w : Fin m → ℂ), ∀ z,
      (∀ i, Summable fun μ => (δinv n v μ : ℂ) * G z (mS (tμ n v μ) * (k i).1)) →
      iwasawaLOneNorm n v (G z) < ⊤ ∧
      iwasawaIntegral n v (G z) = ∑ i, w i * ∑' μ, (δinv n v μ : ℂ) * G z (mS (tμ n v μ) * (k i).1) := by
  obtain ⟨N, hN⟩ := exists_Kvc hG
  obtain ⟨m, k, w, h⟩ := int_fin (normalizedHaar (Kv n v) Set.univ) ((Kvc n v N).subgroupOf (Kv n v))
    ((Kvc_open N).preimage continuous_subtype_val)
  refine ⟨m, k, w, fun z hs => ?_⟩
  have h' := fun μ => h (fun x => G z (mS (tμ n v μ) * x.1)) fun x j hj => by
    have := congrFun (hN j.1 hj z) (mS (tμ n v μ) * x.1)
    simpa [mul_assoc] using this
  constructor
  · refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun μ => ∑ i,
      ‖(δinv n v μ : ℂ) * G z (mS (tμ n v μ) * (k i).1)‖ₑ) fun μ => ?_) ?_
    · refine (mul_le_mul_right (h' μ).2 _).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [enorm_mul, ← ofReal_norm (δinv n v μ : ℂ), Complex.norm_real, Real.norm_of_nonneg (δinv_pos μ).le]
    · rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      refine ENNReal.sum_lt_top.2 fun i _ => lt_top_iff_ne_top.2 ?_
      exact ENNReal.tsum_coe_ne_top_iff_summable_coe.2 (hs i).norm
  · unfold iwasawaIntegral
    simp only [fun μ => (h' μ).1, Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun i _ => ((hs i).mul_left (w i)).congr fun μ => by ring]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← tsum_mul_left]; exact tsum_congr fun μ => by ring
theorem level (M : Mp n v ψ) {Z : Type} (W : Sp n (Fv F v) → ℂ) (hW : FSmooth W) (Φ : SchwartzBruhatSpace n v)
    (f : Z → M.G → GL (Fin n) (Fv F v) → ℂ) (hz : ∀ z x, f z (M.zz * x) = -f z x)
    (ho : IsOpen {k : M.K' | ∀ z x, f z (x * M.s k) = f z x}) :
    ∀ᶠ h in nhds 1, ∀ z, rt h (fun g => W g * wPhi M Φ (f z) g) = fun g => W g * wPhi M Φ (f z) g := by
  have o := M.K'_open.isOpenMap_subtype_val _ (ho.inter (M.ω_smooth Φ))
  filter_upwards [hW.mem_nhds (show rt 1 W = W from funext fun g => by simp),
    o.mem_nhds ⟨1, by simp, rfl⟩] with h h1 h2 z
  obtain ⟨k, ⟨h2, h3⟩, rfl⟩ := h2
  funext g
  obtain ⟨x, rfl⟩ := M.surj g
  have e : M.pr x * k.1 = M.pr (x * M.s k) := by rw [map_mul, M.projSection]
  have := congrFun h1 (M.pr x)
  simp only [rightTranslate_apply₂] at this ⊢
  rw [this, e, weilWhittakerProduct_proj M Φ (hz z), weilWhittakerProduct_proj M Φ (hz z), h2 z x, map_mul, Module.End.mul_apply, h3]
def ex (n : ℕ) (μ : Fin n → ℤ) : ℝ := ∑ i : Fin n, (2 * ((n : ℝ) - i) - (1 + n / 2)) * μ i
theorem δinv_eq (μ : Fin n → ℤ) : δinv n v μ = qv v ^ ∑ i : Fin n, 2 * ((n : ℝ) - i) * μ i := by
  rw [δinv, Real.rpow_sum_of_pos (residueCard_pos₃ v)]
  exact Finset.prod_congr rfl fun i _ => by rw [← Real.rpow_intCast]; push_cast; rfl
theorem δBh_eq (μ : Fin n → ℤ) : δBh n v μ = qv v ^ (-∑ i : Fin n, ((n : ℝ) - i) * μ i) := by
  rw [δBh, δinv_eq, ← Real.rpow_mul (residueCard_pos₃ v).le, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
theorem δnh_eq (μ : Fin n → ℤ) :
    δnh v μ = qv v ^ ∑ i : Fin n, -(((n : ℝ) - 1) / 2 - i) * μ i := by
  rw [δnh, Real.rpow_sum_of_pos (residueCard_pos₃ v)]
theorem δ_all (μ : Fin n → ℤ) :
    qv v ^ ex n μ * δBh n v μ * δnh v μ = qv v ^ (-1 / 2 * ∑ i, (μ i : ℝ)) := by
  rw [δBh_eq, δnh_eq, ← Real.rpow_add (residueCard_pos₃ v), ← Real.rpow_add (residueCard_pos₃ v), ex,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
theorem term {M : Mp n v ψ} (h : SectionIntegrandEquivariance M) {P f} (hf : IsSec M P 0 f) (Φ : SchwartzBruhatSpace n v)
    (W : Sp n (Fv F v) → ℂ) (μ) (x : M.G) :
    (δinv n v μ : ℂ) * (W (mS (tμ n v μ) * M.pr x) * wPhi M Φ f (mS (tμ n v μ) * M.pr x)) =
      (qv v ^ ex n μ : ℝ) * W (mS (tμ n v μ) * M.pr x) *
        (M.ω x Φ).1 (eA n _ ᵥ* (tμ n v μ).val) * f x (tμ n v μ) := by
  rw [(h P 0 f Φ hf).2.2.1, norm_det_tμ]
  have : ((qv v ^ ex n μ : ℝ) : ℂ) = δinv n v μ * ((qv v ^ (-∑ i, μ i) : ℝ) : ℂ) ^ ((0 : ℂ) + 1 + n / 2) := by
    have e : ((0 : ℂ) + 1 + n / 2) = ((1 + n / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, ← Complex.ofReal_cpow (zpow_pos (residueCard_pos₃ v) _).le, ← Complex.ofReal_mul, δinv_eq,
      ← Real.rpow_intCast, ← Real.rpow_mul (residueCard_pos₃ v).le, ← Real.rpow_add (residueCard_pos₃ v), ex]
    push_cast
    rw [← Finset.sum_neg_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun i _ => by ring))
  rw [this]; ring
theorem eA_vecMul_torus_eq_single (m : ℕ) (μ : Fin (m + 1) → ℤ) : eA (m + 1) (Fv F v) ᵥ* (tμ (m + 1) v μ).val =
    Pi.single (Fin.last m) (unif v ^ μ (Fin.last m)).val := by
  rw [eA_succ_eq_single_last, tμ, diagonalGL_val]
  funext j
  by_cases h : j = Fin.last m <;> simp [vecMul_diagonal, h]
theorem lastZ_eq_apply_last (m : ℕ) (μ : Fin (m + 1) → ℤ) : lastZ μ = μ (Fin.last m) := by
  simp [lastZ, eA_succ_eq_single_last]
end SymplecticTransfer.LC
