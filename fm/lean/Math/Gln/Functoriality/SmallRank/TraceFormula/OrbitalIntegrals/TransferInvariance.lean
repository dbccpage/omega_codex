import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.MatrixIntegrality
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GaussIntegral
import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SymplecticTransfer (IsIntegralMatrix₃)
open Matrix.GeneralLinearGroup (det)
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.UltrametricIntegralMatrices
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ} {μ : AutomorphicRepresentationsGL.Hecke E}
theorem flat_two {f : GLv (Fin (a + b)) w → ℂ} {k l : GLv (Fin a) w} {k' l' : GLv (Fin b) w} (hk : k ∈ UnitaryTraceFormula.Kw w a)
    (hl' : l' ∈ UnitaryTraceFormula.Kw w b) (hf : ∀ g, f (gB k k' 0 * g * gB l l' 0) = f g) (x : GLv (Fin a) w) (y : GLv (Fin b) w) :
    UnitaryTraceFormula.flat f (k * x * l) (k' * y * l') = UnitaryTraceFormula.flat f x y := by
  rw [flat_eq, flat_eq, ← int_TT hk hl']
  refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
  simp only
  rw [← hf (gB x y (Matrix.of n))]
  congr 1
  rw [blockTriangularGL_mul₂, blockTriangularGL_mul₂]
  simp [TT_apply]
  rfl
theorem ac6 {G : Type} [CommGroup G] (k l x k' l' y : G) (p q : ℕ) :
    (k * x * l) ^ p * (k' * y * l') ^ q = ((k * l) ^ p * (k' * l') ^ q) * (x ^ p * y ^ q) := by
  simp only [mul_pow]
  generalize k ^ p = A, l ^ p = B, x ^ p = C, k' ^ q = D, l' ^ q = P, y ^ q = Q
  simp only [mul_assoc, mul_comm, mul_left_comm]
variable (μ) in
def cf (x : GLv (Fin a) w) (y : GLv (Fin b) w) : ℂ :=
  ((μ.loc w (det x ^ b * det y ^ a))⁻¹ : ℂˣ) * ((‖x.val.det‖ ^ (-(b : ℝ) / 2) * ‖y.val.det‖ ^ (-(a : ℝ) / 2) : ℝ) : ℂ)
theorem leviTransfer_eq_mul_flat₂ (f : GLv (Fin (a + b)) w → ℂ) (x : GLv (Fin a) w) (y : GLv (Fin b) w) :
    UnitaryTraceFormula.leviTransfer μ f x y = cf μ x y * UnitaryTraceFormula.flat f x y := rfl
theorem flat_ne_zero_of_trf_ne_zero {f : GLv (Fin (a + b)) w → ℂ} {x : GLv (Fin a) w} {y : GLv (Fin b) w} (h : UnitaryTraceFormula.leviTransfer μ f x y ≠ 0) :
    UnitaryTraceFormula.flat f x y ≠ 0 := fun e => h (by rw [leviTransfer_eq_mul_flat₂, e, mul_zero])
theorem nd {n : ℕ} {k : GLv (Fin n) w} (h : k ∈ UnitaryTraceFormula.Kw w n) : ‖k.val.det‖ = 1 := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 h).2
theorem cf_mul_mul_eq {k l : GLv (Fin a) w} {k' l' : GLv (Fin b) w} (hk : k ∈ UnitaryTraceFormula.Kw w a) (hl : l ∈ UnitaryTraceFormula.Kw w a)
    (hk' : k' ∈ UnitaryTraceFormula.Kw w b) (hl' : l' ∈ UnitaryTraceFormula.Kw w b)
    (hc : μ.loc w ((det k * det l) ^ b * (det k' * det l') ^ a) = 1) (x : GLv (Fin a) w) (y : GLv (Fin b) w) :
    cf μ (k * x * l) (k' * y * l') = cf μ x y := by
  have e : det (k * x * l) ^ b * det (k' * y * l') ^ a =
      ((det k * det l) ^ b * (det k' * det l') ^ a) * (det x ^ b * det y ^ a) := by
    simp only [map_mul]; exact ac6 _ _ _ _ _ _ _ _
  simp only [cf]
  rw [e, map_mul, hc, one_mul]
  simp [Matrix.det_mul, nd hk, nd hl, nd hk', nd hl']
theorem transfer_biinvariant {f : GLv (Fin (a + b)) w → ℂ} {k l : GLv (Fin a) w} {k' l' : GLv (Fin b) w} (hk : k ∈ UnitaryTraceFormula.Kw w a)
    (hl : l ∈ UnitaryTraceFormula.Kw w a) (hk' : k' ∈ UnitaryTraceFormula.Kw w b) (hl' : l' ∈ UnitaryTraceFormula.Kw w b)
    (hc : μ.loc w ((det k * det l) ^ b * (det k' * det l') ^ a) = 1)
    (hf : ∀ g, f (gB k k' 0 * g * gB l l' 0) = f g) (x : GLv (Fin a) w) (y : GLv (Fin b) w) :
    UnitaryTraceFormula.leviTransfer μ f (k * x * l) (k' * y * l') = UnitaryTraceFormula.leviTransfer μ f x y := by
  rw [leviTransfer_eq_mul_flat₂, leviTransfer_eq_mul_flat₂, flat_two hk hl' hf, cf_mul_mul_eq hk hl hk' hl' hc]
theorem leviTransfer_biInvariant {f : GLv (Fin (a + b)) w → ℂ} {Ha : Subgroup (GLv (Fin a) w)} {Hb : Subgroup (GLv (Fin b) w)}
    {L : Subgroup (GLv (Fin (a + b)) w)} (ha : Ha ≤ UnitaryTraceFormula.Kw w a) (hb : Hb ≤ UnitaryTraceFormula.Kw w b)
    (h1 : ∀ k ∈ Ha, gB k 1 0 ∈ L) (h2 : ∀ k ∈ Hb, gB 1 k 0 ∈ L)
    (c1 : ∀ k ∈ Ha, μ.loc w (det k ^ b) = 1) (c2 : ∀ k ∈ Hb, μ.loc w (det k ^ a) = 1) (hf : SimpleTraceFormula.BiInv L f) :
    (∀ y, SimpleTraceFormula.BiInv Ha fun x => UnitaryTraceFormula.leviTransfer μ f x y) ∧ ∀ x, SimpleTraceFormula.BiInv Hb fun y => UnitaryTraceFormula.leviTransfer μ f x y := by
  have o1 := one_mem (UnitaryTraceFormula.Kw w a)
  have o2 := one_mem (UnitaryTraceFormula.Kw w b)
  have e1 : gB (1 : GLv (Fin a) w) (1 : GLv (Fin b) w) 0 = 1 := blockTriangularGL_one₂
  refine ⟨fun y k hk x => ⟨?_, ?_⟩, fun x k hk y => ⟨?_, ?_⟩⟩
  · have := transfer_biinvariant (μ := μ) (f := f) (ha hk) o1 o2 o2 (by simpa using c1 k hk)
      (fun g => by rw [e1, mul_one]; exact (hf _ (h1 k hk) g).1) x y
    simpa using this
  · have := transfer_biinvariant (μ := μ) (f := f) o1 (ha hk) o2 o2 (by simpa using c1 k hk)
      (fun g => by rw [e1, one_mul]; exact (hf _ (h1 k hk) g).2) x y
    simpa using this
  · have := transfer_biinvariant (μ := μ) (f := f) o1 o1 (hb hk) o2 (by simpa using c2 k hk)
      (fun g => by rw [e1, mul_one]; exact (hf _ (h2 k hk) g).1) x y
    simpa using this
  · have := transfer_biinvariant (μ := μ) (f := f) o1 o1 o2 (hb hk) (by simpa using c2 k hk)
      (fun g => by rw [e1, one_mul]; exact (hf _ (h2 k hk) g).2) x y
    simpa using this
theorem leviTransfer_conj {f : GLv (Fin (a + b)) w → ℂ} (hf : UnitaryTraceFormula.IsCompactConjugationInvariant f) :
    (∀ y, ∀ k ∈ UnitaryTraceFormula.Kw w a, ∀ x, UnitaryTraceFormula.leviTransfer μ f (k * x * k⁻¹) y = UnitaryTraceFormula.leviTransfer μ f x y) ∧
    ∀ x, ∀ k ∈ UnitaryTraceFormula.Kw w b, ∀ y, UnitaryTraceFormula.leviTransfer μ f x (k * y * k⁻¹) = UnitaryTraceFormula.leviTransfer μ f x y := by
  have o1 := one_mem (UnitaryTraceFormula.Kw w a)
  have o2 := one_mem (UnitaryTraceFormula.Kw w b)
  have hK : ∀ {p q} (hp : p ∈ UnitaryTraceFormula.Kw w a) (hq : q ∈ UnitaryTraceFormula.Kw w b), gB p q 0 ∈ UnitaryTraceFormula.Kw w (a + b) := fun hp hq =>
    blockTriangularGL_mem_maximalCompact_iff₂.2 ⟨hp, hq, fun i j => by simp⟩
  refine ⟨fun y k hk x => ?_, fun x k hk y => ?_⟩
  · have := transfer_biinvariant (μ := μ) (f := f) hk (inv_mem hk) o2 o2 (by simp)
      (fun g => by
        have e : gB k⁻¹ (1 : GLv (Fin b) w) 0 = (gB k 1 0)⁻¹ := by rw [blockTriangularGL_inv₂]; simp
        rw [e]; exact hf.2 _ (hK hk o2) g) x y
    simpa using this
  · have := transfer_biinvariant (μ := μ) (f := f) o1 o1 hk (inv_mem hk) (by simp)
      (fun g => by
        have e : gB (1 : GLv (Fin a) w) k⁻¹ 0 = (gB 1 k 0)⁻¹ := by rw [blockTriangularGL_inv₂]; simp
        rw [e]; exact hf.2 _ (hK o1 hk) g) x y
    simpa using this
theorem det_cont {n : ℕ} : Continuous (det : GLv (Fin n) w → (Fv E w)ˣ) :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_det,
    (Units.continuous_val.comp continuous_inv).matrix_det.congr fun g => by simp⟩
theorem ex_char {n : ℕ} (e : ℕ) : ∃ m₀, ∀ m ≥ m₀, ∀ k ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n m, μ.loc w (det k ^ e) = 1 := by
  let c : GLv (Fin n) w →* ℂˣ := (μ.loc w).comp ((powMonoidHom e).comp det)
  have hc : Continuous c := (AutomorphicRepresentationsGL.Hecke.loc_cont μ w).comp ((continuous_pow e).comp det_cont)
  obtain ⟨m₀, h⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (AutomorphicRepresentationsGL.Loc.char_open c hc)
  refine ⟨m₀, fun m hm k hk => Units.ext ?_⟩
  rw [Km_eq_principalCongruenceSubgroupGL] at hk
  exact h k (SymplecticTransfer.principalCongruenceSubgroupGL_anti hm hk)
theorem gB_zero_mem_Km {m : ℕ} {x : GLv (Fin a) w} {y : GLv (Fin b) w} (hx : x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w a m) (hy : y ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w b m) :
    gB x y 0 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (a + b) m := by
  rw [Km_eq_principalCongruenceSubgroupGL] at *
  obtain ⟨k1, k2⟩ := SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 hx
  obtain ⟨k3, k4⟩ := SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 hy
  refine SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.2 ⟨blockTriangularGL_mem_maximalCompact_iff₂.2 ⟨k1, k3, fun i j => by simp⟩, ?_⟩
  have h0 : 0 ≤ SymplecticTransfer.qv w ^ m := (pow_pos (SymplecticTransfer.residueCard_pos₃ w) m).le
  intro i j
  rw [val_blockTriangularGL₂]
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j =>
      have := k2 i j
      simpa [blockTriangular_castAdd_castAdd₄, Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff] using this
    | right j =>
      have : Fin.castAdd b i ≠ Fin.natAdd a j := fun e => by
        have := congrArg Fin.val e; simp at this; omega
      simp [Matrix.sub_apply, blockTriangular_castAdd_natAdd₂, Matrix.one_apply, this, h0]
  | right i => induction j using Fin.addCases with
    | left j =>
      have : Fin.natAdd a i ≠ Fin.castAdd b j := fun e => by
        have := congrArg Fin.val e; simp at this; omega
      simp [Matrix.sub_apply, blockTriangular_natAdd_castAdd₃, Matrix.one_apply, this, h0]
    | right j =>
      have := k4 i j
      simpa [blockTriangular_natAdd_natAdd₄, Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff] using this
theorem ex_m0 (μ : AutomorphicRepresentationsGL.Hecke E) (w : Pl E) (a b : ℕ) : ∃ m₀, ∀ m ≥ m₀, ∀ f : GLv (Fin (a + b)) w → ℂ, SimpleTraceFormula.BiInv (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w _ m) f →
    (∀ y, SimpleTraceFormula.BiInv (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w a m) fun x => UnitaryTraceFormula.leviTransfer μ f x y) ∧ ∀ x, SimpleTraceFormula.BiInv (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w b m) fun y => UnitaryTraceFormula.leviTransfer μ f x y := by
  obtain ⟨m₁, h1⟩ := ex_char (μ := μ) (w := w) (n := a) b
  obtain ⟨m₂, h2⟩ := ex_char (μ := μ) (w := w) (n := b) a
  refine ⟨max m₁ m₂, fun m hm f hf => ?_⟩
  have le : ∀ {n}, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n m ≤ UnitaryTraceFormula.Kw w n := fun {n} => by rw [Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.principalCongruenceSubgroupGL_le₄ m
  have one' : ∀ {n}, (1 : GLv (Fin n) w) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n m := one_mem _
  exact leviTransfer_biInvariant le le (fun k hk => gB_zero_mem_Km hk one') (fun k hk => gB_zero_mem_Km one' hk)
    (h1 m ((le_max_left _ _).trans hm)) (h2 m ((le_max_right _ _).trans hm)) hf
end UnitaryTraceFormula.UltrametricIntegralMatrices
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SymplecticTransfer (IsIntegralMatrix₃)
open Matrix.GeneralLinearGroup (det)
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.UltrametricIntegralMatrices
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ} {μ : AutomorphicRepresentationsGL.Hecke E}
theorem trf_smul_add {f f' : GLv (Fin (a + b)) w → ℂ} (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (hf' : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f') (c : ℂ) :
    UnitaryTraceFormula.leviTransfer μ (c • f + f') = c • UnitaryTraceFormula.leviTransfer μ f + UnitaryTraceFormula.leviTransfer μ f' := by
  funext x y
  have e : UnitaryTraceFormula.flat (c • f + f') x y = c * UnitaryTraceFormula.flat f x y + UnitaryTraceFormula.flat f' x y := by
    simp only [flat_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add ((integrable_comp_blockTriangularGL hf x y).const_mul c) (integrable_comp_blockTriangularGL hf' x y), integral_const_mul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, leviTransfer_eq_mul_flat₂, e]
  ring
theorem separable_charpoly_mul_of_trf_ne_zero {f : GLv (Fin (a + b)) w → ℂ} (hr : UnitaryTraceFormula.SupportedOnRegularSemisimple f) {x : GLv (Fin a) w} {y : GLv (Fin b) w}
    (h : UnitaryTraceFormula.leviTransfer μ f x y ≠ 0) : (x.val.charpoly * y.val.charpoly).Separable := by
  obtain ⟨n, hn⟩ := flat_supp (flat_ne_zero_of_trf_ne_zero h)
  have := hr _ hn
  rwa [val_blockTriangularGL₂, charpoly_blockTriangular_eq_mul₂] at this
theorem flat_one (x : GLv (Fin a) w) (y : GLv (Fin b) w) :
    UnitaryTraceFormula.flat (UnitaryTraceFormula.one w (a + b)) x y = UnitaryTraceFormula.one w a x * UnitaryTraceFormula.one w b y := by
  rw [flat_eq]
  by_cases h : x ∈ UnitaryTraceFormula.Kw w a ∧ y ∈ UnitaryTraceFormula.Kw w b
  · have hB : MeasurableSet {n : LocalMatrixSpace₂ w a b | ‖n‖ ≤ 1} := (isClosed_le continuous_norm continuous_const).measurableSet
    have e : (fun n : LocalMatrixSpace₂ w a b => UnitaryTraceFormula.one w (a + b) (gB x y (Matrix.of n))) =
        Set.indicator {n : LocalMatrixSpace₂ w a b | ‖n‖ ≤ 1} fun _ => (1 : ℂ) := by
      funext n
      have : gB x y (Matrix.of n) ∈ UnitaryTraceFormula.Kw w (a + b) ↔ ‖n‖ ≤ 1 := by
        rw [blockTriangularGL_mem_maximalCompact_iff₂]
        refine ⟨fun h' => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
          (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => h'.2.2 i j, fun h' => ⟨h.1, h.2, fun i j =>
          (norm_le_pi_norm _ j).trans ((norm_le_pi_norm n i).trans h')⟩⟩
      simp only [UnitaryTraceFormula.one, Set.indicator, this]; rfl
    rw [e, integral_indicator_const _ hB]
    simp [UnitaryTraceFormula.one, h.1, h.2, Measure.real, nu_spec.2]
  · have e : (fun n : LocalMatrixSpace₂ w a b => UnitaryTraceFormula.one w (a + b) (gB x y (Matrix.of n))) = fun _ => 0 := by
      funext n
      exact if_neg fun h' => h ⟨(blockTriangularGL_mem_maximalCompact_iff₂.1 h').1, (blockTriangularGL_mem_maximalCompact_iff₂.1 h').2.1⟩
    rw [e]
    by_cases hx : x ∈ UnitaryTraceFormula.Kw w a
    · have hy : y ∉ UnitaryTraceFormula.Kw w b := fun hy => h ⟨hx, hy⟩
      simp [UnitaryTraceFormula.one, hy]
    · simp [UnitaryTraceFormula.one, hx]
theorem leviTransfer_one (hu : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) (x : GLv (Fin a) w) (y : GLv (Fin b) w) :
    UnitaryTraceFormula.leviTransfer μ (UnitaryTraceFormula.one w (a + b)) x y = UnitaryTraceFormula.one w a x * UnitaryTraceFormula.one w b y := by
  rw [leviTransfer_eq_mul_flat₂, flat_one]
  by_cases h : x ∈ UnitaryTraceFormula.Kw w a ∧ y ∈ UnitaryTraceFormula.Kw w b
  · have e : μ.loc w (det x ^ b * det y ^ a) = 1 := hu _ (by simp [nd h.1, nd h.2])
    simp [cf, e, nd h.1, nd h.2]
  · by_cases hx : x ∈ UnitaryTraceFormula.Kw w a
    · have hy : y ∉ UnitaryTraceFormula.Kw w b := fun hy => h ⟨hx, hy⟩
      simp [UnitaryTraceFormula.one, hy]
    · simp [UnitaryTraceFormula.one, hx]
theorem transfer_spherical (hu : ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1) {f : GLv (Fin (a + b)) w → ℂ}
    (hf : SimpleTraceFormula.BiInv (UnitaryTraceFormula.Kw w _) f) :
    (∀ y, SimpleTraceFormula.BiInv (UnitaryTraceFormula.Kw w a) fun x => UnitaryTraceFormula.leviTransfer μ f x y) ∧ ∀ x, SimpleTraceFormula.BiInv (UnitaryTraceFormula.Kw w b) fun y => UnitaryTraceFormula.leviTransfer μ f x y :=
  leviTransfer_biInvariant le_rfl le_rfl (fun k hk => blockTriangularGL_mem_maximalCompact_iff₂.2 ⟨hk, one_mem _, fun i j => by simp⟩)
    (fun k hk => blockTriangularGL_mem_maximalCompact_iff₂.2 ⟨one_mem _, hk, fun i j => by simp⟩)
    (fun k hk => hu _ (by simp [nd hk])) (fun k hk => hu _ (by simp [nd hk])) hf
theorem lc_of_r {n : ℕ} {H : Subgroup (GLv (Fin n) w)} {g : GLv (Fin n) w → ℂ} (ho : IsOpen (H : Set (GLv (Fin n) w)))
    (h : ∀ k ∈ H, ∀ x, g (x * k) = g x) : IsLocallyConstant g := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun t : GLv (Fin n) w => x⁻¹ * t := continuous_const.mul continuous_id
  have : ∀ᶠ t in 𝓝 x, x⁻¹ * t ∈ H := hc.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simp))
  filter_upwards [this] with t ht
  simpa using h _ ht x
theorem decomp {Ga Gb : Type} (φ : Ga → Gb → ℂ) {Cy : Set Gb} [Group Gb] [TopologicalSpace Gb] {H : Subgroup Gb}
    (ho : IsOpen (H : Set Gb)) (hc : IsCompact Cy) (hs : ∀ x y, φ x y ≠ 0 → y ∈ Cy)
    (hr : ∀ k ∈ H, ∀ x y, φ x (y * k) = φ x y) (hm : Continuous fun t : Gb × Gb => t.1⁻¹ * t.2) :
    ∃ T : Finset (Ga → ℂ), (∀ ψ ∈ T, ψ ≠ 0 ∧ ∃ y, ψ = fun x => φ x y) ∧
      ∀ x y, φ x y = ∑ ψ ∈ T, ψ x * if (fun x => φ x y) = ψ then 1 else 0 := by
  have hU : ∀ y : Gb, IsOpen {t : Gb | y⁻¹ * t ∈ H} := fun y =>
    ho.preimage (hm.comp (Continuous.prodMk continuous_const continuous_id))
  obtain ⟨s, hsub⟩ := hc.elim_finite_subcover (fun y => {t : Gb | y⁻¹ * t ∈ H}) hU
    fun y _ => Set.mem_iUnion.2 ⟨y, by simp [one_mem]⟩
  let Ψ : Gb → Ga → ℂ := fun y x => φ x y
  let T : Finset (Ga → ℂ) := (s.image Ψ).filter (· ≠ 0)
  have hmem : ∀ y, Ψ y ≠ 0 → Ψ y ∈ T := fun y hy => by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hy
    have hyC := hs x y hx
    obtain ⟨z, hz⟩ := Set.mem_iUnion.1 (hsub hyC)
    obtain ⟨hzs, hz⟩ := Set.mem_iUnion.1 hz
    have e : Ψ y = Ψ z := funext fun x' => by
      have := hr _ hz x' z
      simpa [Ψ] using this
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨z, hzs, e.symm⟩, hy⟩
  refine ⟨T, fun ψ hψ => ?_, fun x y => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hψ
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h1
    exact ⟨h2, y, rfl⟩
  · show Ψ y x = _
    by_cases h0 : Ψ y = 0
    · have e : ∀ ψ ∈ T, ψ x * (if Ψ y = ψ then (1 : ℂ) else 0) = 0 := fun ψ hψ => by
        have := (Finset.mem_filter.1 hψ).2
        have hne : ¬ Ψ y = ψ := fun e => this (e.symm.trans h0)
        rw [if_neg hne, mul_zero]
      rw [Finset.sum_eq_zero e, h0]; rfl
    · simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq T (Ψ y), if_pos (hmem y h0)]
end UnitaryTraceFormula.UltrametricIntegralMatrices
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.UltrametricIntegralMatrices
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ} {μ : AutomorphicRepresentationsGL.Hecke E}
theorem exists_trf_eq_sum_mul {f : GLv (Fin (a + b)) w → ℂ} (hf : UnitaryTraceFormula.IsCompactConjugationInvariant f) :
    ∃ (n : ℕ) (g : Fin n → GLv (Fin a) w → ℂ) (h : Fin n → GLv (Fin b) w → ℂ),
    (∀ j, UnitaryTraceFormula.IsCompactConjugationInvariant (g j) ∧ UnitaryTraceFormula.IsCompactConjugationInvariant (h j) ∧ (∃ y, g j = fun x => UnitaryTraceFormula.leviTransfer μ f x y) ∧ (UnitaryTraceFormula.SupportedOnRegularSemisimple f → UnitaryTraceFormula.SupportedOnRegularSemisimple (g j) ∧ UnitaryTraceFormula.SupportedOnRegularSemisimple (h j))) ∧
    (∀ x y, UnitaryTraceFormula.leviTransfer μ f x y = ∑ j, g j x * h j y) ∧
    (UnitaryTraceFormula.SupportedOnRegularSemisimple f → ∀ x y, UnitaryTraceFormula.leviTransfer μ f x y ≠ 0 → (x.val.charpoly * y.val.charpoly).Separable) := by
  obtain ⟨m₁, hm1⟩ := ex_level hf.1
  obtain ⟨m₀, hm0⟩ := ex_m0 μ w a b
  have hB : SimpleTraceFormula.BiInv (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (a + b) (max m₀ m₁)) f := fun k hk x => hm1 k (by
    rw [Km_eq_principalCongruenceSubgroupGL] at hk ⊢; exact SymplecticTransfer.principalCongruenceSubgroupGL_anti (le_max_right _ _) hk) x
  obtain ⟨ix, iy⟩ := hm0 _ (le_max_left _ _) f hB
  set m := max m₀ m₁
  obtain ⟨Cx, Cy, Cn, hCx, hCy, -, hC⟩ := pre_compact (hf.1.2.isCompact)
  have hsupp : ∀ x y, UnitaryTraceFormula.leviTransfer μ f x y ≠ 0 → x ∈ Cx ∧ y ∈ Cy := fun x y h => by
    obtain ⟨n, hn⟩ := flat_supp (flat_ne_zero_of_trf_ne_zero h)
    have := hC x y n (subset_tsupport _ hn)
    exact ⟨this.1, this.2.1⟩
  have oa : IsOpen (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w a m : Set (GLv (Fin a) w)) := by rw [Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.principalCongruenceSubgroupGL_open m
  have ob : IsOpen (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w b m : Set (GLv (Fin b) w)) := by rw [Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.principalCongruenceSubgroupGL_open m
  haveI : T2Space (GLv (Fin a) w) := t2G
  haveI : T2Space (GLv (Fin b) w) := t2G
  obtain ⟨T, hT1, hT2⟩ := decomp (fun x y => UnitaryTraceFormula.leviTransfer μ f x y) ob hCy (fun x y h => (hsupp x y h).2)
    (fun k hk x y => (iy x k hk y).2) (continuous_fst.inv.mul continuous_snd)
  obtain ⟨c1, c2⟩ := leviTransfer_conj (μ := μ) hf
  have gC : ∀ y, UnitaryTraceFormula.IsCompactConjugationInvariant fun x => UnitaryTraceFormula.leviTransfer μ f x y := fun y =>
    ⟨⟨lc_of_r oa fun k hk x => (ix y k hk x).2, HasCompactSupport.intro' hCx hCx.isClosed fun x hx => by
      by_contra h; exact hx (hsupp x y h).1⟩, c1 y⟩
  let hh : (GLv (Fin a) w → ℂ) → GLv (Fin b) w → ℂ := fun ψ y => if (fun x => UnitaryTraceFormula.leviTransfer μ f x y) = ψ then 1 else 0
  have hex : ∀ ψ ∈ T, ∀ y, hh ψ y ≠ 0 → ∃ x, UnitaryTraceFormula.leviTransfer μ f x y ≠ 0 := fun ψ hψ y h => by
    have e : (fun x => UnitaryTraceFormula.leviTransfer μ f x y) = ψ := by
      by_contra hc; exact h (if_neg hc)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (hT1 ψ hψ).1
    exact ⟨x, by rw [← e] at hx; exact hx⟩
  have hC' : ∀ ψ ∈ T, UnitaryTraceFormula.IsCompactConjugationInvariant (hh ψ) := fun ψ hψ =>
    ⟨⟨lc_of_r ob fun k hk y => by
        have : (fun x => UnitaryTraceFormula.leviTransfer μ f x (y * k)) = fun x => UnitaryTraceFormula.leviTransfer μ f x y := funext fun x => (iy x k hk y).2
        simp only [hh, this],
      HasCompactSupport.intro' hCy hCy.isClosed fun y hy => by
        by_contra h
        obtain ⟨x, hx⟩ := hex ψ hψ y h
        exact hy (hsupp x y hx).2⟩,
      fun k hk y => by
        have : (fun x => UnitaryTraceFormula.leviTransfer μ f x (k * y * k⁻¹)) = fun x => UnitaryTraceFormula.leviTransfer μ f x y := funext fun x => c2 x k hk y
        simp only [hh, this]⟩
  let e := T.equivFin.symm
  refine ⟨T.card, fun j => (e j).1, fun j => hh (e j).1, fun j => ?_, fun x y => ?_, fun hr x y h => separable_charpoly_mul_of_trf_ne_zero hr h⟩
  · obtain ⟨-, y, hy⟩ := hT1 _ (e j).2
    refine ⟨by show UnitaryTraceFormula.IsCompactConjugationInvariant (e j).1; rw [hy]; exact gC y, hC' _ (e j).2, ⟨y, hy⟩, fun hr => ⟨fun x hx => ?_, fun y' hy' => ?_⟩⟩
    · have hx' : (e j).1 x ≠ 0 := hx
      rw [hy] at hx'
      exact (separable_charpoly_mul_of_trf_ne_zero hr hx').of_mul_left
    · obtain ⟨x, hx⟩ := hex _ (e j).2 y' hy'
      exact (separable_charpoly_mul_of_trf_ne_zero hr hx).of_mul_right
  · rw [hT2 x y, ← Finset.sum_coe_sort T]
    exact (Equiv.sum_comp e fun ψ : T => ψ.1 x * hh ψ.1 y).symm
end UnitaryTraceFormula.UltrametricIntegralMatrices
end
end
section
open Filter Topology
open AdelicSymplecticBasics (Pl Fv)
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.UltrametricIntegralMatrices
variable {E : Type} [Field E] [NumberField E]
theorem small_pow {z : ℂ} (h : ∀ k : ℕ, ‖z ^ k - 1‖ < 1) : ‖z‖ ≤ 1 := by
  by_contra! hz
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hz).eventually_gt_atTop 2).exists
  have h1 := h k
  have h2 := norm_add_le (z ^ k - 1) 1
  simp at h1 h2
  linarith
abbrev UV (E : Type) [Field E] [NumberField E] (v : Pl E) : Type := {x : (Fv E v)ˣ // ‖x.val‖ = 1}
def Th (u : ∀ v, UV E v) : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ :=
  ⟨AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun v => (u v).1.val) (Eventually.of_forall fun v => (u v).2.le),
   AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun v => ((u v).1⁻¹).val) (Eventually.of_forall fun v => by simp [(u v).2]),
   AutomorphicRepresentationsGL.ext_ev fun v => by simp, AutomorphicRepresentationsGL.ext_ev fun v => by simp⟩
theorem Th_cont : Continuous (Th (E := E)) := by
  refine Units.continuous_iff.2 ⟨AutomorphicRepresentationsGL.continuous_finiteAdeles_of_components₃ ∅ (fun u v _ => (u v).2.le) fun v => ?_,
    AutomorphicRepresentationsGL.continuous_finiteAdeles_of_components₃ ∅ (fun u v _ => by simp [Th, (u v).2]) fun v => ?_⟩
  · exact Units.continuous_val.comp (continuous_subtype_val.comp (continuous_apply v))
  · exact Units.continuous_val.comp ((continuous_subtype_val.comp (continuous_apply v)).inv)
def oo : ∀ v, UV E v := fun _ => ⟨1, by simp⟩
theorem unitIdele_one : Th (E := E) oo = 1 := Units.ext (AutomorphicRepresentationsGL.ext_ev fun v => by simp [Th, oo])
theorem unitIdele_update_eq_localIdele (v : Pl E) (x : UV E v) : ((1, Th (Function.update oo v x)) : AutomorphicRepresentationsGL.IdeleGroup₃ E) = AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x.1 := by
  refine Prod.ext rfl (Units.ext (AutomorphicRepresentationsGL.ext_ev fun w => ?_))
  by_cases h : w = v
  · subst h; simp [Th, AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_self]
  · simp [Th, AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_ne h, oo, Function.update_of_ne h]
theorem cof (μ : AutomorphicRepresentationsGL.Hecke E) : ∀ᶠ u in cofinite, ∀ x : (Fv E u)ˣ, ‖x.val‖ = 1 → μ.loc u x = 1 := by
  have c : Continuous fun u : ∀ v, UV E v => ((μ.χ (1, Th u) : ℂˣ) : ℂ) :=
    Units.continuous_val.comp (μ.cont.comp (continuous_const.prodMk Th_cont))
  have hS : {u : ∀ v, UV E v | ‖((μ.χ (1, Th u) : ℂˣ) : ℂ) - 1‖ < 1} ∈ 𝓝 (oo : ∀ v, UV E v) :=
    (isOpen_lt (c.sub continuous_const).norm continuous_const).mem_nhds (by
      show ‖((μ.χ (1, Th oo) : ℂˣ) : ℂ) - 1‖ < 1
      rw [unitIdele_one, show ((1, 1) : AutomorphicRepresentationsGL.IdeleGroup₃ E) = 1 from rfl]; simp)
  rw [nhds_pi, Filter.mem_pi'] at hS
  obtain ⟨I, t, ht, hsub⟩ := hS
  have key : ∀ v ∉ I, ∀ x : (Fv E v)ˣ, ‖x.val‖ = 1 → ‖(μ.loc v x : ℂ) - 1‖ < 1 := fun v hv x hx => by
    have h1 : Function.update oo v ⟨x, hx⟩ ∈ (I : Set (Pl E)).pi t := fun i hi => by
      have : i ≠ v := fun e => hv (e ▸ hi)
      rw [Function.update_of_ne this]
      exact mem_of_mem_nhds (ht i)
    have h2 := hsub h1
    simp only [Set.mem_ofPred_eq] at h2
    rw [unitIdele_update_eq_localIdele] at h2
    rwa [AutomorphicRepresentationsGL.Hecke.loc_apply]
  filter_upwards [I.finite_toSet.compl_mem_cofinite] with v hv x hx
  have hk : ∀ y : (Fv E v)ˣ, ‖y.val‖ = 1 → ∀ k : ℕ, ‖(μ.loc v y : ℂ) ^ k - 1‖ < 1 := fun y hy k => by
    have := key v hv (y ^ k) (by simp [hy])
    simpa using this
  have h1 := small_pow (hk x hx)
  have h2 := small_pow (hk x⁻¹ (by simp [hx]))
  refine Units.ext (AdelicSymplecticBasics.no_small (le_antisymm h1 ?_) (hk x hx))
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (by simp)] at h2
  exact h2
end UnitaryTraceFormula.UltrametricIntegralMatrices
end
end
section
open Matrix Polynomial Topology MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open scoped Classical
noncomputable section
namespace UnitaryTraceFormula.UltrametricIntegralMatrices
theorem haar_map {V N : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [MeasurableSpace V] [BorelSpace V]
    [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N] (Φ : V ≃ₜ N)
    (hΦ : ∀ s t, Φ (s + t) = Φ s * Φ t) (μ : Measure V) [μ.IsAddHaarMeasure] : (μ.map Φ).IsHaarMeasure := by
  have hm : Measurable Φ := Φ.continuous.measurable
  have ap : ∀ s : Set N, (μ.map Φ) s = μ (Φ ⁻¹' s) := fun s => Φ.toMeasurableEquiv.map_apply s
  refine { lt_top_of_isCompact := fun {K} hK => ?_, map_mul_left_eq_self := fun g => ?_, open_pos := fun U hU hne => ?_ }
  · have e : Φ ⁻¹' K = Φ.symm '' K := Set.ext fun v =>
      ⟨fun h => ⟨Φ v, h, by simp⟩, by rintro ⟨u, hu, rfl⟩; simpa using hu⟩
    rw [ap, e]
    exact (hK.image Φ.symm.continuous).measure_lt_top
  · obtain ⟨n₀, rfl⟩ := Φ.surjective g
    have hg : Measurable fun t : N => Φ n₀ * t := (continuous_const.mul continuous_id).measurable
    rw [Measure.map_map hg hm]
    have : (fun t : N => Φ n₀ * t) ∘ Φ = Φ ∘ fun n => n₀ + n := funext fun n => (hΦ n₀ n).symm
    rw [this, ← Measure.map_map hm (measurable_const_add n₀), map_add_left_eq_self]
  · rw [ap]
    exact (hU.preimage Φ.continuous).measure_ne_zero μ (hne.preimage Φ.surjective)
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ} {μ : AutomorphicRepresentationsGL.Hecke E}
def cc (ha : 0 < a) (hb : 0 < b) : Fin (a + b) := ⟨a - 1, by omega⟩
theorem cc_le (ha : 0 < a) (hb : 0 < b) (p : Fin (a + b)) : p ≤ cc ha hb ↔ (p : ℕ) < a := by
  rw [Fin.le_def]; simp only [cc]; omega
abbrev NN (ha : 0 < a) (hb : 0 < b) : Subgroup (GLv (Fin (a + b)) w) := SimpleTraceFormula.MaximalUnipotentRadical w (cc ha hb)
theorem wt_l (ha : 0 < a) (hb : 0 < b) (i : Fin a) : (if Fin.castAdd b i ≤ cc ha hb then (1 : ℤ) else 0) = 1 :=
  if_pos ((cc_le ha hb _).2 (by simp))
theorem wt_r (ha : 0 < a) (hb : 0 < b) (i : Fin b) : (if Fin.natAdd a i ≤ cc ha hb then (1 : ℤ) else 0) = 0 :=
  if_neg (by rw [cc_le]; simp)
theorem one_castAdd_castAdd₂ (i j : Fin a) : (1 : Matrix (Fin (a + b)) (Fin (a + b)) (Fv E w)) (Fin.castAdd b i) (Fin.castAdd b j) =
    (1 : Matrix (Fin a) (Fin a) (Fv E w)) i j := by simp [Matrix.one_apply, Fin.ext_iff]
theorem one_natAdd_natAdd (i j : Fin b) : (1 : Matrix (Fin (a + b)) (Fin (a + b)) (Fv E w)) (Fin.natAdd a i) (Fin.natAdd a j) =
    (1 : Matrix (Fin b) (Fin b) (Fv E w)) i j := by simp [Matrix.one_apply, Fin.ext_iff]
theorem one_natAdd_castAdd (i : Fin b) (j : Fin a) : (1 : Matrix (Fin (a + b)) (Fin (a + b)) (Fv E w)) (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by
  have : Fin.natAdd a i ≠ Fin.castAdd b j := fun e => by
    have := congrArg Fin.val e; simp at this; omega
  simp [Matrix.one_apply, this]
theorem blockTriangularGL_one_one_mem_unipotent (ha : 0 < a) (hb : 0 < b) (n : Matrix (Fin a) (Fin b) (Fv E w)) :
    gB (1 : GLv (Fin a) w) (1 : GLv (Fin b) w) n ∈ NN (w := w) ha hb := by
  refine SymplecticTransfer.mem_unipotentRadicalGL.2 fun p q h => ?_
  rw [val_blockTriangularGL₂]
  induction p using Fin.addCases with
  | left i => induction q using Fin.addCases with
    | left j => rw [blockTriangular_castAdd_castAdd₄, one_castAdd_castAdd₂]; rfl
    | right j =>
      simp [wt_l, wt_r] at h
  | right i => induction q using Fin.addCases with
    | left j => rw [blockTriangular_natAdd_castAdd₃, one_natAdd_castAdd]
    | right j => rw [blockTriangular_natAdd_natAdd₄, one_natAdd_natAdd]; rfl
def UnipotentBlockHomeomorph (ha : 0 < a) (hb : 0 < b) : LocalMatrixSpace₂ w a b ≃ₜ NN (w := w) ha hb where
  toFun n := ⟨gB 1 1 (Matrix.of n), blockTriangularGL_one_one_mem_unipotent ha hb _⟩
  invFun u := fun i j => u.1.val (Fin.castAdd b i) (Fin.natAdd a j)
  left_inv n := by
    funext i j
    show (gB (1 : GLv (Fin a) w) (1 : GLv (Fin b) w) (Matrix.of n)).val _ _ = n i j
    rw [val_blockTriangularGL₂, blockTriangular_castAdd_natAdd₂]; rfl
  right_inv u := by
    refine Subtype.ext (Units.ext (Matrix.ext fun p q => ?_))
    have hu := SymplecticTransfer.mem_unipotentRadicalGL.1 u.2
    show (gB (1 : GLv (Fin a) w) (1 : GLv (Fin b) w) _).val p q = _
    rw [val_blockTriangularGL₂]
    induction p using Fin.addCases with
    | left i => induction q using Fin.addCases with
      | left j =>
        rw [blockTriangular_castAdd_castAdd₄, hu _ _ (by simp [wt_l]), one_castAdd_castAdd₂]; rfl
      | right j => rw [blockTriangular_castAdd_natAdd₂]; rfl
    | right i => induction q using Fin.addCases with
      | left j =>
        rw [blockTriangular_natAdd_castAdd₃, hu _ _ (by simp [wt_l, wt_r]), one_natAdd_castAdd]
      | right j =>
        rw [blockTriangular_natAdd_natAdd₄, hu _ _ (by simp [wt_r]), one_natAdd_natAdd]; rfl
  continuous_toFun := (continuous_gB continuous_const continuous_const continuous_id).subtype_mk _
  continuous_invFun := continuous_pi fun i => continuous_pi fun j =>
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem _ _
theorem unipotentParam_add₂ (ha : 0 < a) (hb : 0 < b) (s t : LocalMatrixSpace₂ w a b) : UnipotentBlockHomeomorph ha hb (s + t) = UnipotentBlockHomeomorph ha hb s * UnipotentBlockHomeomorph ha hb t := by
  refine Subtype.ext ?_
  show gB 1 1 (Matrix.of (s + t)) = gB 1 1 (Matrix.of s) * gB 1 1 (Matrix.of t)
  rw [blockTriangularGL_mul₂]
  have e : (Matrix.of (s + t) : Matrix (Fin a) (Fin b) (Fv E w)) = Matrix.of t + Matrix.of s := by
    ext i j; simp [add_comm]
  simp [e]
theorem trf_eq_zero_of_cuspLoc (ha : 0 < a) (hb : 0 < b) {f : GLv (Fin (a + b)) w → ℂ} (hc : SimpleTraceFormula.CuspLoc f) :
    UnitaryTraceFormula.leviTransfer μ f = 0 := by
  funext x y
  letI : MeasurableSpace (NN (w := w) ha hb) := borel _
  haveI : BorelSpace (NN (w := w) ha hb) := ⟨rfl⟩
  let ν₁ : Measure (LocalMatrixSpace₂ w a b) := (nu w a b).map (TT x⁻¹ 1)
  haveI : ν₁.IsAddHaarMeasure := (TT x⁻¹ 1).isAddHaarMeasure_map _
  have hν := haar_map (UnipotentBlockHomeomorph (w := w) ha hb) (unipotentParam_add₂ ha hb) ν₁
  have h0 := hc (cc ha hb) ⟨⟨a, by omega⟩, by simp [cc, Fin.lt_def]; omega⟩ (ν₁.map (UnipotentBlockHomeomorph ha hb)) hν (gB x y 0) 1
  rw [(UnipotentBlockHomeomorph (w := w) ha hb).measurableEmbedding.integral_map] at h0
  have hemb : MeasurableEmbedding (TT (w := w) x⁻¹ (1 : GLv (Fin b) w)) :=
    (TT (w := w) x⁻¹ (1 : GLv (Fin b) w)).toHomeomorph.measurableEmbedding
  have h1 := hemb.integral_map (μ := nu w a b) (fun n => f (gB x y 0 * ((UnipotentBlockHomeomorph (w := w) ha hb) n).1 * 1))
  have h2 := h1.symm.trans h0
  have e : ∀ n : LocalMatrixSpace₂ w a b, gB x y 0 * ((UnipotentBlockHomeomorph (w := w) ha hb) (TT x⁻¹ 1 n)).1 * 1 = gB x y (Matrix.of n) := fun n => by
    show gB x y 0 * gB 1 1 (Matrix.of (TT x⁻¹ 1 n)) * 1 = _
    have e3 : x.val * Matrix.of (TT (w := w) x⁻¹ (1 : GLv (Fin b) w) n) +
        (0 : Matrix (Fin a) (Fin b) (Fv E w)) * (1 : GLv (Fin b) w).val = Matrix.of n := by
      show x.val * ((x⁻¹).val * Matrix.of n * (1 : GLv (Fin b) w).val) + _ = _
      rw [Units.val_one, Matrix.mul_one, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]; simp
    rw [mul_one, blockTriangularGL_mul₂, e3, mul_one, mul_one]
  simp only [e] at h2
  rw [leviTransfer_eq_mul_flat₂, flat_eq]
  show _ * _ = (0 : ℂ)
  rw [show (∫ n, f (gB x y (Matrix.of n)) ∂nu w a b) = 0 from h2, mul_zero]
end UnitaryTraceFormula.UltrametricIntegralMatrices
end
end
section
open UnitaryTraceFormula.UltrametricIntegralMatrices
noncomputable section
namespace UnitaryTraceFormula
theorem os0 : LocalOrbitalIntegralBasics := fun E _ _ w N => by
  refine ⟨fun g => SymplecticTransfer.mem_integralGL_iff_norm_det, SymplecticTransfer.integralGLSubgroup_open, SymplecticTransfer.integralGLSubgroup_compact, conjInvariant_unitFunction, ?_, fun m => ⟨?_, ?_, ?_, ?_⟩,
    fun f hf => ex_level hf, fun γ hs => ⟨idx_ne hs, ?_, fun t => (mem_compactTorus_iff_mem_compactTorusSet hs).trans Iff.rfl⟩,
    fun P Q hP hQ => fin_cls P Q hP hQ, fun P hm hd hc h0 hr => good_red P hm hd hc h0 hr⟩
  · rw [Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.principalCongruenceSubgroupGL_zero
  · rw [Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.principalCongruenceSubgroupGL_open m
  · rw [Km_eq_principalCongruenceSubgroupGL, Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.principalCongruenceSubgroupGL_anti (Nat.le_succ m)
  · intro g; rw [Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff
  · intro k hk g hg; rw [Km_eq_principalCongruenceSubgroupGL] at hg ⊢; exact SymplecticTransfer.principalCongruenceSubgroupGL_conj hk hg
  · rw [t0s_eq hs]; exact isCompact_compactTorusSet hs
theorem transfer_properties : TestFunctionTransfer := fun _ E _ _ w a b μ => by
  refine ⟨fun f hf => exists_trf_eq_sum_mul hf, ?_, fun f f' hf hf' c => trf_smul_add hf hf' c,
    fun ha hb f _ hc => trf_eq_zero_of_cuspLoc ha hb hc, fun hu => ⟨leviTransfer_one hu, fun f _ hb => transfer_spherical hu hb⟩, cof μ⟩
  obtain ⟨m₀, h⟩ := ex_m0 μ w a b
  exact ⟨m₀, fun m hm f _ hb => h m hm f hb⟩
end UnitaryTraceFormula
end
end
