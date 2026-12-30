import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.IndicatorFourierTransform
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.InclusionExclusion

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg.SignLemmas
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.Arcs (Mv ft zl ordAt muAt intAt)
variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

def wt (X : ℂ) (x : AdicGeneralLinear v n) : ℂ := X ^ ordAt x.val.det * (‖x.val.det‖ ^ (((n : ℝ) - 1) / 2) : ℝ)
def zt (E : Fin n → Fin n → ℝ) (X : ℂ) (F : AdicGeneralLinear v n → ℂ) : ℂ := ∫ x, one v E (of.symm x.val) * wt X x * F x ∂muAt n v
def Bd (F : AdicGeneralLinear v n → ℂ) : Prop := Continuous F ∧ ∃ C, ∀ x, ‖F x‖ ≤ C
variable (v n) in
def Small (X : ℂ) : Prop := X ≠ 0 ∧ ‖X‖ * q v ^ n ≤ 1
variable {X : ℂ} {E E' : Fin n → Fin n → ℝ} {F : AdicGeneralLinear v n → ℂ}

theorem small : ∀ᶠ X in 𝓝[≠] 0, Small n v X := eventually_mem_nhdsWithin.and <| mem_nhdsWithin_of_mem_nhds <|
  ((continuous_norm.mul continuous_const).continuousAt.eventually_lt continuousAt_const (by simp)).mono fun _ h => le_of_lt h

theorem wt_mul (hX : X ≠ 0) (x y : AdicGeneralLinear v n) : wt X (x * y) = wt X x * wt X y := by
  have := ordAt_mul (GeneralLinearGroup.det x) (GeneralLinearGroup.det y)
  simp only [Units.val_mul, GeneralLinearGroup.val_det_apply] at this
  simp only [wt, Units.val_mul, det_mul, this, zpow_add₀ hX, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Complex.ofReal_mul]; ring

theorem wt_eq {x : AdicGeneralLinear v n} {j : ℤ} (h : ‖x.val.det‖ = q v ^ (-j)) : wt X x = (X * ((q v)⁻¹ ^ (((n : ℝ) - 1) / 2) : ℝ)) ^ j := by
  rw [wt, (Arcs.LocalZetaIntegralTheory.ord_iff' (Arcs.LocalZetaIntegralTheory.det_ne x) j).2 h, h, mul_zpow, ← Complex.ofReal_zpow, ← _root_.inv_zpow', ← Real.rpow_intCast, ← Real.rpow_intCast,
    ← Real.rpow_mul (inv_pos.2 q0).le, ← Real.rpow_mul (inv_pos.2 q0).le, mul_comm (j : ℝ)]

theorem wt_one {x : AdicGeneralLinear v n} (h : ‖x.val.det‖ = 1) : wt X x = 1 := by rw [wt_eq (j := 0) (by simpa using h), zpow_zero]

theorem stab_cpt (y : Fin n → ℝ) : ∃ K, IsCompact K ∧ stab v y ⊆ K := by
  have h : IsCompact (box v fun a b => y a - y b) := by
    have := isCompact_univ_pi fun a : Fin n => isCompact_univ_pi fun b : Fin n => isCompact_closedBall (0 : RamanujanBound.Change.Loc v) (q v ^ ((y a - y b) / n + b.val - a.val))
    simp only [Set.pi, Set.mem_univ, forall_const, Set.mem_ofPred_eq, mem_closedBall_zero_iff] at this
    exact this
  exact ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage (h.prod (h.image MulOpposite.continuous_op)), fun g hg => ⟨hg.2, _, (stab_inv hg).2, rfl⟩⟩

theorem reps (I : IwahoriCosetRules v n) (i : Fin n) : ∃ (s : Finset (Set (AdicGeneralLinear v n))) (κ : Set (AdicGeneralLinear v n) → AdicGeneralLinear v n), s.Nonempty ∧ (∀ C ∈ s, κ C ∈ para v i) ∧
    ∀ φ : G k n → ℂ, eP v (finitePlaceEmbedding v) i φ = 0 → ∀ g, ∑ C ∈ s, φ (g * finitePlaceEmbedding v (κ C)) = 0 := by
  have im : ∀ x ∈ iwahoriSet₅ v n, x • iwahoriSet₅ v n = iwahoriSet₅ v n := fun x hx => Set.ext fun y =>
    Set.mem_smul_set_iff_inv_smul_mem.trans ⟨fun a => by simpa [iwahoriSet₅] using stab_mul hx a, stab_mul (stab_inv hx)⟩
  have self : ∀ x : AdicGeneralLinear v n, x ∈ x • iwahoriSet₅ v n := fun x => ⟨1, I.one, mul_one x⟩
  have fin : ((· • iwahoriSet₅ v n) '' para v i).Finite := by
    obtain ⟨K, hK, h⟩ := stab_cpt (v := v) fun a : Fin n => if (a.val + 1) % n = i.val then (a.val + 1 : ℝ) else a.val
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (· • iwahoriSet₅ v n) (fun x : AdicGeneralLinear v n => (I.zero ▸ (I.top 0).2 : IsOpen (iwahoriSet₅ v n)).smul x) fun x _ => Set.mem_iUnion.2 ⟨x, self x⟩
    refine (t.finite_toSet.image (· • iwahoriSet₅ v n)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_iUnion₂.1 (ht (h hx))
    exact ⟨y, hy, by simp only [smul_assoc, im z hz]⟩
  refine ⟨fin.toFinset, fun C => Classical.epsilon (· ∈ C), by simpa using ⟨1, iwahori_subset_para i I.one⟩, fun C hC => ?_, fun φ h g => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := fin.mem_toFinset.1 hC
    obtain ⟨z, hz, e⟩ := Classical.epsilon_spec (p := (· ∈ x • iwahoriSet₅ v n)) ⟨x, self x⟩
    exact Set.mem_of_eq_of_mem e.symm (stab_mul hx (iwahori_subset_para i hz))
  · have := congrFun h g
    rw [eP, finsum_mem_eq_finite_toFinset_sum _ fin, Pi.zero_apply, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast (add_pos q0 one_pos).ne')

variable (H : Arcs.St_haar k)
include H

theorem localZeta_indicator_eq (e : ℤ) (f : G k n → ℂ) (g : G k n) : zl e (one v E) X f g = zt E X fun x => f (g * finitePlaceEmbedding v (x ^ e)) := by
  simp only [zl, H.int, zt, wt, mul_assoc]; rfl

theorem shiftL (hX : X ≠ 0) {P : AdicGeneralLinear v n} (h : ∀ x ∈ box v E, P.val * x ∈ box v E') (h' : ∀ x ∈ box v E', P⁻¹.val * x ∈ box v E) :
    zt E' X F = wt X P * zt E X fun x => F (P * x) := by
  have := (H.haar n v).1
  rw [zt, zt, ← integral_mul_left_eq_self _ P, ← integral_const_mul]
  congr 1; funext x
  have : (P * x).val ∈ box v E' ↔ x.val ∈ box v E := ⟨fun a => by simpa using h' _ a, h _⟩
  simp only [one, Equiv.apply_symm_apply, this, wt_mul hX]; ring

theorem shiftR (hX : X ≠ 0) {P : AdicGeneralLinear v n} (h : ∀ x ∈ box v E, x * P.val ∈ box v E') (h' : ∀ x ∈ box v E', x * P⁻¹.val ∈ box v E) :
    zt E' X F = wt X P * zt E X fun x => F (x * P) := by
  have := (H.haar n v).2.1
  rw [zt, zt, ← integral_mul_right_eq_self _ P, ← integral_const_mul]
  congr 1; funext x
  have : (x * P).val ∈ box v E' ↔ x.val ∈ box v E := ⟨fun a => by simpa using h' _ a, h _⟩
  simp only [one, Equiv.apply_symm_apply, this, wt_mul hX]; ring

theorem shift (I : IwahoriCosetRules v n) (hX : X ≠ 0) {j : ℤ} {P : AdicGeneralLinear v n} (hP : P ∈ piI v n j) :
    (zt (HereditaryOrderPowerBound j) X F = wt X P * zt (HereditaryOrderPowerBound 0) X fun x => F (P * x)) ∧ zt (HereditaryOrderPowerBound j) X F = wt X P * zt (HereditaryOrderPowerBound 0) X fun x => F (x * P) :=
  have h := (mem_iwahoriCoset_iff.1 hP).2
  have h' := (mem_iwahoriCoset_iff.1 (I.inv _ _ hP)).2
  ⟨shiftL H hX (fun _ => box_mul (fun _ _ _ => by simp only [HereditaryOrderPowerBound]; push_cast; linarith) h) fun _ => box_mul (fun _ _ _ => by simp only [HereditaryOrderPowerBound]; push_cast; linarith) h',
   shiftR H hX (fun _ a => box_mul (fun _ _ _ => by simp only [HereditaryOrderPowerBound]; push_cast; linarith) a h) fun _ a => box_mul (fun _ _ _ => by simp only [HereditaryOrderPowerBound]; push_cast; linarith) a h'⟩

variable (hn : 0 < n)
include hn

theorem int (hX : Small n v X) (hF : Bd F) : Integrable (fun x => one v E (of.symm x.val) * wt X x * F x) (muAt n v) := by
  obtain ⟨C, hC⟩ := hF.2
  simpa only [wt, mul_assoc] using (Arcs.LocalZetaIntegralTheory.int_zeta H hn (step E) hX.1 hX.2).mul_bdd hF.1.measurable.aestronglyMeasurable (.of_forall hC)

theorem kill (hX : Small n v X) {ι : Type} {s : Finset ι} (hs : s.Nonempty) {F' : ι → AdicGeneralLinear v n → ℂ} (hF : ∀ i, Bd (F' i)) (h : ∀ i ∈ s, zt E X F = zt E X (F' i))
    (h0 : ∀ x, ∑ i ∈ s, F' i x = 0) : zt E X F = 0 := by
  have : ∑ i ∈ s, zt E X F = 0 := by
    rw [Finset.sum_congr rfl h]
    simp only [zt]
    rw [← integral_finsetSum _ fun i _ => int H hn hX (hF i)]
    simp only [← Finset.mul_sum, h0, mul_zero, integral_zero]
  simpa [hs.ne_empty] using this

omit H hn in
theorem integral_indicator_iwahori (I : IwahoriCosetRules v n) (h : ∀ x ∈ iwahoriSet₅ v n, F x = F 1) : ∫ x, (if x ∈ iwahoriSet₅ v n then 1 else 0) * wt X x * F x ∂muAt n v = (muAt n v).real (iwahoriSet₅ v n) * F 1 := by
  rw [← Complex.real_smul, ← integral_indicator_const _ (I.zero ▸ (I.top 0).2).measurableSet]
  congr 1; funext x
  by_cases hx : x ∈ iwahoriSet₅ v n
  · simp [hx, wt_one hx.1, h x hx]
  · simp [hx]

theorem ends (I : IwahoriCosetRules v n) (hX : Small n v X) (hF : Bd F) (h : ∀ x ∈ iwahoriSet₅ v n, F x = F 1) (h0 : ∀ J, J ≠ ∅ → J ≠ .univ → zt (LatticeEntryBound J) X F = 0) :
    zt (HereditaryOrderPowerBound 0) X F + (-1) ^ n * zt (HereditaryOrderPowerBound 1) X F = (muAt n v).real (iwahoriSet₅ v n) * F 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← integral_indicator_iwahori (X := X) I h]
  simp only [incl, Finset.sum_mul, mul_assoc ((-1 : ℂ) ^ _)]
  rw [integral_finsetSum _ fun J _ => (int H hn hX hF).const_mul _]
  simp only [integral_const_mul]
  change _ = ∑ J : Finset (Fin n), (-1) ^ J.card * zt (LatticeEntryBound J) X F
  rw [Fintype.sum_eq_add ∅ Finset.univ Finset.univ_nonempty.ne_empty.symm fun J hJ => mul_eq_zero_of_right _ (h0 J hJ.1 hJ.2),
    show LatticeEntryBound ∅ = HereditaryOrderPowerBound (n := n) 0 by ext; simp [LatticeEntryBound, HereditaryOrderPowerBound], show LatticeEntryBound .univ = HereditaryOrderPowerBound (n := n) 1 by ext; simp [LatticeEntryBound, HereditaryOrderPowerBound]]
  simp [zt]

theorem lim (I : IwahoriCosetRules v n) (hF : Bd F) (h : ∀ x ∈ iwahoriSet₅ v n, F x = F 1) : Tendsto (zt (HereditaryOrderPowerBound 0) · F) (𝓝[≠] 0) (𝓝 ((muAt n v).real (iwahoriSet₅ v n) * F 1)) := by
  have qn : 0 < q v ^ n := pow_pos q0 n
  have s0 : Small n v ((q v ^ n)⁻¹ : ℝ) := ⟨by exact_mod_cast (inv_pos.2 qn).ne', by rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 qn).le, inv_mul_cancel₀ qn.ne']⟩
  have ho : ∀ x : AdicGeneralLinear v n, x.val ∈ box v (HereditaryOrderPowerBound 0) → ∃ m : ℕ, ordAt x.val.det = m ∧ (x ∈ iwahoriSet₅ v n ↔ m = 0) := fun x hx => by
    have hx' : x.val ∈ box v fun a b => (a.val : ℝ) - b.val := by simpa [box, HereditaryOrderPowerBound] using hx
    have h1 := det_le hx'
    have h2 : ‖x.val.det‖ = q v ^ (-ordAt x.val.det) := Arcs.LocalZetaIntegralTheory.norm_det x
    rw [sub_self, zero_div, Real.rpow_zero, h2, zpow_le_one_iff_right₀ q1] at h1
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonpos.1 h1)
    refine ⟨m, hm, mem_stab.trans ?_⟩
    rw [and_iff_left hx', h2, zpow_eq_one_iff_right₀ q0.le q1.ne', hm]; omega
  rw [← integral_indicator_iwahori (X := 0) I h]
  refine tendsto_integral_filter_of_dominated_convergence _ ((small (n := n) (v := v)).mono fun X hX => (int H hn hX hF).1) ((small (n := n) (v := v)).mono fun X hX => .of_forall fun x => ?_)
    (int (E := HereditaryOrderPowerBound 0) H hn s0 hF).norm (.of_forall fun x => ?_)
  · by_cases hx : x.val ∈ box v (HereditaryOrderPowerBound 0)
    · obtain ⟨m, hm, -⟩ := ho x hx
      simp only [wt, norm_mul, hm, zpow_natCast, norm_pow]
      gcongr
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 qn).le, ← one_div, le_div_iff₀ qn]; exact hX.2
    · simp [one, hx]
  · by_cases hx : x.val ∈ box v (HereditaryOrderPowerBound 0)
    · obtain ⟨m, hm, h1⟩ := ho x hx
      simp only [wt, hm, zpow_natCast, h1, one, Equiv.apply_symm_apply, hx, ite_true]
      refine (Continuous.tendsto' (by fun_prop) _ _ ?_).mono_left nhdsWithin_le_nhds
      by_cases h : m = 0 <;> simp [h]
    · have : x ∉ iwahoriSet₅ v n := fun a => hx (I.zero ▸ a : x ∈ piI v n 0).2
      simp [one, hx, this]

end GeneralLinearForms.JacquetLanglandsSteinberg.SignLemmas
