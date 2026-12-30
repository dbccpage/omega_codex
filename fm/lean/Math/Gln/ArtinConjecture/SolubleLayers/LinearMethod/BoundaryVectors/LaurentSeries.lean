import Mathlib
noncomputable section
open Filter Topology UniformSpace IsUltrametricDist
namespace ArtinSoluble.L.Vec
variable {I R : Type} [Fintype I] [NormedCommRing R] (ρ : I → ℝ)

def radiusWeight (a : I → ℚ) : ℝ := Real.exp (∑ i, Real.log (ρ i) * a i)

theorem radiusWeight_pos (a) : 0 < radiusWeight ρ a := Real.exp_pos _
@[simp] theorem wgt_zero_eq_one : radiusWeight ρ 0 = 1 := by simp [radiusWeight]
theorem wgt_add_eq_mul (a b) : radiusWeight ρ (a + b) = radiusWeight ρ a * radiusWeight ρ b := by simp [radiusWeight, mul_add, Finset.sum_add_distrib, Real.exp_add]
theorem wgt_neg_eq_inv (a) : radiusWeight ρ (-a) = (radiusWeight ρ a)⁻¹ := by simp [radiusWeight, Real.exp_neg]
theorem radiusWeight_eq_prod (h : ∀ i, 0 < ρ i) (a) : radiusWeight ρ a = ∏ i, ρ i ^ (a i : ℝ) := by
  simp [radiusWeight, Real.exp_sum, Real.rpow_def_of_pos (h _)]

def gn (f : AddMonoidAlgebra R (I → ℚ)) : ℝ := ⨆ a, ‖f.coeff a‖ * radiusWeight ρ a

theorem norm_coeff_mul_le_gaussNorm (f : AddMonoidAlgebra R (I → ℚ)) (a) : ‖f.coeff a‖ * radiusWeight ρ a ≤ gn ρ f := by
  refine le_ciSup (f := fun a => ‖f.coeff a‖ * radiusWeight ρ a) (Tendsto.bddAbove_range_of_cofinite (a := 0) ?_) a
  exact tendsto_const_nhds.congr' (f.coeff.support.eventually_cofinite_notMem.mono fun a h => by simp_all)

theorem gaussNorm_nonneg₃ (f : AddMonoidAlgebra R (I → ℚ)) : 0 ≤ gn ρ f := le_trans (by simp) (norm_coeff_mul_le_gaussNorm ρ f 0)

variable [IsUltrametricDist R]

theorem gaussNorm_add_le_max₃ (f g : AddMonoidAlgebra R (I → ℚ)) : gn ρ (f + g) ≤ max (gn ρ f) (gn ρ g) := ciSup_le fun a => by
  refine le_trans ?_ (max_le_max (norm_coeff_mul_le_gaussNorm ρ f a) (norm_coeff_mul_le_gaussNorm ρ g a))
  rw [← max_mul_of_nonneg _ _ (radiusWeight_pos ρ a).le]
  exact mul_le_mul_of_nonneg_right (norm_add_le_max _ _) (radiusWeight_pos ρ a).le

variable (R) in
def gnorm : RingSeminorm (AddMonoidAlgebra R (I → ℚ)) where
  toFun := gn ρ
  map_zero' := by simp [gn]
  neg' f := by simp [gn]
  add_le' f g := (gaussNorm_add_le_max₃ ρ f g).trans (max_le_add_of_nonneg (gaussNorm_nonneg₃ ρ f) (gaussNorm_nonneg₃ ρ g))
  mul_le' f g := ciSup_le fun a => by
    have h0 := div_nonneg (mul_nonneg (gaussNorm_nonneg₃ ρ f) (gaussNorm_nonneg₃ ρ g)) (radiusWeight_pos ρ a).le
    rw [← le_div_iff₀ (radiusWeight_pos ρ a), AddMonoidAlgebra.coeff_mul]
    refine norm_sum_le_of_forall_le_of_nonneg h0 fun b _ => norm_sum_le_of_forall_le_of_nonneg h0 fun c _ => ?_
    dsimp only
    split_ifs with e
    · refine (norm_mul_le _ _).trans ?_
      rw [le_div_iff₀ (radiusWeight_pos ρ a), ← e, wgt_add_eq_mul, mul_mul_mul_comm]
      exact mul_le_mul (norm_coeff_mul_le_gaussNorm ρ f b) (norm_coeff_mul_le_gaussNorm ρ g c) (mul_nonneg (norm_nonneg _) (radiusWeight_pos ρ c).le) (gaussNorm_nonneg₃ ρ f)
    · simpa using h0

variable (R) in
def RationalLaurentPolynomial (_ρ : I → ℝ) : Type := AddMonoidAlgebra R (I → ℚ)

instance : SeminormedCommRing (RationalLaurentPolynomial R ρ) :=
  ({ (gnorm R ρ).toSeminormedRing with mul_comm := mul_comm } : SeminormedCommRing (AddMonoidAlgebra R (I → ℚ)))

variable (R) in
def BanachLaurentSeries : Type := Completion (RationalLaurentPolynomial R ρ)

namespace BanachLaurentSeries
instance instNormedCommRing : NormedCommRing (BanachLaurentSeries R ρ) := inferInstanceAs (NormedCommRing (Completion (RationalLaurentPolynomial R ρ)))
instance instCompleteSpace : CompleteSpace (BanachLaurentSeries R ρ) := inferInstanceAs (CompleteSpace (Completion (RationalLaurentPolynomial R ρ)))

def ofPoly : AddMonoidAlgebra R (I → ℚ) →+* BanachLaurentSeries R ρ := Completion.coeRingHom (α := RationalLaurentPolynomial R ρ)

theorem norm_ofPoly (f : AddMonoidAlgebra R (I → ℚ)) : ‖ofPoly ρ f‖ = gn ρ f := Completion.norm_coe (E := RationalLaurentPolynomial R ρ) f
theorem denseRange : DenseRange (ofPoly (R := R) ρ) := Completion.denseRange_coe (α := RationalLaurentPolynomial R ρ)

instance : IsUltrametricDist (BanachLaurentSeries R ρ) := isUltrametricDist_of_forall_norm_add_le_max_norm <|
  (denseRange ρ).induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) fun f g => by
    simpa only [← map_add, norm_ofPoly] using gaussNorm_add_le_max₃ ρ f g

theorem exists_extend {V : Type} [NormedAddCommGroup V] [CompleteSpace V] (φ : AddMonoidAlgebra R (I → ℚ) →+ V)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ f, gn ρ f < δ → ‖φ f‖ < ε) : ∃ Φ : BanachLaurentSeries R ρ →+ V, Continuous Φ ∧ ∀ f, Φ (ofPoly ρ f) = φ f := by
  let ψ : RationalLaurentPolynomial R ρ →+ V := φ
  have hc : Continuous ψ := continuous_of_tendsto_nhds_zero ψ <| Metric.tendsto_nhds_nhds.2 (by
    simp only [dist_zero_right]; exact h)
  exact ⟨ψ.extension hc, ψ.continuous_extension hc, ψ.extension_coe hc⟩

def single (a : I → ℚ) : R →+ BanachLaurentSeries R ρ := AddMonoidHom.mk' (fun r => ofPoly ρ (.single a r)) (by simp)

def const : R →+* BanachLaurentSeries R ρ := (ofPoly ρ).comp AddMonoidAlgebra.singleZeroRingHom

theorem const_eq (r : R) : const ρ r = single ρ 0 r := rfl
theorem single_def (a) (r : R) : single ρ a r = ofPoly ρ (.single a r) := rfl
@[simp] theorem single_one : single ρ 0 (1 : R) = 1 := (const ρ).map_one
theorem single_mul (a b) (r s : R) : single ρ a r * single ρ b s = single ρ (a + b) (r * s) := by
  simp only [single_def, ← map_mul, AddMonoidAlgebra.single_mul_single]

theorem norm_single (a) (r : R) : ‖single ρ a r‖ = ‖r‖ * radiusWeight ρ a := by
  rw [single_def, norm_ofPoly]
  refine le_antisymm (ciSup_le fun b => ?_) (le_trans (by simp) (norm_coeff_mul_le_gaussNorm ρ _ a))
  by_cases e : a = b
  · simp [e]
  · simpa [e] using mul_nonneg (norm_nonneg r) (radiusWeight_pos ρ a).le

@[simp] theorem norm_const (r : R) : ‖const ρ r‖ = ‖r‖ := by simp [const_eq, norm_single]

instance [NormOneClass R] : NormOneClass (BanachLaurentSeries R ρ) := ⟨by rw [← (const ρ).map_one, norm_const, norm_one]⟩

theorem continuous_single (a) : Continuous (single (R := R) ρ a) :=
  AddMonoidHomClass.continuous_of_bound _ (radiusWeight ρ a) fun r => by rw [norm_single, mul_comm]

variable {ρ}

@[elab_as_elim] theorem induction {P : BanachLaurentSeries R ρ → Prop} (f : BanachLaurentSeries R ρ) (closed : IsClosed {f | P f})
    (single : ∀ a r, P (single ρ a r)) (add : ∀ f g, P f → P g → P (f + g)) : P f :=
  (denseRange ρ).induction_on f closed fun g => by
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simpa using single 0 0
    | add f g h k => rw [map_add]; exact add _ _ h k
    | single a r => exact single a r

variable [CompleteSpace R]

theorem exists_coeff (a : I → ℚ) : ∃ Φ : BanachLaurentSeries R ρ →+ R, Continuous Φ ∧ ∀ f, Φ (ofPoly ρ f) = f.coeff a :=
  exists_extend ρ (AddMonoidHom.mk' (fun f : AddMonoidAlgebra R (I → ℚ) => f.coeff a) fun _ _ => rfl) fun ε h =>
    ⟨ε * radiusWeight ρ a, mul_pos h (radiusWeight_pos ρ a), fun f k => lt_of_mul_lt_mul_right ((norm_coeff_mul_le_gaussNorm ρ f a).trans_lt k) (radiusWeight_pos ρ a).le⟩

def coeff (a : I → ℚ) : BanachLaurentSeries R ρ →+ R := (exists_coeff a).choose

@[fun_prop] theorem continuous_coeff (a) : Continuous (coeff (R := R) (ρ := ρ) a) := (exists_coeff a).choose_spec.1
@[simp] theorem coeff_ofPoly (a) (f : AddMonoidAlgebra R (I → ℚ)) : coeff a (ofPoly ρ f) = f.coeff a :=
  (exists_coeff a).choose_spec.2 f
@[simp] theorem coeff_single (a b) (r : R) : coeff b (single ρ a r) = if a = b then r else 0 := by
  simp [single_def, Finsupp.single_apply]

theorem coeff_le (f : BanachLaurentSeries R ρ) (a) : ‖coeff a f‖ * radiusWeight ρ a ≤ ‖f‖ :=
  (denseRange ρ).induction_on f (isClosed_le (by fun_prop) (by fun_prop)) fun g => by simpa [norm_ofPoly] using norm_coeff_mul_le_gaussNorm ρ g a

theorem tendsto_coeff (f : BanachLaurentSeries R ρ) : Tendsto (fun a => ‖coeff a f‖ * radiusWeight ρ a) cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε h => ?_
  obtain ⟨g, hg⟩ := (denseRange ρ).exists_dist_lt f h
  filter_upwards [g.coeff.support.eventually_cofinite_notMem] with a ha
  rw [dist_eq_norm] at hg
  simpa [Finsupp.notMem_support_iff.1 ha, abs_of_pos (radiusWeight_pos ρ a)] using (coeff_le _ a).trans_lt hg

theorem norm_le_iff {f : BanachLaurentSeries R ρ} {B : ℝ} : ‖f‖ ≤ B ↔ ∀ a, ‖coeff a f‖ * radiusWeight ρ a ≤ B := by
  refine ⟨fun h a => (coeff_le f a).trans h, fun h => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨g, hg⟩ := (denseRange ρ).exists_dist_lt f (half_pos hε)
  rw [dist_eq_norm] at hg
  have : ‖ofPoly ρ g‖ ≤ B + ε / 2 := (norm_ofPoly ρ g).trans_le <| ciSup_le fun a => by
    have h1 := coeff_le (f - ofPoly ρ g) a
    rw [map_sub, coeff_ofPoly] at h1
    nlinarith [h a, norm_le_insert (coeff a f) (g.coeff a), radiusWeight_pos ρ a]
  linarith [norm_le_insert' f (ofPoly ρ g)]

@[ext] theorem ext {f g : BanachLaurentSeries R ρ} (h : ∀ a, coeff a f = coeff a g) : f = g :=
  sub_eq_zero.1 <| norm_le_zero_iff.1 <| norm_le_iff.2 fun a => by simp [h a]

omit [CompleteSpace R] in
theorem summable_single {σ : Type} {e : σ → I → ℚ} {c : σ → R} (h : Tendsto (fun s => ‖c s‖ * radiusWeight ρ (e s)) cofinite (𝓝 0)) :
    Summable fun s => single ρ (e s) (c s) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [norm_single])

theorem hasSum_single (f : BanachLaurentSeries R ρ) : HasSum (fun a => single ρ a (coeff a f)) f := by
  obtain ⟨g, hg⟩ := summable_single (e := fun a => a) (tendsto_coeff f)
  suffices g = f from by rwa [this] at hg
  ext b
  simpa using (hg.map _ (continuous_coeff b)).unique (_root_.hasSum_single b fun a h => by simp [h])

theorem coeff_single_mul (a b) (r : R) (f : BanachLaurentSeries R ρ) : coeff b (single ρ a r * f) = r * coeff (b - a) f := by
  induction f using induction with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | single c s => simp [single_mul, eq_sub_iff_add_eq']
  | add f g h k => simp only [mul_add, map_add, h, k]

@[simp] theorem coeff_const_mul (b) (r : R) (f : BanachLaurentSeries R ρ) : coeff b (const ρ r * f) = r * coeff b f := by
  simp [const_eq, coeff_single_mul]

theorem hasSum_coeff_mul (f g : BanachLaurentSeries R ρ) (b) : HasSum (fun a => coeff a f * coeff (b - a) g) (coeff b (f * g)) := by
  simpa [Function.comp_def, coeff_single_mul] using ((hasSum_single f).mul_right g).map _ (continuous_coeff b)

variable (R ρ) in
def reg (i : I) : Subring (BanachLaurentSeries R ρ) where
  carrier := {f | ∀ a : I → ℚ, a i < 0 → coeff a f = 0}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' h k a e := by simp [h a e, k a e]
  one_mem' a e := by rw [← single_one, coeff_single, if_neg]; rintro rfl; simp at e
  mul_mem' {f g} h k b e := (hasSum_coeff_mul f g b).unique <| hasSum_zero.congr_fun fun a => by
    rcases lt_or_ge (a i) 0 with l | l
    · simp [h a l]
    · simp [k (b - a) (sub_neg.2 (e.trans_le l))]

theorem mem_reg {i : I} {f : BanachLaurentSeries R ρ} : f ∈ reg R ρ i ↔ ∀ a : I → ℚ, a i < 0 → coeff a f = 0 := Iff.rfl

theorem single_mem {i : I} {a : I → ℚ} (h : 0 ≤ a i) (r : R) : single ρ a r ∈ reg R ρ i := fun b e => by
  rw [coeff_single, if_neg]; rintro rfl; exact h.not_gt e

theorem const_mem (i : I) (r : R) : const ρ r ∈ reg R ρ i := single_mem (a := 0) le_rfl r

theorem isClosed_reg (i : I) : IsClosed (reg R ρ i : Set (BanachLaurentSeries R ρ)) := by
  change IsClosed {f : BanachLaurentSeries R ρ | ∀ a : I → ℚ, a i < 0 → coeff a f = 0}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_eq (continuous_coeff a) continuous_const

end BanachLaurentSeries
end ArtinSoluble.L.Vec
