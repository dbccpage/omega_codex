import Mathlib
noncomputable section
open Filter Topology UniformSpace IsUltrametricDist
namespace ArtinSoluble.L.Blk.BlockVolumeForm
variable {k R S : Type} [NormedCommRing R] [IsUltrametricDist R] [NormedCommRing S] [IsUltrametricDist S]

attribute [-simp] LaurentPolynomial.single_eq_C_mul_T

theorem le_gauss (f : AddMonoidAlgebra R ℤ) (a) : ‖f.coeff a‖ ≤ ⨆ a, ‖f.coeff a‖ :=
  le_ciSup (f := norm ∘ f.coeff) (by rw [Set.range_comp]; exact (f.coeff.finite_range.image norm).bddAbove) a

variable (R) in
def gauss : RingSeminorm (AddMonoidAlgebra R ℤ) where
  toFun f := ⨆ a, ‖f.coeff a‖
  map_zero' := by simp
  neg' f := by simp
  add_le' f g := ciSup_le fun a => norm_add_le_of_le (le_gauss f a) (le_gauss g a)
  mul_le' f g := ciSup_le fun a => by
    have h b c := norm_mul_le_of_le (le_gauss f b) (le_gauss g c)
    have h0 := (norm_nonneg _).trans (h 0 0)
    rw [AddMonoidAlgebra.coeff_mul]
    refine norm_sum_le_of_forall_le_of_nonneg h0 fun b _ => norm_sum_le_of_forall_le_of_nonneg h0 fun c _ => ?_
    dsimp only
    split_ifs
    exacts [h b c, by simpa using h0]

variable (R) in
def CircleLaurentPolynomial : Type := AddMonoidAlgebra R ℤ

instance : SeminormedCommRing (CircleLaurentPolynomial R) := ({ (gauss R).toSeminormedRing with mul_comm := mul_comm } : SeminormedCommRing (AddMonoidAlgebra R ℤ))

variable (R) in
theorem exists_circ : ∃ (A : Type) (_ : NormedCommRing A) (j : AddMonoidAlgebra R ℤ →+* A),
    CompleteSpace A ∧ DenseRange j ∧ ∀ f, ‖j f‖ = ⨆ a, ‖f.coeff a‖ :=
  ⟨Completion (CircleLaurentPolynomial R), inferInstance, Completion.coeRingHom (α := CircleLaurentPolynomial R), inferInstance, Completion.denseRange_coe (α := CircleLaurentPolynomial R),
    Completion.norm_coe (E := CircleLaurentPolynomial R)⟩

variable (R) in
def Circ : Type := (exists_circ R).choose

namespace Circ
instance instNormedCommRing : NormedCommRing (Circ R) := (exists_circ R).choose_spec.choose
def ofPoly : AddMonoidAlgebra R ℤ →+* Circ R := (exists_circ R).choose_spec.choose_spec.choose
instance instCompleteSpace : CompleteSpace (Circ R) := (exists_circ R).choose_spec.choose_spec.choose_spec.1
theorem dense : DenseRange (ofPoly (R := R)) := (exists_circ R).choose_spec.choose_spec.choose_spec.2.1
theorem norm_ofPoly (f : AddMonoidAlgebra R ℤ) : ‖ofPoly f‖ = ⨆ a, ‖f.coeff a‖ := (exists_circ R).choose_spec.choose_spec.choose_spec.2.2 f

instance : IsUltrametricDist (Circ R) := isUltrametricDist_of_forall_norm_add_le_max_norm <|
  dense.induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) fun f g => by
    simp only [← map_add, norm_ofPoly]
    exact ciSup_le fun a => (norm_add_le_max (f.coeff a) _).trans (max_le_max (le_gauss f a) (le_gauss g a))

def single (a : ℤ) : R →+ Circ R := .mk' (fun r => ofPoly (.single a r)) (by simp)
def const : R →+* Circ R := ofPoly.comp AddMonoidAlgebra.singleZeroRingHom

theorem const_eq (r : R) : const r = single 0 r := rfl
@[simp] theorem single_one : single 0 (1 : R) = 1 := const.map_one
theorem single_mul (a b) (r s : R) : single a r * single b s = single (a + b) (r * s) :=
  (map_mul ofPoly _ _).symm.trans (congrArg _ (AddMonoidAlgebra.single_mul_single ..))
theorem single_pow (a) (r : R) (n : ℕ) : single a r ^ n = single (n * a) (r ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, single_mul, add_mul]

@[simp] theorem norm_single (a) (r : R) : ‖single a r‖ = ‖r‖ := (norm_ofPoly _).trans <|
  le_antisymm (ciSup_le fun b => by by_cases e : a = b <;> simp [e]) (le_trans (by simp) (le_gauss _ a))
@[simp] theorem norm_const (r : R) : ‖const r‖ = ‖r‖ := norm_single 0 r
theorem continuous_const : Continuous (const (R := R)) := (AddMonoidHomClass.isometry_of_norm _ norm_const).continuous
instance [NormOneClass R] : NormOneClass (Circ R) := ⟨by rw [← const.map_one, norm_const, norm_one]⟩

@[elab_as_elim] theorem induction {P : Circ R → Prop} (f : Circ R) (closed : IsClosed {f | P f})
    (single : ∀ a r, P (single a r)) (add : ∀ f g, P f → P g → P (f + g)) : P f := dense.induction_on f closed fun g => by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simpa using single 0 0
  | add f g h k => rw [map_add]; exact add _ _ h k
  | single a r => exact single a r

variable [CompleteSpace R] [CompleteSpace S]

theorem exists_coeff (a : ℤ) : ∃ Φ : Circ R →+ R, Continuous Φ ∧ ∀ f, Φ (ofPoly f) = f.coeff a := by
  let j : CircleLaurentPolynomial R →+* Circ R := ofPoly
  let c : CircleLaurentPolynomial R →+ R := .mk' (fun f : AddMonoidAlgebra R ℤ => f.coeff a) fun _ _ => rfl
  have hj := (AddMonoidHomClass.isometry_of_norm j norm_ofPoly).isUniformInducing
  have hc := AddMonoidHomClass.uniformContinuous_of_bound c 1 fun f => (le_gauss f a).trans (one_mul _).ge
  obtain ⟨Φ, h, e⟩ : ∃ Φ : Circ R → R, Continuous Φ ∧ ∀ f, Φ (ofPoly f) = f.coeff a :=
    ⟨_, (uniformContinuous_uniformly_extend hj dense hc).continuous, uniformly_extend_of_ind hj dense hc⟩
  exact ⟨.mk' Φ (dense.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun f g => by rw [← map_add, e, e, e]; rfl), h, e⟩

def coeff (a : ℤ) : Circ R →+ R := (exists_coeff a).choose

@[fun_prop] theorem continuous_coeff (a) : Continuous (coeff (R := R) a) := (exists_coeff a).choose_spec.1
@[simp] theorem coeff_ofPoly (a) (f : AddMonoidAlgebra R ℤ) : coeff a (ofPoly f) = f.coeff a := (exists_coeff a).choose_spec.2 f
@[simp] theorem coeff_single (a b) (r : R) : coeff b (single a r) = if a = b then r else 0 := by simp [single, Finsupp.single_apply]

theorem coeff_le (f : Circ R) (a) : ‖coeff a f‖ ≤ ‖f‖ :=
  dense.induction_on f (isClosed_le (by fun_prop) (by fun_prop)) fun g => by simpa [norm_ofPoly] using le_gauss g a

theorem tendsto_coeff (f : Circ R) : Tendsto (coeff · f) cofinite (𝓝 0) := Metric.tendsto_nhds.2 fun ε h => by
  obtain ⟨g, hg⟩ := dense.exists_dist_lt f h
  filter_upwards [g.coeff.support.eventually_cofinite_notMem] with a ha
  rw [dist_eq_norm] at hg
  simpa [Finsupp.notMem_support_iff.1 ha] using (coeff_le _ a).trans_lt hg

theorem norm_le_iff {f : Circ R} {B : ℝ} : ‖f‖ ≤ B ↔ ∀ a, ‖coeff a f‖ ≤ B := by
  refine ⟨fun h a => (coeff_le f a).trans h, fun h => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨g, hg⟩ := dense.exists_dist_lt f (half_pos hε)
  rw [dist_eq_norm] at hg
  have : ‖ofPoly g‖ ≤ B + ε / 2 := (norm_ofPoly g).trans_le <| ciSup_le fun a => by
    have h1 := coeff_le (f - ofPoly g) a
    rw [map_sub, coeff_ofPoly] at h1
    linarith [h a, norm_le_insert (coeff a f) (g.coeff a)]
  linarith [norm_le_insert' f (ofPoly g)]

@[ext] theorem ext {f g : Circ R} (h : ∀ a, coeff a f = coeff a g) : f = g :=
  sub_eq_zero.1 <| norm_le_zero_iff.1 <| norm_le_iff.2 fun a => by simp [h a]

theorem exists_hasSum {c : ℤ → R} (h : Tendsto c cofinite (𝓝 0)) : ∃ f, HasSum (fun a => single a (c a)) f ∧ ∀ a, coeff a f = c a := by
  obtain ⟨f, hf⟩ : Summable fun a => single a (c a) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_zero_iff_norm_tendsto_zero.2 (by simpa using h.norm))
  exact ⟨f, hf, fun b => by simpa using (hf.map _ (continuous_coeff b)).unique (hasSum_single b fun a h => by simp [h])⟩

theorem hasSum (f : Circ R) : HasSum (fun a => single a (coeff a f)) f := by
  obtain ⟨g, h, e⟩ := exists_hasSum (tendsto_coeff f)
  rwa [ext e] at h

theorem coeff_single_mul (a b) (r : R) (f : Circ R) : coeff b (single a r * f) = r * coeff (b - a) f := by
  induction f using induction with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | single c s => simp [single_mul, eq_sub_iff_add_eq']
  | add f g h k => simp only [mul_add, map_add, h, k]

@[simp] theorem coeff_const_mul (b) (r : R) (f : Circ R) : coeff b (const r * f) = r * coeff b f := by simp [const_eq, coeff_single_mul]

theorem hasSum_coeff_mul (f g : Circ R) (b) : HasSum (fun a => coeff a f * coeff (b - a) g) (coeff b (f * g)) := by
  simpa [Function.comp_def, coeff_single_mul] using (f.hasSum.mul_right g).map _ (continuous_coeff b)

instance instNormedAlgebra [NormedField k] [NormedAlgebra k R] : NormedAlgebra k (Circ R) where
  __ := (const.comp (algebraMap k R)).toAlgebra
  norm_smul_le c f := norm_le_iff.2 fun a => by
    change ‖coeff a (const (algebraMap k R c) * f)‖ ≤ _
    grw [coeff_const_mul, ← Algebra.smul_def, norm_smul, coeff_le]

theorem algebraMap_eq [NormedField k] [NormedAlgebra k R] (c : k) : algebraMap k (Circ R) c = const (algebraMap k R c) := rfl

variable (R) in
def reg : Subring (Circ R) where
  carrier := {f | ∀ a < 0, coeff a f = 0}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' h k a e := by simp [h a e, k a e]
  one_mem' a e := by rw [← single_one, coeff_single, if_neg e.ne']
  mul_mem' {f g} h k b e := (hasSum_coeff_mul f g b).unique <| hasSum_zero.congr_fun fun a => by
    rcases lt_or_ge a 0 with l | l
    exacts [by simp [h a l], by simp [k (b - a) (by omega)]]

theorem mem_reg {f : Circ R} : f ∈ reg R ↔ ∀ a < 0, coeff a f = 0 := Iff.rfl
theorem single_mem {a : ℤ} (h : 0 ≤ a) (r : R) : single a r ∈ reg R := fun b e => by rw [coeff_single, if_neg (by omega)]

theorem isClosed_reg : IsClosed (reg R : Set (Circ R)) := by
  change IsClosed {f : Circ R | ∀ a < 0, coeff a f = 0}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_eq (continuous_coeff a) _root_.continuous_const

instance : CompleteSpace (reg R) := isClosed_reg.completeSpace_coe

def regConst : R →+* reg R := const.codRestrict _ (single_mem le_rfl)

instance [NormedField k] [NormedAlgebra k R] : NormedAlgebra k (reg R) where
  __ := (regConst.comp (algebraMap k R)).toAlgebra
  norm_smul_le c f := norm_smul_le c f.1

variable (f : R →+* S) (hf : Continuous f)
include hf

theorem exists_eval {w : ℤ → S} {M : ℝ} (h : ∀ a, ‖w a‖ ≤ M) : ∃ e : Circ R →+ S, Continuous e ∧ (∀ a r, e (single a r) = f r * w a) ∧
    ∀ x y, (∀ a b, coeff a x ≠ 0 → coeff b y ≠ 0 → w (a + b) = w a * w b) → e (x * y) = e x * e y := by
  have T : Tendsto (fun r => ‖f r‖ * M) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have (x : Circ R) : Summable fun a => f (coeff a x) * w a := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm (fun a => norm_mul_le_of_le le_rfl (h a)) (T.comp x.tendsto_coeff))
  obtain ⟨e, he⟩ : ∃ e : Circ R →+ S, ∀ x, HasSum (fun a => f (coeff a x) * w a) (e x) := by
    choose e he using this
    exact ⟨.mk' e fun x y => (he _).unique (by simpa only [map_add, add_mul] using (he x).add (he y)), he⟩
  have c : Continuous e := continuous_of_tendsto_nhds_zero e (NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => by
    obtain ⟨δ, d0, k⟩ := Metric.eventually_nhds_iff.1 (T.eventually_le_const (half_pos hε))
    filter_upwards [tendsto_norm_zero.eventually_lt_const d0] with x hx
    exact (he x).tsum_eq ▸ (norm_tsum_le_of_forall_le fun a => (norm_mul_le_of_le le_rfl (h a)).trans
      (k (by simpa using (x.coeff_le a).trans_lt hx))).trans_lt (half_lt_self hε))
  have s a r : e (single a r) = f r * w a := ((he _).unique (hasSum_single a fun b h => by simp [h.symm])).trans (by simp)
  refine ⟨e, c, s, fun x y m => ((x.hasSum.mul_right y).map e c).unique (((he x).mul_right _).congr_fun fun a => ?_)⟩
  refine ((y.hasSum.mul_left (single a (coeff a x))).map e c).unique (((he y).mul_left _).congr_fun fun b => ?_)
  rw [Function.comp, single_mul, s, mul_mul_mul_comm, ← map_mul]
  by_cases z : coeff a x * coeff b y = 0
  · simp only [z, map_zero, zero_mul]
  · rw [m a b (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)]

theorem exists_hom {w : ℤ → S} {M : ℝ} (h : ∀ a, ‖w a‖ ≤ M) (w0 : w 0 = 1) (m : ∀ a b, w (a + b) = w a * w b) :
    ∃ e : Circ R →+* S, Continuous e ∧ ∀ a r, e (single a r) = f r * w a :=
  (exists_eval f hf h).elim fun e ⟨c, s, k⟩ => ⟨{ e with map_one' := by simpa [w0] using s 0 1, map_mul' x y := k x y fun a b _ _ => m a b }, c, s⟩

theorem exists_regHom {z : S} {M : ℝ} (h : ∀ n : ℕ, ‖z ^ n‖ ≤ M) : ∃ e : reg R →+* S, Continuous e ∧
    (∀ a (h : 0 ≤ a) r, e ⟨_, single_mem h r⟩ = f r * z ^ a.toNat) ∧ ∀ x, HasSum (fun a : ℤ => f (coeff a x.1) * z ^ a.toNat) (e x) := by
  obtain ⟨e, c, s, k⟩ := exists_eval f hf fun a => h a.toNat
  exact ⟨.mk' ⟨⟨fun x => e x, by simpa using s 0 1⟩, fun x y => k x y fun a b u v => by
    rw [Int.toNat_add (not_lt.1 (mt (x.2 a) u)) (not_lt.1 (mt (y.2 b) v)), pow_add]⟩ fun x y => e.map_add x y,
    c.comp continuous_subtype_val, fun a _ => s a, fun x => (x.1.hasSum.map e c).congr_fun fun a => (s _ _).symm⟩

theorem exists_map : ∃ e : Circ R →+* Circ S, Continuous e ∧ ∀ a r, e (single a r) = single a (f r) := by
  simpa [const_eq, single_mul] using exists_hom (const.comp f) (continuous_const.comp hf) fun a => (norm_single a (1 : S)).le

def map : Circ R →+* Circ S := (exists_map f hf).choose

@[fun_prop] theorem continuous_map : Continuous (map f hf) := (exists_map f hf).choose_spec.1
@[simp] theorem map_single (a r) : map f hf (single a r) = single a (f r) := (exists_map f hf).choose_spec.2 a r
@[simp] theorem map_const (r) : map f hf (const r) = const (f r) := map_single f hf 0 r

@[simp] theorem coeff_map (a x) : coeff a (map f hf x) = f (coeff a x) := by
  induction x using induction with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | single c s => simp [apply_ite f]
  | add f g h k => simp only [map_add, h, k]

def regMap : reg R →+* reg S := (map f hf).restrict _ _ fun x h a e => by rw [coeff_map, h a e, map_zero]

@[simp] theorem coe_regMap (x) : (regMap f hf x).1 = map f hf x := rfl
theorem continuous_regMap : Continuous (regMap f hf) := ((continuous_map f hf).comp continuous_subtype_val).subtype_mk _

end Circ
end ArtinSoluble.L.Blk.BlockVolumeForm
