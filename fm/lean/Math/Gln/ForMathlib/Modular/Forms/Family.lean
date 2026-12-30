import Gln.ForMathlib.LaurentSeries.Gauss
import Gln.ForMathlib.Modular.Forms.Arithmetic
import Gln.ForMathlib.Valuation.LinearAlgebra.Noetherian
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Matrix Finset LaurentSeries
open ZMod (stdAddChar)
open scoped MatrixGroups Manifold

namespace Modular

variable {N : ℕ} [NeZero N] {f : SL(2, ZMod N) → QSeriesFunction N}

variable (N) in
noncomputable def regularFunctions : Subalgebra ℂ (SL(2, ZMod N) → QSeriesFunction N) :=
  (Algebra.adjoin ℂ (SetLike.GradeZero.submonoid (arithmeticForms N))).map <|
    AlgHom.pi fun g => Pi.evalAlgHom ℂ (fun _ => QSeriesFunction N) g.1

theorem mem_regularFunctions_iff : f ∈ regularFunctions N ↔
    ∃ (n : ℕ) (c : Fin n → ℂ) (F : Fin n → arithmeticForms N 0),
      ∀ g, ∑ i, c i • (F i).1 g.1 = f g := by
  have mem_adjoin (G) : G ∈ Algebra.adjoin ℂ (SetLike.GradeZero.submonoid (arithmeticForms N)) ↔
      ∃ (n : ℕ) (c : Fin n → ℂ) (F : Fin n → arithmeticForms N 0), ∑ i, c i • (F i).1 = G := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq]
    exact Submodule.mem_span_set'
  simp only [regularFunctions, Subalgebra.mem_map, mem_adjoin]
  simp [funext_iff (g := f)]

theorem IsArithmeticForm.mem_regularFunctions {F : MatMod N → QSeriesFunction N}
    (hF : IsArithmeticForm 0 F) : (fun g => F g.1) ∈ regularFunctions N :=
  ⟨F, Algebra.subset_adjoin hF, rfl⟩

theorem regularFunctions_le_weightZeroForms :
    regularFunctions N ≤ weightZeroForms N SL(2, ZMod N) :=
  Subalgebra.map_le.2 (Algebra.adjoin_le fun _ => IsArithmeticForm.coe_mem_weightZeroForms)

namespace regularFunctions

section

variable (hf : f ∈ regularFunctions N)
include hf

theorem apply_smul (γ : SL(2, ℤ)) (g : SL(2, ZMod N)) (τ : ℍ) : f (γ * g) (γ • τ) = f g τ :=
  mem_weightZeroForms.1 (regularFunctions_le_weightZeroForms hf) γ g τ

theorem apply_ne_zero (ne : f ≠ 0) (g : SL(2, ZMod N)) : f g ≠ 0 := by
  refine fun zero => ne (funext fun h => QSeriesFunction.ext fun τ => ?_)
  obtain ⟨γ, hγ⟩ := exists_coe_eq (g * h⁻¹)
  simp [← apply_smul hf γ h, hγ, zero]

open SpecialLinearGroup in
theorem exists_isConjugate (σ : ℂ ≃+* ℂ) : ∃ f' ∈ regularFunctions N,
    ∃ e : Equiv.Perm SL(2, ZMod N), ∀ g, (f g).IsConjugate σ (f' (e g)) := by
  obtain ⟨n, c, F, f_eq⟩ := mem_regularFunctions_iff.1 hf
  obtain ⟨S, S_eq⟩ : IsUnit !![cyclotomicExponent N σ, 0; 0, 1] := by
    simp [isUnit_iff_isUnit_det, isUnit_cyclotomicExponent]
  let e : Equiv.Perm SL(2, ZMod N) :=
    { toFun g := ⟨S.1 * g.1 * (S⁻¹).1, (det_units_conj S _).trans g.2⟩
      invFun g := ⟨(S⁻¹).1 * g.1 * S.1, (det_units_conj' S _).trans g.2⟩
      left_inv g := Subtype.ext (by simp only [mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, mul_one])
      right_inv g := Subtype.ext (by simp only [mul_assoc, Units.mul_inv, Units.mul_inv_cancel_left, mul_one]) }
  have conj (i Y) : mapRingHom (σ : ℂ →+* ℂ) ((F i).1 Y).series = ((F i).1 (S * Y)).series :=
    S_eq ▸ (F i).2.isConjugate σ Y
  let f' (g : SL(2, ZMod N)) := ∑ i, σ (c i) • (F i).1 (g.1 * S)
  have regular : f' ∈ regularFunctions N :=
    mem_regularFunctions_iff.2 ⟨n, _, fun i => ⟨_, (F i).2.comp_mul_right S⟩, fun _ => rfl⟩
  refine ⟨f', regular, e, fun g => ?_⟩
  have sheet : (e g).1 * S = S * g.1 := S.inv_mul_cancel_right _
  calc mapRingHom (σ : ℂ →+* ℂ) (f g).series
    _ = mapRingHom (σ : ℂ →+* ℂ) (∑ i, c i • (F i).1 g.1).series := by rw [f_eq]
    _ = (∑ i, σ (c i) • (F i).1 (S * g.1)).series := by
      simp [conj, smul_eq_algebraMap_mul, mapRingHom_algebraMap]
    _ = (f' (e g)).series := by rw [← sheet]

end

@[simps] def translate (f : regularFunctions N) (h : SL(2, ZMod N)) : regularFunctions N where
  val g := f.1 (g * h)
  property := by
    obtain ⟨n, c, F, f_eq⟩ := mem_regularFunctions_iff.1 f.2
    exact mem_regularFunctions_iff.2
      ⟨n, c, fun i => ⟨_, (F i).2.comp_mul_right h⟩, fun g => f_eq (g * h)⟩

variable (O : ValuationSubring ℂ) (g : SL(2, ZMod N)) (f : regularFunctions N)

theorem exists_isGreatest_valuation_coeff :
    ∃ a, IsGreatest (.range fun n => O.valuation ((f.1 g).series.coeff n)) a := by
  obtain ⟨_, c, F, f_eq⟩ := mem_regularFunctions_iff.1 f.2
  let M := .span ℤ (.range c) * (Algebra.adjoin ℤ {stdAddChar (1 : ZMod N)}).toSubmodule
  have fg : M.FG := (Submodule.fg_span (Set.finite_range c)).mul
    ((isPrimitiveRoot_stdAddChar N).isIntegral (NeZero.pos N)).fg_adjoin_singleton
  have mem (n) : (f.1 g).series.coeff n ∈ M := by
    simp only [← f_eq, map_sum, QSeriesFunction.series_smul, HahnSeries.coeff_sum]
    exact sum_mem fun i _ => Submodule.mul_mem_mul (Submodule.subset_span ⟨i, rfl⟩)
      (by simpa [Algebra.adjoin_int] using! (F i).2.mem_coeffSubring g n)
  obtain ⟨n, largest⟩ := O.exists_forall_valuation_le (intCast_mem O) fg mem
  exact ⟨_, ⟨n, rfl⟩, Set.forall_mem_range.2 largest⟩

noncomputable def gaussNorm : Valuation (regularFunctions N) O.ValueGroup :=
  have largest (f) := (exists_isGreatest_valuation_coeff O g f).choose_spec
  { toFun f := (exists_isGreatest_valuation_coeff O g f).choose
    map_zero' := (largest 0).unique (by simp)
    map_one' := (largest 1).unique (isGreatest_valuation_coeff_iff.2 ⟨1, 1, by simp⟩)
    map_mul' f h := (largest (f * h)).unique <| by
      simpa using isGreatest_valuation_coeff_mul (largest f) (largest h)
    map_add_le_max' f h := by
      obtain ⟨n, eq⟩ := (largest (f + h)).1
      exact eq.ge.trans <| (O.valuation.map_add ..).trans <|
        max_le_max ((largest f).2 ⟨n, rfl⟩) ((largest h).2 ⟨n, rfl⟩) }

theorem isGreatest_gaussNorm :
    IsGreatest (.range fun n => O.valuation ((f.1 g).series.coeff n)) (gaussNorm O g f) :=
  Exists.choose_spec _

theorem valuation_coeff_le_gaussNorm (n : ℤ) :
    O.valuation ((f.1 g).series.coeff n) ≤ gaussNorm O g f :=
  (isGreatest_gaussNorm O g f).2 ⟨n, rfl⟩

@[simp] theorem gaussNorm_translate (h : SL(2, ZMod N)) :
    gaussNorm O g (translate f h) = gaussNorm O (g * h) f := rfl

variable {O g f} {γ : O.ValueGroup}

theorem gaussNorm_le_iff : gaussNorm O g f ≤ γ ↔ ∀ n, O.valuation ((f.1 g).series.coeff n) ≤ γ :=
  (isLUB_le_iff (isGreatest_gaussNorm O g f).isLUB).trans Set.forall_mem_range

theorem gaussNorm_le_of_forall_cusp
    (bound : ∀ g, PoleOrderLE (-1) (f.1 g).series ∨ gaussNorm O g f ≤ γ) : gaussNorm O g f ≤ γ := by
  obtain ⟨g₀, largest⟩ := Finite.exists_max fun g => gaussNorm O g f
  set M := gaussNorm O g₀ f
  refine (largest g).trans (not_lt.1 fun γ_lt => ?_)
  have M_pos : 0 < M := zero_le.trans_lt γ_lt
  let χ (l) := ∑ t ∈ powersetCard l univ, ∏ g ∈ t, translate f g
  obtain ⟨l, hl, large⟩ : ∃ l ∈ Icc 1 _, M ^ l ≤ gaussNorm O 1 (χ l) := by
    simpa only [esymm_map_val, gaussNorm_translate, one_mul] using
      (gaussNorm O 1).exists_pow_le_map_esymm (Multiset.mem_map_of_mem (translate f) (mem_univ g₀))
  have small (n) (hn : n ≤ 0) (t) (ht : t ∈ powersetCard l univ) :
      O.valuation ((∏ g ∈ t, (f.1 g).series).coeff n) < M ^ l := by
    obtain ⟨-, rfl⟩ := mem_powersetCard.1 ht
    by_cases! vanishes : ∀ d ∈ t, PoleOrderLE (-1) (f.1 d).series
    · rw [PoleOrderLE.prod vanishes n (by simp; grind), map_zero]
      exact pow_pos M_pos _
    obtain ⟨d, hd, pole⟩ := vanishes
    calc _ ≤ ∏ g ∈ t, gaussNorm O g f := by
          simpa using valuation_coeff_le_gaussNorm O 1 (∏ g ∈ t, translate f g) n
      _ ≤ γ * M ^ #(t.erase d) := by
          grw [← mul_prod_erase t _ hd, (bound d).resolve_left pole,
            prod_le_pow_card _ _ M fun g _ => largest g]
      _ < M ^ #t := by
          rw [← card_erase_add_one hd, pow_succ']
          exact mul_lt_mul_of_pos_right γ_lt (pow_pos M_pos _)
  have lt : ∀ n, (∑ t ∈ powersetCard l univ, ∏ g ∈ t, f.1 g).series.coeff n ∈
      O.valuation.ltAddSubgroup (.mk0 _ (pow_pos M_pos l).ne') := by
    refine coeff_mem_of_forall_nonpos
      (sum_prod_apply_smul (regularFunctions_le_weightZeroForms f.2) l) fun n hn => ?_
    simp only [map_sum, map_prod, HahnSeries.coeff_sum]
    exact sum_mem (small n hn)
  obtain ⟨n, norm_eq⟩ := (isGreatest_gaussNorm O 1 (χ l)).1
  exact (large.trans norm_eq.ge).not_gt (by simpa [χ] using lt n)

end regularFunctions

open regularFunctions

variable (N) in
noncomputable def riemannRochSpace (A : SL(2, ZMod N) → ℤ) :
    Submodule ℂ (SL(2, ZMod N) → QSeriesFunction N) where
  carrier := {f ∈ regularFunctions N | ∀ g, PoleOrderLE (A g) (f g).series}
  add_mem' hf hf' := ⟨add_mem hf.1 hf'.1, fun g => (hf.2 g).add (hf'.2 g)⟩
  zero_mem' := ⟨zero_mem _, fun _ => .zero _⟩
  smul_mem' c _ hf := ⟨Subalgebra.smul_mem _ hf.1 c, fun g => by simpa using (hf.2 g).smul c⟩

instance (A : SL(2, ZMod N) → ℤ) : Module.Finite ℂ (riemannRochSpace N A) := by
  let truncate : riemannRochSpace N A →ₗ[ℂ] (Σ g, Icc (-A g) 0) → ℂ :=
    { toFun f t := (f.1 t.1).series.coeff t.2, map_add' _ _ := rfl, map_smul' := by simp [funext_iff] }
  refine .of_injective truncate ((injective_iff_map_eq_zero _).2 fun ⟨f, mem, pole_le⟩ zero => ?_)
  have vanishes (g) : PoleOrderLE (-1) (f g).series := fun n hn => by
    obtain below | le := lt_or_ge n (-A g)
    · exact pole_le g n below
    · exact congrFun zero ⟨g, n, mem_Icc.2 ⟨le, by omega⟩⟩
  have norm_le (g) : gaussNorm ⊤ g ⟨f, mem⟩ ≤ 0 :=
    gaussNorm_le_of_forall_cusp fun g => .inl (vanishes g)
  refine Subtype.ext (funext fun g => QSeriesFunction.series_injective ?_)
  ext n
  simpa using gaussNorm_le_iff.1 (norm_le g) n

end Modular
