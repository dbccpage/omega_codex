import Gln.GaussianModel.MaassForms.AdicConstants.Calculus
import Gln.GaussianModel.Foundations.Motives.NumberFields.Defs
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.NumberTheory.Padics.Complex

noncomputable section
namespace Grand.Residue.Port
open GaussianFoundations Maass Filter Topology Module
open GaussianFoundations.Motives (Qbar)
open scoped NNReal Kronecker IntermediateField

class OnePrime where
  ℓ : ℕ
  [prime : Fact ℓ.Prime]

export OnePrime (ℓ)
attribute [instance] OnePrime.prime

section
variable [OnePrime]

abbrev PadicAlgebraicClosure₂ := PadicAlgCl ℓ

structure Coef where
  field : IntermediateField ℚ_[ℓ] PadicAlgebraicClosure₂
  [finite : FiniteDimensional ℚ_[ℓ] field]

attribute [instance] Coef.finite

theorem one_lt_ell : (1 : ℝ≥0) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
theorem ell_pos : (0 : ℝ≥0) < ℓ := one_pos.trans one_lt_ell
@[simp] theorem nnnorm_ell : ‖(ℓ : PadicAlgebraicClosure₂)‖₊ = (ℓ : ℝ≥0)⁻¹ := (PadicAlgCl.valuation_p ℓ).trans (one_div _)
@[simp] theorem norm_ell : ‖(ℓ : PadicAlgebraicClosure₂)‖ = (ℓ : ℝ)⁻¹ := by rw [← coe_nnnorm, nnnorm_ell]; simp

namespace Coef

instance : SetLike Coef PadicAlgebraicClosure₂ where
  coe 𝕜 := 𝕜.field
  coe_injective := by rintro ⟨a⟩ ⟨b⟩ h; congr; exact SetLike.coe_injective h

instance : PartialOrder Coef := .ofSetLike Coef PadicAlgebraicClosure₂

instance : SubfieldClass Coef PadicAlgebraicClosure₂ where
  mul_mem {𝕜} := 𝕜.field.mul_mem
  one_mem 𝕜 := 𝕜.field.one_mem
  add_mem {𝕜} := 𝕜.field.add_mem
  zero_mem 𝕜 := 𝕜.field.zero_mem
  neg_mem {𝕜} := 𝕜.field.neg_mem
  inv_mem {𝕜} := 𝕜.field.inv_mem

instance : SemilatticeSup Coef where
  sup a b := ⟨a.field ⊔ b.field⟩
  le_sup_left a b := le_sup_left (a := a.field)
  le_sup_right a b := le_sup_right (a := a.field)
  sup_le a b c := sup_le (a := a.field) (b := b.field) (c := c.field)

instance : OrderBot Coef where
  bot := ⟨⊥⟩
  bot_le a := bot_le (a := a.field)

variable {𝕜 : Coef} {c : PadicAlgebraicClosure₂}

@[simp] theorem mem_field : c ∈ 𝕜.field ↔ c ∈ 𝕜 := .rfl
@[simp] theorem algebraMap_mem (𝕜 : Coef) (a : ℚ_[ℓ]) : algebraMap ℚ_[ℓ] PadicAlgebraicClosure₂ a ∈ 𝕜 := 𝕜.field.algebraMap_mem a

theorem exists_subset {s : Set PadicAlgebraicClosure₂} (h : s.Finite) : ∃ 𝕜 : Coef, s ⊆ 𝕜 :=
  have := h.to_subtype
  ⟨@mk _ (.adjoin _ s) (IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x),
    IntermediateField.subset_adjoin _ s⟩

theorem eventually_mem (c : PadicAlgebraicClosure₂) : ∀ᶠ 𝕜 : Coef in Filter.atTop, c ∈ 𝕜 :=
  let ⟨𝕜, h⟩ := exists_subset (Set.finite_singleton c)
  (Filter.eventually_ge_atTop 𝕜).mono fun _ l => l (h rfl)

def int (𝕜 : Coef) : Subring PadicAlgebraicClosure₂ where
  carrier := {c | c ∈ 𝕜 ∧ ‖c‖₊ ≤ 1}
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [nnnorm_mul]; exact mul_le_one' a.2 b.2⟩
  one_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le a.2 b.2)⟩
  zero_mem' := by simp
  neg_mem' := by simp

theorem mem_int : c ∈ 𝕜.int ↔ c ∈ 𝕜 ∧ ‖c‖₊ ≤ 1 := .rfl

end Coef
variable {σ : Scale} {ι κ ι' κ' : σ → Type}

structure Finitary (a : ∀ i, Matrix (ι i) (κ i) PadicAlgebraicClosure₂) : Prop where
  bounded : Adic.Bounded a
  coef : ∃ 𝕜 : Coef, ∀ᶠ i in σ.𝒰, ∀ u v, a i u v ∈ 𝕜

class AdicAction (σ : outParam Scale) (K : Lin) [Sited K] where
  matrices : Matrices σ PadicAlgebraicClosure₂ Finitary K
  act_null {ι : σ → Type} (R : Chart ι) {a : ∀ i, Matrix (ι i) (ι i) PadicAlgebraicClosure₂} :
    Finitary a → (Adic.Null fun i (p : ι i × ι i) => a i p.1 p.2) → matrices.act (R.kernel a) = 0

open Classical in
def ordMap (K : Lin) [Sited K] [AdicAction σ K] (R : Chart ι) (a : ∀ i, Matrix (ι i) (ι i) PadicAlgebraicClosure₂) : K.Map Unit Unit :=
  if Finitary a then AdicAction.matrices.act (R.kernel a) else 0

theorem Finitary.of_bounded {𝕜 : Coef} {a : ∀ i, Matrix (ι i) (κ i) 𝕜.field} (h : Adic.Bounded a) :
    Finitary fun i => (a i).map (algebraMap 𝕜.field PadicAlgebraicClosure₂) := ⟨h, 𝕜, .of_forall fun i u v => (a i u v).2⟩

def adic (K : Lin) [Sited K] [AdicAction σ K] (𝕜 : Coef) : Adic σ 𝕜.field K :=
  have e {ι : σ → Type} (R : Chart ι) (a : ∀ i, Matrix (ι i) (ι i) 𝕜.field) :=
    (R.kernel_map a (fun _ => algebraMap 𝕜.field PadicAlgebraicClosure₂) fun _ => map_zero _).symm
  let 𝓜 := AdicAction.matrices (K := K)
  { act k := 𝓜.act fun i x y => algebraMap 𝕜.field PadicAlgebraicClosure₂ (k i x y)
    act_unit := by rw [e, ← 𝓜.act_unit]; congr 2
    act_congr R a b h k c := by rw [e, e]; exact 𝓜.act_congr R (.of_bounded h) (.of_bounded k) (c.mono fun _ h => by rw [h])
    act_add R a b h k := by rw [e, e, e, ← 𝓜.act_add R (.of_bounded h) (.of_bounded k)]; rfl
    act_mul R a b h k := by rw [e, e, e, ← 𝓜.act_mul R (.of_bounded h) (.of_bounded k)]; simp only [Matrix.map_mul]
    act_tens R R' d a b h k := by rw [e, e, e, ← 𝓜.act_tens R R' d (.of_bounded h) (.of_bounded k)]; rfl
    perm_act R g a h := by rw [e, e]; exact 𝓜.perm_act R g (.of_bounded h)
    act_null R a h := by
      rw [e]; exact AdicAction.act_null R (.of_bounded (Adic.bounded_iff.2 h.moderate)) h }

section
variable {F : Type} [NormedField F] {a b : ∀ i, Matrix (ι i) (κ i) F}
omit [OnePrime]

abbrev NullMatrix (a : ∀ i, Matrix (ι i) (κ i) F) : Prop := Adic.Null fun i (p : ι i × κ i) => a i p.1 p.2

theorem NullMatrix.zero : NullMatrix fun i => (0 : Matrix (ι i) (κ i) F) := Adic.Null.zero
theorem NullMatrix.congr (h : NullMatrix a) (e : ∀ᶠ i in σ.𝒰, a i = b i) : NullMatrix b := Adic.Null.congr h (e.mono fun _ e => by rw [e])

end

namespace Finitary
variable {a b : ∀ i, Matrix (ι i) (κ i) PadicAlgebraicClosure₂}

theorem eventually_coef (h : Finitary a) : ∀ᶠ 𝕜 : Coef in atTop, ∀ᶠ i in σ.𝒰, ∀ u v, a i u v ∈ 𝕜 :=
  let ⟨𝕜, h⟩ := h.coef
  (eventually_ge_atTop 𝕜).mono fun _ l => h.mono fun _ h u v => l (h u v)

theorem congr (h : Finitary a) (e : ∀ᶠ i in σ.𝒰, a i = b i) : Finitary b :=
  ⟨h.1.congr e, h.2.imp fun _ h => by filter_upwards [h, e] with i h e; rwa [← e]⟩

theorem of_int (𝕜 : Coef) (h : ∀ i u v, a i u v ∈ 𝕜.int) : Finitary a :=
  ⟨.of_le_one fun i u v => (h i u v).2, 𝕜, .of_forall fun i u v => (h i u v).1⟩

theorem zero : Finitary fun i => (0 : Matrix (ι i) (κ i) PadicAlgebraicClosure₂) := of_int ⊥ fun _ _ _ => zero_mem _

theorem add (h : Finitary a) (k : Finitary b) : Finitary fun i => a i + b i :=
  ⟨h.1.add k.1, (h.eventually_coef.and k.eventually_coef).exists.imp fun _ h => (h.1.and h.2).mono fun _ h u v => add_mem (h.1 u v) (h.2 u v)⟩

theorem mul [∀ i, Fintype (κ i)] {b : ∀ i, Matrix (κ i) (κ' i) PadicAlgebraicClosure₂} (h : Finitary a) (k : Finitary b) : Finitary fun i => a i * b i :=
  ⟨h.1.mul k.1, (h.eventually_coef.and k.eventually_coef).exists.imp fun _ h => (h.1.and h.2).mono fun _ h u v =>
    sum_mem fun w _ => mul_mem (h.1 u w) (h.2 w v)⟩

theorem kronecker {b : ∀ i, Matrix (ι' i) (κ' i) PadicAlgebraicClosure₂} (h : Finitary a) (k : Finitary b) : Finitary fun i => a i ⊗ₖ b i :=
  ⟨h.1.kronecker k.1, (h.eventually_coef.and k.eventually_coef).exists.imp fun _ h => (h.1.and h.2).mono fun _ h _ _ => mul_mem (h.1 ..) (h.2 ..)⟩

end Finitary
end

open Polynomial

theorem exists_field {J : Type} [Finite J] (c : J → Qbar) : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (j : F →+* Qbar) (x : J → F), ∀ t, j (x t) = c t :=
  let F := IntermediateField.adjoin ℚ (Set.range c)
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  ⟨F, inferInstance, {}, algebraMap F Qbar, fun t => ⟨c t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩, fun _ => rfl⟩

variable [OnePrime] (num : Qbar →+* PadicAlgebraicClosure₂)

theorem denseRange_num : DenseRange num := fun x => Metric.mem_closure_iff.2 fun δ p => by
  have i : IsIntegral ℚ_[ℓ] x := Algebra.IsIntegral.isIntegral x
  set n := (minpoly ℚ_[ℓ] x).natDegree
  have z : 0 < n := minpoly.natDegree_pos i
  have c : Continuous fun ε : ℝ => ((n + 1) * ε) ^ (n : ℝ)⁻¹ * max ‖x‖ 1 := by fun_prop (disch := positivity)
  obtain ⟨ε, q, l⟩ := ((c.tendsto 0).eventually_lt_const (u := δ) (by simpa [z.ne'])).exists_gt
  obtain ⟨g, m, d, k⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (K := ℚ) (Padic.denseRange_ratCast ℓ) (minpoly.monic i) q
  obtain ⟨y, r, near⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt q (minpoly.aeval ℚ_[ℓ] x) (minpoly.monic i) (m.map _) (by simp [d]) k (IsAlgClosed.splits _)
  rw [aroots_map, aroots_def, Subsingleton.elim (algebraMap ℚ PadicAlgebraicClosure₂) (num.comp (algebraMap ℚ _)), ← Polynomial.map_map, (IsAlgClosed.splits _).roots_map] at r
  exact ⟨y, (Multiset.mem_map.1 r).imp fun _ => And.right, (dist_eq_norm ..).trans_lt (near.trans l)⟩

theorem span_num : Submodule.span ℚ_[ℓ] (Set.range num) = ⊤ := eq_top_iff.2 fun x _ => by
  have i (x : PadicAlgebraicClosure₂) : IsIntegral ℚ_[ℓ] x := Algebra.IsIntegral.isIntegral x
  have : ∀ᶠ y in 𝓝 x, ∀ x' ∈ (minpoly ℚ_[ℓ] x).rootSet PadicAlgebraicClosure₂, x ≠ x' → ‖x - y‖ < ‖x - x'‖ := (rootSet_finite ..).eventually_all.2 fun x' _ =>
    eventually_imp_distrib_left.2 fun n => ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa [sub_eq_zero])
  obtain ⟨c, h⟩ := (denseRange_num num).mem_nhds this
  have : x ∈ ℚ_[ℓ]⟮num c⟯.toSubalgebra := IsKrasner.krasner (minpoly.irreducible (i x)).separable (IsAlgClosed.splits _) (i _)
    fun x' k => h x' ((isConjRoot_iff_mem_minpoly_rootSet (i x)).1 k)
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (i _).isAlgebraic, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at this
  exact Submodule.span_mono ((Submonoid.closure_le (S := MonoidHom.mrange num)).2 (by simp)) this

theorem exists_basis : ∃ (J : Type) (b : Basis J ℚ_[ℓ] PadicAlgebraicClosure₂) (c : J → Qbar), ∀ t, num (c t) = b t := by
  choose c e using fun t => Basis.ofSpan_subset (span_num num).ge ⟨t, rfl⟩
  exact ⟨_, _, c, e⟩

theorem exists_embedding {Z : Type} [Field Z] [Algebra ℚ_[ℓ] Z] (s : Qbar →+* Z) : ∃ (e : PadicAlgebraicClosure₂ →ₐ[ℚ_[ℓ]] Z) (num : Qbar →+* PadicAlgebraicClosure₂), ∀ c, e (num c) = s c := by
  have := charZero_of_injective_ringHom s.injective
  let A := algebraicClosure ℚ_[ℓ] Z
  let s' : Qbar →+* A := s.codRestrict A fun c =>
    mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral (R := ℚ) c).map s.toRatAlgHom).tower_top
  have ψ : A →ₐ[ℚ_[ℓ]] PadicAlgebraicClosure₂ := IsAlgClosed.lift
  let e := AlgEquiv.ofBijective ψ ⟨ψ.injective, ψ.toLinearMap.range_eq_top.1 <| top_unique <| (span_num (ψ.toRingHom.comp s')).ge.trans <|
    Submodule.span_le.2 (Set.range_comp_subset_range s' ψ)⟩
  exact ⟨A.val.comp e.symm, ψ.toRingHom.comp s', fun c => congrArg A.val (e.symm_apply_apply (s' c))⟩

variable {σ : Scale} {ι κ : σ → Type} {a : ∀ i, Matrix (ι i) (κ i) PadicAlgebraicClosure₂} {J : Type} (h : Finitary a)
include h

theorem norm_coord_le (φ : PadicAlgebraicClosure₂ →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) {ε : ℝ} (p : 0 < ε) : ∀ᶠ i in σ.𝒰, ∀ u v, ‖φ (a i u v)‖ ≤ Real.exp (ε * σ.N i) * ‖a i u v‖ := by
  obtain ⟨𝕜, m⟩ := h.coef
  have : FiniteDimensional ℚ_[ℓ] 𝕜.field.toSubmodule := 𝕜.finite
  let ψ := (φ.domRestrict 𝕜.field.toSubmodule).toContinuousLinearMap
  filter_upwards [m, (Scale.Poly.const ⌈‖ψ‖⌉₊).le_exp p] with i m l u v using ψ.le_of_opNorm_le ((Nat.le_ceil _).trans l) ⟨_, m u v⟩

theorem bounded_coord (φ : PadicAlgebraicClosure₂ →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) : Adic.Bounded fun i => (a i).map φ :=
  Adic.bounded_iff.2 ((Adic.bounded_iff.1 h.bounded).mono 1 ((norm_coord_le h φ one_pos).mono fun _ l _ _ k p => (l ..).trans (by grw [k p])))

theorem null_coord (φ : PadicAlgebraicClosure₂ →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (n : NullMatrix a) : NullMatrix fun i => (a i).map φ :=
  n.mono 1 ((norm_coord_le h φ one_pos).mono fun _ l _ _ k p => (l ..).trans (by grw [k p]))

theorem exists_support (b : Basis J ℚ_[ℓ] PadicAlgebraicClosure₂) : ∃ s : Finset J, ∀ᶠ i in σ.𝒰, ∀ u v, (b.repr (a i u v)).support ⊆ s := by
  classical
  obtain ⟨𝕜, m⟩ := h.coef
  obtain ⟨t, e⟩ : 𝕜.field.toSubmodule.FG := Module.Finite.iff_fg.1 𝕜.finite
  refine ⟨t.biUnion fun x => (b.repr x).support, m.mono fun i m u v => Finset.coe_subset.1 (b.mem_span_image.1 ?_)⟩
  exact Submodule.span_le.2 (fun x k => b.mem_span_image.2 (t.subset_biUnion_of_mem (fun x => (b.repr x).support) k)) (e.ge (m u v))

theorem exists_sum (b : Basis J ℚ_[ℓ] PadicAlgebraicClosure₂) : ∃ s : Finset J, ∀ᶠ i in σ.𝒰, a i = ∑ j ∈ s, b j • ((a i).map (b.coord j)).map (algebraMap ℚ_[ℓ] PadicAlgebraicClosure₂) :=
  (exists_support h b).imp fun s k => k.mono fun i k => by
    ext u v
    conv_lhs => rw [← b.linearCombination_repr (a i u v), Finsupp.linearCombination_apply_of_mem_supported _ (s := s) (k u v)]
    simp [Matrix.sum_apply, Algebra.smul_def, mul_comm]

end Grand.Residue.Port
