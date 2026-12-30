import Gln.GaussianModel.Arakelov.Transfer.Branches

noncomputable section
namespace Arakelov.Transfer
open Polynomial Filter
open Function (Injective)
open Fintype (card)
open scoped nonZeroDivisors
variable {k σ ν R A : Type} [Field k] [Fintype σ] [DecidableEq σ] [Fintype ν] [CommRing R] [CommRing A]

section
variable [Algebra R A] [IsDomain R]

theorem exists_conductor [Module.Finite R A] (S : Subalgebra R A) (h : ∀ a, ∃ r : R⁰, r • a ∈ S) : ∃ r : R, r ≠ 0 ∧ ∀ a, r • a ∈ S := by
  obtain ⟨r, m, n⟩ := Submodule.annihilator_top_inter_nonZeroDivisors (R := R) (M := A ⧸ S.toSubmodule) <|
    (Submodule.Quotient.mk_surjective _).forall.2 fun a => (h a).imp fun _ => (Submodule.Quotient.mk_eq_zero S.toSubmodule).2
  exact ⟨r, nonZeroDivisors.ne_zero n, fun a => (Submodule.Quotient.mk_eq_zero S.toSubmodule).1 (Submodule.mem_annihilator.1 m (Submodule.Quotient.mk a) trivial)⟩

attribute [local instance] FractionRing.liftAlgebra in
variable (R A) in
theorem exists_primitive [CharZero R] [IsDomain A] [Module.Finite R A] [FaithfulSMul R A] : ∃ (y : A) (r : R), r ≠ 0 ∧ ∀ a, r • a ∈ Algebra.adjoin R {y} := by
  obtain ⟨x, h⟩ := Field.exists_primitive_element (FractionRing R) (FractionRing A)
  obtain ⟨⟨y, _, r, m, rfl⟩, e⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid A R⁰) x
  have top : ⊤ ≤ Algebra.adjoin (FractionRing R) {algebraMap A (FractionRing A) y} := by
    rw [← Algebra.adjoin_eq_top_of_primitive_element (.of_finite _ x) h, Algebra.adjoin_le_iff, Set.singleton_subset_iff, ← e]
    convert Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton (FractionRing R) (x * algebraMap A _ (algebraMap R A r))) (algebraMap R (FractionRing R) r)⁻¹ using 1
    simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, mul_comm x, nonZeroDivisors.ne_zero m]
  refine ⟨y, exists_conductor _ fun a => (multiple_mem_adjoin_of_mem_localization_adjoin R⁰ _ _ (algebraMap A _ a) (top trivial)).imp fun r m => ?_⟩
  obtain ⟨b, m, e⟩ := (AlgHom.map_adjoin_singleton (IsScalarTower.toAlgHom R A (FractionRing A)) y).ge m
  rwa [← IsFractionRing.injective A (FractionRing A) (e.trans (map_smul (IsScalarTower.toAlgHom R A _) r.1 a).symm : _ = algebraMap A _ (r • a))]

theorem exists_dvd [IsDomain A] [Module.Finite R A] {a : A} (h : a ≠ 0) : ∃ r : R, r ≠ 0 ∧ a ∣ algebraMap R A r :=
  (Algebra.IsAlgebraic.isAlgebraic a).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero h)

variable {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, CommRing (B i)] [∀ i, IsDomain (B i)] [∀ i, Algebra R (B i)] [∀ i, Module.Finite R (B i)]

variable (R) in
theorem exists_dvd_pi {a : ∀ i, B i} (h : ∀ i, a i ≠ 0) : ∃ r : R, r ≠ 0 ∧ a ∣ algebraMap R _ r := by
  choose r n d using fun i => exists_dvd (R := R) (h i)
  exact ⟨∏ i, r i, by simpa [Finset.prod_eq_zero_iff], pi_dvd_iff.2 fun i => (d i).trans (map_dvd _ (Finset.dvd_prod_of_mem r (by simp)))⟩

variable (R B) in
theorem exists_equation [CharZero R] [IsIntegrallyClosed R] [∀ i, FaithfulSMul R (B i)] : ∃ (y : ∀ i, B i) (P : R[X]), P.Monic ∧ (∀ F, aeval y F = 0 ↔ P ∣ F) ∧
    (∀ i, aeval y P.derivative i ≠ 0) ∧ ∃ r : R, r ≠ 0 ∧ ∀ a, r • a ∈ (aeval (R := R) y).range := by
  classical
  have char (i) : CharZero (B i) := Algebra.charZero_of_charZero R _
  choose x r ne gen using fun i => exists_primitive R (B i)
  have int {i} (b : B i) : IsIntegral R b := .of_finite ..
  obtain ⟨n, inj⟩ := exists_injective_nat ι
  obtain ⟨t, ht⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun ne : i ≠ j =>
    (Injective.tendsto_cofinite (f := fun t : ℕ => x i + t * (n i - n j)) fun a b => by simp [sub_eq_zero, inj.ne ne]).eventually
      (eventually_cofinite_not_isRoot ((minpoly.monic (int (x j))).map (algebraMap R (B i))).ne_zero)).exists
  let y (i) := x i + t * n i
  let P (i) := minpoly R (y i)
  have apart {i j} (ne : i ≠ j) : aeval (y i) (P j) ≠ 0 := fun z => ht i j ne <| by
    have := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd (int (y j)) (p := (minpoly R (x j)).comp (X - C (t * n j : R))) (by simp [aeval_comp, y])) z
    rw [aeval_comp, map_sub, aeval_X, aeval_C] at this
    simpa [y, mul_sub, add_sub_assoc] using this
  have rest (s : Finset ι) {i} (m : i ∉ s) : aeval (y i) (∏ j ∈ s, P j) ≠ 0 := by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j e => apart (by rintro rfl; exact m e)
  have comp (F : R[X]) (i) : aeval y F i = aeval (y i) F := (aeval_algHom_apply (Pi.evalAlgHom R B i) y F).symm
  have zero (s : Finset ι) {i} (m : i ∈ s) : aeval (y i) (∏ j ∈ s, P j) = 0 := (map_prod ..).trans (Finset.prod_eq_zero m (minpoly.aeval ..))
  refine ⟨y, ∏ i, P i, monic_prod_of_monic _ _ fun _ _ => minpoly.monic (int _), fun F => ⟨fun z => ?_, (aeval_eq_zero_of_dvd_aeval_eq_zero · (funext fun i => (comp ..).trans (zero _ (by simp))))⟩,
    fun i => ?_, exists_conductor _ fun a => ?_⟩
  · induction (Finset.univ : Finset ι) using Finset.induction with
    | empty => simp
    | insert i s m ih =>
      obtain ⟨G, rfl⟩ := ih
      rw [Finset.prod_insert m, mul_comm]
      exact mul_dvd_mul_left _ (minpoly.isIntegrallyClosed_dvd (int _) ((mul_eq_zero_iff_left (rest s m)).1 (by rw [← map_mul, ← comp, z]; rfl)))
  · rw [comp, Fintype.prod_eq_mul_prod_compl i, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    refine mul_ne_zero (fun z => (minpoly.natDegree_pos (int (y i))).ne' ?_) (rest _ (by simp))
    simpa [P] using minpoly.isIntegrallyClosed_dvd (int _) z
  induction a using Pi.single_induction with
  | zero => exact ⟨1, by simp⟩
  | add a b h k =>
    obtain ⟨⟨r, h⟩, s, k⟩ := And.intro h k
    exact ⟨s * r, by convert add_mem (Subalgebra.smul_mem _ h s.1) (Subalgebra.smul_mem _ k r.1) using 1; simp only [Submonoid.smul_def, Submonoid.coe_mul]; module⟩
  | single i b =>
    obtain ⟨s, n', c, e⟩ := exists_dvd (R := R) (rest {i}ᶜ (i := i) (by simp))
    obtain ⟨F, (h : aeval _ F = _)⟩ := Algebra.adjoin_singleton_eq_range_aeval R (x i) ▸ gen i (c * b)
    refine ⟨⟨r i * s, by simp [*]⟩, (∏ j ∈ {i}ᶜ, P j) * F.comp (X - C (t * n i : R)), funext fun j => (comp ..).trans ?_⟩
    obtain rfl | ne := eq_or_ne j i
    · rw [map_mul, aeval_comp, show aeval (y j) (X - C (t * n j : R)) = x j by simp [y], h]
      simp only [Submonoid.smul_def, Pi.smul_apply, Pi.single_eq_same]; simp only [Algebra.smul_def, map_mul, e]; ring
    · rw [map_mul, zero _ (by simpa)]; simp [ne]
end

theorem mem_span_X {f : MvPowerSeries σ R} (h : f.constantCoeff = 0) : f ∈ Ideal.span (.range MvPowerSeries.X) := by
  suffices ∀ (s : Finset σ) (f : MvPowerSeries σ R), (∀ m : σ →₀ ℕ, (∀ j ∈ s, m j = 0) → f.coeff m = 0) → f ∈ Ideal.span (.range MvPowerSeries.X) from
    this .univ f fun m e => by rwa [show m = 0 from Finsupp.ext (by simpa using e)]
  intro s
  induction s using Finset.induction with
  | empty => exact fun f h => (MvPowerSeries.ext fun m => h m (by simp) : f = 0) ▸ zero_mem _
  | insert j s _ ih =>
    intro f h
    obtain ⟨g, e⟩ : ∃ g : MvPowerSeries σ R, ∀ m, g.coeff m = if m j = 0 then f.coeff m else 0 := ⟨fun m => if m j = 0 then f.coeff m else 0, fun _ => rfl⟩
    exact sub_add_cancel f g ▸ add_mem (Ideal.mem_of_dvd _ (MvPowerSeries.X_dvd_iff.2 (by simp +contextual [e])) (Ideal.subset_span ⟨j, rfl⟩))
      (ih g fun m k => (e m).trans (ite_eq_right_iff.2 fun z => h m (by simpa [z])))

theorem Fibre.frame_deep (Φ : Fibre k σ ν) {n p} (h : Φ.frame p ∈ deep _ σ n) (j) : plain (ν := ν) (p j) ∈ deep _ σ n := by
  classical
  have := Φ.eq_zero_of_dvd (n := 1) (F := ofFn _ fun j => cut k n (plain (p j))) (mem_polyDegreeLTCoeffIn.2 ⟨by simp +contextual, fun i => by
    obtain l | l := lt_or_ge i (card ν) <;> simp [l, -LinearMap.mem_range]; exact ⟨_, rfl⟩⟩)
    (by simpa [dvd_iff_isRoot, ofFn_eq_sum_monomial, eval_finsetSum, frame_apply] using (cut_eq_zero (k := k)).2 h)
  exact (cut_eq_zero (k := k)).1 (by simpa using congr(($this).coeff j))

theorem Fibre.frame_injective (Φ : Fibre k σ ν) : Injective Φ.frame := (injective_iff_map_eq_zero _).2 fun p h => funext fun j => MvPolynomial.ext _ _ fun m => by
  obtain ⟨v⟩ := Fintype.card_pos_iff.1 j.pos
  simpa using congr($(Φ.frame_deep (n := m.degree + 1) (h ▸ zero_mem _) j m fun i => Nat.lt_succ_of_le (m.le_degree i)) v)

variable (k σ A) in
structure Chart [Algebra k A] where
  {ν : Type}
  [fintype : Fintype ν]
  [dec : DecidableEq ν]
  fibre : Fibre k σ ν
  map : A →ₐ[k] Germ k σ ν
  injective : Injective map
  le : ∃ h ∈ fibre.order, IsUnit h ∧ ∀ a, h * map a ∈ fibre.order
  ge : ∃ c, IsUnit (map c) ∧ ∀ f ∈ fibre.order, map c * f ∈ map.range

attribute [instance] Chart.fintype Chart.dec

variable [IsAlgClosed k] [CharZero k] [Algebra k A]

theorem exists_fibre [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A] [Module.IsTorsionFree (MvPolynomial σ k) A] {y : A} {P : (MvPolynomial σ k)[X]}
    {r : MvPolynomial σ k} (monic : P.Monic) (ker : ∀ F, aeval y F = 0 ↔ P ∣ F) (ne : r ≠ 0) (sep : ∃ G, P ∣ P.derivative * G - C r)
    (gen : ∀ a, r • a ∈ (aeval (R := MvPolynomial σ k) y).range) : ∃ c : Chart k σ A, IsUnit (c.map (algebraMap _ A r)) ∧ c.fibre.order ≤ c.map.range := by
  classical
  obtain ⟨β, hβ⟩ : ∃ β, r.eval β ≠ 0 := by contrapose! ne; exact MvPolynomial.funext (by simpa)
  let Q := P.map (MvPolynomial.eval β)
  have simple : Q.Separable := by
    obtain ⟨G, H, e⟩ := sep
    refine ⟨-H.map (MvPolynomial.eval β) * C (r.eval β)⁻¹, G.map (MvPolynomial.eval β) * C (r.eval β)⁻¹, ?_⟩
    have a := congr(($e).map (MvPolynomial.eval β)); have b := congr(C $(mul_inv_cancel₀ hβ))
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_C, C_mul, C_1, Q, derivative_map] at a b ⊢
    linear_combination C (r.eval β)⁻¹ * a + b
  obtain ⟨ν, _, x, size, inj, root⟩ : ∃ (ν : Type) (_ : Fintype ν) (x : ν → k), card ν = P.natDegree ∧ Injective x ∧ ∀ v, Q.eval (x v) = 0 :=
    ⟨Q.rootSet k, _, _, (card_rootSet_eq_natDegree simple (IsAlgClosed.splits _)).trans (monic.natDegree_map _), Subtype.val_injective, fun v => aeval_eq_zero_of_mem_rootSet v.2⟩
  let s (β : σ → k) := MvPolynomial.aeval (R := k) fun j => MvPolynomial.X j + .C (β j)
  have inv (β f) : s β (s (-β) f) = f := congr($(show (s β).comp (s (-β)) = .id .. by ext1; simp [s]) f)
  let θ : MvPolynomial σ k →+* Germ k σ ν := (plain.comp (s β)).toRingHom
  have const (F : (MvPolynomial σ k)[X]) (v) : ((F.map θ).eval (.C x)).constantCoeff v = (F.map (MvPolynomial.eval β)).eval (x v) := by
    rw [eval_map, eval_map]
    refine (hom_eval₂ F θ ((Pi.evalRingHom (fun _ => k) v).comp MvPowerSeries.constantCoeff) _).trans ?_
    congr 1; ext <;> simp [θ, s, MvPowerSeries.algebraMap_apply]
  obtain ⟨z, hz, near⟩ := HenselianRing.is_henselian (I := .span (.range MvPowerSeries.X)) _ (monic.map θ) (.C x) (mem_span_X (funext fun v => (const ..).trans (root v)))
    (.map _ (MvPowerSeries.isUnit_iff_constantCoeff.2 (Pi.isUnit_iff.2 fun v => by
      rw [derivative_map, const, ← derivative_map]; exact (simple.aeval_derivative_ne_zero (root v)).isUnit)))
  replace near : z.constantCoeff = x := by simpa [sub_eq_zero] using (Ideal.span_le (I := RingHom.ker MvPowerSeries.constantCoeff)).2 (by simp [Set.range_subset_iff]) near
  let ψ := eval₂RingHom θ z
  replace hz : ψ P = 0 := (eval_map ..).symm.trans hz
  let Φ : Fibre k σ ν := ⟨z, near ▸ inj, fun j => -s β (P.coeff j), by
    rw [monic.as_sum, ← size, Finset.sum_range] at hz
    simpa [ψ, θ, eval₂_finsetSum] using (eq_neg_of_add_eq_zero_left ((map_add ..).symm.trans hz)).symm⟩
  have order (F) : ψ F ∈ Φ.order := by
    rw [coe_eval₂RingHom, eval₂_eq_sum_range]; exact sum_mem fun _ _ => mul_mem (Φ.plain_mem _) (Φ.pow_mem _)
  have unit : IsUnit (θ r) := MvPowerSeries.isUnit_iff_constantCoeff.2 (Pi.isUnit_iff.2 fun v => by simpa [show _ = _ by simpa using const (C r) v])
  have same {F G} (e : aeval y F = aeval y G) : ψ F = ψ G := by simpa [hz, sub_eq_zero] using map_dvd ψ ((ker (F - G)).1 (by simp [e]))
  choose F hF using fun a => (AlgHom.mem_range _).1 (gen a)
  choose f hf using fun a => unit.dvd (a := ψ (F a))
  have ψC (r) : ψ (C r) = θ r := eval₂_C ..
  have val (G) : f (aeval y G) = ψ G := unit.mul_left_cancel (by rw [← hf, ← ψC, ← map_mul]; exact same (by simp [hF, Algebra.smul_def]))
  let φ : A →ₐ[k] Germ k σ ν :=
    { toFun := f, map_one' := by simpa using val 1, map_zero' := by simpa using val 0
      map_add' a b := unit.mul_left_cancel (by rw [mul_add, ← hf, ← hf, ← hf, ← map_add]; exact same (by simp [hF]))
      map_mul' a b := (unit.mul unit).mul_left_cancel <| by
        have := same (F := C r * F (a * b)) (G := F a * F b) (by simp [hF, Algebra.smul_def]; ring)
        simp only [map_mul, hf, ψC] at this; linear_combination this
      commutes' c := by rw [IsScalarTower.algebraMap_apply k (MvPolynomial σ k) A]; simpa [ψC, θ] using val (C (algebraMap k _ c)) }
  have range : Φ.order ≤ φ.range := by
    rintro _ ⟨p, rfl⟩
    exact ⟨_, (val (∑ j, monomial j.1 (s (-β) (p j)))).trans (by simp [Fibre.frame_apply, ψ, θ, inv, Φ])⟩
  refine ⟨⟨Φ, φ, (injective_iff_map_eq_zero _).2 fun a (e : f a = 0) => ?_, ⟨θ r, Φ.plain_mem _, unit, fun a => hf a ▸ order _⟩, 1, by simp, fun _ m => by simpa using range m⟩,
    by rw [← aeval_C y]; exact ((val _).trans (ψC r)).symm ▸ unit, range⟩
  refine (smul_eq_zero_iff_right ne).1 ((hF a).symm.trans ((ker _).2 ((modByMonic_eq_zero_iff_dvd monic).1 ?_)))
  have sum := sum_modByMonic_coeff (p := F a) monic (n := card ν) (size ▸ degree_le_natDegree)
  have : (fun j : Fin _ => s β ((F a %ₘ P).coeff j)) = 0 := Φ.frame_injective <| by
    simpa [Fibre.frame_apply, ψ, θ, e] using (congrArg ψ sum).trans ((eval₂_modByMonic_eq_self_of_root hz).trans (hf a))
  exact sum.symm.trans (Finset.sum_eq_zero fun j _ => by simpa [congrFun this j] using (inv (-β) ((F a %ₘ P).coeff j)).symm)

theorem exists_chart [IsReduced A] [Algebra.FiniteType k A] (pure : ∀ p ∈ minimalPrimes A, Algebra.trdeg k (A ⧸ p) = card σ) (G : Finset A) :
    ∃ c : Chart k σ A, ∀ g ∈ G, ∃ u ∈ c.fibre.regular, IsUnit u ∧ c.map g * u = c.map g * c.map g := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  have (p : minimalPrimes A) : p.1.IsPrime := p.2.1.1
  have norm (p : minimalPrimes A) : ∃ x : MvPolynomial σ k →ₐ[k] A ⧸ p.1, Injective x ∧ x.Finite := by
    obtain ⟨n, x, inj, fin⟩ := exists_finite_inj_algHom_of_fg k (A ⧸ p.1)
    algebraize [x.toRingHom]
    have : FaithfulSMul _ _ := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin n) k) (A ⧸ p.1)).2 inj
    have : Module.Finite (MvPolynomial (Fin n) k) (A ⧸ p.1) := fin
    have e := trdeg_add_eq k (MvPolynomial (Fin n) k) (A := A ⧸ p.1)
    let f := MvPolynomial.renameEquiv k (Fintype.equivFinOfCardEq (α := σ) (n := n) (by simpa [pure p p.2, trdeg_eq_zero] using e.symm))
    exact ⟨x.comp f, inj.comp f.injective, .comp fin (.of_surjective _ f.surjective)⟩
  choose x inj fin using norm
  let (p : minimalPrimes A) := (x p).toAlgebra
  have (p : minimalPrimes A) : Module.Finite (MvPolynomial σ k) (A ⧸ p.1) := fin p
  have (p : minimalPrimes A) : FaithfulSMul (MvPolynomial σ k) (A ⧸ p.1) := (faithfulSMul_iff_algebraMap_injective ..).2 (inj p)
  have (p : minimalPrimes A) : IsScalarTower k (MvPolynomial σ k) (A ⧸ p.1) := .of_algHom (x p)
  let π : A →ₐ[k] ∀ p : minimalPrimes A, A ⧸ p.1 := AlgHom.pi fun _ => Ideal.Quotient.mkₐ ..
  have πi : Injective π := (injective_iff_map_eq_zero _).2 fun a e => IsNilpotent.eq_zero <| nilpotent_iff_mem_prime.2 fun q _ =>
    have ⟨p, m, l⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := q)); l (Ideal.Quotient.eq_zero_iff_mem.1 congr($e ⟨p, m⟩))
  have sep (p : minimalPrimes A) : ∃ e : A, ∀ q, π e q = 0 ↔ q ≠ p := by
    obtain ⟨e, a, b⟩ := SetLike.not_le_iff_exists.1 <| mt (Ideal.IsPrime.inf_le' (s := {p}ᶜ) (f := Subtype.val) p.2.1.1).1 fun ⟨q, m, l⟩ =>
      absurd (Subtype.ext (l.antisymm (p.2.2 q.2.1 l))) (by simpa using m)
    exact ⟨e, fun q => Ideal.Quotient.eq_zero_iff_mem.trans ⟨by rintro m rfl; exact b m, fun n => Submodule.mem_finsetInf.1 a q (by simpa)⟩⟩
  choose e he using sep
  have sum (b : minimalPrimes A → A) (p) : π (∑ q, e q * b q) p = π (e p) p * π (b p) p := by
    rw [map_sum, Finset.sum_apply, Fintype.sum_eq_single p fun q n => by simp [(he q p).2 n.symm]]; simp
  let u (g : A) (p) := if π g p = 0 then 1 else π g p
  obtain ⟨y, P, monic, ker, der, r, ne, gen⟩ := exists_equation (MvPolynomial σ k) fun p : minimalPrimes A => A ⧸ p.1
  obtain ⟨s, ne', t, eq⟩ := exists_dvd_pi (MvPolynomial σ k) (a := aeval y P.derivative * (π (∑ q, e q * 1) * ∏ g ∈ G, u g)) fun p =>
    mul_ne_zero (der p) (mul_ne_zero (a := π (∑ q, e q * 1) p) (b := (∏ g ∈ G, u g) p) (by rw [sum]; simp [he]) (by rw [Finset.prod_apply, Finset.prod_ne_zero_iff]; intro g _; simp only [u]; split_ifs <;> simp [*]))
  obtain ⟨c, unit, range⟩ := exists_fibre (k := k) monic ker (mul_ne_zero ne ne')
    (((AlgHom.mem_range _).1 (gen ((π (∑ q, e q * 1) * ∏ g ∈ G, u g) * t))).imp fun F h => (ker _).1 (by
      rw [map_sub, map_mul, h, aeval_C, map_mul, eq, Algebra.smul_def]; ring)) fun a => mul_smul r s a ▸ gen _
  rw [map_mul, eq] at unit
  simp only [map_mul c.map, IsUnit.mul_iff, map_prod, IsUnit.prod_iff] at unit
  obtain ⟨h, m, hu, le⟩ := c.le
  refine ⟨⟨c.fibre, c.map.comp π, c.injective.comp πi, ⟨h, m, hu, fun _ => le _⟩, _, unit.2.1.2.1, fun f m => ?_⟩, fun g mem => ⟨_, ⟨h, m, hu, le _⟩, unit.2.1.2.2 g mem, ?_⟩⟩
  · obtain ⟨b, rfl⟩ := range m
    choose a ha using fun p => Ideal.Quotient.mk_surjective (b p)
    exact ⟨∑ q, e q * a q, (congrArg c.map (funext fun p => by rw [Pi.mul_apply, ← ha]; exact (sum ..).trans (by rw [sum]; simp [π]))).trans (map_mul c.map (π _) b)⟩
  · simp only [AlgHom.comp_apply, ← map_mul c.map]
    congr 1; ext p; simp +contextual [u]

end Arakelov.Transfer
