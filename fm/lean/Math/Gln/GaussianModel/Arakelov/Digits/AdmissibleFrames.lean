import Gln.GaussianModel.Arakelov.Digits.EtaleCharts
import Gln.GaussianModel.Arakelov.Digits.NormalForms
import Mathlib.RingTheory.Flat.TorsionFree

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Digit
open Finset Filter RamanujanBound RamanujanBound.Variety MvPolynomial Module TensorProduct Standard
open GaussianVarieties.Jets (Idx)
variable {k I σ A : Type} [CommRing k] {d : ℕ} {u : I → ℕ}

section
variable [IsDomain k] [IsPrincipalIdealRing k] (ground : IsField k ∨ NumberField (FractionRing k))
local notation "K" => FractionRing k
local notation "ι" => MvPolynomial.map (algebraMap k (FractionRing k))
include ground

theorem digits_of_map {f : I → k} (h : Digits u fun i => algebraMap k K (f i)) : Digits u f := by
  obtain field | _ := ground
  · let e := RingEquiv.ofBijective _ (field.localization_map_bijective (Rₘ := K) zero_notMem_nonZeroDivisors)
    exact (h.map e.symm).congr fun _ => e.symm_apply_apply _
  · exact h.of_algebraMap

theorem digits_of_mul {f : I → k} {D : k} {n} (ne : D ≠ 0) (s : Short u n) (h : Digits u fun i => D ^ n i * f i) : Digits u f :=
  digits_of_map ground (((Digits.power (algebraMap k K D)⁻¹ s).mul (h.map (algebraMap k K))).congr (by simp [ne]))

theorem residue (u : I → ℕ) (f : I → k) {D : k} (ne : D ≠ 0) : ∃ g : I → k, Digits u fun i => f i - D ^ (u i + 1) * g i := by
  obtain ⟨g, h, e⟩ : ∃ g, Digits u g ∧ ∀ i, D ^ (u i + 1) ∣ f i - g i := by
    obtain field | _ := ground
    · let := field.toField; exact ⟨0, .const 0, fun _ => (ne.isUnit.pow _).dvd⟩
    · exact exists_residue K f ne
  choose c e using e
  exact ⟨c, h.congr (by simp [← e])⟩

variable [Fintype σ]

theorem residue_poly {f : I → MvPolynomial σ k} (s : Short u (f · |>.totalDegree)) {D : k} (ne : D ≠ 0) :
    ∃ g : I → MvPolynomial σ k, (∀ i, (g i).support ⊆ (f i).support) ∧ Digits u fun i => f i - D ^ (u i + 1) • g i := by
  classical
  obtain ⟨c, h⟩ := residue ground (u ·.1) (fun p : I × _ => (f p.1).coeff p.2) ne
  refine ⟨fun i => ∑ m ∈ (f i).support, monomial m (c (i, m)), fun i m => by simp +contextual [coeff_sum],
    (Digits.sum (s := fun i => (f i).support) (f := fun i m => monomial m ((f i).coeff m - D ^ (u i + 1) * c (i, m)))
      (.monomial ((s.comp Sigma.fst).mono (le_totalDegree ·.2.2)) (h.comp fun p : Σ i, (f i).support => (p.1, p.2.1)))
      (((s.add (.const 1)).hasFewDigits_of_short.pow (Fintype.card σ)).mono fun i => ?_)).congr fun i => by simp [smul_sum, smul_monomial]⟩
  simpa using Fintype.card_le_of_injective (fun (m : (f i).support) j => (⟨_, Nat.lt_succ_of_le ((m.1.le_degree j).trans (le_totalDegree m.2))⟩ : Fin _))
    fun _ _ e => by ext j; exact congr(($e j).1)

theorem poly_of_map {f : I → MvPolynomial σ k} (h : Digits u fun i => ι (f i)) : Digits u f := by
  refine (Digits.sum (f := fun i m => monomial m ((f i).coeff m)) (.monomial h.degree (digits_of_map ground (((h.comp _).coeff _).congr fun _ => coeff_map ..))) h.support).congr fun i => ?_
  rw [support_map_of_injective _ (IsFractionRing.injective k K), ← as_sum]

variable [CommRing A] [Algebra k A] [IsTorsionFree k A] {ρ : MvPolynomial σ k →ₐ[k] A}

omit ground in
theorem exists_section (onto : Function.Surjective ρ) : ∃ (J : Ideal (MvPolynomial σ K)) (s : A →ₗ[k] MvPolynomial σ K), (∀ p, ι p ∈ J ↔ ρ p = 0) ∧ (∀ p, ι p - s (ρ p) ∈ J) ∧
    (∀ a, s a ∈ restrictSupport K (standard 0 J)) ∧ (∀ p ∈ J, p ∈ restrictSupport K (standard 0 J) → p = 0) ∧ ∀ {I : Type} {u : I → ℕ} {f}, Digits u f → Digits u (s <| f ·) := by
  let φ := (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).comp ρ
  let J := RingHom.ker (aeval (R := K) (φ ∘ X))
  have ker (p) : ι p ∈ J ↔ ρ p = 0 := by
    rw [RingHom.mem_ker, aeval_map_algebraMap, ← aeval_unique]
    exact map_eq_zero_iff _ (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective k K))
  obtain ⟨N, spec, digits⟩ := exists_normal 0 J
  have std (p) : N 1 p ∈ restrictSupport K (standard 0 J) := by simpa using (spec 1 p).2
  have zero (p) (m : p ∈ J) (h : p ∈ restrictSupport K (standard 0 J)) : p = 0 := by
    by_contra n
    simpa using high_of_mem (t := 1) m (fun _ z => .inl (h z)) (support_nonempty.2 n).choose_spec
  let N' := (N 1).restrictScalars k ∘ₗ (mapAlgHom (Algebra.ofId k K)).toLinearMap
  let s := ρ.toLinearMap.ker.liftQ N' (fun p z => zero _ ((J.sub_mem_iff_right ((ker p).2 z)).1 (spec 1 _).1) (std _)) ∘ₗ (ρ.toLinearMap.quotKerEquivOfSurjective onto).symm.toLinearMap
  have e (p) : s (ρ p) = N 1 (ι p) := by
    rw [LinearMap.comp_apply]; erw [ρ.toLinearMap.quotKerEquivOfSurjective_symm_apply onto p]; rfl
  exact ⟨J, s, ker, fun p => e p ▸ (spec ..).1, onto.forall.2 fun p => e p ▸ std _, zero, fun h =>
    have ⟨p, h, q⟩ := h.lift (φ := ρ.toRingHom) onto; (digits (.const 1) (h.map ι)).congr fun i => q i ▸ (e _).symm⟩

omit ground in
theorem exists_denominator {V : I → Type} {v : (Σ i, V i) → A} {s : I → A →ₗ[k] MvPolynomial σ K} (h : Digits (u ·.1) fun p => s p.1 (v p)) :
    ∃ D ≠ (0 : k), ∀ i, ∀ a ∈ Submodule.span k (.range (v ⟨i, ·⟩)), ∃ p, ι p = D ^ (u i + 1) • s i a := by
  let : Algebra (MvPolynomial σ k) (MvPolynomial σ K) := algebraMvPolynomial
  obtain ⟨_, ⟨D, ne, rfl⟩, g, -, e⟩ := h.clear ((nonZeroDivisors k).map (C (σ := σ)))
  refine ⟨D, nonZeroDivisors.ne_zero ne, fun i => (Submodule.span_le (p := (mapAlgHom (Algebra.ofId k K)).toLinearMap.range.comap (D ^ (u i + 1) • s i))).2 ?_⟩
  exact Set.range_subset_iff.2 fun p => ⟨_, (e ⟨i, p⟩).trans (by simp [Algebra.smul_def])⟩

theorem exists_high (onto : Function.Surjective ρ) (o : (σ →₀ ℕ) →+ ℕ) {t : I → ℕ} {f : I → MvPolynomial σ k} (ht : Short u t) (short : Short u (f · |>.totalDegree))
    (high : ∀ i, f i ∈ restrictSupport k {m | t i ≤ o m}) (h : Digits u (ρ <| f ·)) : ∃ g, Digits u g ∧ ∀ i, g i ∈ restrictSupport k {m | t i ≤ o m} ∧ ρ (g i) = ρ (f i) := by
  obtain ⟨J, s, ker, sub, -, -, digits⟩ := exists_section onto
  obtain ⟨N, spec, digits'⟩ := exists_normal o J
  obtain ⟨D, ne, int⟩ := exists_denominator (u := u) (s := fun i => (N (t i)).restrictScalars k ∘ₗ s ∘ₗ ρ.toLinearMap) (v := fun p : Σ i, (f i).support => monomial p.2.1 1)
    (digits' (ht.comp Sigma.fst) (digits ((Digits.monomial ((short.comp Sigma.fst).mono fun p : Σ i, (f i).support => le_totalDegree p.2.2) (.const 1)).map ρ)))
  obtain ⟨r, le, hr⟩ := residue_poly ground short ne
  have this i : ∃ p, ι p = N (t i) (s (ρ (D ^ (u i + 1) • r i))) := by
    rw [map_smul, map_smul, LinearMap.map_smul_of_tower]
    exact int i (r i) (((restrictSupport_eq_span k _).trans (congrArg _ (Set.image_eq_range ..))).le (coe_subset.2 (le i)))
  choose p eq using this
  have supp (p : MvPolynomial σ k) (S) : ι p ∈ restrictSupport K S ↔ p ∈ restrictSupport k S := by
    simp only [mem_restrictSupport_iff, support_map_of_injective _ (IsFractionRing.injective k K)]
  refine ⟨_, hr.add (poly_of_map ground (f := p) ((digits' ht (digits (h.sub (hr.map ρ)))).congr fun i => by rw [eq, ← map_sub, sub_sub_cancel])), fun i => ?_⟩
  have up : D ^ (u i + 1) • r i ∈ restrictSupport k {m | t i ≤ o m} := Submodule.smul_mem _ _ fun _ z => high i (le i z)
  have mem : ι (D ^ (u i + 1) • r i - p i) ∈ J := by rw [map_sub, eq, ← sub_add_sub_cancel]; exact add_mem (sub _) (spec ..).1
  rw [sub_add]
  refine ⟨sub_mem (high i) ((supp ..).1 (high_of_mem mem ?_)), by rw [map_sub, (ker _).1 mem, sub_zero]⟩
  rw [map_sub, eq]
  exact sub_mem ((supp ..).2 fun _ z => .inr (up z)) (spec ..).2
end

variable (X : Variety k) [e : Standard X] [base : Base X d]

attribute [local instance] Base.projective Base.flat

structure Rough where
  V : X.G → Idx
  vec (g) : V g → X.deg g
  cov (g) : V g → X.A →ₗ[k] k
  D : k
  ne : D ≠ 0
  independent (g) : LinearIndependent k (vec g)
  sum (g f) : ∑ p, cov g p f • (vec g p).1 = D ^ (size g + 1) • X.O.proj g f
  vec_digits : Digits (I := Σ g, V g) (size ·.1) fun p => (vec _ p.2).1
  cov_digits {I : Type} {u : I → ℕ} {g f} (p : ∀ i, V (g i)) : ShortDeg u g → Digits u f → Digits u fun i => cov _ (p i) (f i)

include base in
theorem nonempty_rough : Nonempty (Rough X) := by
  classical
  have := base.domain; have := base.principal
  have inj := IsFractionRing.injective k (FractionRing k)
  obtain ⟨J, s, ker, sub, std, zero, digits⟩ := exists_section (onto (X := X))
  obtain ⟨D, ne, int⟩ := exists_denominator (u := size) (s := fun _ => s) (digits (digits_form (X := X)))
  let φ := LinearEquiv.ofInjective (mapAlgHom (σ := e.σ) (Algebra.ofId k (FractionRing k))).toLinearMap (map_injective _ inj)
  let ψ (g) := φ.symm.toLinearMap ∘ₗ (D ^ (size g + 1) • s ∘ₗ X.O.proj g).codRestrict _ fun f => int g _ (span_form (X.O.proj_mem g f))
  have eq (g f) : MvPolynomial.map (algebraMap k _) (ψ g f) = D ^ (size g + 1) • s (X.O.proj g f) :=
    congrArg Subtype.val (φ.apply_symm_apply ⟨_, int g _ (span_form (X.O.proj_mem g f))⟩)
  refine ⟨fun g => .of {m : Monomial g // m.1 ∈ standard 0 J}, fun _ m => ⟨_, m.1.mem⟩, fun g m => lcoeff k m.1.1 ∘ₗ ψ g, D, ne,
    fun g => Fintype.linearIndependent_iff.2 fun c z m => ?_, fun g f => ?_, digits_form.comp fun p : Σ g, {m : Monomial g // _} => ⟨_, p.2.1⟩, fun p l h => ?_⟩
  · have := zero _ ((ker (∑ m, c m • monomial m.1.1 1)).2 (by simpa using! congr($z.1))) (by
      rw [map_sum]; exact sum_mem fun m _ => by rw [smul_monomial, map_monomial]; exact (monomial_mem_restrictSupport _).2 (.inl m.2))
    simpa [coeff_sum, Subtype.val_inj] using congr(($((map_eq_zero_iff _ (map_injective _ inj)).1 this)).coeff m.1.1)
  · obtain ⟨p, hp⟩ := onto (X := X) (X.O.proj g f)
    have : e.reduce (ψ g f) = D ^ (size g + 1) • X.O.proj g f := by
      rw [← hp, ← map_smul, eq_comm, ← sub_eq_zero, ← map_sub, ← ker, map_sub, eq, ← hp]
      simpa [Algebra.smul_def, mul_sub] using J.smul_of_tower_mem (D ^ (size g + 1)) (sub p)
    rw [← X.O.proj_of_mem (Submodule.smul_mem _ _ (X.O.proj_mem g f)), ← this]
    refine (Fintype.sum_of_injective _ Subtype.val_injective _ (fun m : Monomial g => (ψ g f).coeff m.1 • m.form) (fun m n => ?_) fun _ => rfl).trans ?_
    · refine smul_eq_zero_of_left (inj ?_) _
      rw [← coeff_map, eq, coeff_smul, (notMem_support_iff (p := s _)).1 fun z => n ⟨⟨m, std _ z⟩, rfl⟩]; simp
    induction ψ g f using MvPolynomial.induction_on' with
    | add _ _ a b => simp [add_smul, sum_add_distrib, a, b]
    | monomial m c =>
      rw [X.O.proj_eq_ite (reduce_mem (isWeightedHomogeneous_monomial _ m c rfl))]; split
      next h => rw [sum_eq_single ⟨m, e.degree.symm_apply_eq.1 h⟩] <;> simp +contextual [Monomial.form, ← map_smul, smul_monomial, eq_comm]
      next h => exact sum_eq_zero fun n _ => by simp [show m ≠ n.1 from fun q => h (e.degree.symm_apply_eq.2 (q ▸ n.2))]
  · exact digits_of_map base.ground ((((Digits.power D ((short_size l).add (.const 1))).smul (digits (h.proj _))).coeff (p · |>.1.1)).congr fun i => by rw [← eq, coeff_map]; rfl)

instance instFiniteSubtypeAMemSubmoduleDeg (g) : Module.Finite k (X.deg g) := inferInstanceAs (Module.Finite k (X.O.deg g))

theorem finrank_le {g : I → X.G} (s : ShortDeg u g) : ∃ C, ∀ i, finrank k (X.deg (g i)) ≤ C * (u i + 1) ^ d :=
  have ⟨C, h⟩ := exists_finrank_le X; have ⟨B, l⟩ := (short_size s).add (.const 1)
  ⟨C * B ^ d, fun i => (h _).trans (by rw [mul_assoc, ← mul_pow]; gcongr; exact l i)⟩

instance : Nonempty (Frame X d) := by
  have := base.domain; have := base.principal
  obtain ⟨F⟩ := nonempty_rough X
  let b (g) := finBasis k (X.deg g)
  let δ (g : X.G) := F.D ^ (size g + 1)
  let β (g) := Fin (finrank k (X.deg g))
  choose p hp eq using fun q : Σ g, β g => mem_deg.1 (b _ q.2).2
  obtain ⟨r, sub, hr⟩ := residue_poly base.ground (u := (size ·.1)) (f := p) (Short.refl.mono fun q => Finset.sup_le fun m z => degree_le (hp q (mem_support_iff.1 z))) F.ne
  have mem (g q) : e.reduce (r ⟨g, q⟩) ∈ X.deg g := mem_deg.2 ⟨_, fun m z => hp ⟨g, q⟩ (mem_support_iff.1 (sub _ (mem_support_iff.2 z))), rfl⟩
  obtain ⟨a, ha⟩ := residue base.ground (size ·.1) (fun q : Σ g, β g × F.V g => (b _).repr (F.vec _ q.2.2) q.2.1) (mul_ne_zero F.ne F.ne)
  let v (g q) := (b g q).1 - δ g • e.reduce (r ⟨g, q⟩)
  have hv : Digits (I := Σ g, β g) (size ·.1) fun q => v _ q.2 := (hr.map e.reduce).congr fun q => by rw [map_sub, map_smul, eq]
  let ε (g q) := ∑ s, a ⟨g, q, s⟩ • F.cov g s
  let φ (g q) := GaussianVarieties.Jets.coord (b g) q - δ g • ε g q
  let R (g) : X.A →ₗ[k] X.A := ∑ q, ((GaussianVarieties.Jets.coord (b g) q).smulRight (e.reduce (r ⟨g, q⟩)) + (ε g q).smulRight (v g q))
  have vm (g q) : v g q ∈ X.deg g := sub_mem (b g q).2 (Submodule.smul_mem _ _ (mem g q))
  have rest (g f) : δ g • R g f = X.O.proj g f - ∑ q, φ g q f • v g q := by
    rw [← show ∑ q, GaussianVarieties.Jets.coord (b g) q f • (b g q).1 = X.O.proj g f from (Submodule.coe_sum ..).symm.trans congr($((b g).sum_repr ⟨_, X.O.proj_mem g f⟩).1)]
    simp only [R, LinearMap.sum_apply, smul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun q _ => by simp [φ, v]; module
  have few {I : Type} {u : I → ℕ} {g} (s : ShortDeg u g) : HasFewDigits u fun i => finrank k (X.deg (g i)) := have ⟨C, l⟩ := finrank_le X s; ((HasFewDigits.const C).mul (Short.succ.hasFewDigits_of_short.pow d)).mono l
  have hφ {I : Type} {u : I → ℕ} {g f} (q : ∀ i, β (g i)) (s : ShortDeg u g) (h : Digits u f) : Digits u fun i => φ _ (q i) (f i) := by
    refine digits_of_mul base.ground F.ne ((short_size s).add (.const 1)) ((Digits.univ_sum
      (f := fun i p => ((b _).repr (F.vec _ p) (q i) - (F.D * F.D) ^ (size (g i) + 1) * a ⟨_, q i, p⟩) * F.cov _ p (f i))
      (((ha.comp fun p : Σ i, F.V (g i) => ⟨_, q p.1, p.2⟩).unit ((short_size s).comp _)).mul (F.cov_digits _ (s.comp _) (h.comp _)))
      ((few s).mono fun _ => (F.independent _).fintype_card_le_finrank)).congr fun i => ?_)
    have := congr((b _).repr $(Subtype.ext (a1 := ∑ p, F.cov (g i) p (f i) • F.vec _ p) (a2 := δ (g i) • ⟨_, X.O.proj_mem _ (f i)⟩) (by simpa using F.sum ..)) (q i))
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm (F.cov _ _ _)] at this
    simp only [sub_mul, sum_sub_distrib, this, φ, ε, δ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, mul_sub, mul_sum, mul_pow, mul_assoc]
    rfl
  refine ⟨fun g => .of (β g ⊕ F.V g), fun g => Sum.elim (v g) (F.vec g ·), fun g => Sum.elim (φ g) (F.cov g · ∘ₗ R g), fun g => Sum.rec (vm g) (F.vec g · |>.2),
    fun {g f} m => ?_, fun {I u g} p s => ?_, fun {I u g f} p s h => ?_, fun s => ?_⟩
  · have : R g f ∈ X.deg g := by rw [LinearMap.sum_apply]; exact sum_mem fun q _ => add_mem (Submodule.smul_mem _ _ (mem g q)) (Submodule.smul_mem _ _ (vm g q))
    refine (Fintype.sum_sum_type _).trans ((congrArg _ (F.sum g (R g f))).trans ?_)
    rw [X.O.proj_of_mem this, rest, X.O.proj_of_mem m]; exact add_sub_cancel ..
  · exact ((((digits₁_iff (f := v)).2 hv).union ((digits₁_iff (f := fun g p => (F.vec g p).1)).2 F.vec_digits)).seq g fun i => by cases p i <;> simp).unit (short_size s)
  · have one : Digits₁ u fun i q => φ (g i) q (f i) := .of fun e q => hφ q (s.comp e) (h.comp e)
    have two := (h.proj g).sub (.univ_sum (f := fun i q => φ (g i) q (f i) • v _ q)
      ((digits₁_iff.1 one).smul ((hv.comp fun p : Σ i, β (g i) => ⟨_, p.2⟩).unit ((short_size s).comp _))) (by simpa [β] using few s))
    have three : Digits₁ u fun i p => F.cov (g i) p (R (g i) (f i)) := .of fun e p => digits_of_mul base.ground F.ne (((short_size s).add (.const 1)).comp e)
      ((F.cov_digits p (s.comp e) (two.comp e)).congr fun _ => by rw [← rest, map_smul]; rfl)
    exact (one.union three).seq id fun i => by cases p i <;> simp
  · obtain ⟨C, l⟩ := finrank_le X s
    exact ⟨C + C, fun i => by simpa [β, add_mul] using add_le_add (l i) ((F.independent _).fintype_card_le_finrank.trans (l i))⟩

theorem exists_basis {k : Type} [Field k] (X : Variety k) [Standard X] [Base X d] : ∃ F : Frame X d, F.IsBasis := by
  obtain ⟨F⟩ := nonempty_rough X
  let E : Frame X d := ⟨F.V, (F.vec · ·), fun g p => F.D⁻¹ ^ (size g + 1) • F.cov g p, (F.vec · · |>.2),
    fun m => by simp [mul_smul, ← smul_sum, F.sum, F.ne, X.O.proj_of_mem m], fun p s => (F.vec_digits.comp fun i => ⟨_, p i⟩).unit (short_size s),
    fun p s h => (Digits.power _ ((short_size s).add (.const 1))).mul (F.cov_digits p s h),
    fun s => (finrank_le X s).imp fun _ l i => (F.independent _).fintype_card_le_finrank.trans (l i)⟩
  exact ⟨E, fun g p q => Fintype.linearIndependent_iffₛ.1 (F.independent g) (E.cov g · (E.vec g q)) (if · = q then 1 else 0)
    (Subtype.ext (by simpa using! E.sum (E.vec_mem g q))) p⟩

end Arakelov.Digit
