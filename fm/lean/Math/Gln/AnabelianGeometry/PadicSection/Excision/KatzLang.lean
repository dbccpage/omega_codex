import Gln.AnabelianGeometry.PadicSection.Excision.Chevalley
import Gln.AnabelianGeometry.PadicSection.Excision.KummerCoversPositiveCharacteristic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision.KatzLang
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
open AbsoluteGrothendieck.ClassGroupPTorsion.C AbsoluteGrothendieck.CurvePicardCorrespondences
open SectionsAndComplements.FunctionField₂
open scoped IntermediateField

variable {p l : ℕ} [Fact p.Prime] {R : Type} [Field R] [Algebra (Fb p) R]

theorem exists_mul_eq {a k e : ℕ} (hl : l.Prime) (h : k ∣ a * l ^ e) (h' : ¬ k ∣ a) (n : ℕ) :
    ∃ j i, a * j = k + l ^ n * i := by
  have a0 : 0 < a := Nat.pos_of_ne_zero fun h => h' (h ▸ dvd_zero k)
  obtain ⟨g, k, a, g0, coprime, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right k a0)
  rw [mul_right_comm, Nat.mul_dvd_mul_iff_right g0] at h
  obtain ⟨d, -, rfl⟩ := (Nat.dvd_prime_pow hl).1 (coprime.dvd_of_dvd_mul_left h)
  have euler := Nat.ModEq.pow_totient
    ((coprime.of_dvd_left (dvd_pow_self l fun h => by simp [h] at h')).symm.pow_right n)
  obtain ⟨i, hi⟩ := (Nat.modEq_iff_exists_eq_add (Nat.one_le_pow _ _ (Nat.pos_of_mul_pos_right a0))).1
    euler.symm
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_one.2 (Nat.totient_pos.2 (pow_pos hl.pos n))
  rw [ht] at hi
  exact ⟨l ^ d * a ^ t, l ^ d * g * i, by linear_combination l ^ d * g * hi⟩

theorem exists_eq_frobenius_pow (γ : RingAut R) (S : Finset (Fb p)) :
    ∃ a, ∀ c ∈ S, ∀ m, (γ ^ m) (algebraMap _ R c) = algebraMap _ R (c ^ p ^ (a * m)) := by
  let _ : Algebra (ZMod p) R := ((algebraMap (Fb p) R).comp (algebraMap _ _)).toAlgebra
  let K := IntermediateField.adjoin (ZMod p) (S : Set (Fb p))
  have : FiniteDimensional (ZMod p) K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have := Module.finite_of_finite (ZMod p) (M := K)
  have : IsScalarTower (ZMod p) K R := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let δ : Gal(R/ZMod p) := .ofRingEquiv (f := γ) <|
    DFunLike.congr_fun (Subsingleton.elim (γ.toRingHom.comp (algebraMap (ZMod p) R)) (algebraMap _ _))
  obtain ⟨a, ha⟩ := FiniteField.exists_forall_apply_eq_pow (ZMod p) p K (δ.restrictNormal K)
  refine ⟨a, fun c hc m => ?_⟩
  have step := (δ.restrictNormal_commutes K ⟨c, IntermediateField.subset_adjoin _ _ hc⟩).symm
  rw [ha, map_pow, Nat.card_zmod] at step
  change γ (algebraMap _ R c) = algebraMap _ R c ^ p ^ a at step
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, RingAut.mul_apply, step, map_pow, ih, ← map_pow, ← pow_mul, ← pow_add,
      mul_add_one]

theorem exists_frobenius_approximation (hl : l.Prime) {γ : RingAut R}
    (hpro : ∀ f, ∃ n, (γ ^ l ^ n) f = f) {c₀ : Fb p} (h₀ : γ (algebraMap _ R c₀) ≠ algebraMap _ R c₀) :
    ∃ k, 0 < k ∧ ∀ (S : Finset (Fb p)) (n : ℕ), ∃ j i, ∀ c ∈ S, ∀ m,
      (γ ^ (j * m)) (algebraMap _ R c) = algebraMap _ R (c ^ p ^ (m * (k + l ^ n * i))) := by
  classical
  have period (a) : Function.minimalPeriod (· ^ p) c₀ ∣ a ↔ c₀ ^ p ^ a = c₀ := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt, pow_iterate]
    rfl
  obtain ⟨s, s0, hs⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.const_per p 1 c₀
  refine ⟨_, Nat.pos_of_dvd_of_pos ((period s).2 (by rwa [pow_one] at hs)) s0, fun S n => ?_⟩
  obtain ⟨a, ha⟩ := exists_eq_frobenius_pow γ (insert c₀ S)
  obtain ⟨e, he⟩ := hpro (algebraMap _ R c₀)
  rw [← pow_one γ, Ne] at h₀
  rw [ha c₀ (by simp), (algebraMap (Fb p) R).injective.eq_iff, ← period] at he h₀
  obtain ⟨j, i, h⟩ := exists_mul_eq hl he (by rwa [mul_one] at h₀) n
  exact ⟨j, i, fun c hc m => by rw [ha c (by simp [hc]), ← h, ← mul_assoc, mul_comm]⟩

theorem exists_finset_constants {T : Set R} {f : R} (hf : f ∈ IntermediateField.adjoin (Fb p) T) :
    ∀ᶠ S : Finset (Fb p) in .atTop, ∀ σ τ : RingAut R, (∀ t ∈ T, σ t = τ t) →
      (∀ c ∈ S, σ (algebraMap _ R c) = τ (algebraMap _ R c)) → σ f = τ f := by
  induction hf using IntermediateField.adjoin_induction with
  | mem f hf => exact .of_forall fun _ _ _ h _ => h f hf
  | algebraMap c =>
    exact (Filter.eventually_ge_atTop {c}).mono fun S hS _ _ _ h => h c (hS (by simp))
  | add f g _ _ hf hg =>
    filter_upwards [hf, hg] with S hf hg σ τ h h' using by simp [hf σ τ h h', hg σ τ h h']
  | inv f _ hf => filter_upwards [hf] with S hf σ τ h h' using by simp [hf σ τ h h']
  | mul f g _ _ hf hg =>
    filter_upwards [hf, hg] with S hf hg σ τ h h' using by simp [hf σ τ h h', hg σ τ h h']

variable {X : Cv (Fb p)}

def DvdDivisor (n : ℕ) (u : X.F) : Prop := ∀ V : Place (Fb p) X.F, (n : ℤ) ∣ ord V u

theorem dvdDivisor_iff {n : ℕ} {u : X.F} (u0 : u ≠ 0) : DvdDivisor n u ↔
    ∀ O : ValuationSubring X.F, IsPlace (Fb p) O → ∃ h, O.valuation u = O.valuation h ^ n := by
  refine ⟨fun h O hO => ?_, fun h V => ?_⟩
  · let V : Place (Fb p) X.F := ⟨O, hO.mem, hO.ne⟩
    obtain ⟨m, hm⟩ := h V
    exact ⟨chosenUniformiser V ^ m, (ord_spec V (isUnif_uniformizer V) u0).trans (by
      rw [hm, zpow_mul', zpow_natCast, map_zpow₀])⟩
  · obtain ⟨f, hf⟩ := h V.1 ⟨V.2.2, V.2.1⟩
    rw [← map_pow, ord_spec V (isUnif_uniformizer V) u0] at hf
    exact ⟨_, (ord_eq_of_val V (isUnif_uniformizer V) hf.symm).symm.trans (ord_pow V f n)⟩

theorem exists_pow_apply_eq (l0 : l ≠ 0) {φ : RingAut X.F}
    (trivial : ∀ u ≠ 0, DvdDivisor l u → ∀ i : ℕ, ∃ h, (φ ^ i) u = u * h ^ l) {u : X.F} (u0 : u ≠ 0)
    {n : ℕ} (hu : DvdDivisor (l ^ n) u) (i : ℕ) : ∃ h, (φ ^ (l ^ n * i)) u = u * h ^ l ^ n := by
  induction n with
  | zero => exact ⟨(φ ^ i) u / u, by rw [pow_zero, one_mul, pow_one, mul_div_cancel₀ _ u0]⟩
  | succ n ih =>
    obtain ⟨h, eq⟩ := ih fun V => (Int.natCast_dvd_natCast.2 (pow_dvd_pow l n.le_succ)).trans (hu V)
    have h0 : h ≠ 0 := ne_zero_pow (pow_ne_zero n l0) (right_ne_zero_of_mul (eq ▸ (map_ne_zero _).2 u0))
    have hh : DvdDivisor l h := (perm (φ ^ (l ^ n * i))).surjective.forall.2 fun V => by
      have := hu V
      rwa [← ord_perm (φ ^ (l ^ n * i)), eq, ord_mul _ u0 (pow_ne_zero _ h0), dvd_add_right (hu _),
        ord_pow, pow_succ, Nat.cast_mul, mul_dvd_mul_iff_left (by positivity)] at this
    have (j : ℕ) : ∃ g, (φ ^ (l ^ n * i * j)) u = u * h ^ (l ^ n * j) * g ^ l ^ (n + 1) := by
      induction j with
      | zero => exact ⟨1, by simp⟩
      | succ j ih =>
        obtain ⟨g, hg⟩ := ih
        obtain ⟨g', hg'⟩ := trivial h h0 hh (l ^ n * i * j)
        refine ⟨g * g', ?_⟩
        rw [mul_add_one (l ^ n * i), pow_add φ, RingAut.mul_apply, eq, map_mul, map_pow, hg, hg']
        ring
    obtain ⟨g, hg⟩ := this l
    exact ⟨h * g, by rw [pow_succ l, mul_right_comm, hg]; ring⟩

theorem exists_isFrobenius (hX : IsCurve (Fb p) X.F) (hl : l.Prime) (hp : l ≠ p) (T : Finset X.F)
    {m : ℕ} (m0 : 0 < m) : ∃ (e : ℕ) (φ : RingAut X.F), m ∣ e ∧ IsFrobenius e φ ∧ (∃ V, perm φ V = V) ∧
      (∀ t ∈ T, φ t = t) ∧ ∀ u ≠ 0, DvdDivisor l u → ∀ i : ℕ, ∃ h, (φ ^ i) u = u * h ^ l := by
  classical
  obtain ⟨g, -, card⟩ := card_unramified_classes hX hl hp
  have finite := Set.finite_coe_iff.1 (Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ hl.ne_zero))
  obtain ⟨e, φ, e0, const, coord, fixed, -⟩ :=
    AbsoluteGrothendieck.ClassGroupPTorsion.fr p X.F (T ∪ finite.toFinset.image fun x => x.out.1)
  obtain ⟨V⟩ := exists_place (k := Fb p) (F := X.F)
  obtain ⟨s, s0, hs⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.exists_pow_fixes_place p e φ const coord _ (ord_perm φ) V
  refine ⟨_, _, (dvd_mul_left m s).mul_left e, (IsFrobenius.mk e0 const coord).pow (Nat.mul_pos s0 m0),
    ⟨V, ?_⟩, fun t ht => AbsoluteGrothendieck.ClassGroupPTorsion.ringEquiv_pow_apply_of_fixed₂ (fixed t (Finset.mem_union_left _ ht)) _, fun u u0 hu i => ?_⟩
  · rw [map_pow, pow_mul, Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hs]
  · have := AbsoluteGrothendieck.ClassGroupPTorsion.ringEquiv_pow_apply_of_fixed₂ (fixed _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (finite.mem_toFinset.2 ⟨.mk0 u u0, (dvdDivisor_iff u0).1 hu, rfl⟩)))) (s * m * i)
    obtain ⟨⟨_, h, rfl⟩, out⟩ := QuotientGroup.mk_out_eq_mul (powMonoidHom l).range (Units.mk0 u u0)
    rw [out, pow_mul] at this
    generalize (φ ^ (s * m)) ^ i = ψ at this ⊢
    refine ⟨h / ψ h, ?_⟩
    rw [div_pow, mul_div_assoc', eq_div_iff (by simp)]
    simpa using this

def FixesClass (γ : RingAut R) (n : ℕ) (u : R) : Prop :=
  ∀ j a : ℕ, (∀ ζ : R, ζ ^ n = 1 → (γ ^ j) ζ = ζ ^ a) → ∃ h, (γ ^ j) u = u ^ a * h ^ n

theorem exists_bound_of_coordinate (hX : IsCurve (Fb p) X.F) (hl : l.Prime) (hp : p < l)
    {γ : RingAut X.F} (hpro : ∀ f, ∃ n, (γ ^ l ^ n) f = f) {c₀ : Fb p}
    (h₀ : γ (algebraMap _ _ c₀) ≠ algebraMap _ _ c₀) :
    ∃ b, ∀ n ≥ b, ∀ u ≠ 0, DvdDivisor (l ^ n) u → FixesClass γ (l ^ n) u → ∃ h, h ^ l = u := by
  have prime : p.Prime := Fact.out
  have : Algebra.EssFiniteType (Polynomial (Fb p)) (RatFunc (Fb p)) :=
    .of_isLocalization _ (nonZeroDivisors _)
  have := Algebra.EssFiniteType.comp (Fb p) (Polynomial (Fb p)) (RatFunc (Fb p))
  have := Algebra.EssFiniteType.comp (Fb p) (RatFunc (Fb p)) X.F
  obtain ⟨T, hT⟩ := IntermediateField.fg_top (Fb p) X.F
  obtain ⟨k, k0, approx⟩ := exists_frobenius_approximation hl hpro h₀
  choose d hd using hpro
  obtain ⟨e, φ, he, hφ, ⟨V, hV⟩, fixed, trivial⟩ := exists_isFrobenius hX hl hp.ne' T
    (Nat.mul_pos (Nat.sub_pos_of_lt hl.one_lt) (pow_pos hl.pos (T.sup d)))
  refine ⟨Nat.card (subOne (φ ^ k)).ker + 1, fun n hn u u0 hu hγ => ?_⟩
  have pos := pow_pos hl.pos n
  have coprime := ((Nat.coprime_primes prime hl).2 hp.ne).pow_right n
  obtain ⟨S, agree, roots⟩ := ((exists_finset_constants (f := u) (hT ▸ IntermediateField.mem_top)).and
    (Filter.eventually_ge_atTop (Polynomial.nthRootsFinset (l ^ n) (1 : Fb p)))).exists
  obtain ⟨j, i, hS⟩ := approx S n
  obtain ⟨h, eq⟩ := hγ (j * e) (p ^ (e * k)) fun ζ hζ => by
    obtain ⟨c, rfl⟩ := const_of_algebraic (k := Fb p) (f := ζ) (.of_pow pos (hζ ▸ isAlgebraic_one))
    rw [hS c (roots ((Polynomial.mem_nthRootsFinset pos _).2
      ((algebraMap _ X.F).injective (by simpa using hζ)))), map_pow]
    obtain ⟨r, hr⟩ : (l ^ n).totient ∣ e * (l ^ n * i) := by
      rw [Nat.totient_prime_pow hl (by omega), mul_comm]
      exact mul_dvd_mul (dvd_of_mul_right_dvd he) ((pow_dvd_pow l (n.sub_le 1)).mul_right i)
    refine pow_eq_pow_of_modEq ?_ hζ
    rw [mul_add, hr, pow_add, pow_mul p _ r]
    simpa using ((Nat.ModEq.pow_totient coprime).pow r).mul_left (p ^ (e * k))
  have same : (γ ^ (j * e)) u = (φ ^ (k + l ^ n * i)) u := by
    refine agree _ _ (fun t ht => ?_) fun c hc => by rw [hS c hc, (hφ.pow (by omega)).const]
    obtain ⟨r, hr⟩ := ((pow_dvd_pow l (T.le_sup (f := d) ht)).trans (dvd_of_mul_left_dvd he)).mul_left j
    rw [hr, pow_mul, AbsoluteGrothendieck.ClassGroupPTorsion.ringEquiv_pow_apply_of_fixed₂ (hd t), AbsoluteGrothendieck.ClassGroupPTorsion.ringEquiv_pow_apply_of_fixed₂ (fixed t ht)]
  obtain ⟨g, hg⟩ := exists_pow_apply_eq hl.ne_zero trivial u0 hu i
  have g0 : g ^ l ^ n ≠ 0 := right_ne_zero_of_mul (hg ▸ (map_ne_zero _).2 u0)
  rw [same, pow_add, RingAut.mul_apply, hg, map_mul, ← eq_div_iff ((map_ne_zero _).2 g0), map_pow,
    mul_div_assoc, ← div_pow] at eq
  by_contra! irreducible
  have := le_card_of_kummer (hφ.pow k0) (V := V)
    (by rw [map_pow, Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hV])
    (prime.coprime_iff_not_dvd.1 coprime) u0
    (X_pow_sub_C_irreducible_of_prime_pow hl (prime.two_le.trans_lt hp).ne' n irreducible) hu eq
  have := n.lt_pow_self hl.one_lt
  omega

theorem exists_bound (hR : IsCurve (Fb p) R) (hl : l.Prime) (hp : p < l) {γ : RingAut R}
    (hpro : ∀ f, ∃ n, (γ ^ l ^ n) f = f) {c₀ : Fb p} (h₀ : γ (algebraMap _ _ c₀) ≠ algebraMap _ _ c₀) :
    ∃ n, ∀ u ≠ 0, (∀ O : ValuationSubring R, IsPlace (Fb p) O →
        ∃ h, O.valuation u = O.valuation h ^ l ^ (n + 1)) →
      FixesClass γ (l ^ (n + 1)) u → ∃ h, h ^ l = u := by
  obtain ⟨t, ht, _⟩ := hR.finite
  let e := RatFunc.algEquivOfTranscendental t ht
  let ι := (Fb p)⟮t⟯.val.comp e.toAlgHom
  let _ := ι.toRingHom.toAlgebra
  have : IsScalarTower (Fb p) (RatFunc (Fb p)) R := .of_algHom ι
  have : FiniteDimensional (RatFunc (Fb p)) R :=
    RingHom.Finite.comp (g := algebraMap (Fb p)⟮t⟯ R) (RingHom.finite_algebraMap.2 ‹_›) e.toRingEquiv.finite
  obtain ⟨n, hn⟩ := exists_bound_of_coordinate (X := { F := R }) hR hl hp hpro h₀
  exact ⟨n, fun u u0 hu => hn _ n.le_succ u u0 ((dvdDivisor_iff (X := { F := R }) u0).2 hu)⟩

end MainClauses.AnabelianReciprocity.PadicSection.Excision.KatzLang
