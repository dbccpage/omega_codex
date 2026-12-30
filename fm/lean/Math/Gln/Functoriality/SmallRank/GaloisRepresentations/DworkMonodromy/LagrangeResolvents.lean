import Mathlib
import Gln.ForMathlib.Compatibility.Statements
section

noncomputable section
namespace DworkFamily.M.KummerLagrangeResolvent
open IntermediateField

variable {k F Ω : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field Ω] [Algebra F Ω]
  [Algebra k F] [Algebra k Ω] [IsScalarTower k F Ω] [IsGalois F Ω]

variable (k) in
include k in
theorem eigen_exists (Hs : Subgroup (Ω ≃ₐ[F] Ω)) (S : Finset Ω)
    (hS : ∀ g : Ω ≃ₐ[F] Ω, (∀ y ∈ S, g y = y) → g ∈ Hs)
    (hc : ∀ g h : Ω ≃ₐ[F] Ω, g * h * g⁻¹ * h⁻¹ ∈ Hs) :
    ∃ M : ℕ, 0 < M ∧ ∀ g : Ω ≃ₐ[F] Ω, g ∉ Hs → ∃ y : Ω, y ≠ 0 ∧
      (∃ f : F, y ^ M = algebraMap F Ω f) ∧ (∀ h ∈ Hs, h y = y) ∧ g y ≠ y := by
  have hn : Hs.Normal := ⟨fun n hn g => by
    have := Hs.mul_mem (hc g n) hn
    simpa [mul_assoc] using this⟩
  let E₀ : IntermediateField F Ω := adjoin F (S : Set Ω)
  have hfd : FiniteDimensional F E₀ := finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have hle : (E₀.fixingSubgroup) ≤ Hs := fun g hg => hS g (fun y hy =>
    (mem_fixingSubgroup_iff _ _).1 hg y (subset_adjoin F _ hy))
  have hop : IsOpen (Hs : Set (Ω ≃ₐ[F] Ω)) :=
    Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen E₀)
  have hcl : IsClosed (Hs : Set (Ω ≃ₐ[F] Ω)) := Subgroup.isClosed_of_isOpen Hs hop
  have hfin : Finite ((Ω ≃ₐ[F] Ω) ⧸ Hs) := Subgroup.quotient_finite_of_isOpen Hs hop
  let E := fixedField Hs
  have hE : E.fixingSubgroup = Hs := InfiniteGalois.fixingSubgroup_fixedField ⟨Hs, hcl⟩
  let _ : CommGroup ((Ω ≃ₐ[F] Ω) ⧸ Hs) :=
    { (inferInstance : Group ((Ω ≃ₐ[F] Ω) ⧸ Hs)) with
      mul_comm := fun a b => by
        induction a using QuotientGroup.induction_on
        induction b using QuotientGroup.induction_on
        show ((_ * _ : Ω ≃ₐ[F] Ω) : (Ω ≃ₐ[F] Ω) ⧸ Hs) = ((_ * _ : Ω ≃ₐ[F] Ω) : (Ω ≃ₐ[F] Ω) ⧸ Hs)
        rw [QuotientGroup.eq]
        rename_i a b
        have := hc b⁻¹ a⁻¹
        simpa [mul_assoc] using this }
  have : Fintype ((Ω ≃ₐ[F] Ω) ⧸ Hs) := Fintype.ofFinite _
  refine ⟨Nat.card ((Ω ≃ₐ[F] Ω) ⧸ Hs), Nat.card_pos, fun g hg => ?_⟩
  have hg1 : ((g : Ω ≃ₐ[F] Ω) : (Ω ≃ₐ[F] Ω) ⧸ Hs) ≠ 1 := by
    rwa [Ne, QuotientGroup.eq_one_iff]
  have hexp : Monoid.exponent ((Ω ≃ₐ[F] Ω) ⧸ Hs) ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have : NeZero ((Monoid.exponent ((Ω ≃ₐ[F] Ω) ⧸ Hs) : ℕ) : k) := ⟨by exact_mod_cast hexp⟩
  have : HasEnoughRootsOfUnity k (Monoid.exponent ((Ω ≃ₐ[F] Ω) ⧸ Hs)) := inferInstance
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    ((Ω ≃ₐ[F] Ω) ⧸ Hs) k hg1
  let ρ : (Ω ≃ₐ[F] Ω) ⧸ Hs → (E →* Ω) := fun q =>
    { toFun := fun x => (q.out : Ω ≃ₐ[F] Ω) (x : Ω)
      map_one' := by simp
      map_mul' := fun a b => by simp }
  have hρ : Function.Injective ρ := by
    intro q q' h
    have h1 : ∀ x : E, (q.out : Ω ≃ₐ[F] Ω) (x : Ω) = (q'.out : Ω ≃ₐ[F] Ω) (x : Ω) :=
      fun x => DFunLike.congr_fun h x
    have h2 : (q.out : Ω ≃ₐ[F] Ω)⁻¹ * q'.out ∈ Hs := by
      apply hE.le
      refine (mem_fixingSubgroup_iff _ _).2 (fun x hx => ?_)
      have := h1 ⟨x, hx⟩
      simp only at this
      show (q.out : Ω ≃ₐ[F] Ω).symm (q'.out x) = x
      rw [← this]
      simp
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    exact QuotientGroup.eq.2 h2
  let c : (Ω ≃ₐ[F] Ω) ⧸ Hs → Ω := fun q => algebraMap k Ω ((χ q : kˣ) : k)
  have hcfix : ∀ (a : Ω ≃ₐ[F] Ω) (q), a (c q) = c q := fun a q => by
    simp only [c]
    rw [IsScalarTower.algebraMap_apply k F Ω, AlgEquiv.commutes]
  have hc0 : ∀ q, c q ≠ 0 := fun q => by
    simp only [c]
    exact (map_ne_zero _).2 (Units.ne_zero _)
  have hcm : ∀ q q', c (q * q') = c q * c q' := fun q q' => by
    simp only [c]
    rw [map_mul, Units.val_mul, map_mul]
  have hLI := (linearIndependent_monoidHom E Ω).comp ρ hρ
  obtain ⟨x, hx⟩ : ∃ x : E, ∑ q : (Ω ≃ₐ[F] Ω) ⧸ Hs, (c q)⁻¹ * ρ q x ≠ 0 := by
    by_contra hall
    push Not at hall
    have := Fintype.linearIndependent_iff.1 hLI (fun q => (c q)⁻¹) (by
      ext x
      simpa using hall x) 1
    exact inv_ne_zero (hc0 1) this
  have hfixE : ∀ h ∈ Hs, h (x : Ω) = x := fun h hh => (mem_fixedField_iff _ _).1 x.2 h hh
  have hact : ∀ (a : Ω ≃ₐ[F] Ω) (q : (Ω ≃ₐ[F] Ω) ⧸ Hs),
      a ((q.out : Ω ≃ₐ[F] Ω) (x : Ω)) =
        ((((a : Ω ≃ₐ[F] Ω) : (Ω ≃ₐ[F] Ω) ⧸ Hs) * q).out : Ω ≃ₐ[F] Ω) (x : Ω) := by
    intro a q
    have h1 : ((a * q.out : Ω ≃ₐ[F] Ω) : (Ω ≃ₐ[F] Ω) ⧸ Hs) =
        ((((a : Ω ≃ₐ[F] Ω) : (Ω ≃ₐ[F] Ω) ⧸ Hs) * q).out : Ω ≃ₐ[F] Ω) := by
      rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
    have h2 := hfixE _ (QuotientGroup.eq.1 h1)
    have h3 := congrArg (a * q.out) h2
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at h3
    exact h3.symm
  let y : Ω := ∑ q : (Ω ≃ₐ[F] Ω) ⧸ Hs, (c q)⁻¹ * ρ q x
  have heq : ∀ a : Ω ≃ₐ[F] Ω, a y = c (a : (Ω ≃ₐ[F] Ω) ⧸ Hs) * y := by
    intro a
    simp only [y]
    rw [map_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft ((a : Ω ≃ₐ[F] Ω) : (Ω ≃ₐ[F] Ω) ⧸ Hs)) _ _ (fun q => ?_)
    have h1 : a (ρ q x) = ρ (((a : Ω ≃ₐ[F] Ω) : (Ω ≃ₐ[F] Ω) ⧸ Hs) * q) x := hact a q
    rw [map_mul, map_inv₀, h1, hcfix, Equiv.coe_mulLeft, hcm]
    have := hc0 q
    have := hc0 ((a : Ω ≃ₐ[F] Ω) : (Ω ≃ₐ[F] Ω) ⧸ Hs)
    field_simp
  have hcM : ∀ q, c q ^ Nat.card ((Ω ≃ₐ[F] Ω) ⧸ Hs) = 1 := fun q => by
    simp only [c]
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one']
    simp
  have hc1 : c 1 = 1 := by simp [c]
  refine ⟨y, hx, ?_, fun h hh => ?_, fun h => ?_⟩
  · have h1 : y ^ Nat.card ((Ω ≃ₐ[F] Ω) ⧸ Hs) ∈ (⊥ : IntermediateField F Ω) := by
      rw [← InfiniteGalois.fixedField_bot, IntermediateField.mem_fixedField_iff]
      intro a _
      rw [map_pow, heq, mul_pow, hcM, one_mul]
    obtain ⟨f, hf⟩ := IntermediateField.mem_bot.1 h1
    exact ⟨f, hf.symm⟩
  · rw [heq, (QuotientGroup.eq_one_iff h).2 hh, hc1, one_mul]
  · rw [heq] at h
    have h2 : c (g : (Ω ≃ₐ[F] Ω) ⧸ Hs) = 1 := mul_right_cancel₀ hx (h.trans (one_mul y).symm)
    apply hχ
    apply Units.ext
    apply (algebraMap k Ω).injective
    simpa [c] using h2

end DworkFamily.M.KummerLagrangeResolvent
end
end
section

noncomputable section
namespace DworkFamily.M.KummerLagrangeResolvent
open Polynomial IntermediateField
open scoped Pointwise

theorem frac_core {C K : Type*} [CommRing C] [IsDedekindDomain C] [Field K] [Algebra C K]
    [IsFractionRing C K] (P : Ideal C) [P.IsPrime] (hP : P ≠ ⊥) (z : K) :
    ∃ b c : C, c ∉ P ∧ (algebraMap C K c * z = algebraMap C K b ∨
      algebraMap C K c = z * algebraMap C K b) := by
  by_cases hz : z = 0
  · exact ⟨0, 1, (Ideal.ne_top_iff_one P).1 (Ideal.IsPrime.ne_top inferInstance), Or.inl (by simp [hz])⟩
  have hS : P.primeCompl ≤ nonZeroDivisors C := Ideal.primeCompl_le_nonZeroDivisors P
  let R := Localization.subalgebra.ofField K P.primeCompl hS
  have : IsLocalization.AtPrime R P := Localization.subalgebra.isLocalization_ofField K P.primeCompl hS
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hP R
  have key : ∀ u : R, ∃ b c : C, c ∉ P ∧ (u : K) * algebraMap C K c = algebraMap C K b := by
    intro u
    obtain ⟨⟨b, c⟩, h⟩ := IsLocalization.surj P.primeCompl u
    refine ⟨b, c, c.2, ?_⟩
    exact congrArg (algebraMap R K) h
  rcases ValuationRing.isInteger_or_isInteger R z with ⟨u, hu⟩ | ⟨u, hu⟩
  · obtain ⟨b, c, hc, h⟩ := key u
    refine ⟨b, c, hc, Or.inl ?_⟩
    have hu' : (u : K) = z := hu
    rw [← h, hu', mul_comm]
  · obtain ⟨b, c, hc, h⟩ := key u
    refine ⟨b, c, hc, Or.inr ?_⟩
    have hu' : (u : K) = z⁻¹ := hu
    rw [← h, hu', ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

theorem integral_mem {A Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω] (O : ValuationSubring Ω)
    (hA : ∀ a : A, algebraMap A Ω a ∈ O) {x : Ω} (hx : IsIntegral A x) : x ∈ O := by
  let _ : Algebra A O := ((algebraMap A Ω).codRestrict O.toSubring hA).toAlgebra
  have : @IsScalarTower A O Ω _ _ _ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hx' : IsIntegral O x := hx.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx'
  rw [← hy]; exact y.2

theorem nonunits_mul {Ω : Type*} [Field Ω] (O : ValuationSubring Ω) {z b : Ω} (hz : z ∈ O)
    (hb : b ∈ O.nonunits) : z * b ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at *
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff z).2 hz)) hb

section
variable {A F Ω : Type*} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F] [Field Ω] [Algebra F Ω] [Algebra A Ω] [IsScalarTower A F Ω] [CharZero F]
  [Algebra.IsAlgebraic F Ω]

variable (F) in
include F in
theorem frac_of_mem (O : ValuationSubring Ω) (hA : ∀ a : A, algebraMap A Ω a ∈ O) (a₀ : A)
    (ha₀ : a₀ ≠ 0) (hm : algebraMap A Ω a₀ ∈ O.nonunits) {z : Ω} (hz : z ∈ O) :
    ∃ b c : Ω, IsIntegral A b ∧ IsIntegral A c ∧ c ∉ O.nonunits ∧ c * z = b := by
  let K := F⟮z⟯
  have hzi : IsIntegral F z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have : FiniteDimensional F K := IntermediateField.adjoin.finiteDimensional hzi
  let C := integralClosure A K
  have : IsIntegralClosure C A K := integralClosure.isIntegralClosure A K
  have : IsFractionRing C K := integralClosure.isFractionRing_of_finite_extension F K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain A F K
  have : IsScalarTower A K Ω := .of_algebraMap_eq (fun a => rfl)
  have hint : ∀ c : C, IsIntegral A ((c : K) : Ω) := fun c =>
    c.2.map (IsScalarTower.toAlgHom A K Ω)
  let ι : C →+* O := ((algebraMap K Ω).comp (algebraMap C K)).codRestrict O.toSubring
    (fun c => integral_mem O hA (hint c))
  let P : Ideal C := (IsLocalRing.maximalIdeal O).comap ι
  have hP : ∀ c : C, c ∈ P ↔ ((c : K) : Ω) ∈ O.nonunits := fun c => by
    rw [Ideal.mem_comap]
    exact (ValuationSubring.coe_mem_nonunits_iff (a := ι c)).symm
  have hP0 : P ≠ ⊥ := by
    intro h
    have h1 : algebraMap A C a₀ ∈ P := (hP _).2 hm
    rw [h, Ideal.mem_bot] at h1
    have h2 : algebraMap A Ω a₀ = 0 := congrArg (fun c : C => ((c : K) : Ω)) h1
    rw [IsScalarTower.algebraMap_apply A F Ω, map_eq_zero] at h2
    exact ha₀ (IsFractionRing.injective A F (by simpa using h2))
  obtain ⟨b, c, hc, h⟩ := frac_core P hP0 (⟨z, IntermediateField.mem_adjoin_simple_self F z⟩ : K)
  rw [hP] at hc
  rcases h with h | h
  · exact ⟨b, c, hint b, hint c, hc, congrArg (algebraMap K Ω) h⟩
  · refine ⟨c, b, hint c, hint b, ?_, ?_⟩
    · intro hb
      apply hc
      have h2 : ((c : K) : Ω) = z * ((b : K) : Ω) := congrArg (algebraMap K Ω) h
      rw [h2]
      exact nonunits_mul O hz hb
    · have h2 : ((c : K) : Ω) = z * ((b : K) : Ω) := congrArg (algebraMap K Ω) h
      rw [h2, mul_comm]

variable (F) in
include F in
theorem half_map (O O' : ValuationSubring Ω) (hA : ∀ a : A, algebraMap A Ω a ∈ O)
    (hA' : ∀ a : A, algebraMap A Ω a ∈ O') (a₀ : A)
    (ha₀ : a₀ ≠ 0) (hm : algebraMap A Ω a₀ ∈ O.nonunits) (g : Ω ≃ₐ[F] Ω)
    (hg' : ∀ b, IsIntegral A b → g b ∈ O'.nonunits → b ∈ O.nonunits) {z : Ω} (hz : z ∈ O) :
    g z ∈ O' := by
  obtain ⟨b, c, hb, hc, hc', h⟩ := frac_of_mem F O hA a₀ ha₀ hm hz
  have hint : ∀ {x : Ω}, IsIntegral A x → IsIntegral A (g x) := fun hx =>
    hx.map ((g : Ω →ₐ[F] Ω).restrictScalars A)
  have h1 : g c ∉ O'.nonunits := fun h' => hc' (hg' c hc h')
  have h2 : g c ∈ O' := integral_mem O' hA' (hint hc)
  have h3 : g b ∈ O' := integral_mem O' hA' (hint hb)
  have h4 : (g c)⁻¹ ∈ O' := by
    by_contra h5
    apply h1
    rw [ValuationSubring.mem_nonunits_iff_or]
    right
    exact h5
  have hc0 : g c ≠ 0 := fun h0 => h1 (h0 ▸ O'.nonunits.zero_mem)
  have : g z = (g c)⁻¹ * g b := by
    rw [← h, map_mul]; field_simp
  rw [this]
  exact O'.mul_mem _ _ h4 h3

variable [IsGalois F Ω]

variable (A) in
theorem isInvariant_aux (b : Ω) (hb : IsIntegral A b) (hf : ∀ g : Ω ≃ₐ[F] Ω, g b = b) :
    ∃ a : A, algebraMap A Ω a = b := by
  have h1 : b ∈ (⊥ : IntermediateField F Ω) := by
    rw [← InfiniteGalois.fixedField_bot, IntermediateField.mem_fixedField_iff]
    exact fun g _ => hf g
  obtain ⟨x, rfl⟩ := IntermediateField.mem_bot.1 h1
  have h2 : IsIntegral A x := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F Ω).injective).1 hb
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  exact ⟨a, IsScalarTower.algebraMap_apply A F Ω a⟩

variable (F) in
include F in
theorem conj_prime (O O' : ValuationSubring Ω) (hA : ∀ a : A, algebraMap A Ω a ∈ O)
    (hA' : ∀ a : A, algebraMap A Ω a ∈ O')
    (hOO' : ∀ a : A, algebraMap A Ω a ∈ O.nonunits ↔ algebraMap A Ω a ∈ O'.nonunits) :
    ∃ g : Ω ≃ₐ[F] Ω, ∀ b, IsIntegral A b → (b ∈ O.nonunits ↔ g b ∈ O'.nonunits) := by
  let B := integralClosure A Ω
  let _ := IsIntegralClosure.MulSemiringAction A F Ω B
  have hsm : ∀ (g : Ω ≃ₐ[F] Ω) (b : B), ((g • b : B) : Ω) = g b := fun g b =>
    algebraMap_galRestrictHom_apply A F Ω B g b
  have : Algebra.IsInvariant A B (Ω ≃ₐ[F] Ω) := ⟨fun b hb => by
    obtain ⟨a, ha⟩ := isInvariant_aux (F := F) (Ω := Ω) A (b : Ω) b.2 (fun g => by
      rw [← hsm, hb])
    exact ⟨a, Subtype.ext ha⟩⟩
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[F] Ω) B := ⟨by
    refine continuous_prod_of_discrete_right.2 (fun b => ?_)
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_exists_open]
    intro g₀
    refine ⟨(fun g => g₀⁻¹ * g) ⁻¹' (MulAction.stabilizer (Ω ≃ₐ[F] Ω) (b : Ω)),
      (stabilizer_isOpen_of_isIntegral (b : Ω)).preimage
        (continuous_const.mul continuous_id), by simp, ?_⟩
    intro g hg
    apply Subtype.ext
    have h1 : (g₀⁻¹ * g) (b : Ω) = b := hg
    show ((g • b : B) : Ω) = ((g₀ • b : B) : Ω)
    have h2 : g (b : Ω) = g₀ (b : Ω) := by
      have := congrArg g₀ h1
      simpa using this
    rw [hsm, hsm, h2]⟩
  have : TotallyDisconnectedSpace (Ω ≃ₐ[F] Ω) := inferInstance
  have : SMulCommClass (Ω ≃ₐ[F] Ω) A B := ⟨fun g a b => by
    apply Subtype.ext
    show ((g • (a • b) : B) : Ω) = ((a • (g • b) : B) : Ω)
    rw [hsm, Subalgebra.coe_smul, Subalgebra.coe_smul, hsm, Algebra.smul_def, Algebra.smul_def,
      map_mul, IsScalarTower.algebraMap_apply A F Ω, AlgEquiv.commutes]⟩
  let idl : ∀ (O : ValuationSubring Ω), (∀ a : A, algebraMap A Ω a ∈ O) → Ideal B := fun O h =>
    (IsLocalRing.maximalIdeal O).comap
      ((algebraMap B Ω).codRestrict O.toSubring (fun b => integral_mem O h (x := (b : Ω)) b.2))
  have hmem : ∀ O h (b : B), b ∈ idl O h ↔ (b : Ω) ∈ O.nonunits := fun O h b => by
    rw [Ideal.mem_comap]
    exact (ValuationSubring.coe_mem_nonunits_iff (a := _)).symm
  have hunder : ∀ O h (a : A), a ∈ (idl O h).under A ↔ algebraMap A Ω a ∈ O.nonunits :=
    fun O h a => hmem O h (algebraMap A B a)
  have : (idl O hA).IsPrime := Ideal.comap_isPrime _ _
  have : (idl O' hA').IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A)
    (G := Ω ≃ₐ[F] Ω) (idl O hA) (idl O' hA') (by
      ext a
      rw [hunder O hA, hunder O' hA']
      exact hOO' a)
  refine ⟨g, fun b hb => ?_⟩
  have := Ideal.smul_mem_pointwise_smul_iff (a := g) (S := idl O hA) (x := (⟨b, hb⟩ : B))
  rw [← hg, hmem O' hA', hmem O hA, hsm] at this
  exact this.symm

variable (F) in
include F in
theorem conj_places (O O' : ValuationSubring Ω) (hA : ∀ a : A, algebraMap A Ω a ∈ O)
    (hA' : ∀ a : A, algebraMap A Ω a ∈ O')
    (hOO' : ∀ a : A, algebraMap A Ω a ∈ O.nonunits ↔ algebraMap A Ω a ∈ O'.nonunits) (a₀ : A)
    (ha₀ : a₀ ≠ 0) (hm : algebraMap A Ω a₀ ∈ O.nonunits) :
    ∃ g : Ω ≃ₐ[F] Ω, ∀ z, z ∈ O ↔ g z ∈ O' := by
  obtain ⟨g, hg⟩ := conj_prime F O O' hA hA' hOO'
  refine ⟨g, fun z => ⟨half_map F O O' hA hA' a₀ ha₀ hm g (fun b hb h => (hg b hb).2 h),
    fun hz => ?_⟩⟩
  have := half_map F O' O hA' hA a₀ ha₀ ((hOO' a₀).1 hm) g.symm (fun b hb h => by
    have h2 := (hg _ (hb.map ((g.symm : Ω →ₐ[F] Ω).restrictScalars A))).1 h
    simpa using h2) hz
  simpa using this

end

end DworkFamily.M.KummerLagrangeResolvent
end
end
section

noncomputable section
namespace DworkFamily.M.KummerLagrangeResolvent
open Polynomial IntermediateField algebraAdjoinAdjoin

section
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

theorem aeval_mem (O : ValuationSubring Ω) (hk : ∀ c : k, algebraMap k Ω c ∈ O) {s : Ω}
    (hs : s ∈ O) (p : k[X]) : aeval s p ∈ O := by
  rw [aeval_eq_sum_range]
  refine O.toSubring.sum_mem (fun i _ => ?_)
  rw [Algebra.smul_def]
  exact O.mul_mem _ _ (hk _) (O.pow_mem hs i)

theorem const_nonunit (O : ValuationSubring Ω) (hk : ∀ c : k, algebraMap k Ω c ∈ O) {c : k}
    (h : algebraMap k Ω c ∈ O.nonunits) : c = 0 := by
  by_contra hc
  rcases O.mem_nonunits_iff_or.1 h with h | h
  · exact hc ((map_eq_zero _).1 h)
  · exact h (by rw [← map_inv₀]; exact hk _)

theorem aeval_decomp (s : Ω) (p : k[X]) :
    aeval s p = aeval s (divX p) * s + algebraMap k Ω (p.coeff 0) := by
  conv_lhs => rw [← divX_mul_X_add p]
  simp

theorem nonunit_iff (O : ValuationSubring Ω) (hk : ∀ c : k, algebraMap k Ω c ∈ O) {s : Ω}
    (hs : s ∈ O.nonunits) (p : k[X]) : aeval s p ∈ O.nonunits ↔ p.coeff 0 = 0 := by
  have hs' : s ∈ O := O.nonunits_subset hs
  have h1 := nonunits_mul O (aeval_mem O hk hs' (divX p)) hs
  constructor
  · intro h
    apply const_nonunit O hk
    have : algebraMap k Ω (p.coeff 0) = aeval s p - aeval s (divX p) * s := by
      rw [aeval_decomp s p]; simp
    rw [this]
    exact O.nonunits.sub_mem h h1
  · intro h
    rw [aeval_decomp s p, h, map_zero, add_zero]
    exact h1

variable [CharZero k] [IsAlgClosed Ω]

theorem galois_of {F : Type*} [Field F] [CharZero F] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] : IsGalois F Ω :=
  have : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  have : Normal F Ω := IsAlgClosure.normal F Ω
  { }

omit [CharZero k] [IsAlgClosed Ω] in
theorem isDedekindDomain_adjoin_of_transcendental₂ (s : Ω) (ht : Transcendental k s) : IsDedekindDomain (Algebra.adjoin k {s}) := by
  have : IsPrincipalIdealRing (Algebra.adjoin k {s}) :=
    IsPrincipalIdealRing.of_surjective
      (Polynomial.algEquivOfTranscendental k s ht).toRingEquiv.toRingHom
      (Polynomial.algEquivOfTranscendental k s ht).surjective
  infer_instance

omit [CharZero k] [IsAlgClosed Ω] in
theorem adj_aeval {s : Ω} (a : Algebra.adjoin k {s}) : ∃ p : k[X], (a : Ω) = aeval s p := by
  have h : (a : Ω) ∈ (aeval s : k[X] →ₐ[k] Ω).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact a.2
  obtain ⟨p, hp⟩ := h
  exact ⟨p, hp.symm⟩

theorem conj_k (s : Ω) (ht : Transcendental k s) [Algebra.IsAlgebraic k⟮s⟯ Ω]
    (O O' : ValuationSubring Ω) (hk : ∀ c : k, algebraMap k Ω c ∈ O)
    (hk' : ∀ c : k, algebraMap k Ω c ∈ O') (hs : s ∈ O.nonunits) (hs' : s ∈ O'.nonunits) :
    ∃ g : Ω ≃ₐ[k⟮s⟯] Ω, ∀ z, z ∈ O ↔ g z ∈ O' := by
  have := isDedekindDomain_adjoin_of_transcendental₂ s ht
  have : IsGalois k⟮s⟯ Ω := galois_of
  let A := Algebra.adjoin k {s}
  have hA : ∀ (O : ValuationSubring Ω), (∀ c : k, algebraMap k Ω c ∈ O) → s ∈ O.nonunits →
      ∀ a : A, algebraMap A Ω a ∈ O := fun O hk hs a => by
    obtain ⟨p, hp⟩ := adj_aeval a
    show (a : Ω) ∈ O
    rw [hp]; exact aeval_mem O hk (O.nonunits_subset hs) p
  refine conj_places k⟮s⟯ (A := A) O O' (hA O hk hs) (hA O' hk' hs') (fun a => ?_)
    ⟨s, Algebra.self_mem_adjoin_singleton k s⟩ ?_ hs
  · obtain ⟨p, hp⟩ := adj_aeval a
    show (a : Ω) ∈ _ ↔ (a : Ω) ∈ _
    rw [hp, nonunit_iff O hk hs, nonunit_iff O' hk' hs']
  · intro h
    have h2 : s = 0 := congrArg Subtype.val h
    exact ht (h2 ▸ isAlgebraic_zero)

omit [CharZero k] [IsAlgClosed Ω] in
theorem int_res [IsAlgClosed k] (O : ValuationSubring Ω) (hk : ∀ c : k, algebraMap k Ω c ∈ O)
    {s : Ω} (ht : Transcendental k s) (hs : s ∈ O.nonunits) {x : Ω}
    (hx : IsIntegral (Algebra.adjoin k {s}) x) : ∃ c : k, x - algebraMap k Ω c ∈ O.nonunits := by
  let A := Algebra.adjoin k {s}
  have hA : ∀ a : A, algebraMap A Ω a ∈ O := fun a => by
    obtain ⟨p, hp⟩ := adj_aeval a
    show (a : Ω) ∈ O
    rw [hp]; exact aeval_mem O hk (O.nonunits_subset hs) p
  let e := Polynomial.algEquivOfTranscendental k s ht
  let φ : A →+* k := (evalRingHom 0).comp (e.symm : A →+* k[X])
  let jO : k →+* O := (algebraMap k Ω).codRestrict O.toSubring hk
  let jA : A →+* O := (algebraMap A Ω).codRestrict O.toSubring hA
  let res := IsLocalRing.residue O
  have hφ : ∀ a : A, (a : Ω) - algebraMap k Ω (φ a) ∈ O.nonunits := fun a => by
    obtain ⟨p, hp⟩ : ∃ p, e.symm a = p := ⟨_, rfl⟩
    have h1 : (a : Ω) = aeval s p := by
      have h0 : a = e p := by rw [← hp, e.apply_symm_apply]
      rw [h0, Polynomial.algEquivOfTranscendental_apply]
      exact (Polynomial.aeval_algHom_apply A.val (⟨s, Algebra.self_mem_adjoin_singleton k s⟩ : A) p).symm
    have h2 : φ a = p.coeff 0 := by
      simp [φ, coeff_zero_eq_eval_zero, hp]
    have h3 : (a : Ω) - algebraMap k Ω (φ a) = aeval s (divX p) * s := by
      rw [h1, h2, aeval_decomp s p]; ring
    rw [h3]
    exact nonunits_mul O (aeval_mem O hk (O.nonunits_subset hs) _) hs
  have hρ : res.comp jA = (res.comp jO).comp φ := by
    ext a
    apply (Ideal.Quotient.eq).2
    exact ValuationSubring.coe_mem_nonunits_iff.1 (hφ a)
  obtain ⟨q, hq, h0⟩ := hx
  let x' : O := ⟨x, integral_mem O hA ⟨q, hq, h0⟩⟩
  have h1 : eval₂ jA x' q = 0 := by
    apply Subtype.ext
    have := hom_eval₂ q jA O.subtype x'
    exact this.trans h0
  have h2 : eval₂ (res.comp jA) (res x') q = 0 := by
    rw [← hom_eval₂, h1, map_zero]
  rw [hρ, ← eval₂_map (p := q) (f := φ) (g := res.comp jO)] at h2
  have hr : (q.map φ).Monic := hq.map φ
  have hr2 : ((q.map φ).map (res.comp jO)).Monic := hr.map _
  have h3 : res x' ∈ ((q.map φ).map (res.comp jO)).roots := by
    rw [mem_roots hr2.ne_zero, IsRoot.def, eval_map]
    exact h2
  rw [Splits.roots_map (IsAlgClosed.splits _)] at h3
  obtain ⟨c, -, hc⟩ := Multiset.mem_map.1 h3
  refine ⟨c, ?_⟩
  have h4 : x' - jO c ∈ IsLocalRing.maximalIdeal O := by
    apply (Ideal.Quotient.eq).1
    exact hc.symm
  exact ValuationSubring.coe_mem_nonunits_iff.2 h4

theorem residue_k [IsAlgClosed k] (s : Ω) (ht : Transcendental k s) [Algebra.IsAlgebraic k⟮s⟯ Ω]
    (O : ValuationSubring Ω) (hk : ∀ c : k, algebraMap k Ω c ∈ O) (hs : s ∈ O.nonunits) {z : Ω}
    (hz : z ∈ O) : ∃ c : k, z - algebraMap k Ω c ∈ O.nonunits := by
  have := isDedekindDomain_adjoin_of_transcendental₂ s ht
  let A := Algebra.adjoin k {s}
  have hA : ∀ a : A, algebraMap A Ω a ∈ O := fun a => by
    obtain ⟨p, hp⟩ := adj_aeval a
    show (a : Ω) ∈ O
    rw [hp]; exact aeval_mem O hk (O.nonunits_subset hs) p
  obtain ⟨b, c, hb, hc, hc', h⟩ := frac_of_mem k⟮s⟯ (A := A) O hA
    ⟨s, Algebra.self_mem_adjoin_singleton k s⟩ (fun h => ht (by
      have h2 : s = 0 := congrArg Subtype.val h
      exact h2 ▸ isAlgebraic_zero)) hs hz
  obtain ⟨b₀, hb₀⟩ := int_res O hk ht hs hb
  obtain ⟨c₀, hc₀⟩ := int_res O hk ht hs hc
  have hc0 : c₀ ≠ 0 := fun h0 => hc' (by simpa [h0] using hc₀)
  have hcO : c ∈ O := integral_mem O hA hc
  have hci : c⁻¹ ∈ O := by
    by_contra h5
    exact hc' (O.mem_nonunits_iff_or.2 (Or.inr h5))
  have hcn : c ≠ 0 := fun h0 => hc' (h0 ▸ O.nonunits.zero_mem)
  refine ⟨b₀ / c₀, ?_⟩
  have hcc : algebraMap k Ω c₀ ≠ 0 := by simpa using hc0
  have e : z - algebraMap k Ω (b₀ / c₀) = c⁻¹ * ((b - algebraMap k Ω b₀) -
      algebraMap k Ω (b₀ / c₀) * (c - algebraMap k Ω c₀)) := by
    rw [← h, map_div₀]
    field_simp
    ring
  rw [e]
  exact nonunits_mul O hci (O.nonunits.sub_mem hb₀ (nonunits_mul O (hk _) hc₀))

theorem inertia_of_stab [IsAlgClosed k] (s : Ω) (ht : Transcendental k s)
    [Algebra.IsAlgebraic k⟮s⟯ Ω]
    (O : ValuationSubring Ω) (hk : ∀ c : k, algebraMap k Ω c ∈ O) (hs : s ∈ O.nonunits)
    (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, g z ∈ O ↔ z ∈ O) {z : Ω} (hz : z ∈ O) :
    g z - z ∈ O.nonunits := by
  obtain ⟨c, hc⟩ := residue_k s ht O hk hs hz
  have h1 : g (z - algebraMap k Ω c) ∈ O.nonunits := by
    rcases O.mem_nonunits_iff_or.1 hc with h | h
    · rw [h, map_zero]; exact O.nonunits.zero_mem
    · refine O.mem_nonunits_iff_or.2 (Or.inr ?_)
      rw [← map_inv₀, hg]
      exact h
  have : g z - z = g (z - algebraMap k Ω c) - (z - algebraMap k Ω c) := by
    simp
  rw [this]
  exact O.nonunits.sub_mem h1 hc

end
end DworkFamily.M.KummerLagrangeResolvent
end
end
