import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.PlaceCycle
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.EqualIndex
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.Sieve.Basic
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.Part01
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RepartitionsMonotone
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.OneStepUp
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ}

theorem card_eq_card_residueField_pow_length {R M : Type} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] (h : IsFiniteLength R M) :
    Nat.card M = Nat.card (IsLocalRing.ResidueField R) ^ (Module.length R M).toNat := by
  induction h with
  | of_subsingleton => rw [Module.length_eq_zero]; simp
  | @of_simple_quotient M _ _ N hs hN ih =>
    rw [Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective (LinearMap.exact_subtype_mkQ N),
      Module.length_eq_one R (M ⧸ N), ENat.toNat_add (Module.length_ne_top_iff.2 hN) (by simp), pow_add, ← ih, Submodule.card_eq_card_quotient_mul_card N]
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 hs
    obtain rfl := IsLocalRing.eq_maximalIdeal hI
    rw [Nat.card_congr e.toEquiv]; simp; exact Or.inl rfl

theorem mem_kx_of_isIntegralAtPlace_of_det {V : P ka K} {g : GL (Fin k) K} (H : IsIntegralMatrixAtPlace V g) (hd : V.1.valuation g.val.det = 1) : g ∈ Kx k V := by
  let U : Matrix (Fin k) (Fin k) V.1 := fun a b => ⟨_, H a b⟩
  have h1 : (U.det : K) = g.val.det := V.1.subtype.map_det U
  obtain ⟨u, hu⟩ : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, V.1.valuation_eq_one_iff, h1, hd]
  exact ⟨u, Units.ext (by ext a b; simp [hu, U])⟩

theorem det_order_nonneg_of_isIntegralAtPlace {V : P ka K} {g : GL (Fin k) K} (H : IsIntegralMatrixAtPlace V g) {t} (ht : B.IsUnif V t) {r : ℤ}
    (hr : V.1.valuation g.val.det = V.1.valuation t ^ r) : 0 ≤ r := by
  let U : Matrix (Fin k) (Fin k) V.1 := fun a b => ⟨_, H a b⟩
  have h1 : (U.det : K) = g.val.det := V.1.subtype.map_det U
  rw [← PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff ht, ← hr, ← h1, zpow_zero]; exact V.1.valuation_le_one _

theorem columnLattice_relIndex [Finite ka] (hF : B.IsFunField ka K) {V : P ka K} {g h : GL (Fin k) K} {t : K} (ht : B.IsUnif V t) (H : IsIntegralMatrixAtPlace V (g⁻¹ * h)) (r : ℤ)
    (hr : V.1.valuation (g⁻¹ * h).val.det = V.1.valuation t ^ r) :
    (ColumnLattice V h).toAddSubgroup.relIndex (ColumnLattice V g).toAddSubgroup = Nat.card ka ^ (r.toNat * V.deg) := by
  by_cases h0 : r = 0
  · subst h0
    rw [columnLattice_eq_of_inv_mul_mem (mem_kx_of_isIntegralAtPlace_of_det H (by simpa using hr))]; simp
  have h1 := length_columnLattice_quotient_eq hF ht H r hr
  have h2 := card_eq_card_residueField_pow_length (Module.length_ne_top_iff.1 fun e => h0 (by rw [← h1, e]; rfl))
  rw [ResidueFieldCardPowDegree.card_res hF, ← pow_mul, mul_comm] at h2
  rw [← h1, Int.toNat_natCast, ← h2]; rfl

theorem exists_divisor_bounding_adeles (hF : B.IsFunField ka K) {I : Type} [Fintype I] (a : I → P ka K → K) (h : {V | ∃ i, a i V ∉ V.1}.Finite) :
    ∃ D : B.HDiv ka K, ∀ i, a i ∈ PadicSections.K.RrA D := by
  have : ∀ (V : P ka K) (y : K), ∃ n : ℕ, (y ∈ V.1 → n = 0) ∧ ∀ t, B.IsUnif V t → V.1.valuation y ≤ V.1.valuation t ^ (-(n : ℤ)) := fun V y => by
    by_cases hy : y ∈ V.1
    · exact ⟨0, fun _ => rfl, fun t _ => by simpa using (V.1.valuation_le_one_iff _).2 hy⟩
    obtain ⟨n, hn⟩ := IdeleDivisorExistence.ord_ex hF V y (by rintro rfl; exact hy (zero_mem _))
    exact ⟨n.natAbs, fun e => (hy e).elim, fun t ht => by rw [hn t ht, PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff ht]; omega⟩
  choose n h1 h2 using this
  refine ⟨Finsupp.ofSupportFinite (fun V => ((∑ i, n V (a i V) : ℕ) : ℤ)) (h.subset fun V hV => ?_), fun i V t ht => (h2 V _ t ht).trans ?_⟩
  · by_contra e
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at e
    exact hV (by simp [h1 V _ (e _)])
  · rw [PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff ht, Finsupp.ofSupportFinite_coe]
    have := Finset.single_le_sum (f := fun i => n V (a i V)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    beta_reduce at *
    omega

theorem mem_rrAA_of_finite_nonintegral (hF : B.IsFunField ka K) (a : P ka K → K) (h : {V | a V ∉ V.1}.Finite) : a ∈ PadicSections.K.RepartitionSpace ka K := by
  obtain ⟨D, hD⟩ := exists_divisor_bounding_adeles hF (fun _ : Unit => a) (by simpa using h)
  exact PadicSections.K.mem_repartitionSpace_of_mem_repartitions (hD ())

theorem isAdelicFamily_inv₂ {g : Fam ka K k} (h : IsAdelicFamily g) : IsAdelicFamily g⁻¹ := Set.Finite.subset h fun V hV H => hV (inv_mem H)

theorem adelic_strong_approximation [Finite ka] (hF : B.IsFunField ka K) (V₀ : P ka K) (D : B.HDiv ka K) (r : P ka K → K) (hr : {V | r V ∉ V.1}.Finite) :
    ∃ y : K, ∀ V ≠ V₀, ∀ t, B.IsUnif V t → V.1.valuation (r V - y) ≤ V.1.valuation t ^ D V := by
  obtain ⟨gen, K0, om, hW⟩ := FunctionFieldLFunctionRoots.weilDifferentialExists_holds FunctionFieldLFunctionRoots.base_holds ka K hF
  have h1 := ((FunctionFieldLFunctionRoots.base_holds ka K hF).2.2.2.2.2.2.1 V₀).1
  obtain ⟨f, hf⟩ := (hW.2.2.2.2.2.2.1 (Finsupp.single V₀ (|K0.deg + D.deg| + 1) - D) r (mem_rrAA_of_finite_nonintegral hF r hr)).2 fun a ha => by
    rw [PrincipalDivisorDegreeZero₃.riemannRochSpace_eq_bot_of_deg_neg₄ hF] at ha
    · rw [(Submodule.mem_bot _).1 ha]; simp
    rw [FunctionFieldLFunctionRoots.divisor_deg_sub₇, FunctionFieldLFunctionRoots.divisor_deg_sub₇, FunctionFieldLFunctionRoots.divisor_deg_single₆]
    have := le_abs_self (K0.deg + D.deg)
    have h2 : (1 : ℤ) ≤ V₀.deg := by exact_mod_cast h1
    nlinarith [abs_nonneg (K0.deg + D.deg)]
  refine ⟨f, fun V hV t ht => ?_⟩
  simpa [Finsupp.single_eq_of_ne hV, PadicSections.K.PrincipalRepartition] using hf V t ht

theorem strong_approximation_columnLattice [Finite ka] (hF : B.IsFunField ka K) (V₀ : P ka K) {g : Bool → Fam ka K k} (hg : ∀ b, IsAdelicFamily (g b)) (V₁ : P ka K) (r : Fin k → K) :
    ∃ v : Fin k → K, ∀ b, ∀ V ≠ V₀, (if V = V₁ then r else 0) - v ∈ ColumnLattice V (g b V) := by
  obtain ⟨D, hD⟩ := exists_divisor_bounding_adeles hF (fun (i : Bool × Fin k × Fin k) V => (g i.1 V)⁻¹.val i.2.1 i.2.2)
    (Set.Finite.subset (Set.finite_iUnion hg) fun V ⟨i, hi⟩ => Set.mem_iUnion.2 ⟨i.1, fun H => hi ((mem_kx_iff_isIntegralAtPlace.1 H).2 _ _)⟩)
  choose v hv using fun i => adelic_strong_approximation hF V₀ D (fun V => (if V = V₁ then r else 0) i)
    ((Set.finite_singleton V₁).subset fun V hV => by by_contra e; exact hV (by rw [if_neg (show V ≠ V₁ from e)]; exact zero_mem _))
  refine ⟨v, fun b V hV i => ?_⟩
  rw [mulVec, dotProduct]
  refine sum_mem fun j _ => ?_
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ hF V
  rw [← V.1.valuation_le_one_iff, map_mul]
  refine (mul_le_mul' (hD (b, i, j) V t ht) (hv j V hV t ht)).trans ?_
  rw [← zpow_add₀ (FunctionFieldLFunctionRoots.valuation_pos_of_isUnif₇ ht).ne']; simp

theorem finite_places_not_mem₅ [Finite ka] (hF : B.IsFunField ka K) (a : K) : {V : P ka K | a ∉ V.1}.Finite := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨D, hD⟩ := (FunctionFieldLFunctionRoots.base_holds ka K hF).2.2.2.2.1 a ha
  refine D.support.finite_toSet.subset fun V hV => by_contra fun e => hV ?_
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ hF V
  rw [← V.1.valuation_le_one_iff, hD V t ht, show D V = 0 by simpa using e]; simp

theorem isAdelicFamily_const [Finite ka] (hF : B.IsFunField ka K) (γ : GL (Fin k) K) : IsAdelicFamily (cst γ : Fam ka K k) := by
  have : ∀ γ : GL (Fin k) K, {V : P ka K | ¬ IsIntegralMatrixAtPlace V γ}.Finite := fun γ =>
    (Set.finite_iUnion fun i : Fin k × Fin k => finite_places_not_mem₅ hF (γ.val i.1 i.2)).subset fun V hV => by simpa [IsIntegralMatrixAtPlace] using hV
  refine ((this γ).union (this γ⁻¹)).subset fun V hV => not_and_or.1 fun e => hV (mem_kx_iff_isIntegralAtPlace.2 e)

theorem exists_isDeg (hF : B.IsFunField ka K) {g : Fam ka K k} (hg : IsAdelicFamily g) : ∃ d, IsDeg g d := by
  obtain ⟨D, hD⟩ := IdeleDivisorExistence.idDiv hF ⟨_, B2.detFamily_mem_ideles hg⟩
  exact ⟨_, D, rfl, hD⟩

theorem isDeg_mul {g h : Fam ka K k} {d e : ℤ} (hg : IsDeg g d) (hh : IsDeg h e) : IsDeg (g * h) (d + e) := by
  obtain ⟨D, rfl, hD⟩ := hg
  obtain ⟨E, rfl, hE⟩ := hh
  exact ⟨D + E, FunctionFieldLFunctionRoots.divisor_deg_add₇ _ _, fun V t ht => by
    rw [Pi.mul_apply, Units.val_mul, det_mul, map_mul, hD V t ht, hE V t ht, Finsupp.add_apply, zpow_add₀ (FunctionFieldLFunctionRoots.valuation_pos_of_isUnif₇ ht).ne']⟩

theorem isDeg_unique (hF : B.IsFunField ka K) {g : Fam ka K k} {d e : ℤ} (hg : IsDeg g d) (hh : IsDeg g e) : d = e := by
  obtain ⟨D, rfl, hD⟩ := hg
  obtain ⟨E, rfl, hE⟩ := hh
  congr 1; ext V
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ hF V
  rw [← PrincipalDivisorDegreeZero₃.valuation_unif_zpow_eq_zpow_iff ht, ← hD V t ht, hE V t ht]

theorem isDeg_cst_zero [Finite ka] (hF : B.IsFunField ka K) (γ : GL (Fin k) K) : IsDeg (cst γ : Fam ka K k) 0 := by
  have ha := (Matrix.isUnits_det_units γ).ne_zero
  obtain ⟨D, hD⟩ := (FunctionFieldLFunctionRoots.base_holds ka K hF).2.2.2.2.1 _ ha
  exact ⟨D, PrincipalDivisorDegreeZero₃.deg_zero hF _ D ha hD, hD⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
