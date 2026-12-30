import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.SatakeAtPlace
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.WeakApproximation
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.IdeleDivisor
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
variable {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K} {X : Ce ka K}
open DegreeCharacterDensity AutomorphismDegreeMod ResiduePowerAction

theorem nonempty_algClosure_algEquiv (hX : X.IsValidConstantExtension) : Nonempty (Cl X.L ≃ₐ[K] Cl K) := by
  have := hX.1
  have : Algebra.IsIntegral K X.L := ⟨fun a => by
    have h : Algebra.adjoin K (Set.range (algebraMap X.kb X.L)) ≤ integralClosure K X.L := Algebra.adjoin_le (by
      rintro _ ⟨c, rfl⟩
      by_cases hc : c = 0
      · subst hc; rw [map_zero]; exact zero_mem _
      · obtain ⟨n, hn, e⟩ := (isOfFinOrder_of_finite (Units.mk0 c hc)).exists_pow_eq_one
        refine IsIntegral.of_pow hn ?_
        rw [← map_pow, show c ^ n = 1 from congrArg Units.val e, map_one]; exact isIntegral_one)
    exact h (hX.2.2.2.2.2.2 ▸ Algebra.mem_top)⟩
  have : IsAlgClosure K (Cl X.L) := ⟨inferInstance, Algebra.IsAlgebraic.trans K X.L _⟩
  exact ⟨IsAlgClosure.equiv K _ _⟩

variable (e : Cl X.L ≃ₐ[K] Cl K)
def GaloisRestrictHom : GK X.L →* GK K where
  toFun g := (e.symm.trans (g.restrictScalars K)).trans e
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

theorem galoisRestrictHom_apply (g : GK X.L) (x : Cl X.L) : GaloisRestrictHom e g (e x) = e (g x) := by simp [GaloisRestrictHom]

theorem continuous_galoisRestrictHom : Continuous (GaloisRestrictHom e) := by
  apply continuous_of_continuousAt_one (GaloisRestrictHom e)
  intro U hU
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨E, hE, hsub⟩ := hU
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  let b := Module.finBasis K E
  refine ⟨IntermediateField.adjoin X.L (Set.range fun i => e.symm (b i : Cl K)), IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun g hg => hsub ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  have hlin : ((GaloisRestrictHom e g).toLinearMap.comp E.val.toLinearMap : E →ₗ[K] Cl K) = E.val.toLinearMap := b.ext fun i => by
    have := galoisRestrictHom_apply e g (e.symm (b i))
    rw [hg _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩), AlgEquiv.apply_symm_apply] at this
    exact this
  intro x hx
  exact LinearMap.congr_fun hlin ⟨x, hx⟩

theorem exists_galoisRestrictHom_eq (hX : X.IsValidConstantExtension) (γ : GK K) (h : ∀ c : X.kb, γ (e (algebraMap X.L _ (algebraMap _ X.L c))) = e (algebraMap X.L _ (algebraMap _ X.L c))) : ∃ g, GaloisRestrictHom e g = γ := by
  have h1 : ∀ a : X.L, ((e.trans γ).trans e.symm) (algebraMap X.L _ a) = algebraMap X.L _ a := fun a => by
    have ha : a ∈ Algebra.adjoin K (Set.range (algebraMap X.kb X.L)) := hX.2.2.2.2.2.2 ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨c, rfl⟩ := hx; simp only [AlgEquiv.trans_apply, h, AlgEquiv.symm_apply_apply]
    | algebraMap c => rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
    | add x y _ _ a b => rw [map_add, map_add, a, b]
    | mul x y _ _ a b => rw [map_mul, map_mul, a, b]
  refine ⟨AlgEquiv.ofRingEquiv (f := ((e.trans γ).trans e.symm).toRingEquiv) h1, ?_⟩
  ext x; simp [GaloisRestrictHom]

variable (C X) in
abbrev ExtensionChart₂ : CoordinateChart X.L := ⟨C.p, C.f * X.n, C.m, fun i => algebraMap K X.L (C.t i)⟩
instance fact_prime_extensionChart : Fact (ExtensionChart₂ C X).p.Prime := ‹_›
abbrev ComapValuationSubring (s : ValuationSubring (Cl K)) : ValuationSubring (Cl X.L) := s.comap (e : Cl X.L →+* Cl K)

theorem comapValuationSubring_surjective (s' : ValuationSubring (Cl X.L)) : ∃ s, ComapValuationSubring e s = s' := exists_valuationSubring_comap_eq₆ _ _
theorem below_comapValuationSubring_comap (s : ValuationSubring (Cl K)) : (below (ComapValuationSubring e s)).comap (algebraMap K X.L) = below s := by
  ext a; simp [below, ← IsScalarTower.algebraMap_apply]
theorem comapValuationSubring_eq_top_iff (s : ValuationSubring (Cl K)) : ComapValuationSubring e s = ⊤ ↔ s = ⊤ :=
  ⟨fun h => eq_top_iff.2 fun a _ => by simpa using (show e.symm a ∈ ComapValuationSubring e s from h ▸ trivial), fun h => by subst h; rfl⟩
theorem embedding_pow_eq_self_iff (x : Cl X.L) (n : ℕ) : e x ^ n = e x ↔ x ^ n = x := by rw [← map_pow, e.injective.eq_iff]
omit [Fact C.p.Prime] in
theorem ov_extensionChart_comap_iff (s : ValuationSubring (Cl K)) (z : Fin C.m → Cl X.L) : ValuationLiesOverPoint (ExtensionChart₂ C X) (ComapValuationSubring e s) z ↔ ValuationLiesOverPoint C s (e ∘ z) := by
  simp [ValuationLiesOverPoint, comapValuationSubring_eq_top_iff, kSet, embedding_pow_eq_self_iff, comap_valuation_lt_one_iff_map, ← IsScalarTower.algebraMap_apply]
theorem frobenius_galoisRestrictHom {p n : ℕ} (s : ValuationSubring (Cl K)) (g : GK X.L) (h : Fr p g (ComapValuationSubring e s) n) : Fr p (GaloisRestrictHom e g) s n := by
  refine ⟨h.1, fun a => ?_, fun a ha => ?_⟩ <;> obtain ⟨a, rfl⟩ := e.surjective a <;> rw [galoisRestrictHom_apply]
  · exact h.2.1 a
  · simpa [comap_valuation_lt_one_iff_map] using h.2.2 a ha
theorem inertAt_galoisRestrictHom (s : ValuationSubring (Cl K)) (g : GK X.L) (h : InertAt g (ComapValuationSubring e s)) : InertAt (GaloisRestrictHom e g) s := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩ <;> obtain ⟨a, rfl⟩ := e.surjective a <;> rw [galoisRestrictHom_apply]
  · exact h.1 a
  · simpa [comap_valuation_lt_one_iff_map] using h.2 a ha
omit [Fact C.p.Prime] in
theorem mem_xq_extensionChart_iff (n : ℕ) (z : Fin C.m → Cl X.L) : z ∈ RationalChartPoints (ExtensionChart₂ C X) {V | V.comap (algebraMap K X.L) ∈ S} n ↔ (e ∘ z) ∈ RationalChartPoints C S (X.n * n) := by
  refine and_congr ⟨fun ⟨s', a, b⟩ => ?_, fun ⟨s, a, b⟩ => ⟨_, (ov_extensionChart_comap_iff e s z).2 a, by rwa [← below_comapValuationSubring_comap e] at b⟩⟩ (by simp [Fx, embedding_pow_eq_self_iff, mul_assoc])
  obtain ⟨s, rfl⟩ := comapValuationSubring_surjective e s'
  exact ⟨s, (ov_extensionChart_comap_iff e s z).1 a, by rwa [← below_comapValuationSubring_comap e]⟩

omit e in
theorem exists_unit_mul_mem_places (hF : B.IsFunField ka K) (T : Finset (P ka K)) (V : P ka K) (a : K) (ha : a ∈ V.1) : ∃ u, V.1.valuation u = 1 ∧ ∀ W ∈ T, u ∈ W.1 ∧ u * a ∈ W.1 := by
  by_cases h0 : a = 0
  · exact ⟨1, by simp, fun W _ => by simp [h0, one_mem, zero_mem]⟩
  choose n hn using fun W => IdeleDivisorExistence.ord_ex hF W a h0
  choose t ht using fun W : P ka K => (PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF W).1
  obtain ⟨u, hu⟩ := WeakApproximationPlaces.approx hF (insert V T) (fun W => if W = V then 1 else 0) t (1 + ∑ W ∈ T, |n W|) fun W _ => (ht W).1
  have p : 0 ≤ ∑ W ∈ T, |n W| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have u1 : V.1.valuation u = 1 := by
    have := hu V (by simp)
    rw [if_pos rfl] at this
    have h2 := (this.trans ((PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff (ht V).1 _ 1).2 (by omega))).trans_lt (by rw [zpow_one]; exact (ht V).1.1)
    simpa using Valuation.map_one_add_of_lt _ h2
  refine ⟨u, u1, fun W hW => ?_⟩
  by_cases e : W = V
  · subst e
    have := (W.1.valuation_le_one_iff u).1 u1.le
    exact ⟨this, mul_mem this ha⟩
  have := hu W (by simp [hW])
  rw [if_neg e, sub_zero] at this
  have q := Finset.single_le_sum (f := fun W => |n W|) (fun _ _ => abs_nonneg _) hW
  have q2 := neg_abs_le (n W)
  rw [← W.1.valuation_le_one_iff, ← W.1.valuation_le_one_iff, ← zpow_zero (W.1.valuation (t W)), map_mul, hn W _ (ht W).1]
  refine ⟨this.trans ((PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff (ht W).1 _ _).2 (by omega)), (mul_le_mul_left this _).trans ?_⟩
  rw [← zpow_add₀ (B.Voc_unif_ne_zero W (ht W).1)]
  exact (PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff (ht W).1 _ _).2 (by linarith)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
