import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.FiniteVectorStability
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin)
open SymplecticTransfer (rt)
open RankinSelbergTheory (GF)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
section gen
variable {H : Type} [Group H] {S T : Set H}
theorem finiteUnder_mono {φ : H → ℂ} (h : IsRightTranslationFinite S φ) (s : T ⊆ S) : IsRightTranslationFinite T φ :=
  have : FiniteDimensional ℂ _ := h
  Submodule.finiteDimensional_of_le (Submodule.span_mono (Set.image_mono s))
theorem finiteUnder_map (L : (H → ℂ) →ₗ[ℂ] (H → ℂ)) {φ : H → ℂ} (h : IsRightTranslationFinite S φ)
    (c : ∀ k ∈ S, rt k (L φ) = L (rt k φ)) : IsRightTranslationFinite S (L φ) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k φ) '' S)) := h
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => rt k φ) '' S)).map L)
    (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨_, Submodule.subset_span ⟨k, hk, rfl⟩, (c k hk).symm⟩
theorem finiteUnder_add {a b : H → ℂ} (ha : IsRightTranslationFinite S a) (hb : IsRightTranslationFinite S b) : IsRightTranslationFinite S (a + b) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k a) '' S)) := ha
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k b) '' S)) := hb
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => rt k a) '' S) ⊔
    Submodule.span ℂ ((fun k => rt k b) '' S)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have e : rt k (a + b) = rt k a + rt k b := rfl
  show rt k (a + b) ∈ _
  rw [e]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, hk, rfl⟩) (Submodule.subset_span ⟨k, hk, rfl⟩)
theorem finiteUnder_smul (c : ℂ) {a : H → ℂ} (ha : IsRightTranslationFinite S a) : IsRightTranslationFinite S (c • a) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k a) '' S)) := ha
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => rt k a) '' S))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have e : rt k (c • a) = c • rt k a := rfl
  show rt k (c • a) ∈ _
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
theorem finiteUnder_zero : IsRightTranslationFinite S (0 : H → ℂ) := by
  refine Submodule.finiteDimensional_of_le (S₂ := ⊥) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact Submodule.zero_mem _
theorem finiteUnder_rightTranslate₂ {C : Subgroup H} {φ : H → ℂ} (h : IsRightTranslationFinite (C : Set H) φ) {k : H} (hk : k ∈ C) :
    IsRightTranslationFinite (C : Set H) (rt k φ) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k φ) '' (C : Set H))) := h
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => rt k φ) '' (C : Set H)))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨k', hk', rfl⟩
  refine Submodule.subset_span ⟨k' * k, mul_mem hk' hk, funext fun g => ?_⟩
  simp [rt, mul_assoc]
end gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem finiteUnder_maximalCompact {φ : Fa K n} {U : Subgroup (GF K n)} (ho : IsOpen (U : Set (GF K n))) (hU : RankinSelbergTheory.Fix U φ)
    (hk : IsRightTranslationFinite ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n) φ) : IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (GK K n)) φ := by
  obtain ⟨T, -, hT⟩ := SymplecticTransfer.cover_cosets ho (AutomorphicRepresentationsGL.Loc.Kf_compact (K := K) (ι := Fin n))
  set S := Submodule.span ℂ ((fun k => rt k φ) '' ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n)) with hS
  have : FiniteDimensional ℂ S := hk
  refine Submodule.finiteDimensional_of_le
    (S₂ := ⨆ t : T, S.map (LinearMap.funLeft ℂ ℂ (· * ((1, t.1) : GK K n)))) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk', rfl⟩
  obtain ⟨h1, h2⟩ := LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.1 hk'
  obtain ⟨t, ht, e⟩ := hT _ h2
  refine Submodule.mem_iSup_of_mem ⟨t, ht⟩ ⟨rt ((k.1, 1) : GK K n) φ,
    Submodule.subset_span ⟨_, ⟨k.1, h1, rfl⟩, rfl⟩, funext fun g => ?_⟩
  show φ (g * ((1, t) : GK K n) * ((k.1, 1) : GK K n)) = φ (g * k)
  have e1 : g * ((1, t) : GK K n) * ((k.1, 1) : GK K n) = g * ((k.1, t) : GK K n) := by
    rw [mul_assoc]; congr 1; exact Prod.ext (by simp) (by simp)
  have e2 : g * k = g * ((k.1, t) : GK K n) * ((1, t⁻¹ * k.2) : GK K n) := by
    rw [mul_assoc]; congr 1; exact Prod.ext (by simp) (by simp)
  rw [e1, e2, hU _ e]
theorem exists_open_fix_rightTranslate {φ : Fa K n} {U : Subgroup (GF K n)} (ho : IsOpen (U : Set (GF K n))) (hU : RankinSelbergTheory.Fix U φ)
    (h : GF K n) : ∃ U' : Subgroup (GF K n), IsOpen (U' : Set (GF K n)) ∧ RankinSelbergTheory.Fix U' (rt ((1, h) : GK K n) φ) := by
  refine ⟨U.comap (MulAut.conj h⁻¹).toMonoidHom, ho.preimage (f := fun u : GF K n => h⁻¹ * u * h⁻¹⁻¹) (by fun_prop), fun u hu g => ?_⟩
  have hu' : h⁻¹ * u * h ∈ U := by simpa using hu
  show φ (g * ((1, u) : GK K n) * ((1, h) : GK K n)) = φ (g * ((1, h) : GK K n))
  have e : g * ((1, u) : GK K n) * ((1, h) : GK K n) =
      g * ((1, h) : GK K n) * ((1, h⁻¹ * u * h) : GK K n) := by
    simp only [mul_assoc]; congr 1; exact Prod.ext (by simp) (by simp)
  rw [e, hU _ hu']
theorem finiteUnder_archimedean_rightTranslate {φ : Fa K n} (hk : IsRightTranslationFinite ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n) φ) (h : GF K n) :
    IsRightTranslationFinite ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n) (rt ((1, h) : GK K n) φ) := by
  refine finiteUnder_map (LinearMap.funLeft ℂ ℂ (· * ((1, h) : GK K n))) hk ?_
  rintro _ ⟨k, -, rfl⟩
  funext g
  show φ (g * ((k, 1) : GK K n) * ((1, h) : GK K n)) = φ (g * ((1, h) : GK K n) * ((k, 1) : GK K n))
  simp only [mul_assoc]; congr 2; exact Prod.ext (by simp) (by simp)
theorem mem_fin_iff (π : Cusp K (Fin n)) {φ : Fa K n} (hφ : φ ∈ π.1) : φ ∈ π.fin ↔
    (∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U φ) ∧
      IsRightTranslationFinite ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n) φ := by
  refine ⟨fun h => ⟨?_, finiteUnder_mono h.2 ?_⟩, ?_⟩
  · obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
    have kx := (D.fin_iff ⟨φ, hφ⟩).1 h
    have sm : ∀ᶠ u in 𝓝 (1 : GF K n), D.E.ρ (MonoidHom.inr _ _ u : GK K n) (D.i ⟨φ, hφ⟩) = D.i ⟨φ, hφ⟩ :=
      D.sm (LocalHarmonicAnalysis.NumberFieldFlath.flI LocalHarmonicAnalysis.NumberFieldFlath.tp) (LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.mem_nhds (one_mem _))
        (fun b hb => LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨one_mem _, hb⟩) kx
    let U : Subgroup (GF K n) :=
      { carrier := {u | rt ((1, u) : GK K n) φ = φ}
        one_mem' := funext fun g => by simp [rt, show ((1, 1) : GK K n) = 1 from rfl]
        mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => funext fun g => by
          have e : ((1, a * b) : GK K n) = (1, a) * (1, b) := by simp
          have := congrFun ha g
          have h2 := congrFun hb (g * ((1, a) : GK K n))
          simp only [rt] at this h2 ⊢
          rw [e, ← mul_assoc, h2, this]
        inv_mem' := fun {a} (ha : _ = _) => funext fun g => by
          have h2 := congrFun ha (g * ((1, a⁻¹) : GK K n))
          simp only [rt] at h2 ⊢
          rw [← h2, mul_assoc]
          simp [show ((1, 1) : GK K n) = 1 from rfl] }
    have hn : (U : Set (GF K n)) ∈ 𝓝 (1 : GF K n) := by
      filter_upwards [sm, LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.mem_nhds (one_mem _)] with u e hu
      have hk : (MonoidHom.inr _ _ u : GK K n) ∈ StandardMaximalCompactAdelic K n := LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨one_mem _, hu⟩
      have := (D.i_K hk ⟨φ, hφ⟩).trans e
      exact congrArg Subtype.val (D.inj this)
    exact ⟨U, Subgroup.isOpen_of_mem_nhds U hn, fun u hu g => congrFun hu g⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨hk, one_mem _⟩
  · rintro ⟨⟨U, ho, hU⟩, hk⟩
    exact ⟨hφ, finiteUnder_maximalCompact ho hU hk⟩
theorem coe_fin (π : Cusp K (Fin n)) : (fin π : Set (Fa K n)) = π.fin := by
  let S : Submodule ℂ (Fa K n) :=
    { carrier := π.fin
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, finiteUnder_add ha.2 hb.2⟩
      zero_mem' := ⟨zero_mem _, finiteUnder_zero⟩
      smul_mem' := fun c a ha => ⟨Submodule.smul_mem _ c ha.1, finiteUnder_smul c ha.2⟩ }
  exact congrArg (fun W : Submodule ℂ (Fa K n) => (W : Set (Fa K n))) (Submodule.span_eq S)
theorem mem_fin {π : Cusp K (Fin n)} {φ : Fa K n} : φ ∈ fin π ↔ φ ∈ π.fin := by
  rw [← SetLike.mem_coe, coe_fin]
theorem lie_mem {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} {π : Cusp K (Fin n)} (h : RamanujanSelberg.JOk j π)
    {φ : Fa K n} (hφ : φ ∈ π.fin) (X : Matrix (Fin n) (Fin n) 𝕜) : lieDerivativeAlong j X φ ∈ fin π := by
  have key : ∀ φ ∈ Submodule.span ℂ {φ | ∃ M T, IsGK M ∧ IsGKModuleMap j M π.1 T ∧ (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T},
      ∃ ψ ∈ fin π, ∀ g, HasDerivAt (fun t : ℝ => φ (g * j (matrixExpGL X t))) (ψ g) 0 := by
    intro φ h
    induction h using Submodule.span_induction with
    | mem φ h =>
      obtain ⟨M, T, hM, hT, hf, f, hfM, rfl⟩ := h
      exact ⟨T (lieDerivativeAlong (.id _) X f), mem_fin.2 (hf _ ((hM f hfM).2.2.2 X)), (hT f hfM).2.2 X⟩
    | zero => exact ⟨0, zero_mem _, fun g => hasDerivAt_const _ _⟩
    | add a b _ _ ha hb =>
      obtain ⟨p, p1, p2⟩ := ha
      obtain ⟨q, q1, q2⟩ := hb
      exact ⟨p + q, add_mem p1 q1, fun g => (p2 g).add (q2 g)⟩
    | smul c a _ ha =>
      obtain ⟨p, p1, p2⟩ := ha
      exact ⟨c • p, Submodule.smul_mem _ c p1, fun g => (p2 g).const_mul c⟩
  obtain ⟨ψ, h1, h2⟩ := key φ (h.2 hφ)
  have : lieDerivativeAlong j X φ = ψ := funext fun g => (h2 g).deriv
  rwa [this]
theorem isAdelicLieCompactSubmodule_finiteVectors (π : Cusp K (Fin n)) : IsAdelicLieCompactSubmodule (fin π) := by
  intro φ hφ
  have hf := mem_fin.1 hφ
  have J := RamanujanSelberg.jAll K n π
  refine ⟨⟨fun w X => lie_mem (J.1 w) hf X, fun w => ⟨fun X => lie_mem (J.2 w).1 hf X,
    fun X => lie_mem (J.2 w).2 hf X⟩⟩, fun k hk => ?_, fun h => ?_⟩
  · exact mem_fin.2 ⟨π.rinv _ _ hf.1, finiteUnder_rightTranslate₂ hf.2 (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨hk, one_mem _⟩)⟩
  · obtain ⟨⟨U, ho, hU⟩, hk⟩ := (mem_fin_iff π hf.1).1 hf
    exact mem_fin.2 ((mem_fin_iff π (π.rinv _ _ hf.1)).2 ⟨exists_open_fix_rightTranslate ho hU h, finiteUnder_archimedean_rightTranslate hk h⟩)
theorem fin_ne (π : Cusp K (Fin n)) : fin π ≠ ⊥ := fun e => by
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨φ, h, h0⟩ := D.ex LocalHarmonicAnalysis.NumberFieldFlath.tp
  have : φ.1 ∈ fin π := mem_fin.2 h
  rw [e, Submodule.mem_bot] at this
  exact h0 (Subtype.ext this)
theorem abs_det_mul_maximalCompact {g k : GK K n} (hk : k ∈ StandardMaximalCompactAdelic K n) : abI (adelicDet (g * k)) = abI (adelicDet g) := by
  have : abI (adelicDet k) = 1 := (AutomorphicRepresentationsGL.Loc.mem_normOneSubgroup₂ heckeAbs).1 (AutomorphicRepresentationsGL.Loc.KA_le_G1 heckeAbs hk)
  rw [AutomorphicRepresentationsGL.Loc.adelicDet_mul₂, AutomorphicRepresentationsGL.Loc.ideleNorm_mul₄ heckeAbs, this, mul_one]
theorem finiteUnder_mulFn_of_invariant (c : GK K n → ℂ) (hc : ∀ g, ∀ k ∈ StandardMaximalCompactAdelic K n, c (g * k) = c g) {φ : Fa K n}
    (h : IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (GK K n)) φ) : IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (GK K n)) (mulFn c φ) :=
  finiteUnder_map (mulFn c) h fun k hk => funext fun g => by
    show c (g * k) * φ (g * k) = c g * φ (g * k)
    rw [hc g k hk]
theorem tw_eq (π : Cusp K (Fin n)) (x : ℝ) : fin (π.twAbs x) = tw x (fin π) := by
  set c : GK K n → ℂ := fun g => (abI (adelicDet g) : ℂ) ^ (x : ℂ) with hcd
  have c0 : ∀ g, c g ≠ 0 := fun g => by
    have : (abI (adelicDet g) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (AutomorphicRepresentationsGL.Loc.ideleNorm_pos₃ heckeAbs _).ne'
    simp [hcd, Complex.cpow_eq_zero_iff, this]
  have ck : ∀ g, ∀ k ∈ StandardMaximalCompactAdelic K n, c (g * k) = c g := fun g k hk => by simp only [hcd, abs_det_mul_maximalCompact hk]
  have ck' : ∀ g, ∀ k ∈ StandardMaximalCompactAdelic K n, (c (g * k))⁻¹ = (c g)⁻¹ := fun g k hk => by rw [ck g k hk]
  have v : (π.twAbs x).1 = π.1.map (mulFn c) := π.twAbs_val x
  ext ψ
  rw [mem_fin]
  constructor
  · rintro ⟨h1, h2⟩
    rw [v] at h1
    obtain ⟨φ, hφ, rfl⟩ := h1
    have e : mulFn (fun g => (c g)⁻¹) (mulFn c φ) = φ := funext fun g => by
      show (c g)⁻¹ * (c g * φ g) = φ g
      rw [inv_mul_cancel_left₀ (c0 g)]
    have := finiteUnder_mulFn_of_invariant (fun g => (c g)⁻¹) ck' h2
    rw [e] at this
    exact ⟨φ, mem_fin.2 ⟨hφ, this⟩, rfl⟩
  · rintro ⟨φ, hφ, rfl⟩
    have hf := mem_fin.1 hφ
    exact ⟨by rw [v]; exact ⟨φ, hf.1, rfl⟩, finiteUnder_mulFn_of_invariant c ck hf.2⟩
end AutomorphicRepComparison.FiniteVectorStability
