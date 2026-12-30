import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.CompactAveraging.LocalFactorNonzero
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.TranslateDifferenceBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CompactAveragingTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)
open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (archComponent_eq_one_of_near_zero₃ near_on near_mono near_one comm_on co_lev)
open GeneralLinearForms.Proofs₂.ClosurePreservation (comm)
open GeneralLinearForms.Proofs₂.OneRowCutoff (near_mul near_inv)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}
variable (C : AdelicGLComponentProperties k m) (S T : Finset (Pl k)) (u₀ : Pl k) (J : Subgroup (GL (Fin m) (u₀.adicCompletion k)))
  (M₁ : (Ad k)ˣ) [Fintype (MixedLevelQuotient C S T u₀ J M₁)] (χ : GL (Fin m) (u₀.adicCompletion k) → ℂ)

def mu : G k (m + 1) →₀ ℂ :=
  ∑ q : MixedLevelQuotient C S T u₀ J M₁, Finsupp.single (uh (rp q)) (conj (χ (gv u₀ (rp q))))

def CharacterAveragedSum (c : k) (U : Set (G k (m + 1))) (ai : GL (Fin m) (EE k) → ℂ) (h : G k m) : ℂ :=
  ∑ q : MixedLevelQuotient C S T u₀ J M₁, conj (χ (gv u₀ (rp q))) * (ai (glInfiniteComponent h) * aS c U ((jE (glInfiniteComponent h))⁻¹ * h * rp q))

theorem act_mu (F : G k (m + 1) → ℂ) (g : G k (m + 1)) : act (mu C S T u₀ J M₁ χ) F g =
    ∑ q : MixedLevelQuotient C S T u₀ J M₁, conj (χ (gv u₀ (rp q))) * F (g * uh (rp q)) := act_sum _ _ _ _ _

variable {C S T u₀ J M₁ χ}

theorem mu_sup (hT : T ⊆ S) (h0 : u₀ ∈ S) : IsSupportedOnEmbeddedSubgroup S (mu C S T u₀ J M₁ χ) := fun y hy => by
  obtain ⟨q, _, rfl⟩ := supp_sum _ _ _ hy
  exact ⟨rp q, on_of_mem_KK hT h0 (representative_mem_mixedLevelSubgroup q), rfl⟩

theorem nz {c : k} {U : Set (G k (m + 1))} {ai : GL (Fin m) (EE k) → ℂ} {h : G k m}
    (hne : CharacterAveragedSum C S T u₀ J M₁ χ c U ai h ≠ 0) :
    ∃ q : MixedLevelQuotient C S T u₀ J M₁, ai (glInfiniteComponent h) ≠ 0 ∧ aS c U ((jE (glInfiniteComponent h))⁻¹ * h * rp q) ≠ 0 := by
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨q, left_ne_zero_of_mul (right_ne_zero_of_mul hq), right_ne_zero_of_mul (right_ne_zero_of_mul hq)⟩

theorem dat (K : AdelicBasicFactsHold) (hm : 0 < m) {c : k} {U : Set (G k (m + 1))} {M₀ : (Ad k)ˣ} (hU : ∀ η ∈ U, Near S 0 M₀ η)
    {h : G k m} (hne : aS c U h ≠ 0) : ∃ n a, Uni n ∧ h = n * a ∧ Near S 0 M₀ a := by
  obtain ⟨b, η, hb, hη, e, _⟩ := aS_val hne
  obtain ⟨n, a, x, hn, hh, rfl, _⟩ := blk K.mat hm hb e
  exact ⟨n, a, hn, hh, (near_dn K.mat K.cmp (hU _ hη)).1⟩

variable [AdeleTopologyProperties k] {c : k} {M₀ M : (Ad k)ˣ} {a : Sys k} {Θ Θβ : G k (m + 1) → ℂ} {ai : GL (Fin m) (EE k) → ℂ}
  {U : Set (G k (m + 1))} {ε : ℝ}

theorem form (K : AdelicBasicFactsHold) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (V : PrescribedWeightVector c S M₀ M a Θ Θβ ai U ε) (hT : T ⊆ S) (h0 : u₀ ∈ S)
    {h : G k m} {y : G k (m + 1)} (hh : OnI S h) (hy : Ofs S y) (hy1 : glInfiniteComponent y = 1) :
    co c 0 (act (mu C S T u₀ J M₁ χ) Θ) (uh h * y) = CharacterAveragedSum C S T u₀ J M₁ χ c U ai h * co c 0 Θβ y := by
  obtain ⟨r, hmg, _⟩ := V.mg
  rw [hL k (m + 1) c 0 _ Θ hmg.1, act_mu, CharacterAveragedSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have ho := on_of_mem_KK hT h0 (representative_mem_mixedLevelSubgroup q)
  have e : uh h * y * uh (rp q) = uh (jE (glInfiniteComponent h) * ((jE (glInfiniteComponent h))⁻¹ * h * rp q)) * y := by
    rw [mul_assoc, comm_on K.cmp hy (supportedOn_adelicBlockEmbed₂ ho), ← mul_assoc, ← map_mul]
    congr 2
    group
  rw [e, V.w _ _ y ⟨?_, fun v hv => ?_⟩ hy hy1]
  · ring
  · rw [map_mul, map_mul, map_inv, (C.jE _).1, inv_mul_cancel, one_mul, ho.1]
  · rw [map_mul, map_mul, map_inv, (C.jE _).2 v, inv_one, one_mul, hh v (by simpa using hv), one_mul, ho.2 v hv]

theorem a1 (K : AdelicBasicFactsHold) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (V : PrescribedWeightVector c S M₀ M a Θ Θβ ai U ε) {δ ϖ₀ : (u₀.adicCompletion k)ˣ}
    {g₀ : GL (Fin m) (u₀.adicCompletion k)} (Ty : SimpleSupercuspidalTypeProps u₀ δ ϖ₀ J χ g₀) (hD : Deep c S u₀ δ ϖ₀ m M₀) (hT : T ⊆ S)
    (h0 : u₀ ∈ S) (hU : IsUnramifiedCharacterOff c (↑S \ ↑T)) (hc : ‖pv u₀ (algebraMap k (Ad k) c) - 1‖ < 1) (hLv : HasAddCharConductorMaximalIdeal u₀ δ) (hm : 0 < m)
    (hM : ∀ u, ‖pv u M₁.val‖ ≤ ‖pv u M.val‖) : CharacterAveragedSum C S T u₀ J M₁ χ c U ai 1 ≠ 0 := by
  obtain ⟨r, hmg, _⟩ := V.mg
  have t : ∀ q : MixedLevelQuotient C S T u₀ J M₁, conj (χ (gv u₀ (rp q))) * (ai (glInfiniteComponent (1 : G k m)) *
      aS c U ((jE (glInfiniteComponent (1 : G k m)))⁻¹ * 1 * rp q)) = if aS c U (rp q) ≠ 0 then 1 else 0 := fun q => by
    rw [map_one, map_one, inv_one, one_mul, one_mul, V.aic.2.1, one_mul]
    split_ifs with hq
    · obtain ⟨b, η, hb, hη, e, e'⟩ := aS_val hq
      rw [e', term K Ty hD hT h0 hU hc hLv hm (representative_mem_mixedLevelSubgroup q) hb (V.us η hη) e, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, (Ty.mul _ (representative_mem_mixedLevelSubgroup q).2.1).1]
      simp
    · rw [not_not.1 hq, mul_zero]
  rw [CharacterAveragedSum, Finset.sum_congr rfl fun q _ => t q, Finset.sum_boole, Nat.cast_ne_zero, Finset.card_ne_zero]
  refine ⟨((1 : MixedLevelSubgroup T u₀ J) : MixedLevelQuotient C S T u₀ J M₁), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  set r₁ := rp ((1 : MixedLevelSubgroup T u₀ J) : MixedLevelQuotient C S T u₀ J M₁) with hr
  have hn : Near S 0 M₁ r₁ := near_representative_one
  have w1 := V.w 1 r₁ 1 (near_on hn) (fun u _ => map_one _) (map_one _)
  have w2 := V.w 1 1 1 ⟨map_one _, fun v _ => map_one _⟩ (fun u _ => map_one _) (map_one _)
  have lv := co_lev hL c 0 hmg.1 V.lev (uh r₁) 1 (near_mono (near_adelicBlockEmbed K.mat K.cmp hn) (Set.subset_univ _) hM)
  rw [map_one, one_mul, mul_one] at w1 w2
  rw [one_mul] at lv
  rw [map_one] at w2
  rw [lv, w2] at w1
  have e := mul_right_cancel₀ V.ne w1
  rw [V.aic.2.1, one_mul, one_mul] at e
  rw [← e]
  obtain ⟨b, hb, _, η, hη, e1⟩ := V.u1
  exact aS_ne K.psi ⟨b, hb, η, hη, by rw [map_one]; exact e1⟩

end GeneralLinearForms.Proofs₂.CompactAveragingTheorem
