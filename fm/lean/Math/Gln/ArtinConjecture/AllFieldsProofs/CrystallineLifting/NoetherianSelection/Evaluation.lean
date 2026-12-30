import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.NoetherianSelection
open ArtinAllFields.EF.EveryFieldAutomorphy Filter Topology
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
set_option linter.unusedSectionVars false

def ClosedCoordinateFunctionRing (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (c : Option ℕ → ι → PadicAlgCl p) :
    Subring (Option ℕ → PadicAlgCl p) :=
  (Subring.closure ({f | ∃ o ∈ LocalLiftingRing.OE E, f = fun _ => o} ∪ Set.range fun i n => c n i)).topologicalClosure

variable {E : IntermediateField ℚ_[p] (PadicAlgCl p)} {c : Option ℕ → ι → PadicAlgCl p}

theorem isClosed_Aset : IsClosed (ClosedCoordinateFunctionRing E c : Set (Option ℕ → PadicAlgCl p)) := Subring.isClosed_topologicalClosure _

theorem const_mem {o : PadicAlgCl p} (ho : o ∈ LocalLiftingRing.OE E) : (fun _ => o : Option ℕ → PadicAlgCl p) ∈ ClosedCoordinateFunctionRing E c :=
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl ⟨o, ho, rfl⟩))

theorem coord_mem (i : ι) : (fun n => c n i) ∈ ClosedCoordinateFunctionRing E c :=
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inr ⟨i, rfl⟩))

theorem Aset_le_of_closed_subring (S : Subring (Option ℕ → PadicAlgCl p)) (hS : IsClosed (S : Set (Option ℕ → PadicAlgCl p)))
    (hC : ∀ o ∈ LocalLiftingRing.OE E, (fun _ => o) ∈ S) (hc : ∀ i, (fun n => c n i) ∈ S) : ClosedCoordinateFunctionRing E c ≤ S := by
  refine Subring.topologicalClosure_minimal _ (Subring.closure_le.2 ?_) hS
  rintro f (⟨o, ho, rfl⟩ | ⟨i, rfl⟩)
  · exact hC o ho
  · exact hc i

def near (n m : Option ℕ) (δ : ℝ) (hδ : 0 ≤ δ) : Subring (Option ℕ → PadicAlgCl p) where
  carrier := {f | ‖f n‖ ≤ 1 ∧ ‖f m‖ ≤ 1 ∧ ‖f n - f m‖ ≤ δ}
  zero_mem' := by simp [hδ]
  one_mem' := by simp [hδ]
  add_mem' {f g} hf hg := by
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hf.1 hg.1),
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hf.2.1 hg.2.1), ?_⟩
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hf.2.2 hg.2.2)
  neg_mem' {f} hf := by simpa [neg_add_eq_sub, norm_sub_rev] using hf
  mul_mem' {f g} hf hg := by
    refine ⟨?_, ?_, ?_⟩
    · simpa using mul_le_one₀ hf.1 (norm_nonneg _) hg.1
    · simpa using mul_le_one₀ hf.2.1 (norm_nonneg _) hg.2.1
    · rw [Pi.mul_apply, Pi.mul_apply, show f n * g n - f m * g m = (f n - f m) * g n + f m * (g n - g m) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
      · exact (mul_le_of_le_one_right (norm_nonneg _) hg.1).trans hf.2.2
      · exact (mul_le_of_le_one_left (norm_nonneg _) hf.2.1).trans hg.2.2

theorem near_closed (n m : Option ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    IsClosed (near (p := p) n m δ hδ : Set (Option ℕ → PadicAlgCl p)) :=
  (isClosed_le (continuous_apply n).norm continuous_const).inter
    ((isClosed_le (continuous_apply m).norm continuous_const).inter
      (isClosed_le ((continuous_apply n).sub (continuous_apply m)).norm continuous_const))

theorem norm_sub_le_of_mem_Aset (hc : ∀ n i, ‖c n i‖ ≤ 1) {n m : Option ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i, ‖c n i - c m i‖ ≤ δ) {f : Option ℕ → PadicAlgCl p} (hf : f ∈ ClosedCoordinateFunctionRing E c) :
    ‖f n‖ ≤ 1 ∧ ‖f m‖ ≤ 1 ∧ ‖f n - f m‖ ≤ δ := by
  refine Aset_le_of_closed_subring (near n m δ hδ) (near_closed n m δ hδ) (fun o ho => ?_) (fun i => ⟨hc n i, hc m i, h i⟩) hf
  exact ⟨(LocalLiftingRing.mem_coefficientRing_iff.1 ho).2, (LocalLiftingRing.mem_coefficientRing_iff.1 ho).2, by simpa using hδ⟩

theorem isCompact_Aset (fd : FiniteDimensional ℚ_[p] E) (hE : ∀ n i, c n i ∈ E) (hc : ∀ n i, ‖c n i‖ ≤ 1) :
    IsCompact (ClosedCoordinateFunctionRing E c : Set (Option ℕ → PadicAlgCl p)) := by
  let P : Subring (Option ℕ → PadicAlgCl p) :=
    { carrier := {f | ∀ n, f n ∈ LocalLiftingRing.OE E}
      zero_mem' := fun _ => zero_mem _
      one_mem' := fun _ => one_mem _
      add_mem' := fun ha hb n => add_mem (ha n) (hb n)
      neg_mem' := fun ha n => neg_mem (ha n)
      mul_mem' := fun ha hb n => mul_mem (ha n) (hb n) }
  have hP : IsCompact (P : Set (Option ℕ → PadicAlgCl p)) := by
    exact isCompact_pi_infinite fun _ => LocalLiftingRing.isCompact_coefficientRing fd
  refine hP.of_isClosed_subset isClosed_Aset (Aset_le_of_closed_subring P hP.isClosed (fun o ho n => ho) fun i n => ?_)
  exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE n i, hc n i⟩

section eval
variable (E) (fd : FiniteDimensional ℚ_[p] E) (hE : ∀ n i, c n i ∈ E) (hc : ∀ n i, ‖c n i‖ < 1)

def evalAt (n : Option ℕ) : MvPowerSeries ι (LocalLiftingRing.OE E) →+* LocalLiftingRing.OE E :=
  haveI := ChangeOfWeight.BallPointValues.integers_isLinearTopology E
  haveI := ChangeOfWeight.BallPointValues.integers_completeSpace E fd
  MvPowerSeries.eval₂Hom (φ := RingHom.id _) (a := fun i => ⟨c n i, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE n i, (hc n i).le⟩⟩)
    continuous_id ⟨fun i => ChangeOfWeight.BallPointValues.isTopologicallyNilpotent_of_norm_lt_one E (hc n i), by simp [Filter.cofinite_eq_bot]⟩

theorem evalAt_sum (n : Option ℕ) (P : MvPowerSeries ι (LocalLiftingRing.OE E)) :
    HasSum (fun d : ι →₀ ℕ => ((MvPowerSeries.coeff d P : LocalLiftingRing.OE E) : PadicAlgCl p) * d.prod fun s e => c n s ^ e)
      (evalAt E fd hE hc n P : PadicAlgCl p) := by
  have := ChangeOfWeight.BallPointValues.integers_isLinearTopology E
  have := ChangeOfWeight.BallPointValues.integers_completeSpace E fd
  have h := (MvPowerSeries.hasSum_eval₂ (φ := RingHom.id (LocalLiftingRing.OE E))
    (a := fun i => (⟨c n i, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE n i, (hc n i).le⟩⟩ : LocalLiftingRing.OE E))
    continuous_id ⟨fun i => ChangeOfWeight.BallPointValues.isTopologicallyNilpotent_of_norm_lt_one E (hc n i), by simp [Filter.cofinite_eq_bot]⟩ P).map
      (LocalLiftingRing.OE E).subtype continuous_subtype_val
  convert h using 2 with d
  · simp [Finsupp.prod]
  · rw [evalAt, MvPowerSeries.coe_eval₂Hom]; rfl

theorem exists_powerSeries_of_mem_Aset {f : Option ℕ → PadicAlgCl p} (hf : f ∈ ClosedCoordinateFunctionRing E c) :
    ∃ P, ∀ n, (evalAt E fd hE hc n P : PadicAlgCl p) = f n := by
  have := ChangeOfWeight.BallPointValues.integers_isLinearTopology E
  have := ChangeOfWeight.BallPointValues.integers_completeSpace E fd
  let ev : MvPowerSeries ι (LocalLiftingRing.OE E) →+* (Option ℕ → PadicAlgCl p) :=
    RingHom.pi fun n => (LocalLiftingRing.OE E).subtype.comp (evalAt E fd hE hc n)
  have hcp : IsCompact (ev.range : Set (Option ℕ → PadicAlgCl p)) := by
    have : CompactSpace (LocalLiftingRing.OE E) := isCompact_iff_compactSpace.1 (LocalLiftingRing.isCompact_coefficientRing fd)
    have : CompactSpace (MvPowerSeries ι (LocalLiftingRing.OE E)) :=
      inferInstanceAs (CompactSpace ((ι →₀ ℕ) → LocalLiftingRing.OE E))
    rw [RingHom.coe_range]
    refine isCompact_range (continuous_pi fun n => continuous_subtype_val.comp ?_)
    simp only [evalAt, MvPowerSeries.coe_eval₂Hom]
    exact MvPowerSeries.continuous_eval₂ continuous_id
      ⟨fun i => ChangeOfWeight.BallPointValues.isTopologicallyNilpotent_of_norm_lt_one E (hc n i), by simp [Filter.cofinite_eq_bot]⟩
  have hC : ∀ o (ho : o ∈ LocalLiftingRing.OE E) n, ev (MvPowerSeries.C ⟨o, ho⟩) n = o := fun o ho n => by
    simp [ev, evalAt, ← MvPolynomial.coe_C, MvPowerSeries.coe_eval₂Hom]
  have hX : ∀ i n, ev (MvPowerSeries.X i) n = c n i := fun i n => by
    simp [ev, evalAt, ← MvPolynomial.coe_X, MvPowerSeries.coe_eval₂Hom]
  obtain ⟨P, hP⟩ := Aset_le_of_closed_subring ev.range hcp.isClosed (fun o ho => ⟨MvPowerSeries.C ⟨o, ho⟩, funext (hC o ho)⟩)
    (fun i => ⟨MvPowerSeries.X i, funext (hX i)⟩) hf
  exact ⟨P, fun n => congrFun hP n⟩

end eval

theorem sel (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (fdK : FiniteDimensional ℚ_[p] K)
    (hK : ∀ n i, c n i ∈ K) (hc : ∀ n i, ‖c n i‖ < 1)
    (hlim : ∀ i, Tendsto (fun n : ℕ => c (some n) i) atTop (𝓝 (c none i))) (T : Set ℕ) (hT : T.Infinite) :
    ∃ S ⊆ T, S.Infinite ∧ ∀ (E : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] E → K ≤ E →
      ∀ f ∈ ClosedCoordinateFunctionRing E c, {n | n ∈ S ∧ f (some n) = 0}.Infinite → (∀ n ∈ S, f (some n) = 0) ∧ f none = 0 := by
  classical
  have : IsNoetherianRing (MvPowerSeries ι (LocalLiftingRing.OE K)) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fdK ι).noeth
  let J : Set ℕ → Ideal (MvPowerSeries ι (LocalLiftingRing.OE K)) := fun S =>
    ⨅ n ∈ S, RingHom.ker (evalAt K fdK hK hc (some n))
  obtain ⟨_, ⟨S, hST, hS, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 this
    {I | ∃ S ⊆ T, S.Infinite ∧ J S = I} ⟨_, T, subset_rfl, hT, rfl⟩
  refine ⟨S, hST, hS, fun E fd hKE f hf hinf => ⟨?_, ?_⟩⟩
  · intro m hm
    by_contra hne
    have hE : ∀ n i, c n i ∈ E := fun n i => hKE (hK n i)
    obtain ⟨P, hP⟩ := exists_powerSeries_of_mem_Aset E fd hE hc hf
    have hfE : f (some m) ∈ E := hP (some m) ▸ (LocalLiftingRing.mem_coefficientRing_iff.1 (evalAt E fd hE hc (some m) P).2).1
    obtain ⟨φ, hφ⟩ : ∃ φ : PadicAlgCl p →ₗ[K] K, φ (f (some m)) ≠ 0 := by
      by_contra h
      exact hne ((Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => not_not.1 fun h' => h ⟨φ, h'⟩)
    let φ' : E →ₗ[ℚ_[p]] PadicAlgCl p :=
      ((IntermediateField.val K).toLinearMap ∘ₗ φ.restrictScalars ℚ_[p]) ∘ₗ (IntermediateField.val E).toLinearMap
    have hφc : Continuous φ' := LinearMap.continuous_of_finiteDimensional φ'
    have : CompactSpace (LocalLiftingRing.OE E) := isCompact_iff_compactSpace.1 (LocalLiftingRing.isCompact_coefficientRing fd)
    let ι' : LocalLiftingRing.OE E → E := fun x => ⟨x.1, (LocalLiftingRing.mem_coefficientRing_iff.1 x.2).1⟩
    have hι : Continuous ι' := continuous_subtype_val.subtype_mk _
    obtain ⟨B, hB⟩ := (isCompact_range (hφc.comp hι)).isBounded.exists_norm_le
    have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
      rw [show (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) from (map_natCast _ p).symm,
        PadicAlgCl.norm_extends]
      exact Padic.norm_p_lt_one
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (max B 1) by positivity) hp1
    let ψ : LocalLiftingRing.OE E →+ LocalLiftingRing.OE K := AddMonoidHom.mk'
      (fun x => ⟨(p : PadicAlgCl p) ^ k * φ' (ι' x), LocalLiftingRing.mem_coefficientRing_iff.2 ⟨mul_mem (pow_mem (natCast_mem K p) k) (φ _).2, by
        rw [norm_mul, norm_pow]
        have h1 : ‖φ' (ι' x)‖ ≤ max B 1 := (hB _ ⟨x, rfl⟩).trans (le_max_left _ _)
        calc _ ≤ 1 / max B 1 * max B 1 := mul_le_mul hk.le h1 (norm_nonneg _) (by positivity)
          _ = 1 := by field_simp⟩⟩)
      fun x y => Subtype.ext (by
        change _ * φ' (ι' (x + y)) = _ * φ' (ι' x) + _ * φ' (ι' y)
        rw [← mul_add, ← map_add]
        rfl)
    have hψc : Continuous ψ := ((continuous_const.mul (hφc.comp hι))).subtype_mk _
    let P' : MvPowerSeries ι (LocalLiftingRing.OE K) := fun d => ψ (MvPowerSeries.coeff d P)
    have hP' : ∀ n, (evalAt K fdK hK hc n P' : PadicAlgCl p) =
        (p : PadicAlgCl p) ^ k * (φ (f n) : PadicAlgCl p) := by
      intro n
      have h := evalAt_sum K fdK hK hc n P'
      let Ψ : E →ₗ[ℚ_[p]] PadicAlgCl p := ((p : ℚ_[p]) ^ k) • φ'
      have hΨ : ∀ x : E, Ψ x = (p : PadicAlgCl p) ^ k * (φ x.1 : PadicAlgCl p) := fun x => by
        simp [Ψ, φ', Algebra.smul_def]
      let mon : (ι →₀ ℕ) → K := fun d => ⟨d.prod fun s e => c n s ^ e, prod_mem fun s _ => pow_mem (hK n s) _⟩
      have h2 : HasSum (fun d : ι →₀ ℕ => (⟨((MvPowerSeries.coeff d P : LocalLiftingRing.OE E) : PadicAlgCl p) * (mon d).1,
          mul_mem (LocalLiftingRing.mem_coefficientRing_iff.1 (MvPowerSeries.coeff d P).2).1 (hKE (mon d).2)⟩ : E))
          ⟨(evalAt E fd hE hc n P : PadicAlgCl p), (LocalLiftingRing.mem_coefficientRing_iff.1 (evalAt E fd hE hc n P).2).1⟩ :=
        (Topology.IsInducing.subtypeVal.hasSum_iff (g := (IntermediateField.val E).toAddMonoidHom) _ _).1
          (evalAt_sum E fd hE hc n P)
      have h3 := h2.map Ψ.toAddMonoidHom (LinearMap.continuous_of_finiteDimensional Ψ)
      rw [← hP n]
      refine (h.unique ?_).trans (hΨ ⟨_, (LocalLiftingRing.mem_coefficientRing_iff.1 (evalAt E fd hE hc n P).2).1⟩)
      convert h3 using 1
      swap
      · rfl
      funext d
      change (ψ (MvPowerSeries.coeff d P) : PadicAlgCl p) * (mon d).1 = Ψ _
      rw [hΨ]
      change (p : PadicAlgCl p) ^ k * (φ ((MvPowerSeries.coeff d P : LocalLiftingRing.OE E) : PadicAlgCl p) : PadicAlgCl p) * (mon d).1 =
        (p : PadicAlgCl p) ^ k * (φ (((MvPowerSeries.coeff d P : LocalLiftingRing.OE E) : PadicAlgCl p) * (mon d).1) : PadicAlgCl p)
      rw [mul_comm ((MvPowerSeries.coeff d P : LocalLiftingRing.OE E) : PadicAlgCl p) _,
        show (mon d).1 * ((MvPowerSeries.coeff d P : LocalLiftingRing.OE E) : PadicAlgCl p) = mon d • ((MvPowerSeries.coeff d P : LocalLiftingRing.OE E) : PadicAlgCl p) from rfl,
        map_smul, smul_eq_mul, MulMemClass.coe_mul]
      ring
    let S' := {n | n ∈ S ∧ f (some n) = 0}
    have hle : J S ≤ J S' := biInf_mono fun n hn => hn.1
    have heq : J S = J S' := by
      by_contra hne'
      exact hmax (J S') ⟨S', fun n hn => hST hn.1, hinf, rfl⟩ (lt_of_le_of_ne hle hne')
    have hmem : P' ∈ J S := by
      rw [heq]
      refine Submodule.mem_iInf _ |>.2 fun n => Submodule.mem_iInf _ |>.2 fun hn => ?_
      exact RingHom.mem_ker.2 (Subtype.ext (by rw [hP' (some n), hn.2, map_zero]; simp))
    have h0 := RingHom.mem_ker.1 (Submodule.mem_iInf _ |>.1 (Submodule.mem_iInf _ |>.1 hmem m) hm)
    have h1 := hP' (some m)
    rw [h0, ZeroMemClass.coe_zero, zero_eq_mul] at h1
    rcases h1 with h1 | h1
    · exact pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h1
    · exact hφ (Subtype.ext h1)
  · refine norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_)
    have hev : ∀ᶠ n : ℕ in atTop, ∀ i, ‖c (some n) i - c none i‖ ≤ ε :=
      eventually_all.2 fun i => ((hlim i).eventually (Metric.closedBall_mem_nhds _ hε)).mono fun n hn => by
        simpa [dist_eq_norm] using hn
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨n, hn, hnN⟩ := hinf.exists_gt N
    have := (norm_sub_le_of_mem_Aset (fun n i => (hc n i).le) hε.le (hN n hnN.le) hf).2.2
    rwa [hn.2, zero_sub, norm_neg] at this

end ArtinAllFieldsProofs.NoetherianSelection
