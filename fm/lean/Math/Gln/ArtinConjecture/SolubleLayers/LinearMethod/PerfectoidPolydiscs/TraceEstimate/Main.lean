import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TraceEstimate.ModerateGrowth
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TraceEstimate.RadialFunction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Sheets.Descent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Trace
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Depth
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.TraceEstimate
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} {𝔅 : FarguesFontaineRing Λ} {N : ℕ} {U V V' : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))}
variable {ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ} {ϑ : Kˣ →ₜ* ℂ_[p]ˣ}
variable [NeZero N] {e : Set (Pt p (Hol (LegDisc Λ (LegIndex F N)))) → AlexanderSpanierDeRhamCochain p (Hol (MatrixLegDisc Λ N))} (he : 𝔅.IsFamily e)
  (unit : ∀ V ⊆ Apart Λ _, IsCompact V → deRhamComplex.Exact (𝔅.X {ν | ‖(ν : K)‖ ≠ 1} V) (dimSubLegCount F N) (e V)) (𝒱 : Weight N)
include he unit

theorem exists_trace {β h G c} {w : Emb p K → ℤ} (hw : ∀ τ, 1 ≤ w τ) (hU : IsEigenclassSheet U V ε ϑ β) (H : 𝔅.IsPush U .univ ϑ β (e V) h)
    (rad : IsRad w β G c) (le : V ⊆ V') (ap : V' ⊆ Apart Λ _) (cp : IsCompact V') (a b) :
    ∃ φ, (φ, c • vec F 𝒱 (fun τ => w τ - high 𝒱) h a b) ∈ VectorMap₂.graph (MatrixDisc F N) ∧
      Descends (small 1) (small 1) (prY Λ N) (𝔅.X {1} (Apart Λ _)) (𝔅.X {1} U) (spec _) (dimY F N)
        (AlexanderSpanierDeRhamCochain.map (prP Λ N) (AlexanderSpanierDeRhamCochain.fn G * β) * (AlexanderSpanierDeRhamCochain.var (prY Λ N (tensorMatrixCoeff F 𝒱 a b)) * e V')) φ := by
  obtain ⟨h', c1, c2, e1, n1, e2⟩ := SheetPushforward.exists_one hU H (unit V hU.apart hU.compact)
  have ua := hU.le.trans hU.apart
  have cl : ClosedIn (𝔅.X {1} U) (𝔅.X .univ U) := 𝔅.closedIn_X (fun _ m => (ua m).1) isClosed_singleton
  have sub : 𝔅.X {1} U ⊆ 𝔅.X {1} (Apart Λ _) := 𝔅.X_mono subset_rfl ua
  have n2 : deRhamComplex.NullOn (𝔅.X {1} (Apart Λ _) \ 𝔅.X {1} U) (AlexanderSpanierDeRhamCochain.map (prP Λ N) β * e V') := fun z ⟨m, n⟩ =>
    AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.null_map (hU.null _ ⟨m.1.2.1.1, fun k => n ⟨⟨m.1.1, k⟩, m.2⟩⟩)) _
  have c3 := SheetPushforward.closed_mul (prP Λ N) hU.closed (he.closed V' ap cp)
  have e3 := SheetPushforward.mul_exact (prP Λ N) hU.closed (he.compat V' ap cp V le hU.compact)
  rw [𝔅.above_X, add_sub_cancel] at c3 e3
  rw [Set.inter_eq_right.2 (hU.le.trans le)] at c3
  rw [Set.inter_eq_right.2 hU.le, mul_sub] at e3
  have d : Descends deRhamComplex deRhamComplex (prY Λ N) (𝔅.X {1} (Apart Λ _)) (𝔅.X {1} U) (spec _) (dimY F N) (AlexanderSpanierDeRhamCochain.map (prP Λ N) β * e V') h' :=
    ⟨isSoft_deRham.closed_extend sub (c3.restrict cl) n2, n2, c1, n1, by simpa only [sub_add_sub_cancel] using (e3.restrict cl).add e2⟩
  have hw' : ∀ τ, 1 ≤ high 𝒱 + (w τ - high 𝒱) := by simpa using hw
  have ev := vec_add 𝒱 _ hw' (isSoft_deRham.closed e1) c2
  rw [vec_exact 𝒱 _ hw' e1, sub_add_cancel, zero_add] at ev
  obtain ⟨r, ⟨pol, low⟩, r0⟩ := (((hasPolar_vec 𝒱 _ hw' c2).and ((eventually_lt_legDenominator w hU).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  refine ⟨AlexanderSpanierDeRhamCochain.fn (c • (.X (tensorMatrixCoeff F 𝒱 a b) * .inv r (denom F 𝒱 fun τ => w τ - high 𝒱))) * h', ?_, ?_⟩
  · rw [ev, map_smul AlexanderSpanierDeRhamCochain.fn, map_mul AlexanderSpanierDeRhamCochain.fn, smul_mul_assoc, ← Prod.smul_mk, ← AlexanderSpanierDeRhamCochain.var, ← AlexanderSpanierDeRhamCochain.inv]
    exact (VectorMap₂.graph _).smul_mem c (VectorMap₂.mem_graph.2 (pol a b))
  rw [AlexanderSpanierDeRhamCochain.var, ← (AlexanderSpanierDeRhamCochain.fn_comm _ _).left_comm, map_mul, AlexanderSpanierDeRhamCochain.map_fn, mul_assoc, ← mul_assoc, ← map_mul]
  refine descends_fn d sub one_pos fun Ω φ m => ⟨_, .smul c ((Val.X _).mul (.inv r0 ?_)), ?_⟩
  · rw [AlgHom.comp_apply, denom_eq w 𝒱 m]; exact low _ (hU.le m.1.2)
  refine (rad Ω (φ.comp (prP Λ N)) (ua m.1.2).1.1).imp (fun n => AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.null_map n) _) fun v => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, denom_eq w 𝒱 m, ← mul_smul_comm]
  exact (Val.X _).mul v.rename

theorem bound : ∃ d > 0, ∃ n, ∀ (I : Type) [Fintype I] (β : I → _) (G : I → _) (h : I → _) (c : I → _) (w : I → Emb p K → ℤ) (ϑ : I → _),
    (∀ i τ, 1 ≤ w i τ) → (∀ i, ∃ U V, IsEigenclassSheet U V ε (ϑ i) (β i) ∧ 𝔅.IsPush U .univ (ϑ i) (β i) (e V) (h i)) →
    (∀ i, IsRad (w i) (β i) (G i) (c i)) →
    (weighted (decay Λ _ d n)).Exact (Apart Λ _) (Fintype.card (LegIndex F N)) (∑ i, AlexanderSpanierDeRhamCochain.fn (G i) * β i) →
    ‖∑ i, c i • vec F 𝒱 (fun τ => w i τ - high 𝒱) (h i)‖ ≤ (p : ℝ) ^ ((dimY F N).toNat + 3) := by
  obtain ⟨d, d0, n, ko⟩ := (isModerate he 𝒱).koecher
  refine ⟨d, d0, n, fun I _ β G h c w ϑ hw push rad ex => ?_⟩
  choose U V hU H using push
  have ap : ⋃ i, V i ⊆ Apart Λ _ := Set.iUnion_subset fun i => (hU i).apart
  have cp := isCompact_iUnion fun i => (hU i).compact
  have cl : ∀ i, (small 0).Closed (Apart Λ _) (Fintype.card (LegIndex F N)) (AlexanderSpanierDeRhamCochain.fn (G i) * β i) := fun i => by
    refine fn_closed (isSoft_deRham.closed_extend ((hU i).le.trans (hU i).apart) (hU i).closed fun x m => (hU i).null x ⟨m.1.1.1, m.2⟩)
      (fun x m => ?_) le_rfl
    obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
    exact (rad i Ω φ m.1.1).imp_right And.left
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
  have h0 := (ko _ ap cp _ (Finset.sum_induction _ _ (fun _ _ => Cx.Closed.add) .zero fun i _ => cl i)
    (fun x m => sum_mem fun i _ => AlexanderSpanierDeRhamCochain.mul_null _ ((hU i).null x ⟨m.1.1.1, fun k => m.2 (Set.mem_iUnion_of_mem i ((hU i).le k))⟩)) ex (a, b)).restrict
    (𝔅.closedIn_X (fun _ m => m.1) (isClosed_singleton (x := 1)))
  rw [map_sum, Finset.sum_mul] at h0
  choose φ gr de using fun i => exists_trace he unit 𝒱 (hw i) (hU i) (H i) (rad i) (Set.subset_iUnion V i) ap cp a b
  have dp := 𝔅.deep subset_rfl ((isSpace_spec _).openIn (openIn_apart (LegIndex F N))) (deep_apart Λ _) (.inr rfl)
  rw [add_sub_cancel] at dp
  have tr := (𝔅.isCover_one N).exact_sum 𝔅.openIn_distinctLegsLocus (Γ₀ := (LegGrp.units K _).subgroupOf _)
    (LegGrp.isOpen_units.preimage continuous_subtype_val) (LegGrp.isClosedEmbedding_ker.isCompact_preimage LegGrp.isCompact_units)
    dp one_pos (fun i => SheetPushforward.isSheet_one 𝔅 (hU i)) de h0
  have pos : 0 < (p : ℝ) ^ ((dimY F N).toNat + 3) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have := sum_mem (t := .univ) fun i _ => gr i
  rw [← prod_mk_sum, VectorMap₂.mem_graph] at this
  rw [mul_one] at tr
  simpa only [Finset.sum_apply, Pi.smul_apply] using (((this _ pos).exact_iff pos).1 tr).le

end ArtinSoluble.L.BerkovichSpaces.TraceEstimate
