import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.SubnormalChain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.ThreePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower
theorem hasMaximalConjugationSpan_of_subset {K : Type} [Field K] {r : ℕ} {S T : Set (Matrix (Fin r) (Fin r) K)} (h : S ⊆ T) (b : HasMaximalConjugationSpan S) : HasMaximalConjugationSpan T :=
  le_trans b (Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h)))
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q}
theorem holdsOffThinTorsionSet_mono {R S : CharacterSpace₂ p O → Prop} (a : HoldsOffThinTorsionSet R) (h : ∀ ζ, Tr ζ → R ζ → S ζ) : HoldsOffThinTorsionSet S :=
  let ⟨δ, d1, d2, d3⟩ := a
  ⟨δ, d1, d2, fun ζ t d => h ζ t (d3 ζ t d)⟩
theorem isTrivialOnHoms_commutator (ch : SubgroupLayerCondition O) {n g : MulAut Q} (cn : Continuous n) (cn' : Continuous ⇑(n⁻¹)) (cg : Continuous ⇑(g⁻¹)) (t : IsTrivialOnHoms p O g) : IsTrivialOnHoms p O (n * g * n⁻¹ * g⁻¹) := by
  refine ⟨cn.comp (t.1.comp (cn'.comp cg)), fun l z u hu => ?_⟩
  have a : g⁻¹ u ∈ O := (ch _ cg u).2 hu
  have b : n⁻¹ (g⁻¹ u) ∈ O := (ch _ cn' _).2 a
  have e := t.2 (l ∘ n) (continuousHom_comp_of_map_mul z cn.continuousOn (fun _ _ _ _ => map_mul n _ _) fun u => (ch n cn u).2) _ b
  have f := t.2 l z _ a
  simp only [Function.comp, MulAut.apply_inv_self] at e f
  exact e.trans f.symm
end
theorem isClosedSubnormal_of_normal_chain {E : Type} [Group E] [TopologicalSpace E] {s : ℕ} {c : ℕ → Subgroup E} (hs : c s = ⊤)
    (h : ∀ i, IsClosed (c i : Set E) ∧ c i ≤ c (i + 1) ∧ ∀ g ∈ c (i + 1), ∀ n ∈ c i, g * n * g⁻¹ ∈ c i) (j : ℕ) : IsClosedSubnormal (c j) :=
  ⟨s, fun i => c (i + j), by simp, top_le_iff.1 (hs ▸ monotone_nat_of_le_succ (fun i => (h i).2.1) (Nat.le_add_right s j)), fun i => by
    simpa only [Nat.add_right_comm i 1 j] using h (i + j)⟩
theorem hasBigImageAt_or_preserves_kernels (be : BigImageOnGoodLayers) (bn : BigImageClosedSubgroup) (ms : SubnormalChainPairActionStatement) : ForAllPairActions fun p _ X Y A O h x _ _ _ _ _ _ _ _ κ N => CurveLayerCondition A O → ¬ A.Bad O → ∀ r i (e : Fin r → Ix h), EnumeratesComplementOfPair₂ i e →
    HoldsOffThinTorsionSet (HasBigImageAt (p := p) O x i e (κ '' N)) ∨ ∀ n ∈ N, ∀ A₁ : Cu X Y.Q, A₁.IsComposedWith A (κ n) → HoldsOffThinTorsionSet fun ζ : CharacterSpace₂ p O => A.HaveEqualCocycleKernels O A₁ ζ.1 := by
  intro p _ Y S O h x sx ch X A tg nc P E _ _ _ _ _ _ _ _ _ A₀ μ κ N tg₀ ea ⟨s, c, c0, cs, hc⟩ ky b r i e en
  have ct : ∀ g, Continuous (κ g) := fun g => (ea.2.2.1 g).1
  have ct' : ∀ g, Continuous ⇑((κ g)⁻¹) := fun g => map_inv κ g ▸ ct g⁻¹
  have top : HoldsOffThinTorsionSet (HasBigImageAt (p := p) O x i e (κ '' c s)) := by
    obtain ⟨T, f, hT⟩ := ea.2.2.2 ⊤
    refine holdsOffThinTorsionSet_mono (be p Y S O h x sx ch X A tg nc ky b r i e T en f) fun ζ _ z => ⟨z.1, hasMaximalConjugationSpan_of_subset (Set.image_mono ?_) z.2⟩
    rintro n ⟨⟨t, ht, g⟩, v⟩
    obtain ⟨k, -, -, g'⟩ := hT t ht
    exact ⟨⟨k, cs ▸ Subgroup.mem_top k, (galoisActionAndLayers_holds p X Y.odd _ A tg).2.1 t _ _ g' g⟩, v⟩
  have key : ∀ j, HoldsOffThinTorsionSet (HasBigImageAt (p := p) O x i e (κ '' c j)) → HoldsOffThinTorsionSet (HasBigImageAt (p := p) O x i e (κ '' c 0)) ∨ ∀ n ∈ c 0, ∀ A₁ : Cu X Y.Q, A₁.IsComposedWith A (κ n) → HoldsOffThinTorsionSet fun ζ : CharacterSpace₂ p O => A.HaveEqualCocycleKernels O A₁ ζ.1 := by
    intro j
    induction j with
    | zero => exact .inl
    | succ j ih =>
      intro t
      have sb := isClosedSubnormal_of_normal_chain cs hc (j + 1)
      refine (bn p Y S O h x sx ch X A tg nc P E A₀ μ κ _ tg₀ ea sb r i e (c j) en (hc j).1 (hc j).2.1 (hc j).2.2 t).elim ih fun sc => .inr fun n hn A₁ cm => ?_
      have m : n ∈ c j := monotone_nat_of_le_succ (fun i => (hc i).2.1) j.zero_le hn
      refine holdsOffThinTorsionSet_mono t fun ζ tr z => ms p Y S O h x sx ch X A tg nc P E A₀ μ κ _ tg₀ ea sb (κ n) A₁ r i e ζ (ct n) cm en tr z fun g hg tv => ?_
      have e : κ (n * (g * n⁻¹ * g⁻¹)) = κ n * κ g * (κ n)⁻¹ * (κ g)⁻¹ := by simp only [map_mul, map_inv, mul_assoc]
      rw [← e]
      exact sc _ (mul_mem m ((hc j).2.2 g hg _ (inv_mem m))) (e ▸ isTrivialOnHoms_commutator ch (ct n) (ct' n) (ct' g) tv)
  exact c0 ▸ key s top
theorem s0c_of (be : ProPGrothendieck.HyperbolicCurves.BigImageOnGoodLayers) (bn : ProPGrothendieck.HyperbolicCurves.BigImageClosedSubgroup) (m6 : ProPGrothendieck.HyperbolicCurves.M6) (ms : ProPGrothendieck.HyperbolicCurves.SubnormalChainPairActionStatement) : ProPGrothendieck.HyperbolicCurves.S0c := by
  intro p _ Y S _ _ _ _ _ X A tg nc P E _ _ _ _ _ _ _ _ _ A₀ μ κ N tg₀ ea sb A₁ φ cφ cm na₁ iw inf
  have hp := Y.odd
  have na := curveMapAuxCondition_transfer tg na₁
  have sy := fun O : OpenSubgroup Y.Q => (systemsCocyclesSecondHomology_holds p Y O).1 O.isOpen
  obtain ⟨K, gz⟩ := fourZerosIndependent_holds p X Y S A tg nc
  have ky : ∀ O : OpenSubgroup Y.Q, O ≤ K → SubgroupLayerCondition O.toSubgroup → CurveLayerCondition A O.toSubgroup := fun O le ch =>
    let ⟨h, x, sx⟩ := sy O
    formInjectivity_statement_holds p X hp _ A ⟨O, ⟨fun u m g => (ch (MulAut.conj g) ((continuous_const.mul continuous_id).mul continuous_const) u).2 m⟩⟩ tg (gz O le h x sx ch)
  by_cases H : ∀ U : OpenSubgroup Y.Q, ∃ O : OpenSubgroup Y.Q, O ≤ U ∧ SubgroupLayerCondition O.toSubgroup ∧
      ∀ n ∈ N, ∀ A' : Cu X Y.Q, A'.IsComposedWith A (κ n) → HoldsOffThinTorsionSet fun ζ : CharacterSpace₂ p O.toSubgroup => A.HaveEqualCocycleKernels O.toSubgroup A' ζ.1
  · refine (automorphismSubgroupStatement_holds p X hp _ A tg na _ ?_ inf).elim
    rintro _ ⟨n, hn, rfl⟩
    have ct := (ea.2.2.1 n).1
    refine ⟨ct, fun A' c => mapOfPreservedKernels_holds p X hp _ A _ A A' (κ n).toMonoidHom tg tg c ct ?_ (exists_deeper_layer_rank_one_kernel_le S characterDiscOfFreeGroup_holds qc_holds kernelValuesFinrank_holds proSigmaSurfaceGroups_holds₂ tg na nc fun U => ?_)⟩
    · obtain ⟨s, hs, s', hs', ne⟩ := na
      refine ⟨s, c.2.2.1 ▸ hs, s', c.2.2.1 ▸ hs', fun e => ne ((κ n).injective ?_)⟩
      rw [c.2.2.2] at e
      rw [map_mul, map_mul]
      exact e
    · obtain ⟨O, le, ch, u⟩ := H U
      exact ⟨O, le, ch, u n hn A' c⟩
  obtain ⟨U₀, H⟩ := not_forall.1 H
  obtain ⟨L, ny⟩ := nonabelianSubgroupLayer_of_layer_properties j_B koszulCocycleRows_holds p Y S φ.range (by
    obtain ⟨s, -, s', -, ne⟩ := na₁
    rw [cm.2.2.2] at ne
    exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, ne⟩)
  refine mapOfPreservedKernels_holds p X hp _ A P A₀ A₁ φ tg tg₀ cm cφ na₁ (exists_deeper_layer_rank_one_kernel_le S characterDiscOfFreeGroup_holds qc_holds kernelValuesFinrank_holds proSigmaSurfaceGroups_holds₂ tg na nc fun U => ?_)
  obtain ⟨O, le, ch, b⟩ := j_eq4 j_p4 p X Y S A tg nc (U ⊓ U₀ ⊓ K ⊓ L)
  obtain ⟨h, x, sx⟩ := sy O
  refine ⟨O, fun u hu => (le hu).1.1.1, ch, ?_⟩
  obtain ⟨i⟩ : Nonempty (Ix h) := let ⟨_, _, c⟩ := sx.2; ⟨.inl ⟨0, zero_lt_two.trans_le c.1⟩⟩
  obtain ⟨r, e, en⟩ := exists_enumeratesComplementOfPair i
  refine holdsOffThinTorsionSet_mono (holdsOffThinTorsionSet_and₂ (qc_holds p Y S O h x sx ch).1 ((hasBigImageAt_or_preserves_kernels be bn ms p Y S O h x sx ch X A tg nc P E A₀ μ κ N tg₀ ea sb (ky O (fun u hu => (le hu).1.2) ch) b r i e en).resolve_right
    fun h => H ⟨O, fun u hu => (le hu).1.1.2, ch, h⟩) (ny O (fun u hu => (le hu).2) ch)) ?_
  rintro ζ tr ⟨bz, c, _, ⟨u, rfl⟩, nz⟩
  exact m6 p Y S O h x sx ch X A tg nc P E A₀ μ κ N tg₀ ea sb A₁ φ r i e ζ cφ cm iw en tr bz ⟨c, u, nz⟩
end ProPGrothendieck.HyperbolicCurves
