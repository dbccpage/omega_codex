import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Transfer.TwistedTransfer

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology ProPGrothendieck.PadicSimpsonCocycles
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable {Q : Type} [Group Q] [TopologicalSpace Q]
theorem additive_map_pow_of_mem {A : Type} [Ring A] {O : Subgroup Q} {c : Q → A} (h : ∀ a ∈ O, ∀ b ∈ O, c (a * b) = c a + c b) {u : Q} (m : u ∈ O) (n : ℕ) : c (u ^ n) = n * c u := by
  induction n with
  | zero => simpa using h 1 O.one_mem 1 O.one_mem
  | succ n k => rw [pow_succ, h _ (pow_mem m n) _ m, k, Nat.cast_succ, add_one_mul]
theorem additive_map_conj_of_mem {A : Type} [Ring A] {O : Subgroup Q} {c : Q → A} (h : ∀ a ∈ O, ∀ b ∈ O, c (a * b) = c a + c b) {u v : Q} (m : u ∈ O) (n : v ∈ O) : c (v⁻¹ * u * v) = c u := by
  have := h _ n _ (mul_mem (mul_mem (inv_mem n) m) n)
  rw [← mul_assoc, mul_inv_cancel_left, h _ m _ n, add_comm] at this
  exact (add_left_cancel this).symm
theorem exists_characteristic_le_openSubgroup [IsTopologicalGroup Q] [CompactSpace Q] {g n : ℕ} {a b : Fin g → Q} {x : Fin n → Q} (h : ProfiniteSurfaceGroupLocal.PreAll a b x) (O : OpenSubgroup Q) : ∃ N ≤ O.toSubgroup, IsOpenCharacteristicSubgroup N := by
  have := Subgroup.finiteIndex_of_finite_quotient (H := O.toSubgroup)
  have o := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ O.isClosed)
  have := QuotientGroup.discreteTopology o
  let H := {t : Q →* Q ⧸ O.toSubgroup.normalCore // IsLocallyConstant t}
  have : Finite H := Finite.of_injective (fun t : H => (t.1 ∘ a, t.1 ∘ b, t.1 ∘ x)) fun t t' e => Subtype.ext (by
    simp only [Prod.mk.injEq] at e
    refine (h.2 _ (t'.1 ∘ a) (t'.1 ∘ b) (t'.1 ∘ x) ?_).unique ⟨t.2, congrFun e.1, congrFun e.2.1, congrFun e.2.2⟩ ⟨t'.2, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    have := congrArg t'.1 h.1
    simpa [CuspedSurfaceGroupWeights.rel, map_list_prod, List.map_ofFn, Function.comp_def] using this)
  exact ⟨⨅ t : H, t.1.ker, fun u m => Subgroup.normalCore_le _ ((QuotientGroup.eq_one_iff u).1
    (Subgroup.mem_iInf.1 m ⟨QuotientGroup.mk' _, (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk⟩)),
    by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun q => q.2 {1}, fun κ c u m => Subgroup.mem_iInf.2 fun t => Subgroup.mem_iInf.1 m ⟨t.1.comp κ.toMonoidHom, t.2.comp_continuous c⟩⟩
end
theorem characteristicLevels_cofinal_holds : ProPGrothendieck.MarkedSurfaceGroups.WeightsReadOnLevels := by
  intro p _ Q E _ _ _ _ _ _ _ _ _ _ _ _ j κ r _ jc ji _ _ _ hj _ g n a b x pa H O f fc
  classical
  obtain ⟨N, le, cr⟩ := exists_characteristic_le_openSubgroup pa.2 O
  have nn : N.Normal := ⟨fun u m q => cr.2 (MulAut.conj q) (show Continuous fun u => q * u * q⁻¹ by fun_prop) u m⟩
  have := N.quotient_finite_of_isOpen cr.1
  have := Subgroup.finiteIndex_of_finite_quotient (H := N)
  obtain ⟨ι, _, _, q, σ, hq, -, hσ⟩ := HyperbolicCurves.exists_transversal_perm_action O.toSubgroup N inferInstance
  let T : (Q → ℂ_[p]) →ₗ[ℂ_[p]] O → ℂ_[p] := ∑ i, LinearMap.funLeft _ _ fun u : O => (q i)⁻¹ * u.1 ^ N.index * q i
  have hT : ∀ ψ u, T ψ u = ∑ i, ψ ((q i)⁻¹ * u.1 ^ N.index * q i) := fun ψ u => by simp [T]
  let G : Q → ℂ_[p] := fun u => if m : u ∈ O then (f ⟨u, m⟩).toAdd else 0
  have ga : ∀ u ∈ O.toSubgroup, ∀ v ∈ O.toSubgroup, G (u * v) = G u + G v := fun u (m : u ∈ O) v (k : v ∈ O) => by
    simp only [G, dif_pos m, dif_pos k, dif_pos (mul_mem m k)]
    exact congrArg Multiplicative.toAdd (f.map_mul ⟨u, m⟩ ⟨v, k⟩)
  have gc : ContinuousOn G O := continuousOn_iff_continuous_restrict.2 ((continuous_toAdd.comp fc).congr fun u => (show G u.1 = _ from dif_pos u.2).symm)
  have cl : IsClopen (N : Set Q) := ⟨N.isClosed_of_isOpen cr.1, cr.1⟩
  have k := H N cr ((N : Set Q).indicator G) ⟨continuous_if (by simp [cl.frontier_eq]) (by simpa [cl.1.closure_eq] using gc.mono le) continuousOn_const, fun u m => Set.indicator_of_notMem m _,
    fun u m v o => by rw [Set.indicator_of_mem m, Set.indicator_of_mem o, Set.indicator_of_mem (mul_mem m o : u * v ∈ N), ga _ (le m) _ (le o)]⟩
  have e : T ((N : Set Q).indicator G) = ((Fintype.card ι : ℂ_[p]) * N.index) • fun u => (f u).toAdd := funext fun u => by
    rw [hT, Finset.sum_congr rfl fun i _ => (Set.indicator_of_mem (nn.conj_mem' _ (N.pow_index_mem u.1) (q i)) G).trans ((additive_map_conj_of_mem ga (pow_mem u.2 _) (hq i)).trans (additive_map_pow_of_mem ga u.2 _))]
    simp [G, mul_assoc]
  rw [← Submodule.smul_mem_iff _ (show (Fintype.card ι : ℂ_[p]) * N.index ≠ 0 from mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 N.index_ne_zero_of_finite)), ← e, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_ k
  rintro ψ ⟨h, m, m1, ev⟩
  obtain ⟨c, z, hc⟩ := HyperbolicCurves.exists_cocycle_twisted_transfer (p := p) ⟨⟨N, cr.1⟩, nn⟩ (HyperbolicCurves.d1_zero _) (fun u o => ⟨le o, rfl⟩) hq hσ (l := ψ) ⟨continuousOn_const, h.1.continuousOn, rfl, fun u o v o' => ⟨by simp, by simpa using h.2.2 u o v o'⟩⟩
  have ca : ∀ u ∈ O.toSubgroup, ∀ v ∈ O.toSubgroup, c (u * v) = c u + c v := fun u o v o' => by simpa using (z.2.2.2 u o v o').2
  have tc : ∀ u, T ψ u = N.index * c u := fun u => by rw [hT, ← additive_map_pow_of_mem ca u.2, hc _ (N.pow_index_mem u.1)]; simp
  have nr : ∀ y, ∀ᶠ e in 𝓝 (1 : E), y⁻¹ * κ e y ∈ N := fun y => by
    have : Continuous fun e => κ e y := (jc.isClosedEmbedding ji).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hj]; fun_prop)
    exact (continuous_const.mul this).continuousAt.preimage_mem_nhds (cr.1.mem_nhds (by simp))
  refine Submodule.subset_span ⟨by rw [funext tc]; exact continuous_const.mul z.2.1.restrict, fun u v => by rw [tc, tc, tc, ← mul_add]; exact congrArg _ (ca _ u.2 _ v.2), m, m1,
    (ev.and (eventually_all.2 fun i => nr (q i))).mono fun e ⟨a, b⟩ _ u v o => ?_⟩
  rw [hT, hT, padicAbsGalois_smul_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ((additive_map_conj_of_mem h.2.2 (nn.conj_mem' _ (N.pow_index_mem v.1) (q i)) (b i)).symm.trans (congrArg ψ ?_)).trans (a _)
  rw [map_mul, map_mul, map_inv, map_pow, show κ e u = v from o.symm]
  group
end ProPGrothendieck.MarkedSurfaceGroups
