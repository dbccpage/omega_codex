import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.PointValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Tower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : HyperbolicCurves.Cu X Q} {B D : Subgroup (padicAbsGaloisGroup p)} {y : Q}
theorem Nr_res_mem_of_closed_relIndex_ne_zero (c : IsClosed (B : Set (padicAbsGaloisGroup p))) (i : B.relIndex D ≠ 0) (X : ClosedCurveField p) : HyperbolicCurves.HoldsNearIdentity₃ X fun s => X.res s ∈ D → X.res s ∈ B := by
  have : (B.subgroupOf D).FiniteIndex := ⟨i⟩
  obtain ⟨U, u, e⟩ := isOpen_induced_iff.1 ((B.subgroupOf D).isOpen_of_isClosed_of_finiteIndex (c.preimage continuous_subtype_val))
  obtain ⟨E, _, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (u.mem_nhds (e.ge (B.subgroupOf D).one_mem))
  obtain ⟨a, rfl⟩ : ∃ a : Qb p, IntermediateField.adjoin ℚ_[p] {a} = E := (Field.exists_primitive_element ℚ_[p] E).elim fun a r =>
    ⟨a, by rw [← IntermediateField.lift_adjoin_simple, r, IntermediateField.lift_top]⟩
  have st : MulAction.stabilizer (padicAbsGaloisGroup p) a ≤ (IntermediateField.adjoin ℚ_[p] {a}).fixingSubgroup := (IntermediateField.le_iff_le _ _).1 (IntermediateField.adjoin_simple_le_iff.2 fun g => g.2)
  exact ⟨{X.c a}, Set.finite_singleton _, fun s m d => (Set.ext_iff.1 e ⟨_, d⟩).1 (h (st (X.c.injective ((c_res_eq_apply_c s a).trans (mem_Fx_iff_forall_apply_eq.1 m _ rfl)))))⟩
theorem keepsPowerLines_conj [CompactSpace Q] [T2Space Q] (h : KeepsPowerLines A B y) {s κ} (g : A.IsCompatibleAutomorphismPair s κ) (n : ∀ b ∈ B, (X.res s)⁻¹ * b * X.res s ∈ B) : KeepsPowerLines A B (κ y) := fun O k ch m => by
  rw [← map_pow] at m ⊢
  obtain ⟨S, f, a⟩ := h O k ch ((ch κ g.1 _).1 m)
  refine ⟨s '' S, f.image _, ?_⟩
  rintro μ ⟨t, b, c, d⟩ l l' z z'
  simpa using a _ ⟨s⁻¹ * t * s, mem_Fx_iff_forall_apply_eq.2 fun x o => s.symm_apply_eq.2 (mem_Fx_iff_forall_apply_eq.1 b _ ⟨x, o, rfl⟩), by simpa using n _ c, galois_action_graph_mul (galois_action_graph_mul (galois_action_graph_inv g) d) g⟩ _ _
    (zc_comp_mulAut_of_mapsTo z g.1 fun u => (ch κ g.1 u).2) (zc_comp_mulAut_of_mapsTo z' g.1 fun u => (ch κ g.1 u).2)
end
theorem keptPowerLinesTrivialSubnormal_of_bigLayersCofinal (bg : BigLayersCofinal) (op : OpenPartsConjugateCharacters) (wg : FinitelyManyWalls₂) (zt : KeptPowerLinesTrivial) : KeptPowerLinesTrivialSubnormal := by
  intro p _ X Y S A tg nc n
  induction n with
  | zero => rintro _ y rfl - h; exact zt p X Y S A tg nc y h
  | succ n ih =>
  intro B y sn io pk
  obtain ⟨c, D, le, st, sd⟩ := id sn
  refine ih D y sd (fun T f => (io T f).imp fun κ ⟨⟨s, a, b, d⟩, e⟩ => ⟨⟨s, a, le b, d⟩, e⟩) fun O k ch m => ?_
  rcases st with st | st
  · obtain ⟨T, f, a⟩ := pk O k ch m
    obtain ⟨T', f', b⟩ := nearOne_inter (Nr_res_mem_of_closed_relIndex_ne_zero c st X) (R' := (· ∈ X.PointwiseFixingSubgroup T)) ⟨T, f, fun _ => id⟩
    exact ⟨T', f', fun κ ⟨s, d, e, g⟩ => a κ ⟨s, (b s d).2, (b s d).1 e, g⟩⟩
  obtain ⟨S₀, f₀, ir⟩ := op p X Y S A tg nc
  obtain ⟨O', lo, ch', big⟩ := bg p X Y S A tg nc _ B S₀ O sn io f₀
  obtain ⟨h, x, sx⟩ := (systemsCocyclesSecondHomology_holds p Y O').1 O'.isOpen
  obtain ⟨i⟩ : Nonempty (Ix h) := let ⟨_, _, c⟩ := sx.2; ⟨.inl ⟨0, zero_lt_two.trans_le c.1⟩⟩
  obtain ⟨r, e, en⟩ := exists_enumeratesComplementOfPair i
  obtain ⟨ψ, -, bz⟩ := big h x r i e sx en
  have := O'.toSubgroup.quotient_finite_of_isOpen O'.isOpen
  obtain ⟨j, j0, -, hj⟩ := O'.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite (y ^ k)
  suffices H : ∃ T : Set X.Ω, T.Finite ∧ ∀ κ ∈ InducedAutomorphisms A D T, IsProportionalOnHoms p O'.toSubgroup (κ ((y ^ k) ^ j)) ((y ^ k) ^ j) from H.imp fun T a => ⟨a.1, fun κ b l l' z z' => by
    have m' := b.elim fun s d => (ch κ d.2.2.1 _).2 m
    have := a.2 κ b l l' (d1_mono lo z fun _ _ => rfl) (d1_mono lo z' fun _ _ => rfl)
    rw [map_pow κ _ j, additive_cocycle_pow z m, additive_cocycle_pow z m', additive_cocycle_pow z' m, additive_cocycle_pow z' m'] at this
    exact mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.2 j0.ne')) (by linear_combination this)⟩
  have pz : KeepsPowerLines A B ((y ^ k) ^ j) := fun O a b d => by simp only [← pow_mul] at d ⊢; exact pk O _ b d
  generalize (y ^ k) ^ j = z at hj pz
  by_cases nz : IsSeenByHom p O'.toSubgroup z
  swap
  · refine ⟨∅, Set.finite_empty, fun κ _ l l' a b => ?_⟩
    rw [show l z = 0 from by_contra fun o => nz ⟨hj, l, a, o⟩, show l' z = 0 from by_contra fun o => nz ⟨hj, l', b, o⟩, mul_zero, zero_mul]
  obtain ⟨W, hW⟩ := exists_openSubgroup_isProportionalOnHoms O'.isOpen hj (fun u => IsSeenByHom p O'.toSubgroup u ∧ KeepsPowerLines A B u) fun f hf => wg p Y S O' h x sx ch' X A tg nc B S₀ r i e ψ f en bz
    (fun ζ T a b d => pow_one ζ.1 ▸ ir B _ h x r i e ζ T 1 c sx ch' en a b d (Fact.out : p.Prime).not_dvd_one) hf
  obtain ⟨T, f, a⟩ := ((galoisActionAndLayers_holds p X Y.odd _ A tg).2.2.1 W).1
  refine ⟨T, f, fun κ ⟨s, b, d, g⟩ => ?_⟩
  obtain ⟨κ', g', t⟩ := a s b
  obtain rfl := (galoisActionAndLayers_holds p X Y.odd _ A tg).2.1 s _ _ g g'
  obtain ⟨-, l, zl, l1⟩ := nz
  have ci := continuous_mulAut_inv₃ g.1
  exact hW _ ⟨⟨(ch' κ g.1 _).2 hj, _, zc_comp_mulAut_of_mapsTo zl ci fun u => (ch' _ ci u).2, by simpa using l1⟩, keepsPowerLines_conj pz g fun b o => st.conj_mem' ⟨b, le o⟩ o ⟨_, d⟩⟩ (t _)
end ProPGrothendieck.CurvesOverTowers
