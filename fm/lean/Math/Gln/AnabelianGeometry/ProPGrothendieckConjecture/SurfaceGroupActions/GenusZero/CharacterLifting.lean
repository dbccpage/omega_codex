import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ExactnessDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.HomomorphismAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom isZeroExtendedHom_dite)
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
theorem isPGroup_exists_zpow_zpow_eq_of_not_dvd {G : Type} [Group G] (h : IsPGroup p G) (g : G) {a : ℤ} (n : ¬ (p : ℤ) ∣ a) : ∃ b : ℤ, (g ^ a) ^ b = g := by
  obtain ⟨k, e⟩ := h g
  obtain ⟨u, b, r⟩ : IsCoprime ((p : ℤ) ^ k) a := ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 n).pow_left
  refine ⟨b, ?_⟩
  rw [← _root_.zpow_mul, mul_comm, eq_sub_of_add_eq' r, _root_.zpow_sub, mul_comm u, _root_.zpow_mul, ← Nat.cast_pow, zpow_natCast, e]
  simp
theorem exists_padic_character_lift_killing_cusps {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {g m : ℕ} {α β : Fin g → V} {x : Fin m → V}
    (P : ProP p V) (s : CuspedSurfaceGroupWeights.MarkSys p α β x) (H : Subgroup V) [H.Normal] (o : IsOpen (H : Set V)) {y : V} (n : y ∉ H) (e : y ^ p ∈ H) (c : ∀ v, ∃ a : ℤ, (y ^ a)⁻¹ * v ∈ H) (k : ∀ j, x j ∈ H) :
    ∃ l : V →* Multiplicative ℤ_[p], Continuous l ∧ l y ≠ 1 ∧ ∀ j, l (x j) = 1 := by
  have := H.quotient_finite_of_isOpen o
  have := QuotientGroup.discreteTopology o
  let θ := QuotientGroup.mk' H
  choose a ha using fun v => show ∃ a : ℕ, θ y ^ a = θ v from mem_powers_iff_mem_zpowers.2 ((c v).imp fun _ h => QuotientGroup.eq.2 h)
  have e' : θ y ^ p = 1 := (QuotientGroup.eq_one_iff _).2 e
  obtain ⟨l, l0, l1, l2, l3⟩ := CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_markLim p α β x s _ (CuspedSurfaceGroupWeights.ActionOnDouble.proP_multiplicative_padicInt p) (fun i => .ofAdd (a (α i))) (fun i => .ofAdd (a (β i))) (fun _ => 1) (by simp [CuspedSurfaceGroupWeights.rel])
  let f : Multiplicative (ZMod p) →* V ⧸ H := .mk' (fun t => θ y ^ t.toAdd.val) fun u v => by rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ e', pow_add]
  have r : ∀ v, f (ProPGroupsOfCurves.multiplicativeToZMod p (.ofAdd (a v))) = θ v := fun v => by
    rw [← ha, pow_eq_pow_mod _ e']; simp [f, ProPGroupsOfCurves.multiplicativeToZMod]
  obtain ⟨d, hd⟩ := P H o inferInstance
  have u := (s.2.2.2 _ (.of_card hd) (θ ∘ α) (θ ∘ β) (θ ∘ x) (by simpa [CuspedSurfaceGroupWeights.rel, map_list_prod, Function.comp_def] using congrArg θ s.2.2.1)).unique (y₁ := f.comp ((ProPGroupsOfCurves.multiplicativeToZMod p).comp l))
    ⟨(ProPGroupsOfCurves.isLocallyConstant_multiplicativeToZMod.comp_continuous l0).comp f, fun i => by simp [l1, r], fun i => by simp [l2, r], fun j => by simpa [l3, θ] using ((QuotientGroup.eq_one_iff _).2 (k j)).symm⟩
    ⟨(IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  exact ⟨l, l0, fun h => n (by simpa [h, θ] using (DFunLike.congr_fun u y).symm), l3⟩
theorem genusZero_UL_holds : UnramifiedHomomorphismExists := by
  intro p _ X g m α β x O y s h
  obtain ⟨t, t1, t2⟩ := (X.fr (Multiplicative (X.I → ZMod p)) (fun w => ⟨1, by apply Multiplicative.toAdd.injective; ext; simp⟩) fun i => .ofAdd (Pi.single i 1)).exists
  let π := QuotientGroup.mk' O.toSubgroup
  let V := (Subgroup.zpowers (π y)).comap π ⊓ (Subgroup.zpowers (t y)).comap t
  have o' : IsOpen ((O.toSubgroup ⊓ t.ker : Subgroup X.Q) : Set X.Q) := O.isOpen'.inter (t1.isOpen_fiber 1)
  have k1 : ∀ q ∈ O.toSubgroup, π q = 1 := fun q => (QuotientGroup.eq_one_iff q).2
  have le : O.toSubgroup ⊓ t.ker ≤ V := fun q a => ⟨⟨0, (zpow_zero _).trans (k1 q a.1).symm⟩, 0, (zpow_zero _).trans a.2.symm⟩
  have o : IsOpen (V : Set X.Q) := Subgroup.isOpen_mono le o'
  have := OpenImageReduction.compactSpace_open_subgroup o
  obtain ⟨d, hd⟩ := X.pro _ O.isOpen' O.isNormal'
  have key : ∀ c q v (a : ℤ), v ∈ ProcyclicUniformWeights.Cyc (q * x c * q⁻¹) → π y ^ a = π v → (p : ℤ) ∣ a := fun c q v a u e => by
    by_contra n
    obtain ⟨b, r⟩ := isPGroup_exists_zpow_zpow_eq_of_not_dvd (.of_card hd) (π y) n
    refine h q⁻¹ _ (Set.mem_iUnion.2 ⟨c, Subgroup.zpow_mem _ ((GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.mem_cyc_conj_iff _ _ _).1 u) b⟩) (QuotientGroup.eq.1 (show π _ = π _ from ?_))
    rw [← inv_inv q, inv_inv q⁻¹, conj_zpow]
    simp only [map_mul, map_zpow, ← e, r]
  let c0 : Fin m := ⟨0, s.1⟩
  obtain ⟨g', m', α', β', z, s', ⟨z1, z2⟩, -⟩ := GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p _ g m α β x X.pro s V o c0
  let H := (Subgroup.zpowers (π y ^ p)).comap (π.comp V.subtype)
  have : H.Normal := ⟨fun u ⟨a, e⟩ v => by
    obtain ⟨b, r⟩ := v.2.1
    refine ⟨a, e.trans (show π u = π (v * u * v.1⁻¹) from ?_)⟩
    rw [map_mul, map_mul, map_inv, ← r, ← show _ = π u from e]
    simp only [← zpow_natCast]; group⟩
  have yV : y ∈ V := ⟨Subgroup.mem_zpowers _, Subgroup.mem_zpowers _⟩
  obtain ⟨l, l0, l1, l2⟩ := exists_padic_character_lift_killing_cusps (isFreeProPOn_open_subgroup X V o).1 s' H (y := ⟨y, yV⟩)
    (Subgroup.isOpen_mono (H₁ := O.toSubgroup.subgroupOf V) (fun q a => ⟨0, (zpow_zero _).trans (k1 q a).symm⟩) (O.isOpen'.preimage continuous_subtype_val))
    (fun ⟨a, e⟩ => (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).not_dvd_one ((dvd_sub_right (dvd_mul_right _ a)).1 (key c0 1 1 _ (one_mem _) (by
      rw [_root_.zpow_sub, _root_.zpow_mul, zpow_natCast, show (π y ^ p) ^ a = π y from e]; simp))))
    ⟨1, by simp⟩ (fun v => v.2.1.imp fun a e => ⟨0, by simp [show π y ^ a = π v from e]⟩) fun j => by
      obtain ⟨c, q, e⟩ := z1 j
      obtain ⟨a, r⟩ := (z j).2.1
      obtain ⟨b, rfl⟩ := key c q _ a (e ▸ CuspedSurfaceGroupWeights.CuspGroups₂.grp_self (z j : X.Q)).1 r
      exact ⟨b, by simpa [_root_.zpow_mul] using r⟩
  refine ⟨V, _, o, ?_, isZeroExtendedHom_dite o (h := fun u => algebraMap ℚ_[p] ℂ_[p] (l u).toAdd) ((continuous_algebraMap _ _).comp (continuous_subtype_val.comp l0)) fun u v => by simp,
    by simpa [yV] using l1, fun c q j => dite_eq_right_iff.2 fun a => ?_⟩
  · obtain ⟨k, e⟩ := X.pro _ o' inferInstance
    obtain ⟨n, -, r⟩ := (Nat.dvd_prime_pow Fact.out).1 (e ▸ Subgroup.index_dvd_of_le le)
    refine (Nat.succ_le_of_lt ((Fact.out : p.Prime).two_le.lt_of_ne X.odd.symm)).trans (r ▸ Nat.le_self_pow (fun n0 => ?_) p)
    rw [n0, pow_zero, Subgroup.index_eq_one] at r
    choose a ha using fun i => (show X.z i ∈ V from r ▸ trivial).2
    have w : ∀ i j, (a i : ZMod p) * (t y).toAdd j = Pi.single (M := fun _ => ZMod p) i 1 j := fun i j => by
      simpa using congrFun (congrArg Multiplicative.toAdd ((ha i).trans (congrFun t2 i))) j
    obtain ⟨i, j, ne⟩ := exists_pair_ne X.I
    have w1 := w i i; have w2 := w j j; have w3 := w i j
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne ne.symm] at w1 w2 w3
    exact one_ne_zero (by linear_combination -w2 - a j * (t y).toAdd j * w1 + a j * (t y).toAdd i * w3 : (1 : ZMod p) = 0)
  · obtain ⟨e, v, b, r⟩ := z2 c q⁻¹
    have u : (⟨_, a⟩ : V) ∈ ProcyclicUniformWeights.Cyc (⟨v, b⟩ * z e * (⟨v, b⟩ : V)⁻¹) := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.mem_cyc_of_coe_mem_cyc _ _ (r.le ⟨(GenusZeroAndOpenSubgroups.OpenSubgroupMarkedType.mem_cyc_conj_iff _ _ _).2 (by simpa [mul_assoc] using pow_mem (CuspedSurfaceGroupWeights.CuspGroups₂.grp_self (x c)) j), a⟩)
    have : l ⟨_, a⟩ = 1 := Subgroup.topologicalClosure_minimal _ (t := l.ker) (by simp [l2]) (isClosed_eq l0 continuous_const) u
    simp [this]
end ProPGrothendieck.SurfaceGroupOuterActions.K
