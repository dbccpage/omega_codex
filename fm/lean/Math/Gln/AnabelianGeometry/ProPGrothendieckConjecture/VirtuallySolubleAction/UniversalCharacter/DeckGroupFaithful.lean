import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G K : Subgroup (MulAut Q)} {U O : Subgroup Q}
theorem mem_nn_iff {k} : k ∈ HomologyTrivialStabilizer p G U ↔ k ∈ G ∧ (∀ y, k y ∈ U ↔ y ∈ U) ∧ ∀ l : Q → ℂ_[p], IsZeroExtendedHom U l → l ∘ k = l := by
  refine and_congr_right fun _ => ⟨fun m => ?_, fun m => Subgroup.subset_closure m⟩
  refine Subgroup.closure_induction (p := fun (k : MulAut Q) _ => (∀ y, k y ∈ U ↔ y ∈ U) ∧ ∀ l : Q → ℂ_[p], IsZeroExtendedHom U l → l ∘ k = l) (fun _ m => m) ⟨fun _ => .rfl, fun _ _ => rfl⟩
    (fun a b _ _ s t => ⟨fun y => (s.1 _).trans (t.1 y), fun l h => funext fun y => (congrFun (s.2 l h) (b y)).trans (congrFun (t.2 l h) y)⟩) (fun a _ s => ⟨fun y => ?_, fun l h => funext fun y => ?_⟩) m
  · simpa using (s.1 (a⁻¹ y)).symm
  · simpa using (congrFun (s.2 l h) (a⁻¹ y)).symm
omit [TopologicalSpace Q] in
theorem dr_succ (d : ℕ) : dr K (d + 1) = ⁅dr K d, dr K d⁆ := by rw [dr, derivedSeries_succ, Subgroup.map_commutator]; rfl
omit [TopologicalSpace Q] in
theorem dr_zero : dr K 0 = K := by simp [dr, ← MonoidHom.range_eq_map]
omit [TopologicalSpace Q] in
theorem dr_le_self (d : ℕ) : dr K d ≤ K := Subgroup.map_subtype_le _
omit [TopologicalSpace Q] in
theorem le_normalizer_dr (h : ∀ g ∈ G, ∀ k ∈ K, g * k * g⁻¹ ∈ K) (d : ℕ) : G ≤ Subgroup.normalizer (dr K d : Set (MulAut Q)) := by
  have : ∀ g ∈ G, (dr K d).map (MulAut.conj g).toMonoidHom ≤ dr K d := fun g m => by
    induction d with
    | zero => rw [dr_zero]; rintro _ ⟨k, a, rfl⟩; exact h g m k a
    | succ d i => rw [dr_succ, Subgroup.map_commutator]; exact Subgroup.commutator_mono i i
  exact fun g m => Subgroup.mem_set_normalizer_iff.2 fun y => ⟨fun a => this g m ⟨y, a, rfl⟩, fun a => this _ (inv_mem m) ⟨_, a, by simp [mul_assoc]⟩⟩
theorem cr_inf₂ (a : IsOpenCharacteristicSubgroup O) (b : IsOpenCharacteristicSubgroup U) : IsOpenCharacteristicSubgroup (O ⊓ U) := ⟨a.1.inter b.1, fun k c u m => ⟨a.2 k c u m.1, b.2 k c u m.2⟩⟩
theorem ev_and₂ {R R' : Set (U → U) → Prop} (h : HoldsForDeepGroups p G U R) (h' : HoldsForDeepGroups p G U R') : HoldsForDeepGroups p G U fun N => R N ∧ R' N :=
  let ⟨O, d, a, b⟩ := h
  let ⟨O', d', a', b'⟩ := h'
  ⟨O ⊓ O', max d d', cr_inf₂ a a', fun W l e m c => ⟨b W (l.trans inf_le_left) e (le_of_max_le_left m) c, b' W (l.trans inf_le_right) e (le_of_max_le_right m) c⟩⟩
theorem ev_mono₃ {R R' : Set (U → U) → Prop} (h : HoldsForDeepGroups p G U R) (k : ∀ N, R N → R' N) : HoldsForDeepGroups p G U R' := h.imp fun _ a => a.imp fun _ b => ⟨b.1, fun W l e m c => k _ (b.2 W l e m c)⟩
theorem ho_comp_mulAut {l : Q → ℂ_[p]} (h : IsZeroExtendedHom O l) {k : MulAut Q} (c : Continuous k) (m : ∀ y, k y ∈ O ↔ y ∈ O) : IsZeroExtendedHom O (l ∘ k) :=
  ⟨h.1.comp c, fun y n => h.2.1 _ (mt (m y).1 n), fun x a y b => by simp [h.2.2 _ ((m x).2 a) _ ((m y).2 b)]⟩
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (p2 : p ≠ 2) (hQ : ProP p Q)
include p2 hQ
theorem mem_of_conj_fixes_homology (uv : ∀ W : Subgroup Q, IsOpen (W : Set Q) → ∃ (h : ℕ) (x : Fin h ⊕ Fin h → W) (χ : W →* SurfacePowerSeriesRing p h), IsUniversalSurfaceCharacter x χ) [O.Normal] (o : IsOpen (O : Set Q)) {d : Q}
    (H : ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → ∀ y ∈ O, l (d * y * d⁻¹) = l y) : d ∈ O := by
  by_contra n
  have := O.quotient_finite_of_isOpen o
  let Z := Subgroup.zpowers (d : Q ⧸ O)
  let W := Z.comap (QuotientGroup.mk' O)
  have le : O ≤ W := fun y m => show (y : Q ⧸ O) ∈ Z by rw [(QuotientGroup.eq_one_iff y).2 m]; exact one_mem _
  let _ : CommGroup Z := IsCyclic.commGroup
  have : NeZero ((Monoid.exponent Z : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  let d' : W := ⟨d, Subgroup.mem_zpowers _⟩
  obtain ⟨φ, f⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Z ℂ_[p] (a := ⟨_, d'.2⟩) fun e => n ((QuotientGroup.eq_one_iff d).1 (congrArg Subtype.val e))
  let ζ : W →* ℂ_[p] := (Units.coeHom _).comp (φ.comp ((QuotientGroup.mk' O).subgroupComap Z))
  have z1 : ∀ y : W, y.1 ∈ O → ζ y = 1 := fun y m => by
    have : (QuotientGroup.mk' O).subgroupComap Z y = 1 := Subtype.ext ((QuotientGroup.eq_one_iff _).2 m)
    simp [ζ, this]
  have zd : ζ d' ≠ 1 := fun e => f (Units.ext e)
  have cz : Continuous ζ := by
    have := QuotientGroup.discreteTopology o
    exact (continuous_of_discreteTopology (f := fun z : Z => (φ z : ℂ_[p]))).comp ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _)
  obtain ⟨h, x, χ, u⟩ := uv W (Subgroup.isOpen_mono le o)
  obtain ⟨E, k⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u)
  have e : (E ζ).toMonoidHom.comp χ = ζ := MonoidHom.ext (k ζ cz).2
  have r := (cocycles_eq_g3Z_and_finrank p2 hQ u (k ζ cz).1 (by rw [e]; exact fun o => zd (by rw [o]; rfl))).2
  rw [e] at r
  have := LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.proj d' : (W → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) ∘ₗ (ContinuousTwistedCocycles ζ).subtype) ((injective_iff_map_eq_zero _).2 ?_)
  · have := u.2.1.1
    simp only [Module.finrank_self] at *
    omega
  rintro ⟨c, m⟩ (a : c d' = 0)
  refine Subtype.ext (funext fun y => show c y = 0 from ?_)
  obtain ⟨cc, hc⟩ := mem_Zc_iff_continuous_cocycle.1 m
  obtain ⟨l, hl, el⟩ := exists_extension_of_additive_on_open o (fun y : O => c ⟨y, le y.2⟩) (cc.comp (continuous_subtype_val.subtype_mk _)) fun s t => (hc ⟨s, le s.2⟩ ⟨t, le t.2⟩).trans (by rw [z1 _ s.2, one_mul])
  let D : Subgroup W := ⟨⟨⟨{y | c y = 0}, fun {s t} (a : c s = 0) (b : c t = 0) => by simp [hc, a, b]⟩, twistedCocycle_one hc⟩, fun {s} (a : c s = 0) => by simp [twistedCocycle_inv hc, a]⟩
  have b : ∀ y : W, y.1 ∈ O → y ∈ D := fun y m => by
    have : c (d' * y * d'⁻¹) = c y := ((el ⟨_, Subgroup.Normal.conj_mem ‹_› _ m d⟩).symm.trans (H l hl y m)).trans (el ⟨y, m⟩)
    rw [hc, hc, twistedCocycle_inv hc, a] at this
    exact (mul_eq_zero.1 (show (ζ d' - 1) * c y = 0 by linear_combination this)).resolve_left (sub_ne_zero.2 zd)
  obtain ⟨i, t⟩ := y.2
  show y ∈ D
  simpa using mul_mem (zpow_mem (show d' ∈ D from a) i) (b ((d' ^ i)⁻¹ * y) (QuotientGroup.eq.1 t))
omit p2 hQ
theorem deepGroupProperties_holds : DeepGroupProperties := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 _ U₀ _ _ U _ oU
  have uv := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5
  have cG : ∀ k ∈ κ.range, Continuous k := by rintro _ ⟨e, rfl⟩; exact h6.comp (.prodMk_right e)
  generalize κ.range = G at *
  refine ⟨fun _ _ => ev_and₂, fun O le cr => ⟨fun k m => ?_, fun d => ⟨le_normalizer_dr (fun g m k n => ?_) d, dr_succ d⟩, fun K l => ?_⟩⟩
  · obtain ⟨m, k1, k2⟩ := mem_nn_iff.1 m
    have : O.Normal := ⟨fun u hu g => cr.2 (MulAut.conj g) (show Continuous fun v => g * v * g⁻¹ by fun_prop) u hu⟩
    have f : ∀ q, q⁻¹ * k q ∈ O := fun q => mem_of_conj_fixes_homology p2 hQ uv cr.1 fun l h y _ => by
      obtain ⟨y, rfl⟩ := k.surjective y
      have := congrFun (k2 _ (ho_comp_mulAut h (k := MulAut.conj q⁻¹) (show Continuous fun v => q⁻¹ * v * q⁻¹⁻¹ by fun_prop) fun y => (Subgroup.Normal.mem_comm_iff ‹_›).trans (by simp))) (q * y * q⁻¹)
      rw [show l (k y) = l y from congrFun (k2 l h) y]
      simpa [mul_assoc] using this
    have kU : ∀ y, k y ∈ U ↔ y ∈ U := fun y => by rw [← U.mul_mem_cancel_right (y := y) (le (f y))]; simp
    refine mem_nn_iff.2 ⟨m, kU, fun l h => funext fun y => ?_⟩
    by_cases n : y ∈ U
    · obtain ⟨l', h', e⟩ := exists_extension_of_additive_on_open cr.1 (fun y : O => l y) (h.1.comp continuous_subtype_val) fun s t => h.2.2 _ (le s.2) _ (le t.2)
      have w : ∀ y ∈ U, ∀ i : ℕ, l (y ^ i) = i * l y := fun y n i => by
        induction i with
        | zero => simpa using h.2.2 1 (one_mem _) 1 (one_mem _)
        | succ i s => rw [pow_succ, h.2.2 _ (pow_mem n i) _ n, s]; push_cast; ring
      have := O.quotient_finite_of_isOpen cr.1
      refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (O.index_ne_zero_of_finite)) ?_
      rw [Function.comp, ← w _ n, ← w _ ((kU y).2 n), ← e ⟨_, O.pow_index_mem y⟩, ← e ⟨_, O.pow_index_mem (k y)⟩]
      simpa using congrFun (k2 l' h') (y ^ O.index)
    · exact (h.2.1 _ (mt (kU y).1 n)).trans (h.2.1 _ n).symm
  · have s : ∀ g ∈ G, ∀ y, g y ∈ O ↔ y ∈ O := fun g m y => ⟨fun a => by simpa using cr.2 _ (cG _ (inv_mem m)) _ a, cr.2 _ (cG g m) y⟩
    have t := mul_mem (mul_mem m (mem_nn_iff.1 n).1) (inv_mem m)
    exact mem_nn_iff.2 ⟨t, s _ t, fun l h => funext fun y => by simpa using congrFun ((mem_nn_iff.1 n).2.2 _ (ho_comp_mulAut h (cG g m) (s g m))) (g⁻¹ y)⟩
  · have s := fun k : K => mem_nn_iff.1 (l k.2)
    let r : K →* MulAut U := .mk' (fun k => ⟨k.1.toEquiv.subtypeEquiv fun y => ((s k).2.1 y).symm, fun y z => Subtype.ext (map_mul k.1 _ _)⟩) fun _ _ => rfl
    refine ⟨r, Set.ext fun f => ⟨fun ⟨k, m, e⟩ => ⟨⟨k, m⟩, funext fun y => Subtype.ext (e y).symm⟩, by rintro ⟨k, rfl⟩; exact ⟨k, k.2, fun _ => rfl⟩⟩,
      fun k => ⟨((cG _ (s k).1).comp continuous_subtype_val).subtype_mk _, fun _ => rfl, fun ψ c y => ?_⟩⟩
    obtain ⟨h, x, χ, u⟩ := uv U oU
    obtain ⟨E, e⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u)
    rw [← (e ψ c).2, ← (e ψ c).2, universal_character_eq_of_padicInt_homs_eq u (fun θ d o => (exists_continuous_eval_mvPowerSeries (fun i => θ (x i) - 1) fun i => by simp [o]).imp fun v w => ⟨w.1, MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ (ub_of_uv hQ u) ((v.toMonoidHom.comp χ).eqLocus θ)
      (isClosed_eq (w.1.comp u.2.2.1) d) fun i => show v (χ _) = _ by simp [u.2.2.2, w.2])⟩) fun t d => ?_]
    obtain ⟨l', h', f⟩ := exists_extension_of_additive_on_open oU (fun y : U => zC p (t y).toAdd) (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp (continuous_toAdd.comp d)) fun _ _ => by simp
    exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective (((f (r k y)).symm.trans (congrFun ((s k).2.2 l' h') y)).trans (f y)))
end ProPGrothendieck.VirtuallySolubleAction
