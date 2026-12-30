import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.UnipotentCommutators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.FreeSubgroupKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CharacterTransfer.InvariantCharacter

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions MulAut ProPGrothendieck.IR
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.L0 (Qb)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {X : Mx (cy p K Ω) g n P E} {ι : Ω →+* Qb p} (Y : LocalTripod X ι) (a : P)
variable [Pf P] [Pf E] {Y a} (H : TripodConjugateCondition Y a) {α : P →* Multiplicative (ZMod (p ^ 1))} (lc : IsLocallyConstant α) (αa : α a = ofAdd 1) {A : α.ker} (hA : A.1 = a ^ p ^ 1) {B : ℤ → α.ker} (hB : ∀ k, (B k).1 = a ^ k * Y.i (Y.c 1) * (a ^ k)⁻¹)
include H lc αa hA hB
theorem ker_compact_proP_free_basis (r : ℤ) : CompactSpace α.ker ∧ ProP p α.ker ∧ ThirdAuxCondition p fun j : Option (Fin (p ^ 1)) => j.elim A fun j => B (r + j.1) := by
  refine ⟨isCompact_iff_compactSpace.1 (lc.isClosed_fiber 1).isCompact, fun N o _ => ?_, fun D _ _ d v => ?_⟩
  · obtain ⟨e, q⟩ := X.S.pro ⟨N.map α.ker.subtype, (lc.isOpen_fiber 1).isOpenMap_subtype_val _ o⟩
    exact ((Nat.dvd_prime_pow hp.1).1 (q ▸ Dvd.intro _ (Subgroup.index_map_of_injective N Subtype.val_injective).symm)).imp fun _ => And.right
  have F := fv_of_fe (AbsoluteGenusZero.fs_holds p 1 P _ ⊤ α.ker _ (α.comp (Subgroup.subtype _)) (AbsoluteGenusZero.l2_eqv (finSuccEquiv 1).symm (tripodConjugateCondition_conj_zpow H r).1) (lc.comp_continuous continuous_subtype_val)
    (fun i y e => (congrArg α e).trans (by rcases i with _ | i; exact αa; fin_cases i; exact (congrArg α (hB r).symm).trans (B r).2)) (by ext; simp))
  refine (existsUnique_congr fun t => and_congr_right' ?_).1 (F D d (v ∘ Option.map Prod.snd))
  simp only [Option.forall, Prod.forall, Fin.forall_fin_one]
  exact and_congr (Eq.congr_left (congrArg t (Subtype.ext hA.symm))) (forall_congr' fun j => Eq.congr_left (congrArg t (Subtype.ext
    (show a ^ j.1 * (a ^ r * Y.i (Y.c 1) * (a ^ r)⁻¹) * (a ^ j.1)⁻¹ = (B _).1 by rw [hB]; group))))
variable {h : ℕ} {l : α.ker →* PadicCoordinateGroup p h} (cl : Continuous l) {ρ : ZMod (p ^ 1) ↪ Fin h} (lB : ∀ k : ℤ, l (B k) = ofAdd (Pi.single (ρ k) 1))
include cl lB
set_option maxHeartbeats 800000 in
theorem e1_fr [IsAlgClosure K Ω] (ku : TwoKummerClasses) (p2 : p ≠ 2) (el : ∀ᶠ σ in 𝓝 1, ∃ e d, GaloisTripodCompatibility Y a σ e d) : Fr Y l ![eR Y a (p ^ 1 - 2), eR Y a⁻¹ 1] ![-Pi.single (ρ 1) 1, Pi.single (ρ 0) 1] ∧
    VirtuallySolubleAction.HoldsOffFinitelyManyWalls {1} 1 fun ω => ∀ f ∈ ContinuousTwistedCocycles (ω.comp l), (∀ j : Fin (p ^ 1), f (B (1 + j.1)) = 0) → f ∈ VanishingCrossedHoms X (ω.comp l) (⋃ k, (![eR Y a (p ^ 1 - 2), eR Y a⁻¹ 1] k : Set P)) := by
  obtain ⟨_, pp, fv⟩ := ker_compact_proP_free_basis H lc αa hA hB 1
  have q3 : 2 < p ^ 1 := by have := hp.1.two_le; simp; omega
  have : T2Space (PadicCoordinateGroup p h) := inferInstanceAs (T2Space (Fin h → ℤ_[p]))
  have cα := lc.continuous
  have αb : α (Y.i (Y.c 1)) = 1 := by simpa [hB] using (B 0).2
  let i : Y.D →* α.ker := Y.i.toMonoidHom.codRestrict _ (e1_D H cα αb)
  have ci : ∀ r : P, Continuous fun d => conjNormal r (i d) := fun r => Continuous.subtype_mk (show Continuous fun d => r * Y.i d * r⁻¹ by fun_prop) _
  have i1 : ∀ k : ℤ, conjNormal (a ^ k) (i (Y.c 1)) = B k := fun k => Subtype.ext (hB k).symm
  have i0 : ∀ k : ℤ, conjNormal (a ^ k) (i (Y.c 0)) = (B (k + 1))⁻¹ := fun k => Subtype.ext (show a ^ k * Y.i (Y.c 0) * (a ^ k)⁻¹ = (B _).1⁻¹ by rw [H.2.1, hB]; group)
  have BA : ∀ k : ℤ, B (k + (p ^ 1 : ℕ)) = A * B k * A⁻¹ := fun k => Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv, hA, hB]; group)
  have ne : ∀ {k m : ℤ}, k < m → m < k + (p ^ 1 : ℕ) → ρ k ≠ ρ m := fun u v o => (Int.le_of_dvd (sub_pos.2 u) ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (ρ.injective o))).not_gt (by omega)
  have n01 : ρ 0 ≠ ρ 1 := by simpa using ne (k := 0) (m := 1) one_pos (by omega)
  have dc : ∀ (r : P) (k : ℤ), α r = ofAdd (k : ZMod _) → ∀ y, l (conjNormal r y) = l (conjNormal (a ^ k) y) := fun r k o y => by
    have m : r * (a ^ k)⁻¹ ∈ α.ker := by simp [o, αa, ← ofAdd_zsmul]
    generalize a ^ k = s at m
    rw [show conjNormal r y = ⟨_, m⟩ * conjNormal s y * ⟨_, m⟩⁻¹ from Subtype.ext (by simp [mul_assoc]), map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  have j0 : (B 0).1⁻¹ = a⁻¹ ^ 1 * Y.i (Y.c 0) * (a⁻¹ ^ 1)⁻¹ := by rw [hB, H.2.1]; group
  have cm : ∀ G : Subgroup α.ker, IsClosed (G : Set α.ker) → IsClosed (G.map α.ker.subtype : Set P) := fun G => (lc.isClosed_fiber 1).isClosedMap_subtype_val _
  have r0 : ∀ G : Subgroup α.ker, IsClosed (G : Set α.ker) → (∀ k : ℕ, 1 ≤ k → k < p ^ 1 → B k ∈ G) → eR Y a (p ^ 1 - 2) ≤ G.map α.ker.subtype := fun G c m => e1_le (cm G c) fun k u v => Fin.forall_fin_two.2
    ⟨⟨_, inv_mem (m (k + 1) (by omega) (by omega)), (congrArg Subtype.val (i0 k)).symm.trans (by rw [zpow_natCast]; rfl)⟩, _, m k u (by omega), (hB k).trans (by rw [zpow_natCast]; rfl)⟩
  have r1 : ∀ G : Subgroup α.ker, IsClosed (G : Set α.ker) → B (-1) ∈ G → B 0 ∈ G → eR Y a⁻¹ 1 ≤ G.map α.ker.subtype := fun G c m m' => e1_le (cm G c) fun k u v => le_antisymm u v ▸ Fin.forall_fin_two.2
    ⟨⟨_, inv_mem m', j0⟩, _, m, (hB _).trans (by simp; rfl)⟩
  have mi : ∀ {G : Subgroup α.ker} {y : α.ker}, y.1 ∈ G.map α.ker.subtype → y ∈ G := (Subgroup.mem_map_iff_mem Subtype.val_injective).1
  have m0 : ∀ k : ℕ, 1 ≤ k → k < p ^ 1 → (B k).1 ∈ eR Y a (p ^ 1 - 2) := fun k u v => by
    obtain _ | _ | k := k
    · omega
    · simpa [hB] using e1_mem (Y := Y) (a := a) le_rfl (show 1 ≤ p ^ 1 - 2 by omega) (Y.c 1)
    exact inv_mem_iff.1 (Set.mem_of_eq_of_mem ((congrArg Subtype.val (i0 (k + 1 : ℕ))).symm.trans (by rw [zpow_natCast]; rfl)) (e1_mem k.succ_pos (by omega) (Y.c 0)))
  have m1 : (B (-1)).1 ∈ eR Y a⁻¹ 1 := by simpa [hB] using e1_mem (Y := Y) (a := a⁻¹) le_rfl le_rfl (Y.c 1)
  have m2 : (B 0).1 ∈ eR Y a⁻¹ 1 := inv_mem_iff.1 (Set.mem_of_eq_of_mem j0 (e1_mem le_rfl le_rfl (Y.c 0)))
  have d0 : B 0 = i (Y.c 1) := by simpa using (i1 0).symm
  have d1 : B 1 = i (Y.c 0)⁻¹ := by simpa [inv_eq_iff_eq_inv] using (i0 0).symm
  have wl : ∀ {R : (PadicCoordinateGroup p h →* ℂ_[p]) → Prop}, (∀ ω : PadicCoordinateGroup p h →* ℂ_[p], Continuous ω → (∀ k, ω.comp l (B k) ≠ 1 ∧ ω.comp l ((B k)⁻¹ * B (k + 1)) ≠ 1) → R ω) → VirtuallySolubleAction.HoldsOffFinitelyManyWalls {1} 1 R := fun w =>
    ⟨(Finset.univ.image fun s => ofAdd (Pi.single s 1)) ∪ Finset.univ.offDiag.image fun s : Fin h × Fin h => (ofAdd (Pi.single s.1 1))⁻¹ * ofAdd (Pi.single s.2 1), by
      simp only [Finset.forall_mem_union, Finset.forall_mem_image, Finset.mem_offDiag, Set.mem_singleton_iff, inv_mul_eq_one]
      exact ⟨by simp, fun s o e => by simpa [o.2.2] using congrFun (ofAdd.injective e) s.1⟩, fun ω c _ o => w ω (IsLocallyConstant.continuous c) fun k => ⟨o _ (by simp [lB]), o _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨(ρ k, ρ (k + 1 : ℤ)), Finset.mem_offDiag.2 ⟨by simp, by simp, ne (by omega) (by omega)⟩, by rw [map_mul, map_inv, lB, lB]⟩))⟩⟩
  have k1 : ∀ (ω : PadicCoordinateGroup p h →* ℂ_[p]) r y, ω.comp l (r * y * r⁻¹ * y⁻¹) = 1 := fun ω r y => by simp only [MonoidHom.comp_apply, map_mul l, map_inv l]; simp
  have hz : ∀ ω : PadicCoordinateGroup p h →* ℂ_[p], (∀ k, ω.comp l (B k) ≠ 1 ∧ ω.comp l ((B k)⁻¹ * B (k + 1)) ≠ 1) → ∀ f ∈ ContinuousTwistedCocycles (ω.comp l), (∀ j : Fin (p ^ 1), f (B (1 + j.1)) = 0) → f ∈ VanishingCrossedHoms X (ω.comp l) (⋃ k, (![eR Y a (p ^ 1 - 2), eR Y a⁻¹ 1] k : Set P)) := fun ω w f m z => by
    have z' : ∀ k : ℕ, 1 ≤ k → k ≤ p ^ 1 → B k ∈ crossedHomZeroSubgroup (continuous_and_cocycle_of_mem_Zc₂ m).2 := fun k u v => Set.mem_of_eq_of_mem (congrArg B (by simp only; omega)) (z ⟨k - 1, by omega⟩)
    have c : IsClosed (crossedHomZeroSubgroup (continuous_and_cocycle_of_mem_Zc₂ m).2 : Set α.ker) := isClosed_eq (continuous_and_cocycle_of_mem_Zc₂ m).1 continuous_const
    refine ⟨m, fun y u v => u.elim (fun u => (Fin.exists_fin_two.1 (Set.mem_iUnion.1 u)).elim (fun u => mi (r0 _ c (fun k s t => z' k s t.le) u)) fun u => ?_) fun u => ?_⟩
    · have := mi (r1 ((crossedHomZeroSubgroup (continuous_and_cocycle_of_mem_Zc₂ m).2).comap (conj A).toMonoidHom) (c.preimage (show Continuous fun x => A * x * A⁻¹ by fun_prop)) (Subgroup.mem_comap.2 (Set.mem_of_eq_of_mem ((BA (-1)).symm.trans (congrArg B (by omega))) (z' (p ^ 1 - 1) (by omega) (by omega))))
        (Subgroup.mem_comap.2 (Set.mem_of_eq_of_mem ((BA 0).symm.trans (congrArg B (by omega))) (z' _ (by omega) le_rfl))) u)
      exact (mul_eq_zero.1 ((crossedHom_conj_of_mem_ker (continuous_and_cocycle_of_mem_Zc₂ m).2 A v).symm.trans this)).resolve_left ((Group.isUnit A).map _).ne_zero
    obtain ⟨t, u⟩ := (H.2.2 _).1 u
    obtain ⟨r, u⟩ := isConj_iff.1 u
    obtain rfl : conjNormal r (i (Y.T.c 2 t)) = y := Subtype.ext u
    have := crossedHom_commutator_eq_zero_relation (continuous_and_cocycle_of_mem_Zc₂ m).2 (r := conjNormal r (i (Y.c 2))) (y := conjNormal r (i (Y.T.c 2 t))) (by simp [LocalTripod.c, ← map_mul, ← map_inv, twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ m).2])
    obtain ⟨k, e⟩ := ZMod.intCast_surjective (α r).toAdd
    rw [v, sub_self, zero_mul, MonoidHom.comp_apply, dc r k (by simp [e]), show Y.c 2 = (Y.c 0 * Y.c 1)⁻¹ from third_mark_eq_inv_mul Y.T, map_inv, map_inv, map_mul, map_mul, i0, i1, mul_inv_rev, inv_inv] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (w k).2)
  have nO : ∀ e, (∀ y, α (KernelConj X e y) = α y) → ActionSetCondition X e α.ker := fun e o => nm_iff_forall_mem_iff.2 fun x => by simp [o]
  have cp : ∀ s, IsClosed (((AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ => ℤ_[p]) s)).comp l).ker : Set α.ker) := fun s => isClosed_eq (X := ℤ_[p]) ((continuous_apply s).comp cl) continuous_const
  refine ⟨⟨⟨lc.isOpen_fiber 1, cl, by rintro _ ⟨d, rfl⟩; exact (i d).2, Fin.forall_fin_two.2 ⟨fun y e => ?_, fun y e => ?_⟩⟩, Fin.forall_fin_two.2 ⟨⟨(r0 ⊤ isClosed_univ fun _ _ _ => trivial).trans (Subgroup.map_subtype_le _), ⟨_, rfl⟩,
    ⟨ρ 0, by simp [n01], fun y m => mi (r0 _ (cp _) (fun k u v => show (l _).toAdd _ = 0 from lB k ▸ Pi.single_eq_of_ne (by simpa using ne (k := 0) (m := k) (by omega) (by omega)) _) m)⟩,
    el.mono fun σ ⟨e, d, o⟩ => ⟨e, o.1, nO e (hom_invariant_of_kills_mark H cα αb o), o.2.1, actionSetCondition_of_range o.2.1 o.2.2.1 _⟩⟩, (r1 ⊤ isClosed_univ trivial trivial).trans (Subgroup.map_subtype_le _), ⟨_, rfl⟩,
    ⟨ρ 1, by simp [n01.symm], fun y m => mi (r1 _ (cp _) (show (l _).toAdd _ = 0 from lB _ ▸ Pi.single_eq_of_ne (by simpa using (ne (k := -1) (m := 1) (by omega) (by omega)).symm) _) (show (l _).toAdd _ = 0 by simp [lB, n01.symm]) m)⟩,
    el.mono fun σ ⟨e, d, o⟩ => ?_⟩, LinearIndependent.pair_iff.2 fun s t e => ⟨by simpa [n01.symm] using congrFun e (ρ 1), by simpa [n01] using congrFun e (ρ 0)⟩, wl fun ω c w => ⟨fun f m => ⟨m.1, fun y _ v => ?_⟩, fun o => ?_⟩, ?_⟩, wl fun ω _ => hz ω⟩
  · rw [show y = (B 1)⁻¹ by rw [d1, map_inv, inv_inv]; exact Subtype.ext e, map_inv, lB]; ext s; simp [Pi.single_apply]
  · rw [show y = B 0 from d0 ▸ Subtype.ext e, lB]; ext s; simp [Pi.single_apply]
  · have n : ActionSetCondition X (X.j (Y.i d) * e) (Set.range Y.i) := nm_iff_forall_mem_iff.2 fun x => (nm_iff_forall_mem_iff.1 o.2.1 x).trans (by
      rw [map_mul, kernelConj_j_eq_conj]; exact ((Y.i.toMonoidHom.range.mul_mem_cancel_right (inv_mem ⟨d, rfl⟩)).trans (Y.i.toMonoidHom.range.mul_mem_cancel_left ⟨d, rfl⟩)).symm)
    exact ⟨_, fun y => by simpa [(X.ex _).2 ⟨Y.i d, rfl⟩] using o.1 y, nO _ fun y => by simp [kernelConj_j_eq_conj, hom_invariant_of_kills_mark H cα αb o], n, actionSetCondition_of_range (d := d⁻¹) n (conj_relation_iff_eq_action_apply.2 (by simp [kernelConj_j_eq_conj, ← conj_relation_iff_eq_action_apply.1 o.2.2.1])) 1⟩
  · obtain ⟨x, e⟩ : ∃ x, f (B 0) = x * (ω.comp l (B 0) - 1) := ⟨_, (div_mul_cancel₀ _ (sub_ne_zero.2 (w 0).1)).symm⟩
    have bd : ∀ (G : Subgroup P) k y, (G : Set P) ⊆ Set.range Y.i ∪ ⋃ k, (![eR Y a (p ^ 1 - 2), eR Y a⁻¹ 1] k : Set P) → (B k).1 ∈ G → y.1 ∈ G → f (B k) = x * (ω.comp l (B k) - 1) → f y - x * (ω.comp l y - 1) = 0 := fun G k y s u v e =>
      mul_left_cancel₀ (sub_ne_zero.2 (w k).1) (by linear_combination crossedHom_commutator_eq_zero_relation (continuous_and_cocycle_of_mem_Zc₂ m.1).2 (m.2 _ (.inl (s (mul_mem (mul_mem (mul_mem u v) (inv_mem u)) (inv_mem v)))) (k1 ω _ _)) + (ω.comp l y - 1) * e)
    have z : ∀ s t, f (s * t) - x * (ω.comp l (s * t) - 1) = f s - x * (ω.comp l s - 1) + ω.comp l s * (f t - x * (ω.comp l t - 1)) := fun s t => by rw [(continuous_and_cocycle_of_mem_Zc₂ m.1).2, map_mul]; ring
    have b1 := fun k u v => bd _ 1 _ (fun _ o => .inr (Set.mem_iUnion.2 ⟨0, o⟩)) (m0 1 le_rfl (by omega)) (m0 k u v) (sub_eq_zero.1 (bd Y.i.toMonoidHom.range 0 _ Set.subset_union_left ⟨_, congrArg Subtype.val d0.symm⟩ ⟨_, congrArg Subtype.val d1.symm⟩ e))
    have bA : A ∈ crossedHomZeroSubgroup (f := fun y => f y - x * (ω.comp l y - 1)) z := by
      have := z (B (p ^ 1 - 1 : ℕ)) A
      rw [b1 _ (by omega) (by omega), show _ * A = A * B (-1) from eq_mul_inv_iff_mul_eq.1 ((congrArg B (by omega)).trans (BA _)), z, bd _ 0 _ (fun _ o => .inr (Set.mem_iUnion.2 ⟨1, o⟩)) m2 m1 e] at this
      exact mul_left_cancel₀ (sub_ne_zero.2 (w (p ^ 1 - 1 : ℕ)).1) (by linear_combination -this)
    have := mem_closed_subgroup_of_basis_mem₂ pp (ker_compact_proP_free_basis H lc αa hA hB 0).2.2 (crossedHomZeroSubgroup (f := fun y => f y - x * (ω.comp l y - 1)) z) (isClosed_eq ((continuous_and_cocycle_of_mem_Zc₂ m.1).1.sub (continuous_const.mul ((c.comp cl).sub continuous_const))) continuous_const)
      (Option.forall.2 ⟨bA, fun j => show B (0 + j.1) ∈ _ from (zero_add (j.1 : ℤ)).symm ▸ j.1.eq_zero_or_pos.elim (fun o => o.symm ▸ sub_eq_zero.2 e) fun o => b1 _ o j.2⟩) y
    simpa [v] using show f y - x * (ω.comp l y - 1) = 0 from this
  · obtain ⟨χ, u⟩ : ∃ χ, IsUniversalCharacter₃ (p := p) (h := h) χ := by unfold IsUniversalCharacter₃; convert VirtuallySolubleAction.exists_character_single_eq_one_add_X (p := p) (I := Fin h)
    obtain ⟨F, mF, eF⟩ := exists_crossedHom_mvPowerSeries_with_values pp fv (ψ := χ.comp l) (u.1.comp cl) fun j => j.elim 1 fun _ => 0
    obtain ⟨v, v1, rfl⟩ := exists_ringHom_comp_universal_character u c
    have m : v ∘ F ∈ ContinuousTwistedCocycles ((v.toMonoidHom.comp χ).comp l) := VirtuallySolubleAction.le_map mF v1
    have z : ∀ j : Fin (p ^ 1), (v ∘ F) (B (1 + j.1)) = 0 := fun j => (congrArg v (congrFun eF (some j))).trans v.map_zero
    have e := crossedHom_commutator_eq_zero_relation (continuous_and_cocycle_of_mem_Zc₂ m).2 ((o (hz _ w _ m z)).2 (B 1 * B 0 * (B 1)⁻¹ * (B 0)⁻¹) (.inl ⟨(Y.c 0)⁻¹ * Y.c 1 * Y.c 0 * (Y.c 1)⁻¹, by simp [d0, d1]; rfl⟩) (k1 _ _ _))
    rw [show (v ∘ F) (B 1) = 0 from z ⟨0, by omega⟩, mul_zero, mul_eq_zero, or_iff_right (sub_ne_zero.2 (w 1).1)] at e
    have := (continuous_and_cocycle_of_mem_Zc₂ m).2 (B (1 + (p ^ 1 - 1 : ℕ))) A
    rw [z ⟨_, by omega⟩, show _ * A = A * B 0 from eq_mul_inv_iff_mul_eq.1 ((congrArg B (by omega)).trans (BA _)), (continuous_and_cocycle_of_mem_Zc₂ m).2, e, show (v ∘ F) A = 1 from (congrArg v (congrFun eF none)).trans v.map_one] at this
    exact (w _).1 (by linear_combination -this)
  have : TotallyDisconnectedSpace (PadicCoordinateGroup p 1) := inferInstanceAs (TotallyDisconnectedSpace (Fin 1 → ℤ_[p]))
  obtain ⟨τ, cτ, hτ⟩ := exists_continuous_lift_of_free_basis (fun N o _ => X.S.pro ⟨N, o⟩) (free_basis_of_isFreeProPOn_top H.1) (proP_vv (h := 1)) ![1, ofAdd 1]
  have τa : τ a = 1 := hτ 0
  have τb : τ (Y.i (Y.c 1)) = ofAdd 1 := hτ 1
  refine (exists_inertia_moving_kummer_root ku p2 H el (τ := (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ => ℤ_[p]) 0)).comp τ) ((continuous_apply 0).comp cτ) (by simp [τa])).mono fun σ ⟨⟨e, d, o, t, c⟩, w⟩ => ⟨⟨e, o.1, o.2.1, nO e (hom_invariant_of_kills_mark H cα αb o), fun x y j => ?_⟩, w⟩
  have al := hom_invariant_of_kills_mark H cα αb o
  let φ : α.ker →* α.ker := ((KernelConj X e).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun x => (al x).trans x.2
  rw [show y = φ x from Subtype.ext (conj_relation_iff_eq_action_apply.1 j)]
  refine mem_closed_subgroup_of_basis_mem₂ pp fv ((l.comp φ).eqLocus l) (isClosed_eq (cl.comp ((continuous_kernelConj_apply X continuous_const continuous_subtype_val).subtype_mk _)) cl) (Option.forall.2 ⟨show l (φ A) = l A from ?_, fun k => show l (φ (B _)) = l (B _) from ?_⟩) x
  · let s : ℕ → Y.D →* PadicCoordinateGroup p h := fun N => ∏ k ∈ Finset.range N, l.comp ((conjNormal (a ^ (k + 1 : ℤ))).toMonoidHom.comp i)
    have sa : ∀ N y, s N y = ∏ k ∈ Finset.range N, l (conjNormal (a ^ (k + 1 : ℤ)) (i y)) := fun N y => MonoidHom.finsetProd_apply ..
    have : ∀ N : ℕ, ∃ y : α.ker, (a * Y.i d) ^ N = y * a ^ N ∧ l y = s N d := fun N => N.rec ⟨1, by simp [sa]⟩ fun N ⟨y, u, v⟩ => ⟨y * conjNormal (a ^ (N + 1 : ℤ)) (i d),
      show _ = y * (a ^ (N + 1 : ℤ) * Y.i d * (a ^ (N + 1 : ℤ))⁻¹) * a ^ (N + 1) by rw [pow_succ, u]; group, by rw [map_mul, v, sa, sa, Finset.prod_range_succ]⟩
    obtain ⟨y, u, v⟩ := this (p ^ 1)
    rw [show φ A = y * A from Subtype.ext (show KernelConj X e A = y * A by rw [hA, map_pow, ← conj_relation_iff_eq_action_apply.1 o.2.2.1, u]), map_mul, v, continuous_hom_ext_kc Y.T (s := s (p ^ 1)) (t := (AddMonoidHom.toMultiplicative (.mk' (fun x => x 0 • (s (p ^ 1) (Y.c 1)).toAdd) fun _ _ => add_smul ..)).comp
      (τ.comp Y.i.toMonoidHom)) (funext (sa _) ▸ continuous_finsetProd _ fun k _ => cl.comp (ci _)) (((continuous_apply 0).comp (cτ.comp Y.i.continuous)).smul (continuous_const (y := (s (p ^ 1) (Y.c 1)).toAdd))) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)]
    · change ofAdd ((τ (Y.i d)).toAdd 0 • (s (p ^ 1) (Y.c 1)).toAdd) * _ = _
      rw [show (τ (Y.i d)).toAdd 0 = 0 from t, zero_smul, ofAdd_zero, one_mul]
    · change s _ (Y.c 0) = ofAdd ((τ (Y.i (Y.c 0))).toAdd 0 • _)
      have := (Finset.prod_range_succ' (fun k : ℕ => l (B (k + 1))) (p ^ 1)).symm.trans (Finset.prod_range_succ _ _)
      rw [add_comm ((p ^ 1 : ℕ) : ℤ), BA, map_mul, map_mul, map_inv, mul_inv_cancel_comm, Nat.cast_zero, zero_add, mul_left_inj] at this
      simp only [H.2.1, sa, i0, i1, map_inv, map_mul, τa, τb, ← this, Finset.prod_inv_distrib]; simp
    change s _ (Y.c 1) = ofAdd ((τ (Y.i (Y.c 1))).toAdd 0 • (s (p ^ 1) (Y.c 1)).toAdd)
    simp [τb]
  obtain ⟨y, u, v⟩ := o.2.2.2 1
  obtain ⟨w, rfl⟩ := isConj_iff.1 v
  rw [← i1, ← dc (KernelConj X e (a ^ (1 + k.1 : ℤ)) * Y.i w) _ (by rw [map_mul, al, e1_D H cα αb, mul_one, map_zpow, αa, ← ofAdd_zsmul, zsmul_one])]
  exact congrArg l (Subtype.ext (show KernelConj X e (_ * Y.i _ * _) = _ * Y.i _ * _ by rw [map_mul, map_mul, ← conj_relation_iff_eq_action_apply.1 u, c]; simp [mul_assoc, LocalTripod.c]))
end ProPGrothendieck.MotivicMarkedExtensions.G
