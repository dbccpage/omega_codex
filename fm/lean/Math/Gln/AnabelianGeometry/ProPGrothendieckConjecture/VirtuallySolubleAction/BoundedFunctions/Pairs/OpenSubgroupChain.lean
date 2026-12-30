import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical commutatorElement
section
variable {A J J' C : Type} [CommRing A] [Field C] (e : A →+* C)
theorem specialise_inf_ker (S : Submodule A (J → A)) (l : (J → A) →ₗ[A] A) (l' : (J → C) →ₗ[C] C) (h : ∀ s ∈ S, l' (e ∘ s) = e (l s)) {w} (m : w ∈ S) (n : e (l w) ≠ 0) :
    vs e (S ⊓ LinearMap.ker l) = vs e S ⊓ LinearMap.ker l' := by
  refine le_antisymm (span_le.2 (by rintro _ ⟨s, k, rfl⟩; exact ⟨comp_mem_valueSpan e k.1, (h s k.1).trans ((congrArg e k.2).trans (map_zero e))⟩)) fun v k => ?_
  have := (span_le (p := (vs e (S ⊓ LinearMap.ker l)).comap (e (l w) • LinearMap.id - l'.smulRight (e ∘ w)))).2 (by
    rintro _ ⟨s, k, rfl⟩
    refine mem_comap.2 ?_
    convert comp_mem_valueSpan e (W := S ⊓ LinearMap.ker l) (s := l w • s - l s • w) ⟨sub_mem (smul_mem _ _ k) (smul_mem _ _ m), by simp [mul_comm]⟩ using 1
    ext; simp [h s k]) k.1
  simpa [show l' v = 0 from k.2, smul_mem_iff _ n] using this
theorem vs_inf_ker_le_of_rank_eq [IsDomain A] [IsNoetherianRing A] (T : (J → A) →ₗ[A] J' → A) (T' : (J → C) →ₗ[C] J' → C) (S : Submodule A (J → A)) [Module.Finite A (S.map T)] (h : ∀ s ∈ S, T' (e ∘ s) = e ∘ T s) :
    finrank C (vs e (S.map T)) ≤ finrank A (S.map T) ∧ (finrank A (S.map T) ≤ finrank C (vs e (S.map T)) → vs e S ⊓ LinearMap.ker T' ≤ vs e (S ⊓ LinearMap.ker T)) := by
  induction r : finrank A (S.map T) using Nat.strong_induction_on generalizing S with | _ r ih
  subst r
  by_cases z : ∀ w ∈ S, ∀ j, e (T w j) = 0
  · have : vs e (S.map T) = ⊥ := span_eq_bot.2 (by rintro _ ⟨_, ⟨w, m, rfl⟩, rfl⟩; exact funext (z w m))
    rw [this, finrank_bot]
    refine ⟨Nat.zero_le _, fun o => ?_⟩
    rw [inf_eq_left.2 (show S ≤ LinearMap.ker T from fun w m => (finrank_eq_zero.1 (Nat.le_zero.1 o)).le (mem_map_of_mem m))]
    exact inf_le_left
  push Not at z
  obtain ⟨w, m, j, n⟩ := z
  have q : (S ⊓ LinearMap.ker ((LinearMap.proj j : _ →ₗ[A] A) ∘ₗ T)).map T = S.map T ⊓ LinearMap.ker (LinearMap.proj j : _ →ₗ[A] A) := by rw [LinearMap.ker_comp, map_inf_eq_map_inf_comap]
  have k := finrank_eq_finrank_inf_ker_proj_add_one (S.map T) (mem_map_of_mem m) (j := j) fun o => n (by rw [o, map_zero])
  have k' := finrank_eq_finrank_inf_ker_proj_add_one _ (comp_mem_valueSpan e (mem_map_of_mem (f := T) m)) (j := j) n
  rw [← specialise_inf_ker e (S.map T) (LinearMap.proj j) _ (fun _ _ => rfl) (mem_map_of_mem m) n, ← q] at k'
  rw [← q] at k
  have : Module.Finite A ↥((S ⊓ LinearMap.ker ((LinearMap.proj j : _ →ₗ[A] A) ∘ₗ T)).map T) := .of_injective _ (inclusion_injective (map_mono inf_le_left))
  obtain ⟨a, b⟩ := ih _ (by omega) (S ⊓ LinearMap.ker ((LinearMap.proj j : _ →ₗ[A] A) ∘ₗ T)) (fun s o => h s o.1) rfl
  refine ⟨by omega, fun o v l => span_mono (Set.image_mono ?_) (b (by omega) ⟨?_, l.2⟩)⟩
  · exact fun s o => ⟨o.1.1, o.2⟩
  · rw [specialise_inf_ker e S _ ((LinearMap.proj j : _ →ₗ[C] C) ∘ₗ T') (fun s o => congrFun (h s o) j) m n]
    exact ⟨l.1, congrFun l.2 j⟩
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
omit [Fact p.Prime] in
theorem normalCore_open_finite_isPGroup (hQ : ProP p Q) {O : Subgroup Q} (o : IsOpen (O : Set Q)) : IsOpen (O.normalCore : Set Q) ∧ Finite (Q ⧸ O.normalCore) ∧ IsPGroup p (Q ⧸ O.normalCore) := by
  have := O.quotient_finite_of_isOpen o
  have := Subgroup.finiteIndex_of_finite_quotient (H := O)
  have o := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (O.isClosed_of_isOpen o))
  exact ⟨o, inferInstance, (hQ _ o inferInstance).elim fun _ h => .of_card h⟩
omit [Fact p.Prime] in
theorem exists_cr_le_of_sf (hQ : ProP p Q) {g} {a b : Fin g → Q} (h : IsProPSurfaceGroup p a b) {O : Subgroup Q} (o : IsOpen (O : Set Q)) : ∃ N ≤ O, IsOpenCharacteristicSubgroup N := by
  obtain ⟨o, f, g⟩ := normalCore_open_finite_isPGroup hQ o
  have := QuotientGroup.discreteTopology o
  let H := {t : Q →* Q ⧸ O.normalCore // IsLocallyConstant t}
  have : Finite H := Finite.of_injective (fun t : H => (t.1 ∘ a, t.1 ∘ b)) fun t t' e => Subtype.ext (by
    simp only [Prod.mk.injEq] at e
    refine (h.2.2 _ g (t'.1 ∘ a) (t'.1 ∘ b) ?_).unique ⟨t.2, e⟩ ⟨t'.2, rfl, rfl⟩
    rw [ProSigmaSurfaceGroups.rel_comp_map, h.2.1, map_one])
  exact ⟨⨅ t : H, t.1.ker, fun u m => Subgroup.normalCore_le _ ((QuotientGroup.eq_one_iff u).1
    (Subgroup.mem_iInf.1 m ⟨QuotientGroup.mk' _, (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk⟩)),
    by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun q => q.2 {1}, fun κ c u m => Subgroup.mem_iInf.2 fun t => Subgroup.mem_iInf.1 m ⟨t.1.comp κ.toMonoidHom, t.2.comp_continuous c⟩⟩
theorem open_subgroup_induction_abelian_steps (hQ : ProP p Q) {U U' : Subgroup Q} (o : IsOpen (U' : Set Q)) (l : U' ≤ U) (R : Subgroup Q → Prop) (h : R U) (s : ∀ V ≤ U, ∀ O, IsOpenAbelianQuotient O V → R V → R O) : R U' := by
  obtain ⟨-, f, g⟩ := normalCore_open_finite_isPGroup hQ o
  obtain ⟨n, e⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 g.isNilpotent
  have k : (⊤ : Subgroup Q).lowerCentralSeries n ≤ U' := by
    refine .trans ?_ U'.normalCore_le
    rw [← QuotientGroup.ker_mk' U'.normalCore, ← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries]
    exact le_bot_iff.1 (e ▸ Subgroup.lowerCentralSeries_mono n le_top)
  have : ∀ i, R (U ⊓ (U' ⊔ (⊤ : Subgroup Q).lowerCentralSeries i)) := fun i => by
    induction i with
    | zero => simpa
    | succ i ih =>
      refine s _ inf_le_left _ ⟨Subgroup.isOpen_mono (le_inf l le_sup_left) o, inf_le_inf_left _ (sup_le_sup_left (Subgroup.lowerCentralSeries_antitone _ i.le_succ) _), Subgroup.commutator_le.2 fun a x b y => ⟨?_, ?_⟩⟩ ih
      · exact U.mul_mem (U.mul_mem (U.mul_mem x.1 y.1) (U.inv_mem x.1)) (U.inv_mem y.1)
      · obtain ⟨u, x1, c, x', rfl⟩ := Subgroup.mem_sup_of_normal_right.1 x.2
        obtain ⟨v, y1, d, y', rfl⟩ := Subgroup.mem_sup_of_normal_right.1 y.2
        have j : ∀ c ∈ (⊤ : Subgroup Q).lowerCentralSeries i, ∀ t, ⁅c, t⁆ ∈ U' ⊔ (⊤ : Subgroup Q).lowerCentralSeries (i + 1) := fun c m t => Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator m trivial)
        replace x := Subgroup.mem_sup_left (T := (⊤ : Subgroup Q).lowerCentralSeries (i + 1)) x1
        replace y := Subgroup.mem_sup_left (T := (⊤ : Subgroup Q).lowerCentralSeries (i + 1)) y1
        rw [show ⁅u * c, v * d⁆ = u * ⁅c, v * d⁆ * v * u⁻¹ * ⁅d, u⁆⁻¹ * v⁻¹ by simp only [commutatorElement_def]; group]
        have := mul_mem (mul_mem (mul_mem (mul_mem (mul_mem x (j c x' (v * d))) y) (inv_mem x)) (inv_mem (j d y' u))) (inv_mem y)
        exact this
  simpa [sup_eq_left.2 k, inf_eq_right.2 l] using this n
variable {O U : Subgroup Q}
variable (p) in
abbrev charactersTrivialOnSubgroup (h : O ≤ U) : Type := {ζ : Pt p U // ζ.comp (Subgroup.inclusion h) = 1}
theorem relIndex_ne_zero_of_isOpen₃ (o : IsOpen (O : Set Q)) : O.relIndex U ≠ 0 := by
  have := O.quotient_finite_of_isOpen o
  have := Subgroup.finiteIndex_of_finite_quotient (H := O)
  exact Subgroup.FiniteIndex.index_ne_zero
omit [IsTopologicalGroup Q] [CompactSpace Q] in
theorem commutator_le_of_isOpenAbelianQuotient (h : IsOpenAbelianQuotient O U) : commutator U ≤ O.subgroupOf U := Subgroup.commutator_le.2 fun a _ b _ => h.2.2 (Subgroup.commutator_mem_commutator a.2 b.2)
theorem card_characters_eq_relIndex_and_separate (h : IsOpenAbelianQuotient O U) : Nat.card (charactersTrivialOnSubgroup p h.2.1) = O.relIndex U ∧ ∀ y : U, y.1 ∉ O → ∃ ζ : charactersTrivialOnSubgroup p h.2.1, ζ.1 y ≠ 1 := by
  have := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient h)
  have := Subgroup.Normal.quotient_commutative_iff_commutator_le.2 (commutator_le_of_isOpenAbelianQuotient h)
  have : Finite (U ⧸ O.subgroupOf U) := Nat.finite_of_card_ne_zero (relIndex_ne_zero_of_isOpen₃ h.1)
  let : CommGroup (U ⧸ O.subgroupOf U) := { mul_comm := mul_comm' }
  have : NeZero ((Monoid.exponent (U ⧸ O.subgroupOf U) : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  let f : (U ⧸ O.subgroupOf U →* ℂ_[p]ˣ) → charactersTrivialOnSubgroup p h.2.1 := fun t => ⟨(Units.coeHom _).comp (t.comp (QuotientGroup.mk' _)), MonoidHom.ext fun y => by
    simp [(QuotientGroup.eq_one_iff (N := O.subgroupOf U) (Subgroup.inclusion h.2.1 y)).2 y.2]⟩
  refine ⟨(Nat.card_eq_of_bijective f ⟨fun s t e => MonoidHom.ext fun y => QuotientGroup.induction_on y fun y => Units.ext (DFunLike.congr_fun (congrArg Subtype.val e) y), fun ζ => ⟨QuotientGroup.lift _ ζ.1.toHomUnits fun y m => Units.ext (by exact DFunLike.congr_fun ζ.2 ⟨y, m⟩), rfl⟩⟩).symm.trans
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ _), fun y n => ?_⟩
  obtain ⟨t, k⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ_[p] (mt (QuotientGroup.eq_one_iff (N := O.subgroupOf U) y).1 n)
  exact ⟨f t, fun o => k (Units.ext o)⟩
end ProPGrothendieck.VirtuallySolubleAction
