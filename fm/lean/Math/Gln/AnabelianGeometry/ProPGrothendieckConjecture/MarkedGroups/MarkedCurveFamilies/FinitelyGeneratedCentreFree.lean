import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.OuterCentraliserDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenKernel

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
theorem finitelyGenerated_and_center_trivial {p : ℕ} [hp : Fact p.Prime] (M : MarkedGroupWithDouble p) : OpenImageReduction.IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup M.Q) ∧ ∀ d : M.Q, (∀ v, d * v = v * d) → d = 1 := by
  obtain ⟨a, h⟩ : ∃ a, FreeSys p (⊤ : Subgroup M.Q) (M.g + M.g + M.n) a := ⟨_, CurveSurfaceGroup.as_free (show CurveSurfaceGroup.Pre p M.a M.b M.x from M.mk'.2.2)⟩
  have := OpenImageReduction.surfaceOrFreeGroupProperties_of_schreier OpenImageReduction.sc OpenImageReduction.sf p {p} M.Q ⟨M.Y.odd, rfl, fun U q hq d => by
    obtain ⟨e, he⟩ := M.pro U.toSubgroup U.isOpen inferInstance
    exact (Nat.prime_dvd_prime_iff_eq hq hp.out).1 (hq.dvd_of_dvd_pow (he ▸ d))⟩ (.inr ⟨_, fun i => (a i).1, by have := M.mk'.2.1; omega, fun G _ _ hG α => by
    obtain ⟨t, ⟨t1, t2⟩, ht⟩ := h G (.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (hG _))) α
    refine ⟨t.comp ((MonoidHom.id M.Q).codRestrict ⊤ fun _ => trivial), ⟨t1.comp_continuous (continuous_id.subtype_mk fun _ => trivial), funext t2⟩, fun u ⟨u1, u2⟩ => ?_⟩
    rw [← ht (u.comp (⊤ : Subgroup M.Q).subtype) ⟨u1.comp_continuous continuous_subtype_val, congrFun u2⟩]
    rfl⟩)
  exact ⟨this.1, fun d hd => this.2.2.1 ⊤ d fun v _ => hd v⟩
theorem le_holds : LevelGroupExists := by
  intro p _ M E _ _ _ _ _ _ j κ l cj ij hκ kp ko H
  obtain ⟨N, n1, n2, n3⟩ := exists_characteristic_openNormal_central_le (finitelyGenerated_and_center_trivial M).1 (finitelyGenerated_and_center_trivial M).2 l.O
  have ind := (cj.isClosedEmbedding ij).isInducing
  have kc : ∀ e, Continuous (κ e) := fun e => ind.continuous_iff.2 (((continuous_const.mul cj).mul continuous_const).congr fun q => (hκ e q).symm)
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by rw [hκ]; simp)
  obtain ⟨R, hR⟩ := exists_openSubgroup_inner_mod j κ kj (fun x => ind.continuous_iff.2 (Continuous.congr (by fun_prop) fun e => (hκ e x).symm)) N (fun e => n3 _ (kc e)) l.O.toSubgroup
  have jR : ∀ q, j q ∈ R ↔ q ∈ l.O := fun q => (hR _).trans ⟨fun ⟨o, a, b⟩ => by
    have := n1 (q⁻¹ * o) fun x => show _ ∈ N.toOpenSubgroup by simpa [kj, mul_assoc] using N.isNormal'.conj_mem _ (b x) q⁻¹
    show _ ∈ l.O.toOpenSubgroup
    simpa using l.O.mul_mem a (l.O.inv_mem this), fun a => ⟨q, a, fun x => by simp [kj]⟩⟩
  have : CompactSpace R := isCompact_iff_compactSpace.1 R.isClosed.isCompact
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  let j' : l.O.toSubgroup →* R.toSubgroup := (j.comp l.O.toSubgroup.subtype).codRestrict _ fun u => (jR _).2 u.2
  have cj' : Continuous j' := (cj.comp continuous_subtype_val).subtype_mk _
  let Z := l.q.ker.map j'
  have : Z.Normal := ⟨by
    rintro _ ⟨u, hu, rfl⟩ e
    exact ⟨_, level_map_eq_one_of_level_eq_one l l (κ e).toMonoidHom (kc e) (kp e) (ko e) u hu, Subtype.ext (hκ _ _)⟩⟩
  have cZ : IsClosed (Z : Set R.toSubgroup) := ((isClosed_singleton.preimage l.con).isCompact.image cj').isClosed
  have := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ Z cZ
  let m := QuotientGroup.mk' Z
  have cm : Continuous m := continuous_quotient_mk'
  obtain ⟨j1, h1⟩ : ∃ j1 : l.Y.Q →* R.toSubgroup ⧸ Z, ∀ u, j1 (l.q u) = m (j' u) :=
    ⟨l.q.liftOfSurjective l.sur ⟨m.comp j', fun u hu => (QuotientGroup.eq_one_iff _).2 ⟨u, hu, rfl⟩⟩, fun u => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u⟩
  have i1 : Function.Injective j1 := (injective_iff_map_eq_one _).2 fun y hy => by
    obtain ⟨u, rfl⟩ := l.sur y
    obtain ⟨v, a, b⟩ := (QuotientGroup.eq_one_iff _).1 ((h1 u).symm.trans hy)
    exact (Subtype.ext (ij (congrArg Subtype.val b)) : v = u) ▸ a
  have cv : ∀ (e : R.toSubgroup) (u v : l.O.toSubgroup), v.1 = κ e u → j1 (l.q v) = m e * j1 (l.q u) * (m e)⁻¹ := fun e u v hv => by
    rw [h1, h1, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg m (Subtype.ext ((congrArg j hv).trans (hκ _ _)))
  have : j1.range.Normal := ⟨by
    rintro _ ⟨y, rfl⟩ e
    obtain ⟨u, rfl⟩ := l.sur y
    obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective Z e
    exact ⟨_, cv e u ⟨_, ko e _ u.2⟩ rfl⟩⟩
  let φ := MonoidHom.ofInjective i1
  obtain ⟨κ1, h2⟩ : ∃ κ1 : R.toSubgroup ⧸ Z →* MulAut l.Y.Q, ∀ e q, j1 (κ1 e q) = e * j1 q * e⁻¹ :=
    ⟨(MulAut.congr φ.symm).toMonoidHom.comp MulAut.conjNormal, fun e q => congrArg Subtype.val (φ.apply_symm_apply (MulAut.conjNormal e (φ q)))⟩
  refine H l R (R.toSubgroup ⧸ Z) j1 κ1 m ko ⟨(l.con.isClosedMap.isQuotientMap l.con l.sur).continuous_iff.2 ((cm.comp cj').congr fun u => (h1 u).symm), i1, h2, cm,
    QuotientGroup.mk'_surjective Z, jR, ⟨N, n1, n2, n3, fun e he => (hR e).1 he⟩, fun e => ⟨fun u v hv => i1 ((cv e u v hv).trans (h2 _ _).symm),
      fun u h => (congrArg m (Subtype.ext h)).trans (h1 u).symm, fun h => ?_, fun q h => (jR q).1 ((hR _).2 (kj q ▸ h ▸ (hR e).1 e.2))⟩⟩ rfl
  obtain ⟨u, -, b⟩ := (QuotientGroup.eq_one_iff _).1 h
  exact ⟨u, congrArg Subtype.val b⟩
end ProPGrothendieck.MarkedSurfaceGroups
