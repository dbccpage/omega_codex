import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EquivariantFixedFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.Fibres

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
theorem level_map_eq_one_of_level_eq_one {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {J : Set Q} (l l' : ProPLevel p J) (c : Q →* Q) (hc : Continuous c) (hJ : ∀ x ∈ J, c x ∈ J) (hO : ∀ x ∈ l'.O, c x ∈ l.O)
    (u : l'.O.toSubgroup) (h : l'.q u = 1) : l.q ⟨c u, hO _ u.2⟩ = 1 :=
  l.ker.ge (klA ((c.comp l'.O.toSubgroup.subtype).codRestrict l.O.toSubgroup fun x => hO _ x.2) ((hc.comp continuous_subtype_val).subtype_mk _) (fun _ hx => hJ _ hx) (l'.ker.le h))
theorem exists_characteristic_openNormal_central_le {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (g : OpenImageReduction.IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup Q)) (z : ∀ d : Q, (∀ v, d * v = v * d) → d = 1)
    (O : OpenNormalSubgroup Q) : ∃ N : OpenNormalSubgroup Q, (∀ d, (∀ x, d * x * d⁻¹ * x⁻¹ ∈ N) → d ∈ O) ∧ N ≤ O ∧ ∀ c : MulAut Q, Continuous c → ∀ x ∈ N, c x ∈ N := by
  obtain ⟨C, c1, c2, c3⟩ := exists_antitone_characteristic_openNormal_basis g
  have : ∃ n, ∀ d, (∀ x, d * x * d⁻¹ * x⁻¹ ∈ C n) → d ∈ O := by
    by_contra! h
    have cl : ∀ n, IsClosed {d : Q | (∀ x, d * x * d⁻¹ * x⁻¹ ∈ C n) ∧ d ∉ O} := fun n => IsClosed.inter (s₁ := {d : Q | ∀ x, d * x * d⁻¹ * x⁻¹ ∈ C n})
      (by rw [Set.ofPred_forall]; exact isClosed_iInter fun x => (C n).isClosed.preimage (by fun_prop)) O.isOpen.isClosed_compl
    obtain ⟨d, hd⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => {d : Q | (∀ x, d * x * d⁻¹ * x⁻¹ ∈ C n) ∧ d ∉ O}) (fun n d a => ⟨fun x => c1 n.le_succ (a.1 x), a.2⟩) h (cl 0).isCompact cl
    replace hd := Set.mem_iInter.1 hd
    refine (hd 0).2 (z d (fun v => ?_) ▸ O.one_mem)
    by_contra n
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := d * v * d⁻¹ * v⁻¹)) fun e => n (by
      rwa [Set.mem_singleton_iff, eq_comm, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at e)
    obtain ⟨m, hm⟩ := c3 U.toOpenSubgroup
    exact hU (hm ((hd m).1 v)) rfl
  obtain ⟨n, h⟩ := this
  exact ⟨C n, h, fun d hd => h d fun x => show _ ∈ (C n).toOpenSubgroup by simpa [mul_assoc] using (C n).mul_mem hd ((C n).isNormal'.conj_mem _ ((C n).inv_mem hd) x), c2 n⟩
theorem exists_openSubgroup_inner_mod {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (j : Q →* E) (κ : E →* MulAut Q)
    (kj : ∀ q, κ (j q) = MulAut.conj q) (kc : ∀ x, Continuous fun e => κ e x) (N : OpenNormalSubgroup Q) (kN : ∀ e, ∀ x ∈ N, κ e x ∈ N) (O : Subgroup Q) :
    ∃ R : OpenSubgroup E, ∀ e, e ∈ R ↔ ∃ o ∈ O, ∀ x, o * x * o⁻¹ * (κ e x)⁻¹ ∈ N := by
  let ρ : E →* Monoid.End (Q ⧸ N.toSubgroup) :=
    { toFun := fun e => QuotientGroup.map _ _ (κ e).toMonoidHom (kN e)
      map_one' := QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => congrArg QuotientGroup.mk (by simp))
      map_mul' := fun a b => QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => congrArg QuotientGroup.mk (by simp)) }
  refine ⟨⟨(O.map (ρ.toHomUnits.comp j)).comap ρ.toHomUnits, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_⟩, fun e => exists_congr fun o => and_congr_right fun _ => ?_⟩
  · have : ∀ᶠ e in nhds (1 : E), ∀ q : Q ⧸ N.toSubgroup, (κ e q.out)⁻¹ * q.out ∈ N :=
      Filter.eventually_all.2 fun q => (N.isOpen.preimage ((kc _).inv.mul continuous_const)).mem_nhds (by simp)
    filter_upwards [this] with e he
    refine ⟨1, one_mem _, Units.ext ((congrArg Units.val (map_one _)).trans (MonoidHom.ext fun q => ?_))⟩
    rw [← q.out_eq]; exact (QuotientGroup.eq.2 (he q)).symm
  · rw [Units.ext_iff]
    have : ∀ x, ρ (j o) (x : Q) = ρ e x ↔ o * x * o⁻¹ * (κ e x)⁻¹ ∈ N := fun x => by
      rw [← MulAut.conj_apply, ← kj, ← div_eq_mul_inv]; exact QuotientGroup.eq_iff_div_mem
    exact ⟨fun h x => (this x).1 (DFunLike.congr_fun h _), fun h => QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => (this x).2 (h x))⟩
theorem la_of_f0_l2 : F0 → L2 → LA := by
  intro f0 l2 p _ k Q _ _ _ _ _ _ _ _ _ hp hk F E _ _ _ _ _ _ _ _ j π κ sp ex P 𝓘 K κ₀ _ _ _ _ _ I A hP sK law ce kp fi l ko
  obtain ⟨k₀, fk, cm⟩ := fi
  have : IsAlgClosed κ₀ := IsAlgClosure.isAlgClosed K
  have ι := (emb p κ₀ K sK).1
  obtain ⟨-, k₁, _, _, _, T₀, -, ty, -⟩ := exists_tower_placeStabilizers_eq f0 hp hP ι cm
  obtain ⟨N, n1, n2, n3⟩ := exists_characteristic_openNormal_central_le (tg_top_and_center_trivial_of_ty ty).1 (tg_top_and_center_trivial_of_ty ty).2 l.O
  obtain ⟨cj, ij, cπ, oπ, kπ, hκ⟩ := id ex
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by rw [hκ]; simp)
  obtain ⟨R, hR⟩ := exists_openSubgroup_inner_mod j κ kj (fun x => (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (Continuous.congr (by fun_prop) fun e => (hκ e x).symm)) N (fun e => n3 _ (continuous_action_of_isGaloisExtensionBy ex e)) l.O.toSubgroup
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
    exact ⟨_, level_map_eq_one_of_level_eq_one l l (κ e).toMonoidHom (continuous_action_of_isGaloisExtensionBy ex e) (kp e) (ko e) u hu, Subtype.ext (hκ _ _)⟩⟩
  have : IsClosed (Z : Set R.toSubgroup) := ((isClosed_singleton.preimage l.con).isCompact.image cj').isClosed
  let m := QuotientGroup.mk' Z
  have cm' : Continuous m := continuous_quotient_mk'
  obtain ⟨j1, h1⟩ : ∃ j1 : l.Y.Q →* R.toSubgroup ⧸ Z, ∀ u, j1 (l.q u) = m (j' u) :=
    ⟨l.q.liftOfSurjective l.sur ⟨m.comp j', fun u hu => (QuotientGroup.eq_one_iff _).2 ⟨u, hu, rfl⟩⟩, fun u => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u⟩
  have pj : ∀ q, π (j q) = 1 := fun q => kπ.ge ⟨q, rfl⟩
  let π1 : R.toSubgroup ⧸ Z →* _ := QuotientGroup.lift Z (π.comp R.toSubgroup.subtype) (by rintro _ ⟨u, -, rfl⟩; exact pj _)
  have i1 : Function.Injective j1 := (injective_iff_map_eq_one _).2 fun y hy => by
    obtain ⟨u, rfl⟩ := l.sur y
    obtain ⟨v, a, b⟩ := (QuotientGroup.eq_one_iff _).1 ((h1 u).symm.trans hy)
    exact (Subtype.ext (ij (congrArg Subtype.val b)) : v = u) ▸ a
  have k1 : π1.ker = j1.range := le_antisymm (fun y hy => by
      obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective Z y
      obtain ⟨q, a⟩ := kπ.le hy
      exact ⟨l.q ⟨q, (jR q).1 (a ▸ e.2)⟩, (h1 _).trans (congrArg m (Subtype.ext a))⟩) (by
    rintro _ ⟨y, rfl⟩
    obtain ⟨u, rfl⟩ := l.sur y
    rw [h1]; exact pj _)
  have : j1.range.Normal := k1 ▸ inferInstance
  let φ := MonoidHom.ofInjective i1
  obtain ⟨κ1, h2⟩ : ∃ κ1 : R.toSubgroup ⧸ Z →* MulAut l.Y.Q, ∀ e q, j1 (κ1 e q) = e * j1 q * e⁻¹ :=
    ⟨(MulAut.congr φ.symm).toMonoidHom.comp MulAut.conjNormal, fun e q => congrArg Subtype.val (φ.apply_symm_apply (MulAut.conjNormal e (φ q)))⟩
  have inn : ∀ e : R.toSubgroup, l.In (κ e) (κ1 (m e)) := fun e u v hv => i1 (by
    rw [h2, h1, h1, ← map_inv, ← map_mul, ← map_mul]; exact congrArg m (Subtype.ext ((congrArg j hv).trans (hκ _ _))))
  have o1 : IsOpen (π1.range : Set (k ≃ₐ[F] k)) := by
    have := Subgroup.finiteIndex_of_finite_quotient (H := R.toSubgroup)
    have : (R.toSubgroup.map π.rangeRestrict).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero this.1 (Subgroup.index_map_dvd _ π.rangeRestrict_surjective)⟩
    convert oπ.isOpenMap_subtype_val _ (Subgroup.isOpen_of_isClosed_of_finiteIndex (R.toSubgroup.map π.rangeRestrict) (R.isClosed.isCompact.image (cπ.subtype_mk _)).isClosed) using 1
    ext s
    exact ⟨fun ⟨y, a⟩ => by obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective Z y; exact ⟨_, ⟨e, e.2, rfl⟩, a⟩, by rintro ⟨_, ⟨e, a, rfl⟩, rfl⟩; exact ⟨m ⟨e, a⟩, rfl⟩⟩
  obtain ⟨T, t1, t2⟩ := law l.Y (R.toSubgroup ⧸ Z) j1 π1 κ1 ⟨((l.con.isClosedMap.isQuotientMap l.con l.sur).continuous_iff.2 ((cm'.comp cj').congr fun u => (h1 u).symm)), i1,
    (QuotientGroup.isQuotientMap_mk Z).continuous_iff.2 (cπ.comp continuous_subtype_val), o1, k1, h2⟩ (by
      rintro _ hs ⟨y, rfl⟩
      obtain ⟨e, a, b⟩ := ce _ hs (by obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective Z y; exact ⟨e, rfl⟩)
      refine ⟨m ⟨e, (hR e).2 ⟨1, one_mem _, fun x => by simp [b]⟩⟩, a, MulEquiv.ext fun y => ?_⟩
      obtain ⟨u, rfl⟩ := l.sur y
      exact (inn _ u u (by simp [b])).symm) (by
      obtain ⟨k₂, a, Ω, _, _, _, M, θ, h, b1, b2, b3, b4, b5⟩ := l2 p κ₀ Q hp ι P K k₀ 𝓘 l N (fun σ c => ∃ e, A (π e) σ ∧ c = κ e) hP sK fk n1 n2 n3 cm
      refine ⟨k₂, a, Ω, _, _, inferInstance, M, θ, h, b1, b2, b3, b4, fun s σ c u ⟨y, v, w⟩ => b5 s σ c u ?_⟩
      obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective Z y
      exact ⟨_, ⟨e, v, rfl⟩, w ▸ inn e, (hR e).1 e.2⟩)
  refine ⟨T, t1, fun B => ?_⟩
  obtain ⟨U, hU⟩ := t2 B
  refine ⟨⟨(U.toSubgroup.comap m).map R.toSubgroup.subtype, R.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage cm')⟩, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨τ, a⟩ := hU _ he
  exact ⟨τ, _, a, inn e⟩
end ProPGrothendieck.TowerLevels₃
