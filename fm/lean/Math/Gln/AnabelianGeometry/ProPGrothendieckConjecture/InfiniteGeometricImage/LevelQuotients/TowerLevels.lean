import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.MarkedArithmeticStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Steps.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Towers.StabilizerAutomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Normalizer.OpenPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FamiliesOfCurves.ConstantField

noncomputable section
namespace ProPGrothendieck.SO
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
theorem exists_subgroup_ker_le_conj_stable {Q E k F : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [Field k] [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] {J : Set Q} (l : ProPLevel p J) {j : Q →* E} {π : E →* (k ≃ₐ[F] k)} {κ : E →* MulAut Q} (ex : IsGaloisExtensionBy j π κ)
    (tg : OpenImageReduction.IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup Q)) (zc : ∀ d : Q, (∀ v, d * v = v * d) → d = 1) (kp : IsStableUnderAction κ J) (ko : IsStableUnderAction κ l.O) :
    ∃ (R : OpenSubgroup E) (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G) (m : R.toSubgroup →* G) (j1 : l.Y.Q →* G)
      (π1 : G →* (k ≃ₐ[F] k)) (κ1 : G →* MulAut l.Y.Q), Continuous m ∧ Function.Surjective m ∧ IsGaloisExtensionBy j1 π1 κ1 ∧ (∀ e, π1 (m e) = π e ∧ l.In (κ e) (κ1 (m e))) ∧ (∀ e, κ e = 1 → e ∈ R) ∧
        ∀ e ∈ R, ∀ e' (c : MulAut Q), Continuous c → (∀ y ∈ l.O, c y ∈ l.O) → (∀ y, c (κ e y) = κ e' (c y)) → e' ∈ R := by
  obtain ⟨N, n1, n2, n3⟩ := exists_characteristic_openNormal_central_le tg zc l.O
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
  exact ⟨R, R.toSubgroup ⧸ Z, _, _, inferInstance, inferInstance, inferInstance, m, j1, π1, κ1, cm', QuotientGroup.mk'_surjective Z,
    ⟨((l.con.isClosedMap.isQuotientMap l.con l.sur).continuous_iff.2 ((cm'.comp cj').congr fun u => (h1 u).symm)), i1,
    (QuotientGroup.isQuotientMap_mk Z).continuous_iff.2 (cπ.comp continuous_subtype_val), o1, k1, h2⟩, fun e => ⟨rfl, inn e⟩, fun e b => (hR e).2 ⟨1, one_mem _, fun x => by simp [b]⟩,
    fun e m e' c u v w => let ⟨o, a, b⟩ := (hR e).1 m; (hR e').2 ⟨c o, v o a, c.surjective.forall.2 fun y => by simpa [w] using n3 c u _ (b y)⟩⟩
theorem sup_centralizer_le_comap_and_ae {K Ω E : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosed Ω] (A : Finset Ω)
    [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω] (Y : ClosedProPSurfaceGroup p) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {j : Y.Q →* E}
    {π : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)} {κ} (ex : TowerLevels₃.IsGaloisExtensionBy j π κ)
    (ce : TowerLevels₃.Ce π κ {s | ∃ n : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), n.IsMaximal ∧ ∀ y z, z.1 = s y.1 → z - y ∈ n}) :
    ∃ (B : Finset Ω) (_ : Algebra.IsAlgebraic (adjoin K (B : Set Ω)) Ω) (π' : E →* (Ω ≃ₐ[adjoin K (B : Set Ω)] Ω)), (∀ e, (π' e).toRingEquiv = (π e).toRingEquiv) ∧ Continuous π' ∧ Function.Surjective π' ∧ π'.ker = j.range ∧
      j.range ⊔ Subgroup.centralizer (j.range : Set E) ≤ MulAut.conj.range.comap κ ∧ ∀ {T}, MarkedSurfaceGroups.ForallProfiniteExtension K T → T Ω Y.Q E _ (Algebra.adjoin K B) j π' := by
  obtain ⟨jc, ji, πc, πo, πk, hκ⟩ := ex
  obtain ⟨B, AB, hs, ic⟩ := exists_integral_element_cutting_open_subgroup A _ πo
  have le : adjoin K (A : Set Ω) ≤ adjoin K (B : Set Ω) := adjoin.mono _ _ _ AB
  have := hs_alg le
  let π' : E →* (Ω ≃ₐ[adjoin K (B : Set Ω)] Ω) := .mk' (fun e => .ofRingEquiv (f := (π e).toRingEquiv) fun x => (hs _).1 ⟨e, rfl⟩ x x.2) fun a b => AlgEquiv.ext fun x => AlgEquiv.ext_iff.1 (map_mul π a b) x
  have up : ∀ s : Ω ≃ₐ[adjoin K (B : Set Ω)] Ω, ∃ t ∈ π.range, ∀ x, t x = s x := fun s =>
    ⟨.ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, le x.2⟩, (hs _).2 fun x u => s.commutes ⟨x, u⟩, fun _ => rfl⟩
  have su : Function.Surjective π' := fun s => let ⟨_, ⟨e, rfl⟩, u⟩ := up s; ⟨e, AlgEquiv.ext u⟩
  have ct : Continuous π' := by
    refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    have : {t : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω | ∀ x ∈ S, t x = x} ∈ nhds (π 1) := by rw [map_one, mem_nhds_one_galois_iff_exists_finset]; exact ⟨S, fun _ h => h⟩
    exact Filter.mem_of_superset (πc.continuousAt this) fun e h => hS _ h
  have kr : π'.ker = j.range := πk ▸ SetLike.ext fun e => AlgEquiv.ext_iff.trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm
  obtain ⟨φ, hφ⟩ : ∃ φ : integralClosure (Algebra.adjoin K (B : Set Ω)) Ω ≃+* integralClosure (Algebra.adjoin K (A : Set Ω)) Ω, ∀ y, (φ y).1 = y.1 := exists_ringEquiv_of_mem_iff_subalgebra ic
  exact ⟨B, this, π', fun _ => rfl, ct, su, kr, sup_le (by rintro _ ⟨q, rfl⟩; exact ⟨q, MulEquiv.ext fun x => ji (by rw [hκ]; simp)⟩) fun e a => ⟨1, MulEquiv.ext fun y => ji (by rw [hκ, ← a _ ⟨y, rfl⟩]; simp)⟩, fun t => t Ω Y.Q E _ B _ j π' rfl rfl jc ji ct su kr (fun n hn s h => by
    obtain ⟨t, v, u⟩ := up s
    obtain ⟨e, rfl, z⟩ := ce t ⟨n.comap φ.symm, Ideal.comap_isMaximal_of_equiv φ.symm, φ.surjective.forall₂.2 fun y w a => by
      rw [Ideal.mem_comap, ← map_sub, φ.symm_apply_apply]
      rw [hφ, hφ] at a
      exact h y w (a.trans (u _))⟩ v
    refine ⟨e, AlgEquiv.ext u, fun q => ?_⟩
    have := hκ e q
    rw [z, MulAut.one_apply] at this
    exact mul_inv_eq_iff_eq_mul.1 this.symm)⟩
theorem nl_of_iv_of_towers (l1 : A.L1) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (hc : Cardinal.mk k ≤ Cardinal.continuum) : MarkedSurfaceGroups.ForallProfiniteExtension k fun Ω Q E _ _ _ _ _ _ _ _ _ j π => OpenImageReduction.IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup Q) → (∀ d : Q, (∀ v, d * v = v * d) → d = 1) →
    ∀ J (κ : E →* MulAut Q) (l : ProPLevel p J) (α : E →* MulAut l.Y.Q), (∀ e q, j (κ e q) = e * j q * e⁻¹) → IsStableUnderAction κ J → MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup → (∀ e c, l.In (κ e) c ↔ c = α e) →
      (M.A0 j π J → ((SingleIrreducibleLayer.ForallTranscendenceBasisSetting fun r _ _ f _ _ => r → f) → ∀ e u, HasMultiplier₂ (α e) u → IsOfFinOrder u) ∧ (IR.F4 → IR.HasInfiniteOuterImageOnLevel j π l → M.NoFiniteCyclicOrbitOnLevel j l → IrreducibleOnCofinalLayers p (cs α.range))) ∧
        (∀ [CharZero Ω] [IsAlgClosed Ω], Nonempty (Ω →+* Qb p) → ∀ T : BranchedGaloisCover Ω l.Y.Q, T.IsFreeOnPlacesWithGenus l.Y.g → (∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (α e) ∅) → IR.HasInfiniteOuterImageOnLevel j π l → M.NoFiniteCyclicOrbitOnLevel j l) := by
  rintro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl cj ij cπ sπ hk ur tg zc J κ l α hκ kp cr a
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : T2Space Q := .of_injective_continuous ij cj
  have ex : TowerLevels₃.IsGaloisExtensionBy j π κ := ⟨cj, ij, cπ, by rw [MonoidHom.range_eq_top.2 sπ]; exact isOpen_univ, hk, hκ⟩
  have ad : ∀ e c, IR.InducesOnLevel j l e c ↔ c = α e := fun e d => (inducesOnLevel_iff ij hκ e d).trans (a e d)
  have ai := fun e => (a e _).2 rfl
  have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (continuous_action_of_isGaloisExtensionBy ex e)
  obtain ⟨R, E₁, _, _, _, _, _, m, j1, π1, κ1, mc, ms, ex1, hm, ce, st⟩ := exists_subgroup_ker_le_conj_stable l ex tg zc kp ko
  have km : ∀ e, κ1 (m e) = α e := fun e => DFunLike.coe_injective ((a _ _).1 (hm e).2)
  obtain ⟨B, _, π', e1, ct, su, kr, le, H⟩ := sup_centralizer_le_comap_and_ae A l.Y ex1 (by
    rintro s ⟨n, a, b⟩ -
    obtain ⟨e, c, d⟩ := ur n a s b
    have o : κ e = 1 := MulEquiv.ext fun q => ij (by rw [hκ, d, mul_inv_cancel_right]; rfl)
    exact ⟨m ⟨e, ce e o⟩, (hm _).1.trans c, (km _).trans (MulEquiv.ext (l.sur.forall.2 fun u => (ai e u u (by rw [o]; rfl)).symm))⟩)
  obtain ⟨c1, i1, -, -, -, h1⟩ := ex1
  have fi := Subgroup.finiteIndex_of_finite_quotient (H := R.toSubgroup)
  have ix : IR.HasInfiniteOuterImageOnLevel j π l → (j1.range ⊔ Subgroup.centralizer (j1.range : Set E₁)).index = 0 := fun iv => by
    have z := ((hasInfiniteOuterImageOnLevel_iff π ad).1 iv).2
    rw [← Subgroup.relIndex_comap] at z
    have y := Nat.eq_zero_of_zero_dvd (Subgroup.index_eq_zero_of_relIndex_eq_zero z ▸ Subgroup.index_dvd_of_le (inf_le_left (b := R.toSubgroup)))
    rw [← Subgroup.relIndex_mul_index inf_le_right, Subgroup.inf_relIndex_right, mul_eq_zero_iff_right fi.1] at y
    refine Nat.eq_zero_of_zero_dvd (dvd_trans (Eq.dvd ?_) (Subgroup.index_dvd_of_le le))
    rw [← Subgroup.index_comap_of_surjective _ ms, ← y]
    exact congrArg Subgroup.index (SetLike.ext fun e => iff_of_eq (congrArg (· ∈ MulAut.conj.range) (km e).symm))
  have L := fun iv => H (l1 p k l.Y.odd hc) l.Y.g l.Y.a l.Y.b l.Y.sf l.Y.pro (ix iv)
  have mm : ∀ e x S, m e * j1 x * (m e)⁻¹ ∈ Subgroup.map j1 S ↔ α e x ∈ S := fun e x S => by rw [← h1, km, Subgroup.mem_map_iff_mem i1]
  have pe : ∀ e z, π' (m e) z = π e z := fun e z => (DFunLike.congr_fun (e1 _) z).trans (DFunLike.congr_fun (hm e).1 z)
  refine ⟨fun ⟨S, ar⟩ => ?_, fun ι T f t iv x o V => ?_⟩
  · obtain ⟨T, hT⟩ := exists_isTranscendenceBasis ℚ k
    obtain ⟨K, _, sK, -, -, tK⟩ := SingleIrreducibleLayer.f0_fld p hc hT
    obtain ⟨β, b⟩ := exists_action_on_level₂ l (κ := (continuousStabilizerAut J).subtype) (fun c => c.2.1) (fun c x => (c.2.2 x).2) fun c => cr.2 _ c.2.1
    replace ar : ∀ (s : Ω ≃+* Ω) (σ : k ≃+* k), (∀ z ∈ S, s z = z) → (∀ z, s (algebraMap k Ω z) = algebraMap k Ω (σ z)) → ∃ c, SingleIrreducibleLayer.ConjugatesActionBy j1 π' s c := fun s σ u v => by
      obtain ⟨c, ⟨c1, c2⟩, c3⟩ := ar s σ u v
      refine ⟨β ⟨c, c1, c3⟩, (b _).1, ms.forall.2 fun e => ?_⟩
      obtain ⟨e', w, y⟩ := c2 e
      replace y : ∀ q, c (κ e q) = κ e' (c q) := fun q => ij ((y q _ (hκ _ q)).trans (hκ _ _).symm)
      refine ⟨m ⟨e', st _ e.2 e' c c1 (cr.2 c c1) y⟩, fun z => by rw [pe, pe, w], l.sur.forall.2 fun q q' o => ?_⟩
      have n := ((b ⟨c, c1, c3⟩).2 _).2 rfl
      rw [← h1, i1.eq_iff, km] at o ⊢
      rw [o, ← ai _ q ⟨_, ko _ _ q.2⟩ rfl, ← n _ ⟨_, cr.2 c c1 _ (ko _ _ q.2)⟩ rfl, ← n q ⟨_, cr.2 c c1 _ q.2⟩ rfl]
      exact ai _ _ _ (y q)
    refine ⟨fun w e u h => ?ga, fun f4 iv f => i1_mono ?gb (((H (f4 p l.Y.odd k K sK) l.Y.g l.Y.a l.Y.b l.Y.sf l.Y.pro).2 ((L iv).2 ⟨⟨S, ar⟩, fun x o V => ?gc⟩)).2 (ix iv))⟩
    case ga =>
      obtain ⟨n, n0, -, t⟩ := R.toSubgroup.exists_pow_mem_of_index_ne_zero fi.1 e
      exact (H (w p k T l.Y.odd hc hT) l.Y.g l.Y.a l.Y.b l.Y.sf l.Y.pro ⟨S, fun s u v => (exists_restrict_to_algebraicClosure K s fun z o => RingHom.eqOn_field_closure (f := (s : Ω →+* Ω).comp (algebraMap k Ω)) (g := algebraMap k Ω) v (tK o)).elim fun σ => ar s σ u⟩
        (m ⟨_, t⟩) (u ^ n) ⟨_, h1 _, by rw [km, map_pow]; exact (C.hasMultiplier_pow h n).2⟩).of_pow n0.ne'
    case gc =>
      obtain ⟨_, ⟨e, he, rfl⟩, c, u, v⟩ := f x o ⟨(V.toSubgroup.comap m).map R.toSubgroup.subtype, R.isOpen.isOpenMap_subtype_val _ (V.isOpen.preimage mc)⟩
      exact ⟨_, he, fun q w => v q ((ad _ _).1 u ▸ (mm _ _ _).1 w)⟩
    rintro c ⟨e, o⟩
    obtain ⟨e, rfl⟩ := ms e
    exact ⟨_, ⟨e, rfl⟩, funext fun y => i1 (by rw [o, ← h1, km])⟩
  have : CompactSpace R.toSubgroup := isCompact_iff_compactSpace.1 R.isClosed.isCompact
  obtain ⟨_, ⟨e, he, rfl⟩, v⟩ := ((L iv).1 (SurfaceActionLimitTower.C.allTowerFiniteness_holds p Ω l.Y.Q (tp l.Y.a) (tp l.Y.b) _ E₁ j1 π' κ1 (sg_tp_generators l.Y) l.Y.sf ι c1 i1 ct su kr h1 T f (ms.forall.2 fun e => by
    rw [km, show ⇑(π' (m e)) = π e from funext (pe e)]; exact t e))).2 x o ⟨(V.toSubgroup.comap R.toSubgroup.subtype).map m, (MonoidHom.isOpenQuotientMap_of_isQuotientMap (mc.isClosedMap.isQuotientMap mc ms)).isOpenMap _ (V.isOpen.preimage continuous_subtype_val)⟩
  exact ⟨e, he, _, (ad _ _).2 rfl, fun q w => v q ((mm _ _ _).2 w)⟩
end ProPGrothendieck.SO
