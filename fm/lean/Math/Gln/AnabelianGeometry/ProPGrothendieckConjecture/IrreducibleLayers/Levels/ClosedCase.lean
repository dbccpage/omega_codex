import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.HyperbolicCurveStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenSubgroupIntegralElement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
theorem exists_marked_extension_of_level {Q E k F : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [Field k] [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] {J : Set Q} (l : ProPLevel p J) {j : Q →* E} {π : E →* (k ≃ₐ[F] k)} {κ : E →* MulAut Q} (ex : IsGaloisExtensionBy j π κ)
    (tg : OpenImageReduction.IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup Q)) (zc : ∀ d : Q, (∀ v, d * v = v * d) → d = 1) (kp : IsStableUnderAction κ J) (ko : IsStableUnderAction κ l.O) :
    ∃ (R : OpenSubgroup E) (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G) (m : R.toSubgroup →* G) (j1 : l.Y.Q →* G)
      (π1 : G →* (k ≃ₐ[F] k)) (κ1 : G →* MulAut l.Y.Q), Continuous m ∧ Function.Surjective m ∧ IsGaloisExtensionBy j1 π1 κ1 ∧ (∀ e, π1 (m e) = π e ∧ l.In (κ e) (κ1 (m e))) ∧ ∀ e, κ e = 1 → e ∈ R := by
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
    (QuotientGroup.isQuotientMap_mk Z).continuous_iff.2 (cπ.comp continuous_subtype_val), o1, k1, h2⟩, fun e => ⟨rfl, inn e⟩, fun e b => (hR e).2 ⟨1, one_mem _, fun x => by simp [b]⟩⟩
theorem irreducibleOnCofinalLayers_of_relIndex_eq_zero (iff : IrreducibleLayersCriterion) {K Ω E : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosed Ω] (sK : IsSubPadic p K) (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω]
    (ι : Nonempty (Ω →+* Qb p)) (Y : ClosedProPSurfaceGroup p) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {j : Y.Q →* E} {π : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)} {κ} (ex : IsGaloisExtensionBy j π κ)
    (ce : TowerLevels₃.Ce π κ {s | ∃ n : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), n.IsMaximal ∧ ∀ y z, z.1 = s y.1 → z - y ∈ n}) (hx : SurfaceActionLimitTower.ActsCyclotomicallyOnSecondHomology p j π Y.a Y.b)
    (G : Subgroup (MulAut Y.Q)) (hG : G = ((Ge _).comap π).map κ) :
    (IrreducibleOnCofinalLayers p ((↑) '' (G : Set (MulAut Y.Q))) → MulAut.conj.range.relIndex G = 0 ∧ ∃ T : BranchedGaloisCover Ω Y.Q, T.IsFreeOnPlacesWithGenus Y.g ∧ ∀ B, ∃ U : OpenSubgroup E, ∀ e ∈ U, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) B) ∧
      ∀ T : BranchedGaloisCover Ω Y.Q, T.IsFreeOnPlacesWithGenus Y.g → (∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) ∅) → MulAut.conj.range.relIndex G = 0 → IrreducibleOnCofinalLayers p ((↑) '' (G : Set (MulAut Y.Q))) := by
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
  have H := iff p K Y.odd sK Ω Y.Q E _ B _ j π' rfl rfl jc ji ct su kr (fun n hn s h => by
    obtain ⟨t, v, u⟩ := up s
    obtain ⟨e, rfl, z⟩ := ce t ⟨n.comap φ.symm, Ideal.comap_isMaximal_of_equiv φ.symm, φ.surjective.forall₂.2 fun y w a => by
      rw [Ideal.mem_comap, ← map_sub, φ.symm_apply_apply]
      rw [hφ, hφ] at a
      exact h y w (a.trans (u _))⟩ v
    refine ⟨e, AlgEquiv.ext u, fun q => ?_⟩
    have := hκ e q
    rw [z, MulAut.one_apply] at this
    exact mul_inv_eq_iff_eq_mul.1 this.symm) Y.g Y.a Y.b Y.sf Y.pro hx
  have ge : (Ge _).comap π' = (Ge _).comap π := SetLike.ext fun e => (mem_Ge_iff_fixes_algebraic _ (π' e)).trans (mem_Ge_iff_fixes_algebraic _ (π e)).symm
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ji (by rw [hκ]; simp)
  have e1 : j.range ⊔ Subgroup.centralizer (j.range : Set E) = MulAut.conj.range.comap κ := le_antisymm (sup_le (by rintro _ ⟨q, rfl⟩; exact ⟨q, (kj q).symm⟩) fun e a =>
    ⟨1, MulEquiv.ext fun y => ji (by rw [hκ, ← a _ ⟨y, rfl⟩]; simp)⟩) fun e ⟨q, a⟩ => by
      rw [← mul_inv_cancel_left (j q) e]
      refine Subgroup.mul_mem_sup ⟨q, rfl⟩ ?_
      rintro _ ⟨y, rfl⟩
      rw [eq_comm, ← mul_inv_eq_iff_eq_mul, ← hκ, map_mul, map_inv, kj, a, inv_mul_cancel, MulAut.one_apply]
  have e2 : {k : Y.Q → Y.Q | ∃ e, π' e ∈ Ge _ ∧ ∀ y, j (k y) = e * j y * e⁻¹} = (↑) '' (G : Set (MulAut Y.Q)) := hG ▸ Set.ext fun k =>
    ⟨fun ⟨e, a, b⟩ => ⟨_, ⟨e, ge.le a, rfl⟩, funext fun y => ji ((hκ e y).trans (b y).symm)⟩, by rintro ⟨_, ⟨e, a, rfl⟩, rfl⟩; exact ⟨e, ge.ge a, hκ e⟩⟩
  rw [e1, e2, ge, Subgroup.relIndex_comap, ← hG] at H
  exact ⟨fun g => ⟨(H.1 g).2, familyTower_holds p Y Ω _ E j π' κ ι ⟨jc, ji, ct, by rw [π'.range_eq_top.2 su]; exact isOpen_univ, kr, hκ⟩ (H.1 g).1⟩,
    fun T a b c => H.2 ⟨SurfaceActionLimitTower.C.allTowerFiniteness_holds p Ω Y.Q (tp Y.a) (tp Y.b) _ E j π' κ (sg_tp_generators Y) Y.sf ι jc ji ct su kr hκ T a b, c⟩⟩
end ProPGrothendieck.IR
