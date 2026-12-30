import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.NoFiniteOrbitStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CriterionAssembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.CurveSecondHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Lemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.ProfiniteGroups

noncomputable section
namespace ProPGrothendieck.SO
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR
variable {p : ℕ} [Fact p.Prime]
theorem exists_subgroup_ge_prime_pow_mem_saturated {E : Type} [Group E] (N : Subgroup E) [N.Normal] [N.FiniteIndex] (e : E) : ∃ R ≥ N, (∃ a, e ^ p ^ a ∈ R) ∧ ∀ g ∈ R, ∀ a, g ^ p ^ a ∈ N → g ∈ N := by
  obtain ⟨a, m, h, o⟩ := Nat.exists_eq_pow_mul_and_not_dvd N.index_ne_zero_of_finite p (Fact.out : p.Prime).ne_one
  refine ⟨(Subgroup.zpowers (QuotientGroup.mk' N (e ^ p ^ a))).comap (QuotientGroup.mk' N), fun g u => ⟨0, (zpow_zero _).trans ((QuotientGroup.eq_one_iff g).2 u).symm⟩, ⟨a, Subgroup.mem_zpowers _⟩, fun g u b v => (QuotientGroup.eq_one_iff g).1 (orderOf_eq_one_iff.1
    (Nat.eq_one_of_dvd_coprimes (((Fact.out : p.Prime).coprime_iff_not_dvd.2 h).pow_left b) (orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff _).2 v)) ((orderOf_dvd_of_mem_zpowers u).trans (orderOf_dvd_of_pow_eq_one ?_))))⟩
  rw [← map_pow, ← pow_mul, ← o]
  exact (QuotientGroup.eq_one_iff _).2 (N.pow_index_mem e)
theorem pow_sub_one_eq_one_of_isOfFinOrder (hp : p ≠ 2) {u : ℤ_[p]ˣ} (h : IsOfFinOrder u) : u ^ (p - 1) = 1 := let ⟨n, a, b⟩ := isOfFinOrder_iff_pow_eq_one.1 h; by_contra fun o => (FinitelyGeneratedFields.ab p ℂ _ hp o).1 n a.ne' b
theorem padicInt_units_eq_of_pow_prime_pow_eq (hp : p ≠ 2) (n : ℕ) {u v : ℤ_[p]ˣ} (h : u ^ p ^ n = v ^ p ^ n) : u = v := have q := (Fact.out : p.Prime).pos
  have e : (u / v) ^ p ^ n = 1 := by rw [div_pow, h, div_self']
  div_eq_one.1 ((pow_eq_one_iff_of_coprime (((Nat.coprime_self_sub_right q).2 (Nat.coprime_one_right p)).pow_left n)).1 ⟨e, pow_sub_one_eq_one_of_isOfFinOrder hp (isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos q n, e⟩)⟩)
theorem hm_unique {Y : ClosedProPSurfaceGroup p} {k : MulAut Y.Q} {u v} (a : HasMultiplier₂ k u) (b : HasMultiplier₂ k v) : u = v := by
  obtain ⟨l, m, c, d, o⟩ := FinitelyGeneratedFields.et_ex_one Y.sf
  exact Units.ext (by simpa [o] using (a.2 l m c d).symm.trans (b.2 l m c d))
theorem exists_surjective_extension_to_level {Q E k F : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [Field k] [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] {J : Set Q} (l : ProPLevel p J) {j : Q →* E} {π : E →* (k ≃ₐ[F] k)} {κ : E →* MulAut Q} (ex : IsGaloisExtensionBy j π κ)
    (tg : OpenImageReduction.IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup Q)) (zc : ∀ d : Q, (∀ v, d * v = v * d) → d = 1) (kp : IsStableUnderAction κ J) (ko : IsStableUnderAction κ l.O) (pp : ∀ q, ∃ a, q ^ p ^ a ∈ l.O) (e₀ : E) :
    ∃ (R : OpenSubgroup E) (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G) (m : R.toSubgroup →* G) (j1 : l.Y.Q →* G)
      (π1 : G →* (k ≃ₐ[F] k)) (κ1 : G →* MulAut l.Y.Q), Continuous m ∧ Function.Surjective m ∧ IsGaloisExtensionBy j1 π1 κ1 ∧ (∀ e, π1 (m e) = π e ∧ l.In (κ e) (κ1 (m e))) ∧ (∃ a, e₀ ^ p ^ a ∈ R) ∧ ∀ e, κ e = 1 → e ∈ R := by
  obtain ⟨N, n1, n2, n3⟩ := exists_characteristic_openNormal_central_le tg zc l.O
  obtain ⟨cj, ij, cπ, oπ, kπ, hκ⟩ := id ex
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by rw [hκ]; simp)
  obtain ⟨R, hR⟩ := exists_openSubgroup_inner_mod j κ kj (fun x => (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (Continuous.congr (by fun_prop) fun e => (hκ e x).symm)) N (fun e => n3 _ (continuous_action_of_isGaloisExtensionBy ex e)) l.O.toSubgroup
  have jR : ∀ q, j q ∈ R ↔ q ∈ l.O := fun q => (hR _).trans ⟨fun ⟨o, a, b⟩ => by
    have := n1 (q⁻¹ * o) fun x => show _ ∈ N.toOpenSubgroup by simpa [kj, mul_assoc] using N.isNormal'.conj_mem _ (b x) q⁻¹
    show _ ∈ l.O.toOpenSubgroup
    simpa using l.O.mul_mem a (l.O.inv_mem this), fun a => ⟨q, a, fun x => by simp [kj]⟩⟩
  replace hR : ∀ e, κ e = 1 → e ∈ R := fun e o => (hR e).2 ⟨1, one_mem _, fun x => by simp [o]⟩
  have := R.toSubgroup.finiteIndex_of_finite_quotient
  have oc : ∀ q ∈ l.O, j q ∈ R.toSubgroup.normalCore := fun q o b => hκ b q ▸ (jR _).2 (ko b q o)
  obtain ⟨R', r1, r2, r3⟩ := exists_subgroup_ge_prime_pow_mem_saturated (p := p) R.toSubgroup.normalCore e₀
  replace jR : ∀ q, j q ∈ R' ↔ q ∈ l.O := fun q => ⟨fun o => (pp q).elim fun a b => (jR q).1 (Subgroup.normalCore_le _ (r3 _ o a (map_pow j q _ ▸ oc _ b))), fun o => r1 (oc q o)⟩
  replace hR : ∀ e, κ e = 1 → e ∈ R' := fun e o => r1 fun b => hR _ (by simp [o])
  obtain ⟨R, rfl⟩ : ∃ R : OpenSubgroup E, R.toSubgroup = R' := ⟨⟨R', Subgroup.isOpen_mono r1 (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (R.toSubgroup.normalCore_isClosed R.isClosed))⟩, rfl⟩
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
    (QuotientGroup.isQuotientMap_mk Z).continuous_iff.2 (cπ.comp continuous_subtype_val), o1, k1, h2⟩, fun e => ⟨rfl, inn e⟩, r2, hR⟩
theorem hx_of_relIndex_eq_zero_of_nf (l0 : A.L0) {K Ω E : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosed Ω] (sK : SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K) (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω]
    (Y : ClosedProPSurfaceGroup p) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {j : Y.Q →* E} {π : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)} {κ} (ex : TowerLevels₃.IsGaloisExtensionBy j π κ)
    (ce : TowerLevels₃.Ce π κ {s | ∃ n : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), n.IsMaximal ∧ ∀ y z, z.1 = s y.1 → z - y ∈ n})
    (G : Subgroup (MulAut Y.Q)) (hG : G = ((Ge _).comap π).map κ) (i : MulAut.conj.range.relIndex G = 0) (nf : SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j) : SurfaceActionLimitTower.ActsCyclotomicallyOnSecondHomology p j π Y.a Y.b := by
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
  have H₀ := fun {T} (t : MarkedSurfaceGroups.ForallProfiniteExtension K T) => t Ω Y.Q E _ B _ j π' rfl rfl jc ji ct su kr (fun n hn s h => by
    obtain ⟨t, v, u⟩ := up s
    obtain ⟨e, rfl, z⟩ := ce t ⟨n.comap φ.symm, Ideal.comap_isMaximal_of_equiv φ.symm, φ.surjective.forall₂.2 fun y w a => by
      rw [Ideal.mem_comap, ← map_sub, φ.symm_apply_apply]
      rw [hφ, hφ] at a
      exact h y w (a.trans (u _))⟩ v
    refine ⟨e, AlgEquiv.ext u, fun q => ?_⟩
    have := hκ e q
    rw [z, MulAut.one_apply] at this
    exact mul_inv_eq_iff_eq_mul.1 this.symm)
  have H := H₀ (SingleIrreducibleLayer.curve_Hx_of_Gc_second_homology p K Y.odd (SingleIrreducibleLayer.subPadic_of_finiteOverPurelyTranscendental p sK)) Y.g Y.a Y.b Y.sf Y.pro
  have L := H₀ (l0 p K Y.odd (.inl sK)) Y.g Y.a Y.b Y.sf Y.pro
  have ge : (Ge _).comap π' = (Ge _).comap π := SetLike.ext fun e => (mem_Ge_iff_fixes_algebraic _ (π' e)).trans (mem_Ge_iff_fixes_algebraic _ (π e)).symm
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ji (by rw [hκ]; simp)
  have e1 : j.range ⊔ Subgroup.centralizer (j.range : Set E) = MulAut.conj.range.comap κ := le_antisymm (sup_le (by rintro _ ⟨q, rfl⟩; exact ⟨q, (kj q).symm⟩) fun e a =>
    ⟨1, MulEquiv.ext fun y => ji (by rw [hκ, ← a _ ⟨y, rfl⟩]; simp)⟩) fun e ⟨q, a⟩ => by
      rw [← mul_inv_cancel_left (j q) e]
      refine Subgroup.mul_mem_sup ⟨q, rfl⟩ ?_
      rintro _ ⟨y, rfl⟩
      rw [eq_comm, ← mul_inv_eq_iff_eq_mul, ← hκ, map_mul, map_inv, kj, a, inv_mul_cancel, MulAut.one_apply]
  rw [e1, ge, Subgroup.relIndex_comap, ← hG] at L
  exact H ((L i).2 nf)
theorem p0_of (l0 : A.L0) (pk : GeometricOrbitsForPrimeSet) : M.P0 := by
  rintro p hp' K _ _ hp pt Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl cj ij cπ sπ hk ur 𝓘 rf pro kp
  replace pt := pt.elim id (SingleIrreducibleLayer.closureStatement_holds K).1
  have hP : p ∈ ({p} : Set ℕ) := rfl
  rw [← propext (pk p _ K hp hP (SingleIrreducibleLayer.subPadic_of_finiteOverPurelyTranscendental p pt) Ω Q E _ A _ j π rfl rfl cj ij cπ sπ hk ur 𝓘 rf kp)]
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := .of_injective_continuous ij cj
  have : j.range.Normal := hk ▸ inferInstance
  let φ := MonoidHom.ofInjective ij
  obtain ⟨κ, hκ⟩ : ∃ κ : E →* MulAut Q, ∀ e q, j (κ e q) = e * j q * e⁻¹ :=
    ⟨(MulAut.congr φ.symm).toMonoidHom.comp MulAut.conjNormal, fun e q => congrArg Subtype.val (φ.apply_symm_apply (MulAut.conjNormal e (φ q)))⟩
  have ex : TowerLevels₃.IsGaloisExtensionBy j π κ := ⟨cj, ij, cπ, by rw [MonoidHom.range_eq_top.2 sπ]; exact isOpen_univ, hk, hκ⟩
  have kq : IsStableUnderAction κ (⋃₀ 𝓘) := fun e x hx => by
    obtain ⟨y, a, b⟩ := kp e x hx
    exact ij (b.trans (hκ e x).symm) ▸ a
  have kc := continuous_action_of_isGaloisExtensionBy ex
  refine forall_congr' fun U => exists_congr fun l => and_congr_right fun _ => and_congr_right fun iv => ⟨fun f => ⟨fun e₀ c₀ d₀ => ?_, f⟩, And.right⟩
  have cr := iv.1
  have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (kc e)
  obtain ⟨α, a⟩ := exists_action_on_level₂ l kc kq ko
  have ad : ∀ e c, IR.InducesOnLevel j l e c ↔ c = α e := fun e d => (inducesOnLevel_iff ij hκ e d).trans ((a e).2 d)
  obtain ⟨Ω₀, _, _, _, M, C, h, mc⟩ := rf
  obtain ⟨-, _, _, _, _, T₀, -, ty, -⟩ := exists_tower_placeStabilizers_eq (κ := PadicAlgCl p) (R := fun _ _ => False) curveTower_F0 hp hP ⟨.id _⟩ ⟨Ω₀, _, _, ‹_›, M, C, Algebra.ofId _ _, h, mc, fun _ _ _ _ => False.elim⟩
  obtain ⟨R, E₁, _, _, _, _, _, m, j1, π1, κ1, mc, ms, ex1, hm, ⟨n, hn⟩, ce⟩ := exists_surjective_extension_to_level l ex (tg_top_and_center_trivial_of_ty ty).1 (tg_top_and_center_trivial_of_ty ty).2 kq ko (fun q => (pro l.O.toOpenSubgroup).elim fun n o => ⟨n, by rw [← o]; exact l.O.toSubgroup.pow_index_mem q⟩) e₀
  have km : ∀ e, κ1 (m e) = α e := fun e => DFunLike.coe_injective ((ad _ _).1 ((inducesOnLevel_iff ij hκ _ _).2 (hm e).2))
  let G := ((Ge _).comap π).map α
  let G' := ((Ge _).comap π1).map κ1
  have ix : G'.relIndex G ≠ 0 := fun z => by
    rw [← Subgroup.relIndex_comap] at z
    have := Subgroup.finiteIndex_of_finite_quotient (H := R.toSubgroup)
    have z' := Subgroup.relIndex_eq_zero_of_le_left (H := R.toSubgroup ⊓ (Ge _).comap π) (K := G'.comap α) (fun e a => ⟨m ⟨e, a.1⟩, show π1 _ ∈ Ge _ from (hm _).1 ▸ a.2, km _⟩) z
    rw [Subgroup.inf_relIndex_right] at z'
    exact Subgroup.FiniteIndex.index_ne_zero z'
  have mm : ∀ e x S, m e * j1 x * (m e)⁻¹ ∈ Subgroup.map j1 S ↔ α e x ∈ S := fun e x S => by rw [← ex1.2.2.2.2.2, km, Subgroup.mem_map_iff_mem ex1.2.1]
  have H := hx_of_relIndex_eq_zero_of_nf l0 pt A l.Y ex1 (by
    rintro s ⟨n, a', b⟩ -
    obtain ⟨e, c, d⟩ := ur n a' s b
    have o : κ e = 1 := MulEquiv.ext fun q => ij (by rw [hκ, d, mul_inv_cancel_right]; rfl)
    exact ⟨m ⟨e, ce e o⟩, (hm _).1.trans c, (km _).trans (MulEquiv.ext (l.sur.forall.2 fun u => (((a e).2 _).2 rfl u u (by rw [o]; rfl)).symm))⟩) G' rfl
    (by_contra fun z => Subgroup.relIndex_ne_zero_trans z ix ((hasInfiniteOuterImageOnLevel_iff π ad).1 iv).2) (fun x o V => by
      obtain ⟨_, ⟨e, he, rfl⟩, c, u, v⟩ := f x o ⟨(V.toSubgroup.comap m).map R.toSubgroup.subtype, R.isOpen.isOpenMap_subtype_val _ (V.isOpen.preimage mc)⟩
      exact ⟨_, he, fun q w => v q ((ad _ _).1 u ▸ (mm _ _ _).1 w)⟩) (m ⟨_, hn⟩) _ (ex1.2.2.2.2.2 _)
  rw [km, (hm _).1, map_pow, map_pow] at H
  obtain ⟨I, hI⟩ := SO.U.exists_isIntersectionPairingFamily SO.C.intersection_numbers_exist l.Y
  obtain ⟨u, hu⟩ := SO.U.exists_hasMultiplier_of_continuous hI (a e₀).1
  show SingleIrreducibleLayer.MapActsOnSecondHomologyBy p _ _ _ (MeasureValuedCocycles.cy p _ Ω (π e₀))
  rw [(ad _ _).1 d₀, ← padicInt_units_eq_of_pow_prime_pow_eq hp n (hm_unique (SO.C.hasMultiplier_pow hu _) ⟨(map_pow α e₀ _ ▸ (a _).1 :), map_pow (MeasureValuedCocycles.cy p _ Ω) (π e₀) _ ▸ H⟩ : u ^ p ^ n = MeasureValuedCocycles.cy p _ Ω (π e₀) ^ p ^ n)] 
  exact hu.2
end ProPGrothendieck.SO
