import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeometricOrbitsStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Weights.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.Part01

noncomputable section
namespace ProPGrothendieck.SO
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR
variable {p : ℕ} [Fact p.Prime]
theorem infiniteImageCriterion_if (iff : IrreducibleLayersCriterion) (lp : SO.CurveIffNoFiniteOrbit) {K Ω E : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosed Ω] (sK : IsSubPadic p K) (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω]
    (Y : ClosedProPSurfaceGroup p) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {j : Y.Q →* E} {π : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)} {κ} (ex : TowerLevels₃.IsGaloisExtensionBy j π κ)
    (ce : TowerLevels₃.Ce π κ {s | ∃ n : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), n.IsMaximal ∧ ∀ y z, z.1 = s y.1 → z - y ∈ n}) (hx : SurfaceActionLimitTower.ActsCyclotomicallyOnSecondHomology p j π Y.a Y.b)
    (G : Subgroup (MulAut Y.Q)) (hG : G = ((Ge _).comap π).map κ) :
    IrreducibleOnCofinalLayers p ((↑) '' (G : Set (MulAut Y.Q))) ↔ MulAut.conj.range.relIndex G = 0 ∧ SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j := by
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
  have H := H₀ (iff p K Y.odd sK) Y.g Y.a Y.b Y.sf Y.pro hx
  have L := H₀ (lp p K Y.odd sK) Y.g Y.a Y.b Y.sf Y.pro hx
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
  rw [e1, ge, Subgroup.relIndex_comap, ← hG] at L
  exact ⟨fun g => ⟨(H.1 g).2, (L (H.1 g).2).1 (H.1 g).1⟩, fun h => H.2 ⟨(L h.1).2 h.2, h.1⟩⟩
theorem geometricOrbitsForPrimeSet_of (g0 : IR.G0) (fi : IR.IrreducibleLayersFiniteIndex) (iff : IrreducibleLayersCriterion) (ik : IK) (lp : SO.CurveIffNoFiniteOrbit) : GeometricOrbitsForPrimeSet := by
  rintro p _ P K _ hp hP sK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl cj ij cπ sπ hk ur 𝓘 rf kp
  rw [← propext (ik p P K hp hP sK Ω Q E _ A _ j π rfl rfl cj ij cπ sπ hk ur 𝓘 rf kp)]
  have : CharZero K := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := sK
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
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
  refine forall_congr' fun U => exists_congr fun l => and_congr_right fun _ => ?_
  wlog cr : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup l.O.toSubgroup
  · exact iff_of_false (fun h => cr h.1.1) fun h => cr h.1
  have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (kc e)
  obtain ⟨α, a⟩ := exists_action_on_level₂ l kc kq ko
  have ad : ∀ e c, IR.InducesOnLevel j l e c ↔ c = α e := fun e d => (inducesOnLevel_iff ij hκ e d).trans ((a e).2 d)
  obtain ⟨Ω₀, _, _, _, M, C, h, mc⟩ := rf
  obtain ⟨-, _, _, _, _, T₀, -, ty, -⟩ := exists_tower_placeStabilizers_eq (κ := PadicAlgCl p) (R := fun _ _ => False) curveTower_F0 hp hP ⟨.id _⟩ ⟨Ω₀, _, _, ‹_›, M, C, Algebra.ofId _ _, h, mc, fun _ _ _ _ => False.elim⟩
  obtain ⟨R, E₁, _, _, _, _, _, m, j1, π1, κ1, mc, ms, ex1, hm, ce⟩ := exists_marked_extension_of_level l ex (tg_top_and_center_trivial_of_ty ty).1 (tg_top_and_center_trivial_of_ty ty).2 kq ko
  have km : ∀ e, κ1 (m e) = α e := fun e => DFunLike.coe_injective ((ad _ _).1 ((inducesOnLevel_iff ij hκ _ _).2 (hm e).2))
  let G := ((Ge _).comap π).map α
  let G' := ((Ge _).comap π1).map κ1
  have le : G' ≤ G := by
    rintro _ ⟨e, a, rfl⟩
    obtain ⟨e, rfl⟩ := ms e
    exact ⟨e, show π e ∈ Ge _ from (hm e).1 ▸ a, (km e).symm⟩
  have inn : MulAut.conj.range ≤ G' := by
    rintro _ ⟨y, rfl⟩
    exact ⟨j1 y, show π1 (j1 y) ∈ Ge _ by rw [show π1 (j1 y) = 1 from ex1.2.2.2.2.1.ge ⟨y, rfl⟩]; exact one_mem _, MulEquiv.ext fun x => ex1.2.1 (by rw [ex1.2.2.2.2.2]; simp)⟩
  have ix : G'.relIndex G ≠ 0 := fun z => by
    rw [← Subgroup.relIndex_comap] at z
    have := Subgroup.finiteIndex_of_finite_quotient (H := R.toSubgroup)
    have z' := Subgroup.relIndex_eq_zero_of_le_left (H := R.toSubgroup ⊓ (Ge _).comap π) (K := G'.comap α) (fun e a => ⟨m ⟨e, a.1⟩, show π1 _ ∈ Ge _ from (hm _).1 ▸ a.2, km _⟩) z
    rw [Subgroup.inf_relIndex_right] at z'
    exact Subgroup.FiniteIndex.index_ne_zero z'
  have eG : {c | ∃ e, π e ∈ Ge _ ∧ IR.InducesOnLevel j l e c} = (↑) '' (G : Set (MulAut l.Y.Q)) := Set.ext fun c =>
    ⟨fun ⟨e, a, b⟩ => ⟨_, ⟨e, a, rfl⟩, ((ad e c).1 b).symm⟩, by rintro ⟨_, ⟨e, a, rfl⟩, rfl⟩; exact ⟨e, a, (ad e _).2 rfl⟩⟩
  rw [IsIrreducibleCharacteristicLevel, hasInfiniteOuterImageOnLevel_iff π ad, eG, and_iff_right cr, and_iff_right cr, and_left_comm]
  refine and_congr_right fun hx => ?_
  have H := infiniteImageCriterion_if iff lp sK A l.Y ex1 (by
    rintro s ⟨n, a', b⟩ -
    obtain ⟨e, c, d⟩ := ur n a' s b
    have o : κ e = 1 := MulEquiv.ext fun q => ij (by rw [hκ, d, mul_inv_cancel_right]; rfl)
    exact ⟨m ⟨e, ce e o⟩, (hm _).1.trans c, (km _).trans (MulEquiv.ext (l.sur.forall.2 fun u => (((a e).2 _).2 rfl u u (by rw [o]; rfl)).symm))⟩) (ms.forall.2 fun e c a => by
      rw [(hm e).1]
      exact hx e c ((ad _ _).2 (funext fun y => ex1.2.1 (by rw [a, ← km, ex1.2.2.2.2.2])))) G' rfl
  have mm : ∀ e x S, m e * j1 x * (m e)⁻¹ ∈ Subgroup.map j1 S ↔ α e x ∈ S := fun e x S => by rw [← ex1.2.2.2.2.2, km, Subgroup.mem_map_iff_mem ex1.2.1]
  refine ⟨fun ⟨i, f⟩ => i1_mono (Set.image_mono le) (H.2 ⟨by_contra fun z => Subgroup.relIndex_ne_zero_trans z ix i, fun x o V => ?_⟩), fun gl => ?_⟩
  · obtain ⟨_, ⟨e, he, rfl⟩, c, u, v⟩ := f x o ⟨(V.toSubgroup.comap m).map R.toSubgroup.subtype, R.isOpen.isOpenMap_subtype_val _ (V.isOpen.preimage mc)⟩
    exact ⟨_, he, fun q w => v q ((ad _ _).1 u ▸ (mm _ _ _).1 w)⟩
  obtain ⟨i, f⟩ := H.1 (irreducibleOnCofinalLayers_of_relIndex_ne_zero g0 fi l.Y (by rintro _ ⟨e, -, rfl⟩; exact (a e).1) le inn ix gl)
  refine ⟨Subgroup.relIndex_eq_zero_of_le_right le i, fun x o V => ?_⟩
  have : CompactSpace R.toSubgroup := isCompact_iff_compactSpace.1 R.isClosed.isCompact
  obtain ⟨_, ⟨e, he, rfl⟩, v⟩ := f x o ⟨(V.toSubgroup.comap R.toSubgroup.subtype).map m, (MonoidHom.isOpenQuotientMap_of_isQuotientMap (mc.isClosedMap.isQuotientMap mc ms)).isOpenMap _ (V.isOpen.preimage continuous_subtype_val)⟩
  exact ⟨e, he, _, (ad _ _).2 rfl, fun q w => v q ((mm _ _ _).2 w)⟩
end ProPGrothendieck.SO
