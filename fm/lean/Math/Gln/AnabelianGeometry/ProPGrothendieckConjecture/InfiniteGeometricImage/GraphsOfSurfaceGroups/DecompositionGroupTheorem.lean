import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.TameQuotientDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.MultiplierTheorem
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Cocycles.Part07

noncomputable section
namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open NumberField Multiplicative MulAut AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ ProPGrothendieck.SO.M
open scoped Pointwise
theorem isOpen_of_dense_image_finite_cosets {E A I : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Group A] [TopologicalSpace A] [T2Space A] [Finite I] {ρ : E →* A} (c : Continuous ρ) {H : Subgroup E} (cl : IsClosed (H : Set E))
    (k : ρ.ker ≤ H) (r : I → E) {S : Set A} (d : ∀ e, ρ e ∈ closure S) (h : ∀ a ∈ S, ∃ i, ∃ e ∈ H, a = ρ (r i * e)) : IsOpen (H : Set E) := by
  have : Finite (E ⧸ H) := .of_surjective (fun i => (r i : E ⧸ H)) (QuotientGroup.mk_surjective.forall.2 fun g => by
    obtain ⟨i, e, m, o⟩ := Set.mem_iUnion.1 (closure_minimal (t := ⋃ i, (fun e => ρ (r i * e)) '' H) (fun a u => let ⟨i, e, m, o⟩ := h a u; Set.mem_iUnion.2 ⟨i, e, m, o.symm⟩)
      (isClosed_iUnion_of_finite fun i => (cl.isCompact.image (c.comp (continuous_const_mul _))).isClosed) (d g))
    exact ⟨i, QuotientGroup.eq.2 (by simpa [mul_assoc] using mul_mem m (k (x := (r i * e)⁻¹ * g) (by rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]; exact o)))⟩)
  have := H.finiteIndex_of_finite_quotient
  exact H.isOpen_of_isClosed_of_finiteIndex cl
theorem lm_z {E : Type} [Group E] (t : E) {n : ℕ} (n0 : n ≠ 0) (z : ℤ) : ∃ (i : Fin n) (c : ℤ), t ^ z = t ^ i.1 * (t ^ n) ^ c :=
  have := Int.emod_nonneg z (Int.natCast_ne_zero.2 n0)
  ⟨⟨(z % n).toNat, by have := Int.emod_lt_of_pos z (Int.natCast_pos.2 n0.bot_lt); omega⟩, z / n, by rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, Int.toNat_of_nonneg this, Int.emod_add_mul_ediv]⟩
open ProPGrothendieck.MeasureValuedCocycles in
theorem lm_cl {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K] [IsAlgClosure k K] {w : Ideal (𝓞 K)} : IsClosed (w.inertia (K ≃ₐ[k] K) : Set (K ≃ₐ[k] K)) := by
  let : TopologicalSpace (𝓞 K) := ⊥
  have : DiscreteTopology (𝓞 K) := ⟨rfl⟩
  have := gal_cont k K
  rw [show (w.inertia (K ≃ₐ[k] K) : Set (K ≃ₐ[k] K)) = ⋂ x, (fun g => g • x) ⁻¹' {y | y - x ∈ w} from Set.ext fun _ => ⟨fun h => Set.mem_iInter.2 h, fun h => Set.mem_iInter.1 h⟩]
  exact isClosed_iInter fun x => (isClosed_discrete _).preimage (by fun_prop)
theorem lm_of : OfL := by
  intro af tp ot p hp Y k K _ _ _ _ _ w E _ _ _ _ κ π m pw cκ cπ rg kI inf
  obtain ⟨P, A, _, _, _, ρ, pp, cρ, iP, hρ, ln⟩ := ot p Y E κ cκ
  have := MeasureValuedCocycles.isProfiniteGroup_galoisGroup k K
  have := V.profinite_t2Space (B := A)
  have : CompactSpace P := isCompact_iff_compactSpace.1 P.isClosed.isCompact
  have fP := Subgroup.finiteIndex_of_finite_quotient (H := P.toSubgroup)
  have cq : Continuous (π.subgroupMap P) := (cπ.comp continuous_subtype_val).subtype_mk _
  have k0 : ∀ e : P.toSubgroup, π.subgroupMap P e = 1 → π e = 1 ∧ κ e ∈ In Y := fun e o => ⟨congrArg Subtype.val o, kI ⟨e, congrArg Subtype.val o, rfl⟩⟩
  obtain ⟨ρ', c', e'⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift (π.subgroupMap P) ρ cq (π.subgroupMap_surjective P) cρ fun e o => (hρ e).2 (k0 e o).2
  obtain ⟨s, t, N, N1, cN, tI, rl, cyc, dn⟩ := tp p k K w _ A ρ' m pw (rg ▸ Subgroup.map_le_range _ _) (P.isClosed.isCompact.image cπ).isClosed
    (by rw [← rg, ← Subgroup.index_comap]; exact (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map π _)).1) pp c'
  obtain ⟨s, rfl⟩ := π.subgroupMap_surjective P s
  obtain ⟨t, rfl⟩ := π.subgroupMap_surjective P t
  let J : Subgroup P.toSubgroup := ((w.inertia _).comap π).subgroupOf P
  have cJ : IsClosed (J : Set P.toSubgroup) := lm_cl.preimage (cπ.comp continuous_subtype_val)
  have : CompactSpace J := isCompact_iff_compactSpace.1 cJ.isCompact
  have op : ∀ H : Subgroup P.toSubgroup, IsClosed (H : Set P.toSubgroup) → (∀ e ∈ J, κ e ∈ In Y → e ∈ H) → ∀ n ≠ 0, t ^ (n : ℕ) ∈ H → IsOpen (H.subgroupOf J : Set J) := fun H a b n n0 d =>
    isOpen_of_dense_image_finite_cosets (ρ := ρ.comp J.subtype) (cρ.comp continuous_subtype_val) (a.preimage continuous_subtype_val) (fun e o => b _ e.2 ((hρ _).1 o)) (fun i : Fin n => ⟨t, tI⟩ ^ i.1) (S := Subgroup.zpowers (ρ t))
      (fun e => by have := cyc (π.subgroupMap P e) e.2; rwa [e', e'] at this) (by
        rintro _ ⟨z, rfl⟩
        obtain ⟨i, c, o⟩ := lm_z t n0 z
        exact ⟨i, (⟨t, tI⟩ ^ n) ^ c, zpow_mem d c, (map_zpow ρ t z).symm.trans (congrArg ρ o)⟩)
  obtain ⟨τ, cτ, τ1⟩ := ln t t.2
  have ck : ∀ e, Continuous (κ e) := fun e => cκ.comp (Continuous.prodMk_right e)
  obtain ⟨I, hI⟩ := U.exists_isIntersectionPairingFamily C.intersection_numbers_exist Y
  obtain ⟨u, hu⟩ := U.exists_hasMultiplier_of_continuous hI (ck s)
  have tp : SO.A.IsInfiniteTwistedPairMultiplier τ (κ s) (MeasureValuedCocycles.cy p k K (π s)) u := ⟨cτ, hu, fun o => by
      obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 o
      have := congrArg Units.val e
      rw [Units.val_pow_eq_pow_val, show (MeasureValuedCocycles.cy p k K (π s) : ℤ_[p]) = N from cN] at this
      exact (Nat.one_lt_pow n0.ne' N1).ne' (Nat.cast_injective (R := ℤ_[p]) (by rw [Nat.cast_pow, this, Nat.cast_one]; rfl)), by
      rw [show (MeasureValuedCocycles.cy p k K (π s) : ℤ_[p]) = N from cN, ← one_mul (N : ℤ_[p]), ← ofAdd_action_pow_eq_mul_natCast, τ1]
      simpa using (hρ (s * t * s⁻¹ * (t ^ N)⁻¹)).1 (by simpa only [map_mul, map_inv, map_pow, e', mul_inv_eq_one] using rl), fun n n0 o => by
      have := Subgroup.quotient_finite_of_isOpen _ (op ρ.ker (isClosed_singleton.preimage cρ) (fun e _ => (hρ e).2) n n0 ((hρ _).2 (by simpa [τ1] using o)))
      rw [← Subgroup.relIndex_comap] at inf
      refine Subgroup.relIndex_ne_zero_trans (K := (w.inertia _).comap π ⊓ P) (fun z => Subgroup.index_ne_zero_of_finite (H := ρ.ker.subgroupOf J) ?_) (by rw [Subgroup.inf_relIndex_left]; exact Subgroup.FiniteIndex.index_ne_zero) inf
      rwa [← Subgroup.subgroupOf_map_subtype, ← Subgroup.relIndex_comap, show ((In Y).comap κ).comap P.toSubgroup.subtype = ρ.ker from Subgroup.ext fun e => (hρ e).symm] at z⟩
  obtain ⟨fo, r, G, r0, gd, n, n0, a, b⟩ := af p Y τ _ _ u tp
  obtain ⟨l, l0, fo⟩ := isOfFinOrder_iff_pow_eq_one.1 fo
  have cP : Continuous fun z : P.toSubgroup × Y.Q => κ z.1 z.2 := cκ.comp (continuous_subtype_val.prodMap continuous_id)
  have cy : ∀ y, Continuous fun e : P.toSubgroup => κ e y := fun y => cP.comp (Continuous.prodMk_left y)
  let B : Subgroup P.toSubgroup := ⟨⟨⟨{e | ∀ v, ∃ f, ∀ d ∈ G.D v, κ e d = f * d * f⁻¹}, fun {x y} a b v => let ⟨f, i⟩ := a v; let ⟨g, j⟩ := b v; ⟨κ x g * f, fun d o => by simp [i d o, j d o, mul_assoc]⟩⟩, fun v => ⟨1, by simp⟩⟩,
    fun {x} a v => let ⟨f, i⟩ := a v; ⟨(κ x)⁻¹ f⁻¹, fun d o => (κ x).injective (by simp [i d o, mul_assoc])⟩⟩
  have oB := op B (by
    rw [show (B : Set P.toSubgroup) = ⋂ v, Prod.fst '' ⋂ d ∈ G.D v, {z : P.toSubgroup × Y.Q | κ z.1 d = z.2 * d * z.2⁻¹} from Set.ext fun e => by simp [B]]
    exact isClosed_iInter fun v => isClosedMap_fst_of_compactSpace _ (isClosed_biInter fun d _ => isClosed_eq ((cy d).comp continuous_fst) (by fun_prop))) (fun e _ ⟨f, o⟩ v => ⟨f, fun d _ => by simp [← o]⟩) n n0 (by simpa [B, τ1] using a)
  choose C c1 c2 using fun i => mk_H (α := κ.comp P.toSubgroup.subtype) cP (G.c i) (O := ⊤) isClosed_univ fun _ _ _ => trivial
  have c3 : ∀ i e, e ∈ C i ↔ ConjCyc (G.c i) (κ e (G.c i)) := fun i e => ⟨fun o => by
    obtain ⟨f, -, x⟩ := (c2 i _).1 (inv_mem o)
    have := b0_map (κ e).toMonoidHom (ck e) x
    have z : Cyc (G.c i) ≤ Cyc (κ e f * κ e (G.c i) * (κ e f)⁻¹) := b0_min (mem_cyc_conj_iff₅.2 (by simpa using this))
    exact conjCyc_symm₂ ⟨_, le_antisymm z ((gd.2.1.1 i).1.2 _ z)⟩, fun ⟨f, o⟩ => (c2 i e).2 ⟨f, trivial, mem_cyc_conj_iff₅.1 (o.le (b0_self _))⟩⟩
  let X : Submonoid P.toSubgroup := ⟨⟨{e | HasMultiplier₂ (κ e) (MeasureValuedCocycles.cy p k K (π e))}, fun a b => by simpa using SO.C.multiplier_Hm_mul a b⟩, by simpa using SO.C.hasMultiplier_conj_one (1 : Y.Q)⟩
  have cX : IsClosed (X : Set P.toSubgroup) := by
    rw [show (X : Set P.toSubgroup) = ⋂ (f : Y.Q →* Multiplicative ℤ_[p]) (g : Y.Q →* Multiplicative ℤ_[p]) (_ : Continuous f) (_ : Continuous g), {e : P.toSubgroup | ProPGrothendieck.om p (κ e ∘ Y.a) (κ e ∘ Y.b) f g = MeasureValuedCocycles.cy p k K (π e) * ProPGrothendieck.om p Y.a Y.b f g} from
      Set.ext fun e => (and_iff_right (ck e)).trans (by simp)]
    have c : ∀ (f : Y.Q →* Multiplicative ℤ_[p]) y, Continuous f → Continuous fun e : P.toSubgroup => (f (κ e y)).toAdd := fun f y c => continuous_toAdd.comp (c.comp (cy y))
    exact isClosed_iInter fun f => isClosed_iInter fun g => isClosed_iInter fun cf => isClosed_iInter fun cg => isClosed_eq (continuous_finsetSum Finset.univ fun i _ => ((c f (Y.a i) cf).mul (c g (Y.b i) cg)).sub ((c f (Y.b i) cf).mul (c g (Y.a i) cg)))
      ((Units.continuous_val.comp ((cyclotomicCharacter.continuous p k K).comp (cπ.comp continuous_subtype_val))).mul continuous_const)
  let H : Subgroup P.toSubgroup := ⟨X, fun {e} m => cX.mem_of_mapClusterPt (zpow_neg_one e ▸ mapClusterPt_self_zpow_atTop_pow e (-1)) (.of_forall (pow_mem (show e ∈ X from m)))⟩ ⊓ ⨅ i, C i
  have cH : IsClosed (H : Set P.toSubgroup) := cX.inter (show IsClosed ((⨅ i, C i :) : Set P.toSubgroup) by rw [Subgroup.coe_iInf]; exact isClosed_iInter c1)
  have j1 : ∀ e ∈ J, MeasureValuedCocycles.cy p k K (π e) = 1 := fun e => MeasureValuedCocycles.w1_tame p k K w m pw _
  have iH : ∀ e ∈ J, κ e ∈ In Y → e ∈ H := fun e i ⟨f, o⟩ => ⟨show HasMultiplier₂ _ _ from j1 e i ▸ o ▸ SO.C.hasMultiplier_conj_one f, Subgroup.mem_iInf.2 fun i => (c3 i e).2 ⟨f, o ▸ rfl⟩⟩
  have := Subgroup.quotient_finite_of_isOpen _ (op H cH iH n n0 ⟨X.pow_mem (show HasMultiplier₂ _ _ from j1 t tI ▸ τ1 ▸ SO.A.hasMultiplier_line_generator_one tp) n, Subgroup.mem_iInf.2 fun i => (c3 i _).2 ((a _).imp fun f o => by rw [← o (G.c i) (G.hy _), τ1]; simp)⟩)
  have sH : s ^ (n * l) ∈ H := ⟨by
    have : ∀ j : ℕ, HasMultiplier₂ (κ s ^ j) (u ^ j) := fun j => j.rec (by simpa using SO.C.hasMultiplier_conj_one (1 : Y.Q)) fun j i => by simpa only [pow_succ] using SO.C.multiplier_Hm_mul i hu
    rw [mul_comm, pow_mul]
    exact X.pow_mem (show HasMultiplier₂ _ _ by simpa [div_eq_one.1 (div_pow u _ l ▸ fo)] using this l) n, Subgroup.mem_iInf.2 fun i => pow_mul s n l ▸ pow_mem ((c3 i _).2 (by simpa using b i)) l⟩
  have nJ : ((w.inertia (K ≃ₐ[k] K)).subgroupOf (P.toSubgroup.map π)).Normal := ⟨fun g o h => KummerCharacters₂.E.tw_conj o (rg.le (Subgroup.map_le_range _ _ h.2))⟩
  have oH := isOpen_of_dense_image_finite_cosets cq cH (fun e o => iH e (show π e ∈ w.inertia _ from (k0 e o).1 ▸ one_mem _) (k0 e o).2) (fun i : Fin (n * l) × (J ⧸ H.subgroupOf J) => s ^ i.1.1 * i.2.out) (fun e => dn _) fun g o => by
    obtain ⟨_, ⟨z, rfl⟩, j, x, rfl⟩ := (Subgroup.mul_normal _ _).le o
    obtain ⟨i, c, y⟩ := lm_z s (mul_ne_zero n0 l0.ne') z
    obtain ⟨j', q⟩ := π.subgroupMap_surjective P (π.subgroupMap P ((s ^ (n * l)) ^ c) * j * (π.subgroupMap P ((s ^ (n * l)) ^ c))⁻¹)
    obtain ⟨h, f⟩ := QuotientGroup.mk_out_eq_mul (H.subgroupOf J) ⟨j', show π.subgroupMap P j' ∈ (w.inertia _).subgroupOf _ from q ▸ nJ.1 j x _⟩
    refine ⟨(i, _), h.1.1⁻¹ * (s ^ (n * l)) ^ c, mul_mem (inv_mem h.2) (zpow_mem sH c), .trans ?_ (congrArg (fun o : J => π.subgroupMap P (s ^ i.1 * o * _)) f.symm)⟩
    simp only [← map_zpow, y, Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left, map_mul, q, inv_mul_cancel, mul_one]
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ((oB.isClosed_compl.isCompact.image (f := fun e : J => π e) (by fun_prop)).isClosed.isOpen_compl)
    fun ⟨e, x, y⟩ => x fun v => (kI ⟨e, y, rfl⟩).imp fun f o d _ => by simp [← show conj f = κ e from o]
  refine ⟨r, G, ⟨H.map P.toSubgroup.subtype ⊓ U.toSubgroup.comap π, (P.isOpen.isOpenMap_subtype_val _ oH).inter (U.isOpen.preimage cπ)⟩, r0, gd, ?_⟩
  rintro _ ⟨⟨e, x, rfl⟩, y⟩
  exact ⟨x.1, fun i => (c3 i e).1 (Subgroup.mem_iInf.1 x.2 i), fun i => by_contra fun o => hU y ⟨⟨e, i⟩, o, rfl⟩⟩
end ProPGrothendieck.SO.SurfaceGraphMultiplier
