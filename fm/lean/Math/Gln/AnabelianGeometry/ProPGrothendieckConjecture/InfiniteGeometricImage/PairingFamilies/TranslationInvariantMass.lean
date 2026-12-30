import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.DensityBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import Mathlib.GroupTheory.RegularWreathProduct

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.SO.C Multiplicative MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
open scoped Classical
theorem v2_sum {A R : Type} [Group A] [Fintype A] [CommRing R] (ν : A → R) (e : A) (h : ∀ g, ν (g * e) = ν g) : (orderOf e : R) ∣ ∑ g, ν g := by
  have k : ∀ (n : ℕ) g, ν (g * e ^ n) = ν g := fun n g => n.rec (by simp) fun n q => by rw [pow_succ, ← mul_assoc, h, q]
  rw [← Finset.sum_fiberwise _ (QuotientGroup.mk (s := Subgroup.zpowers e))]
  refine Finset.dvd_sum fun q _ => ⟨ν q.out, ?_⟩
  rw [← Finset.sum_bij (s := Finset.univ) (f := fun _ : Subgroup.zpowers e => ν q.out) (fun z _ => q.out * z) (by simp) (by simp) (fun g m => ⟨⟨_, QuotientGroup.eq.1 (q.out_eq'.trans (Finset.mem_filter.1 m).2.symm)⟩, by simp, by simp⟩) fun z _ => by
    obtain ⟨n, o⟩ := (mem_powers_iff_mem_zpowers).2 z.2
    rw [← o, k]]
  simp [Fintype.card_zpowers]
theorem relIndex_ne_zero_of_coset_representatives {A : Type} [Group A] {P S K : Subgroup A} (i : P.relIndex S ≠ 0) (le : S ≤ K) (h : ∀ g ∈ K, ∃ s ∈ S, s⁻¹ * g ∈ P) : P.relIndex K ≠ 0 := by
  have := Nat.finite_of_card_ne_zero i
  have : Finite (K ⧸ P.subgroupOf K) := .of_surjective (Subgroup.quotientSubgroupOfEmbeddingOfLE P le) (QuotientGroup.mk_surjective.forall.2 fun g => let ⟨s, a, b⟩ := h g g.2
    ⟨QuotientGroup.mk ⟨s, a⟩, (Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk P le _).trans (QuotientGroup.eq.2 b)⟩)
  exact Subgroup.index_ne_zero_of_finite
theorem v2_or {A X : Type} [Group A] [MulAction A X] (S : Subgroup A) (y : X) : (orbit S y).Finite ↔ (stabilizer A y).relIndex S ≠ 0 := by
  rw [Subgroup.relIndex, show (stabilizer A y).subgroupOf S = stabilizer S y from rfl, index_stabilizer]
  exact ⟨fun f => Set.ncard_ne_zero_of_mem (mem_orbit_self y) f, Set.finite_of_ncard_ne_zero⟩
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {U O : Subgroup Y.Q}
theorem exists_isProPSurfaceGroup_genus_add_two (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : ∃ k, Nonempty (CuspidalExtension.ProPSurfaceGroup p (k + 2) 0 Y.Q) := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le' Y.sf.1
  exact ⟨k, e ▸ ⟨⟨Y.a, Y.b, Fin.elim0, Y.pro, by simpa [CuspidalExtension.rel, rel] using Y.sf.2.1, fun D _ _ o x y z r => by simpa [funext_iff] using Y.sf.2.2 D o x y (by simpa [CuspidalExtension.rel, rel] using r)⟩⟩⟩
theorem exists_padicInt_embedding_range_eq_centralizer {a : Y.Q} (n : a ≠ 1) : ∃ e : Multiplicative ℤ_[p] →ₜ* Y.Q, Function.Injective e ∧ ∀ y, Commute y a ↔ ∃ t, y = e t := by
  have : MeasureValuedCocycles.Pf Y.Q := {}
  obtain ⟨k, ⟨S⟩⟩ := exists_isProPSurfaceGroup_genus_add_two Y
  exact (CuspidalExtension.finiteOrderExponent_CZ_holds p _ _ _ S a (by omega) n).imp fun _ o => ⟨o.1, o.2.1⟩
theorem v2_in : (In Y).Normal := ⟨by rintro _ ⟨q, rfl⟩ k; exact ⟨k q, MulEquiv.ext fun y => by simp⟩⟩
theorem relIndex_sup_inner_ne_zero {G S T : Subgroup (MulAut Y.Q)} (i : (S ⊔ In Y).relIndex G ≠ 0) (j : T.relIndex S ≠ 0) : (T ⊔ In Y).relIndex G ≠ 0 := by
  have := v2_in (Y := Y)
  refine Subgroup.relIndex_ne_zero_trans (relIndex_ne_zero_of_coset_representatives (mt (Subgroup.relIndex_eq_zero_of_le_left le_sup_left) j) le_sup_left fun g m => ?_) i
  obtain ⟨s, a, t, b, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 m
  exact ⟨s, a, by simpa using Subgroup.mem_sup_right b⟩
theorem node_of_mem_vertex_of_inner_le {G : Subgroup (MulAut Y.Q)} (iG : In Y ≤ G) (cG : ∀ k ∈ G, Continuous k) {F} (v : IsVertexSubgroup G F) {a} (m : a ∈ F) (n : a ≠ 1) : VirtuallySolubleAction.HoldsForPowersOnAllLayers p G a := ⟨n, fun O i cr _ => by
  obtain ⟨S, le, s1, s2, -⟩ := v
  have := v2_in (Y := Y)
  let P : Subgroup (MulAut Y.Q) := ⟨⟨⟨{k | k ∈ G ∧ ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom O l → l (k (a ^ i)) = l (a ^ i)}, fun {s t} u w => ⟨mul_mem u.1 w.1, fun l o =>
    (w.2 _ (isForm_comp_of_isOpenInvariant o (cG s u.1) (Ke_of_Cr cr (cG s u.1)))).trans (u.2 l o)⟩⟩, one_mem _, fun _ _ => rfl⟩, fun {s} u => ⟨inv_mem u.1, fun l o => by
      simpa using (u.2 _ (isForm_comp_of_isOpenInvariant o (cG _ (inv_mem u.1)) (Ke_of_Cr cr (cG _ (inv_mem u.1))))).symm⟩⟩
  refine ⟨P, fun _ u => u.1, Subgroup.relIndex_ne_zero_trans (K := S ⊓ stabilizer _ a ⊔ In Y) (relIndex_ne_zero_of_coset_representatives (S := In Y) ?_ le_sup_right fun g w => ?_) (relIndex_sup_inner_ne_zero s1 (by
    rw [Subgroup.inf_relIndex_left]; exact (v2_or S a).1 ((s2 a).1 m))), fun k u => ⟨(Ke_of_Cr cr (cG k u.1)).2, fun l l' s t => by rw [u.2 l s, u.2 l' t]⟩⟩
  · rw [In, MonoidHom.range_eq_map, ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right]
    exact mt (fun z => Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le (show O ≤ P.comap conj from fun y u => ⟨iG ⟨y, rfl⟩, fun l o => congrFun (form_comp_conj o u) _⟩))) (index_ne_zero_and_pow_index_mem cr).1
  · rw [sup_comm] at w
    obtain ⟨t, b, s, u, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 w
    refine ⟨t, b, ?_⟩
    rw [inv_mul_cancel_left]
    exact ⟨le u.1, fun l _ => by rw [map_pow, show s a = a from u.2]⟩⟩
theorem v2_f {a c : Y.Q} (n : ¬ Commute a c) : ∃ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) ∧ a ∈ U ∧ ∀ b, ∃ f : Y.Q → ℤ_[p], IsZeroExtendedHom U f ∧ f a = 0 ∧ f b = 0 ∧ ∃ i : ℤ, f (c ^ i * a * (c ^ i)⁻¹) ≠ 0 := by
  have : MeasureValuedCocycles.Pf Y.Q := {}
  obtain ⟨k, ⟨S⟩⟩ := exists_isProPSurfaceGroup_genus_add_two Y
  let Γ := Multiplicative (ZMod p)
  obtain ⟨V, ha, hc, t, t1, t2, t3⟩ := (CuspidalExtension.thF2 CuspidalExtension.surfaceGroupBasicProperties_holds CuspidalExtension.finiteOrderExponent_OS_holds (CuspidalExtension.centralExtensionSplitsIndexP_of_basicProperties CuspidalExtension.surfaceGroupBasicProperties_holds) p k _ S a c).resolve_left (by
      rintro ⟨w, s, t, -, rfl, rfl⟩
      exact n ((Commute.all s t).map w)) (Γ ≀ᵣ Γ) (.of_card (n := p + 1) (by simp [RegularWreathProduct.card, Γ, pow_add])) ⟨Pi.mulSingle 1 (ofAdd 1), 1⟩ (RegularWreathProduct.inl (ofAdd 1))
  let U := (RegularWreathProduct.rightHom.comp t).ker.map V.toSubgroup.subtype
  have o : IsOpen (U : Set Y.Q) := V.isOpen.isOpenMap_subtype_val _ ((t1.comp RegularWreathProduct.right).isOpen_fiber 1)
  have le : U ≤ V.toSubgroup := Subgroup.map_subtype_le _
  let τ : U →* Γ ≀ᵣ Γ := t.comp (Subgroup.inclusion le)
  have r1 : ∀ y, (τ y).right = 1 := by rintro ⟨_, y, m, rfl⟩; exact m
  have cj : ∀ i : ℤ, t (⟨c, hc⟩ ^ i * ⟨a, ha⟩ * (⟨c, hc⟩ ^ i)⁻¹) = ⟨Pi.mulSingle (ofAdd (i : ZMod p)) (ofAdd 1), 1⟩ := fun i => by
    rw [map_mul, map_mul, map_inv, map_zpow, t2, t3, ← map_zpow, show (ofAdd 1 : Γ) ^ i = ofAdd (i : ZMod p) by rw [← ofAdd_zsmul, zsmul_one]]
    ext q
    · simp [Pi.mulSingle_apply, inv_mul_eq_one, eq_comm (a := q)]
    · simp
  have mU : ∀ i : ℤ, c ^ i * a * (c ^ i)⁻¹ ∈ U := fun i => ⟨_, congrArg RegularWreathProduct.right (cj i), rfl⟩
  obtain ⟨g, x, -, s, -⟩ := exists_surface_generators_dual_basis Y o
  have : ∀ j : ℤ, ∃ l : Y.Q → ℤ_[p], IsZeroExtendedHom U l ∧ ∀ i : ℤ, PadicInt.toZMod (l (c ^ i * a * (c ^ i)⁻¹)) = if (j : ZMod p) = i then 1 else 0 := fun j => by
    let χ : U →* Γ := .mk' (fun y => (τ y).left (ofAdd (j : ZMod p))) fun y z => by simp [r1]
    obtain ⟨l, l1, l2, l3⟩ := FinitelyGeneratedFields.et_ex s (fun i => (χ (x (.inl i))).toAdd.val) fun i => (χ (x (.inr i))).toAdd.val
    obtain ⟨L, L1, L2⟩ := exists_extension_of_additive_on_open o (fun y => (l y).toAdd) l1 (by simp)
    have e := (s.2.2 Γ (.of_card (n := 1) (by simp [Γ])) (χ ∘ x ∘ .inl) (χ ∘ x ∘ .inr) (by simp [rel])).unique (y₁ := (PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative.comp l) (y₂ := χ)
      ⟨(IsLocallyConstant.iff_continuous (Y := ZMod p) _).2 (v1_cm.comp l1), funext fun i => (congrArg PadicInt.toZMod (l2 i)).trans (by simp; rfl), funext fun i => (congrArg PadicInt.toZMod (l3 i)).trans (by simp; rfl)⟩
      ⟨(t1.comp_continuous (continuous_subtype_val.subtype_mk _)).comp fun w => w.left _, rfl, rfl⟩
    refine ⟨L, L1, fun i => (congrArg _ (L2 ⟨_, mU i⟩)).trans ((DFunLike.congr_fun e ⟨_, mU i⟩).trans ((congrArg (fun w => w.left (ofAdd (j : ZMod p))) (cj i)).trans ?_))⟩
    simp only [Pi.mulSingle_apply, EmbeddingLike.apply_eq_iff_eq]
    rfl
  choose l l1 l2 using this
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.out.two_le Y.odd.symm⟩
  have n1 := ZMod.neg_one_ne_one (n := p)
  let m (j) := l 0 a • l j - l j a • l 0
  have sp : ∀ (u v : ℤ_[p]) f g, IsZeroExtendedHom U f → IsZeroExtendedHom U g → IsZeroExtendedHom U (u • f - v • g : Y.Q → ℤ_[p]) := fun u v f g a b => Ho_of_mem_span (sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span a)) (Submodule.smul_mem _ _ (Submodule.subset_span b)))
  have m0 : ∀ j, m j a = 0 := fun j => by simp [m, mul_comm]
  have l3 : ∀ j, PadicInt.toZMod (l j a) = if (j : ZMod p) = 0 then 1 else 0 := fun j => by simpa using l2 j 0
  have dt : m 1 (c ^ (1 : ℤ) * a * (c ^ (1 : ℤ))⁻¹) * m (-1) (c ^ (-1 : ℤ) * a * (c ^ (-1 : ℤ))⁻¹) - m 1 (c ^ (-1 : ℤ) * a * (c ^ (-1 : ℤ))⁻¹) * m (-1) (c ^ (1 : ℤ) * a * (c ^ (1 : ℤ))⁻¹) ≠ 0 := fun z => by
    have := congrArg PadicInt.toZMod z
    simp only [m, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, l2, l3] at this
    simp [n1, n1.symm] at this
  refine ⟨U, o, by simpa using mU 0, fun b => ?_⟩
  by_contra! no
  have h1 := no _ (sp (m (-1) b) (m 1 b) _ _ (sp _ _ _ _ (l1 1) (l1 0)) (sp _ _ _ _ (l1 (-1)) (l1 0))) (show _ * m 1 a - _ * m (-1) a = 0 by simp [m0]) (show _ * m 1 b - _ * m (-1) b = 0 by ring)
  have e1 : m (-1) b * m 1 _ - m 1 b * m (-1) _ = 0 := h1 1
  have e2 : m (-1) b * m 1 _ - m 1 b * m (-1) _ = 0 := h1 (-1)
  have h2 := no _ (sp _ _ _ _ (l1 1) (l1 0)) (m0 1) ((mul_eq_zero.1 (show m 1 b * _ = 0 by linear_combination m 1 (c ^ (-1 : ℤ) * a * (c ^ (-1 : ℤ))⁻¹) * e1 - m 1 (c ^ (1 : ℤ) * a * (c ^ (1 : ℤ))⁻¹) * e2)).resolve_right dt)
  exact dt (by rw [show m 1 _ = 0 from h2 1, show m 1 _ = 0 from h2 (-1)]; ring)
theorem v2_ho {f : Y.Q → ℤ_[p]} (hf : IsZeroExtendedHom O f) {y z} (a : y ∈ O) (b : z ∈ O) : f (y⁻¹ * z) = f z - f y ∧ f (y⁻¹ * z * y) = f z := by
  have := hf.2.2 _ a _ (mul_mem (inv_mem a) b)
  rw [mul_inv_cancel_left] at this
  rw [hf.2.2 _ (mul_mem (inv_mem a) b) _ a, this]
  exact ⟨by ring, by ring⟩
theorem pairing_eq_zero_of_translation_invariant (h : IsIntersectionPairingFamily I) (o : IsOpen (U : Set Y.Q)) (le : U ≤ O) {f : Y.Q → ℤ_[p]} (hf : IsZeroExtendedHom O f) {x z} (mx : x ∈ U) (mz : z ∈ U) (fx : f x = 0) (fz : f z = 0) {κ} (k0 : κ ≠ 0)
    (H : ∀ (N : ℕ) (W : Subgroup Y.Q), IsOpen (W : Set Y.Q) → (∀ y, y ∈ W ↔ y ∈ U ∧ (p : ℤ_[p]) ^ N ∣ f y) → ∀ g ∈ U, ∃ g' ∈ U, f g' = f g + κ ∧ I W x (g'⁻¹ * z * g') = I W x (g⁻¹ * z * g)) : I U x z = 0 := by
  refine (mul_eq_zero.1 (PadicInt.ext_of_toZModPow.1 fun N => ?_)).resolve_right k0
  obtain ⟨φ, e⟩ := exists_monoidHom_eq_form hf
  let ψ : U →* Multiplicative (ZMod (p ^ N)) := (PadicInt.toZModPow N).toAddMonoidHom.toMultiplicative.comp (φ.comp (Subgroup.inclusion le))
  have dv : ∀ y, PadicInt.toZModPow N y = 0 ↔ (p : ℤ_[p]) ^ N ∣ y := fun y => by rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  have e1 : ∀ y : U, ψ y = ofAdd (PadicInt.toZModPow N (f y)) := fun y => congrArg (fun t => ofAdd (PadicInt.toZModPow N t)) (e ⟨y, le y.2⟩).symm
  let W := ψ.ker.map U.subtype
  have so : W.subgroupOf U = ψ.ker := Subgroup.comap_map_eq_self_of_injective Subtype.val_injective _
  have hW : ∀ y, y ∈ W ↔ y ∈ U ∧ (p : ℤ_[p]) ^ N ∣ f y := fun y => ⟨by rintro ⟨y, m, rfl⟩; exact ⟨y.2, (dv _).1 ((e1 y).symm.trans m)⟩, fun m => ⟨⟨y, m.1⟩, (e1 _).trans ((dv _).2 m.2), rfl⟩⟩
  have oW : IsOpen (W : Set Y.Q) := by
    convert o.inter (((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ N).comp_continuous hf.1).isOpen_fiber 0) using 1
    exact Set.ext fun y => (hW y).trans (and_congr_right fun _ => (dv _).symm)
  have xW := (hW x).2 ⟨mx, by simp [fx]⟩
  have : (W.subgroupOf U).Normal := so ▸ inferInstance
  have := W.quotient_finite_of_isOpen oW
  have := W.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (U ⧸ W.subgroupOf U)
  have nu : ∀ g g', g⁻¹ * g' ∈ W → I W x (g'⁻¹ * z * g') = I W x (g⁻¹ * z * g) := fun g g' m => by
    simpa [mul_assoc] using (congrFun (form_comp_conj (u_ho h oW xW) m) (g'⁻¹ * z * g')).symm
  obtain ⟨d, d1, d2, -⟩ := H N W oW hW 1 (one_mem _)
  rw [show f 1 = 0 by simpa using u_n hf (one_mem _) 0, zero_add] at d2
  rw [((h U o).2.2.2.1 W (Subgroup.map_subtype_le _) oW x xW).2.2 z fun y m => (hW _).2 ⟨mul_mem (mul_mem (inv_mem m) mz) m, by simp [(v2_ho hf (le m) (le mz)).2, fz]⟩, AbsoluteGrothendieck.SurfaceGroupFreeCover.cor, finsum_eq_sum_of_fintype, map_zero, dv]
  refine Dvd.dvd.trans ?_ (mul_dvd_mul_right (v2_sum _ (QuotientGroup.mk ⟨d, d1⟩) fun q => ?_) κ)
  · have := (hW _).1 ((QuotientGroup.eq_one_iff (N := W.subgroupOf U) _).1 ((QuotientGroup.mk_pow _ (⟨d, d1⟩ : U) _).trans (pow_orderOf_eq_one _)))
    simpa [u_n hf (le d1), d2] using this.2
  · obtain ⟨g, g1, g2, g3⟩ := H N W oW hW q.out q.out.2
    have m : (q.out * ⟨d, d1⟩)⁻¹ * (q * QuotientGroup.mk (⟨d, d1⟩ : U)).out ∈ W.subgroupOf U := QuotientGroup.eq.1 (by simp)
    refine (nu _ _ m).trans ((nu g _ ((hW _).2 ⟨mul_mem (inv_mem g1) (mul_mem q.out.2 d1), ?_⟩)).trans g3)
    rw [(v2_ho hf (le g1) (le (mul_mem q.out.2 d1))).1, g2, hf.2.2 _ (le q.out.2) _ (le d1), d2, sub_self]
    exact dvd_zero _
end ProPGrothendieck.SO.U
