import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Cocycles.Duality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.QuotientRelation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Measures.ActionOnStableSubmodule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Existence

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {D F V V' R R' : Type} [Group D] [Group F] [CommRing R] [AddCommGroup V] [Module R V] [CommRing R'] [AddCommGroup V'] [Module R' V'] {g n : ℕ}
  (ρ : F →* Module.End R V)
theorem rep_mul_apply (x y : F) (v : V) : ρ (x * y) v = ρ x (ρ y v) := by rw [map_mul]; rfl
theorem rep_one_apply (v : V) : ρ 1 v = v := by rw [map_one]; rfl
theorem rep_apply_inv_apply (x : F) (v : V) : ρ x (ρ x⁻¹ v) = v := by rw [← rep_mul_apply, mul_inv_cancel, rep_one_apply]
theorem rep_inv_apply_rep_apply (x : F) (v : V) : ρ x⁻¹ (ρ x v) = v := by rw [← rep_mul_apply, inv_mul_cancel, rep_one_apply]
def isDualChain (a b : Fin g → F) (c : Fin n → F) (Z : F → V) (ψ : (Fin g ⊕ Fin g) ⊕ Fin n → V) : Prop :=
  (∀ i : Fin g, ρ (HandlePrefixWord a b i) (Z (a i)) = -ψ (.inl (.inl i))) ∧ (∀ i : Fin g, ρ (HandlePrefixWord a b i * a i) (Z (b i)) = -ψ (.inl (.inr i))) ∧
    ∀ k : Fin n, ρ (CuspPrefixWord a b c k) (Z (c k)) = ρ (DualGenerators a b c (.inr k)) (ψ (.inr k)) - ψ (.inr k)
variable {ρ} {a b : Fin g → F} {c : Fin n → F} {Z Z' : F → V} {ψ ψ' : (Fin g ⊕ Fin g) ⊕ Fin n → V}
theorem isDualChain_add (h : isDualChain ρ a b c Z ψ) (h' : isDualChain ρ a b c Z' ψ') : isDualChain ρ a b c (Z + Z') (ψ + ψ') :=
  ⟨fun i => by simp only [Pi.add_apply, map_add, h.1, h'.1]; abel, fun i => by simp only [Pi.add_apply, map_add, h.2.1, h'.2.1]; abel,
    fun i => by simp only [Pi.add_apply, map_add, h.2.2, h'.2.2]; abel⟩
theorem isDualChain_map (h : isDualChain ρ a b c Z ψ) (ρ' : F →* Module.End R' V') (T : V →+ V') (hT : ∀ x v, ρ' x (T v) = T (ρ x v)) :
    isDualChain ρ' a b c (fun x => T (Z x)) (fun s => T (ψ s)) :=
  ⟨fun i => by simp only [hT, h.1, map_neg], fun i => by simp only [hT, h.2.1, map_neg], fun i => by simp only [hT, h.2.2, map_sub]⟩
theorem rep_cusp_sub_eq_conj (k : Fin n) (y : V) : ρ (CuspPrefixWord a b c k) (ρ (c k) y - y) = ρ (DualGenerators a b c (.inr k)) (ρ (CuspPrefixWord a b c k) y) - ρ (CuspPrefixWord a b c k) y := by
  simp only [DualGenerators, map_sub, rep_mul_apply, rep_inv_apply_rep_apply]
theorem exists_isDualChain (h : ∀ k, ∃ y, Z (c k) = ρ (c k) y - y) : ∃ ψ, isDualChain ρ a b c Z ψ := by
  choose y hy using h
  exact ⟨Sum.elim (Sum.elim (fun i => -ρ (HandlePrefixWord a b i) (Z (a i))) fun i => -ρ (HandlePrefixWord a b i * a i) (Z (b i))) fun k => ρ (CuspPrefixWord a b c k) (y k),
    fun i => by simp, fun i => by simp, fun k => by rw [hy, rep_cusp_sub_eq_conj]; rfl⟩
theorem cocycle_cusp_eq_of_dualChain (h : isDualChain ρ a b c Z ψ) (k : Fin n) :
    Z (c k) = ρ (c k) (ρ (CuspPrefixWord a b c k)⁻¹ (ψ (.inr k))) - ρ (CuspPrefixWord a b c k)⁻¹ (ψ (.inr k)) := by
  rw [← rep_inv_apply_rep_apply ρ (CuspPrefixWord a b c k) (Z _), h.2.2, ← rep_inv_apply_rep_apply ρ (CuspPrefixWord a b c k) (ρ (c k) _ - _), rep_cusp_sub_eq_conj, rep_apply_inv_apply]
theorem isDualChain_sum_sub_eq_zero (hZ : ∀ x y, Z (x * y) = Z x + ρ x (Z y)) (hr : rel a b c = 1) (h : isDualChain ρ a b c Z ψ) :
    ∑ s, (ρ (DualGenerators a b c s) (ψ s) - ψ s) = 0 := by
  have e1 : Z 1 = 0 := by simpa using hZ 1 1
  have := fox_cocycle_apply_surface_word (fun x => (ρ x).toAddMonoidHom) (rep_mul_apply ρ) (MonoidHom.id F) Z hZ e1 a b c a b c (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  rw [hr, e1] at this
  rw [this, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [LinearMap.toAddMonoidHom_coe, h.1, h.2.1, h.2.2, map_neg, neg_sub_neg]
variable {O : F → V →ₗ[R] R} (hO : ∀ x y v, O (x * y) v = O y v + O x (ρ y v))
include hO
theorem cocycleForm_one_apply (v : V) : O 1 v = 0 := by
  have := hO 1 1 v
  rw [rep_one_apply, mul_one] at this
  simpa using this
theorem sum_isDualChain_coboundary_eq_zero (hr : rel a b c = 1) (hc : ∀ k v, ρ (c k)⁻¹ v = v → O (c k)⁻¹ v = 0) (ξ : V) (h : isDualChain ρ a b c (fun x => ρ x ξ - ξ) ψ) :
    ∑ s, O (DualGenerators a b c s) (ψ s) = 0 :=
  surfaceMeasureCocycleLemma_key (fun x => (ρ x).toAddMonoidHom) (rep_mul_apply ρ) (rep_one_apply ρ) (fun x => (O x).toAddMonoidHom) hO a b c hr hc ξ ψ h.1 h.2.1 h.2.2
theorem sum_isDualChain_eq_sum_isDualChain (hr : rel a b c = 1) (hc : ∀ k v, ρ (c k)⁻¹ v = v → O (c k)⁻¹ v = 0) (h : isDualChain ρ a b c Z ψ) (h' : isDualChain ρ a b c Z ψ') :
    ∑ s, O (DualGenerators a b c s) (ψ s) = ∑ s, O (DualGenerators a b c s) (ψ' s) := by
  have := isDualChain_add h (isDualChain_map h' ρ (-AddMonoidHom.id V) (by simp))
  have := sum_isDualChain_coboundary_eq_zero hO hr hc 0 (by convert this using 1; funext x; simp)
  simpa [Finset.sum_add_distrib, add_neg_eq_zero, -Fintype.sum_sum_type] using this
def extensionByTrivialRep : F →* Module.End R (V × R) where
  toFun x := LinearMap.prod ((ρ x).comp (LinearMap.fst R V R)) (LinearMap.snd R V R + (O x).comp (LinearMap.fst R V R))
  map_one' := LinearMap.ext fun z => by simp [cocycleForm_one_apply hO]
  map_mul' x y := LinearMap.ext fun z => by simp [hO, add_assoc]
theorem extensionByTrivialRep_apply (x : F) (z : V × R) : extensionByTrivialRep hO x z = (ρ x z.1, z.2 + O x z.1) := rfl
theorem cocycle_relator_eq_sum_dual (π : D →* F) (e : D → V × R) (he : ∀ x y, e (x * y) = e x + extensionByTrivialRep hO (π x) (e y)) (a' b' : Fin g → D) (c' : Fin n → D)
    (ha : ∀ i, π (a' i) = a i) (hb : ∀ i, π (b' i) = b i) (hc : ∀ i, π (c' i) = c i) (y : Fin n → V × R)
    (ea : ∀ i : Fin g, ρ (HandlePrefixWord a b i) (e (a' i)).1 = -ψ (.inl (.inl i))) (eb : ∀ i : Fin g, ρ (HandlePrefixWord a b i * a i) (e (b' i)).1 = -ψ (.inl (.inr i)))
    (ec : ∀ k, e (c' k) = extensionByTrivialRep hO (c k) (y k) - y k) (ey : ∀ k : Fin n, ρ (CuspPrefixWord a b c k) (y k).1 = ψ (.inr k)) :
    e (rel a' b' c') = (∑ s, (ρ (DualGenerators a b c s) (ψ s) - ψ s), ∑ s, O (DualGenerators a b c s) (ψ s)) := by
  have e1 : e 1 = 0 := by simpa using he 1 1
  rw [fox_cocycle_apply_surface_word (fun x => (extensionByTrivialRep hO x).toAddMonoidHom) (rep_mul_apply (extensionByTrivialRep hO)) π e he e1 a' b' c' a b c ha hb hc]
  simp only [LinearMap.toAddMonoidHom_coe, ec, rep_cusp_sub_eq_conj]
  refine Prod.ext ?_ ?_
  · simp only [Fintype.sum_sum_type, Prod.fst_add, Prod.fst_sum, Prod.fst_sub, extensionByTrivialRep_apply, ea, eb, ey, map_neg, neg_sub_neg]
  · simp only [Fintype.sum_sum_type, Prod.snd_add, Prod.snd_sum, Prod.snd_sub, extensionByTrivialRep_apply, ea, eb, ey, map_neg]
    simp
end
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {F : Type} [Group F] [TopologicalSpace F] [Pf F]
theorem mem_closed_subgroup_of_generators_mem₅ (S : ProPSurfaceGroup p g n F) (H : Subgroup F) (hH : IsClosed (H : Set F))
    (ha : ∀ i, S.a i ∈ H) (hb : ∀ i, S.b i ∈ H) (hc : ∀ i, S.c i (ofAdd 1) ∈ H) (x : F) : x ∈ H := by
  have : Subgroup.closure (Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => S.c i (ofAdd 1)) ≤ H := by
    rw [Subgroup.closure_le]
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [ha i, hb i, hc i]
  exact hH.closure_subset_iff.2 this (S.dense x)
theorem exists_surface_added_cusp (S : ProPSurfaceGroup p g n F) (hy : 2 < 2 * g + n) : ∃ (P : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (A : FilledCuspSurfaceGroup p g n P F),
    (∀ i, A.φ (A.T.a i) = S.a i) ∧ (∀ i, A.φ (A.T.b i) = S.b i) ∧ (∀ i t, A.φ (A.T.c i.castSucc t) = S.c i t) := by
  obtain ⟨P, _, _, _, ⟨T⟩⟩ := everyTypeOccurs_of_basicProperties surfaceGroupBasicProperties_holds p g (n + 1)
  obtain ⟨φ, ha, hb, hc⟩ := (surfaceUniversalProperty_holds p g (n + 1) P T F S.pro S.a S.b (Fin.snoc (fun i => S.c i (ofAdd 1)) 1) (by rw [relator_succ_cusps]; simpa using S.one)).exists
  have h1 : ∀ i, φ (T.c i.castSucc (ofAdd 1)) = S.c i (ofAdd 1) := fun i => by simpa using hc i.castSucc
  have h2 : φ (T.c (Fin.last n) (ofAdd 1)) = 1 := by simpa using hc (Fin.last n)
  refine ⟨P, _, _, ‹_›, ⟨T, φ, hy, ?_, subset_antisymm (fun x hx => mem_closure_iff_nhds.2 fun W hW => ?_) ?_⟩, ha, hb, fun i t => ?_⟩
  · exact mem_closed_subgroup_of_generators_mem₅ S φ.toMonoidHom.range (isCompact_range φ.continuous_toFun).isClosed (fun i => ⟨_, ha i⟩) (fun i => ⟨_, hb i⟩) fun i => ⟨_, h1 i⟩
  · obtain ⟨U, hU⟩ := exists_openNormalSubgroup_coset_subset_nhds hW
    let N := Subgroup.normalClosure {T.c (Fin.last n) (ofAdd 1)}
    let U' : OpenNormalSubgroup P := ⟨⟨N ⊔ U.toSubgroup, Subgroup.isOpen_mono le_sup_right U.isOpen⟩, inferInstance⟩
    have := finite_quotient_openNormalSubgroup U'
    let q := QuotientGroup.mk' U'.toSubgroup
    have q1 : q (T.c (Fin.last n) (ofAdd 1)) = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left (Subgroup.subset_normalClosure rfl))
    obtain ⟨t, t1, t2, t3, t4⟩ := (S.univ _ (isPGroup_quotient_of_Pp T.pro U') (fun i => q (T.a i)) (fun i => q (T.b i)) (fun i => q (T.c i.castSucc (ofAdd 1))) (by
      have := congrArg q T.one
      rwa [map_one q, relator_succ_cusps, map_mul q, q1, mul_one, map_rel] at this)).exists
    have : t.comp φ.toMonoidHom = q := locallyConstant_hom_ext_of_dense_closure T.dense _ _ (t1.comp_continuous φ.continuous_toFun) (isLocallyConstant_quotient_mk_openNormalSubgroup U') (by
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact (congrArg t (ha i)).trans (t2 i)
      · exact (congrArg t (hb i)).trans (t3 i)
      · refine Fin.lastCases ?_ (fun i => (congrArg t (h1 i)).trans (t4 i)) i
        exact (congrArg t h2).trans ((map_one t).trans q1.symm))
    have hx' : q x = 1 := by rw [← this]; exact (congrArg t hx).trans (map_one t)
    have : x ∈ ((N ⊔ U.toSubgroup : Subgroup P) : Set P) := (QuotientGroup.eq_one_iff _).1 hx'
    rw [Subgroup.mul_normal] at this
    obtain ⟨y, hy, v, hv, rfl⟩ := this
    exact ⟨y, hU y (QuotientGroup.mk_mul_of_mem y hv), hy⟩
  · exact closure_minimal (Subgroup.normalClosure_le_normal (by rintro _ rfl; exact h2)) (isClosed_eq φ.continuous_toFun continuous_const)
  · exact DFunLike.congr_fun (continuous_hom_padicInt_ext_one (φ.comp (T.c i.castSucc)).toMonoidHom (S.c i).toMonoidHom (φ.comp (T.c i.castSucc)).continuous_toFun (S.c i).continuous_toFun (h1 i)) t
end
end ProPGrothendieck.CuspidalExtension
