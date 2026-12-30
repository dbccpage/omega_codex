import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.Inertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Unramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.BaseWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part24

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology IntermediateField
section
variable {E Γ : Type} [Group E] [TopologicalSpace E] [CompactSpace E] [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (ϖ : E →* Γ) (c : Continuous ϖ)
include c
theorem exists_additive_descend_to_image {X M : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] (G : Subgroup E) (cG : IsClosed (G : Set E))
    (φ : E → M) (cφ : ContinuousOn φ G) (ad : ∀ d ∈ G, ∀ d' ∈ G, φ (d * d') = φ d + φ d') (kr : ∀ d ∈ G, ϖ d = 1 → φ d = 0) (r : X →* Γ) (cr : Continuous r) (hr : ∀ x, r x ∈ G.map ϖ) :
    ∃ ρ : X →ₜ* Multiplicative M, ∀ x, ∀ d ∈ G, ϖ d = r x → ρ x = .ofAdd (φ d) := by
  choose δ h1 h2 using fun x => Subgroup.mem_map.1 (hr x)
  have key : ∀ x, ∀ d ∈ G, ϖ d = r x → φ (δ x) = φ d := fun x d m e => by
    have o := G.mul_mem (G.inv_mem m) (h1 x)
    have := ad d m _ o
    rwa [mul_inv_cancel_left, kr _ o (by rw [map_mul, map_inv, e, h2, inv_mul_cancel]), add_zero] at this
  let ρ : X →* Multiplicative M := .mk' (fun x => .ofAdd (φ (δ x))) fun a b => by
    rw [key _ _ (G.mul_mem (h1 a) (h1 b)) (by rw [map_mul, map_mul, h2, h2]), ad _ (h1 a) _ (h1 b), ofAdd_add]
  refine ⟨⟨ρ, continuous_of_continuousAt_one ρ fun O o => ?_⟩, fun x d m e => congrArg Multiplicative.ofAdd (key x d m e)⟩
  rw [map_one] at o
  obtain ⟨W, w1, w2, w3⟩ := mem_nhds_iff.1 (continuous_ofAdd.continuousAt (x := (0 : M)) o)
  have cl := ((cφ.preimage_isClosed_of_isClosed cG w2.isClosed_compl).isCompact.image c).isClosed
  refine mem_map.2 (mem_of_superset ((cl.preimage cr).isOpen_compl.mem_nhds ?_) fun x m => w1 (by_contra fun n => m ⟨δ x, ⟨h1 x, n⟩, h2 x⟩))
  rintro ⟨d, ⟨m, n⟩, e⟩
  exact n (by rw [kr d m (e.trans (map_one r))]; exact w3)
theorem exists_nhds_one_subset_map_of_relIndex [IsTopologicalGroup Γ] {X Y : Subgroup E} (R : Subgroup Γ) (cX : IsClosed (X : Set E)) (i : X.relIndex Y ≠ 0) (j : (Y.map ϖ).relIndex R ≠ 0) :
    ∃ O ∈ 𝓝 (1 : Γ), ∀ s ∈ O, s ∈ R → s ∈ X.map ϖ := by
  have a : (X.map ϖ).relIndex (Y.map ϖ) ≠ 0 := by
    rw [← Subgroup.relIndex_comap]
    exact ne_zero_of_dvd_ne_zero i (Subgroup.relIndex_dvd_of_le_left Y (Subgroup.le_comap_map ϖ X))
  have : ((X.map ϖ).subgroupOf R).FiniteIndex := ⟨Subgroup.relIndex_ne_zero_trans a j⟩
  have o := Subgroup.isOpen_of_isClosed_of_finiteIndex ((X.map ϖ).subgroupOf R) ((cX.isCompact.image c).isClosed.preimage continuous_subtype_val)
  obtain ⟨O, o1, o2⟩ := (mem_nhds_subtype _ _ _).1 (o.mem_nhds (one_mem _))
  exact ⟨O, o1, fun s m n => o2 (show (⟨s, n⟩ : R) ∈ Subtype.val ⁻¹' O from m)⟩
end
theorem openSubgroup_index_eq_prime_pow_of_isCompact {p : ℕ} [Fact p.Prime] (H : Subgroup (Multiplicative ℤ_[p])) (c : IsCompact (H : Set (Multiplicative ℤ_[p]))) (U : OpenSubgroup H) : ∃ e, U.toSubgroup.index = p ^ e := by
  have := isCompact_iff_compactSpace.1 c
  have : CompactSpace H := this
  refine IR.SingleIrreducibleLayer.index_eq_pow_of_tendsto_pow_one (fun x => ?_) U
  rw [IsInducing.subtypeVal.tendsto_nhds_iff]
  have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))).mul_const x.1.toAdd
  rw [zero_mul] at this
  refine ((continuous_ofAdd.tendsto _).comp this).congr fun n => Multiplicative.toAdd.injective ?_
  simp
theorem exists_scaling_into_padicInt {p : ℕ} [Fact p.Prime] (C : ℝ) : ∃ (Φ : ℚ_[p] → ℤ_[p]) (u : ℚ_[p]), u ≠ 0 ∧ ∀ x, ‖x‖ ≤ C → (Φ x : ℚ_[p]) = u * x := by
  classical
  obtain ⟨u, u0, u1⟩ := NormedField.exists_norm_lt ℚ_[p] (r := (|C| + 1)⁻¹) (by positivity)
  refine ⟨fun x => if h : ‖u * x‖ ≤ 1 then ⟨_, h⟩ else 0, u, norm_pos_iff.1 u0, fun x h => ?_⟩
  have : ‖u * x‖ ≤ 1 := by
    rw [norm_mul, ← inv_mul_cancel₀ (a := |C| + 1) (by positivity)]
    exact mul_le_mul u1.le (by linarith [le_abs_self C]) (norm_nonneg _) (by positivity)
  exact congrArg Subtype.val (dif_pos this)
theorem comap_isMaximal_of_sub_const_mem {k R B : Type} [Field k] [CommRing R] [CommRing B] (i : k →+* R) (j : R →+* B) (m : Ideal B) (hm : m ≠ ⊤) (h : ∀ x, ∃ c, j x - j (i c) ∈ m) : (m.comap j).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun o => hm ((Ideal.eq_top_iff_one _).2 (map_one j ▸ o)), fun J x le n o => ?_⟩
  obtain ⟨c, hc⟩ := h x
  have d : x - i c ∈ m.comap j := by rwa [Ideal.mem_comap, map_sub]
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero] at d
    exact n d
  have := J.mul_mem_left (i c⁻¹) (J.sub_mem o (le d))
  rwa [sub_sub_cancel, ← map_mul, inv_mul_cancel₀ c0, map_one] at this
theorem exists_isMaximal_sub_mem_integralClosure {k S T Ω : Type} [Field k] [IsAlgClosed k] [CommRing S] [CommRing T] [Field Ω] [Algebra S Ω] [Algebra T Ω] [Algebra k T] [Algebra.FiniteType k T]
    (a : ∀ x : Ω, IsIntegral S x → IsIntegral T x) (b : ∀ c : k, IsIntegral S (algebraMap T Ω (algebraMap k T c))) (m : Ideal (integralClosure T Ω)) (hm : m.IsMaximal) (s : Ω → Ω)
    (h : ∀ y z : integralClosure T Ω, z.1 = s y → z - y ∈ m) : ∃ m : Ideal (integralClosure S Ω), m.IsMaximal ∧ ∀ y z : integralClosure S Ω, z.1 = s y.1 → z - y ∈ m := by
  obtain ⟨j, hj⟩ : ∃ j : integralClosure S Ω →+* integralClosure T Ω, ∀ x, (j x).1 = x.1 := ⟨(integralClosure S Ω).val.toRingHom.codRestrict _ fun x => a _ x.2, fun _ => rfl⟩
  obtain ⟨i, hi⟩ : ∃ i : k →+* integralClosure S Ω, ∀ c, (i c).1 = algebraMap T Ω (algebraMap k T c) := ⟨((algebraMap T Ω).comp (algebraMap k T)).codRestrict _ b, fun _ => rfl⟩
  refine ⟨m.comap j, comap_isMaximal_of_sub_const_mem i j m hm.ne_top fun x => ?_, fun y z e => ?_⟩
  · obtain ⟨c, hc⟩ := MarkedExtensions₂.exists_sub_algebraMap_mem_maximal (k := k) (S := T) m (j x)
    refine ⟨c, ?_⟩
    rwa [show j (i c) = algebraMap T _ (algebraMap k _ c) from Subtype.ext ((hj _).trans (hi c))]
  · rw [Ideal.mem_comap, map_sub]
    exact h (j y) (j z) (by rw [hj, hj, e])
section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K Ω] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {A A' : Finset Ω} (l : A ⊆ A')
include l
theorem isIntegral_adjoin_of_isIntegral_adjoin (x : Ω) (h : IsIntegral (Algebra.adjoin K (A : Set Ω)) x) : IsIntegral (Algebra.adjoin k (A' : Set Ω)) x := by
  have a : Algebra.adjoin K (A : Set Ω) ≤ (Algebra.adjoin k (A' : Set Ω)).restrictScalars K := Algebra.adjoin_le fun x o => Algebra.subset_adjoin (R := k) (l o)
  exact IsIntegral.map_of_comp_eq ((Algebra.adjoin K (A : Set Ω)).val.toRingHom.codRestrict (Algebra.adjoin k (A' : Set Ω)) fun y => a y.2) (RingHom.id Ω) (RingHom.ext fun _ => rfl) h
theorem isInertiaAtClosedPoint_of_sub_mem [IsAlgClosed k] [Algebra.IsAlgebraic K k] (m : Ideal (integralClosure (Algebra.adjoin k (A' : Set Ω)) Ω)) (hm : m.IsMaximal)
    (s : Ω ≃ₐ[adjoin K (A : Set Ω)] Ω) (h : ∀ y z : integralClosure (Algebra.adjoin k (A' : Set Ω)) Ω, z.1 = s y → z - y ∈ m) : IsInertiaAtClosedPoint A s := by
  have : Algebra.FiniteType k (Algebra.adjoin k (A' : Set Ω)) := (Subalgebra.fg_iff_finiteType _).1 ⟨A', rfl⟩
  refine exists_isMaximal_sub_mem_integralClosure (k := k) (isIntegral_adjoin_of_isIntegral_adjoin l) (fun c => ?_) m hm s h
  rw [← IsScalarTower.algebraMap_apply]
  exact (Algebra.IsIntegral.isIntegral (R := K) c).algebraMap.tower_top
end
end ProPGrothendieck.SO.S
