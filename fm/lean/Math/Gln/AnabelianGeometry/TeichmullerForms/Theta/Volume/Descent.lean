import Gln.AnabelianGeometry.TeichmullerForms.Theta.Volume.Differentials

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Volume
open KaehlerDifferential Module Submodule

variable {k K L U M : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

section semilinear
variable [AddCommGroup M] [Module k M] [Module K M] (τ : U → K →ₐ[k] K) (T : U → M →ₗ[k] M)
  (hT : ∀ a c m, T a (c • m) = τ a c • T a m)
include hT

theorem mem_span_fixed {V : Submodule K M} (hV : ∀ a, ∀ v ∈ V, T a v ∈ V) {v : M} (hv : v ∈ V)
    (h : v ∈ span K {m | ∀ a, T a m = m}) : v ∈ span K {m ∈ V | ∀ a, T a m = m} := by
  classical
  obtain ⟨c, S, hS, -, rfl⟩ := mem_span_iff_exists_finset_subset.1 h
  clear h
  induction S using Finset.strongInduction generalizing c with | H S ih
  have step (d : M → K) (s : M) (hs : s ∈ S) (h0 : d s = 0) :
      ∑ m ∈ S, d m • m ∈ V → ∑ m ∈ S, d m • m ∈ span K {m ∈ V | ∀ a, T a m = m} := by
    rw [← S.sum_erase (a := s) (by simp [h0])]
    exact ih _ (S.erase_ssubset hs) d fun m hm => hS (Finset.mem_of_mem_erase hm)
  obtain rfl | ⟨s, hs⟩ := S.eq_empty_or_nonempty
  · simp
  by_cases h0 : c s = 0
  · exact step c s hs h0 hv
  have hw := V.smul_mem (c s)⁻¹ hv
  by_cases hf : ∀ a, T a ((c s)⁻¹ • ∑ m ∈ S, c m • m) = (c s)⁻¹ • ∑ m ∈ S, c m • m
  · exact (smul_mem_iff _ (inv_ne_zero h0)).1 (subset_span ⟨hw, hf⟩)
  obtain ⟨a, ha⟩ := not_forall.1 hf
  obtain ⟨d, d0, e⟩ : ∃ d : M → K, d s = 0 ∧
      T a ((c s)⁻¹ • ∑ m ∈ S, c m • m) - (c s)⁻¹ • ∑ m ∈ S, c m • m = ∑ m ∈ S, d m • m := by
    refine ⟨fun m => τ a ((c s)⁻¹ * c m) - (c s)⁻¹ * c m, by simp [h0], ?_⟩
    rw [Finset.smul_sum, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m hm => by rw [smul_smul, hT, hS hm, sub_smul]
  have hd := e ▸ sub_mem (hV a _ hw) hw
  obtain ⟨r, hr, r0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e ▸ sub_ne_zero.2 ha)
  have := step (fun m => c m - c r / d r * d m) r hr (by simp [left_ne_zero_of_smul r0])
  simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum] at this
  exact (sub_mem_iff_left _ (smul_mem _ _ (step d s hs d0 hd))).1 (this (sub_mem hv (smul_mem _ _ hd)))

theorem mem_span_constants [IsScalarTower k K M] (hk : ∀ f, (∀ a, τ a f = f) → ∃ c, algebraMap k K c = f)
    {S : Set M} (hS : ∀ m ∈ S, ∀ a, T a m = m) {v : M} (hv : ∀ a, T a v = v) (h : v ∈ span K S) :
    v ∈ span k S := by
  obtain ⟨B, hB, e, hi⟩ := exists_linearIndependent K S
  rw [← e, ← Subtype.range_coe (s := B)] at h
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
  refine sum_mem fun b hb => ?_
  obtain ⟨r, hr⟩ := hk (c b) fun a => linearIndependent_iff'ₛ.1 hi c.support (fun b => τ a (c b)) c
    (by simpa only [Finsupp.sum, map_sum, hT, fun b : B => hS b (hB b.2)] using hv a) b hb
  simpa only [← hr, algebraMap_smul] using (span k S).smul_mem r (subset_span (hB b.2))

theorem apply_mem_span {S : Set M} (a : U) (hS : ∀ m ∈ S, T a m ∈ S) {v : M} (h : v ∈ span K S) :
    T a v ∈ span K S := by
  induction h using span_induction with
  | mem m hm => exact subset_span (hS m hm)
  | zero => simp
  | add _ _ _ _ h h' => simpa using add_mem h h'
  | smul c _ _ h => exact hT a c _ ▸ smul_mem _ _ h

end semilinear

theorem span_invariant_eq_top [Algebra.EssFiniteType k K] (τ : U → K →ₐ[k] K) (T : U → L →ₐ[k] L)
    (φ : K →ₐ[k] L) (A C : IntermediateField k L) (hτ : ∀ a, ∃ b, (τ a).comp (τ b) = .id k K)
    (hφ : ∀ a f, T a (φ f) = φ (τ a f)) (hA : ∀ a, ∀ f ∈ A, T a f ∈ A) (hC : ∀ f ∈ C, ∀ a, T a f = f)
    (add : A ≤ φ.fieldRange ⊔ C) (sub : φ.fieldRange ≤ A ⊔ C)
    (free : ∀ ω, mapForm φ ω ∈ span L (D k L '' A) → ω = 0) :
    span K {ω | ∀ a, mapForm (τ a) ω = ω} = ⊤ := by
  let := φ.toRingHom.toAlgebra
  have := IsScalarTower.of_algHom φ
  let j := KaehlerDifferential.map k k K L
  have hj a ω : mapForm (T a) (j ω) = j (mapForm (τ a) ω) :=
    (mapForm_mapForm _ φ ω).trans <| .trans (by congr 2; exact AlgHom.ext (hφ a)) (mapForm_mapForm φ _ ω).symm
  have hT a (c : K) (ω : Ω[L⁄k]) : mapForm (T a) (c • ω) = τ a c • mapForm (T a) ω := by
    rw [← algebraMap_smul L c, ← algebraMap_smul L (τ a c), mapForm_smul]
    exact congrArg (· • _) (hφ a c)
  let N := span L (D k L '' A)
  have hN a ω : ω ∈ N → mapForm (T a) ω ∈ N := apply_mem_span T (fun a => mapForm (T a))
    (fun _ => mapForm_smul _) a (Set.forall_mem_image.2 fun f hf => ⟨_, hA a f hf, (mapForm_D _ _).symm⟩)
  let G := span K ({ω | ∀ a, mapForm (T a) ω = ω} ∪ N)
  have hG a ω : ω ∈ G → mapForm (T a) ω ∈ G := apply_mem_span τ (fun a => mapForm (T a)) hT a
    fun ω => Or.imp (fun h => (h a).symm ▸ h) (hN a ω)
  let F : Submonoid L := ⟨⟨{f | ∀ a, T a f = f}, fun h h' a => by rw [map_mul, h, h']⟩, fun _ => map_one _⟩
  let R := Algebra.adjoin K (F : Set L)
  have hR r (h : r ∈ R) : r ∈ span K (F : Set L) := by
    rwa [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at h
  have mul r (hr : r ∈ R) ω (hω : ω ∈ G) : r • ω ∈ G := by
    refine (map₂_span_span K (Algebra.lsmul K K Ω[L⁄k] (A := L)).toLinearMap _ _).trans_le (span_mono ?_)
      (apply_mem_map₂ _ (hR r hr) hω)
    exact Set.image2_subset_iff.2 fun f hf ω => Or.imp (fun h a => by simp [hf a, h a]) (N.smul_mem f)
  let G' : Submodule K Ω[L⁄k] :=
    { carrier := {ω | ∃ r ∈ R, r ≠ 0 ∧ r • ω ∈ G}
      zero_mem' := ⟨1, one_mem _, by simp⟩
      add_mem' := fun ⟨r, hr, r0, h⟩ ⟨s, hs, s0, h'⟩ => ⟨r * s, mul_mem hr hs, mul_ne_zero r0 s0, by
        convert add_mem (mul s hs _ h) (mul r hr _ h') using 1; module⟩
      smul_mem' := fun c ω ⟨r, hr, r0, h⟩ => ⟨r, hr, r0, smul_comm c r ω ▸ G.smul_mem c h⟩ }
  have hG' ω : j ω ∈ G' := by
    have le : G ≤ G' := fun ω h => ⟨1, one_mem _, by simpa⟩
    have frac : φ.fieldRange ⊔ C ≤ (IntermediateField.adjoin K (F : Set L)).restrictScalars k :=
      sup_le (fun _ ⟨c, e⟩ => e ▸ (IntermediateField.adjoin K (F : Set L)).algebraMap_mem c)
        fun f hf => IntermediateField.subset_adjoin K _ (hC f hf)
    induction ω using form_induction with
    | add _ _ h h' => simpa using add_mem h h'
    | smul c _ h => simpa using G'.smul_mem c h
    | exact f =>
      rw [map_D]
      refine D_mem_of_mem_sup (N := G'.toAddSubgroup) ?_
        (fun f hf => le (subset_span (.inr (subset_span ⟨f, hf, rfl⟩))))
        (fun f hf => le (subset_span (.inl fun a => by rw [mapForm_D, hC f hf]))) (sub ⟨f, rfl⟩)
      rintro g hg ω ⟨r, hr, r0, h⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := (IntermediateField.mem_adjoin_iff_div (F := K)).1
        (frac (sup_le add le_sup_right hg))
      by_cases v0 : v = 0
      · simp [v0]
      refine ⟨r * v, mul_mem hr hv, mul_ne_zero r0 v0, ?_⟩
      rw [smul_smul, show r * v * (u / v) = u * r by field_simp, mul_smul]
      exact mul u hu _ h
  let I : Submodule K L := ⨅ ω, G.comap (LinearMap.id.smulRight (j ω))
  have hI r : r ∈ I ↔ ∀ ω, r • j ω ∈ G := mem_iInf _
  obtain ⟨c, ⟨hc, fc⟩, c0⟩ : ∃ c ∈ {c ∈ I | ∀ a, T a c = c}, c ≠ 0 := by
    let b := finBasis K Ω[K⁄k]
    choose r hr r0 h using fun i => hG' (b i)
    have : ∏ i, r i ∈ I := (hI _).2 fun ω => by
      rw [← b.sum_repr ω, map_sum, Finset.smul_sum]
      refine sum_mem fun i hi => ?_
      rw [map_smul, smul_comm, ← Finset.prod_erase_mul _ _ hi, mul_smul]
      exact G.smul_mem _ (mul _ (prod_mem fun i _ => hr i) _ (h i))
    have := mem_span_fixed τ (fun a => (T a).toLinearMap) (V := I)
      (fun a c f => (map_mul (T a) (φ c) f).trans (congrArg (· * _) (hφ a c)))
      (fun a f hf => (hI _).2 fun ω => by
        obtain ⟨b, hb⟩ := hτ a
        simpa [hj, mapForm_mapForm, hb] using hG a _ ((hI f).1 hf (mapForm (τ b) ω)))
      this (hR _ (prod_mem fun i _ => hr i))
    by_contra! h
    exact Finset.prod_ne_zero_iff.2 (fun i _ => r0 i) ((span_eq_bot.2 h).le this)
  refine eq_top_iff'.2 fun ω => ?_
  have : j ω ∈ span K ({ω | ∀ a, mapForm (T a) ω = ω} ∪ N.restrictScalars K) :=
    inv_smul_smul₀ c0 (j ω) ▸ mul c⁻¹ (Algebra.subset_adjoin fun a => by rw [map_inv₀, fc]) _ ((hI c).1 hc ω)
  rw [span_union, span_eq, mem_sup] at this
  obtain ⟨g, hg, n, hn, e⟩ := this
  have unique {ω η n m} (hn : n ∈ N) (hm : m ∈ N) (e : j ω + n = j η + m) : ω = η :=
    sub_eq_zero.1 <| free _ <| show j (ω - η) ∈ N by
      convert sub_mem hm hn using 1; rw [map_sub]; linear_combination (norm := abel) e
  have e : j ω + -n = g := by simp [← e]
  have := mem_span_fixed τ (fun a => mapForm (T a)) hT (V := LinearMap.range j ⊔ N.restrictScalars K)
    (fun a v hv => by
      obtain ⟨_, ⟨η, rfl⟩, m, hm, rfl⟩ := mem_sup.1 hv
      rw [map_add, hj]
      exact add_mem_sup ⟨_, rfl⟩ (hN a m hm)) (e ▸ add_mem_sup ⟨ω, rfl⟩ (neg_mem hn)) hg
  have : g ∈ (span K {ω | ∀ a, mapForm (τ a) ω = ω}).map j ⊔ N.restrictScalars K := span_le.2 (fun v hv => by
    obtain ⟨_, ⟨η, rfl⟩, m, hm, rfl⟩ := mem_sup.1 hv.1
    exact add_mem_sup (mem_map_of_mem (subset_span fun a => unique (hN a m hm) hm
      (by simpa [hj] using hv.2 a))) hm) this
  obtain ⟨_, ⟨η, hη, rfl⟩, m, hm, rfl⟩ := mem_sup.1 this
  exact unique (N.neg_mem hn) hm e ▸ hη

end MainClauses.AnabelianReciprocity.Forms.Theta.Volume
