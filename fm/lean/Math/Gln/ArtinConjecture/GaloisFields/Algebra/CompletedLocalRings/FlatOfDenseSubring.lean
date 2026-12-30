import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.FlatRelations
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.LocalCompletionFlat

set_option maxHeartbeats 800000 in
theorem flat_main {A R M : Type} [CommRing A] [CommRing R] [CommRing M]
    [IsNoetherianRing A] [IsLocalRing A] [IsNoetherianRing R] [IsLocalRing R]
    [IsNoetherianRing M] [IsLocalRing M]
    (ι : A →+* R) (F : R →+* M) [IsLocalHom F]
    (hmax : (maximalIdeal A).map ι = maximalIdeal R)
    (happ : ∀ (t : ℕ) (r : R), ∃ a, r - ι a ∈ maximalIdeal R ^ t)
    (hG : (F.comp ι).Flat) : F.Flat := by
  apply flat_of_rel
  intro l f x hfx
  let S : Set (Fin l → M) := (fun c : Fin l → R => fun i => F (c i)) '' {c | ∑ i, f i * c i = 0}
  let N : Submodule M (Fin l → M) := Submodule.span M S
  suffices hx : x ∈ N by
    obtain ⟨k, m, v, hv⟩ := Submodule.mem_span_set'.1 hx
    choose c hc hcv using fun j => (v j).2
    refine ⟨k, fun i j => c j i, m, fun i => ?_, fun j => hc j⟩
    rw [← hv]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hcv j, mul_comm]
  have key : ∀ n : ℕ, ∃ v ∈ N, x - v ∈ maximalIdeal M ^ n • (⊤ : Submodule M (Fin l → M)) := by
    intro n
    let J : Submodule R R := Submodule.span R (Set.range f)
    obtain ⟨c0, hc0⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal R) J
    have hAR : ∀ r ∈ J, r ∈ maximalIdeal R ^ (n + c0) → r ∈ (maximalIdeal R ^ n) • J := by
      intro r hrJ hrt
      have hr : r ∈ (maximalIdeal R ^ (n + c0) • (⊤ : Submodule R R) ⊓ J) :=
        ⟨by simpa [smul_eq_mul, Ideal.mul_top] using hrt, hrJ⟩
      rw [hc0 (n + c0) (by omega), show n + c0 - c0 = n by omega] at hr
      exact Submodule.smul_mono le_rfl inf_le_right hr
    choose a ha using happ (n + c0)
    let e : Fin l → R := fun i => f i - ι (a (f i))
    obtain ⟨p, β, hβ⟩ := Submodule.fg_iff_exists_fin_generating_family.1
      ((maximalIdeal A ^ (n + c0)).fg_of_isNoetherianRing)
    have hβ' : Ideal.span (Set.range β) = maximalIdeal A ^ (n + c0) := hβ
    have hβmem : ∀ j, β j ∈ maximalIdeal A ^ (n + c0) := fun j => hβ' ▸ Ideal.subset_span ⟨j, rfl⟩
    have hRt : maximalIdeal R ^ (n + c0) = (maximalIdeal A ^ (n + c0)).map ι := by
      rw [Ideal.map_pow, hmax]
    have hspan : ((maximalIdeal A ^ (n + c0)).map ι).map F =
        Ideal.span (Set.range (fun j => F (ι (β j)))) := by
      rw [← hβ', Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
      rfl
    have hz : ∑ i, F (e i) * x i ∈ Ideal.span (Set.range fun j => F (ι (β j))) := by
      rw [← hspan]
      refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem F ?_)
      rw [← hRt]; exact ha (f i)
    obtain ⟨u, hu⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hz
    let w : Fin l ⊕ Fin p → A := Sum.elim (fun i => a (f i)) β
    let xx : Fin l ⊕ Fin p → M := Sum.elim x u
    have hsplit : ∑ i, F (f i) * x i = ∑ i, F (ι (a (f i))) * x i + ∑ i, F (e i) * x i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [e, map_sub]; ring
    have hrel : ∑ ii, (F.comp ι) (w ii) * xx ii = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [w, xx, Sum.elim_inl, Sum.elim_inr, RingHom.comp_apply]
      rw [← hfx, hsplit, ← hu]
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    obtain ⟨k, d, y, hd1, hd2⟩ := rel_of_flat (F.comp ι) hG w xx hrel
    let c : Fin k → Fin l → R := fun s i => ι (d (Sum.inl i) s)
    have hcJ : ∀ s, ∑ i, f i * c s i ∈ J := fun s =>
      Submodule.sum_mem _ fun i _ => by
        rw [mul_comm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hct : ∀ s, ∑ i, f i * c s i ∈ maximalIdeal R ^ (n + c0) := by
      intro s
      have h2 := hd2 s
      rw [Fintype.sum_sum_type] at h2
      simp only [w, Sum.elim_inl, Sum.elim_inr] at h2
      have hsum : ∑ i, f i * c s i = ι (∑ i, a (f i) * d (Sum.inl i) s) + ∑ i, e i * c s i := by
        simp only [map_sum, map_mul, ← Finset.sum_add_distrib, c, e]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hsum]
      refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (ha (f i)))
      have h3 : ∑ i, a (f i) * d (Sum.inl i) s = -∑ j, β j * d (Sum.inr j) s :=
        eq_neg_of_add_eq_zero_left h2
      rw [h3, hRt]
      exact Ideal.mem_map_of_mem _
        (neg_mem (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hβmem j)))
    have hb : ∀ s, ∃ b : Fin l → R, (∀ i, b i ∈ maximalIdeal R ^ n) ∧
        ∑ i, f i * b i = ∑ i, f i * c s i := by
      intro s
      have := hAR _ (hcJ s) (hct s)
      obtain ⟨b, hb1, hb2⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum (maximalIdeal R ^ n) f _).1 this
      refine ⟨b, hb1, ?_⟩
      rw [← hb2, Finsupp.sum_fintype _ _ (by simp)]
      simp [smul_eq_mul, mul_comm]
    choose b hb1 hb2 using hb
    refine ⟨∑ s, y s • (fun i => F (c s i - b s i)), ?_, ?_⟩
    · refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨fun i => c s i - b s i, ?_, rfl⟩)
      show ∑ i, f i * (c s i - b s i) = 0
      simp only [mul_sub, Finset.sum_sub_distrib, hb2 s, sub_self]
    · have hxeq : x - ∑ s, y s • (fun i => F (c s i - b s i)) = ∑ s, y s • (fun i => F (b s i)) := by
        ext i
        have h1 := hd1 (Sum.inl i)
        simp only [xx, Sum.elim_inl, RingHom.comp_apply] at h1
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub]
        rw [h1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [c]; ring
      rw [hxeq]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
        (vec_mem_smul_top _ _ fun i => map_pow_le F n _ (hb1 s i))
  have hz : N.mkQ x = 0 := by
    refine IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal M) ((Fin l → M) ⧸ N)) _
      fun n => ?_
    obtain ⟨v, hvN, hv⟩ := key n
    rw [SModEq.zero]
    have hxv : N.mkQ x = N.mkQ (x - v) := by
      have h0 : N.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero N).2 hvN
      rw [map_sub, h0, sub_zero]
    rw [hxv]
    have h2 := Submodule.mem_map_of_mem (f := N.mkQ) hv
    rw [Submodule.map_smul''] at h2
    exact Submodule.smul_mono le_rfl le_top h2
  exact (Submodule.Quotient.mk_eq_zero N).1 hz

end ArtinGaloisProofs.LocalCompletionFlat
