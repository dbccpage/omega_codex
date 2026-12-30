import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Smoothness.Flat
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmoothnessBaseChangeDescent
open ArtinAllFields.EF ArtinAllFields.EF.Smo IsLocalRing ArtinSoluble.CA Ideal.Quotient MvPowerSeries

variable {O τ B : Type} [CommRing O] [CommRing B] [Algebra O B] [IsCNL O] {f : B →ₐ[O] Ser O τ} {𝔠 : Ideal B}
  {I 𝔭 : Ideal (Ser O τ)}

theorem smooth_base (h : SmoothAt f 𝔠 I 𝔭) (𝔞 : Ideal B) (le : 𝔞.map f ≤ 𝔭) :
    SmoothAt f (𝔠 ⊔ 𝔞) (I ⊔ 𝔞.map f) 𝔭 := by
  have := h.cnl; have := h.isCompleteNoetherianLocal_quotient₄; have pr := h.prime
  have lI : I ≤ I ⊔ 𝔞.map f := le_sup_left
  have m' : I ⊔ 𝔞.map f ≤ 𝔭 := sup_le h.mem le
  have lc : 𝔠 ≤ 𝔠 ⊔ 𝔞 := le_sup_left
  have c' : 𝔠 ⊔ 𝔞 ≤ (I ⊔ 𝔞.map f).comap f :=
    sup_le (h.le.trans (Ideal.comap_mono lI)) (Ideal.map_le_iff_le_comap.1 le_sup_right)
  have hcp : 𝔠 ⊔ 𝔞 ≤ 𝔭.comap f := c'.trans (Ideal.comap_mono m')
  have : IsCNL (B ⧸ (𝔠 ⊔ 𝔞)) := isCompleteNoetherianLocal_quotient_of_le lc hcp (pr.comap f)
  have : IsCNL (Ser O τ ⧸ (I ⊔ 𝔞.map f)) := isCompleteNoetherianLocal_quotient_of_le lI m' pr
  obtain ⟨n, π0, s0, c0⟩ := Smo.pres (f := f) h.le
  let j : B ⧸ (𝔠 ⊔ 𝔞) →+* Ser O τ ⧸ (I ⊔ 𝔞.map f) := Ideal.quotientMap _ f.toRingHom c'
  have := IsLocalHom.of_surjective (factor lI) (factor_surjective lI)
  obtain ⟨π', cj, cx⟩ := Smo.ev j (maximalIdeal _) (fun i => factor lI (π0 (X i)))
    (fun i => map_nonunit (factor lI) _ (Smo.X_mem s0 i))
  let q : PS n (B ⧸ 𝔠) →+* PS n (B ⧸ (𝔠 ⊔ 𝔞)) := MvPowerSeries.map (factor lc)
  have hq : Function.Surjective q := Smo.map_surj (factor_surjective lc)
  have key (x) : π' (q x) = factor lI (π0 x) := by
    refine Smo.ps_ext (π'.comp q) ((factor lI).comp π0) (fun i => ?_) (fun a => ?_) (fun i => ?_) x
    · simpa [q] using (show π' (X i) ∈ maximalIdeal _ by rw [cx]; exact map_nonunit (factor lI) _ (Smo.X_mem s0 i))
    · obtain ⟨b, rfl⟩ := mk_surjective a
      simp only [RingHom.comp_apply, q, MvPowerSeries.map_C, factor_mk, cj, c0]
      rfl
    · simp [q, cx]
  have s' : Function.Surjective π' := fun y => by
    obtain ⟨y0, rfl⟩ := factor_surjective lI y
    obtain ⟨x, rfl⟩ := s0 y0
    exact ⟨q x, key x⟩
  refine Smo.of_pres pr m' c' π' s' (fun b => by rw [cj]; rfl) fun l' hl' => ?_
  obtain ⟨u, hu, st⟩ := h.strong'
  refine ⟨u, hu, ?_⟩
  have compat : ∀ a, π0 (C a) = Ideal.quotientMap I f.toRingHom h.le a := fun a => by
    obtain ⟨b, rfl⟩ := mk_surjective a; rw [c0]; rfl
  let ψ := (factor h.mem).comp π0
  have ff (y : Ser O τ ⧸ I) : factor m' (factor lI y) = factor h.mem y := by
    obtain ⟨z, rfl⟩ := mk_surjective y; rfl
  have e (x) : ((factor m').comp π') (q x) = ψ x := by
    simp only [RingHom.comp_apply, key, ff, ψ]
  have hl : Fn ψ (RingHom.ker π0) (fun x => l' (q x)) :=
    hl'.comp q e (fun x hx => by rw [RingHom.mem_ker, key, RingHom.mem_ker.1 hx, map_zero])
  obtain ⟨d0, hd0, d0C, d0k⟩ := st.weak C π0 s0 compat hl
  let K := RingHom.ker (factor lc)
  have hK (b : B) : mk 𝔠 b ∈ K ↔ b ∈ 𝔠 ⊔ 𝔞 := by
    rw [RingHom.mem_ker, factor_mk, eq_zero_iff_mem]
  have d00 : d0 0 = 0 := by have h2 := hd0.add 0 0; rw [add_zero] at h2; linear_combination -h2
  have Kψ : K.map C ≤ RingHom.ker ψ := Ideal.map_le_iff_le_comap.2 fun k hk => by
    obtain ⟨b, rfl⟩ := mk_surjective k
    rw [Ideal.mem_comap, RingHom.mem_ker]
    show factor h.mem (π0 (C (mk 𝔠 b))) = 0
    rw [c0, factor_mk, eq_zero_iff_mem]
    exact hcp ((hK b).1 hk)
  have Kd : ∀ z ∈ K.map C, d0 z = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨k, -, rfl⟩ := hx; exact d0C k
    | zero => exact d00
    | add x y _ _ a b => rw [hd0.add, a, b, add_zero]
    | smul r x hx a => rw [smul_eq_mul, hd0.mul, a, RingHom.mem_ker.1 (Kψ hx), mul_zero, zero_mul, add_zero]
  have Kq : K.map C ≤ RingHom.ker q := Ideal.map_le_iff_le_comap.2 fun k hk => by
    rw [Ideal.mem_comap, RingHom.mem_ker]
    show MvPowerSeries.map (factor lc) (C k) = 0
    rw [MvPowerSeries.map_C, RingHom.mem_ker.1 hk, map_zero]
  have qK : RingHom.ker q ≤ K.map C := fun x hx => Smo.mem_map_C fun d => by
    have := congrArg (coeff d) (RingHom.mem_ker.1 hx)
    rwa [MvPowerSeries.coeff_map, map_zero] at this
  let d' : PS n (B ⧸ (𝔠 ⊔ 𝔞)) → Ser O τ ⧸ 𝔭 := fun y => d0 (Function.surjInv hq y)
  have dq (x) : d' (q x) = d0 x := by
    have k : Function.surjInv hq (q x) - x ∈ K.map C :=
      qK (by rw [RingHom.mem_ker, map_sub, Function.surjInv_eq hq, sub_self])
    have := hd0.add x (Function.surjInv hq (q x) - x)
    rw [add_sub_cancel, Kd _ k, add_zero] at this
    exact this
  refine ⟨d', ⟨fun y1 y2 => ?_, fun y1 y2 => ?_⟩, fun a => ?_, fun y hy => ?_⟩
  · obtain ⟨x1, rfl⟩ := hq y1; obtain ⟨x2, rfl⟩ := hq y2
    rw [← map_add, dq, dq, dq, hd0.add]
  · obtain ⟨x1, rfl⟩ := hq y1; obtain ⟨x2, rfl⟩ := hq y2
    rw [← map_mul, dq, dq, dq, hd0.mul, e, e]
  · obtain ⟨a0, rfl⟩ := factor_surjective lc a
    rw [show (C (factor lc a0) : PS n (B ⧸ (𝔠 ⊔ 𝔞))) = q (C a0) by simp [q], dq, d0C]
  · obtain ⟨x, rfl⟩ := hq y
    rw [key] at hy
    have hx : π0 x ∈ (K.map C).map π0 := by
      obtain ⟨v, hv⟩ := mk_surjective (π0 x)
      rw [← hv] at hy ⊢
      rw [factor_mk, eq_zero_iff_mem] at hy
      have m1 : mk I v ∈ (𝔞.map f).map (mk I) := by
        have : v ∈ (I ⊔ 𝔞.map f) := hy
        rw [Submodule.mem_sup] at this
        obtain ⟨a1, ha1, a2, ha2, rfl⟩ := this
        rw [map_add, eq_zero_iff_mem.2 ha1, zero_add]
        exact Ideal.mem_map_of_mem _ ha2
      have m2 : (𝔞.map f).map (mk I) ≤ (K.map C).map π0 := by
        rw [Ideal.map_map, show π0.comp C = Ideal.quotientMap I f.toRingHom h.le from RingHom.ext compat]
        have : 𝔞.map (mk 𝔠) ≤ K := Ideal.map_le_iff_le_comap.2 fun b hb => (hK b).2 (Ideal.mem_sup_right hb)
        refine le_trans ?_ (Ideal.map_mono this)
        rw [Smo.map_quot h.le 𝔞]
      exact m2 m1
    obtain ⟨z, hz, ez⟩ := (Ideal.mem_map_iff_of_surjective π0 s0).1 hx
    have k : π0 (x - z) = 0 := by rw [map_sub, ez, sub_self]
    have := hd0.add (x - z) z
    rw [sub_add_cancel, Kd z hz, add_zero, d0k _ k] at this
    rw [dq, this, map_sub, RingHom.mem_ker.1 (Kq hz), sub_zero]

theorem smooth_descend (h : SmoothAt f 𝔠 I 𝔭) {r : B} (hr : f r ∈ sat I 𝔭) : r ∈ sat 𝔠 (𝔭.comap f) := by
  have := h.cnl; have pr := h.prime
  have := h.prime_map
  obtain ⟨v, hv, k⟩ := (LocalRingUniversalProperty.sat_iff pr).1 hr
  let g := Ideal.quotientMap I f.toRingHom h.le
  let a := mk 𝔠 r
  let 𝔞0 : Ideal (B ⧸ 𝔠) := (⊥ : Ideal (B ⧸ 𝔠)).colon {a}
  have an : ∀ x, a * x = 0 → x ∈ 𝔞0 := fun x e => by
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, e]; exact Submodule.zero_mem _
  have z : g a * mk I v = 0 := by
    show mk I (f r) * mk I v = 0
    rw [← map_mul, eq_zero_iff_mem, mul_comm]; exact k
  obtain ⟨v', hv', m⟩ := Smo.flat h.jac an z
  have nle : ¬ 𝔞0 ≤ (𝔭.map (mk I)).comap g := fun l => by
    have := (Ideal.map_le_iff_le_comap.2 l) m
    rcases h.prime_map.mem_or_mem this with a1 | a1
    · exact hv' a1
    · exact hv ((Ideal.mem_quotient_iff_mem h.mem).1 a1)
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 nle
  obtain ⟨u, rfl⟩ := mk_surjective x
  have hu : u ∉ 𝔭.comap f := fun k' => hx' (by
    show mk I (f u) ∈ 𝔭.map (mk I)
    exact Ideal.mem_map_of_mem _ k')
  have hur : u * r ∈ 𝔠 := by
    have := (Submodule.mem_colon_singleton.1 hx)
    rw [smul_eq_mul, Submodule.mem_bot, ← map_mul, eq_zero_iff_mem] at this
    exact this
  exact Ideal.subset_span ⟨u, hu, hur⟩

theorem smooth_descend_quot (h : SmoothAt f 𝔠 I 𝔭) (𝔞 : Ideal B) (le : 𝔞.map f ≤ 𝔭) {r : B}
    (hr : f r ∈ sat (I ⊔ 𝔞.map f) 𝔭) : r ∈ sat (𝔠 ⊔ 𝔞) (𝔭.comap f) :=
  smooth_descend (smooth_base h 𝔞 le) hr

end ArtinAllFieldsProofs.SmoothnessBaseChangeDescent
