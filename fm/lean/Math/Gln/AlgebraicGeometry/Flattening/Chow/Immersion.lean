import Gln.AlgebraicGeometry.Flattening.Chow.MapToProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory.Chow

theorem core {S X U X' T : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] {ι : Type u} [Fintype ι]
    {κ : ι → Type u} (C : Coord T (∀ i, κ i)) (W : ι → X.Opens) (V : ι → S.Opens)
    (hW : ∀ x, ∃ i, x ∈ W i) (φ : ∀ i, (W i).toScheme ⟶ (V i).toScheme)
    (hφ : ∀ i, φ i ≫ (V i).ι = (W i).ι ≫ f) (x : ∀ i, κ i → Γ((W i).toScheme, ⊤))
    (hc : ∀ i, IsClosedImmersion (AffineSpace.homOfVector (φ i) (x i))) (o e : ∀ i, κ i)
    (hxe : ∀ i, x i (e i) = 1) (d : U ⟶ X') [QuasiCompact d] [IsSchemeTheoreticallyDominant d]
    (π : X' ⟶ X) (q : X' ⟶ T) [IsImmersion (pair π q)] (y : ∀ i, κ i → Γ(U, ⊤))
    (hyo : ∀ i, y i (o i) = 1)
    (H1 : ∀ (i : ι) {Y : Scheme.{u}} (k : Y ⟶ U) (w : Y ⟶ (W i).toScheme),
      w ≫ (W i).ι = k ≫ d ≫ π → ∀ a, k.appTop (y i a) = w.appTop (x i a))
    (H2 : ∀ i, U.basicOpen (y i (e i)) ≤ (d ≫ π) ⁻¹ᵁ W i)
    (hg : C.Rep (d ≫ q) fun a => ∏ i, y i (a i)) : IsImmersion (pair (π ≫ f) q) := by
  classical
  have : MorphismProperty.RespectsRight (C := Scheme.{u}) @IsImmersion @IsOpenImmersion :=
    ⟨fun i _ g _ => IsImmersion.comp g i⟩
  have G : ∀ {Ω : Scheme.{u}} (m : Ω ⟶ X') (t : (∀ i, κ i) → Γ(Ω, ⊤)), C.Rep (m ≫ q) t →
      ∀ c, t c = 1 → ∀ i a, (pullback.snd d m).appTop (t (Function.update c i a)) *
        (pullback.fst d m).appTop (y i (c i)) = (pullback.fst d m).appTop (y i a) := by
    intro Ω m t ht c hc i a
    have h1 := C.pull (pullback.fst d m) hg
    rw [pullback.condition_assoc] at h1
    refine ring_key (fun i a => (pullback.fst d m).appTop (y i a)) o
      (fun i => by rw [hyo, map_one]) (fun a => (pullback.snd d m).appTop (t a)) (fun a b => ?_) c
      (by rw [hc, map_one]) i a
    simpa only [map_prod] using C.prop h1 (C.pull (pullback.snd d m) ht) a b
  have hβ : ∀ p : X', ∃ i b, b i = e i ∧ π p ∈ W i ∧ q p ∈ C.D b := by
    intro p
    obtain ⟨i, hi⟩ := hW (π p)
    obtain ⟨c, hc⟩ := C.cover (q p)
    let Ω : X'.Opens := π ⁻¹ᵁ W i ⊓ q ⁻¹ᵁ C.D c
    obtain ⟨t, ht, htc⟩ := C.chart (Ω.ι ≫ q) c fun z => z.2.2
    obtain ⟨w, hw⟩ := to_open (Ω.ι ≫ π) (W i) fun z => z.2.1
    have key := G Ω.ι t ht c htc i (e i)
    have h1 := H1 i (pullback.fst d Ω.ι) (pullback.snd d Ω.ι ≫ w)
      (by rw [Category.assoc, hw, pullback.condition_assoc])
    rw [h1, h1, hxe, map_one, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← map_mul,
      ← map_one (pullback.snd d Ω.ι).appTop.hom] at key
    have h2 := (pullback.snd d Ω.ι).app_injective ⊤ key
    exact ⟨i, _, Function.update_self _ _ _, hi,
      C.unit ht _ (IsUnit.of_mul_eq_one _ h2) ⟨p, hi, hc⟩⟩
  have hα : ∀ (i : ι) (b : ∀ i, κ i), b i = e i → ∀ {Ω O : Scheme.{u}} (h : Ω ⟶ O) (m : Ω ⟶ X')
      [IsOpenImmersion m] (v : O ⟶ (V i).toScheme) (q₀ : O ⟶ T),
      h ≫ v ≫ (V i).ι = m ≫ π ≫ f → h ≫ q₀ = m ≫ q → (∀ z, q₀ z ∈ C.D b) → IsImmersion h := by
    intro i b hb Ω O h m _ v q₀ hv hq hD
    obtain ⟨t, ht, htb⟩ := C.chart q₀ b hD
    have key := G m _ (hq ▸ C.pull h ht) b (by rw [htb, map_one]) i
    rw [hb] at key
    have hu : IsUnit ((pullback.fst d m).appTop (y i (e i))) :=
      IsUnit.of_mul_eq_one_right _ ((key (o i)).trans (by rw [hyo, map_one]))
    obtain ⟨w, hw⟩ := to_open (pullback.fst d m ≫ d ≫ π) (W i) fun z => by
      have : z ∈ pullback.fst d m ⁻¹ᵁ U.basicOpen (y i (e i)) := by
        rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ hu]
        trivial
      exact H2 i this
    have h1 := H1 i _ w hw
    have := hc i
    let r := AffineSpace.homOfVector v fun a => t (Function.update b i a)
    obtain ⟨s, hs, hds⟩ := lift_dom (pullback.snd d m) (AffineSpace.homOfVector (φ i) (x i))
      (h ≫ r) w (by
        apply AffineSpace.hom_ext
        · rw [← cancel_mono (V i).ι]
          simp only [r, Category.assoc, AffineSpace.homOfVector_over]
          rw [hφ, hv, ← pullback.condition_assoc, reassoc_of% hw]
        · intro a
          have := key a
          rw [h1, h1, hxe, map_one, mul_one] at this
          simp only [r, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            AffineSpace.homOfVector_appTop_coord]
          exact this.symm)
    have hs1 : s ≫ φ i = h ≫ v := by
      simpa [r] using hs =≫ (𝔸(κ i; (V i).toScheme) ↘ (V i).toScheme)
    have hs2 : s ≫ (W i).ι = m ≫ π := ext_dom (pullback.snd d m) f
      (by rw [Category.assoc, ← hφ, reassoc_of% hs1, hv, Category.assoc])
      (by rw [reassoc_of% hds, hw, pullback.condition_assoc])
    have i1 : IsImmersion (m ≫ pair π q) := inferInstance
    rw [comp_pair, ← hs2, pair_post, ← pair_post _ _ (AffineSpace.homOfVector (φ i) (x i)), hs,
      ← hq, ← comp_pair] at i1
    exact IsImmersion.of_comp h (pair r q₀)
  let O : (Σ i, {b : ∀ i, κ i // b i = e i}) →
      (pullback (terminal.from S) (terminal.from T)).Opens := fun j =>
    pullback.fst (terminal.from S) (terminal.from T) ⁻¹ᵁ V j.1 ⊓
      pullback.snd (terminal.from S) (terminal.from T) ⁻¹ᵁ C.D j.2.1
  refine IsZariskiLocalAtTarget.of_range_subset_iSup (P := @IsImmersion) O ?_ fun j => ?_
  · rintro _ ⟨p, rfl⟩
    obtain ⟨i, b, hb, h1, h2⟩ := hβ p
    refine Opens.mem_iSup.2 ⟨⟨i, b, hb⟩, ?_, ?_⟩
    · change (pair (π ≫ f) q ≫ pullback.fst (terminal.from S) (terminal.from T)) p ∈ V i
      rw [pair_fst]
      change ((W i).ι ≫ f) ⟨π p, h1⟩ ∈ V i
      rw [← hφ]
      exact (φ i ⟨π p, h1⟩).2
    · change (pair (π ≫ f) q ≫ pullback.snd (terminal.from S) (terminal.from T)) p ∈ C.D b
      rwa [pair_snd]
  · obtain ⟨v, hv⟩ := to_open ((O j).ι ≫ pullback.fst _ _) (V j.1) fun z => z.2.1
    exact hα j.1 j.2.1 j.2.2 _ (Scheme.Opens.ι _) v ((O j).ι ≫ pullback.snd _ _)
      (by rw [hv, morphismRestrict_ι_assoc, pair_fst])
      (by rw [morphismRestrict_ι_assoc, pair_snd]) fun z => z.2.2

end FlatteningTheory.Chow
