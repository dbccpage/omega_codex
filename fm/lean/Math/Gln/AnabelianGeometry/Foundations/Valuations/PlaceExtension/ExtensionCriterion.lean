import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.FunctionalGraph

noncomputable section

namespace PadicSections.G.FunctionalGraphSubring

open Polynomial

variable {Ω L : Type} [Field Ω] [Field L]

theorem max_le {G : Subring (Ω × L)} (hmax : ∀ G' : Subring (Ω × L), G ≤ G' → Fn G' → G' ≤ G)
    (B : Subring Ω) (h : B →+* L) (hext : ∀ (a : Ω) (b : L), (a, b) ∈ G → ∃ ha : a ∈ B, h ⟨a, ha⟩ = b) :
    B ≤ dom G := by
  have hle : G ≤ graph B h := by
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := hext a b hab
    exact mem_graph.mpr ⟨⟨a, ha⟩, rfl, hb⟩
  have h2 := hmax _ hle (graph_fn B h)
  intro a ha
  exact mem_dom.mpr ⟨h ⟨a, ha⟩, h2 (mem_graph.mpr ⟨⟨a, ha⟩, rfl, rfl⟩)⟩

theorem ext_mem {G : Subring (Ω × L)} (hG : Fn G)
    (hmax : ∀ G' : Subring (Ω × L), G ≤ G' → Fn G' → G' ≤ G) (x : Ω) (y : L)
    (hy : ∀ P : (dom G)[X], aeval x P = 0 → eval₂ (val hG) y P = 0) : x ∈ dom G := by
  let φ : (dom G)[X] →+* Ω := (aeval (R := dom G) x).toRingHom
  let f := φ.rangeRestrict
  have hf : Function.Surjective f := RingHom.rangeRestrict_surjective φ
  let ψ : (dom G)[X] →+* L := eval₂RingHom (val hG) y
  have hk : RingHom.ker f ≤ RingHom.ker ψ := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have : φ P = 0 := congrArg Subtype.val hP
    exact hy P this
  let h : φ.range →+* L := f.liftOfSurjective hf ⟨ψ, hk⟩
  have hB := max_le hmax φ.range h (by
    intro a b hab
    let a' : dom G := ⟨a, mem_dom.mpr ⟨b, hab⟩⟩
    have hfa : (f (C a') : Ω) = a := by
      show φ (C a') = a
      simp [φ, a']
      rfl
    refine ⟨hfa ▸ (f (C a')).2, ?_⟩
    have e : (⟨a, hfa ▸ (f (C a')).2⟩ : φ.range) = f (C a') := Subtype.ext hfa.symm
    rw [e, RingHom.liftOfSurjective_comp_apply]
    show eval₂ (val hG) y (C a') = b
    rw [eval₂_C]
    exact val_eq hG a' hab)
  exact hB ⟨X, by simp [φ]⟩

end PadicSections.G.FunctionalGraphSubring
