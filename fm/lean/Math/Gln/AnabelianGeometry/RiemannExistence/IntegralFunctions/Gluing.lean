import Gln.AnabelianGeometry.RiemannExistence.LocalRiemannExistence

noncomputable section

namespace NonPolarizableAndCovers

theorem exists_ne_zero_of_span_eq_top {R : Type} [CommRing R] (s : Finset R)
    (hs : Ideal.span (s : Set R) = ⊤) (χ : R →+* ℂ) : ∃ g ∈ s, χ g ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hle : Ideal.span (s : Set R) ≤ RingHom.ker χ :=
    Ideal.span_le.2 (fun g hg => by
      rw [SetLike.mem_coe, RingHom.mem_ker]; exact hcon g (Finset.mem_coe.1 hg))
  rw [hs] at hle
  have h1 : (1 : R) ∈ RingHom.ker χ := hle Submodule.mem_top
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

theorem glue_a9 {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    {Y : Type} [TopologicalSpace Y] (p : C(Y, Pts A)) (hp : IsCoveringMap p) (hfin : ∀ x, Finite (p ⁻¹' {x}))
    (s : Finset A) (hs : Ideal.span (s : Set A) = ⊤) (hloc : ∀ g ∈ s, LocalRiemannExistence p g) :
    (toIntFun p).Etale ∧ (toIntFun p).Finite ∧ IsHomeomorph (ev p) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · exact RingHom.Etale.ofLocalizationSpan (toIntFun p) (s : Set A) hs
      (fun r => (hloc r.1 (Finset.mem_coe.1 r.2)).1)
  · exact RingHom.finite_ofLocalizationSpan (toIntFun p) (s : Set A) hs
      (fun r => (hloc r.1 (Finset.mem_coe.1 r.2)).2.1)
  ·
    have hE : ∀ (y : Y) (a : A), (ev p y).hom (toIntFun p a) = (p y).hom a := fun _ _ => rfl
    have hcont : Continuous (ev p) := by
      refine continuous_induced_rng.2 (continuous_pi fun b => ?_)
      exact (b.1 : C(Y, ℂ)).continuous
    have hinj : Function.Injective (ev p) := by
      intro y1 y2 h12
      obtain ⟨g, hg, hg1⟩ := exists_ne_zero_of_span_eq_top s hs ((p y1).hom : A →+* ℂ)
      have hg1' : (p y1).hom g ≠ 0 := hg1
      have hg2 : (p y2).hom g ≠ 0 := by rw [← hE, ← h12, hE]; exact hg1'
      have hF := (hloc g hg).2.2
      have := hF.injective (a₁ := ⟨y1, hg1'⟩) (a₂ := ⟨y2, hg2⟩) (Subtype.ext h12)
      exact congrArg Subtype.val this
    have hsurj : Function.Surjective (ev p) := by
      intro ψ
      obtain ⟨g, hg, hψ⟩ := exists_ne_zero_of_span_eq_top s hs
        (((ψ.hom : IntFun p →+* ℂ)).comp (toIntFun p))
      have hψ' : ψ.hom (toIntFun p g) ≠ 0 := hψ
      obtain ⟨y, hy⟩ := (hloc g hg).2.2.surjective ⟨ψ, hψ'⟩
      exact ⟨y.1, congrArg Subtype.val hy⟩
    have hopen : IsOpenMap (ev p) := by
      intro U hU
      refine isOpen_iff_forall_mem_open.2 ?_
      rintro _ ⟨y, hyU, rfl⟩
      obtain ⟨g, hg, hg1⟩ := exists_ne_zero_of_span_eq_top s hs ((p y).hom : A →+* ℂ)
      have hg1' : (p y).hom g ≠ 0 := hg1
      have hF := (hloc g hg).2.2
      have hO : IsOpen {φ : Pts (IntFun p) | φ.hom (toIntFun p g) ≠ 0} :=
        isOpen_ne_fun (Pts.continuous_eval _) continuous_const
      refine ⟨Subtype.val '' ((fun y : {y : Y // (p y).hom g ≠ 0} =>
          (⟨ev p y.1, y.2⟩ : {φ : Pts (IntFun p) // φ.hom (toIntFun p g) ≠ 0})) ''
          (Subtype.val ⁻¹' U)), ?_, ?_, ?_⟩
      · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z.1, hz, rfl⟩
      · exact hO.isOpenMap_subtype_val _ (hF.isOpenMap _ (hU.preimage continuous_subtype_val))
      · exact ⟨_, ⟨⟨y, hg1'⟩, hyU, rfl⟩, rfl⟩
    exact { continuous := hcont, isOpenMap := hopen, bijective := ⟨hinj, hsurj⟩ }

end NonPolarizableAndCovers

end
