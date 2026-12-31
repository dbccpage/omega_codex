import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part11

noncomputable section
namespace ProPGrothendieck
open IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)

theorem algEquiv_apply_mem_algebraicClosure (s : Ω ≃ₐ[L] Ω) (x : algebraicClosure K Ω) : s (x : Ω) ∈ algebraicClosure K Ω :=
  (map_mem_algebraicClosure_iff (s.restrictScalars K : Ω →ₐ[K] Ω)).2 x.2

def restrictToConstants : (Ω ≃ₐ[L] Ω) →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω) where
  toFun s :=
    { toFun := fun x => ⟨s x, algEquiv_apply_mem_algebraicClosure L s x⟩
      invFun := fun x => ⟨s.symm x, algEquiv_apply_mem_algebraicClosure L s.symm x⟩
      left_inv := fun _ => Subtype.ext (s.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (s.apply_symm_apply _)
      map_mul' := fun _ _ => Subtype.ext (map_mul s _ _)
      map_add' := fun _ _ => Subtype.ext (map_add s _ _)
      commutes' := fun c => Subtype.ext ((s.restrictScalars K).commutes c) }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem restrictToConstants_apply (s : Ω ≃ₐ[L] Ω) (x : algebraicClosure K Ω) : (restrictToConstants L s x : Ω) = s x := rfl

theorem exists_monoidHom_conj_on_geometric_quotient {G : Type} [Group G] (h : Ge L →* G) (h2 : Function.Surjective h)
    (h4 : (h.ker.map (Ge L).subtype).Normal) (s : Ω ≃ₐ[L] Ω) :
    ∃ c : G →* G, ∀ x y : Ge L, y.1 = s * x.1 * s⁻¹ → h y = c (h x) := by
  have := FinitelyGeneratedFields.geometricGroup_normal L
  let d : Ge L →* Ge L := (MulAut.conjNormal s : MulAut (Ge L))
  have hk : h.ker ≤ (h.comp d).ker := by
    intro x hx
    obtain ⟨y, hy, e⟩ := h4.conj_mem _ (Subgroup.mem_map_of_mem _ hx) s
    have : d x = y := Subtype.ext e.symm
    show h (d x) = 1
    rw [this]; exact hy
  let c : G →* G := h.liftOfRightInverse _ (Function.rightInverse_surjInv h2) ⟨_, hk⟩
  have e : ∀ x, c (h x) = h (d x) := fun x => h.liftOfRightInverse_comp_apply _ _ _ x
  exact ⟨c, fun x y hy => by rw [e]; exact congrArg h (Subtype.ext hy)⟩

theorem exists_mulAut_conj_on_geometric_quotient {G : Type} [Group G] (h : Ge L →* G) (h2 : Function.Surjective h)
    (h4 : (h.ker.map (Ge L).subtype).Normal) (s : Ω ≃ₐ[L] Ω) :
    ∃ c : MulAut G, ∀ x y : Ge L, y.1 = s * x.1 * s⁻¹ → h y = c (h x) := by
  have hn := FinitelyGeneratedFields.geometricGroup_normal L
  obtain ⟨c, hc⟩ := exists_monoidHom_conj_on_geometric_quotient L h h2 h4 s
  obtain ⟨c', hc'⟩ := exists_monoidHom_conj_on_geometric_quotient L h h2 h4 s⁻¹
  refine ⟨{ toFun := c, invFun := c', left_inv := fun d => ?_, right_inv := fun d => ?_, map_mul' := map_mul c }, hc⟩
  · obtain ⟨x, rfl⟩ := h2 d
    rw [← hc x ⟨_, hn.conj_mem _ x.2 s⟩ rfl]
    exact (hc' _ x (by simp [mul_assoc])).symm
  · obtain ⟨x, rfl⟩ := h2 d
    rw [← hc' x ⟨_, hn.conj_mem _ x.2 s⁻¹⟩ rfl]
    exact (hc _ x (by simp [mul_assoc])).symm

theorem exists_ringAut_restrict_of_mapsTo_range {A B : Type} [Field A] [Field B] (e : A →+* B) (s : B ≃+* B) (h1 : ∀ z, s (e z) ∈ Set.range e)
    (h2 : ∀ z, s.symm (e z) ∈ Set.range e) : ∃ τ : RingAut A, ∀ z, e (τ z) = s (e z) := by
  choose f hf using h1
  choose g hg using h2
  have i := e.injective
  exact ⟨⟨⟨f, g, fun z => i (by rw [hg, hf, s.symm_apply_apply]), fun z => i (by rw [hf, hg, s.apply_symm_apply])⟩,
    fun x y => i (by simp [hf]), fun x y => i (by simp [hf])⟩, hf⟩

theorem galoisActsOnTower_holds : GaloisActsOnTower := by
  intro K Ω _ _ _ _ _ _ _ L C _ G _ _ h T e h2 h4 hR s
  have hn := FinitelyGeneratedFields.geometricGroup_normal L
  have key : ∀ (s : Ω ≃ₐ[L] Ω) z, s (e z) ∈ Set.range e := fun s z => (hR.1 _).2 fun t ht => by
    obtain ⟨y, hy, ey⟩ := h4.conj_mem _ (Subgroup.mem_map_of_mem _ ht) s⁻¹
    have := (hR.1 _).1 ⟨z, rfl⟩ y hy
    have ey' : y.1 = s⁻¹ * t.1 * s⁻¹⁻¹ := ey
    rw [ey', inv_inv] at this
    have := congrArg s this
    rwa [← AlgEquiv.mul_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at this
  obtain ⟨τ, hτ⟩ := exists_ringAut_restrict_of_mapsTo_range e.toRingHom s.toRingEquiv (key s) (key s.symm)
  replace hτ : ∀ z, e (τ z) = s (e z) := hτ
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_on_geometric_quotient L h h2 h4 s
  have i : Function.Injective e := e.toRingHom.injective
  refine ⟨restrictToConstants L s, τ, κ, ⟨fun c => i ?_, fun d z => i ?_, by simp⟩, hτ, fun _ => rfl, hκ⟩
  · rw [hτ, e.commutes, e.commutes]; rfl
  · obtain ⟨x, rfl⟩ := h2 d
    rw [← hκ x ⟨_, hn.conj_mem _ x.2 s⟩ rfl, hτ, hR.2, hR.2, hτ]
    change _ = s (x.1 (s.symm (s _)))
    rw [s.symm_apply_apply]

end ProPGrothendieck
