import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.CompactConjugateIntegral
open CategoryTheory ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh

variable {K R : Type} [Field K] [NumberField K] [CommRing R] {M : ℕ}

def cj (J : Subgroup (GA K M)) (c : GA K M) : Subgroup (GA K M) := J.map (MulAut.conj c⁻¹).toMonoidHom

theorem mem_conjugateSubgroup_iff₆ {J : Subgroup (GA K M)} {c g : GA K M} : g ∈ cj J c ↔ c * g * c⁻¹ ∈ J := by
  simp only [cj, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  constructor
  · rintro ⟨j, hj, rfl⟩; simpa [mul_assoc] using hj
  · intro h; exact ⟨_, h, by simp [mul_assoc]⟩

def ej (J : Subgroup (GA K M)) (c : GA K M) : cj J c →* J where
  toFun g := ⟨c * g * c⁻¹, mem_conjugateSubgroup_iff₆.1 g.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_assoc])

theorem shift_mem (T : Set (Pl K)) {J1 J2 : Subgroup (GA K M)} {V : Type} [AddCommGroup V] [Module R V]
    (ρ1 : Representation R J1 V) (ρ2 : Representation R J2 V) (c : GA K M) (hc : part T c = c)
    (e : J2 → J1) (he : ∀ g, (e g : GA K M) = c * g * c⁻¹) (hs : ∀ j : J1, ∃ g : J2, e g = j)
    (hρ : ∀ g v, ρ2 g v = ρ1 (e g) v) (f : GA K M → V)
    (hf : f ∈ indSub {b : GA K M × J1 × R | part T b.1 = b.2.1 ∧ b.2.2 = 1} (Rep.of ρ1)) :
    (fun x => f (x * c⁻¹)) ∈ indSub {b : GA K M × J2 × R | part T b.1 = b.2.1 ∧ b.2.2 = 1} (Rep.of ρ2) := by
  obtain ⟨h1, h2, C, hC, h3⟩ := hf
  refine ⟨?_, ?_, (· * c) '' C, hC.image (continuous_mul_const c), fun g hg => h3 _ fun b hb hmem => ?_⟩
  · rintro ⟨b1, b2, r⟩ ⟨hb1, hr⟩ g
    simp only at hb1 hr
    subst hr
    have := h1 (c * b1 * c⁻¹, e b2, 1) ⟨by simp only; rw [map_mul, map_mul, map_inv, hc, hb1, he], rfl⟩ (g * c⁻¹)
    rw [show g * c⁻¹ * (c * b1 * c⁻¹) = g * b1 * c⁻¹ by group, one_smul] at this
    rw [one_smul]
    show ρ2 b2 (f (g * b1 * c⁻¹)) = f (g * c⁻¹)
    rw [hρ]
    exact this
  · filter_upwards [h2] with x hx g
    show f (x * g * c⁻¹) = f (g * c⁻¹)
    rw [mul_assoc]
    exact hx _
  · obtain ⟨g2, hg2⟩ := hs b.2.1
    refine hg (c⁻¹ * b.1 * c, g2, 1) ⟨?_, rfl⟩ ⟨g * c⁻¹ * b.1, hmem, by simp only; group⟩
    simp only
    have : (g2 : GA K M) = c⁻¹ * (e g2 : GA K M) * c := by rw [he]; group
    rw [this, hg2, map_mul, map_mul, map_inv, hc, hb.1]

theorem compactInduction_iso_conj (T : Set (Pl K)) (J : Subgroup (GA K M)) (c : GA K M) (hc : part T c = c) (W : Rep.{0} R J) :
    Nonempty ((compactInductionFunctor R T J).obj W ≅ (compactInductionFunctor R T (cj J c)).obj (Rep.of (W.ρ.comp (ej J c)))) := by
  set e := ej J c with he_def
  have he : ∀ g, (e g : GA K M) = c * g * c⁻¹ := fun g => rfl
  have hs : ∀ j : J, ∃ g : cj J c, e g = j := fun j =>
    ⟨⟨c⁻¹ * j * c, mem_conjugateSubgroup_iff₆.2 (by simpa [mul_assoc] using j.2)⟩, Subtype.ext (by simp [he, mul_assoc])⟩
  let e2 : J → cj J c := fun j => ⟨c⁻¹ * j * c, mem_conjugateSubgroup_iff₆.2 (by simpa [mul_assoc] using j.2)⟩
  have he2 : ∀ j, (e2 j : GA K M) = c⁻¹ * j * c⁻¹⁻¹ := fun j => by simp [e2]
  have hs2 : ∀ g : cj J c, ∃ j : J, e2 j = g := fun g => ⟨e g, Subtype.ext (by simp [e2, he, mul_assoc])⟩
  have hρ2 : ∀ j v, W.ρ j v = (W.ρ.comp e) (e2 j) v := fun j v => by
    simp only [MonoidHom.comp_apply]
    congr 2
    exact Subtype.ext (by simp [e2, he, mul_assoc])
  have hc' : part T c⁻¹ = c⁻¹ := by rw [map_inv, hc]
  let Φ : (compactInductionFunctor R T J).obj W → (compactInductionFunctor R T (cj J c)).obj (Rep.of (W.ρ.comp e)) := fun f =>
    ⟨fun x => f.1 (x * c⁻¹), shift_mem T W.ρ (W.ρ.comp e) c hc e he hs (fun _ _ => rfl) f.1 f.2⟩
  let Ψ : (compactInductionFunctor R T (cj J c)).obj (Rep.of (W.ρ.comp e)) → (compactInductionFunctor R T J).obj W := fun f =>
    ⟨fun x => f.1 (x * c), by
      simpa using shift_mem T (W.ρ.comp e) W.ρ c⁻¹ hc' e2 he2 hs2 hρ2 f.1 f.2⟩
  have lΦ : ∃ L : (compactInductionFunctor R T J).obj W →ₗ[R] (compactInductionFunctor R T (cj J c)).obj (Rep.of (W.ρ.comp e)), ⇑L = Φ ∧
      ∀ g v, L (((compactInductionFunctor R T J).obj W).ρ g v) = ((compactInductionFunctor R T (cj J c)).obj (Rep.of (W.ρ.comp e))).ρ g (L v) :=
    ⟨{ toFun := Φ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, rfl, fun g v =>
      Subtype.ext (funext fun x => congrArg v.1 (mul_assoc _ _ _).symm)⟩
  have lΨ : ∃ L : (compactInductionFunctor R T (cj J c)).obj (Rep.of (W.ρ.comp e)) →ₗ[R] (compactInductionFunctor R T J).obj W, ⇑L = Ψ ∧
      ∀ g v, L (((compactInductionFunctor R T (cj J c)).obj (Rep.of (W.ρ.comp e))).ρ g v) = ((compactInductionFunctor R T J).obj W).ρ g (L v) :=
    ⟨{ toFun := Ψ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, rfl, fun g v =>
      Subtype.ext (funext fun x => congrArg v.1 (mul_assoc _ _ _).symm)⟩
  obtain ⟨L1, e1, q1⟩ := lΦ
  obtain ⟨L2, e2', q2⟩ := lΨ
  have a1 : ⇑(lin _ _ Φ).hom = Φ := by rw [← e1]; exact lin_apply L1 q1
  have a2 : ⇑(lin _ _ Ψ).hom = Ψ := by rw [← e2']; exact lin_apply L2 q2
  refine ⟨{ hom := lin _ _ Φ, inv := lin _ _ Ψ, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · apply Rep.hom_ext
    refine DFunLike.ext _ _ fun f => ?_
    simp [a1, a2]
    exact Subtype.ext (funext fun x => by simp [Φ, Ψ])
  · apply Rep.hom_ext
    refine DFunLike.ext _ _ fun f => ?_
    simp [a1, a2]
    exact Subtype.ext (funext fun x => by simp [Φ, Ψ])


end ArtinAllFieldsProofs.CompactConjugateIntegral
