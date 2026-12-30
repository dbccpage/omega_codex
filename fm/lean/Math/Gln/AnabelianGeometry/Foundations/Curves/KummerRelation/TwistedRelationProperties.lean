import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.TwistedRelation

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_pow_eq_subfield_iff {K L : Type} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L)
    (n : ℕ) (x : E) : (∃ c : E, c ^ n = x) ↔ (∃ c ∈ E, c ^ n = (x : L)) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, c.2, by rw [← SubmonoidClass.coe_pow, hc]⟩
  · rintro ⟨c, hcm, hc⟩
    exact ⟨⟨c, hcm⟩, Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hc)⟩

theorem twistedKummerRelation_properties (l : ℕ) {ka₁ ka₂ K₁ K₂ : Type} [Field ka₁] [Finite ka₁] [Field ka₂]
    [Finite ka₂] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l)
    (hH : ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al) (hK : ConjKummerRelationProps al z z') (H : Subgroup (Gal ka₂ K₂ l))
    (hHo : IsOpenSub H) (a u : ℕ) (hu : ¬ (l : ℤ) ∣ u) {k k' : Type} [Field k] [Field k']
    [Algebra k (FixedFieldInfDelta H)] [Algebra k' (FixedFieldInfDelta (partner al H))]
    (β : HPlace k (FixedFieldInfDelta H) ≃ HPlace k' (FixedFieldInfDelta (partner al H)))
    (hdiv : ∀ f f' (D : HDiv k (FixedFieldInfDelta H)) (D' : HDiv k' (FixedFieldInfDelta (partner al H))),
      PowerKummerRelation al z z' H a u f f' → IsDivOf k (FixedFieldInfDelta H) f D → IsDivOf k' (FixedFieldInfDelta (partner al H)) f' D' →
        ∃ N : HDiv k' (FixedFieldInfDelta (partner al H)), D' = divisorEquivOfPlaceEquiv β D + ((l ^ a : ℕ) : ℤ) • N) :
    IsKummerRelation (l ^ a) β (PowerKummerRelation al z z' H a u) := by
  obtain ⟨hl, hl₁, hl₂, -, -, -, hAct⟩ := hH
  obtain ⟨hz, hz', hKS⟩ := hK
  have hpe : partner al (H ⊓ Delta ka₂ K₂ l) = partner al H ⊓ Delta ka₁ K₁ l :=
    partner_inf_delta al (fun g => hAct g 0 (Nat.zero_le _)) H
  obtain ⟨htf, htb, hmulK, hpowK, -, -⟩ := hKS (H ⊓ Delta ka₂ K₂ l) ⟨H, hHo, rfl⟩ a
  have hmemP : ∀ x : FixedFieldInfDelta (partner al H),
      (x : M ka₁ K₁ l) ∈ Fix (partner al (H ⊓ Delta ka₂ K₂ l)) := fun x => by
    rw [hpe]; exact x.2
  have hmemP' : ∀ x : M ka₁ K₁ l, x ∈ Fix (partner al (H ⊓ Delta ka₂ K₂ l)) →
      x ∈ FixedFieldInfDelta (partner al H) := fun x hx => by
    rw [hpe] at hx; exact hx
  have hS : ∀ g ∈ H ⊓ Delta ka₂ K₂ l, g ∈ Delta ka₂ K₂ l := fun g hg => hg.2
  have hS' : ∀ g ∈ H ⊓ Delta ka₂ K₂ l, al g ∈ Delta ka₁ K₁ l := by
    intro g hg
    have : al g ∈ partner al (H ⊓ Delta ka₂ K₂ l) := ⟨g, hg, rfl⟩
    rw [hpe] at this
    exact this.2
  obtain ⟨hu0, hcop⟩ := ne_zero_and_coprime_pow_of_not_dvd l u a hl hu
  obtain ⟨w, kk, hwu⟩ := exists_mul_eq_one_add_mul_of_coprime (l ^ a) u (pow_pos hl.pos a) hu0 hcop
  have hne : ∀ f f', PowerKummerRelation al z z' H a u f f' → f ≠ 0 ∧ f' ≠ 0 := by
    intro f f' h
    obtain ⟨h1, h2, -⟩ := h
    exact ⟨fun e => by simp [e] at h1, fun e => by simp [e, zero_pow hu0] at h2⟩
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdiv⟩
  · intro f hf
    have hf0 : (f : M ka₂ K₂ l) ≠ 0 := fun e =>
      hf (Subtype.ext (e.trans (ZeroMemClass.coe_zero _).symm))
    obtain ⟨f'', hf''m, hR⟩ := htf f f.2 hf0
    have hf''0 : f'' ≠ 0 := hR.2.1
    refine ⟨(⟨f'', hmemP' _ hf''m⟩ : FixedFieldInfDelta (partner al H)) ^ w, ?_⟩
    show PrimePowerKummerRelation al z z' (H ⊓ Delta ka₂ K₂ l) a (f : M ka₂ K₂ l)
      ((((⟨f'', hmemP' _ hf''m⟩ : FixedFieldInfDelta (partner al H)) ^ w) ^ u :
        FixedFieldInfDelta (partner al H)) : M ka₁ K₁ l)
    have e : ((((⟨f'', hmemP' _ hf''m⟩ : FixedFieldInfDelta (partner al H)) ^ w) ^ u :
        FixedFieldInfDelta (partner al H)) : M ka₁ K₁ l) = f'' * (f'' ^ kk) ^ (l ^ a) := by
      rw [← pow_mul, SubmonoidClass.coe_pow]
      show f'' ^ (w * u) = _
      rw [hwu, pow_add, pow_one, ← pow_mul, mul_comm (l ^ a) kk]
    rw [e]
    have h1 := kummerRel_one_pow al z z' hz hz' hl hl₁ hl₂ (H ⊓ Delta ka₂ K₂ l) hS hS' a
      (f'' ^ kk) (pow_mem hf''m kk) (pow_ne_zero _ hf''0)
    have h2 := hmulK _ f.2 1 (one_mem _) _ hf''m _ (pow_mem (pow_mem hf''m kk) _) hR h1
    rwa [mul_one] at h2
  · intro f' hf'
    have hF0 : ((f' ^ u : FixedFieldInfDelta (partner al H)) : M ka₁ K₁ l) ≠ 0 := by
      rw [SubmonoidClass.coe_pow]
      exact pow_ne_zero _ (fun e => hf' (Subtype.ext (e.trans (ZeroMemClass.coe_zero _).symm)))
    obtain ⟨f, hfm, hR⟩ := htb _ (hmemP _) hF0
    exact ⟨⟨f, hfm⟩, hR⟩
  · intro f f' g g' h1 h2
    have h3 := hmulK _ f.2 _ g.2 _ (hmemP _) _ (hmemP _) h1 h2
    unfold PowerKummerRelation at *
    rw [mul_pow]
    exact h3
  · intro f f' h
    have h2 := kummerRelation_inv al z z' hz hz' hl _ a _ _ h
    unfold PowerKummerRelation
    rw [inv_pow]
    simpa using h2
  · intro f f' c hc h
    have hc0 : (c : M ka₂ K₂ l) ≠ 0 := fun e =>
      hc (Subtype.ext (e.trans (ZeroMemClass.coe_zero _).symm))
    have h1 := kummerRelation_pow_one al z z' hz hz' hl hl₁ hl₂ (H ⊓ Delta ka₂ K₂ l) hS hS' a
      (c : M ka₂ K₂ l) c.2 hc0
    have h2 := hmulK _ f.2 _ (pow_mem c.2 _) _ (hmemP _) 1 (one_mem _) h h1
    unfold PowerKummerRelation
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    rwa [mul_one] at h2
  · intro f f' c' hc' h
    have hc0 : ((c' ^ u : FixedFieldInfDelta (partner al H)) : M ka₁ K₁ l) ≠ 0 := by
      rw [SubmonoidClass.coe_pow]
      exact pow_ne_zero _ (fun e => hc' (Subtype.ext (e.trans (ZeroMemClass.coe_zero _).symm)))
    have h1 := kummerRel_one_pow al z z' hz hz' hl hl₁ hl₂ (H ⊓ Delta ka₂ K₂ l) hS hS' a
      _ (hmemP (c' ^ u)) hc0
    have h2 := hmulK _ f.2 1 (one_mem _) _ (hmemP (f' ^ u)) _ (pow_mem (hmemP _) _) h h1
    unfold PowerKummerRelation
    have e : (f' * c' ^ (l ^ a)) ^ u = f' ^ u * (c' ^ u) ^ (l ^ a) := by ring
    rw [e, MulMemClass.coe_mul, SubmonoidClass.coe_pow (c' ^ u)]
    rwa [mul_one] at h2
  · intro f f' h
    have h0' : f' ≠ 0 := (hne f f' h).2
    have hK4 := hpowK f f.2 _ (hmemP (f' ^ u)) h
    rw [exists_pow_eq_subfield_iff, ← exists_pow_eq_pow_coprime_iff (l ^ a) u w kk hwu f' h0', exists_pow_eq_subfield_iff]
    rw [hpe] at hK4
    exact hK4

end G
end PadicSections

end
