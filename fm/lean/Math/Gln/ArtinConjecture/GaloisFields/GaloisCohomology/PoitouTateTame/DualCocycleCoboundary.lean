import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.PoitouTateTame.FrobeniusOrthogonality
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinSoluble ArtinSoluble.PoitouTate₃
namespace ArtinGaloisProofs.TamePoitouTateOrthogonality


section loc
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {F : Fld} {X : Type} [AddCommGroup X] {a : GQ → X →+ X}
  {ι : Type} {Q : ArtinGalois.Newton.FrobeniusTameData ι}

theorem vanish_loc [Finite X] (hF : FiniteDimensional ℚ F) (hX : ∀ x : X, p ^ m • x = 0) (ha1 : ∀ x, a 1 x = x)
    (hmul : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, a (g * h) x = a g (a h x))
    (hac : ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) a) (hQ : Q.Ok p m F) (i : ι)
    (h' : GQ → (X →+ ZMod (p ^ m))) (hh : ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) a) (Gal F) h')
    (h1 : h' (Q.φ i) = 0) (h2 : h' (Q.τ i) = 0) : ∀ g ∈ (chosenPlace hQ i).D ⊓ Gal F, h' g = 0 := by
  obtain ⟨N, hNf, hN⟩ := exists_finite_field_of_smooth_cochain hh.1
  intro g hg
  have hφ : (Q.φ i)⁻¹ ∈ Gal F := (hQ.frob i).1
  have h1' : h' (Q.φ i)⁻¹ = 0 := z1_inv ha1 hh (by simpa using inv_mem hφ) h1
  have hgl : g ∈ loc F (Q.P i) := mem_loc_iff (P := chosenPlace hQ i) |>.2 hg
  obtain ⟨k, σ, u, hσ, -, hu, e⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul (P := Q.P i) (k := F) hF (hQ.max i).1 (hQ.frob i) N hNf g hgl
  rw [e, hN _ u hu, hh.2 σ hσ.2 _ (pow_mem hφ k), z1_pow ha1 hh hφ h1' k, map_zero, add_zero,
    dual_cocycle_eq_zero_on_inertia hX ha1 hac hQ i h' hh h2 σ hσ]

theorem perp_q [Finite X] (hF : FiniteDimensional ℚ F) (hp2 : p ≠ 2) (hX : ∀ x : X, p ^ m • x = 0)
    (ha1 : ∀ x, a 1 x = x) (hmul : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, a (g * h) x = a g (a h x))
    (hac : ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) a) (hQ : Q.Ok p m F) (i : ι) (E : AddSubgroup X)
    (hE : ∀ x ∈ E, ∀ g ∈ loc F (Q.P i), a g x = x) (inv : InvMap GQ)
    (l : LocalDuality (ratCyclotomicCharacter p) ((chosenPlace hQ i).D ⊓ Gal F) inv)
    (h' : GQ → (X →+ ZMod (p ^ m))) (hh : ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) a) (Gal F) h')
    (horth : ∀ w ∈ TameLocalCocycles (a := a) hQ i E, inv _ (cupOneOne (pair p m X) w h') = 0) :
    (∀ g ∈ Ine (Q.P i) ⊓ Gal F, h' g = 0) ∧ ∀ e ∈ E, h' (Q.φ i) e = 0 := by
  have hyD := hh.mono (inf_le_right : (chosenPlace hQ i).D ⊓ Gal F ≤ Gal F)
  have hτ0 : h' (Q.τ i) = 0 := (count_q hF hX ha1 hmul hac hQ i inv l).1 h' hyD
    (fun w hw hwτ => horth w ⟨hw, by rw [hwτ]; exact E.zero_mem⟩)
  have hun := dual_cocycle_eq_zero_on_inertia hX ha1 hac hQ i h' hh hτ0
  exact ⟨hun, perp_phi hF hX ha1 hmul hac hQ i E hE inv l h' hh hun horth⟩

theorem bd_of_hyp [Finite X] (hF : FiniteDimensional ℚ F) (β : ℕ) (hX : ∀ x : X, p ^ m • x = 0)
    (ha1 : ∀ x, a 1 x = x) (hmul : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, a (g * h) x = a g (a h x))
    (hac : ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) a) (hQ : Q.Ok p m F) (E : ι → AddSubgroup X)
    (hY : ∀ y, ArtinGalois.Newton.Z1d p m (Gal F) (fun g => a g) y → ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) y →
      (∀ i, ∀ x ∈ E i, y (Q.φ i) x = 0) → ArtinGalois.Newton.B1d p m β (Gal F) (fun g => a g) y)
    (h' : GQ → (X →+ ZMod (p ^ m))) (hh : ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) a) (Gal F) h')
    (hout : ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → (p : CharactersWithLocalConditions.Zb) ∉ P → (∀ i, ¬ Same F (Q.P i) P) →
      ∀ g ∈ Ine P ⊓ Gal F, h' g = 0)
    (hun : ∀ i, ∀ g ∈ Ine (Q.P i) ⊓ Gal F, h' g = 0) (hφ : ∀ i, ∀ e ∈ E i, h' (Q.φ i) e = 0) :
    OneCoboundary (twistedDualAction p m (Gal F) a) (Gal F) (β • h') := by
  have hout' : ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → (p : CharactersWithLocalConditions.Zb) ∉ P → ∀ x ∈ Ine P ⊓ Gal F, h' x = 0 := by
    intro P hP hp x hx
    by_cases hS : ∃ i, Same F (Q.P i) P
    · obtain ⟨i, g, hg, rfl⟩ := hS
      have ht : g⁻¹ * x * g ∈ Ine (Q.P i) ⊓ Gal F := by
        refine ⟨?_, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hg) hx.2) hg⟩
        have h0 : x ∈ (g • chosenPlace hQ i).I := hx.1
        exact (QPlace.mem_I_smul).1 h0
      have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
      rw [e, hh.2 _ ((Gal F).mul_mem hg ht.2) _ ((Gal F).inv_mem hg), hh.2 _ hg _ ht.2, hun i _ ht, map_zero, add_zero,
        twistedDualAction_mul hmul hg ht.2, twistedDualAction_eq_self_on_inertia hac ha1 _ (hQ.max i).1 (hQ.max i).2 ht, ← hh.2 _ hg _ ((Gal F).inv_mem hg),
        mul_inv_cancel, z1_one ha1 hh]
    · exact hout P hP hp (fun i h => hS ⟨i, h⟩) x hx
  have hc : ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) h' := by
    refine unramifiedCochain_of_cocycle hF _ (fun g hg P => ?_) (twistedDualAction p m (Gal F) a) h' hh.1 hh.2 fun P hP hp x hx => hout' P hP hp x hx
    have key : ∀ (g : GQ) (P : Ideal CharactersWithLocalConditions.Zb), (p : CharactersWithLocalConditions.Zb) ∈ P → (p : CharactersWithLocalConditions.Zb) ∈ g • P := fun g P h => by
      show (p : CharactersWithLocalConditions.Zb) ∈ Ideal.map (MulSemiringAction.toRingHom GQ CharactersWithLocalConditions.Zb g) P
      simpa using Ideal.mem_map_of_mem (MulSemiringAction.toRingHom GQ CharactersWithLocalConditions.Zb g) h
    refine ⟨fun h => ?_, key g P⟩
    have := key g⁻¹ _ h
    rwa [inv_smul_smul] at this
  have hz : ArtinGalois.Newton.Z1d p m (Gal F) (fun g => a g) h' := fun g hg k hk x => by
    rw [hh.2 g hg k hk]
    simp [twistedDualAction, ext1_of_mem (inv_mem hg)]
  obtain ⟨f, hf⟩ := hY h' hz hc hφ
  refine ⟨f, fun g hg => ?_⟩
  ext x
  have := hf g hg x
  simp only [Pi.smul_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul] at this ⊢
  rw [this]
  simp [twistedDualAction, ext1_of_mem (inv_mem hg)]
end loc

end ArtinGaloisProofs.TamePoitouTateOrthogonality
