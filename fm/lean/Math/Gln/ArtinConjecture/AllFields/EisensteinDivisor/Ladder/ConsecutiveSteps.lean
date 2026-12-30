import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Words
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Lift
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicWords.SymbolTracePairing
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicWords.InvariantForm
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open PowerSeries
variable {n : ℕ} {A Ω Γ : Type} [CommRing A] [Field Ω] [CharZero Ω] [Group Γ]

theorem ev_lowQuad_eq_zero {B k : Type} [CommRing B] [IsDomain B] [CommRing k] [IsDomain k]
    (ι : A →+* Ω) (hι : Function.Injective ι) (π : A →+* B) (ev : B →+* k) (x : ConeRepresentation n Γ A)
    {T : Γ → Ω⟦X⟧} (hT : IsTrace T) (h0 : ∀ g, constantCoeff (T g) = (x.push ι g).m.trace)
    {d : Ω} (hd : d ≠ 0) {s : Quad n Γ → A}
    (hs : ∀ q, d * ι (s q) = phi (x.push ι) (fun g h => coeff 1 (gram T g h)) q)
    (𝒟 : Fields B) (heff : ∀ q, Effaced 𝒟 (x.push π) q.members 2 (π (s q)))
    {ℓ : LowLetters n → Γ} {δ : B} (hℓ : Indep 𝒟 (x.push π) ℓ δ) (hδ : ev δ ≠ 0)
    (hr : LowReady ((x.push π).push ev) ℓ) : ev (π (s (lowQuad ℓ))) = 0 := by
  obtain rfl | hn := n.eq_zero_or_pos
  · have h : ∀ i k : Fin (0+1), Same i k := by decide
    have h1 : ∀ g h, e0 (x.push ι) g h = 0 := fun _ _ => by
      simp only [e0, onRel, Cone.cross, h, if_true, Finset.sum_const_zero, mul_zero]
    have h2 : s (lowQuad ℓ) = 0 := hι (by simpa [phi, h1, hd] using hs (lowQuad ℓ))
    simp [h2]
  have := RingHom.ker_isPrime ev
  obtain ⟨R, _, _, _, _⟩ : ∃ (R : Type) (_ : CommRing R) (_ : Algebra B R),
      IsLocalRing R ∧ IsLocalization.AtPrime R (RingHom.ker ev) :=
    ⟨Localization.AtPrime (RingHom.ker ev), inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hker : ∀ a, (IsLocalRing.residue R).comp (algebraMap B R) a = 0 ↔ ev a = 0 := fun a =>
    (IsLocalRing.residue_eq_zero_iff _).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff R (RingHom.ker ev) a)
  obtain ⟨𝒟', h1, h2⟩ := 𝒟.localise (RingHom.ker ev).primeCompl (fun h => h (zero_mem _)) R (x.push π)
  have push : ∀ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (y : ConeRepresentation n Γ A) (f : A →+* B) (g : B →+* C),
      y.push (g.comp f) = (y.push f).push g := fun _ _ _ => rfl
  have hr' := Low.lowReady_of_ker hker hr
  rw [push] at hr'
  rw [← push x] at h1 h2 hr'
  obtain ⟨ε, hε⟩ := gram_levi n
  have he := (Low.inv_trace (x.push ι) (e := fun g => coeff 1 (T g)) fun g h => congrArg _ (hT g h)).smul (d⁻¹ * (ε : ℤ))
  obtain ⟨b, hb, hloc, hΦ⟩ := Low.exists_form ⟨0, hn⟩ ι hι ((algebraMap B R).comp π) x he (s := s) (fun q => by
    rw [Low.phi_smul, ← inv_mul_cancel_left₀ hd (ι (s q)), hs]
    simp only [phi, fun g h => (hε _ T h0 g h).2, pairing]
    ring) 𝒟' (fun q => (h1 _ _ _ (heff q)).local) hr'.frame
  have := words_low 𝒟' _ (fun g => (Group.isUnit g).map _) (h2 _ ℓ δ hδ hℓ) hr' hb hloc
    (by rw [hΦ]; exact h1 _ _ _ (heff _))
  rw [hΦ] at this
  exact (hker _).1 this

theorem apply_highTuple_highTuple_eq_zero (hn : 0 < n) (ι : A →+* Ω) (hι : Function.Injective ι) (x : ConeRepresentation n Γ A)
    {T : Γ → Ω⟦X⟧} (hT : ∀ m, IsArc (x.push ι) T m) (h2 : ∃ r, LiftsBy (x.push ι) T 2 r) {m : ℕ} (hm : 2 ≤ m)
    {s : (Option (Full n) → Γ) → (Option (Full n) → Γ) → A}
    (hG : ∀ g h : Option (Full n) → Γ, X ^ (m + 2 * n) ∣ gram T g h)
    (hs : ∀ g h, ι (s g h) = coeff (m + 2 * n) (gram T g h))
    (𝒟 : Fields A) (heff : ∀ g h, Effaced 𝒟 x (Set.range g ∪ Set.range h) (m + 2 * n) (s g h))
    {ℓ : HighLetters n → Γ} {δ : A} (hℓ : Indep 𝒟 x ℓ δ) (hδ : δ ≠ 0) :
    s (highTuple ℓ false) (highTuple ℓ true) = 0 :=
  SymbolTracePairing.main hn ι hι x hT h2 hm hG hs 𝒟 heff hℓ hδ

end ArtinAllFields.EisensteinLadder
