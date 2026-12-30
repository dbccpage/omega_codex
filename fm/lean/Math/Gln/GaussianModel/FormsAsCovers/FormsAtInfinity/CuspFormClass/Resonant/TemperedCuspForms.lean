import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.Main

namespace FormsAsCovers.Infinity.True

open NumberField RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Spectrum GaussianFoundations.Ideles
open Capelli (Weights IsOrbit NonResonant)
open Newton (heightOn)
open Tail (Coefficient shiftW rightDer)
open scoped Classical

variable {n q : ℕ} {κ E : Type} [Field E] [NumberField E] (ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedEmbedding.mixedSpace E))

def IsTempered (φ : GA n E → ℂ) : Prop := ∃ u < (2⁻¹ : ℝ), ∀ x, compArch x = 1 →
  ∃ f, IsOrbit ι φ x f ∧ ∀ a r : ℕ, ∃ π, ResonantSeries.Serves π u (fun g => (heightOn ι x g)⁻¹ ^ a) f r

def IsAllowed (μ : Bool → Fin n → ℂ) (φ : GA n E → ℂ) : Prop := (∀ e k, NonResonant (μ e) k) ∨ IsTempered ι φ

variable {ι} {μ : Bool → Fin n → ℂ} {φ : GA n E → ℂ} {f f' : Weights n} {x : GA n E}

instance : CoeTail (∀ e k, NonResonant (μ e) k) (IsAllowed ι μ φ) := ⟨.inl⟩

namespace ResonantSeries

theorem shiftW_smul (γ) (c : ℂ) (f : Weights n) : shiftW γ (c • f) = c • shiftW γ f := Weights.ext fun g h => by
  simp only [shiftW, Weights.smul_apply]; rw [Weights.of_apply h, Weights.of_apply h]

theorem rightDer_smul (e a b) (c : ℂ) (f : Weights n) : rightDer e a b (c • f) = c • rightDer e a b f := Weights.ext fun g h =>
  (Weights.of_apply h).trans ((Newton.wirtinger_const_smul (f.diff h) c e _).trans (congrArg (c * ·) (show rightDer e a b f g = _ from Weights.of_apply h).symm))

theorem coefficient_smul {t} {f : κ → Weights n} (h : Coefficient t q f) (c : ℂ) : Coefficient t q fun i => c • f i := by
  induction h with
  | base b => exact .base ((b.clm (.lsmul ℝ ℂ c)).congr fun _ _ _ => by rw [shiftW_smul]; rfl)
  | der e ne _ h => simpa only [rightDer_smul] using h.der e ne
  | add _ _ a b => simp only [Pi.add_apply, smul_add]; exact a.add b

theorem orbit_unique (a : IsOrbit ι φ x f) (b : IsOrbit ι φ x f') : f = f' :=
  Weights.ext fun g h => (a (.mkOfDetNeZero (.of g) h)).trans (b _).symm

end ResonantSeries

theorem IsAllowed.smul (h : IsAllowed ι μ φ) (c : ℂ) : IsAllowed ι μ (c • φ) := h.imp_right <| .imp fun _ => .imp_right fun h x fin =>
  let ⟨f, o, h⟩ := h x fin
  ⟨c • f, fun g => congrArg (c • ·) (o g), fun a r => by obtain ⟨π, h⟩ := h a r; exact ⟨π, @ResonantSeries.Serves.smul _ _ _ π _ _ @h c⟩⟩

theorem isTempered_of {t} (two : 2 ≤ n) (m : t ∈ Set.Ico (0 : ℝ) 2⁻¹)
    (h : ∀ x, compArch x = 1 → ∃ f, IsOrbit ι φ x f ∧ ∀ a : ℕ, ∃ q, Tail.Tempered t q (fun g => (heightOn ι x g)⁻¹ ^ a) f) : IsTempered ι φ := by
  obtain ⟨⟨k, rfl⟩, u, l, half⟩ := And.intro (Nat.exists_eq_add_of_le' two) (exists_between m.2)
  exact ⟨u, half, fun x fin => (h x fin).imp fun _ => .imp_right fun h a r => ResonantSeries.exists_serves m.1 l half (h a).choose_spec r⟩

theorem IsTempered.mild [NeZero n] [IsTotallyComplex E] (h : IsTempered ι φ) (e : ∀ w g i k, (ι g i k).2 w = g i k) (j : GaussianInt →+* 𝓞 E)
    (c : ∀ w z, (mixedEmbedding E (j z)).2 w = z) {N} (z : N ≠ 0) (decays : ∀ D ∈ Capelli.envelope n, ∃ ψ, Capelli.Takes ι D φ ψ ∧ Grand.Cusp.Decays ψ)
    (fin : compArch x = 1) (o : IsOrbit ι φ x f) : ResonantSeries.Mild (Polar.congruence n N) f := h.imp fun _ => .imp_right fun h a r => by
  obtain ⟨⟨f, o', h⟩, d, mod⟩ := And.intro (h x fin) (Newton.isModerate_height e (n * a))
  obtain rfl := ResonantSeries.orbit_unique o o'
  exact ⟨d, _, _, mod x, fun g => pow_pos (inv_pos.2 (one_pos.trans_le (Newton.one_le_heightOn ι x g))) _, Newton.boundedBy_height decays o _,
    Thom.reduces_height e j c z fin a, (h _ r).choose_spec⟩

end FormsAsCovers.Infinity.True
