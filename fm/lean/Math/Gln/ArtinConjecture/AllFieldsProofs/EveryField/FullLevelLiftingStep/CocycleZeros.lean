import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.MovingPlaceInertia
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.KernelFinite
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.LocalOrthogonality
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.ConjugationActionTrivial
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.ResidualTriviality
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

section Coc
variable {p : ℕ} {K : Subgroup (𝔾 p)} {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
  {ρ : Representation R K M} {h : K → M}

theorem oneCocycle_map_mul (hh : h ∈ Z1 ρ ⊤) (a b : K) : h (a * b) = h a + ρ a (h b) :=
  hh.2 a b (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem kills_inv (hh : h ∈ Z1 ρ ⊤) (a : K) : h a + ρ a (h a⁻¹) = 0 := by
  rw [← oneCocycle_map_mul hh, mul_inv_cancel]; exact Z1.map_one hh

theorem kills_anti (hh : h ∈ Z1 ρ ⊤) (H : Subgroup (𝔾 p)) : h ∈ Z1 ρ H :=
  ⟨hh.1.anti le_top, fun a b _ _ => oneCocycle_map_mul hh a b⟩

theorem kills_conj (hh : h ∈ Z1 ρ ⊤) (γ a : K) (ha : h a = 0) (hfix : ρ a (h γ⁻¹) = h γ⁻¹) :
    h (γ * a * γ⁻¹) = 0 := by
  rw [mul_assoc, oneCocycle_map_mul hh, oneCocycle_map_mul hh a, ha, zero_add, hfix]; exact kills_inv hh γ

theorem kills_conj_eq (hh : h ∈ Z1 ρ ⊤) (γ φ : K) :
    h (γ * φ * γ⁻¹) = ρ γ (h φ + ρ φ (h γ⁻¹) - h γ⁻¹) := by
  have e := eq_neg_of_add_eq_zero_left (kills_inv hh γ)
  rw [mul_assoc, oneCocycle_map_mul hh, oneCocycle_map_mul hh φ, e, map_sub, map_add]
  abel

end Coc

section Tors
variable (p : ℕ) [Fact p.Prime] (a : ℕ)

def kills_ι : ZMod p →+ ZMod (p ^ (a + 1)) :=
  ZMod.lift p ⟨zmultiplesHom _ ((p : ZMod (p ^ (a + 1))) ^ a), by
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← pow_succ']
    exact_mod_cast ZMod.natCast_self (p ^ (a + 1))⟩

variable {p a}

theorem kills_ι_natCast (j : ℕ) : kills_ι p a (j : ZMod p) = ((p ^ a * j : ℕ) : ZMod (p ^ (a + 1))) := by
  have := ZMod.lift_coe p ⟨zmultiplesHom (ZMod (p ^ (a + 1))) ((p : ZMod (p ^ (a + 1))) ^ a), by
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← pow_succ']
    exact_mod_cast ZMod.natCast_self (p ^ (a + 1))⟩ (j : ℤ)
  rw [Int.cast_natCast] at this
  rw [kills_ι, this]
  simp [zmultiplesHom_apply, mul_comm]

theorem kills_ι_injective : Function.Injective (kills_ι p a) := by
  rw [injective_iff_map_eq_zero]
  intro k hk
  rw [← ZMod.natCast_zmod_val k, kills_ι_natCast, ZMod.natCast_eq_zero_iff] at hk
  rw [← ZMod.natCast_zmod_val k, ZMod.natCast_eq_zero_iff]
  rw [pow_succ] at hk
  exact (Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out : p.Prime).pos a)).1 hk

theorem kills_ι_surj {z : ZMod (p ^ (a + 1))} (hz : (p : ZMod (p ^ (a + 1))) * z = 0) : ∃ k, kills_ι p a k = z := by
  rw [← ZMod.natCast_zmod_val z, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hz
  have hz' : p ^ a ∣ z.val := (Nat.mul_dvd_mul_iff_left (Fact.out : p.Prime).pos).1 (by rw [← pow_succ']; exact hz)
  obtain ⟨j, hj⟩ := hz'
  exact ⟨j, by rw [kills_ι_natCast, ← hj, ZMod.natCast_zmod_val]⟩

end Tors

section Chars
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)}

theorem kills_chars (hQ : IsTrivialisingSubgroupPair D n M₁ M₂) (hM : M₁ ≤ D.k.toSubgroup) {a : ℕ}
    (f : D.k.toSubgroup → ZMod (p ^ (a + 1)))
    (hadd : ∀ g h : D.k.toSubgroup, (g : 𝔾 p) ∈ M₁ → (h : 𝔾 p) ∈ M₁ → f (g * h) = f g + f h)
    (htors : ∀ g, (p : ZMod (p ^ (a + 1))) * f g = 0) (hlc : IsLocallyConstant f)
    (hI : ∀ w ∉ pPlaces p, ∀ g : D.k.toSubgroup, (g : 𝔾 p) ∈ w.I → (g : 𝔾 p) ∈ M₁ → f g = 0)
    (g : D.k.toSubgroup) (hg : (g : 𝔾 p) ∈ M₂) : f g = 0 := by
  classical
  let ψ : 𝔾 p → ZMod p := fun g => if h : g ∈ D.k.toSubgroup then Function.invFun (kills_ι p a) (f ⟨g, h⟩) else 0
  have key (g : D.k.toSubgroup) : kills_ι p a (ψ g) = f g := by
    simp only [ψ, dif_pos g.2]
    exact Function.invFun_eq (kills_ι_surj (htors g))
  have inj := kills_ι_injective (p := p) (a := a)
  have h0 := hQ.chars ψ (fun g hg h hh => inj (by
      rw [map_add, key ⟨g, hM hg⟩, key ⟨h, hM hh⟩, ← hadd _ _ hg hh]
      exact key (⟨g, hM hg⟩ * ⟨h, hM hh⟩)))
    ?_ (fun w hw g hgI hg => inj (by rw [key ⟨g, hM hg⟩, hI w hw ⟨g, hM hg⟩ hgI hg, map_zero]))
    g (by exact hg)
  · rw [← key, h0, map_zero]
  · have e : (fun g : M₁ => ψ (g : 𝔾 p)) = (fun g : D.k.toSubgroup => Function.invFun (kills_ι p a) (f g)) ∘
        (fun g : M₁ => (⟨g, hM g.2⟩ : D.k.toSubgroup)) := by
      funext g; simp only [ψ, Function.comp_apply, dif_pos (hM g.2)]
    rw [e]
    exact (hlc.comp (Function.invFun (kills_ι p a))).comp_continuous (Continuous.subtype_mk continuous_subtype_val _)

end Chars

end ArtinAllFieldsProofs.OrderLiftingStep
