import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.PicardTransport
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.IntersectionStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace TrivialLevelCover

theorem triv_level {K k : Type} [Field K] [Field k] [Algebra K k] (𝒯 : T2 K k) (χ' : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ)
    (y' : 𝒯.T') (hy'0 : y' ≠ 0) (hyE' : ∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), 𝒯.ρ' g y' = ((χ' g : kˣ) : k) • y') :
    ∃ N₁ : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N₁ ∧ ∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N₁ → χ' g = 1 := by
  refine ⟨Sab 𝒯.d 𝒯.ρ' ({y'} : Set 𝒯.T'), ⟨{y'}, by rw [Finset.coe_singleton]⟩, fun g hg => ?_⟩
  have h1 := (Subgroup.mem_inf.1 hg).2
  have h2 := Subgroup.mem_iInf.1 h1 y'
  have h3 := Subgroup.mem_iInf.1 h2 (Set.mem_singleton y')
  have h4 : 𝒯.ρ' g • y' = y' := MulAction.mem_stabilizer_iff.1 (Subgroup.mem_comap.1 h3)
  have h5 : 𝒯.ρ' g y' = y' := h4
  rw [hyE' g, Algebra.smul_def] at h5
  have h6 : algebraMap k 𝒯.T' (χ' g : k) = 1 := by
    have h7 : (algebraMap k 𝒯.T' (χ' g : k) - 1) * y' = 0 := by rw [sub_mul, h5, one_mul, sub_self]
    rcases mul_eq_zero.1 h7 with h8 | h8
    · exact sub_eq_zero.1 h8
    · exact absurd h8 hy'0
  have h9 : (χ' g : k) = 1 := (algebraMap k 𝒯.T').injective (by rw [h6, map_one])
  exact Units.ext h9

theorem cov (hA4 : KummerClassAntiInvariantDescent) (hP0 : TowerPairFirstStep) :
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → N.Normal →
  ∀ χ : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ, (∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → χ g = 1) →
    ∀ s : ℕ, orderOf χ = l ^ s →
    (∀ g : ℕ, B.IsGenus k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) g → 2 * g ^ 2 < orderOf χ) →
  ∀ (Z : IntermediateField k 𝒯.T) (hZ : Z ≤ fx k 𝒯.ρ N), B.IsFunField k Z →
    (∀ g ∈ 𝒯.d.ker, ∀ z : Z, ∃ z₁ : Z, (z₁ : 𝒯.T) = 𝒯.ρ g z) →
    (∀ g ∈ 𝒯.d.ker, (∀ z : Z, 𝒯.ρ g z = z) → g ∈ N) →
  ∀ ω : Z ≃ₐ[k] Z,
    (∀ g ∈ 𝒯.d.ker, ∀ z z₁ : Z, (z₁ : 𝒯.T) = 𝒯.ρ g z → ((ω z₁ : Z) : 𝒯.T) = 𝒯.ρ g (ω z : Z)) →
  ∀ n : ℤ, n ≠ 0 →
    (∀ (x' : B.Pic k (fx k 𝒯.ρ' N)) (x : B.Pic k (fx k 𝒯.ρ N)), 𝒯.IsKummerRelated l N x' x →
      ∃ z ∈ AddCommGroup.primaryComponent (B.Pic k Z) l,
        pu (IntermediateField.inclusion hZ) z = n • x ∧ B.Pic.push (kaA ω) z = -z) →
  ∀ ω₂ : ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) ≃ₐ[k] ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)),
    (∀ z : ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)), ((ω₂ z : ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅))) : 𝒯.T) = ((ω ⟨z, (inf_le_left : Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅) ≤ Z) z.2⟩ : Z) : 𝒯.T)) →
  ∃ φ : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅))) l →+ B.Pic k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅)),
    Function.Injective φ ∧ ∀ x', ∃ z ∈ AddCommGroup.primaryComponent (B.Pic k ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅))) l,
      ((PicardLevelTransport.picTransport 𝒯 (PicardLevelTransport.sab_empty_rho_eq_sab_empty 𝒯)).comp
        (pu (IntermediateField.inclusion (inf_le_right : Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅) ≤ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅))))) z = φ x' := by
  intro p l _ _ K _ _ k _ _ _ hlp hK 𝒯 hT N hN hNn χ hχN s hs hgen Z hZ hZf hkeep hfix ω hω n hn H ω₂ hcomp
  have hl : l.Prime := Fact.out
  have hLv : 𝒯.IsTowerPairLevel (Sab 𝒯.d 𝒯.ρ' ∅) := ⟨∅, by rw [Finset.coe_empty]⟩
  obtain ⟨φ, hφi, hφK⟩ := hP0 p l K k hlp hK 𝒯 hT _ hLv
  refine ⟨φ, hφi, fun x' => ?_⟩
  obtain ⟨χ', hKu', hKu⟩ := (hφK x' (φ x')).2 rfl
  obtain ⟨n₁, y, f, D, hyf, hf0, hfD, hxD, hyE⟩ := hKu
  obtain ⟨n₂, y', f', D', hyf', hf0', -, -, hyE'⟩ := hKu'
  obtain ⟨f₁, D₁, hf₁, hf₁D, htp⟩ := PicardLevelTransport.exists_isDivOf_and_picTransport_mk_eq 𝒯 (PicardLevelTransport.sab_empty_rho_eq_sab_empty 𝒯) f D _ hfD
  have hy'0 : y' ≠ 0 := by
    rintro rfl
    apply hf0'
    apply Subtype.ext
    rw [← hyf', zero_pow (pow_ne_zero _ hl.ne_zero), ZeroMemClass.coe_zero]
  have hf₁0 : f₁ ≠ 0 := fun h => hf0 (Subtype.ext (by rw [← hf₁, h, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]))
  have hyE₁ : ∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), 𝒯.ρ g y = algebraMap k 𝒯.T (χ' g) * y := fun g => by
    rw [hyE g, Algebra.smul_def]
  have hyf₁ : y ^ (l ^ n₁) = (f₁ : 𝒯.T) := by rw [hyf, hf₁]
  obtain ⟨e, he, -, hpu⟩ := hA4 p l K k hlp hK 𝒯 hT N hN hNn χ hχN s hs hgen Z hZ hZf hkeep hfix ω hω n hn H
    ω₂ hcomp χ' (triv_level 𝒯 χ' y' hy'0 hyE') y n₁ f₁ D₁ hyE₁ hyf₁ hf₁0 hf₁D
  refine ⟨e, he, ?_⟩
  rw [AddMonoidHom.comp_apply, hpu, htp, hxD]

end TrivialLevelCover

end PadicSections.G.Mv

