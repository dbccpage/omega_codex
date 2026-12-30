import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.PermutedDirectSum

open Subgroup
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Unique.Image
open FlatP
variable {G : Cpt} {A : Subgroup G} [A.Normal]

theorem act_pow (g : G) (c : CircleCharacters A) (n : ℕ) : act g (c ^ n) = act g c ^ n := map_pow (actHom g) c n

theorem piece_pow {Y Z : Subgroup (CircleCharacters A)} {U θ} (α : ℤ) (e : ℕ) (a : ∀ y ∈ Y, y ^ α ∈ Z ∧ (y ^ α) ^ e = 1) (b : ∀ x ∈ Z, x ^ e = 1 → x ∈ Y) (p : Piece Z U θ) :
    Piece Y U fun y => θ (y ^ α) := by
  obtain ⟨U₀, u, o, n, hU, p⟩ := p
  have one : θ 1 = 1 := by simpa using (p 1 Z.one_mem).2.1 1 Z.one_mem
  have pw (x) (m : x ∈ Z) (k : ℕ) : θ (x ^ k) = θ x ^ k := by
    induction k with
    | zero => simpa
    | succ k i => rw [pow_succ', pow_succ', (p x m).2.1 _ (pow_mem m k), i]
  refine ⟨U₀, u, o, n, hU, fun y m => ?_⟩
  obtain ⟨p1, p2, p3, p4⟩ := p _ (a y m).1
  exact ⟨b _ p1 (by rw [← pw _ (a y m).1, (a y m).2, one]), fun y' m' => by simp only [mul_zpow, p2 _ (a y' m').1], fun g t => by simp only [← act_zpow, p3 g t], p4⟩

theorem corestriction_comp_zpow (U θ) (α : ℤ) (y : CircleCharacters A) : trc U (fun y => θ (y ^ α)) y = trc U θ (y ^ α) := by simp only [trc, act_zpow]

def Mix (e₁ e₂ : ℕ) (X₁ X₂ : Subgroup (CircleCharacters A)) : Subgroup (CircleCharacters A) := (powMonoidHom (e₁ * e₂)).ker ⊓ (X₁.comap (powMonoidHom e₂) ⊓ X₂.comap (powMonoidHom e₁))
theorem mem_Mix {e₁ e₂ : ℕ} {X₁ X₂ : Subgroup (CircleCharacters A)} {χ} : χ ∈ Mix e₁ e₂ X₁ X₂ ↔ χ ^ (e₁ * e₂) = 1 ∧ χ ^ e₂ ∈ X₁ ∧ χ ^ e₁ ∈ X₂ := Iff.rfl

theorem s_mix : St_mix := by
  intro G A _ X₁ X₂ e₁ e₂ co ⟨c, l, c₁, g₁⟩ ⟨_, _, c₂, g₂⟩
  obtain ⟨a, b, ab⟩ := Nat.isCoprime_iff_coprime.2 co
  have sp (y : CircleCharacters A) : y ^ (e₂ * b) * y ^ (e₁ * a) = y := by rw [← zpow_add, mul_comm, mul_comm _ a, add_comm, ab, zpow_one]
  have pw {Y : Subgroup (CircleCharacters A)} {y : CircleCharacters A} {e : ℕ} (m : y ^ e ∈ Y) (k : ℤ) : y ^ (e * k) ∈ Y := by rw [zpow_mul, zpow_natCast]; exact zpow_mem m k
  have kl {y : CircleCharacters A} {e f : ℕ} (m : y ^ (e * f) = 1) (k : ℤ) : (y ^ (f * k)) ^ e = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, ← mul_assoc, zpow_mul, ← Nat.cast_mul, zpow_natCast, m, one_zpow]
  refine ⟨Mix e₁ e₂ X₁ X₂, ⟨c, l, fun χ m => ?_, fun s hs => ?_⟩, fun χ p q r => ⟨p, q, r⟩⟩
  · rw [← sp χ]; exact (c₁ _ (pw m.2.1 b)).mul (c₂ _ (pw m.2.2 a))
  obtain ⟨Y₁, l₁, m₁, s₁, n₁, U₁, θ₁, p₁, t₁⟩ := g₁ (s.image (· ^ e₂)) (by simp only [Finset.forall_mem_image]; exact fun χ m => (hs χ m).2.1)
  obtain ⟨Y₂, l₂, m₂, s₂, n₂, U₂, θ₂, p₂, t₂⟩ := g₂ (s.image (· ^ e₁)) (by simp only [Finset.forall_mem_image]; exact fun χ m => (hs χ m).2.2)
  refine ⟨Mix e₁ e₂ Y₁ Y₂, fun y m => ⟨m.1, l₁ m.2.1, l₂ m.2.2⟩, fun χ m => ⟨(hs χ m).1, m₁ _ (Finset.mem_image_of_mem _ m), m₂ _ (Finset.mem_image_of_mem _ m)⟩,
    fun g y m => ?_, n₁ + n₂, Fin.append U₁ U₂, Fin.append (fun k y => θ₁ k (y ^ (e₂ * b))) (fun k y => θ₂ k (y ^ (e₁ * a))), fun k => ?_, fun y m => ?_⟩
  · rw [mem_Mix] at m ⊢
    simp only [← act_pow]
    exact ⟨by rw [m.1]; rfl, s₁ g _ m.2.1, s₂ g _ m.2.2⟩
  · refine k.addCases (fun k => ?_) fun k => ?_
    · simp only [Fin.append_left]
      exact piece_pow _ e₁ (fun y m => ⟨pw m.2.1 b, kl m.1 b⟩) (fun x m h => mem_Mix.2 ⟨by rw [pow_mul, h, one_pow], pow_mem m _, h ▸ one_mem _⟩) (p₁ k)
    · simp only [Fin.append_right]
      exact piece_pow _ e₂ (fun y m => ⟨pw m.2.2 a, kl (mul_comm e₁ e₂ ▸ (mem_Mix.1 m).1) a⟩)
        (fun x m h => mem_Mix.2 ⟨by rw [pow_mul', h, one_pow], h ▸ one_mem _, pow_mem m _⟩) (p₂ k)
  · simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, corestriction_comp_zpow]
    rw [t₁ _ (pw m.2.1 b), t₂ _ (pw m.2.2 a), sp]

end GeneralLinearForms.Unique.Image
