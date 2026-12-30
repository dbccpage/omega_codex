import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

namespace AbsoluteGrothendieck.PuncturedLineInertia.TwoCocycles

variable {G A Γ : Type} [Group G] [CommGroup A] [MulDistribMulAction G A] [Group Γ]

structure hc_Ext (π : Γ →* G) (ι : A →* Γ) : Prop where
  surj : Function.Surjective π
  inj : Function.Injective ι
  comp : ∀ a : A, π (ι a) = 1
  ker : ∀ g : Γ, π g = 1 → ∃ a : A, ι a = g
  conj : ∀ (g : Γ) (a : A), g * ι a = ι (π g • a) * g

def hc_Spl (π : Γ →* G) (N : Subgroup G) (S : Subgroup Γ) : Prop :=
  (∀ s ∈ S, π s ∈ N) ∧ (∀ n ∈ N, ∃ s ∈ S, π s = n) ∧ ∀ s ∈ S, π s = 1 → s = 1

theorem hc_norm {π : Γ →* G} {ι : A →* Γ} (E : hc_Ext π ι) {N : Subgroup G} {S : Subgroup Γ} (hS : hc_Spl π N S)
    {σ : G} (hσ : σ ∈ Subgroup.normalizer (N : Set G))
    (h90 : ∀ f : N → A, (∀ n m : N, f (n * m) = (n : G) • f m * f n) → ∃ e : A, ∀ n : N, (n : G) • e / e = f n) :
    ∃ g : Γ, π g = σ ∧ g ∈ Subgroup.normalizer (S : Set Γ) := by
  obtain ⟨h1, h2, h3⟩ := hS
  have huniq : ∀ s ∈ S, ∀ s' ∈ S, π s = π s' → s = s' := by
    intro s hs s' hs' h
    have := h3 (s⁻¹ * s') (S.mul_mem (S.inv_mem hs) hs') (by rw [map_mul, map_inv, h, inv_mul_cancel])
    exact inv_mul_eq_one.mp this
  choose s hsS hs using fun n : N => h2 n.1 n.2
  have hsm : ∀ n m : N, s (n * m) = s n * s m := fun n m =>
    huniq _ (hsS _) _ (S.mul_mem (hsS _) (hsS _)) (by rw [map_mul, hs, hs, hs]; rfl)
  obtain ⟨g0, hg0⟩ := E.surj σ
  have hc : ∀ n : N, σ⁻¹ * n * σ ∈ N := fun n =>
    (Subgroup.mem_normalizer_iff.mp hσ _).mpr (by simp [mul_assoc])
  let c : N → N := fun n => ⟨σ⁻¹ * n * σ, hc n⟩
  have hcm : ∀ n m : N, c (n * m) = c n * c m := fun n m => Subtype.ext (by simp [c, mul_assoc])
  have hf : ∀ n : N, ∃ a : A, ι a = g0 * s (c n) * g0⁻¹ * (s n)⁻¹ := fun n =>
    E.ker _ (by simp [hs, hg0, c, mul_assoc])
  choose f hf using hf
  have hf' : ∀ n : N, ι (f n) * s n = g0 * s (c n) * g0⁻¹ := fun n => by rw [hf]; group
  obtain ⟨e, he⟩ := h90 f (fun n m => by
    apply E.inj
    apply mul_right_cancel (b := s (n * m))
    have h4 := E.conj (s n) (f m)
    rw [hs] at h4
    rw [hf', hcm, hsm, hsm, mul_comm _ (f n), map_mul, mul_assoc (ι (f n)), ← mul_assoc (ι _) (s n), ← h4,
      hf n, hf m]
    group)
  have key : ∀ n : N, ι e * g0 * s (c n) * (ι e * g0)⁻¹ = s n := fun n => by
    have h4 := E.conj (s n) e
    rw [hs] at h4
    have h5 : e * f n = (n : G) • e := by rw [← he, mul_div_cancel]
    calc ι e * g0 * s (c n) * (ι e * g0)⁻¹ = ι e * (g0 * s (c n) * g0⁻¹) * (ι e)⁻¹ := by group
      _ = s n := by rw [← hf', ← mul_assoc, ← map_mul, h5, ← h4]; group
  refine ⟨ι e * g0, by rw [map_mul, E.comp, hg0, one_mul], Subgroup.mem_normalizer_iff.mpr fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · let n : N := ⟨σ * π x * σ⁻¹, (Subgroup.mem_normalizer_iff.mp hσ _).mp (h1 x hx)⟩
    have : x = s (c n) := huniq _ hx _ (hsS _) (by simp [hs, c, n, mul_assoc])
    rw [this, key]; exact hsS _
  · let n : N := ⟨_, h1 _ hx⟩
    have h6 : ι e * g0 * x * (ι e * g0)⁻¹ = s n := huniq _ hx _ (hsS _) (by rw [hs])
    rw [← key] at h6
    rw [mul_left_cancel (mul_right_cancel h6)]; exact hsS _

theorem hc_pow {π : Γ →* G} {ι : A →* Γ} (E : hc_Ext π ι) (g : Γ) (β : A) (k : ℕ) :
    (ι β * g) ^ k = ι (∏ i ∈ Finset.range k, (π g) ^ i • β) * g ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := E.conj (g ^ k) β
    rw [map_pow] at h
    rw [pow_succ, ih, Finset.prod_range_succ, map_mul, pow_succ, mul_assoc, ← mul_assoc (g ^ k), h]
    simp only [mul_assoc]

end AbsoluteGrothendieck.PuncturedLineInertia.TwoCocycles
