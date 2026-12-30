import Gln.GaussianModel.Arakelov.Places.AperiodicPlaces
import Gln.GaussianModel.Arakelov.Places.FinitePlaces

namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Places Filter Topology MeasureTheory GaussianVarieties GaussianVarieties.Pascal Setting Ground
open RankTwoForms.Planes (Width Frame)
variable [Ground] {α ι κ : Type} [Finite ι] [Finite κ] {b ε h : ℝ}

theorem exists_marks [Finite α] (m : α → Mark) (pb : 0 < b) (pos : 0 < ε) : ∃ A : α → L.Sub Unit, (∀ a, OverNumbers (A a)) ∧
    ∀ (z : Z) {M : Width τ} [M.Linear] (𝔉 : Frame matrices M), M.scale = b * modulus z →
      Conj ε (ε * modulus z) (fun a => step 𝔉.toActs (conj (galOf z) (m a))) fun a => act z (A a) :=
  let ⟨A, o, h⟩ := exists_translates m pb pos
  ⟨A, o, fun z _ _ 𝔉 s => by simp only [act_eq z (o _).field]; exact (h z.1.toAdd 𝔉 s).comp (galOf z, ·)⟩

theorem exists_remainders [Finite α] (m : α → Qbar × ℝ) (pb : 0 < b) (pos : 0 < ε) {S : Set Site} (big : ¬S.Countable) :
    ∃ y : α → F, (∀ a, OverNumbers (graphIn (y a)) ∧ Laurent.Lies S (y a)) ∧
      ∀ (z : Z) {M : Width τ} [M.Linear] (𝔉 : Frame matrices M), M.scale = b * modulus z → 𝔉.sites ⊆ S →
        ∃ u : Opsˣ, Laurent.Lies S u.1 ∧ Bdl (toMap u).graph ∧ ht (toMap u).graph ≤ ε * modulus z ∧
          ∀ a, ‖u⁻¹.1 * rows 𝔉 (fun i => Line.rem (M i) (gal z (m a).1) (m a).2) * u - toOps (actOp z (y a))‖ ≤ ε :=
  exists_remainders' m pb pos big

theorem ae_wandering : ∀ᵐ v : L.Place, (∀ s, order (spot s) v = 0) → IsWanderingPlace v :=
  (ae_remote.and ae_periods).mono fun _ h z => wandering (h.1 z) (h.2.2 z)

theorem ae_infinite : ∀ᵐ v : L.Place, 0 < order matrices.infty v → ∀ t > 0, ∃ z, modulus z = t ∧ Fixes z v := by
  filter_upwards [ae_periods, ae_over] with v h o p t pos
  simpa only [Real.exp_log pos] using exists_fixes (t := Real.log t) ((h.1 none ((o none).2 p)).ge trivial)

theorem ae_period (p : Nat.Primes) : ∀ᵐ v : L.Place, 0 < order (spot p) v → ∃ z, modulus z = p ∧ Fixes z v := by
  filter_upwards [ae_periods, ae_over] with v h o pos
  simpa only [Real.exp_log (Nat.cast_pos.2 p.2.pos)] using exists_fixes ((h.1 p ((o p).2 pos)).ge (AddSubgroup.mem_zmultiples _))

theorem ae_scales (s) : ∀ᵐ v : L.Place, 0 < order (spot s) v → ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι}, Kbar X →
    ∀ z, Fixes z v → ∀ a, tailOf f (act z X) v (modulus z * a) = tailOf f X v a := by
  filter_upwards [ae_periods, ae_over, ae_measures s] with v h o m pos _ _ _ _ f _ x _ using (m ((o s).2 pos)).scales (h.1 s ((o s).2 pos)) f x

theorem ae_tailOf (s) (f : Mat ι κ) {X : L.Sub ι} (x : Kbar X) : ∀ᵐ v : L.Place, 0 < order (spot s) v → ∀ z, Fixes z v →
    ∀ a, tailOf f (act z X) v (modulus z * a) = tailOf f X v a := (ae_scales s).mono fun _ h p => h p f x

theorem ae_finite (s) : ∀ᵐ v : L.Place, 0 < order (spot s) v → ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι}, Kbar X →
    Tendsto (tailOf f X v) atTop (𝓝 (Nat.card κ - rk (X.map f))) := by
  filter_upwards [ae_periods, ae_over, ae_measures s] with v h o m pos _ _ _ _ f _ using (m ((o s).2 pos)).finite (h.1 s ((o s).2 pos)) f

end Arakelov.Places
