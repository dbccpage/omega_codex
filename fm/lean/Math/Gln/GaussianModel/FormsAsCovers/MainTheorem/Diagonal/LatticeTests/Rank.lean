import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.LowPart
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Defs

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Descent Blur.Letters

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Algebra ℚ R] {s : Scale r} {σ : Stability (𝔸.Mod R)} {t : 𝔸.Mod R → ℝ}

variable (s t) in
structure IsRank (ν : 𝔸.Large R → ℝ) : Prop where
  ext {X Y Z} : IsExt X Y Z → Descent.Tame s X → Descent.Tame s Y → Descent.Tame s Z → ν Y ≤ ν X + ν Z
  le {X} : Descent.Tame s X → ν X ≤ 40 * s.C ^ 3 * (X.hsum s {0}).toReal
  near {E : 𝔸.Mod R} : Descent.Tame s E.obj →
    |ν E.obj - t E - 20 * s.C * ∑ n : Fin (r + 1), (s.coef n).re * E.obj.chi (n.1 • 𝔸.h)| ≤ 120 * s.C ^ 2 * (E.obj.hsum s (Ioi 0)).toReal

theorem exists_rank (st : Standard s σ) (h : IsTest t) : ∃ ν, IsRank s t ν := by
  have C1 := s.one_le_C; have := s.pos; have := s.le; have := two_le_pi
  have p : 0 < 20 * s.C := by linarith
  have test : Shear.IsTest σ (fun E => (20 * s.C)⁻¹ * t E) (1 / 20) := ⟨h.additive.const_mul _, fun E => by
    rw [abs_mul, abs_inv, abs_of_pos p, inv_mul_le_iff₀ p]; linarith [h.bound E, st.norm_le E]⟩
  obtain ⟨τ, z, -, turns, comp⟩ := test.exists_deform (isComplete st) (by norm_num)
  replace turns : σ.Turns τ.toSlicing id (1 / 10) := turns.mono
  have low {X : 𝔸.Large R} (m : Descent.Tame s X) := (m.nonempty_low st).some
  obtain ⟨ν, eq⟩ : ∃ ν : 𝔸.Large R → ℝ, ∀ {X} (m : Descent.Tame s X), ν X = 20 * s.C * τ.rk 0 (low m).A := by
    classical exact ⟨fun X => if m : Descent.Tame s X then 20 * s.C * τ.rk 0 (low m).A else 0, fun m => by simp [m]⟩
  refine ⟨ν, fun t x y z => ?_, fun x => ?_, fun {E} x => ?_⟩
  · grw [eq x, eq y, eq z, rk_low_le turns (low x) (low y) (low z) t, mul_add]
  · grw [eq x, τ.rk_le_mass, comp.le, st.mass_le, (low x).size]; exact le_of_eq (by ring)
  let j : (low x).A ⟶ E := ObjectProperty.homMk (low x).i
  have up := upper_obj.1 (st.upper_of_U (upper_U s x.neg))
  have e := τ.rk_eq_proj (θ := 0) (E := σ.lo s.ε E) (turns.between (up.between_lo s.ε)).mono
  have cut := σ.isExt s.ε E
  have w : 20 * s.C * τ.proj 0 E = t E + 20 * s.C * ∑ n : Fin (r + 1), (s.coef n).re * E.obj.chi (n.1 • 𝔸.h) := by
    have : τ.proj 0 E = (σ.Z E).re + (20 * s.C)⁻¹ * t E := by
      simp only [Stability.proj, z]; generalize (20 * s.C)⁻¹ * t E = u; simp
    rw [this, mul_add, mul_inv_cancel_left₀ p.ne', st.Z_eq, add_comm]; simp
  have high := turns.above (upper_obj.1 ((low x).upper.of_iso (coneObj j)))
  have same : τ.rk 0 (low x).A = τ.rk 0 E := by
    have := pi_le_four
    linarith [τ.rk_le₁ (ext_cone j) 0, τ.rk_le₂ (ext_cone j) 0, τ.rk_of_above (θ := 0 - π) (E := cone j) high, τ.rk_of_above (θ := 0) (E := cone j) high]
  have q := abs_le.1 ((τ.abs_proj_le 0 (σ.hi s.ε E)).trans (τ.norm_Z_le _))
  have : |τ.rk 0 E - τ.proj 0 E| ≤ 6 * σ.mass (σ.hi s.ε E) := by
    have := τ.proj_additive 0 cut; have := comp.le (σ.hi s.ε E)
    exact abs_le.2 ⟨by linarith [τ.rk_le₁ cut 0, τ.rk_le_mass (0 - π) (σ.hi s.ε E)], by linarith [τ.rk_le₂ cut 0, τ.rk_le_mass 0 (σ.hi s.ε E)]⟩
  grw [eq x, sub_sub, ← w, same, ← mul_sub, abs_mul, abs_of_pos p, this, st.mass_hi_le]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
