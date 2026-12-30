import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.SpecialDimensionCount

set_option autoImplicit false
noncomputable section
open SiegelZilberPink SiegelEffective AndrePinkZannierTheory
open SiegelEffective.SpecialDimensionCount (act_one_eq act_inv_act)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem AndrePinkZannierTheory.P.snd (pas : AndrePinkZannierTheory.QuotientPassage) (few : AndrePinkZannierTheory.FewOptimalAtLevel) (ob : AndrePinkZannierTheory.IsogenyOrbitPairs) (mov : AndrePinkZannierTheory.FibreSymplecticTranslation) (fib : AndrePinkZannierTheory.FibreLieAlgebra) (clo : AndrePinkZannierTheory.FibreOrbitDensity) (weaklySpecialFibre_holds₂ : AndrePinkZannierTheory.WeaklySpecialFibre) (spp : AndrePinkZannierTheory.FibreOverSpecialPoint)
    (l2 : SiegelZilberPink.L2) (l9 : SiegelZilberPink.L9) (l11 : SiegelZilberPink.SpecialDomainsAdmissible) : AndrePinkZannierTheory.CongruenceSubgroupFrame := by
  intro g h s hs Γ ⟨N₀, p, hN⟩
  have lp : ∀ g, 0 < lev g := fun g => by
    unfold lev
    exact Nat.factorial_pos _
  obtain ⟨N, N0, d0, d1, d2⟩ : ∃ N, 0 < N ∧ N₀ ∣ N ∧ lev g ∣ N ∧ lev (g + h) ∣ N := by
    have a := lp g
    have b := lp (g + h)
    generalize lev g = x at a
    generalize lev (g + h) = y at b
    exact ⟨N₀ * (x * y), mul_pos p (mul_pos a b), dvd_mul_right _ _, (dvd_mul_right _ _).mul_left _, (dvd_mul_left _ _).mul_left _⟩
  obtain ⟨no, ⟨-, le⟩, wk, -⟩ := pas g h N (few g N N0 d1).1 (few _ N N0 d2).1 s hs Γ fun γ c => hN γ fun i j => (Int.natCast_dvd_natCast.2 d0).trans (c i j)
  have sb : ∀ X, X ⊆ orb Γ X := fun X τ m => ⟨1, one_mem _, τ, m, (act_one_eq l2 τ).symm⟩
  have cl : ∀ X Z, Closed (forms Γ) Z → X ⊆ Z → orb Γ X ⊆ Z := fun X Z c l τ ⟨γ, m, τ', n, e⟩ => ((clo g).2 Γ Z c).1 ⟨γ, m, τ', l n, e⟩
  have mv : ∀ (γ : Sp g) τ, τ ∈ AndrePinkZannierTheory.orbit g s → act γ.1 τ ∈ AndrePinkZannierTheory.orbit g s := fun γ τ ⟨𝔥, a, e⟩ =>
    ((mov g h γ).1 𝔥 a).imp fun 𝔥' q => ⟨q.1, by rw [q.2, e, Set.image_singleton]⟩
  refine ⟨no, ⟨wk, fun S => ⟨?_, ?_⟩, le, ?_, ?_⟩, ?_, fun τ m => ⟨⟨⊥, τ, ((l11 g τ).2.2.2 m).1, congrArg (orb Γ) ((l11 g τ).2.2.2 m).2.1.symm⟩,
    sb _ rfl, Nat.le_zero.1 (csSup_le' ?_), fun Z c n => cl _ Z c (Set.singleton_subset_iff.2 n)⟩⟩
  · rintro ⟨𝔥, a, ⟨τ, m⟩, rfl⟩
    obtain ⟨𝔩, -, q⟩ := fib g h 𝔥 a
    obtain ⟨τ', n⟩ := closure_nonempty_iff.1 ⟨τ, (clo g).1 h 𝔥 s a m⟩
    exact ⟨⟨𝔩, τ, (q s τ m).1, congrArg (orb Γ) (q s τ m).2⟩, τ', sb _ n.1, n.2⟩
  · rintro ⟨⟨𝔩, τ₀, a, rfl⟩, _, ⟨γ, -, τ, m, rfl⟩, o⟩
    have o' := mv γ⁻¹ _ o
    rw [act_inv_act l2 γ m.1] at o'
    obtain ⟨b, e, -⟩ := (l9 g 𝔩 τ₀ a).2.1 τ m
    obtain ⟨𝔥, c, f⟩ := weaklySpecialFibre_holds₂ g h 𝔩 s τ o' b
    exact ⟨𝔥, c, ⟨τ, (f.trans e).ge m⟩, congrArg (orb Γ) (f.trans e).symm⟩
  · rintro S ⟨𝔱, n, rfl⟩
    obtain ⟨𝔥, a, e⟩ := (ob.2 g h s).2.2 𝔱
    exact ⟨𝔥, a, n.mono e.ge, congrArg (orb Γ) e.symm⟩
  · rintro ⟨𝔱, e⟩ S ⟨𝔥, a, n, rfl⟩
    obtain ⟨𝔪, f⟩ := spp g h 𝔥 𝔱 s e a n
    exact ⟨𝔪, n.mono f.ge, congrArg (orb Γ) f.symm⟩
  · rintro S Z ⟨𝔥, a, -, rfl⟩ c l
    exact cl _ Z c fun τ m => ((clo g).2 Γ Z c).2 ⟨m.1, closure_mono ((Set.inter_subset_inter_left _ (sb _)).trans l) ((clo g).1 h 𝔥 s a m)⟩
  · rintro (_ | n) ⟨c, mo, hc⟩
    · exact le_rfl
    obtain ⟨⟨a, ⟨x, m'⟩, -⟩, l⟩ := hc 0
    obtain ⟨γ, u, y, ey, ex⟩ := l m'
    have : τ ∈ c 0 := ((clo g).2 Γ _ a).1 ⟨γ⁻¹, inv_mem u, x, m', by rw [ex, show y = τ from ey, act_inv_act l2 γ m]⟩
    exact ((mo Fin.zero_lt_one).not_ge ((hc 1).2.trans (cl _ _ a (Set.singleton_subset_iff.2 this)))).elim
