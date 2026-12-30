import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
theorem a4_of (ds : P.OrdinaryDiscs) (a1 : P.A1) (a3 : P.A3) : P.A4 := by
  intro p hp Y T v D x fu hv hc xT dx O g ζ η G y hζ hG vG hy ur hη L' hL
  have s0 := s0_holds
  have et := et_of s0
  subst hL hη
  have a3 := a3 p Y T v D x fu hv hc xT dx O g ζ _ G y hζ hG vG hy ur rfl
  have a1 := (a1 p Y T v D x fu hv hc xT dx O g ζ _ G y hζ hG vG hy ur).2 rfl
  have ds := (ds p Y T v D x fu hv hc xT dx O g).2
  by_cases yL : y ∈ fx (Qb p) T.af O
  · rw [show (fx (Qb p) T.af O)⟮y⟯ = ⊥ from adjoin_simple_eq_bot_iff.2 (mem_bot.2 ⟨⟨y, yL⟩, rfl⟩), restrictScalars_bot_eq_self]
    exact ⟨g, id⟩
  have := tower_isGalois_fixedField_top T
  have ga : IsGalois (fx (Qb p) T.af O) T.KK := IsGalois.tower_top_intermediateField (extendScalars (tower_fixedField_top_le T O))
  have m := tower_mem_fixedField_iff T O.toSubgroup
  generalize fx (Qb p) T.af O = L at *
  have hω := hζ.map_of_injective (algebraMap (Qb p) T.KK).injective
  have hy' : y ^ p = 1 + (algebraMap _ T.KK ζ - 1) ^ p * G := by simp [hy, Algebra.smul_def]
  have y0 : y ≠ 0 := fun c => yL (c ▸ zero_mem _)
  have ypL : y ^ p ∈ L := hy ▸ add_mem (one_mem _) (L.smul_mem hG)
  obtain ⟨d, dO, hd⟩ : ∃ d ∈ O.toSubgroup, T.af d y ≠ y := by simpa using mt (m y).2 yL
  obtain ⟨τ, t1, t2⟩ := a4_iso hv hc (L := L) (AlgEquiv.ofRingEquiv (f := T.af d) fun a => (m a).1 a.2 d dO) L⟮y⟯ (a3 d dO)
  have t3 : τ y ≠ y := t1 y (mem_adjoin_simple_self L y) ▸ hd
  obtain ⟨i, il, ei⟩ := hω.eq_pow_of_pow_eq_one (ξ := τ y / y) (by rw [div_pow, ← map_pow, show τ (y ^ p) = y ^ p from τ.commutes ⟨_, ypL⟩, div_self (pow_ne_zero _ y0)])
  rw [eq_div_iff y0] at ei
  obtain ⟨k, -, ek⟩ := (hω.pow_of_coprime i (Nat.coprime_of_lt_prime (fun c => t3 (by simp [← ei, c])) il hp.out).symm).eq_pow_of_pow_eq_one hω.1
  have hσ : (τ ^ k) y = algebraMap _ T.KK ζ * y := ek ▸ pow_apply_eq_algebraMap_pow_mul₂ τ (c := ⟨_, pow_mem (L.algebraMap_mem ζ) i⟩) ei.symm k
  have hi := et_iso τ t2 k
  generalize τ ^ k = σ at hσ hi
  have hD : ∀ a, D (σ a) = σ (D a) := fun a => by
    have f : ∀ m : L, σ m = m := σ.commutes
    have key : ∀ P : L[X], D (σ (aeval a P)) - σ (D (aeval a P)) = σ (aeval a (derivative P)) * (D (σ a) - σ (D a)) := fun P => by
      induction P using Polynomial.induction_on with
      | C m => simp [IntermediateField.algebraMap_apply, f, f ⟨_, (g.1.2.2.2.2 _ m.2).1⟩]
      | add P R h1 h2 => simp only [map_add]; linear_combination h1 + h2
      | monomial n m ih =>
        rw [pow_succ, ← mul_assoc]
        generalize C m * X ^ n = P at ih
        simp only [derivative_mul, derivative_X, map_mul, map_add, aeval_X, mul_one, Derivation.leibniz, smul_eq_mul]
        linear_combination (σ a) * ih
    have h := key (minpoly _ a)
    rw [minpoly.aeval] at h
    simp only [map_zero, sub_self] at h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left ((_root_.map_ne_zero _).2
      ((Algebra.IsSeparable.isSeparable L a).aeval_derivative_ne_zero (minpoly.aeval _ a))))
  refine a4_core hv hc σ hi hζ hG vG hy' hσ hD dx g (et p T.KK v D L Y.odd hv hc x ζ G y σ g.1 hζ hG vG hy (by rw [hσ, Algebra.smul_def]) hi)
    (fun t h => by simpa [dx] using (((s0 p T.KK v D L Y.odd hv hc x g.1).2 t h.1).2.1 h.2.1).1 h) fun W w => ?_
  obtain ⟨A, s, φ, eA, u, eφ, d1, d2, d3⟩ := ds W w
  obtain ⟨f, fL, G', hG', e⟩ := (a1 W w).1
  have mA : ∀ a, a ∈ A ↔ a ∈ ModelLocalRing L x W := fun a => by rw [← eA]; rfl
  obtain ⟨vs, dv⟩ := exists_pow_mul_mem_of_gauss_norm hv (A := A) (fun a ha aW => by simpa only [mA] using g.2.2 W w a ha aW) s u.1 φ eφ fun a => (d1 a).2.1
  obtain ⟨V, z1, z2⟩ := d2 0 (by simp)
  obtain ⟨b, -, -, hb⟩ := (d3 V 0 z1 z2).2 ⟨G', (mA _).2 hG'⟩
  obtain ⟨c, cW, -, hb⟩ := (mA _).1 hb
  have hb := (W.valuation_le_one_iff _).2 (a4_W cW w.2.2.1 hb).2
  have s0 : s.1 ≠ 0 := fun d => by simp [d] at vs
  rw [map_zero, sub_zero, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 s0)] at hb
  have f0 : f ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e, h, zero_pow hp.out.ne_zero, zero_mul])
  exact ⟨s, u, vs, a4_loc hv hc σ hi w (y := y / f) g.1.1.1 hζ ypL (div_mem (mem_adjoin_simple_self L y) (L⟮y⟯.algebraMap_mem ⟨f, fL⟩))
    (by rw [map_div₀, hσ, show σ f = f from σ.commutes ⟨f, fL⟩, mul_div_assoc]) hG'
    (by rw [div_pow, e, mul_div_cancel_left₀ _ (pow_ne_zero _ f0)]; simp [Algebra.smul_def]) (hb.trans_lt u.2.1) u (g.2.2 W w) dv⟩
end ProPGrothendieck.CurveTowers.A.P
