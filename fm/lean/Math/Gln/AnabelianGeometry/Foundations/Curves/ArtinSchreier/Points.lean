import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.Existence
import Gln.AnabelianGeometry.Foundations.Curves.SmoothPoint.Main
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.ArtinSchreierPicard.ArtinSchreierPoints
open PadicSections.B PadicSections.H PadicSections.G.ArtinSchreierPicard PadicSections.G.ArtinSchreierPicard.ArtinSchreierExistence₂

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem pt_ex {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (t s : k) (hts : s ^ l - s = t ^ 2) :
    ∃ V : HPlace k F, Val V Y t ∧ Val V w s := by
  haveI : Fact l.Prime := ⟨hA.1⟩
  haveI := hA.2.2.1
  haveI : IsDomain (ArtinSchreierRing l k) := artinSchreier_ring_isDomain l k hA.2.1
  set ψ := psi (k := k) l Y w hA.2.2.2.2.2.2 with hψ
  have hroot : (X ^ l - X - C (X ^ 2) : Polynomial (Polynomial k)).eval₂ (evalRingHom t) s = 0 := by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C, coe_evalRingHom, eval_pow, eval_X, hts, sub_self]
  let e0 : ArtinSchreierRing l k →+* k := AdjoinRoot.lift (evalRingHom t) s hroot
  have hM : (RingHom.ker e0).IsMaximal := RingHom.ker_isMaximal_of_surjective e0 (fun c =>
    ⟨AdjoinRoot.of _ (C c), by simp only [e0, AdjoinRoot.lift_of, coe_evalRingHom, eval_C]⟩)
  haveI := hM.isPrime
  have hunit : ∀ y : (RingHom.ker e0).primeCompl, IsUnit (ψ y) := fun y => isUnit_iff_ne_zero.2 (fun h => y.2 (by
    have := psi_inj hA (h.trans (map_zero ψ).symm)
    rw [this]; exact (RingHom.ker e0).zero_mem))
  let f : Localization.AtPrime (RingHom.ker e0) →+* F := IsLocalization.lift hunit
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have key : ∀ a ∈ RingHom.ker e0, V.valuation (ψ a) < 1 := by
    intro a ha
    have hx : algebraMap _ (Localization.AtPrime (RingHom.ker e0)) a ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker e0)) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (RingHom.ker e0) a).2 ha
    have hfx : f (algebraMap _ (Localization.AtPrime (RingHom.ker e0)) a) = ψ a := IsLocalization.lift_eq _ _
    have hin : ψ a ∈ V := hfx ▸ hV (algebraMap _ (Localization.AtPrime (RingHom.ker e0)) a)
    by_contra hge
    have h1 : V.valuation (ψ a) = 1 := le_antisymm ((V.valuation_le_one_iff _).2 hin) (not_lt.1 hge)
    have h0 : ψ a ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
    have hinv : (ψ a)⁻¹ ∈ V := (V.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one])
    have hu : IsUnit (f.codRestrict V.toSubring hV (algebraMap _ (Localization.AtPrime (RingHom.ker e0)) a)) :=
      isUnit_iff_exists_inv.2 ⟨⟨(ψ a)⁻¹, hinv⟩, Subtype.ext (show f _ * (ψ a)⁻¹ = 1 by rw [hfx]; exact mul_inv_cancel₀ h0)⟩
    exact (IsLocalRing.mem_maximalIdeal _).1 hx (hloc.map_nonunit _ hu)
  have hk : ∀ c : k, algebraMap k F c = ψ (AdjoinRoot.of (X ^ l - X - C (X ^ 2) : Polynomial (Polynomial k)) (C c)) := fun c => by
    rw [hψ, psi, AdjoinRoot.lift_of, coe_eval₂RingHom, eval₂_C]
  have hY : V.valuation (Y - algebraMap k F t) < 1 := by
    have h := key (AdjoinRoot.of _ X - AdjoinRoot.of _ (C t)) (by
      rw [RingHom.mem_ker, map_sub]; simp only [e0, AdjoinRoot.lift_of, coe_evalRingHom, eval_X, eval_C, sub_self])
    rwa [map_sub, ← hk, hψ, psi, AdjoinRoot.lift_of, coe_eval₂RingHom, eval₂_X] at h
  have hw : V.valuation (w - algebraMap k F s) < 1 := by
    have h := key (AdjoinRoot.root _ - AdjoinRoot.of _ (C s)) (by
      rw [RingHom.mem_ker, map_sub]; simp only [e0, AdjoinRoot.lift_of, AdjoinRoot.lift_root, coe_evalRingHom, eval_C, sub_self])
    rwa [map_sub, ← hk, hψ, psi, AdjoinRoot.lift_root] at h
  have hmemk : ∀ c : k, algebraMap k F c ∈ V := fun c => by
    rw [hk c]
    have := hV (algebraMap _ (Localization.AtPrime (RingHom.ker e0)) (AdjoinRoot.of (X ^ l - X - C (X ^ 2) : Polynomial (Polynomial k)) (C c)))
    have h2 : f (algebraMap _ (Localization.AtPrime (RingHom.ker e0)) (AdjoinRoot.of (X ^ l - X - C (X ^ 2) : Polynomial (Polynomial k)) (C c))) = ψ (AdjoinRoot.of (X ^ l - X - C (X ^ 2) : Polynomial (Polynomial k)) (C c)) :=
      IsLocalization.lift_eq _ _
    exact h2 ▸ this
  have hne : V ≠ ⊤ := by
    intro htop
    have h0 : Y - algebraMap k F t ≠ 0 := fun h => tr_Y hA (by
      rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap t)
    have hin : (Y - algebraMap k F t)⁻¹ ∈ V := htop ▸ ValuationSubring.mem_top _
    have h1 := (V.valuation_le_one_iff _).2 hin
    rw [map_inv₀] at h1
    have hpos : 0 < V.valuation (Y - algebraMap k F t) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 h0
    exact absurd hY (not_lt.2 ((inv_le_one₀ hpos).1 h1))
  exact ⟨⟨V, hmemk, hne⟩, hY, hw⟩

theorem Pt_of : ModelStatement.ArtinSchreierAffinePoints := by
  intro l k F _ _ _ Y w hA t s hts
  obtain ⟨V, hVY, hVw⟩ := pt_ex hA t s hts
  haveI := hA.2.2.1
  have hder : ev (RingHom.id k) t s (derivative (X ^ l - X - C (X ^ 2) : P2 k)) ≠ 0 := by
    simp only [ev, derivative_sub, derivative_X_pow, derivative_X, derivative_C, sub_zero, eval₂_sub, eval₂_mul,
      eval₂_C, eval₂_X_pow, eval₂_one, coe_eval₂RingHom, eval₂_natCast, CharP.cast_eq_zero, zero_mul, zero_sub,
      neg_ne_zero, one_ne_zero]
    simp
  have hsp := smoothPoint_holds k F Y w (X ^ l - X - C (X ^ 2)) t s V (ArtinSchreierExistence₂.artinSchreier_model_ff_holds l k F Y w hA) hA.2.2.2.2.2.1
    (root_eq hA.2.2.2.2.2.2) hder hVY hVw
  exact ⟨V, ⟨hVY, hVw⟩, fun V' hV' => hsp.2 V' hV'.1 hV'.2⟩
end PadicSections.G.ArtinSchreierPicard.ArtinSchreierPoints
