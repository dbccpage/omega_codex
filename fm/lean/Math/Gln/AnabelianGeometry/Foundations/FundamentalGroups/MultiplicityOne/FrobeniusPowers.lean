import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.TowerStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.PeriodicPlaces
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.ConjugationAutomorphism

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace FrobeniusPowerConjugation
open B FrattiniFrame MultiplicityOne₂ TowerPeriodicPlaces

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem mem_conj {F : Type} [Group F] (f : F) (K : Subgroup F) (y : F) :
    y ∈ MulAut.conj f • K ↔ f⁻¹ * y * f ∈ K := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply,
    inv_inv]

theorem phFix_pow {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hph : twFrob Q ph)
    {y : HPlace k L} (hy : CurveTraceFormula.phFix ph y) (s : ℕ) :
    CurveTraceFormula.phFix ((ph : RingAut (twT k L A l S)) ^ s) y := by
  set θ := th ph hph.2.1 hph.2.2.1
  have h1 : ∀ a, a ∈ y.1 ↔ θ a ∈ y.1 := fun a => hy a (θ a) (th_spec ph _ _ a)
  have hs : ∀ (s : ℕ) (a : L), a ∈ y.1 ↔ (⇑θ)^[s] a ∈ y.1 := by
    intro s
    induction s with
    | zero => intro a; rfl
    | succ s ih => intro a; rw [Function.iterate_succ_apply, ← ih]; exact h1 a
  intro a b hab
  rw [tower_ringEquiv_pow_apply, th_iter ph hph.2.1 hph.2.2.1] at hab
  have hb := (algebraMap L (twT k L A l S)).injective hab
  subst hb
  exact hs s a

theorem frob_pow {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hph : twFrob Q ph) (s : ℕ)
    (hs : 1 ≤ s) : twFrob (Q ^ s) ((ph : RingAut (twT k L A l S)) ^ s) := by
  obtain ⟨⟨d, hd, hQ⟩, h1, h2, hc, ho, hW⟩ := hph
  refine ⟨⟨d * s, Nat.mul_pos hd hs, by rw [hQ, pow_mul]⟩, fun x => ?_, fun x => ?_, fun c => ?_,
    fun x => ?_, fun W => ?_⟩
  · exact ⟨(⇑(th ph h1 h2))^[s] x, by rw [tower_ringEquiv_pow_apply, th_iter]⟩
  · have h1' : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y := h2
    have h2' : ∀ x : L, ∃ y : L, ph.symm.symm (algebraMap L _ x) = algebraMap L _ y := h1
    refine ⟨(⇑(th ph.symm h1' h2'))^[s] x, ?_⟩
    rw [← th_iter ph.symm h1' h2', ← tower_ringEquiv_pow_apply]
    show ((ph : RingAut (twT k L A l S)) ^ s)⁻¹ _ = _
    rw [← inv_pow]
    rfl
  · have : ∀ (s : ℕ) (c : k), (⇑ph)^[s] (algebraMap L _ (algebraMap k L c)) =
        algebraMap L _ (algebraMap k L c) ^ (Q ^ s) := by
      intro s
      induction s with
      | zero => intro c; simp
      | succ s ih =>
        intro c
        rw [Function.iterate_succ_apply, hc, ← map_pow, ← map_pow, ih, map_pow, map_pow, ← pow_mul,
          pow_succ' Q s]
    rw [tower_ringEquiv_pow_apply, this]
  · refine (ho x).subset ?_
    rintro _ ⟨m, rfl⟩
    refine ⟨s * m, ?_⟩
    rw [Function.iterate_mul]
    congr 1
    funext z
    exact (tower_ringEquiv_pow_apply ph s z).symm
  · induction s with
    | zero => omega
    | succ s ih =>
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; simpa using hW W
      · have e : W.comap (((ph : RingAut (twT k L A l S)) ^ (s + 1)).toRingHom) =
            (W.comap (((ph : RingAut (twT k L A l S)) ^ s).toRingHom)).comap ph.toRingHom := by
          ext x; simp only [ValuationSubring.mem_comap]; rw [pow_succ]; rfl
        rw [e, ← hW, ih h0]

end FrobeniusPowerConjugation
end G
end PadicSections
