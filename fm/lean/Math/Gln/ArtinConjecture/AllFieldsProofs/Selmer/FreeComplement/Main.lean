import Gln.ArtinConjecture.AllFieldsProofs.Selmer.FreeComplement.Lift
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FreeLiftOfSaturation
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

theorem isDeep_of_level {D : Setting p} {A : D.Cls} {S : D.K.Lev} (hSA : D.IsLevel A.set S) : S.IsDeep :=
  fun w hw => (hSA.mem w hw).imp id fun h => ⟨A.moving w h, fun _ hg => (A.split w h hg.1).2⟩

instance isCompleteNoetherianLocal_mvPowerSeries (L : Dom E) (m : ℕ) : ArtinSoluble.CA.IsCNL (MvPowerSeries (Fin m) L) :=
  { isLocalRing := MvPowerSeries.instIsLocalRing, isNoetherianRing := MvPowerSeries.isNoetherianRing L.R,
    isAdicComplete := ArtinSoluble.CA.isAdicComplete_mvPowerSeries (Fin m) }

theorem not_isUnit_prime_ints : ¬ IsUnit (p : IntegerSubring₂ E) := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_right_inv
  have e : ‖(p : PadicAlgCl p)‖ * ‖(v : PadicAlgCl p)‖ = 1 := by
    rw [← norm_mul]
    have := congrArg Subtype.val hv
    push_cast at this
    rw [this, norm_one]
  have hv1 : ‖(v : PadicAlgCl p)‖ ≤ 1 := v.2.2
  nlinarith [ComplementsTheory.InducedEmbeddings.B.norm_p (p := p), norm_nonneg (p : PadicAlgCl p), norm_nonneg (v : PadicAlgCl p)]

theorem p_mem_dom (L : Dom E) : (p : L.R) ∈ maximalIdeal L.R := by
  have := L.loc
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro h
  have h' : IsUnit (algebraMap (IntegerSubring₂ E) L.R p) := by simpa using h
  exact not_isUnit_prime_ints (isUnit_of_map_unit _ _ h')

theorem p_mem_mvPowerSeries (L : Dom E) (m : ℕ) : (p : MvPowerSeries (Fin m) L) ∈ maximalIdeal (MvPowerSeries (Fin m) L) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, map_natCast]
  exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 (p_mem_dom L)))

theorem free_lift_of {D : Setting p} {A : D.Cls} {S : D.K.Lev} (hSA : D.IsLevel A.set S) (hl : S.L1) (hsat : Sat S)
    (L : Dom E) (c : Cmp D.K n L) [ArtinSoluble.CA.IsCNL (U c S)] {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S)
    (hπ : Function.Surjective π)
    (ψ : D.K.G → U c S) (hψmul : ∀ g h, ψ (g * h) = ψ g * ψ h) (hψres : ∀ g, ψ g - 1 ∈ maximalIdeal (U c S))
    (hψcont : IsCont (U c S) ψ) (hψunr : ∀ g ∈ inertiaOff D.K.G S.set, ψ g = 1) (hψwild : ∀ (v : WildPrime D.K) (g : Dec v.1), ψ ↑g = 1) :
    ∃ Λ : D.K.G → MvPowerSeries (Fin m) L, (∀ g h, Λ (g * h) = Λ g * Λ h) ∧ IsCont (MvPowerSeries (Fin m) L) Λ ∧
      (∀ g, π (Λ g) = ψ g) ∧ (∀ g ∈ inertiaOff D.K.G S.set, Λ g = 1) ∧ ∀ (v : WildPrime D.K) (g : Dec v.1), Λ ↑g = 1 := by
  obtain ⟨a, ac, au, aw, aπ⟩ := lift_of_sat (p_mem_mvPowerSeries L m) (Setting.f1 D) hl (isDeep_of_level hSA) hsat π hπ ψ hψmul hψres hψcont hψunr
    (fun v w g hg => hψwild ⟨v, w⟩ ⟨g, hg⟩)
  exact ⟨a, fun g h => map_mul a g h, ac, aπ, au, fun v g => aw v.1 v.2 g g.2⟩

end ArtinAllFieldsProofs.FreeLiftOfSaturation
