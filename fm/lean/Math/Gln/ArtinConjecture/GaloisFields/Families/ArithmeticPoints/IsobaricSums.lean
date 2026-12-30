import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.QuadraticRelation
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.InvariantForms
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.NonabelianDescent
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckePointsOverArithmetic
open ArtinGalois.Fam ArtinGalois.Fam.HeckePolysInterpolate ArtinGalois.Fam.HeckePointsOverArithmetic
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

variable {B : Base}

theorem card_eq_rank_of_isobaric_satake {K : Fld} [NumberField K] (S : RamanujanSelberg.RealIsobaricSum K) {w : RamanujanSelberg.Pl K} {a : Multiset ℂ} (h : S.HasIsobaricSatakeParameters w a) :
    Multiset.card a = S.rank := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [RamanujanSelberg.RealIsobaricSum.rank, Multiset.card_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Multiset.card_map, (hb i).1]

theorem isobaric_satake_unique₂ {K : Fld} [NumberField K] (S : RamanujanSelberg.RealIsobaricSum K) (hne : ∀ i, (S.f i).φ ≠ 0) {w : RamanujanSelberg.Pl K}
    {a a' : Multiset ℂ} (h : S.HasIsobaricSatakeParameters w a) (h' : S.HasIsobaricSatakeParameters w a') : a = a' := by
  obtain ⟨b, hb, rfl⟩ := h
  obtain ⟨b', hb', rfl⟩ := h'
  have : b = b' := funext fun i => ArtinGaloisProofs.HeckePolysInterpolate.sat_unique w _ (hne i) (hb i) (hb' i)
  rw [this]

theorem isobaric_satake_iff_of_one_member {K : Fld} [NumberField K] (S : RamanujanSelberg.RealIsobaricSum K) (hr : S.r = 1) (hx : ∀ i, S.x i = 0) (w : RamanujanSelberg.Pl K)
    (a : Multiset ℂ) : S.HasIsobaricSatakeParameters w a ↔ RamanujanSelberg.Sat w (S.f ⟨0, by omega⟩).φ a := by
  have hall : ∀ i : Fin S.r, i = ⟨0, by omega⟩ := fun i => Fin.ext (by have := i.2; omega)
  have hsum : ∀ b : Fin S.r → Multiset ℂ, (∑ i, (b i).map fun z : ℂ => z * ((RamanujanSelberg.q w ^ (-S.x i) : ℝ) : ℂ)) =
      b ⟨0, by omega⟩ := by
    intro b
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi => absurd (hall i) hi) (fun h => absurd (Finset.mem_univ _) h)]
    rw [hx, neg_zero, Real.rpow_zero, Complex.ofReal_one]
    simp
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [hsum]; exact hb _
  · intro h
    refine ⟨fun _ => a, fun i => by rw [hall i]; exact h, ?_⟩
    rw [hsum]

theorem p_finite (K : Fld) [NumberField K] : {w : RamanujanSelberg.Pl K | (B.p : 𝓞 K) ∈ w.asIdeal}.Finite := by
  have h0 : Ideal.span {(B.p : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast B.fp.out.ne_zero
  exact (Ideal.finite_factors h0).subset fun w hw =>
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw)

theorem not_p_of_lies {K K' : Fld} [NumberField K] [NumberField K'] {P : Ideal Zb} {w' : RamanujanSelberg.Pl K'} {w : RamanujanSelberg.Pl K}
    (h' : Lies P w') (h : Lies P w) (hw : (B.p : 𝓞 K) ∉ w.asIdeal) : (B.p : 𝓞 K') ∉ w'.asIdeal := by
  intro hp
  rw [← h'.2, Ideal.mem_comap, map_natCast] at hp
  exact hw (by rw [← h.2, Ideal.mem_comap, map_natCast]; exact hp)

end ArtinGaloisProofs.HeckePointsOverArithmetic
