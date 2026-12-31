import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.TwistingCharacter
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.TwistInvariants
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
namespace ArtinSoluble.X.A12
open Filter TwistingCharacter ArtinGalois.AutomorphicAnalyticInputs ArtinGaloisProofs.EpsilonGammaBounds

theorem twA (cd : ConductorInfCharCompat) (ct : TensorConductorInequality) : ArtinGalois.AsaiFamilyMasses.AsaiSignTwistExists := by
  intro k _ _ k' L K _ _ hS T _ hk
  obtain ⟨ξ, z, u, un, hz, z0, hu, ae⟩ := exists_char hk
  obtain ⟨χ, c⟩ := exists_form un one_pos
  have one (f : RamanujanSelberg.Form k) := (one_le_cF f).trans (finite_conductor_le_cond f)
  have fin := eventually_cofinite.1 ((Subtype.val_injective (p := ArtinGalois.PW.Chosen)).tendsto_cofinite.eventually ae)
  refine ⟨fun v => u v.1, fin.toFinset, fun R => ⟨ArtinGalois.AutomorphicAnalyticInputs.cond χ ^ R, fun π le => ?_⟩⟩
  obtain ⟨P, uP, h⟩ := exists_cusp π.out.2.1
  obtain ⟨g, hg⟩ := exists_form (uP.tw un) π.out.1.pos
  have N : IsNormalizedForm g := ⟨hg.sph, by
    have := π.out.2.2
    simp only [h.inf cd uP] at this
    simp [hg.inf cd (uP.tw un), Z.Form.FC.inf_tw P (hz _), card_inf', Finset.sum_add_distrib, this, ← Finset.mul_sum, z0]⟩
  obtain ⟨π', h'⟩ : ∃ π' : ArtinGalois.PW.Form k, IsRepresentationOf π'.out.1 (P.tw ξ) :=
    ⟨⟦⟨g, N⟩⟧, hg.near (Subtype.prop (p := IsNormalizedForm) _).1 (Quotient.mk_out (s := ArtinGalois.PW.near) ⟨g, N⟩)⟩
  refine ⟨π', h'.rank, (h.cond_tw h' cd ct c uP un).trans ?_, fun p n => ?_⟩
  · rw [mul_comm]
    exact mul_le_mul (pow_le_pow_right₀ (one χ) le) (Real.self_le_rpow_of_one_le (one _) (one_le_pow₀ (one χ)))
      (zero_le_one.trans (one _)) (zero_le_one.trans (one_le_pow₀ (one χ)))
  obtain ⟨a, b, i, s⟩ := not_not.1 (mt fin.mem_toFinset.2 n)
  rw [← ArtinGaloisProofs.g1true.conjOf_eq] at b i s
  change ArtinGalois.PW.normalizedPowerSumDatum π'.out.1 p = _ * ArtinGalois.PW.normalizedPowerSumDatum π.out.1 p
  rw [ArtinGalois.PW.normalizedPowerSumDatum, ArtinGalois.PW.normalizedPowerSumDatum, h.roots_tw h' (w := ArtinGalois.PW.wOf p) (by unfold ArtinGalois.PW.wOf; split_ifs; exacts [b, a])
    (m := ArtinGalois.AW.Places.deg p) (PNat.ne_zero _), mul_div_assoc, hu]
  congr 2
  unfold ArtinGalois.PW.wOf
  by_cases e : p.1.2.1 = true
  · rw [if_pos e, if_pos e, if_pos (show (ArtinGalois.PW.places k).split (ArtinGalois.AW.Places.pl p) from p.2 e)]
    exact (eq_inv_of_mul_eq_one_right s).trans (Circle.coe_inv_eq_conj _)
  rw [if_neg e, if_neg e]
  split_ifs with sp
  exacts [rfl, i (not_not.1 sp)]

theorem asai_twist_exchange : ArtinGalois.BaseChangeLemmaOfInputs.NTwA := fun _ t => twA t.conductorInfCharCompat₂

end ArtinSoluble.X.A12
