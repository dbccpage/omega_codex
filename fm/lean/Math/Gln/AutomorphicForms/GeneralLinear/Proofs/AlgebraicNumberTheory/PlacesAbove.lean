import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain

noncomputable section
namespace GeneralLinearForms.Proofs₂.PlacesAbove₅
open GeneralLinearForms.SatakeSystemBackground RamanujanSelberg

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k']

theorem finite_over (S : Finset (Pl k)) : {w : Pl k' | w.under (𝓞 k) ∈ S}.Finite := by
  have hU : (⋃ v ∈ S, (v.asIdeal.primesOver (𝓞 k'))).Finite :=
    Set.Finite.biUnion S.finite_toSet fun v _ => IsDedekindDomain.primesOver_finite _ _
  refine (hU.preimage (f := fun w : Pl k' => w.asIdeal) ?_).subset ?_
  · intro x _ y _ h
    exact HeightOneSpectrum.ext h
  · intro w hw
    simp only [Set.mem_preimage, Set.mem_iUnion]
    refine ⟨_, hw, w.isPrime, ?_⟩
    rw [HeightOneSpectrum.under_asIdeal]
    infer_instance

theorem exists_over (v : Pl k) : ∃ w : Pl k', w.under (𝓞 k) = v := by
  obtain ⟨P, hPm, hP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 k') v.asIdeal
  refine ⟨⟨P, hPm.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, ?_⟩
  ext1
  rw [HeightOneSpectrum.under_asIdeal]
  exact (Ideal.over_def P v.asIdeal).symm

theorem norm_pow (w : Pl k') :
    0 < w.asIdeal.inertiaDeg (𝓞 k) ∧ q w = q (w.under (𝓞 k)) ^ w.asIdeal.inertiaDeg (𝓞 k) := by
  refine ⟨Ideal.inertiaDeg_pos _ _, ?_⟩
  simp only [q, HeightOneSpectrum.under_asIdeal]
  rw [← Ideal.absNorm_pow_inertiaDeg (w.asIdeal.under (𝓞 k)) w.asIdeal]
  push_cast
  rfl

end

theorem main : GeneralLinearForms.NumberFieldPlaces.St_up := by
  intro k k' _ _ _ _ _
  refine ⟨fun S => ⟨(finite_over S).toFinset, fun w => by simp⟩, exists_over, norm_pow⟩

end GeneralLinearForms.Proofs₂.PlacesAbove₅
