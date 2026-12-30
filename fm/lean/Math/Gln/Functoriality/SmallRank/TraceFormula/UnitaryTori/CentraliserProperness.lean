import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.EllipticCMAlgebra
import Gln.Functoriality.SmallRank.TraceFormula.ConjugationProperness.Reduction
open scoped NumberField TensorProduct Topology Classical
open NumberField AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryTorusNorm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
theorem CMFieldProductDecomposition.Ju_star_of_torF {γ : 𝔅ˣ} (T : CMFieldProductDecomposition (E := E) (N := N) γ) {z : FiniteAdelicUnits₃ E 𝔅} (hz : star (rat (E := E) γ) * z * rat γ = z)
    (s : (ProductFiniteAdeles T.K)ˣ) : star (T.AdelicTorusUnitsHom s) * z * T.AdelicTorusUnitsHom s = z * T.AdelicTorusUnitsHom (ConjugateNormHom T.K s) := by
  have e := T.j_star (congrArg Units.val hz) s.val
  refine Units.ext ?_
  change star (T.j s.val) * z.val * T.j s.val = z.val * T.j (componentwiseAdelicConjugation T.K s.val * s.val)
  rw [e, map_mul, mul_assoc]
theorem torPrp (hN : 0 < N) : ConjugationProperness.TorusOrbitProper A := by
  intro δ γ hr he hδ
  obtain ⟨T⟩ := exTorF A hN hr he
  have hz0 : star γ * δ * γ = δ := by
    have : star γ * δ = δ * γ⁻¹ := by rw [← hδ]; group
    rw [this]; group
  have hz : star (rat (E := E) γ) * rat δ * rat γ = rat δ := by rw [← ConjugationProperness.rat_star, ← map_mul, ← map_mul, hz0]
  have key := T.Ju_star_of_torF hz
  refine ⟨fun Q hQ => ?_, ?_⟩
  · have hQ1 : IsCompact (T.AdelicTorusUnitsHom ⁻¹' (((rat (E := E) δ)⁻¹ * ·) '' Q)) :=
      T.isCompact_preimage_Ju (hQ.image (continuous_const.mul continuous_id))
    obtain ⟨Q2, hQ2, h2⟩ := nrm_cpt (ConjugateNormHom T.K) (IntegralUnitIdeles T.K) isOpen_WU isCompact_WU exists_ker_mul_integralUnitIdeles hQ1
    refine ⟨T.AdelicTorusUnitsHom '' Q2, hQ2.image T.continuous_Ju, fun k hk => ?_⟩
    obtain ⟨hk1, hk2⟩ := hk
    obtain ⟨s, rfl⟩ := T.Ju_surjective_of_regular A hN hr (Subgroup.mem_centralizer_singleton_iff.1 hk1)
    have hs : ConjugateNormHom T.K s ∈ T.AdelicTorusUnitsHom ⁻¹' (((rat (E := E) δ)⁻¹ * ·) '' Q) := ⟨_, hk2, by rw [key]; exact inv_mul_cancel_left _ _⟩
    obtain ⟨t, ht, q, hq, rfl⟩ := h2 s hs
    refine ⟨⟨T.AdelicTorusUnitsHom t, Subgroup.mem_inf.2 ⟨?_, Subgroup.mem_centralizer_singleton_iff.2 (T.commute_Ju_rat t)⟩⟩, T.AdelicTorusUnitsHom q, ⟨q, hq, rfl⟩,
      map_mul _ _ _⟩
    change star (T.AdelicTorusUnitsHom t) * rat δ * T.AdelicTorusUnitsHom t = rat δ
    rw [key, MonoidHom.mem_ker.1 ht, map_one, mul_one]
  · obtain ⟨Qc, hQc, hc⟩ := conjugateNormHom_ker_cocompact (K := T.K)
    refine ⟨T.AdelicTorusUnitsHom '' Qc, hQc.image T.continuous_Ju, fun s hs => ?_⟩
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hs
    obtain ⟨u, rfl⟩ := T.Ju_surjective_of_regular A hN hr (Subgroup.mem_centralizer_singleton_iff.1 h2)
    have hu : u ∈ (ConjugateNormHom T.K).ker := by
      have e : star (T.AdelicTorusUnitsHom u) * rat δ * T.AdelicTorusUnitsHom u = rat δ := h1
      rw [key] at e
      exact MonoidHom.mem_ker.2 (T.injective_Ju ((mul_eq_left.1 e).trans (map_one _).symm))
    obtain ⟨t, ht, q, hq, rfl⟩ := hc u hu
    refine ⟨Units.map T.ι.toRingHom.toMonoidHom t, Subgroup.mem_inf.2 ⟨?_, ?_⟩, T.AdelicTorusUnitsHom q, ⟨q, hq, rfl⟩, by
      rw [T.rat_eq_Ju, map_mul]⟩
    · refine Units.ext ?_
      change star (T.ι t.val) * δ.val * T.ι t.val = δ.val
      have e := T.bar (AlgHom.id E 𝔅) (fun _ => rfl) (z := δ.val) (congrArg Units.val hz0) t.val
      change star (T.ι t.val) * δ.val = δ.val * T.ι (star t.val) at e
      rw [e, mul_assoc, ← map_mul, ht, map_one, mul_one]
    · refine Subgroup.mem_centralizer_singleton_iff.2 (Units.ext ?_)
      change T.ι t.val * γ.val = γ.val * T.ι t.val
      rw [← T.hg]
      exact (Commute.all t.val T.g).map T.ι
theorem twistedConj_on_centralizer_of_elliptic : ConjugationProperness.MatrixTorusProper := fun _ _ _ _ _ _ _ _ _ _ _ _ A _ _ _ _ => torPrp A (by omega)
end UnitaryBaseChange.UnitaryTorusNorm
