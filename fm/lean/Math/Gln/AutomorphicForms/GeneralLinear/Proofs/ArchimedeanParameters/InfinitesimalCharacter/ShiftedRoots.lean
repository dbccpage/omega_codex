import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticInduction.GlobalFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterInfinitesimalCharacter₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.ParameterBaseChange (ind_eq ind_congr ev_of)
open GeneralLinearForms.Proofs₂.QuadraticInductionParameterSum (multiset_map_finset_sum₂₇)

theorem roots_mul (f : ℕ) (z c : ℂ) (hc : c ≠ 0) : (nthRoots f z).map (· * c) = nthRoots f (z * c ^ f) := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp
  by_cases hz : z = 0
  · subst hz
    simp [nthRoots_zero_right]
  · have hn : ((f : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
    have h1 : (nthRoots f z).Nodup := nodup_roots (separable_X_pow_sub_C z hn hz)
    have h2 : (nthRoots f (z * c ^ f)).Nodup := nodup_roots (separable_X_pow_sub_C _ hn (mul_ne_zero hz (pow_ne_zero _ hc)))
    refine (Multiset.Nodup.ext (h1.map (mul_left_injective₀ hc)) h2).mpr fun x => ?_
    rw [mem_nthRoots hf, Multiset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_nthRoots hf] at hy
      rw [mul_pow, hy]
    · intro hx
      refine ⟨x * c⁻¹, ?_, by field_simp⟩
      rw [mem_nthRoots hf, mul_pow, hx, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc), mul_one]

theorem bind_mul (f : ℕ) (s : Multiset ℂ) (c : ℂ) (hc : c ≠ 0) : (s.bind (nthRoots f)).map (· * c) = (s.map (· * c ^ f)).bind (nthRoots f) := by
  rw [Multiset.map_bind, Multiset.bind_map]
  exact Multiset.bind_congr fun z _ => roots_mul f z c hc

theorem ind_mul {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (κ : Pl F → ℂ) (b : Sys K) (v : Pl F) (hκ : κ v ≠ 0) :
    (ind K b v).map (· * κ v) = ind K (fun w => (b w).map (· * characterBaseChange K κ w)) v := by
  have hinj : Function.Injective (Multiset.mapAddMonoidHom (fun z : ℂ => z * κ v)) := Multiset.map_injective (mul_left_injective₀ hκ)
  show Multiset.mapAddMonoidHom (fun z : ℂ => z * κ v) _ = _
  unfold ind
  rw [AddMonoidHom.map_finsum_of_injective _ hinj]
  refine finsum_congr fun w => ?_
  rw [AddMonoidHom.map_finsum_of_injective _ hinj]
  refine finsum_congr fun hw => ?_
  have hw' : w.under (𝓞 F) = v := hw
  have : characterBaseChange K κ w = κ v ^ w.asIdeal.inertiaDeg (𝓞 F) := by rw [characterBaseChange, hw']
  beta_reduce
  rw [this]
  exact bind_mul _ _ _ hκ

theorem ev_fin {α : Type} {P : α → Prop} (h : ∀ᶠ v in cofinite, P v) : ∃ B : Finset α, ∀ v ∉ B, P v := by
  have h' : {v | ¬ P v}.Finite := Filter.eventually_cofinite.1 h
  exact ⟨h'.toFinset, fun v hv => by_contra fun hn => hv (h'.mem_toFinset.2 hn)⟩

theorem rA_add_zero_pair (y : CharacterEntry) (c : ℂ) : rA ℂ (y + (0, c)) = rA ℂ y + c := by
  simp only [rA, Prod.fst_add, Prod.snd_add, add_zero]; ring
theorem rB_add_zero_mk (y : CharacterEntry) (c : ℂ) : rB ℂ (y + (0, c)) = rB ℂ y + c := by
  simp only [rB, Prod.fst_add, Prod.snd_add, add_zero]; ring

theorem lsL (l : List CharacterEntry) (c x : ℂ) : ((l.map fun y => y + (0, c) : List CharacterEntry) : Multiset CharacterEntry).map (fun y => y.2 + x) = ((l : Multiset CharacterEntry).map fun y => y.2 + x).map (· + c) := by
  simp only [← Multiset.map_coe, Multiset.map_map, Function.comp, Prod.snd_add, add_right_comm]

theorem lsR (l : List CharacterEntry) (c : ℂ) : ((l.map fun y => y + (0, c) : List CharacterEntry) : Multiset CharacterEntry).map (rA ℂ) + ((l.map fun y => y + (0, c) : List CharacterEntry) : Multiset CharacterEntry).map (rB ℂ) =
    ((l : Multiset CharacterEntry).map (rA ℂ) + (l : Multiset CharacterEntry).map (rB ℂ)).map (· + c) := by
  simp only [← Multiset.map_coe, Multiset.map_map, Function.comp, rA_add_zero_pair, rB_add_zero_mk, Multiset.map_add]

end GeneralLinearForms.Proofs₂.ParameterInfinitesimalCharacter₂
