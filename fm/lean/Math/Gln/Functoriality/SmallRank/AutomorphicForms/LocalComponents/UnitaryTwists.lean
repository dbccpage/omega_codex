import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k] {n : ℕ}
theorem tw_mul (π : Cusp k (Fin n)) (η η' : Hecke k) : (π.tw η).tw η' = π.tw (η.mul η') := Subtype.ext (by
  rw [Cusp.tw_val, Cusp.tw_val, Cusp.tw_val, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => funext fun g => ?_
  simp only [LinearMap.comp_apply, mulFn, LinearMap.coe_mk, AddHom.coe_mk, Hecke.mul]
  rw [MonoidHom.mul_apply, Units.val_mul]; ring)
theorem isobaricTwist_isobaricTwist (η η' : Hecke k) (A : Isob k) : twI η' (twI η A) = twI (η.mul η') A := by
  rw [twI, twI, twI, Multiset.map_map]
  exact Multiset.map_congr rfl fun π _ => by
    show cf ((π.f.tw η).tw η') π.2 = cf (π.f.tw (η.mul η')) π.2
    rw [tw_mul]
theorem twAbs_add (π : Cusp k (Fin n)) (a b : ℂ) : (π.twAbs a).twAbs b = π.twAbs (a + b) := by
  rw [Cusp.twAbs_eq, Cusp.twAbs_eq, Cusp.twAbs_eq, tw_mul]
  congr 1
  refine Hecke.ext' fun x => ?_
  show (abI x : ℂ) ^ a * (abI x : ℂ) ^ b = (abI x : ℂ) ^ (a + b)
  rw [Complex.cpow_add _ _ (idelicNorm_ne_zero x)]
theorem twAbs_zero (π : Cusp k (Fin n)) : π.twAbs 0 = π := by
  rw [Cusp.twAbs_eq]
  refine Cusp.tw_triv π fun x => Units.ext ?_
  show (abI x : ℂ) ^ (0 : ℂ) = 1
  simp
theorem exists_unitary_twAbs (π : Cusp k (Fin n)) (hn : 0 < n) :
    ∃ (x : ℝ) (u : Cusp k (Fin n)), u.Unitary ∧ π = u.twAbs x := by
  obtain ⟨x, hx⟩ := (LocalCoefficients.cusps k n π).2.2.2.2.2.2 hn
  refine ⟨-x, _, hx, ?_⟩
  rw [twAbs_add]; push_cast; rw [add_neg_cancel, twAbs_zero]
end BaseChangeAndInduction.CuspFormLocalComponents₂
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions
variable {k : Fld} [NumberField k] {n m : ℕ}
theorem dual_twAbs (σ : Cusp k (Fin n)) (z : ℂ) : (σ.twAbs z).dual = σ.dual.twAbs (-z) := Subtype.ext (by
  rw [Cusp.dual_val, Cusp.twAbs_eq, Cusp.twAbs_eq, Cusp.tw_val, Cusp.tw_val, Cusp.dual_val, ← Submodule.map_comp,
    ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => funext fun g => ?_
  simp only [LinearMap.comp_apply, LinearMap.funLeft_apply, mulFn, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  show (abI (adelicDet (adelicOuterInvolution g)) : ℂ) ^ z = (abI (adelicDet g) : ℂ) ^ (-z)
  rw [adelicDet_adelicOuterInvolution, ideleNorm_inv, Complex.ofReal_inv, Complex.cpow_neg, Complex.inv_cpow]
  rw [Complex.arg_ofReal_of_nonneg (ideleNorm_pos₂ _).le]; exact Real.pi_ne_zero.symm)
theorem not_twistDual_dual {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} (h : ∀ t, ¬ RankinSelbergTheory.Du π π' t) (t : ℝ) :
    ¬ RankinSelbergTheory.Du π.dual π'.dual t := by
  rintro ⟨rfl, e⟩
  refine h (-t) ⟨rfl, ?_⟩
  have e' := congrArg Cusp.dual e
  simp only at e'
  rw [dual_twAbs, Cusp.dual_dual, Cusp.dual_dual] at e'
  simp only
  convert e' using 2
  push_cast; ring
end BaseChangeAndInduction.CuspFormLocalComponents₂
end
end
