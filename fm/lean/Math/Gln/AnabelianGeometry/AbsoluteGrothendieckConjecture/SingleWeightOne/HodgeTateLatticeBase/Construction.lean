import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.HodgeTateLatticeBase.Bound

namespace AbsoluteGrothendieck.MultivariableSenOperator.Base

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem padicInertia_eq_one_of_smul_eq (σ : padicInertiaSubgroup p) (hσ : ∀ x : ℂ_[p], σ • x = x) : σ = 1 :=
  Subtype.ext (padicAbsGalois_eq_one_of_forall_smul_eq (σ : padicAbsGaloisGroup p) hσ)

def baseOfHodgeTateLattice (e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
    (c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]) (up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p]))
    (hHT : isHodgeTateLatticeAction p e act c0 up) (N : ℕ) : W4Base p ℂ_[p] (padicInertiaSubgroup p) where
  norm_p := (rankOneBaseCp p).norm_p
  isom := (rankOneBaseCp p).isom
  G_compact := (rankOneBaseCp p).G_compact
  orbit_cont := (rankOneBaseCp p).orbit_cont
  ι := (rankOneBaseCp p).ι
  ι_cont := (rankOneBaseCp p).ι_cont
  C := ⊤
  C_closed := (rankOneBaseCp p).C_closed
  C_stable := (rankOneBaseCp p).C_stable
  F' := ⊤
  F'_closed := (rankOneBaseCp p).F'_closed
  C_le_F' := le_rfl
  F'_stable := (rankOneBaseCp p).F'_stable
  dense_alg := (rankOneBaseCp p).dense_alg
  galois := (rankOneBaseCp p).galois
  chi := (rankOneBaseCp p).chi
  chi_cont := (rankOneBaseCp p).chi_cont
  chi_cyc := (rankOneBaseCp p).chi_cyc
  chi_eq_one_of_fixes := (rankOneBaseCp p).chi_eq_one_of_fixes
  h := 1 + e
  act := act
  act_lat := hHT.1
  act_cont := hHT.2.1
  act_eq_self_of_fixes := by
    intro σ hσ a
    have h1 : σ = 1 := padicInertia_eq_one_of_smul_eq σ fun x => hσ x (Subfield.mem_top x)
    rw [h1, map_one]
    rfl
  d := 0
  e := e
  c := fun _ => c0
  c_cont := fun _ => hHT.2.2.1
  c_mem := fun _ _ => Subfield.mem_top _
  c_inj := fun a ha => hHT.2.2.2.2.1 a (ha 0)
  c_equiv := fun σ _ a => hHT.2.2.2.2.2.1 σ a
  up := up
  up_cont := hHT.2.2.2.1
  up_mem := fun _ _ => Subfield.mem_top _
  up_equiv := hHT.2.2.2.2.2.2.1
  ta := fun _ => 1
  K' := (rankOneBaseCp p).K'
  K'_closed := (rankOneBaseCp p).K'_closed
  K'_le_C := le_top
  K'_fix := (rankOneBaseCp p).K'_fix
  K'_discrete := (rankOneBaseCp p).K'_discrete
  vr := 1
  vr' := fun _ => (p : ℂ_[p]) ^ N
  varrho_mem := one_mem _
  vr'_mem := fun _ => pow_mem (natCast_mem _ p) N
  baseElementNeZero := one_ne_zero
  vr'_ne := fun _ => pow_ne_zero N (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  K'_res := (rankOneBaseCp p).K'_res
  KPrimeExtensionsTotallyRamified := (rankOneBaseCp p).KPrimeExtensionsTotallyRamified
  C_alg := fun _ _ => Subfield.mem_top _
  C_dense := (rankOneBaseCp p).C_dense
  C_algClosed := (rankOneBaseCp p).C_algClosed
  h_eq := by omega
  ht_indep := by
    intro lc lu _ _ hl
    obtain ⟨h1, h2⟩ := hHT.2.2.2.2.2.2.2 (lc 0) lu (fun a => by simpa using hl a)
    refine ⟨funext fun j => ?_, h2⟩
    obtain ⟨jv, hjv⟩ := j
    obtain rfl : jv = 0 := by omega
    exact h1
  galK := (rankOneBaseCp p).galK
  m2 := 0
  y := (rankOneBaseCp p).y
  y_ne := (rankOneBaseCp p).y_ne
  y_z := (rankOneBaseCp p).y_z
  pointCoordAlgebraic := (rankOneBaseCp p).pointCoordAlgebraic
  y_gauss := (rankOneBaseCp p).y_gauss
  y_indep := (rankOneBaseCp p).y_indep
  y_monomial := (rankOneBaseCp p).y_monomial
  y_monomialC := (rankOneBaseCp p).y_monomialC
  Ph0 := (rankOneBaseCp p).Ph0
  Ph0_closed := (rankOneBaseCp p).Ph0_closed
  Ph0_gen := (rankOneBaseCp p).Ph0_gen
  Ph0_dense := (rankOneBaseCp p).Ph0_dense
  H' := (rankOneBaseCp p).H'
  Hgen := (rankOneBaseCp p).Hgen
  HgenIsAlgebraic := (rankOneBaseCp p).HgenIsAlgebraic
  H'_eq := (rankOneBaseCp p).H'_eq
  H'_reg := (rankOneBaseCp p).H'_reg
  H'_fix := (rankOneBaseCp p).H'_fix
  H'_le_F' := le_top
  F'_dense := (rankOneBaseCp p).F'_dense
  F'_fin := (rankOneBaseCp p).F'_fin
  pointCoordMem := (rankOneBaseCp p).pointCoordMem
  auxiliary_zero_case := rfl
  tau_linearIndependent := (rankOneBaseCp p).tau_linearIndependent

end

end AbsoluteGrothendieck.MultivariableSenOperator.Base
