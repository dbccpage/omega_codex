import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.LeafData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.MultiplicativeFormalGroup.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.Radii
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.FormalGroupTaylorMap.BaseInvariantDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.FormalGroupTaylorMap.BinomialCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionIdentities.DerivationCompatibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.Frobenius
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.TateAlgebraImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.SpectralNormBound

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps
  AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def integralCoordinate (a : padicRationalSpace p 1) : ℤ_[p] := if h : ‖a 0‖ ≤ 1 then ⟨a 0, h⟩ else 0

theorem integralCoordinate_coe (a : padicRationalSpace p 1) (h : ‖a 0‖ ≤ 1) : ((integralCoordinate a : ℤ_[p]) : ℚ_[p]) = a 0 := by
  simp [integralCoordinate, h]

theorem integralCoordinate_zero : integralCoordinate (0 : padicRationalSpace p 1) = 0 := by
  apply Subtype.ext
  rw [integralCoordinate_coe _ (by simp)]
  simp

theorem integralCoordinate_add (a b : padicRationalSpace p 1) (ha : ‖a 0‖ ≤ 1) (hb : ‖b 0‖ ≤ 1) :
    integralCoordinate (a + b) = integralCoordinate a + integralCoordinate b := by
  have hab : ‖(a + b) 0‖ ≤ 1 := by
    rw [Pi.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  apply Subtype.ext
  rw [integralCoordinate_coe _ hab, PadicInt.coe_add, integralCoordinate_coe _ ha, integralCoordinate_coe _ hb, Pi.add_apply]

theorem integralCoordinate_mul (c : ℤ_[p]) (a b : padicRationalSpace p 1) (ha : ‖a 0‖ ≤ 1)
    (hb : b 0 = (c : ℚ_[p]) * a 0) : integralCoordinate b = c * integralCoordinate a := by
  have hb1 : ‖b 0‖ ≤ 1 := by
    rw [hb, ← integralCoordinate_coe a ha, ← PadicInt.coe_mul]
    exact (c * integralCoordinate a).2
  apply Subtype.ext
  rw [integralCoordinate_coe _ hb1, PadicInt.coe_mul, integralCoordinate_coe _ ha, hb]

theorem norm_le_one_of_mem_lat_zero (P : discreteValuedGaloisData p Cp G) (a : padicRationalSpace p 1) (ha : a ∈ (rankOneBase P).lat 0) :
    ‖a 0‖ ≤ 1 := by
  have := ha ⟨0, Nat.zero_lt_one⟩
  rw [pow_zero] at this
  exact this

def binomialUnit (P : discreteValuedGaloisData p Cp G) (a : padicRationalSpace p 1) : MvPowerSeries (Fin 1) Cp :=
  padicBinomialSeries₂ (rankOneBase P).ι (integralCoordinate a)

theorem binomialUnit_zero (P : discreteValuedGaloisData p Cp G) : binomialUnit P 0 = 1 := by
  unfold binomialUnit
  rw [integralCoordinate_zero, padicBinomialSeries_zero]

theorem binomialUnit_add (P : discreteValuedGaloisData p Cp G) (a b : padicRationalSpace p 1) (ha : ‖a 0‖ ≤ 1) (hb : ‖b 0‖ ≤ 1) :
    binomialUnit P (a + b) = binomialUnit P a * binomialUnit P b := by
  unfold binomialUnit
  rw [integralCoordinate_add a b ha hb, padicBinomialSeries_add]

theorem subst_mulFormalPSeries_binomialUnit (P : discreteValuedGaloisData p Cp G) (a : padicRationalSpace p 1) (ha : ‖a 0‖ ≤ 1) :
    subst (mulFormalPSeries (Cp := Cp) p) (binomialUnit P a) = binomialUnit P ((p : ℚ_[p]) • a) := by
  unfold binomialUnit
  rw [subst_mulFormalPSeries_binomial]
  congr 1
  exact (integralCoordinate_mul _ a _ ha (by simp)).symm

theorem mulInvariantDerivation_binomialUnit (P : discreteValuedGaloisData p Cp G) (a : padicRationalSpace p 1) (ha : ‖a 0‖ ≤ 1) :
    mulInvariantDerivation (binomialUnit P a) = C ((rankOneBase P).be a) * binomialUnit P a := by
  unfold binomialUnit
  rw [mulInvariantDerivation_binomial, rankOneBase_ι, integralCoordinate_coe a ha, rankOneBase_be]

theorem multiplicativePSeries_eq_mulFormalPSeries (P : discreteValuedGaloisData p Cp G) : multiplicativePSeries (rankOneBase P) = mulFormalPSeries (Cp := Cp) p := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem mapσ_bin (P : discreteValuedGaloisData p Cp G) (σ : G) (c : ℤ_[p]) :
    map (MulSemiringAction.toRingHom G Cp σ) (padicBinomialSeries₂ (rankOneBase P).ι c) = padicBinomialSeries₂ (rankOneBase P).ι c := by
  ext I
  rw [coeff_map, coeff_padicBinomialSeries, MulSemiringAction.toRingHom_apply, ι_fix]

theorem formalActionOnSeries_X (P : discreteValuedGaloisData p Cp G) (σ : G) (i : Fin 1) :
    formalActionOnSeries P σ (X i) = padicBinomialSeries₂ (rankOneBase P).ι ((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
  rw [formalActionOnSeries_apply, map_X, subst_X (hasSubst_padicBinomialSeries_sub_one _ _)]

theorem formalActionOnSeries_eq_subst (P : discreteValuedGaloisData p Cp G) (σ : G) (f : MvPowerSeries (Fin 1) Cp) :
    formalActionOnSeries P σ f = MvPowerSeries.subst (fun i => formalActionOnSeries P σ (MvPowerSeries.X i))
      ((fun I => σ • MvPowerSeries.coeff I f : MvPowerSeries (Fin 1) Cp)) := by
  simp_rw [formalActionOnSeries_X]
  rw [formalActionOnSeries_apply]
  rfl

theorem formalActionOnSeries_binomialUnit (P : discreteValuedGaloisData p Cp G) (σ : G) (a : padicRationalSpace p 1) (ha : ‖a 0‖ ≤ 1) :
    formalActionOnSeries P σ (binomialUnit P a) = binomialUnit P ((rankOneBase P).act σ a) := by
  unfold binomialUnit
  rw [formalActionOnSeries_apply, mapσ_bin, subst_padicBinomialSeries, mul_comm]
  congr 1
  exact (integralCoordinate_mul _ a _ ha (rankOneBase_act P σ a ⟨0, Nat.zero_lt_one⟩)).symm

theorem map_mulFormalPSeries (σ : G) :
    (fun i => (mulFormalPSeries (Cp := Cp) p i).map (MulSemiringAction.toRingHom G Cp σ)) =
      mulFormalPSeries (Cp := Cp) p := by
  funext i
  show ((1 + X 0) ^ p - 1 : MvPowerSeries (Fin 1) Cp).map _ = (1 + X 0) ^ p - 1
  rw [map_sub, map_pow, map_add, map_one, map_X]

theorem subst_binomial_sub_one_mulFormalPSeries (P : discreteValuedGaloisData p Cp G) (c : ℤ_[p]) :
    (fun s : Fin 1 => subst (fun _ : Fin 1 => padicBinomialSeries₂ (rankOneBase P).ι c - 1) (mulFormalPSeries (Cp := Cp) p s)) =
      fun _ => padicBinomialSeries₂ (rankOneBase P).ι ((p : ℤ_[p]) * c) - 1 := by
  funext s
  show subst _ ((1 + X 0) ^ p - 1 : MvPowerSeries (Fin 1) Cp) = _
  rw [← coe_substAlgHom (hasSubst_padicBinomialSeries_sub_one _ _), map_sub, map_pow, map_add, map_one,
    MvPowerSeries.substAlgHom_X, add_sub_cancel, padicBinomialSeries_pow]

theorem subst_mulFormalPSeries_binomial_sub_one (P : discreteValuedGaloisData p Cp G) (c : ℤ_[p]) :
    (fun _ : Fin 1 => subst (mulFormalPSeries (Cp := Cp) p) (padicBinomialSeries₂ (rankOneBase P).ι c - 1)) =
      fun _ => padicBinomialSeries₂ (rankOneBase P).ι ((p : ℤ_[p]) * c) - 1 := by
  funext s
  rw [← coe_substAlgHom (mulFormalPSeries_hasSubst p), map_sub, map_one, coe_substAlgHom, subst_mulFormalPSeries_binomial]

theorem formalActionOnSeries_subst_mulFormalPSeries (P : discreteValuedGaloisData p Cp G) (σ : G) (f : MvPowerSeries (Fin 1) Cp) :
    formalActionOnSeries P σ (subst (mulFormalPSeries (Cp := Cp) p) f) =
      subst (mulFormalPSeries (Cp := Cp) p) (formalActionOnSeries P σ f) := by
  rw [formalActionOnSeries_apply, formalActionOnSeries_apply, map_subst (mulFormalPSeries_hasSubst p), map_mulFormalPSeries,
    subst_comp_subst_apply (mulFormalPSeries_hasSubst p) (hasSubst_padicBinomialSeries_sub_one _ _),
    subst_comp_subst_apply (hasSubst_padicBinomialSeries_sub_one _ _) (mulFormalPSeries_hasSubst p), subst_binomial_sub_one_mulFormalPSeries, subst_mulFormalPSeries_binomial_sub_one]

theorem levelRestriction_mem_tateAlgebraEqualRadius (P : discreteValuedGaloisData p Cp G) (hp3 : 3 ≤ p) (n : ℕ) (x : (rankOneBase P).Ainf)
    (hx : x ∈ (rankOneBase P).A n ⊤) : levelRestriction P n x ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n) :=
  levelRestriction_mem P hp3 n x hx

structure leafSectionData (P : discreteValuedGaloisData p Cp G) (K : rankOneKummerData P) where
  jt : ℕ → MvPowerSeries (Fin (rankOneBase P).g) Cp → (rankOneBase P).Ainf
  levelRestriction_mem₂ : ∀ n, ∀ f ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n), jt n f ∈ (rankOneBase P).A n ⊤
  jt_add : ∀ n, ∀ f ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n),
    ∀ f' ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n), jt n (f + f') = jt n f + jt n f'
  jt_mul : ∀ n, ∀ f ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n),
    ∀ f' ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n), jt n (f * f') = jt n f * jt n f'
  jt_C : ∀ n, ∀ c : Cp, jt n (MvPowerSeries.C c) = (rankOneBase P).mono 0 (MvPowerSeries.C c)
  levelRestriction_integral : ∀ n (f : (rankOneBase P).integralPowerSeries),
    jt n f = ((rankOneLeafData P K).j n (Nat.zero_le n) f : (rankOneBase P).Ainf)
  levelRestriction_unit : ∀ n, ∀ a ∈ (rankOneBase P).lat 0,
    jt n (binomialUnit P a) = (rankOneBase P).mono (((p : ℚ_[p]) ^ n)⁻¹ • a) 1
  levelRestriction_leafCoord : ∀ n, jt n mulFormalLog =
    (rankOneBase P).mono 0 (MvPowerSeries.C (((p : Cp) ^ n)⁻¹) * MvPowerSeries.X 0)
  levelRestriction_mulP : ∀ n, ∀ f ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n),
    jt (n + 1) (MvPowerSeries.subst (rankOneLeafData P K).pp f) = jt n f
  levelRestriction_norm : ∀ n, ∀ f ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n),
    (rankOneBase P).snorm (jt n f) ≤ polyradiusGaussNorm (fun _ : Fin (rankOneBase P).g => levelRadius p n) f
  jt_act : ∀ n (σ : G), ∀ f ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n),
    ainfAction (rankOneBase P) σ (jt n f) = jt n (formalActionOnSeries P σ f)
  levelRestriction_leafDeriv : ∀ n, ∀ f ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n),
    jt n (mulInvariantDerivation f) = ainfDerivation (rankOneBase P) n (jt n f)
  k_mem : ∀ n, ∀ x ∈ (rankOneBase P).A n ⊤, levelRestriction P n x ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n)
  k_norm : ∀ n, ∀ x ∈ (rankOneBase P).A n ⊤,
    polyradiusGaussNorm (fun _ : Fin (rankOneBase P).g => levelRadius p n) (levelRestriction P n x) ≤ (rankOneBase P).snorm x
  k_levelRestriction : ∀ n, ∀ f ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n), levelRestriction P n (jt n f) = f
  k_inj : ∀ n, ∀ x ∈ (rankOneBase P).A n ⊤, levelRestriction P n x = 0 → x = 0

structure reducedLeafSectionData (P : discreteValuedGaloisData p Cp G) (K : rankOneKummerData P) where
  jt : ℕ → MvPowerSeries (Fin (rankOneBase P).g) Cp → (rankOneBase P).Ainf
  levelRestriction_mem₂ : ∀ n, ∀ f ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n), jt n f ∈ (rankOneBase P).A n ⊤
  jt_add : ∀ n, ∀ f ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n),
    ∀ f' ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n), jt n (f + f') = jt n f + jt n f'
  jt_mul : ∀ n, ∀ f ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n),
    ∀ f' ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n), jt n (f * f') = jt n f * jt n f'
  jt_C : ∀ n, ∀ c : Cp, jt n (MvPowerSeries.C c) = (rankOneBase P).mono 0 (MvPowerSeries.C c)
  levelRestriction_integral : ∀ n (f : (rankOneBase P).integralPowerSeries),
    jt n f = ((rankOneLeafData P K).j n (Nat.zero_le n) f : (rankOneBase P).Ainf)
  levelRestriction_unit : ∀ n, ∀ a ∈ (rankOneBase P).lat 0,
    jt n (binomialUnit P a) = (rankOneBase P).mono (((p : ℚ_[p]) ^ n)⁻¹ • a) 1
  levelRestriction_leafCoord : ∀ n, jt n mulFormalLog =
    (rankOneBase P).mono 0 (MvPowerSeries.C (((p : Cp) ^ n)⁻¹) * MvPowerSeries.X 0)
  levelRestriction_mulP : ∀ n, ∀ f ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n),
    jt (n + 1) (MvPowerSeries.subst (rankOneLeafData P K).pp f) = jt n f
  levelRestriction_norm : ∀ n, ∀ f ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n),
    (rankOneBase P).snorm (jt n f) ≤ polyradiusGaussNorm (fun _ : Fin (rankOneBase P).g => levelRadius p n) f
  jt_act : ∀ n (σ : G), ∀ f ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n),
    ainfAction (rankOneBase P) σ (jt n f) = jt n (formalActionOnSeries P σ f)
  levelRestriction_leafDeriv : ∀ n, ∀ f ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n),
    jt n (mulInvariantDerivation f) = ainfDerivation (rankOneBase P) n (jt n f)
  k_levelRestriction : ∀ n, ∀ f ∈ tateAlgebraEqualRadius Cp (rankOneBase P).g (levelRadius p n), levelRestriction P n (jt n f) = f
  k_inj : ∀ n, ∀ x ∈ (rankOneBase P).A n ⊤, levelRestriction P n x = 0 → x = 0

def reducedLeafSectionData.toTail2 {P : discreteValuedGaloisData p Cp G} {K : rankOneKummerData P} (hp3 : 3 ≤ p)
    (T : reducedLeafSectionData P K) : leafSectionData P K where
  jt := T.jt
  levelRestriction_mem₂ := T.levelRestriction_mem₂
  jt_add := T.jt_add
  jt_mul := T.jt_mul
  jt_C := T.jt_C
  levelRestriction_integral := T.levelRestriction_integral
  levelRestriction_unit := T.levelRestriction_unit
  levelRestriction_leafCoord := T.levelRestriction_leafCoord
  levelRestriction_mulP := T.levelRestriction_mulP
  levelRestriction_norm := T.levelRestriction_norm
  jt_act := T.jt_act
  levelRestriction_leafDeriv := T.levelRestriction_leafDeriv
  k_levelRestriction := T.k_levelRestriction
  k_inj := T.k_inj
  k_mem := fun n x hx => levelRestriction_mem P hp3 n x hx
  k_norm := fun n x hx => levelRestriction_snorm_le P hp3 n x hx

def multiplicativeLeaf (P : discreteValuedGaloisData p Cp G) (K : rankOneKummerData P) (T : leafSectionData P K) :
    leafFunctionData (rankOneBase P) (rankOneLeafData P K) where
  gc := invariantDerivationCoeff
  gc_int := invariantDerivationCoeff_int
  cs := 1
  cs_ne := one_ne_zero
  ds := mulInvariantDerivation
  derivationEq := mulInvariantDerivation_eq
  dprime_invariant := baseTaylorMap_comm_one_add_X_mul_pderiv P
  dprime_mulP_pullback := fun f => by
    rw [rankOneLeafData_pp_eq_multiplicativePSeries, multiplicativePSeries_eq_mulFormalPSeries]
    exact invariantDerivation_subst_mulFormalPSeries p f
  act := fun σ f => formalActionOnSeries P σ f
  act_int := fun _ _ => rfl
  act_subst := formalActionOnSeries_eq_subst P
  leafDeriv_equivariant := formalActionOnSeries_mulInvariantDerivation P
  ua := binomialUnit P
  unit_integral := fun a _ => norm_coeff_padicBinomialSeries_le_one _ (rankOneBase_norm_iota_le_one P) _
  unit_constantCoeff := fun a _ => constantCoeff_padicBinomialSeries _ _
  unit_zero₂ := binomialUnit_zero P
  unit_add₂ := fun a ha b hb => binomialUnit_add P a b (norm_le_one_of_mem_lat_zero P a ha) (norm_le_one_of_mem_lat_zero P b hb)
  unit_character := fun _ _ h I => coeff_baseTaylorMap_binomial P _ _ h I
  unit_subst_mulP := fun a ha => by
    rw [rankOneLeafData_pp_eq_multiplicativePSeries, multiplicativePSeries_eq_mulFormalPSeries]
    exact subst_mulFormalPSeries_binomialUnit P a (norm_le_one_of_mem_lat_zero P a ha)
  mulP_act := fun σ f => by
    rw [rankOneLeafData_pp_eq_multiplicativePSeries, multiplicativePSeries_eq_mulFormalPSeries]
    exact formalActionOnSeries_subst_mulFormalPSeries P σ f
  leafDeriv_unit := fun a ha => mulInvariantDerivation_binomialUnit P a (norm_le_one_of_mem_lat_zero P a ha)
  act_unit₂ := fun σ a ha => formalActionOnSeries_binomialUnit P σ a (norm_le_one_of_mem_lat_zero P a ha)
  sF := mulFormalLog
  uF := fun l => l.elim0
  leafCoord_mem := mulFormalLog_mem (rankOneBase P).norm_p
  leafFunctionMem := fun _ _ l => l.elim0
  leafCoord_constantCoeff := mulFormalLog_const
  transverseCoord_constantCoeff := fun l => l.elim0
  leafDeriv_leafCoord := mulInvariantDerivation_log
  leafDeriv_transverseCoord := fun l => l.elim0
  lin_basis := isUnit_det_linearCoeff_mulFormalLog _
  rho := levelRadius p
  rho_mem := levelRadius_mem_admissibleNormRadii p (rankOneBase P).norm_p
  jt := T.jt
  levelRestriction_mem₂ := fun n _ => T.levelRestriction_mem₂ n
  jt_add := fun n _ => T.jt_add n
  jt_mul := fun n _ => T.jt_mul n
  jt_C := fun n _ => T.jt_C n
  levelRestriction_integral := fun n _ => T.levelRestriction_integral n
  levelRestriction_unit := fun n _ => T.levelRestriction_unit n
  levelRestriction_leafCoord := fun n _ => T.levelRestriction_leafCoord n
  levelRestriction_transverseCoord := fun _ _ l => l.elim0
  levelRestriction_mulP := fun n _ => T.levelRestriction_mulP n
  levelRestriction_norm := fun n _ => T.levelRestriction_norm n
  jt_act := fun n _ => T.jt_act n
  dA := ainfDerivation (rankOneBase P)
  levelDeriv_monomial := ainfDerivation_mono (rankOneBase P)
  levelRestriction_leafDeriv := fun n _ => T.levelRestriction_leafDeriv n
  rk := levelRadius p
  rk_mem := levelRadius_mem_admissibleNormRadii p (rankOneBase P).norm_p
  rk_tend := tendsto_levelRadius_one p
  k := fun n x => levelRestriction P n x
  k_mem := fun n _ => T.k_mem n
  k_add := fun n _ x _ y _ => map_add (levelRestriction P n) x y
  k_mul := fun n _ x _ y _ => map_mul (levelRestriction P n) x y
  k_norm := fun n _ => T.k_norm n
  k_levelRestriction := fun n _ => T.k_levelRestriction n
  k_levelDeriv := fun n _ x _ => levelRestriction_ainfDerivation P n x
  k_inj := fun n _ => T.k_inj n
  k_succ_eq_subst_mulP := fun n _ x _ => by
    rw [rankOneLeafData_pp_eq_multiplicativePSeries, multiplicativePSeries_eq_mulFormalPSeries]
    exact levelRestriction_succ_eq_subst_one_add_X_pow_sub_one P n x

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness
