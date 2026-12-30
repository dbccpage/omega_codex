import Gln.Functoriality.SmallRank.Statements.FontaineMazur.TwistInvariant
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.AnyResidueField
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeight
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TraceZeroMatrices
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
noncomputable section
namespace TotallyRealModularity.CyclotomicTwistInvariance
open TotallyRealModularity.G TotallyRealModularity.ResidualTwistData
variable {l : ℕ} [Fact l.Prime]

def sh (c : ℤ) (h : HodgeTateWeightFamily l) : HodgeTateWeightFamily l := fun j => (h j).map (· - c)

theorem e_th (c : ℤ) (x : G) : eps l x ^ (-c) * ((th l c x : Ol l) : Ql l) = 1 := by
  rw [th_val, zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero _ (DworkFamily.SatakeParameterLemmas.eps_ne x))

theorem hw_shift {w : ℤ} {h : HodgeTateWeightFamily l} (c : ℤ) (t : IsRegularPureWeight w h) : IsRegularPureWeight (w - 2 * c) (sh c h) := fun j => by
  obtain ⟨a, b, ab, s, e⟩ := t j
  exact ⟨a - c, b - c, by omega, by omega, by simp [sh, e]⟩

theorem det_tw (r : Rep 2 (Ol l)) (c : ℤ) (g : G) :
    (gen (TensorProductLifting.tw r (th l c)) g).val.det = eps l g ^ (2 * c) * (gen r g).val.det := by
  rw [gen_tw, Matrix.det_smul, Fintype.card_fin, two_mul, zpow_add₀ (DworkFamily.SatakeParameterLemmas.eps_ne g)]
  ring

theorem potCrystallineRegularWeightRep_twist_th {w : ℤ} {h : HodgeTateWeightFamily l} {F : Fld} [NumberField F] {r : Rep 2 (Ol l)} (c : ℤ) (t : PotCrystallineRegularWeightRep w h F r) :
    PotCrystallineRegularWeightRep (w - 2 * c) (sh c h) F (TensorProductLifting.tw r (th l c)) := by
  refine ⟨rep_t t.rep _, ?_, fun x hx => ?_, ?_, hw_shift c t.hw, fun P hP hl => ?_⟩
  · obtain ⟨B, hB⟩ := t.ae
    exact ⟨insert l B, fun P hP ho x hx => tw_one _ (th_eq_one_of_mem_Ine hP (ho l (Finset.mem_insert_self _ _) Fact.out) hx.1 _)
      (hB P hP (fun q hq => ho q (Finset.mem_insert_of_mem hq)) x hx)⟩
  · rw [det_tw, t.odd x hx, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation hx, two_mul, zpow_add₀ (by norm_num)]
    have : ((-1 : Ql l) ^ c) * (-1) ^ c = 1 := by
      rw [← mul_zpow]; simp
    rw [this, one_mul]
  · obtain ⟨n, hn, hd⟩ := t.det
    refine ⟨n, hn, fun x hx => ?_⟩
    rw [det_tw, ← hd x hx]
    congr 1
    rw [zpow_sub₀ (DworkFamily.SatakeParameterLemmas.eps_ne x)]
    field_simp [zpow_ne_zero _ (DworkFamily.SatakeParameterLemmas.eps_ne x)]
  · obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := t.pcr P hP hl
    exact ⟨⟨F', le, fd, (PolarisedDeformation.mk1.tw_of (k := F') (P := P) c (e_th c) r).1 hc⟩,
      (PolarisedDeformation.mk1.tw_of (k := F) (P := P) c (e_th c) r).2 h hd⟩

theorem sq_add (q : ℕ) (hq : q ≠ 0) (c w : ℤ) : (q : ℂ) ^ c * ((√(q : ℝ) : ℝ) : ℂ) ^ (w - 2 * c) = ((√(q : ℝ) : ℝ) : ℂ) ^ w := by
  have s0 : ((√(q : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √(q : ℝ) := Real.sqrt_pos.2 (by positivity)
    exact_mod_cast this.ne'
  have e : (q : ℂ) = ((√(q : ℝ) : ℝ) : ℂ) ^ (2 : ℤ) := by
    rw [zpow_ofNat, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    simp
  rw [e, ← zpow_mul, ← zpow_add₀ s0]
  congr 1
  ring

theorem mod_tw {w c : ℤ} {μ : HodgeTateWeightFamily l} {F : Fld} [NumberField F] {ι : Ql l ≃+* ℂ} {r : Rep 2 (Ol l)}
    (h : G.FontaineMazurStatements.IsModularOfWeight (w - 2 * c) (sh c μ) F ι (gen (TensorProductLifting.tw r (th l c)))) : G.FontaineMazurStatements.IsModularOfWeight w μ F ι (gen r) := by
  obtain ⟨φ, hφ, hi, B, hB⟩ := h
  refine ⟨φ, hφ, fun j => ?_, insert l B, fun P v hP ho hv => ?_⟩
  · have e : ((sh c μ j).map fun x : ℤ => ((w - 2 * c : ℤ) : ℂ) / 2 - x) = (μ j).map fun x : ℤ => (w : ℂ) / 2 - x := by
      rw [sh, Multiset.map_map]
      refine Multiset.map_congr rfl fun x _ => ?_
      simp only [Function.comp]
      push_cast
      ring
    rw [← e]
    exact hi j
  · obtain ⟨a, sa, ha⟩ := hB P v hP (fun q hq => ho q (Finset.mem_insert_of_mem hq)) hv
    refine ⟨a, sa, fun s hs => ?_⟩
    have hl : (l : Zb) ∉ P := ho l (Finset.mem_insert_self _ _) Fact.out
    have q := LocalLiftingRing.B.eps_frob hP hl hs
    have e : (gen r s⁻¹).val = eps l s ^ c • (gen (TensorProductLifting.tw r (th l c)) s⁻¹).val := by
      rw [gen_tw, smul_smul, ← mul_zpow, ← LocalLiftingRing.B.eps_mul, mul_inv_cancel, GaloisComparison.eps_one]
      simp
    have := charpoly_map_eq_prod_of_twist ι e (ha s hs)
    have q0 : GaloisComparison.qq F P ≠ 0 := fun z => DworkFamily.SatakeParameterLemmas.eps_ne s (by rw [q, z]; simp)
    have t : ι (eps l s ^ c) = (GaloisComparison.qq F P : ℂ) ^ c := by rw [map_zpow₀, q, map_natCast]
    rw [this, t, DworkFamily.SatakeParameterLemmas.q_eq hv, sq_add _ q0]
end TotallyRealModularity.CyclotomicTwistInvariance
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
noncomputable section
namespace TotallyRealModularity.G
theorem fontaineMazur_finite_inertia_any_residue_field_of (h : FontaineMazurFiniteInertia 24 cT) (u : RamanujanSelberg.Up) : FontaineMazurStatements.FontaineMazurGL2FiniteInertia := by
  intro p _ w μ F _ _ ι r h24 g ⟨Y, y2⟩ hfin
  have t := GoodModelTransport.potCrystallineRegularWeightRep_of_geometric g
  have hX : ∀ x ∈ Gal F, gen r x = 1 * AutomorphyLifting.LiftingStatements.gen r x * 1⁻¹ := fun x _ => by rw [one_mul, inv_one, mul_one]; rfl
  have fi : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll F r := fun P hP hl => DworkFamily.SatakeParameterLemmas.fin_lift g.rep hX (P := P) (by
    have := (hfin P hP hl).image (Matrix.GeneralLinearGroup.map (AutomorphyLifting.LiftingStatements.LadicAlgClValuationRing p).subtype)
    rwa [Set.image_image] at this)
  obtain ⟨k₀, Y', rs⟩ := D.b.auxiliaryCharacterExistence_red_twist (c := 0) D.largeImageCriterion_holds (by omega) inferInstance t.rep (ResidualTwistData.rep_t t.rep _) y2
  rw [GoodModelTransport.tw0] at rs
  obtain ⟨π, hπ⟩ := h p w F ι μ r k₀ Y' h24 ⟨inferInstance, inferInstance⟩ t fi rs
  exact GoodModelTransport.mod_of hπ u

theorem fontaineMazur_any_ramification_any_residue_field_of (h : FontaineMazurAnyRamification cT) (u : RamanujanSelberg.Up) : FontaineMazurStatements.FontaineMazurGL2AnyRamification := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 7, ?_⟩
  intro p _ w μ F _ _ ι r hp g ⟨Y, y2⟩ ⟨e, ⟨c, he⟩, x, hx, e1, e2⟩
  have t := GoodModelTransport.potCrystallineRegularWeightRep_of_geometric g
  have h7 := le_max_right C 7
  have hc := le_max_left C 7
  obtain ⟨k₀, Y', rs⟩ := D.b.auxiliaryCharacterExistence_red_twist (c := c) D.largeImageCriterion_holds (by omega) inferInstance t.rep (ResidualTwistData.rep_t t.rep _) y2
  have d : ‖eps p x * (gen (TensorProductLifting.tw r (ResidualTwistData.th p c)) x).val.det - 1‖ < 1 := by
    rw [CyclotomicTwistInvariance.det_tw, ← mul_assoc, ← zpow_one_add₀ (DworkFamily.SatakeParameterLemmas.eps_ne x), show 1 + 2 * c = e by omega]
    exact e1
  obtain ⟨π, hπ⟩ := hC p (w - 2 * c) F ι (CyclotomicTwistInvariance.sh c μ) _ k₀ Y' (by omega) ⟨inferInstance, inferInstance⟩ (CyclotomicTwistInvariance.potCrystallineRegularWeightRep_twist_th c t) rs
    ⟨x, hx, GoodModelTransport.residualCyclotomic_mul_det_eq_one d, fun m m0 m4 e => e2 m m0 m4 (GoodModelTransport.norm_eps_pow_sub_one_lt_one_of_ek_pow_eq_one e)⟩
  exact CyclotomicTwistInvariance.mod_tw (GoodModelTransport.mod_of hπ u)
end TotallyRealModularity.G
end
end
section
namespace TotallyRealModularity.G
theorem fontaineMazur_finite_inertia_any_residue_field : FontaineMazurStatements.FontaineMazurGL2FiniteInertia := fontaineMazur_finite_inertia_any_residue_field_of (fontaineMazurFiniteInertia_of_residualPotentialAutomorphy 24 cT (by norm_num) TotallyRealModularity.D.residualPotentialAutomorphy_finiteField) RamanujanSelberg.up
theorem fontaineMazur_any_ramification_any_residue_field : FontaineMazurStatements.FontaineMazurGL2AnyRamification := fontaineMazur_any_ramification_any_residue_field_of (fontaineMazurAnyRamification_of_potential_automorphy 24 cT (by norm_num) TotallyRealModularity.D.residualPotentialAutomorphy_finiteField_cyclotomicIndex) RamanujanSelberg.up
theorem automorphyRegularFiniteInertia_holds : RankTwoAutomorphy.AutomorphyRegularFiniteInertia := automorphyRegularFiniteInertia_of_FMW fontaine_mazur_finite_inertia
theorem automorphyRegularLargePrime_holds : RankTwoAutomorphy.AutomorphyRegularLargePrime := automorphyRegularLargePrime_of_FMM fontaine_mazur_any_ramification
end TotallyRealModularity.G
end
