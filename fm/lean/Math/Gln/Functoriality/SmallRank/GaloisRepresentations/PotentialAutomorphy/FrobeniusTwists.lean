import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ConjugateSelfDualForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.CharacterExistence
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.GluingIsomorphisms
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.PolarisationOfTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicTower
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly IsUnitaryConjSelfDual)
open AutomorphicTensorProduct (Isob cf WBC twI satI)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.D.s
variable {l : ℕ} [Fact l.Prime]

def sg (A : Type) [CommRing A] (y : Qb) (g : G) : Aˣ := if g y = y then 1 else -1

theorem sq_cases {K : Fld} {y : Qb} (hy : y ^ 2 ∈ K) {g : G} (hg : g ∈ Gal K) : g y = y ∨ g y = -y := by
  have e : (g y) ^ 2 = y ^ 2 := by rw [← map_pow]; exact mem_Gal.1 hg _ hy
  exact sq_eq_sq_iff_eq_or_eq_neg.1 e

theorem isHom_sg_of_sq_mem {K : Fld} {y : Qb} (y0 : y ≠ 0) (hy : y ^ 2 ∈ K) (A : Type) [CommRing A] : IsHom (Gal K) (sg A y) := fun a ha b hb => by
  have ne : -y ≠ y := fun e => y0 (self_eq_neg.1 e.symm)
  rcases sq_cases hy ha with e | e <;> rcases sq_cases hy hb with f | f <;>
    simp [sg, AlgEquiv.mul_apply, e, f, ne]

theorem continuous_sqrt_sign (y : Qb) : Continuous fun g : G => ((sg (Ol l) y g : Ol l) : Ql l) := by
  have fd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {y}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  have o : IsOpen ((Gal (IntermediateField.adjoin ℚ {y}) : Subgroup G) : Set G) := isOpen_Gal _
  have c := Subgroup.isClosed_of_isOpen _ o
  have e : (fun g : G => ((sg (Ol l) y g : Ol l) : Ql l)) =
      fun g => if g ∈ (Gal (IntermediateField.adjoin ℚ {y}) : Subgroup G) then (1 : Ql l) else -1 := by
    funext g
    by_cases h : g y = y <;> simp [sg, mem_Gal_adjoin, h]
  rw [e]
  refine Continuous.if (fun a ha => ?_) continuous_const continuous_const
  have : frontier {x : G | x ∈ (Gal (IntermediateField.adjoin ℚ {y}) : Subgroup G)} = ∅ := IsClopen.frontier_eq ⟨c, o⟩
  rw [this] at ha
  exact ha.elim

theorem isCh_sqrt_sign {K : Fld} {y : Qb} (y0 : y ≠ 0) (hy : y ^ 2 ∈ K) : TensorProductLifting.IsCh (Gal K) (sg (Ol l) y) :=
  ⟨isHom_sg_of_sq_mem y0 hy _, (continuous_sqrt_sign y).continuousOn⟩

theorem red_tw (r : Rep 2 (Ol l)) (y : Qb) : red (TensorProductLifting.tw r (sg (Ol l) y)) = TensorProductLifting.tw (red r) (sg (kl l) y) := funext fun g => Units.ext (by
  have a : (red (TensorProductLifting.tw r (sg (Ol l) y)) g).val = (TensorProductLifting.tw r (sg (Ol l) y) g).val.map (residue (Ol l)) := rfl
  have b : (red r g).val = (r g).val.map (residue (Ol l)) := rfl
  rw [a, AutomorphicRepresentationsGL.tw_val, AutomorphicRepresentationsGL.tw_val, b]
  by_cases h : g y = y
  · simp [sg, h]
  · ext i j
    simp [sg, h])

theorem card_hs {q : ℕ} {s : Multiset ℂ} {f : ℂ[X]} (hf : f.natDegree = 2) (e : f = hs q s) : s.card = 2 := by
  have : hs q s = ((s.map fun α : ℂ => ((√q : ℝ) : ℂ) * α).map fun a => X - C a).prod := by rw [hs, Multiset.map_map]; rfl
  rw [this] at e
  rw [e, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map] at hf
  exact hf

theorem natDegree_charpoly_map_eq_two (ι : Ql l ≃+* ℂ) (M : Matrix (Fin 2) (Fin 2) (Ql l)) : (M.charpoly.map ι.toRingHom).natDegree = 2 := by
  rw [M.charpoly_monic.natDegree_map, Matrix.charpoly_natDegree_eq_dim]; rfl

theorem charpoly_neg_map_eq_hs {M : Matrix (Fin 2) (Fin 2) (Ql l)} {ι : Ql l ≃+* ℂ} {q : ℕ} {s : Multiset ℂ}
    (e : M.charpoly.map ι.toRingHom = hs q s) : (-M).charpoly.map ι.toRingHom = hs q (s.map fun α => -α) := by
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 (card_hs (natDegree_charpoly_map_eq_two ι M) e)
  have dn : (-M).det = M.det := by simp [Matrix.det_fin_two]
  have tn : (-M).trace = -M.trace := Matrix.trace_neg M
  rw [Matrix.charpoly_fin_two] at e ⊢
  rw [tn, dn]
  have e0 := congrArg (eval 0) e
  have e1 := congrArg (eval 1) e
  simp [hs] at e e0 e1 ⊢
  have t : ι M.trace = ((√q : ℝ) : ℂ) * a + ((√q : ℝ) : ℂ) * b := by linear_combination e0 - e1
  rw [t, e0]
  simp only [map_add, map_mul]
  ring

theorem charpoly_twist_sqrt_sign (r : Rep 2 (Ol l)) (y : Qb) (ι : Ql l ≃+* ℂ) {g : G} {q : ℕ} {s : Multiset ℂ}
    (e : (gen r g).val.charpoly.map ι.toRingHom = hs q s) :
    (gen (TensorProductLifting.tw r (sg (Ol l) y)) g).val.charpoly.map ι.toRingHom = hs q (s.map fun α => if g y = y then α else -α) := by
  rw [AutomorphicRepresentationsGL.gen_tw]
  by_cases h : g y = y
  · simpa [sg, h] using e
  · simpa [sg, h] using charpoly_neg_map_eq_hs e

theorem inv_fix {g : G} {y : Qb} : g⁻¹ y = y ↔ g y = y := by
  constructor
  · intro h
    have e : g (g⁻¹ y) = y := by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
    rw [h] at e
    exact e
  · intro h
    have e : g⁻¹ (g y) = y := by rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
    rw [h] at e
    exact e

theorem upA {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) {π₀ : Cusp k (Fin 2)} {A : Isob K}
    (w : WBC h {cf π₀ two_pos} A) (ι : Ql l ≃+* ℂ) {R : Rep 2 (Ol l)} (hR : IsRep (Gal k) R) :
    ∃ B : Finset ℕ, ∀ P hP, Off B P → UnramifiedWithFrobeniusCharpoly ι k P R (hp2 π₀ P hP) → ∀ φ, IsFrob K P φ →
      (gen R φ⁻¹).val.charpoly.map ι.toRingHom = hs (GaloisComparison.qq K P) (sI A P hP) := by
  obtain ⟨B, hB⟩ := UnitarySimilitudeShimura.FromSplitPrimes.off_of_finite (k := K) (Filter.eventually_cofinite.1 w)
  refine ⟨B, fun P hP o f φ hφ => ?_⟩
  have e : satI A (pt K P hP).v = (satI {cf π₀ two_pos} (AutomorphicTensorProduct.und h (pt K P hP).v)).map
    (· ^ AutomorphicTensorProduct.fd h (pt K P hP).v) := not_not.1 (hB P hP o)
  rw [PolarisedDeformation.ka.under_place_point] at e
  have e' : sI A P hP = (AutomorphicTensorProduct.sat (π₀.loc (pt k P hP).v)).map (· ^ AutomorphicTensorProduct.fd h (pt K P hP).v) := by
    simpa [satI, sI] using e
  have hq := PolarisedDeformation.b6b.residueCard_eq_pow_fd h hP
  have f' : UnramifiedWithFrobeniusCharpoly ι k P R (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((AutomorphicTensorProduct.sat (π₀.loc (pt k P hP).v)).map fun α => ((√(GaloisComparison.qq k P) : ℝ) : ℂ) * α)) := by
    rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map]; exact f
  rw [PolarisedDeformation.b6b.charpoly_frobenius_extension_eq_pow h (PolarisedDeformation.hu.hom_gen hR.1) f' hq hφ, hs, e', hq, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol]
  simp only [Multiset.map_map, Function.comp_def, mul_pow]
  congr 3
  funext α
  congr 3
  rw [← Complex.ofReal_pow, Nat.cast_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]

theorem det_w2 {K : Fld} [NumberField K] {π : Cusp K (Fin 2)} (w : W2 π) {r : Rep 2 (Ol l)} (hr : IsRep (Gal K) r)
    {ι : Ql l ≃+* ℂ} (h : ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι K P r (hp2 π P hP)) {g : G} (hg : g ∈ Gal K) :
    eps l g * (gen r g).val.det = 1 := by
  obtain ⟨B, hB⟩ := h
  refine UnitarySimilitudeShimura.FromSplitPrimes.dense_deg1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (f := fun g => eps l g * (gen r g).val.det) (f' := fun _ => 1)
    (LocalLiftingRing.B.eps_cont.continuousOn.mul ((continuous_id.matrix_det).comp_continuousOn hr.2)) continuousOn_const
    (insert l B) (fun P m o d φ hφ => ?_) hg
  obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert Fact.out o
  obtain ⟨⟨_, sp⟩, -, f⟩ := hB P m o2
  have one : ∀ v x, (Hecke.one K).loc v x = 1 := fun v x => by rw [Hecke.loc_apply]; rfl
  have ps : (AutomorphicTensorProduct.sat (π.loc (pt K P m).v)).prod = 1 :=
    (PolarisedDeformation.kj.prod_sat BaseChangeAndInduction.Main.glob π two_pos w.2 sp).trans ((congrArg Units.val (one _ _)).trans Units.val_one)
  have e := f φ hφ
  have e' : (gen r φ⁻¹).val.charpoly.map ι.toRingHom = hs (GaloisComparison.qq K P) (AutomorphicTensorProduct.sat (π.loc (pt K P m).v)) := e
  obtain ⟨a, b, c⟩ := Multiset.card_eq_two.1 (card_hs (natDegree_charpoly_map_eq_two ι _) e')
  rw [c] at e' ps
  have e0 := congrArg (eval 0) e'
  rw [Matrix.charpoly_fin_two] at e0
  simp [hs] at e0 ps
  have sq : ((√(GaloisComparison.qq K P) : ℝ) : ℂ) * (√(GaloisComparison.qq K P) : ℝ) = GaloisComparison.qq K P := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
  have d : ι (gen r φ⁻¹).val.det = ι (GaloisComparison.qq K P : Ql l) := by
    rw [map_natCast, e0, ← sq]
    linear_combination ((√(GaloisComparison.qq K P) : ℝ) : ℂ) ^ 2 * ps
  have d' := ι.injective d
  have q0 : (GaloisComparison.qq K P : Ql l) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P)).ne'
  show eps l φ⁻¹ * (gen r φ⁻¹).val.det = 1
  rw [d', DworkFamily.CyclotomicEmbeddingExponent.eps_inv m o1 hφ, inv_mul_cancel₀ q0]

end TotallyRealModularity.D.s
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open AutomorphicTensorProduct (Isob cf WBC twI satI)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.D.s
section
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E AutomorphyLifting.E.HalfExponentFrobenius
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem csd' (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) {K : Fld} [NumberField K] [IsCMField K] (cx : ∀ c, GreenbergWilesCohomology.Conj c → c ∉ Gal K)
    (nor : ∀ g ∈ Gal (kp K), ∀ x ∈ Gal K, g * x * g⁻¹ ∈ Gal K) {a : Cusp K (Fin n)} (hn : 0 < n) (u : a.Unitary) {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)}
    (pol : Pol (kp K) K (eps l) (gen R)) (h : IsAttachedHalfExponent a ι (hf n) R) : IsUnitaryConjSelfDual a := by
  obtain ⟨c₀, hc⟩ := ka.exists_conj
  have m0 : c₀ ∈ Gal (kp K) := PolarisedDeformation.kb.conj_mem hc
  have n0 : c₀ ∉ Gal K := cx c₀ hc
  have hsk : ∀ g, g ∈ Gal K ↔ c₀ * g * c₀⁻¹ ∈ Gal K := fun g => ⟨nor c₀ m0 g, fun hg => by
    have := nor c₀⁻¹ (inv_mem m0) _ hg
    simpa [mul_assoc] using this⟩
  set cc : K ≃+* K := (IsCMField.complexConj K).toRingEquiv
  have hres : ∀ x : K, ((cc x : K) : Qb) = c₀ x := fun x => AutomorphicRepresentationsGL.La.cc_eq hc x
  obtain ⟨rr, -, f⟩ := isAttachedHalfExponent_iff_hasFr.1 h
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l K ι (gen R) (tF a (hf n)) inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre rr) f
  have fc := F.2.2.2.2.2.1 c₀ hsk
  have A4 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_smul (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.eventually_isobaricSatake_conj gl {AutomorphicTensorProduct.cf a hn} cc)) c₀
  have A5 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.ae_dual gl {AutomorphicTensorProduct.cf a hn})
  have key4 : ∀ v w : AutomorphicTensorProduct.Pl K, AutomorphicTensorProduct.below cc.toRingHom w = v →
      AutomorphicTensorProduct.satI (BaseChangeAndInduction.cjI cc {AutomorphicTensorProduct.cf a hn}) (AutomorphicTensorProduct.below cc.toRingHom w) = AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf a hn} w →
      AutomorphicTensorProduct.sat ((a.cj cc).loc v) = AutomorphicTensorProduct.sat (a.loc w) := by
    rintro v w rfl h; simpa [AutomorphicTensorProduct.satI, BaseChangeAndInduction.cjI] using h
  have key5 : ∀ v : AutomorphicTensorProduct.Pl K, AutomorphicTensorProduct.satI (AutomorphicTensorProduct.dualI {AutomorphicTensorProduct.cf a hn}) v = (AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf a hn} v).map (·⁻¹) →
      AutomorphicTensorProduct.sat (a.dual.loc v) = (AutomorphicTensorProduct.sat (a.loc v)).map (·⁻¹) := by
    intro v h; simpa [AutomorphicTensorProduct.satI, AutomorphicTensorProduct.dualI] using h
  have E : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ hP : P.IsMaximal,
      AutomorphicTensorProduct.sat ((a.cj cc).loc (pt K P hP).v) = AutomorphicTensorProduct.sat (a.dual.loc (pt K P hP).v) := by
    refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and f fc) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and A4 A5))
      (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_l (l := l))) fun P m H hP => ?_
    obtain ⟨⟨⟨⟨-, f1⟩, ⟨-, f2⟩⟩, ⟨a4, a5⟩⟩, nl⟩ := H
    have := m
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
    have e4 := key4 _ _ (ka.below_pt hres P m) (a4 (WeilDeligneTheory.smul_max m c₀))
    have e5 := key5 _ (a5 m)
    rw [e4, e5]
    have g1 := f1 φ hφ
    have g2 := f2 φ hφ
    rw [charpoly_conj_eq_charpoly_smul_inv rr.1.gen pol m0 n0 hsk ι (inv_mem hφ.1), inv_inv] at g2
    rw [← Matrix.charpoly_map, ka.charpoly_eq_poly_of_roots] at g1
    have hi : ((gen R φ⁻¹).val.map ι) * ((gen R φ).val.map ι) = 1 := by
      rw [← Matrix.map_mul, ← Units.val_mul, ← rr.1.gen _ (inv_mem hφ.1) _ hφ.1, inv_mul_cancel,
        (rr.1.gen).one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    have cpi := AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_inv₂ (ka.charpoly_eq_poly_of_roots _) hi
    have M1 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj g1
    have e6 : ((eps l φ⁻¹ ^ (n - 1))⁻¹ • (gen R φ).val).map ι.toRingHom =
        ι (eps l φ⁻¹ ^ (n - 1))⁻¹ • (gen R φ).val.map ι := by ext i j; simp
    rw [← Matrix.charpoly_map, e6, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_smul₂ cpi] at g2
    have M2 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj g2
    rw [show ((gen R φ⁻¹).val.map ι).charpoly.roots = tF a (hf n) P from M1] at M2
    have hw : φ⁻¹ ∈ WeilDeligneTheory.WW K P := inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ)
    have ep : eps l φ⁻¹ = ((GaloisComparison.qq K P : Ql l))⁻¹ := by
      rw [WeilDeligneTheory.eps_W nl hw, WeilDeligneTheory.deg_inv (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ), WeilDeligneTheory.deg_frob hφ, zpow_neg_one]
    have hq : GaloisComparison.qq K (c₀ • P) = GaloisComparison.qq K P := AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.qq hsk P
    have q0 : (GaloisComparison.qq K P : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P)).ne'
    rw [ep, inv_pow, inv_inv, map_pow, map_natCast] at M2
    simp only [tF, m, WeilDeligneTheory.smul_max m c₀, dite_true, hq] at M2
    refine (Multiset.map_injective (mul_right_injective₀ (half_ne q0 (((hf n : ℤ) : ℂ) / 2)))) ?_
    rw [← M2, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp_apply]
    exact half_id q0 _ _
  refine ⟨u, inferInstance, ?_⟩
  have uc : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf (a.cj cc) hn} := by simpa [AutomorphicTensorProduct.Unit] using AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary u cc
  have ud : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf a.dual hn} := by simpa [AutomorphicTensorProduct.Unit] using AutomorphicRepresentationsGL.Cusp.Unitary.dual u
  refine eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 (Multiset.singleton_inj.1 (hS K _ _ uc ud ?_)))).2
  filter_upwards [AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof E] with w hw
  have key : ∀ v : AutomorphicTensorProduct.Pl K, (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v = v →
      AutomorphicTensorProduct.sat ((a.cj cc).loc (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v) =
        AutomorphicTensorProduct.sat (a.dual.loc (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v) →
      AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf (a.cj cc) hn} v = AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf a.dual hn} v := by
    rintro v rfl h
    simpa [AutomorphicTensorProduct.satI] using h
  exact key w (ka.place_point_of_place w) (hw (WeilDeligneTheory.ptV K w).max)


end

open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly IsUnitaryConjSelfDual)
variable {l : ℕ} [Fact l.Prime]

theorem realSubfield_sup_imaginaryQuadratic {K E₀ : Fld} (tK : TR K) (iq : ImaginaryQuadratic E₀) : PolarisedDeformation.kp (K ⊔ E₀) = K ∧ (∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∉ Gal (K ⊔ E₀)) ∧
    ∀ g ∈ Gal K, ∀ x ∈ Gal (K ⊔ E₀), g * x * g⁻¹ ∈ Gal (K ⊔ E₀) := by
  obtain ⟨d, δ, d0, hδ, e⟩ := id iq
  have δ0 : δ ≠ 0 := fun z => by
    rw [z] at hδ
    have : (d : Qb) = 0 := by simpa using hδ.symm
    exact d0.ne' (by exact_mod_cast this)
  have cx : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∉ Gal (K ⊔ E₀) := fun c hc z => by
    have a := (mem_Gal_sup.1 z).2
    rw [e, mem_Gal_adjoin, PolarisedDeformation.mh1.conj_neg d0 hδ hc] at a
    exact δ0 (self_eq_neg.1 a.symm)
  refine ⟨le_antisymm (fun x hx => mem_of_fixed fun g hg => ?_) (PolarisedDeformation.hf.totallyReal_le_maximalRealSubfield tK le_sup_left), cx,
    fun g hg h hh => mem_Gal_sup.2 ⟨mul_mem (mul_mem hg (mem_Gal_sup.1 hh).1) (inv_mem hg), by
      simpa using iq.conj g⁻¹ (mem_Gal_sup.1 hh).2⟩⟩
  obtain ⟨hxL, hxc⟩ := PolarisedDeformation.hf.mem_maximalRealSubfield_iff₂.1 hx
  by_cases hgL : g ∈ Gal (K ⊔ E₀)
  · exact mem_Gal.1 hgL x hxL
  obtain ⟨c, hc⟩ := PolarisedDeformation.ka.exists_conj
  have cK := EllipticTateModule.SolubleExtensionBadPlaces.conj_K tK hc
  have two : g * c ∈ Gal E₀ := by
    rw [e]
    exact EllipticTateModule.SolubleExtensionBadPlaces.gal_two hδ (fun w => hgL (mem_Gal_sup.2 ⟨hg, e ▸ w⟩)) fun w => cx c hc (mem_Gal_sup.2 ⟨cK, e ▸ w⟩)
  have w := mem_Gal.1 (mem_Gal_sup.2 ⟨mul_mem hg cK, two⟩ : g * c ∈ Gal (K ⊔ E₀)) x hxL
  rwa [AlgEquiv.mul_apply, hxc c hc] at w

theorem residual_automorphy_implication_aux : ResidualAutomorphyReduction := by
  intro bx cu qc hS p _ K E₀ L _ _ _ ι π r ρb y p2 eL tK iq w hr hF y0 yK irr iso
  subst eL
  have := tK.2
  have hle : K ≤ K ⊔ E₀ := le_sup_left
  obtain ⟨kpe, cx, nor⟩ := realSubfield_sup_imaginaryQuadratic tK iq
  have gl := BaseChangeAndInduction.Main.glob
  obtain ⟨A, uA, rA, tA, wA, cA, sA⟩ := bx K (K ⊔ E₀) hle π w.1
  obtain ⟨χ, hχ⟩ := qc (K ⊔ E₀) y (hle yK) y0
  obtain ⟨u', r', c', s'⟩ := hχ A uA
  have hC := isCh_sqrt_sign (l := p) y0 yK
  have hT : IsRep (Gal K) (TensorProductLifting.tw r (sg (Ol p) y)) := AutomorphicRepresentationsGL.rep_tw hr hC
  have rep : IsRep (Gal (K ⊔ E₀)) (TensorProductLifting.tw r (sg (Ol p) y)) :=
    ⟨fun a ha b hb => hT.1 a (Gal_anti hle ha) b (Gal_anti hle hb), hT.2.mono (Gal_anti hle)⟩
  have isoR : Iso (Gal (K ⊔ E₀)) ρb (red (TensorProductLifting.tw r (sg (Ol p) y))) := by
    rw [red_tw]; exact iso
  have irr' := AutomorphicRepresentationsGL.PotentialAutomorphySpecializations.irr_iso isoR irr
  obtain ⟨B₀, hB₀⟩ := id hF
  obtain ⟨B₄, hB₄⟩ := upA hle wA ι hr
  have fy : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {y}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  obtain ⟨B₅, hB₅⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal fy
  obtain ⟨B₆, hB₆⟩ := UnitarySimilitudeShimura.FromSplitPrimes.off_of_finite (k := (K ⊔ E₀ : Fld)) (Filter.eventually_cofinite.1 (PolarisedDeformation.mm2.sph_ae' A))
  have key : ∀ P hP, Off (B₀ ∪ (B₄ ∪ (B₅ ∪ B₆))) P → UnramifiedWithFrobeniusCharpoly ι (K ⊔ E₀) P (TensorProductLifting.tw r (sg (Ol p) y))
      (hs (GaloisComparison.qq (K ⊔ E₀) P) (sI (twI χ A) P hP)) := fun P hP o => by
    obtain ⟨o0, o1⟩ := ModularityQuadraticParameters.off_union o
    obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.off_union o1
    obtain ⟨o2, o3⟩ := ModularityQuadraticParameters.off_union o2
    obtain ⟨a, u, f⟩ := hB₀ P hP o0
    have yI : ∀ g ∈ Ine P ⊓ Gal (K ⊔ E₀), g y = y := fun g hg => mem_Gal_adjoin.1 (hB₅ P hP o2 hg.1)
    obtain ⟨s1, s2⟩ := s' P hP yI (not_not.1 (hB₆ P hP o3))
    refine ⟨fun g hg => Units.ext ?_, fun φ hφ => ?_⟩
    · rw [AutomorphicRepresentationsGL.tw_val, u g ⟨hg.1, Gal_anti hle hg.2⟩]
      simp [sg, yI g hg]
    · rw [s2 φ hφ]
      have := charpoly_twist_sqrt_sign r y ι (hB₄ P hP o1 ⟨u, f⟩ φ hφ)
      simp only [inv_fix] at this
      exact this
  have c'' : ∀ w, TotallyRealFunctoriality.coI (twI χ A) w = {(1, 0), (-1, 0)} := fun w => (c' w).trans (cA w)
  obtain ⟨π', e⟩ := cu p _ ι (twI χ A) _ u' (r'.trans rA) c'' rep irr' ⟨_, fun P hP o _ => key P hP o⟩
  rw [e] at key u' c''
  have uπ : π'.Unitary := u' _ (Multiset.mem_singleton_self _)
  obtain ⟨B₇, hB₇⟩ := UnitarySimilitudeShimura.FromSplitPrimes.off_of_finite (k := (K ⊔ E₀ : Fld)) (Filter.eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π'))
  have att : AutomorphyLifting.E.IsAttachedHalfExponent π' ι (AutomorphyLifting.E.hf 2) (TensorProductLifting.tw r (sg (Ol p) y)) := ⟨rep, (B₀ ∪ (B₄ ∪ (B₅ ∪ B₆))) ∪ B₇, fun P hP o => by
    obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.off_union o
    rw [TotallyRealModularity.PrimeFieldRepresentation.hp_hp2]
    have e1 : sI {cf π' two_pos} P hP = AutomorphicTensorProduct.sat (π'.loc (pt (K ⊔ E₀) P hP).v) := by simp [sI, satI]
    have k := key P hP o1
    rw [e1] at k
    exact ⟨⟨hP, not_not.1 (hB₇ P hP o2)⟩, k⟩⟩
  have dt : ∀ g ∈ Gal K, eps p g * (gen (TensorProductLifting.tw r (sg (Ol p) y)) g).val.det = 1 := fun g hg => by
    have d := det_w2 w hr hF hg
    rw [AutomorphicRepresentationsGL.gen_tw, Matrix.det_smul]
    by_cases h : g y = y <;> simpa [sg, h] using d
  refine ⟨π', _, csd' hS gl cx (kpe.symm ▸ nor) two_pos uπ (TotallyRealModularity.PrimeFieldRepresentation.pol_gen hle kpe hT.1 dt) att,
    ⟨0, fun τ => ⟨fun _ _ _ => le_rfl, ?_⟩⟩, att, isoR⟩
  have := WeierstrassTwists.inf_A _ c'' τ
  simp only [Multiset.singleton_bind] at this
  have u : (Finset.univ : Finset (Fin 2)).val = {0, 1} := rfl
  show π'.inf τ = _
  rw [show π'.inf τ = {1 / 2, -1 / 2} from this, u]
  simp [AutomorphicRepresentationsGL.rhoB]
  norm_num
  exact Multiset.pair_comm _ _
end TotallyRealModularity.D.s
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly IsUnitaryConjSelfDual)
open DworkFamily (K0 cnt)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.D.s
variable {l : ℕ} [Fact l.Prime]

theorem coe_eu_eq_eps (g : G) : (((eu l g : (Ol l)ˣ) : Ol l) : Ql l) = eps l g := rfl
theorem coe_eu_pow_eq_eps_pow (g : G) (e : ℕ) : (((eu l g ^ e : (Ol l)ˣ) : Ol l) : Ql l) = eps l g ^ e := by
  simp [Units.val_pow_eq_pow_val, coe_eu_eq_eps]

theorem isCh_cyclotomic_unit_pow (H : Subgroup G) (e : ℕ) : TensorProductLifting.IsCh H fun g => eu l g ^ e := by
  refine ⟨fun a _ b _ => ?_, ?_⟩
  · have : eu l (a * b) = eu l a * eu l b := Units.ext (Subtype.ext (by
      show eps l (a * b) = eps l a * eps l b
      exact LocalLiftingRing.B.eps_mul a b))
    show eu l (a * b) ^ e = _
    rw [this, mul_pow]
  · simp only [coe_eu_pow_eq_eps_pow]
    exact (LocalLiftingRing.B.eps_cont.pow e).continuousOn

variable {N : ℕ} {j : Qb →+* Ql l} {J : DworkFamily.Jac l j}

theorem isRep_weightZeroOneTwistedFibre (F : RankTwoDworkFamily N l j J) {K : Fld} (fK : FiniteDimensional ℚ K) (k0 : K0 N 2 (N - 1) ≤ K) {a : Qb} (aK : a ∈ K)
    (aN : a ^ N ≠ 1) : IsRep (Gal K) (WeightZeroOneTwistedFibre F a) :=
  AutomorphicRepresentationsGL.rep_tw (F.rep K 1 a fK k0 (one_mem _) aK one_ne_zero aN) (isCh_cyclotomic_unit_pow _ _)

theorem clr {a : Qb} {N : ℕ} (aN : a ^ N ≠ 1) : ∃ (m : ℕ) (c₁ τ₁ : Zb), 0 < m ∧ (c₁ : Qb) = 1 * (m : Qb) ^ N ∧
    (τ₁ : Qb) = a * m ∧ c₁ ≠ 0 ∧ τ₁ ^ N - c₁ ≠ 0 := by
  obtain ⟨y, y0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsIntegral.isIntegral a).isAlgebraic : IsAlgebraic ℤ a).exists_integral_multiple
  have hm : IsIntegral ℤ (a * (y.natAbs : Qb)) := by
    rcases Int.natAbs_eq y with e | e
    · have : a * (y.natAbs : Qb) = y • a := by
        rw [zsmul_eq_mul, mul_comm]
        congr 1
        conv_rhs => rw [e]
        simp
      rwa [this]
    · have : a * (y.natAbs : Qb) = -(y • a) := by
        rw [zsmul_eq_mul, mul_comm, ← neg_mul]
        congr 1
        conv_rhs => rw [e]
        simp
      rw [this]
      exact hy.neg
  have m0 : 0 < y.natAbs := Int.natAbs_pos.2 y0
  have mq : (y.natAbs : Qb) ≠ 0 := by exact_mod_cast m0.ne'
  let t : Zb := ⟨_, hm⟩
  have ht : (t : Qb) = a * y.natAbs := rfl
  refine ⟨y.natAbs, (y.natAbs : Zb) ^ N, t, m0, by simp, ht, ?_, fun z => ?_⟩
  · intro z
    have := congrArg (algebraMap Zb Qb) z
    simp at this
    exact y0 this.1
  · have := congrArg (algebraMap Zb Qb) z
    have e : algebraMap Zb Qb t = a * y.natAbs := ht
    simp only [map_sub, map_pow, e, map_natCast, map_zero, mul_pow] at this
    have : (y.natAbs : Qb) ^ N * (a ^ N - 1) = 0 := by linear_combination this
    exact (mul_ne_zero (pow_ne_zero _ mq) (sub_ne_zero.2 aN)) this

theorem tr_cmp {p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l} {Jp : DworkFamily.Jac p jp} {Jl : DworkFamily.Jac l jl}
    (Fp : RankTwoDworkFamily N p jp Jp) (Fl : RankTwoDworkFamily N l jl Jl) {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} (hj : ∀ x, ιl (jl x) = ιp (jp x)) {M : Fld}
    (fM : FiniteDimensional ℚ M) (k0 : K0 N 2 (N - 1) ≤ M) {a : Qb} (aM : a ∈ M) {m : ℕ} {c₁ τ₁ : Zb} (m0 : 0 < m)
    (hc : (c₁ : Qb) = 1 * (m : Qb) ^ N) (hτ : (τ₁ : Qb) = a * m) {P : Ideal Zb} (hP : P.IsMaximal) (pP : (p : Zb) ∉ P)
    (lP : (l : Zb) ∉ P) (NP : (N : Zb) ∉ P) (h0 : c₁ ∉ P) (h1 : τ₁ ^ N - c₁ ∉ P) {φ : G} (hφ : IsFrob M P φ)
    (hq : GaloisComparison.qq M P ≡ 1 [MOD N]) : ιp (gen (WeightZeroOneTwistedFibre Fp a) φ⁻¹).val.trace = ιl (gen (WeightZeroOneTwistedFibre Fl a) φ⁻¹).val.trace := by
  have hr : GaloisComparison.qq M P ^ 1 ≡ 1 [MOD N] := by simpa using hq
  have tl := DworkFamily.ClearedFamilyPolarisation.tr_sc Fl fM k0 (one_mem _) aM m0 hc hτ hP lP NP h0 h1 hφ one_pos hr
  have tp := DworkFamily.ClearedFamilyPolarisation.tr_sc Fp fM k0 (one_mem _) aM m0 hc hτ hP pP NP h0 h1 hφ one_pos hr
  rw [pow_one] at tl tp
  rw [WeightZeroOneTwistedFibre, WeightZeroOneTwistedFibre, DworkFamily.ClearedFamilyPolarisation.gen_tw_tr, DworkFamily.ClearedFamilyPolarisation.gen_tw_tr, tl, tp, coe_eu_pow_eq_eps_pow, coe_eu_pow_eq_eps_pow, DworkFamily.CyclotomicEmbeddingExponent.eps_inv hP pP hφ,
    DworkFamily.CyclotomicEmbeddingExponent.eps_inv hP lP hφ]
  simp only [map_mul, map_pow, map_inv₀, map_natCast, map_neg, map_one, hj]

theorem trace_eq_of_charpoly_map_eq {p : ℕ} [Fact p.Prime] {A : Matrix (Fin 2) (Fin 2) (Ql p)} {B : Matrix (Fin 2) (Fin 2) (Ql l)}
    {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} (e : A.charpoly.map ιp.toRingHom = B.charpoly.map ιl.toRingHom) :
    ιp A.trace = ιl B.trace := by
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two] at e
  have e0 := congrArg (eval 0) e
  have e1 := congrArg (eval 1) e
  simp at e0 e1
  linear_combination e0 - e1

section root
variable {ζ : Qb} {L : Fld}

theorem s_mem {z : Qb} (N1 : 1 < N) (hz : z ^ N = 1) : z + z⁻¹ ∈ K0 N 2 (N - 1) := by
  refine IntermediateField.subset_adjoin _ _ ⟨z, hz, ?_⟩
  have z0 : z ≠ 0 := fun e => by
    rw [e, zero_pow (by omega)] at hz
    exact zero_ne_one hz
  have : z ^ (N - 1) = z⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel N1.le, hz]
  simp [Finset.sum_range_succ, this]

theorem y_ne (N3 : 3 ≤ N) (hζ : IsPrimitiveRoot ζ N) : ζ - ζ⁻¹ ≠ 0 := fun e => by
  have z0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have : ζ ^ 2 = 1 := by field_simp at e; linear_combination e
  have := Nat.le_of_dvd two_pos ((hζ.pow_eq_one_iff_dvd 2).1 this)
  omega

theorem y_sq (N1 : 1 < N) (hζ : IsPrimitiveRoot ζ N) : (ζ - ζ⁻¹) ^ 2 ∈ K0 N 2 (N - 1) := by
  have z0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h := s_mem (z := ζ ^ 2) N1 (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  have e : (ζ - ζ⁻¹) ^ 2 = ζ ^ 2 + (ζ ^ 2)⁻¹ - 2 := by field_simp; ring
  rw [e]
  exact sub_mem h (ofNat_mem _ 2)

theorem y_cyc (N1 : 1 < N) (hζ : IsPrimitiveRoot ζ N) (k0 : K0 N 2 (N - 1) ≤ L) {g : G} (hg : g ∈ Gal L) (e : g (ζ - ζ⁻¹) = ζ - ζ⁻¹) :
    g ∈ Gal (cyc N) := by
  have h := mem_Gal.1 hg _ (k0 (s_mem N1 hζ.pow_eq_one))
  rw [map_add] at h
  rw [map_sub] at e
  have two : (2 : Qb) ≠ 0 := two_ne_zero
  have gz : g ζ = ζ := mul_left_cancel₀ two (by linear_combination h + e)
  refine mem_Gal_cyc.2 fun z hz => ?_
  have : NeZero N := ⟨by omega⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, gz]

theorem y_fix (hζ : IsPrimitiveRoot ζ N) {g : G} (hg : g ∈ Gal (cyc N)) : g (ζ - ζ⁻¹) = ζ - ζ⁻¹ := by
  rw [map_sub, map_inv₀, mem_Gal_cyc.1 hg ζ hζ.pow_eq_one]
end root
end TotallyRealModularity.D.s
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly IsUnitaryConjSelfDual)
open DworkFamily (K0 cnt)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.D.s
variable {l : ℕ} [Fact l.Prime]

theorem sc_ex {H H' : Subgroup G} (nor : ∀ g ∈ H', ∀ h ∈ H, g * h * g⁻¹ ∈ H) (le : H ≤ H') {ρ ρ' : Rep 2 (kl l)} (h1 : IsHom H' ρ)
    (h2 : IsHom H' ρ') (i : Irr H ρ) (e : ∀ h ∈ H, ρ' h = ρ h) {g : G} (hg : g ∈ H') :
    ∃ c : (kl l)ˣ, (ρ' g).val = (c : kl l) • (ρ g).val := by
  have ac : IsAlgClosed (kl l) := ValuationSubring.isAlgClosed_residueField _
  obtain ⟨a, ha⟩ := i.schur two_pos ((ρ g)⁻¹ * ρ' g).val fun h hh => by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    have a1 : ρ' g * ρ h = ρ (g * h * g⁻¹) * ρ' g := by
      rw [← e _ (nor g hg h hh), ← e h hh, ← h2 _ hg _ (le hh), ← h2 _ (le (nor g hg h hh)) _ hg]
      congr 1
      group
    have a2 : ρ (g * h * g⁻¹) = ρ g * ρ h * (ρ g)⁻¹ := by
      rw [h1 _ (H'.mul_mem hg (le hh)) _ (inv_mem hg), h1 _ hg _ (le hh), h1.inv hg]
    rw [mul_assoc, a1, a2]
    group
  have a0 : a ≠ 0 := fun z => by
    rw [z, zero_smul] at ha
    have : IsUnit ((ρ g)⁻¹ * ρ' g).val := Units.isUnit _
    rw [ha] at this
    exact not_isUnit_zero this
  refine ⟨Units.mk0 a a0, ?_⟩
  have : ρ' g = ρ g * ((ρ g)⁻¹ * ρ' g) := by group
  rw [this, Units.val_mul, ha]
  simp

theorem sc_inj {A : Matrix (Fin 2) (Fin 2) (kl l)} (hA : IsUnit A) {a b : kl l} (e : a • A = b • A) : a = b := by
  obtain ⟨u, rfl⟩ := hA
  have := congrArg (· * (u⁻¹ : (Matrix (Fin 2) (Fin 2) (kl l))ˣ).val) e
  simp only [Matrix.smul_mul, Units.mul_inv] at this
  have := congrFun (congrFun this 0) 0
  simpa using this

end TotallyRealModularity.D.s
open TotallyRealModularity.D.s
namespace TotallyRealModularity.D
theorem residual_automorphy_implication : ResidualAutomorphyReduction := residual_automorphy_implication_aux

theorem prime_switch_implication : PrimeSwitchReduction := by
  intro gg ra N p l _ _ jp jl Jp Jl Fp Fl ιp ιl K E₀ L _ _ _ π a ρb pr p2 pN lN hj eL tK iq K0K aK aN w at' iso irr
  subst eL
  obtain ⟨par, n7⟩ := pr
  have := tK.2
  have N1 : 1 < N := by omega
  have N0 : 0 < N := by omega
  obtain ⟨r, hr, -, hf⟩ := gg K π p ιp w.1
  obtain ⟨B₇, hB₇⟩ := UnitarySimilitudeShimura.FromSplitPrimes.off_of_finite (k := K) (Filter.eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π))
  have fr : ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ιp K P r (hp2 π P hP) := ⟨insert p B₇, fun P hP o => by
    obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert Fact.out o
    have s := not_not.1 (hB₇ P hP o2)
    exact ⟨⟨hP, s⟩, hf P hP o1 s⟩⟩
  have hL : K ≤ K ⊔ E₀ := le_sup_left
  have LM : (K ⊔ E₀ : Fld) ≤ (K ⊔ E₀) ⊔ cyc N := le_sup_left
  have KM : K ≤ (K ⊔ E₀) ⊔ cyc N := hL.trans LM
  have fM : FiniteDimensional ℚ ↥((K ⊔ E₀) ⊔ cyc N : Fld) := fd_sup (fd_sup tK.1 iq.fd) (fd_cyc N0)
  have nM : NumberField ↥((K ⊔ E₀) ⊔ cyc N : Fld) := { to_finiteDimensional := fM }
  have k0M := K0K.trans KM
  have VK := isRep_weightZeroOneTwistedFibre Fp tK.1 K0K aK aN
  have VM : IsRep (Gal ((K ⊔ E₀) ⊔ cyc N)) (WeightZeroOneTwistedFibre Fp a) := VK.mono (Gal_anti KM)
  have rM : IsRep (Gal ((K ⊔ E₀) ⊔ cyc N)) r := hr.mono (Gal_anti KM)
  obtain ⟨m, c₁, τ₁, m0, hc, hτ, z0, z1⟩ := clr aN
  obtain ⟨B₁, hB₁⟩ := DworkFamily.ClearedFamilyPolarisation.good_off N z0 z1
  obtain ⟨Ba, hBa⟩ := at'
  obtain ⟨Bf, hBf⟩ := id fr
  have Nz : (N : Zb) ≠ 0 := by exact_mod_cast N0.ne'
  obtain ⟨BN, hBN⟩ := DworkFamily.ClearedFamilyPolarisation.exists_finset_notMem_maximal_of_ne_zero Nz
  have t : ∀ g ∈ Gal ((K ⊔ E₀) ⊔ cyc N), (gen (WeightZeroOneTwistedFibre Fp a) g).val.trace = (gen r g).val.trace := fun g hg => by
    refine UnitarySimilitudeShimura.FromSplitPrimes.dense_deg1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (f := fun g => (gen (WeightZeroOneTwistedFibre Fp a) g).val.trace) (f' := fun g => (gen r g).val.trace)
      (continuous_id.matrix_trace.comp_continuousOn VM.2) (continuous_id.matrix_trace.comp_continuousOn rM.2)
      (insert p (insert l (B₁ ∪ (Ba ∪ (Bf ∪ BN))))) (fun P hP o d φ hφ => ?_) hg
    obtain ⟨pP, o⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert Fact.out o
    obtain ⟨lP, o⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert Fact.out o
    obtain ⟨o1, o⟩ := ModularityQuadraticParameters.off_union o
    obtain ⟨o2, o⟩ := ModularityQuadraticParameters.off_union o
    obtain ⟨o3, o4⟩ := ModularityQuadraticParameters.off_union o
    have := hP
    have φK : IsFrob K P φ := ((UnitarySimilitudeShimura.FromSplitPrimes.frob_iff KM hP fun g hg => d hg.1).2 φ).1 hφ
    have dE : Dec P ≤ Gal E₀ := d.trans (Gal_anti (le_sup_right.trans LM))
    have c1 := (hBf P hP o3).2.2 φ φK
    have c2 := (hBa P hP o2 dE).2.2 φ φK
    obtain ⟨g0, g1⟩ := hB₁ P hP o1
    have NP := hBN P hP o4
    have hq := DworkFamily.F.CyclotomicInductionSwitch.qq_modEq_one_of_isFrob N1 NP (Gal_sup_le_right) hφ
    have e := tr_cmp Fp Fl hj fM k0M (KM aK) m0 hc hτ hP pP lP NP g0 g1 hφ hq
    have e' := trace_eq_of_charpoly_map_eq (c1.trans c2.symm)
    exact ιp.injective (e.trans e'.symm)
  have irV : Irr (Gal ((K ⊔ E₀) ⊔ cyc N)) (red (WeightZeroOneTwistedFibre Fp a)) := AutomorphicRepresentationsGL.PotentialAutomorphySpecializations.irr_iso (iso.mono (Gal_anti KM)) irr
  have ig := TensorProductLifting.irr_gen irV
  have ig' := TotallyRealModularity.TwoFieldGluing.irr_of_tr (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen VM.1) (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen rM.1) ig t
  have gi := UnitarySimilitudeShimura.FromSplitPrimes.iso_tr VM.1 rM.1 (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ ig) (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ ig') t
  obtain ⟨X₁, hX₁⟩ := (AutomorphyLiftingStatement.lattice two_pos gi irV).red
  obtain ⟨X₀, hX₀⟩ := id iso
  set X := X₁ * X₀ with hXd
  have hb : IsHom (Gal (K ⊔ E₀)) ρb := fun x hx y hy => by
    have a1 := hX₀ x (Gal_anti hL hx)
    have a2 := hX₀ y (Gal_anti hL hy)
    have a3 := hX₀ _ (mul_mem (Gal_anti hL hx) (Gal_anti hL hy))
    rw [VK.1.red _ (Gal_anti hL hx) _ (Gal_anti hL hy), a1, a2] at a3
    have : X₀ * ρb (x * y) * X₀⁻¹ = X₀ * (ρb x * ρb y) * X₀⁻¹ := by rw [← a3]; group
    simpa using this
  let ρ' : Rep 2 (kl p) := fun g => X⁻¹ * red r g * X
  have h' : IsHom (Gal (K ⊔ E₀)) ρ' := fun x hx y hy => by
    show X⁻¹ * red r (x * y) * X = (X⁻¹ * red r x * X) * (X⁻¹ * red r y * X)
    rw [hr.1.red _ (Gal_anti hL hx) _ (Gal_anti hL hy)]
    group
  have eM : ∀ h ∈ Gal ((K ⊔ E₀) ⊔ cyc N), ρ' h = ρb h := fun h hh => by
    show X⁻¹ * red r h * X = ρb h
    rw [hX₁ h hh, hX₀ h (Gal_anti KM hh), hXd]
    group
  have nor : ∀ g ∈ Gal (K ⊔ E₀), ∀ h ∈ Gal ((K ⊔ E₀) ⊔ cyc N), g * h * g⁻¹ ∈ Gal ((K ⊔ E₀) ⊔ cyc N) := fun g hg h hh =>
    mem_Gal_sup.2 ⟨mul_mem (mul_mem hg (mem_Gal_sup.1 hh).1) (inv_mem hg), DworkFamily.ClearedFamilyPolarisation.conj_mem_gal_cyclotomic g h (mem_Gal_sup.1 hh).2⟩
  have sc := fun g (hg : g ∈ Gal (K ⊔ E₀)) => sc_ex nor (Gal_anti LM) hb h' irr eM hg
  choose! c hc' using sc
  have irL : Irr (Gal (K ⊔ E₀)) ρb := fun V hV => irr V fun h hh => hV h (Gal_anti LM hh)
  have ub : ∀ g, IsUnit (ρb g).val := fun g => Units.isUnit _
  have cM : ∀ h ∈ Gal ((K ⊔ E₀) ⊔ cyc N), c h = 1 := fun h hh => by
    have e := hc' h (Gal_anti LM hh)
    rw [eM h hh] at e
    exact Units.ext (sc_inj (ub h) (by rw [← e, Units.val_one, one_smul])).symm
  have cm : ∀ x ∈ Gal (K ⊔ E₀), ∀ y ∈ Gal (K ⊔ E₀), c (x * y) = c x * c y := fun x hx y hy => by
    have e := hc' _ (mul_mem hx hy)
    rw [h' x hx y hy, Units.val_mul, hc' x hx, hc' y hy, hb x hx y hy, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul] at e
    exact Units.ext (sc_inj (Units.isUnit (ρb x * ρb y)) (by simpa using e)).symm
  have rep : ∀ g, red r g = X * ρ' g * X⁻¹ := fun g => by
    show _ = X * (X⁻¹ * red r g * X) * X⁻¹
    group
  have fin : ∀ g ∈ Gal (K ⊔ E₀), (red r g).val = ((c g : (kl p)ˣ) : kl p) • (X * ρb g * X⁻¹).val := fun g hg => by
    calc (red r g).val = (X * ρ' g * X⁻¹).val := by rw [← rep g]
      _ = X.val * (ρ' g).val * X⁻¹.val := rfl
      _ = X.val * (((c g : (kl p)ˣ) : kl p) • (ρb g).val) * X⁻¹.val := by rw [hc' g hg]
      _ = _ := by simp only [Matrix.mul_smul, Matrix.smul_mul]; rfl
  by_cases hall : ∀ g ∈ Gal (K ⊔ E₀), c g = 1
  · refine ra p K E₀ _ ιp π r ρb 1 p2 rfl tK iq w hr fr one_ne_zero (by simpa using one_mem _) irL ⟨X, fun g hg => Units.ext ?_⟩
    rw [AutomorphicRepresentationsGL.tw_val, fin g hg, hall g hg]
    simp
  push Not at hall
  obtain ⟨g₀, hg₀, n₀⟩ := hall
  obtain ⟨ζ, hζ⟩ := DworkFamily.F.RootOfUnityExponent.ex_prim N1
  set y := ζ - ζ⁻¹ with hy
  have y0 : y ≠ 0 := y_ne (by omega) hζ
  have yK : y ^ 2 ∈ K := K0K (y_sq N1 hζ)
  have fixM : ∀ g ∈ Gal (K ⊔ E₀), g y = y → g ∈ Gal ((K ⊔ E₀) ⊔ cyc N) := fun g hg e =>
    mem_Gal_sup.2 ⟨hg, y_cyc N1 hζ (K0K.trans hL) hg e⟩
  have ne₀ : g₀ y ≠ y := fun e => n₀ (cM _ (fixM _ hg₀ e))
  have neg₀ := (sq_cases yK (Gal_anti hL hg₀)).resolve_left ne₀
  have ne : -y ≠ y := fun e => y0 (self_eq_neg.1 e.symm)
  have sq₀ : c g₀ * c g₀ = 1 := by
    rw [← cm _ hg₀ _ hg₀]
    exact cM _ (fixM _ (mul_mem hg₀ hg₀) (by rw [AlgEquiv.mul_apply, neg₀, map_neg, neg₀, neg_neg]))
  have c₀ : c g₀ = -1 := by
    have : ((c g₀ : (kl p)ˣ) : kl p) * c g₀ = 1 := by rw [← Units.val_mul, sq₀, Units.val_one]
    rcases mul_self_eq_one_iff.1 this with e | e
    · exact absurd (Units.ext e) n₀
    · exact Units.ext e
  have cs : ∀ g ∈ Gal (K ⊔ E₀), c g = sg (kl p) y g := fun g hg => by
    by_cases e : g y = y
    · rw [cM g (fixM g hg e)]; simp [sg, e]
    · have n' := (sq_cases yK (Gal_anti hL hg)).resolve_left e
      have := cM _ (fixM _ (mul_mem hg hg₀) (by rw [AlgEquiv.mul_apply, neg₀, map_neg, n', neg_neg]))
      rw [cm _ hg _ hg₀, c₀] at this
      simp only [sg, e, if_false]
      exact neg_eq_iff_eq_neg.1 (by simpa using this) |>.symm ▸ rfl
  refine ra p K E₀ _ ιp π r ρb y p2 rfl tK iq w hr fr y0 yK irL ⟨X, fun g hg => Units.ext ?_⟩
  have ss : ((sg (kl p) y g : (kl p)ˣ) : kl p) * sg (kl p) y g = 1 := by
    by_cases e : g y = y <;> simp [sg, e]
  have := AutomorphicRepresentationsGL.tw_val (red r) (sg (kl p) y) g
  refine this.trans ?_
  rw [fin g hg, cs g hg, smul_smul, ss, one_smul]
end TotallyRealModularity.D
end
end
