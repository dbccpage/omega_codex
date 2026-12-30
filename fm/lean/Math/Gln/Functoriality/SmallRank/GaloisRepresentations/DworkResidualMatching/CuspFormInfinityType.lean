import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.SupercuspidalBaseChange
section

open IsDedekindDomain

namespace DworkFamily

theorem T.range_rev (n : ℕ) : (Multiset.range n).map (fun k => n - 1 - k) = Multiset.range n := by
  refine (Multiset.Nodup.ext ?_ (Multiset.nodup_range n)).2 fun x => ?_
  · refine Multiset.Nodup.map_on (fun a ha b hb h => ?_) (Multiset.nodup_range n)
    have h' : n - 1 - a = n - 1 - b := h
    simp only [Multiset.mem_range] at ha hb
    omega
  · simp only [Multiset.mem_map, Multiset.mem_range]
    exact ⟨fun ⟨k, hk, e⟩ => by omega, fun h => ⟨n - 1 - x, by omega, by omega⟩⟩

theorem T.apM_one (n : ℕ) : PolarisedDeformation.apM n 1 = (Multiset.range n).map fun k : ℕ => ((n : ℂ) - 1) / 2 - k := by
  unfold PolarisedDeformation.apM
  conv_lhs => rw [← T.range_rev n]
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun k hk => ?_
  have hk' : k < n := Multiset.mem_range.1 hk
  have e : ((n - 1 - k : ℕ) : ℂ) = (n : ℂ) - 1 - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  simp only [Function.comp_apply, e, Nat.cast_one, one_mul]
  ring

theorem T.cuspFormInfinitesimalChar_holds : T.CuspFormInfinitesimalChar := by
  intro F _ n π hn hu
  obtain ⟨⟨m, hm, φ, hφ⟩, e, fs, fi⟩ := RamanujanSelberg.up F ⟨⟨n, π⟩, hn, hu⟩
  obtain rfl : m = n := e
  refine ⟨φ, hφ, fun P hP v hv hS => ?_, fun hA τ => ?_⟩
  · have e : (PolarisedDeformation.pt F P hP).v = v := HeightOneSpectrum.ext hv.symm
    obtain ⟨hP', s⟩ := hS
    subst e
    exact fs _ s
  · have h := fi τ
    have e : π.inf τ = PolarisedDeformation.apM m 1 := hA τ
    rw [← T.apM_one, ← e]
    exact h
end DworkFamily
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Polynomial
open scoped Pointwise

noncomputable section
namespace DworkFamily.SatakeParameterLemmas

theorem sat_unique {F : Type} [Field F] [NumberField F] {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {φ : RamanujanSelberg.G F n → ℂ} (h0 : φ ≠ 0) {a b : Multiset ℂ} (ha : RamanujanSelberg.Sat v φ a) (hb : RamanujanSelberg.Sat v φ b) : a = b := by
  obtain ⟨-, -, ⟨ϖ, hϖ⟩, -⟩ := RamanujanSelberg.hkL F n v
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := not_forall.1 fun h => h0 (funext h)
  have hq : (0 : ℝ) < RamanujanSelberg.q v := by
    unfold RamanujanSelberg.q
    exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot)
  have hs : ∀ i ≤ n, a.esymm i = b.esymm i := fun i hi => by
    have h3 := (ha.2.2 ϖ hϖ i hi g).symm.trans (hb.2.2 ϖ hϖ i hi g)
    have h4 : ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ (i * (n - i)) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 hq).ne')
    exact mul_left_cancel₀ h4 (mul_right_cancel₀ hg h3)
  apply AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj
  unfold AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ha.1, hb.1]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hs j (by simpa [Nat.lt_succ_iff] using hj)]

variable {l n : ℕ} [Fact l.Prime]

theorem hp_eq {K : Fld} [NumberField K] (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (e : ℤ) (P : Ideal Zb) (hP : P.IsMaximal) :
    PolarisedDeformation.hp π e P hP = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v)).map fun α => (GaloisComparison.qq K P : ℂ) ^ e * α) := by
  unfold PolarisedDeformation.hp AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol
  rw [Multiset.map_map]
  rfl

theorem sat_conj {K : Fld} [NumberField K] [IsCMField K] {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℕ}
    {R : Rep n (Ol l)} (r : IsRep (Gal K) R) (pol : PolarisedDeformation.IsPolarisedOnTraces₂ (2 * e) (PolarisedDeformation.kp K) K (eps l) (gen R)) {c₀ : G}
    (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c₀) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (f1 : PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι K P R (PolarisedDeformation.hp π e P hP))
    (f2 : PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι K (c₀ • P) R (PolarisedDeformation.hp π e (c₀ • P) (WeilDeligneTheory.smul_max hP c₀))) :
    AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K (c₀ • P) (WeilDeligneTheory.smul_max hP c₀)).v) = (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v)).map (·⁻¹) := by
  have m0 : c₀ ∈ Gal (PolarisedDeformation.kp K) := PolarisedDeformation.kb.conj_mem hc
  have hres : ∀ x : K, c₀ (x : Qb) = (cj x : Qb) := conj_res hc
  have n0 : c₀ ∉ Gal K := fun h => IsCMField.complexConj_ne_one K (AlgEquiv.ext fun x => Subtype.ext (by
    have := hres x
    rw [gal_iff.1 h] at this
    exact this.symm))
  have hinv : ∀ x : K, c₀⁻¹ (x : Qb) = (cj x : Qb) := fun x => by
    refine (AlgEquiv.symm_apply_eq _).2 ?_
    rw [hres, complexConj_complexConj₂]
  have hsk : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr c₀ K K := fun g => ⟨conj_mem hres, fun hg => by
    have := conj_mem (s := c₀⁻¹) hinv hg
    simpa [mul_assoc] using this⟩
  have := hP
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
  have hm : IsFrob K (c₀ • P) (c₀ * φ * c₀⁻¹) :=
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.frob (P := P) hsk).2 (by simpa [mul_assoc] using hφ)
  have g1 := f1.2 φ hφ
  have g2 := f2.2 _ hm
  have hg := r.1.gen
  rw [show (c₀ * φ * c₀⁻¹)⁻¹ = c₀ * φ⁻¹ * c₀⁻¹ by group,
    PolarisedDeformation.ka.charpoly_conj_eq_of_polarised hg pol m0 n0 hsk ι (inv_mem hφ.1), inv_inv] at g2
  rw [hp_eq] at g1 g2
  rw [← Matrix.charpoly_map, PolarisedDeformation.ka.charpoly_eq_poly_of_roots] at g1
  have hi : ((gen R φ⁻¹).val.map ι) * ((gen R φ).val.map ι) = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, ← hg _ (inv_mem hφ.1) _ hφ.1, inv_mul_cancel,
      hg.one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have cpi := AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_inv₂ (PolarisedDeformation.ka.charpoly_eq_poly_of_roots _) hi
  have M1 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj g1
  have e6 : ((eps l φ⁻¹ ^ (2 * e))⁻¹ • (gen R φ).val).map ι.toRingHom =
      ι (eps l φ⁻¹ ^ (2 * e))⁻¹ • (gen R φ).val.map ι := by ext i j; simp
  rw [← Matrix.charpoly_map, e6, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_smul₂ cpi] at g2
  have M2 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj g2
  rw [show ((gen R φ⁻¹).val.map ι).charpoly.roots = _ from M1] at M2
  have hw : φ⁻¹ ∈ WeilDeligneTheory.WW K P := inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ)
  have ep : eps l φ⁻¹ = ((GaloisComparison.qq K P : Ql l))⁻¹ := by
    rw [WeilDeligneTheory.eps_W hl hw, WeilDeligneTheory.deg_inv (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ), WeilDeligneTheory.deg_frob hφ, zpow_neg_one]
  have hq : GaloisComparison.qq K (c₀ • P) = GaloisComparison.qq K P := AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.qq hsk P
  have q0 : (GaloisComparison.qq K P : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P)).ne'
  rw [ep, inv_pow, inv_inv, map_pow, map_natCast] at M2
  simp only [hq, zpow_natCast] at M2
  refine (Multiset.map_injective (mul_right_injective₀ (pow_ne_zero e q0))) ?_
  rw [← M2, Multiset.map_map, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp_apply]
  rw [mul_inv, pow_mul]
  field_simp
  ring

theorem sat_dual (hn : n.Prime) (hn2 : n ≠ 2) {F : Fld} [NumberField F] [IsCMField F] {π : AutomorphicRepresentationsGL.Cusp F (Fin n)}
    {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} (pol : PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps l) (gen R)) (h : PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) R)
    {φ : RamanujanSelberg.G F n → ℂ} (h0 : φ ≠ 0)
    (hS : ∀ (P : Ideal Zb) (hP : P.IsMaximal) (v : HeightOneSpectrum (𝓞 F)), v.asIdeal = P.under (𝓞 F) →
      PolarisedDeformation.Sph π P → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt F P hP).v))) :
    ∃ B' : Finset ℕ, ∀ v v' : HeightOneSpectrum (𝓞 F), (∀ p ∈ B', p.Prime → (p : 𝓞 F) ∉ v.asIdeal) →
      (∀ x : 𝓞 F, x ∈ v.asIdeal ↔ IsCMField.ringOfIntegersComplexConj F x ∈ v'.asIdeal) →
      ∀ a b, RamanujanSelberg.Sat v φ a → RamanujanSelberg.Sat v' φ b → b = a.map (·⁻¹) := by
  obtain ⟨r, B, hB⟩ := h
  obtain ⟨c₀, hc⟩ := PolarisedDeformation.ka.exists_conj
  have hres : ∀ x : F, c₀ (x : Qb) = (cj x : Qb) := conj_res hc
  have hinv : ∀ x : F, c₀⁻¹ (x : Qb) = (cj x : Qb) := fun x => by
    refine (AlgEquiv.symm_apply_eq _).2 ?_
    rw [hres, complexConj_complexConj₂]
  have h2e : 2 * ((n - 1) / 2) = n - 1 := by
    obtain ⟨k, hk⟩ := hn.odd_of_ne_two hn2
    omega
  have pol' : PolarisedDeformation.IsPolarisedOnTraces₂ (2 * ((n - 1) / 2)) (PolarisedDeformation.kp F) F (eps l) (gen R) := by
    rw [h2e]
    exact pol
  refine ⟨insert l B, fun v v' hv hvv a b ha hb => ?_⟩
  obtain ⟨P, hP, hPv⟩ := WeilDeligneTheory.exists_over F v
  have hoff : Off (insert l B) P := fun p hp hpp hmem => hv p hp hpp (by
    rw [← hPv]
    show algebraMap (𝓞 F) Zb (p : 𝓞 F) ∈ P
    simpa using hmem)
  have hoffB : Off B P := fun p hp => hoff p (Finset.mem_insert_of_mem hp)
  have hl : (l : Zb) ∉ P := hoff l (Finset.mem_insert_self _ _) Fact.out
  have hQ := WeilDeligneTheory.smul_max hP c₀
  have hoffQ : Off B (c₀ • P) := AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul hoffB
  have key : ∀ x : 𝓞 F, c₀⁻¹ • algebraMap (𝓞 F) Zb x =
      algebraMap (𝓞 F) Zb (IsCMField.ringOfIntegersComplexConj F x) := fun x =>
    RingOfIntegers.ext (hinv (x : F))
  have hQv : v'.asIdeal = (c₀ • P).under (𝓞 F) := by
    ext x
    have hcc : IsCMField.ringOfIntegersComplexConj F (IsCMField.ringOfIntegersComplexConj F x) = x :=
      RingOfIntegers.ext (IsCMField.complexConj_apply_apply F _)
    have h1 := hvv (IsCMField.ringOfIntegersComplexConj F x)
    rw [hcc, ← hPv] at h1
    rw [← h1]
    show _ ↔ algebraMap (𝓞 F) Zb x ∈ c₀ • P
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, key]
    rfl
  obtain ⟨s1, f1⟩ := hB P hP hoffB
  obtain ⟨s2, f2⟩ := hB _ hQ hoffQ
  rw [sat_unique h0 ha (hS P hP v hPv.symm s1), sat_unique h0 hb (hS _ hQ v' hQv s2)]
  exact sat_conj r pol' hc hP hl f1 f2

end DworkFamily.SatakeParameterLemmas
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Polynomial

noncomputable section
namespace DworkFamily.St

theorem compatibleSystemAutomorphy_of (fma : DworkFamily.FontaineMazurCompatibleSystem₂) (lat : DworkFamily.T.StableLatticeExists₅) (cusp2 : DworkFamily.T.CuspFormInfinitesimalChar) : DworkFamily.St.FontaineMazurSystemsOddPrimeRank := by
  intro n hn hn2
  refine ⟨PolarisedDeformation.PrimeOrderBound n, ?_⟩
  intro e F E _ _ φ₀ r H B P₁ P₂ hE hH hrep polarization_condition hfrob hfin hcris he hJ hP₁ hP₂ hfar hs₁ hs₂ h2₁ h2₂ hnP₁ hnP₂ hty hclo
  have hfd : FiniteDimensional ℚ F := inferInstance
  have hL : ∀ (l : ℕ) [Fact l.Prime] (ι : AutomorphyLiftingStatement.Ql l ≃+* ℂ), ∃ (X : GL (Fin n) (AutomorphyLiftingStatement.Ql l)) (R : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol l)),
      ∀ g ∈ CharactersWithLocalConditions.Gal F, AutomorphyLiftingStatement.gen R g = X * r l ι g * X⁻¹ := fun l _ ι => lat l n F hfd (r l ι) (hrep l ι)
  obtain ⟨X, R, hX⟩ : ∃ (X : ∀ (l : ℕ) [Fact l.Prime], (AutomorphyLiftingStatement.Ql l ≃+* ℂ) → GL (Fin n) (AutomorphyLiftingStatement.Ql l))
      (R : ∀ (l : ℕ) [Fact l.Prime], (AutomorphyLiftingStatement.Ql l ≃+* ℂ) → AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol l)),
      ∀ (l : ℕ) [Fact l.Prime] (ι : AutomorphyLiftingStatement.Ql l ≃+* ℂ), ∀ g ∈ CharactersWithLocalConditions.Gal F,
        AutomorphyLiftingStatement.gen (R l ι) g = X l ι * r l ι g * (X l ι)⁻¹ :=
    ⟨fun l _ ι => (hL l ι).choose, fun l _ ι => (hL l ι).choose_spec.choose,
      fun l _ ι => (hL l ι).choose_spec.choose_spec⟩
  have hcr : ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal CharactersWithLocalConditions.Zb), C < l → P.IsMaximal → (l : CharactersWithLocalConditions.Zb) ∈ P →
      PadicHodge.D.cris n l F P (R l ι) ∧ PadicHodge.D.dR n l F P (R l ι) (PolarisedDeformation.eta l n) := by
    obtain ⟨C, hC⟩ := hcris
    exact ⟨C, fun l _ ι P hl hP hlP => SatakeParameterLemmas.cris_lift (hrep l ι) (hX l ι) hP hlP (hC l ι P hl hP hlP)⟩
  have hty' : ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] ι, C < l →
      PolarisedDeformation.TyG ι F P₁ (R l ι) e ∧ PolarisedDeformation.TyG ι F P₂ (R l ι) e := by
    obtain ⟨C, hC⟩ := hty
    obtain ⟨C₁, h₁⟩ := SatakeParameterLemmas.exists_off P₁ hP₁
    obtain ⟨C₂, h₂⟩ := SatakeParameterLemmas.exists_off P₂ hP₂
    refine ⟨max C (max e (max C₁ C₂)), fun l inst ι hl => ?_⟩
    have hlC : C < l := lt_of_le_of_lt (le_max_left _ _) hl
    have hle : e < l := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hl
    have hl1 : C₁ < l := by omega
    have hl2 : C₂ < l := by omega
    exact ⟨SatakeParameterLemmas.galoisType_of_hasTameInertialType ι (hrep l ι) (hX l ι) hn.pos he hJ hle.ne hP₁ (h₁ l inst.out hl1) (hC l ι hlC).1,
      SatakeParameterLemmas.galoisType_of_hasTameInertialType ι (hrep l ι) (hX l ι) hn.pos he hJ hle.ne hP₂ (h₂ l inst.out hl2) (hC l ι hlC).2⟩
  obtain ⟨π, hW, hA⟩ := fma n e F E φ₀ R H B P₁ P₂ hn hn2 hE hH
    (fun l _ ι => ⟨SatakeParameterLemmas.lift_rep (hrep l ι) (hX l ι), SatakeParameterLemmas.pol_lift (hrep l ι) (hX l ι) (polarization_condition l ι)⟩)
    (fun l _ ι P hP hB hl => SatakeParameterLemmas.frobCharpoly_integral_lift ι (hX l ι) (hfrob l ι P hP hB hl).1 (hfrob l ι P hP hB hl).2)
    (fun l _ ι P hP hl => SatakeParameterLemmas.fin_lift (hrep l ι) (hX l ι) (hfin l ι P hP hl))
    hcr hfar (SatakeParameterLemmas.spl_of hs₁) (SatakeParameterLemmas.spl_of hs₂) h2₁ h2₂ hnP₁ hnP₂ hty' hclo
  obtain ⟨φ, hc, hS, hI⟩ := cusp2 F n π hn.pos hW.1.1
  obtain ⟨ι₂⟩ := CellEstimates.HeckeCongruences.exists_iota 2
  refine ⟨φ, hc, hI ((PolarisedDeformation.kb.weight_zero_iff_arith_progression_one π).1 hW.2),
    SatakeParameterLemmas.sat_dual hn hn2 (SatakeParameterLemmas.pol_lift (hrep 2 ι₂) (hX 2 ι₂) (polarization_condition 2 ι₂)) (hA 2 ι₂) hc.ne hS, fun l _ ι => ?_⟩
  obtain ⟨_, B', hB'⟩ := hA l ι
  refine ⟨B', fun P v hP hoff hl hv => ?_⟩
  obtain ⟨hsph, _, hfr⟩ := hB' P hP hoff
  refine ⟨AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt F P hP).v), hS P hP v hv hsph, fun f hf => ?_⟩
  have h1 := hfr f hf
  rw [SatakeParameterLemmas.charpoly_lift (hX l ι) (inv_mem hf.1)] at h1
  refine h1.trans ?_
  unfold PolarisedDeformation.hp
  rw [SatakeParameterLemmas.q_eq hv, ← SatakeParameterLemmas.sqrt_pow hn hn2]

end DworkFamily.St

end
end
