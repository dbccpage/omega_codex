import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.ConstantTraceCosets
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.MultiplicativeLocalFactor
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace TotallyRealModularity.TateModuleCompatibility
variable {l : ℕ} [Fact l.Prime]

theorem pos_deg {x : Pt} {g : G} (hg : g ∈ x.W) {d : ℕ} (hd : deg x.k x.P g = d) :
    g ∈ Gal x.k ∧ (∀ y : Zb, g • y - y ^ (x.q ^ d) ∈ x.P) ∧
      ∃ φ τ, IsFrob x.k x.P φ ∧ τ ∈ LocalInertiaGroup x.k x.P ∧ g = φ ^ d * τ := by
  have := x.fd; have := x.max
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob x.k x.P
  have hτ := WeilDeligneTheory.frob_dec hφ hg
  rw [hd, zpow_natCast] at hτ
  have ge : g = φ ^ d * ((φ ^ d)⁻¹ * g) := by group
  refine ⟨((weil'.le x).2 hg).2, fun y => ?_, φ, _, hφ, hτ, ge⟩
  rw [ge]
  exact ConstantTraceCosets.mul_inertia_smul_sub_pow_mem (pow_mem (WeilDeligneTheory.frob_loc hφ).1 d) (PolarisedDeformation.ke.frob_pow hφ d) hτ.1 y

theorem dimP_shift_eq {x : Pt} (c : ℝ) (φ : Par x) : SymmetricPowerDeduction.Loc.parameterDim (SymmetricPowerDeduction.Loc.shift c φ) = SymmetricPowerDeduction.Loc.parameterDim φ := by
  simp [SymmetricPowerDeduction.Loc.parameterDim, SymmetricPowerDeduction.Loc.shift, Multiset.map_map]

theorem nrm_sqrt (x : Pt) {g : G} {d : ℕ} (hd : deg x.k x.P g = -d) :
    nrm x.k x.P (((1 - ((2 : ℕ) : ℝ)) / 2 : ℝ) : ℂ) g = ((√((x.q ^ d : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [nrm_real, hd]
  congr 1
  rw [Real.sqrt_eq_rpow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; push_cast; ring

theorem localGlobalCompatibility_of_j_integral (mf : ModularityTotallyRealSubfields) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (sm : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (B : EllipticTateModule.T.MinimalModelComparison) (X : EllipticTateModule.T.TateModuleExistence) (T : EllipticTateModule.T.TateModuleGoodReduction)
    (pu : RamanujanSelberg.UnramifiedParameterSatakeMatch) (fa : TotallyRealFieldWithFrobeniusPower) (pg : PotentiallyGoodReduction) {k : Fld} [NumberField k] [IsTotallyReal k] (W : WeierstrassCurve k)
    [W.IsElliptic] (π : Cusp k (Fin 2)) (hW : QuaternionJacquetLanglands.IsWeightTwo π) (hM : ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v)
    (e0 : ℕ → Fin 2 → EllipticTateModule.Pt (W.map (algebraMap k Qb))) (ρ : Rep 2 ℤ_[l]) (ι : Ql l ≃+* ℂ)
    (hT : EllipticTateModule.Tate k (W.map (algebraMap k Qb)) e0 ρ) (v : Pl k) (hl : (l : Zb) ∉ (ptV k v).P) (hj : IsJIntegralAt₂ W v) :
    wdPar (ptV k v) ι (fun g => (gen (EllipticTateModule.du ρ) g).val) =
      SymmetricPowerDeduction.Loc.shift ((1 - ((2 : ℕ) : ℝ)) / 2) (Cusp.par (ptV k v) π) := by
  have hP := (ptV k v).max
  have hv := (ptV k v).ov
  have Bk := ConstantTraceCosets.goodAt_compare_good B W W.isUnit_Δ.ne_zero hP v hv
  obtain ⟨N, fN, gN, hN⟩ := pg k _ _ Bk.1 hP (ConstantTraceCosets.jIntegralAtPrime_of_jIntegral W v hj hv)
  have AT := fun {g : G} {d : ℕ} => @ConstantTraceCosets.generalLinearAtP₂ k _ mf C sm B X T pu fa _ W _ π hW hM v N fN gN hN g d
  have HR := ((X k _ Bk.1).2.2.2.2 l).2 e0 ρ hT
  have := (ptV k v).fd
  obtain ⟨φ0, hφ0⟩ := WeilDeligneTheory.ex_frob k (ptV k v).P
  have := (ptV k v).max
  obtain ⟨g1, c1, -⟩ := pos_deg (x := ptV k v) (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ0) (d := 1) (by have := WeilDeligneTheory.deg_frob hφ0; exact_mod_cast this)
  obtain ⟨K0, -, fK0, hz, hd2, α0, β0, b0, -, -, -, hρ0⟩ := AT g1 c1 one_pos
  refine weilDeligne_param_eq_at_place ρ ι HR.1 HR.2.1 hl _ (by rw [dimP_shift_eq]; exact hd2) (fun g hg hpos => ?_)
    ⟨fun _ e he => ?_, fun _ => ⟨K0, fK0, fun σ hσ hK => (hρ0 l e0 ρ hT hl).1 σ ⟨hσ.1, hK⟩⟩⟩
  · have hd : deg (ptV k v).k (ptV k v).P g = ((deg (ptV k v).k (ptV k v).P g).toNat : ℕ) := by omega
    obtain ⟨gk, gc, -⟩ := pos_deg hg hd
    obtain ⟨_, _, _, _, _, α, β, b, -, hs, hZ, hr⟩ := AT gk gc (by omega)
    have z1 := hZ (tau weil' (ptV k v) g⁻¹) (-1)
    rw [zpow_neg_one] at z1
    rw [(hr l e0 ρ hT hl).2, map_intCast, map_intCast, parameterCharacter_eq_invariant weil', AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_shift, z1,
      nrm_sqrt _ (by rw [deg_inv hg, hd])]
    have q0 : (0 : ℝ) < ((GaloisComparison.qq k (ptV k v).P ^ (deg (ptV k v).k (ptV k v).P g).toNat : ℕ) : ℝ) := by
      have := q_one (ptV k v); positivity
    have s0 : ((√((GaloisComparison.qq k (ptV k v).P ^ (deg (ptV k v).k (ptV k v).P g).toNat : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 q0).ne'
    simp only [neg_neg, zpow_one]
    rw [hs]
    field_simp
    rfl
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 he
    exact hz a ha


theorem eps_pow (g : G) (d : ℕ) : eps l (g ^ d) = eps l g ^ d := by
  induction d with
  | zero =>
    have h := LocalLiftingRing.B.eps_mul (l := l) 1 1
    rw [mul_one] at h
    have h0 : eps l 1 ≠ 0 := by simp [eps]
    rw [pow_zero, pow_zero]
    exact (mul_eq_left₀ h0).1 h.symm
  | succ d ih => rw [pow_succ, LocalLiftingRing.B.eps_mul, ih, pow_succ]

theorem eps_pos {x : Pt} (hl : (l : Zb) ∉ x.P) {g : G} (hg : g ∈ x.W) {d : ℕ} (hd : deg x.k x.P g = d) :
    eps l g = (x.q : Ql l) ^ d := by
  obtain ⟨-, -, φ, τ, hφ, hτ, rfl⟩ := pos_deg hg hd
  rw [LocalLiftingRing.B.eps_mul, LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia x.max hl hτ.1, mul_one, eps_pow, LocalLiftingRing.B.eps_frob x.max hl hφ]

theorem units_inv {δ : G → ℤˣ} {H : Subgroup G} (hh : ∀ g ∈ H, ∀ h ∈ H, δ (g * h) = δ g * δ h) {g : G}
    (hg : g ∈ H) : δ g⁻¹ = δ g := by
  have h1 := hh 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h1
  have one : δ 1 = 1 := left_eq_mul.1 h1
  have h2 := hh g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, one] at h2
  rw [eq_inv_of_mul_eq_one_right h2.symm, Int.units_inv_eq_self]

theorem chP_singleton_apply {x : Pt} (a : IrrF x × ℝ) (g : G) :
    chP x ({a} : Par x) g = a.1.1.1 g * seg x a.1.2 a.2 g := by
  show (Multiset.map (fun a : IrrF x × ℝ => a.1.1.1 * seg x a.1.2 a.2) ({a} : Multiset (IrrF x × ℝ))).sum g = _
  rw [Multiset.map_singleton, Multiset.sum_singleton]; rfl

theorem localGlobalCompatibility_of_not_j_integral (H : FrobeniusRootsBaseChange.Hy) (hPM : EllipticTateModule.T.PointMapAdditive) {k : Fld} [NumberField k] [IsTotallyReal k] (W : WeierstrassCurve k)
    [W.IsElliptic] (π : Cusp k (Fin 2)) (hW : QuaternionJacquetLanglands.IsWeightTwo π) (hM : ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v)
    (e0 : ℕ → Fin 2 → EllipticTateModule.Pt (W.map (algebraMap k Qb))) (ρ : Rep 2 ℤ_[l]) (ι : Ql l ≃+* ℂ)
    (hT : EllipticTateModule.Tate k (W.map (algebraMap k Qb)) e0 ρ) (v : Pl k) (hl : (l : Zb) ∉ (ptV k v).P) (hj : ¬ IsJIntegralAt₂ W v) :
    wdPar (ptV k v) ι (fun g => (gen (EllipticTateModule.du ρ) g).val) =
      SymmetricPowerDeduction.Loc.shift ((1 - ((2 : ℕ) : ℝ)) / 2) (Cusp.par (ptV k v) π) := by
  have hP := (ptV k v).max
  have ev : pl k (ptV k v).P hP = v := FrobeniusRootsBaseChange.place_ptV v
  obtain ⟨δ, hh, hN, -, -, hmain⟩ := H.mz k W (ptV k v).P hP (by rwa [ev])
  obtain ⟨ax, φ1, -, axδ⟩ := FrobeniusRootsBaseChange.par_form H hPM W π hW hM v hh hN hmain
  obtain ⟨⟨Xm, tri⟩, ram⟩ := hmain l e0 ρ hl hT
  have Bk := ConstantTraceCosets.goodAt_compare_good H.br W W.isUnit_Δ.ne_zero hP v (ptV k v).ov
  have HR := ((H.tx k _ Bk.1).2.2.2.2 l).2 e0 ρ hT
  have d2 : SymmetricPowerDeduction.Loc.parameterDim (Cusp.par (ptV k v) π) = 2 := (LocalCoefficients.Det.parOps H.S 2 (ptV k v) π).2.2.2.2.1
  rw [φ1] at d2 ⊢
  refine weilDeligne_param_eq_at_place ρ ι HR.1 HR.2.1 hl _ (by rw [dimP_shift_eq]; exact d2) (fun g hg hpos => ?_)
    ⟨fun ⟨K, fK, hK⟩ => ?_, fun h => ?_⟩
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, deg (ptV k v).k (ptV k v).P g = d := ⟨(deg (ptV k v).k (ptV k v).P g).toNat, by omega⟩
    have gD : g ∈ AutomorphyLiftingStatement.loc k (ptV k v).P := (weil'.le _).2 hg
    obtain ⟨-, t00, t11⟩ := tri g gD
    have ht : (ρ g).val.trace = ((δ g : ℤ) : ℤ_[l]) * (EllipticTateModule.ez l g : ℤ_[l]) + ((δ g : ℤ) : ℤ_[l]) := by
      rw [← Matrix.trace_units_conj Xm (ρ g).val,
        show Xm.val * (ρ g).val * (Xm⁻¹).val = (Xm * ρ g * Xm⁻¹).val from rfl, Matrix.trace_fin_two, t00, t11]
    have ce : cl l (EllipticTateModule.ez l g : ℤ_[l]) = eps l g := rfl
    rw [ht, map_add, map_mul, map_intCast, ce, eps_pos hl hg hd, map_add, map_mul, map_intCast, map_pow,
      map_natCast]
    have sh : SymmetricPowerDeduction.Loc.shift ((1 - ((2 : ℕ) : ℝ)) / 2) ({((ax, 1), (0 : ℝ))} : Par (ptV k v)) =
        {((ax, 1), 0 + (1 - ((2 : ℕ) : ℝ)) / 2)} := rfl
    have e : chP (ptV k v) (SymmetricPowerDeduction.Loc.shift ((1 - ((2 : ℕ) : ℝ)) / 2) ({((ax, 1), (0 : ℝ))} : Par (ptV k v))) g⁻¹ =
        ax.1 g⁻¹ * seg (ptV k v) 1 (((0 + (1 - ((2 : ℕ) : ℝ)) / 2 : ℝ)) : ℂ) g⁻¹ :=
      (congrArg (fun φ => chP (ptV k v) φ g⁻¹) sh).trans (chP_singleton_apply _ _)
    rw [e, axδ _ (inv_mem hg), units_inv hh gD, seg, Finset.sum_apply, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [nrm, deg_inv hg, hd]
    push_cast
    norm_num
    ring
  · have := fK
    obtain ⟨g, ⟨gI, gK⟩, gne⟩ := ram (k ⊔ K) le_sup_left inferInstance
    exact absurd (hK g ⟨gI, Gal_anti le_sup_left gK⟩ (Gal_anti le_sup_right gK)) gne
  · exact absurd (h ((ax, 1), 0 + (1 - ((2 : ℕ) : ℝ)) / 2) (Multiset.mem_map.2 ⟨_, Multiset.mem_singleton_self _, rfl⟩))
      one_ne_zero

end TotallyRealModularity.TateModuleCompatibility
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace TotallyRealModularity

theorem localGlobalCompatibilityOfInputs_holds : LocalGlobalCompatibilityOfInputs := by
  intro mf C S sm ru pu fa pg mz st bg od tx tg br a21 bf du gd se ine ch pm k _ _ W _ π hW hM l _ e ρ ι hT v hl
  refine Eq.trans ?_ (LocalCoefficients.Det.parOps S 2 (ptV k v) π).2.2.2.1.symm
  by_cases hj : IsJIntegralAt₂ W v
  · exact TateModuleCompatibility.localGlobalCompatibility_of_j_integral mf C sm br tx tg pu fa pg W π hW hM e ρ ι hT v hl hj
  · exact TateModuleCompatibility.localGlobalCompatibility_of_not_j_integral ⟨mf, C, S, sm, ru, pu, fa, mz, st, bg, od, tx, tg, br, a21, bf, du, gd, se, ine, ch⟩ pm W π hW hM
      e ρ ι hT v hl hj

end TotallyRealModularity
end
end
