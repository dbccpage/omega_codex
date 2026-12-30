import Gln.Functoriality.SmallRank.EllipticCurves.OverCMFields.Statements
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.TateModule
import Gln.Functoriality.SmallRank.LFunctions.EllipticCurvesOverCMFields.MultiplicativeLocalFactor
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeilCM.InertiaInvariants
import Gln.Functoriality.SmallRank.EllipticCurves.OverCMFields.ConductorStatements
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.LocalParameter
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)
open TotallyRealModularity (pl IsJIntegralAt₂)
open AutomorphicTensorProduct (cf)
open WeilDeligneTheory (ptV)
noncomputable section
namespace ModularityOverCMFields.LocalGlobalCompatibilityCM
variable {k : Fld} [NumberField k]

theorem inf_w0 [IsCMField k] {π : Cusp k (Fin 2)} (h : ∀ w, π.parC w = {(1, 0), (-1, 0)}) (φ : k →+* ℂ) :
    π.inf φ = {1 / 2, -1 / 2} := by
  have hc : ¬ (InfinitePlace.mk φ).IsReal := by
    rw [InfinitePlace.not_isReal_iff_isComplex]
    exact IsTotallyComplex.isComplex _
  unfold Cusp.inf
  rw [dif_neg hc]
  split_ifs
  · rw [h]; simp [AutomorphicRepresentationsGL.pz]
  · rw [h]; simp [AutomorphicRepresentationsGL.antiholomorphicExponents]
    rw [show (-(-1 / 2) : ℂ) = 2⁻¹ by norm_num, show (-1 / 2 : ℂ) = -2⁻¹ by norm_num]
    exact Multiset.pair_comm _ _

theorem isModularSum_of_satake_eq (W : WeierstrassCurve k) [W.IsElliptic] [IsCMField k] {π : Cusp k (Fin 2)} (w0 : W0 π)
    (hM : ∀ v, TotallyRealModularity.Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = TotallyRealModularity.sE W v) : IsIsobaricModular k W {cf π two_pos} := by
  refine ⟨?_, ?_, ?_, fun P hP g => ?_⟩
  · intro σ hσ
    rw [Multiset.mem_singleton.1 hσ]
    exact w0.1
  · simp only [AutomorphicTensorProduct.rank, Multiset.map_singleton, Multiset.sum_singleton]
  · intro φ
    have : BaseChangeAndInduction.isobaricInfinitesimalCharacter {cf π two_pos} φ = π.inf φ := Multiset.singleton_bind _ _
    rw [this]
    exact inf_w0 w0.2.1 φ
  · obtain ⟨a, b⟩ := hM _ g
    refine ⟨fun σ hσ => ?_, (Multiset.singleton_bind _ _).trans b⟩
    rw [Multiset.mem_singleton.1 hσ]
    exact a

theorem form_mk (fd : FiniteDimensional ℚ k) {v₁ v₂ : IsDedekindDomain.HeightOneSpectrum (𝓞 k)} (e : v₁ = v₂) (P : Ideal Zb)
    (m : P.IsMaximal) (o₁ o₂) (π : Cusp k (Fin 2)) (δ : G → ℤˣ)
    (h : ∃ b : WeilDeligneTheory.BoundedIrreducibleWeilCharacter k P, Cusp.par (WeilDeligneTheory.Pt.mk k fd v₁ P m o₁) π = {((b, 1), 0)} ∧ b.1 1 = 1 ∧ ∀ g ∈ WeilDeligneTheory.WW k P, b.1 g = ((δ g : ℤ) : ℂ)) :
    ∃ b : WeilDeligneTheory.BoundedIrreducibleWeilCharacter k P, Cusp.par (WeilDeligneTheory.Pt.mk k fd v₂ P m o₂) π = {((b, 1), 0)} ∧ b.1 1 = 1 ∧ ∀ g ∈ WeilDeligneTheory.WW k P, b.1 g = ((δ g : ℤ) : ℂ) := by
  subst e; exact h

end ModularityOverCMFields.LocalGlobalCompatibilityCM
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace ModularityOverCMFields.LocalGlobalCompatibilityCM
open ModularityOverCMFields.NonintegralJLocalFactor WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open PolarisedDeformation (pt)

theorem form (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hs : TotallyRealFunctoriality.SmallExponentRigidity) {K : Fld} [NumberField K] [IsCMField K] (π : Cusp K (Fin 2)) (w0 : W0 π)
    (P : Ideal Zb) (hP : P.IsMaximal) (δ : G → ℤˣ) (hh : ∀ g ∈ loc K P, ∀ h ∈ loc K P, δ (g * h) = δ g * δ h)
    (hz : ∀ g d a, ModularityOverCMFields.Z.ActsAsFrobeniusPow₂ K P g d → 0 < d → ModularityOverCMFields.Z.Eig π P hP g a →
      a = (δ g : ℂ) * (√(GaloisComparison.qq K P) : ℝ) ^ d ∨ a = (δ g : ℂ) / (√(GaloisComparison.qq K P) : ℝ) ^ d) :
    ∃ b : BoundedIrreducibleWeilCharacter K P, Cusp.par (pt K P hP) π = {((b, 1), 0)} ∧ b.1 1 = 1 ∧ ∀ g ∈ WW K P, b.1 g = ((δ g : ℤ) : ℂ) := by
  have Wl := LocalCoefficients.wlf.weil
  set x := PolarisedDeformation.pt K P hP with hx
  have tE : ModularityOverCMFields.Z.tr π P hP = WeilDeligneTheory.chP x (AutomorphicRepresentationsGL.Cusp.par x π) := by
    show WeilDeligneTheory.chP _ (LocalLanglandsCorrespondence.parI _ _) = _
    rw [show LocalLanglandsCorrespondence.parI x {AutomorphicTensorProduct.cf π two_pos} = AutomorphicRepresentationsGL.Cusp.par x π from Multiset.singleton_bind _ _]
  obtain ⟨hE, -, hD, -⟩ := (ModularityOverCMFields.Z.localParameterDetOne_of S K π w0.2.2).1 P hP
  have hq : 1 < x.q := (Wl.phi x).2.2.1
  have Q0 : (0 : ℝ) < x.q := by exact_mod_cast (by omega : 0 < x.q)
  have rq : ((√(x.q : ℝ) : ℝ) : ℂ) ^ 2 = (x.q : ℂ) := by
    exact_mod_cast Real.sq_sqrt Q0.le
  have fr : ∀ φ, IsFrob K P φ → φ ∈ x.W ∧ deg x.k x.P φ = 1 ∧ ∃ a : ℂ, a ≠ 0 ∧
      (∀ n : ℤ, chP x (Cusp.par x π) (φ ^ n) = a ^ n + a⁻¹ ^ n) ∧
      a + a⁻¹ = ((δ φ : ℤ) : ℂ) * (((√(x.q : ℝ) : ℝ) : ℂ) + ((√(x.q : ℝ) : ℝ) : ℂ)⁻¹) ∧
      (a ^ 2 = (x.q : ℂ) ^ 1 ∨ a⁻¹ ^ 2 = (x.q : ℂ) ^ 1) := fun φ hφ => by
    have m : φ ∈ x.W := mem_weilGroup_of_isFrob hφ
    have d1 : deg x.k x.P φ = 1 := ((Wl.ker x φ m).2).2 hφ
    have h1 : ModularityOverCMFields.Z.ActsAsFrobeniusPow₂ K P φ 1 := by simpa using ModularityOverCMFields.PositiveDegreeEigenvalues.frobeniusDegree_pow hφ 1
    obtain ⟨a, he⟩ := hE φ (hD _ _ h1)
    have ha := hz φ 1 a h1 one_pos he
    simp only [pow_one] at ha
    obtain ⟨v1, v2⟩ := eig_val (r := ((√(x.q : ℝ) : ℝ) : ℂ)) (unit_sq (δ φ)) ha
    rw [rq] at v2
    exact ⟨m, d1, a, he.1, fun n => by rw [← tE]; exact he.2 n, v1, by simpa using v2⟩
  obtain ⟨φ₀, hφ₀⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.exists_frob x
  obtain ⟨m₀, d₀, a₀, -, t₀, -, y₀⟩ := fr φ₀ hφ₀
  have dim := (LocalCoefficients.Det.parOps S 2 x π).2.2.2.2.1
  obtain ⟨b, t, φ1, b1⟩ := shape_of dim (ModularityOverCMFields.ExponentGrowthBound.small_x S hs x π w0.1) m₀ one_pos (by simpa using d₀) t₀ y₀
  have val : ∀ φ, IsFrob K P φ → b.1 φ * (x.q : ℂ) ^ (t : ℂ) = ((δ φ : ℤ) : ℂ) := fun φ hφ => by
    obtain ⟨-, d1, a, -, e, v, -⟩ := fr φ hφ
    refine st_val b d1 hq ?_
    have e1 := e 1
    simp only [zpow_one] at e1
    rw [← v, ← e1, φ1]
    exact (congrFun (TotallyRealModularity.FrobeniusRootsBaseChange.chP_singleton_eq_mul_seg x b 1 t) _).symm
  have t0 : t = 0 := t_zero hq (norm_b b b1 m₀) (by
    rcases Int.units_eq_one_or (δ φ₀) with h | h <;> simp [h]) (val φ₀ hφ₀)
  subst t0
  have hm := TotallyRealModularity.FrobeniusRootsBaseChange.hom1 b b1
  have inD : ∀ u ∈ x.W, u ∈ loc K P := fun u hu => (Wl.le x).2 hu
  have one : δ 1 = 1 := by
    have := hh 1 (one_mem _) 1 (one_mem _)
    simpa using this
  refine ⟨b, φ1, b1, fun g hg => ?_⟩
  induction hg using Subgroup.closure_induction with
  | mem φ hφ =>
    have := val φ hφ
    rw [Complex.ofReal_zero, Complex.cpow_zero, mul_one] at this
    exact this
  | one => simp [one, b1]
  | mul u w hu hw iu iw => rw [hm _ hu _ hw, iu, iw, hh _ (inD _ hu) _ (inD _ hw)]; simp
  | inv u hu iu =>
    have h1 := hh _ (inD _ hu) _ (inv_mem (inD _ hu))
    have h2 := hm _ hu _ (inv_mem hu)
    rw [mul_inv_cancel, one] at h1
    rw [mul_inv_cancel, b1, iu] at h2
    have h3 : δ u⁻¹ = δ u := by
      rcases Int.units_eq_one_or (δ u) with h | h <;> rcases Int.units_eq_one_or (δ u⁻¹) with h' | h' <;>
        rw [h, h'] at h1 ⊢ <;> simp at h1
    have h4 : ((δ u : ℤ) : ℂ) * ((δ u : ℤ) : ℂ) = 1 := by
      have := unit_sq (δ u)
      rwa [sq] at this
    have c0 : ((δ u : ℤ) : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one h4
    rw [h3]
    exact mul_left_cancel₀ c0 (by rw [h4]; exact h2.symm)

end ModularityOverCMFields.LocalGlobalCompatibilityCM
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
open AutomorphicRepresentationsGL (Cusp)
open TotallyRealModularity (IsJIntegralAt₂)
open AutomorphicTensorProduct (cf)
open TotallyRealModularity.TateModuleCompatibility
noncomputable section
namespace ModularityOverCMFields.LocalGlobalCompatibilityCM
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k]

theorem localGlobal_compat_of_j_integral (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (T' : LocalLanglandsCorrespondence.ReciprocityTransport) (X2 : TotallyRealFunctoriality.X2) (mf : IsobaricModularityOverCMFields) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (pg : TotallyRealModularity.PotentiallyGoodReduction) [IsCMField k]
    (W : WeierstrassCurve k) [W.IsElliptic] (π : Cusp k (Fin 2)) (A : AutomorphicTensorProduct.Isob k) (hA : IsIsobaricModular k W A)
    (e0 : ℕ → Fin 2 → EllipticTateModule.Pt (W.map (algebraMap k Qb))) (ρ : Rep 2 ℤ_[l]) (ι : Ql l ≃+* ℂ)
    (hT : EllipticTateModule.Tate k (W.map (algebraMap k Qb)) e0 ρ) (v : TotallyRealModularity.Pl k) (hAe : LocalLanglandsCorrespondence.parI (ptV k v) A = Cusp.par (ptV k v) π)
    (hl : (l : Zb) ∉ (ptV k v).P) (hj : IsJIntegralAt₂ W v) :
    wdPar (ptV k v) ι (fun g => (gen (EllipticTateModule.du ρ) g).val) =
      SymmetricPowerDeduction.Loc.shift ((1 - ((2 : ℕ) : ℝ)) / 2) (Cusp.par (ptV k v) π) := by
  have hP := (ptV k v).max
  have hv := (ptV k v).ov
  rw [← hAe]
  have Bk := TotallyRealModularity.ConstantTraceCosets.goodAt_compare_good EllipticTateModule.br W W.isUnit_Δ.ne_zero hP v hv
  obtain ⟨N, fN, gN, hN⟩ := pg k _ _ Bk.1 hP (TotallyRealModularity.ConstantTraceCosets.jIntegralAtPrime_of_jIntegral W v hj hv)
  have AT := fun {g : G} {d : ℕ} => @ModularityOverCMFields.IntegralJLocalFactor.generalLinearAtP₂ k _ mf I S T' X2 EllipticTateModule.br EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateModuleGoodReduction₂ fa _ W _ _ hA v N fN hN g d
  have HR := ((EllipticTateModule.L.existenceProperty k _ Bk.1).2.2.2.2 l).2 e0 ρ hT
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

theorem localGlobal_compat_of_j_not_integral (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (bc : BigImageTrichotomyCM) (mz : TotallyRealModularity.TateModuleNonIntegralJ) (na : Zz.NotAbZ) (ze : Zz.ZEm) [IsCMField k]
    (W : WeierstrassCurve k) [W.IsElliptic] (π : Cusp k (Fin 2)) (w0 : W0 π) (hA : IsIsobaricModular k W {cf π two_pos})
    (e0 : ℕ → Fin 2 → EllipticTateModule.Pt (W.map (algebraMap k Qb))) (ρ : Rep 2 ℤ_[l]) (ι : Ql l ≃+* ℂ)
    (hT : EllipticTateModule.Tate k (W.map (algebraMap k Qb)) e0 ρ) (v : TotallyRealModularity.Pl k) (hl : (l : Zb) ∉ (ptV k v).P) (hj : ¬ IsJIntegralAt₂ W v) :
    wdPar (ptV k v) ι (fun g => (gen (EllipticTateModule.du ρ) g).val) =
      SymmetricPowerDeduction.Loc.shift ((1 - ((2 : ℕ) : ℝ)) / 2) (Cusp.par (ptV k v) π) := by
  have hP := (ptV k v).max
  have ev : TotallyRealModularity.pl k (ptV k v).P hP = v := LocalParameterMatching.pl_ptV_eq_self v
  have hj' : ¬ IsJIntegralAt₂ W (TotallyRealModularity.pl k (ptV k v).P hP) := by rwa [ev]
  obtain ⟨δ, hh, -, -, -, hmain⟩ := mz k W (ptV k v).P hP hj'
  have tri : Zz.Tri k (W.map (algebraMap k Qb)) (ptV k v).P δ := fun l _ e ρ hl t => (hmain l e ρ hl t).1
  obtain ⟨nD, nA, -⟩ := na k W _ v hj hA
  have big : HasUniformlyBigImage k (W.map (algebraMap k Qb)) := bc k _ (LocalParameterMatching.definedOver_map_algebraMap W) nD nA
  have hz := ze k W big π w0 (LocalParameterMatching.match_of W hA) _ hP δ hj' tri
  have F : ∃ b : BoundedIrreducibleWeilCharacter k (ptV k v).P, Cusp.par (ptV k v) π = {((b, 1), 0)} ∧ b.1 1 = 1 ∧
      ∀ g ∈ WW k (ptV k v).P, b.1 g = ((δ g : ℤ) : ℂ) :=
    form_mk _ ev (ptV k v).P hP _ (ptV k v).ov π δ (form S hs π w0 _ hP δ hh hz)
  obtain ⟨ax, φ1, -, axδ⟩ := F
  obtain ⟨⟨Xm, tri'⟩, ram⟩ := hmain l e0 ρ hl hT
  have Bk := TotallyRealModularity.ConstantTraceCosets.goodAt_compare_good EllipticTateModule.br W W.isUnit_Δ.ne_zero hP v (ptV k v).ov
  have HR := ((EllipticTateModule.L.existenceProperty k _ Bk.1).2.2.2.2 l).2 e0 ρ hT
  have d2 : SymmetricPowerDeduction.Loc.parameterDim (Cusp.par (ptV k v) π) = 2 := (LocalCoefficients.Det.parOps S 2 (ptV k v) π).2.2.2.2.1
  rw [φ1] at d2 ⊢
  refine weilDeligne_param_eq_at_place ρ ι HR.1 HR.2.1 hl _ (by rw [dimP_shift_eq]; exact d2) (fun g hg hpos => ?_)
    ⟨fun ⟨K, fK, hK⟩ => ?_, fun h => ?_⟩
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, deg (ptV k v).k (ptV k v).P g = d := ⟨(deg (ptV k v).k (ptV k v).P g).toNat, by omega⟩
    have gD : g ∈ AutomorphyLiftingStatement.loc k (ptV k v).P := (weil'.le _).2 hg
    obtain ⟨-, t00, t11⟩ := tri' g gD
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

end ModularityOverCMFields.LocalGlobalCompatibilityCM
namespace ModularityOverCMFields

theorem localGlobalCompatibilityOfInputs_holds₃ (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (X2 : TotallyRealFunctoriality.X2) : LocalGlobalCompatibilityOfInputs := by
  intro mf bc mz na ze fa pg k _ _ W _ π w0 hM l _ e ρ ι hT v hl
  refine Eq.trans ?_ (LocalCoefficients.Det.parOps S 2 (ptV k v) π).2.2.2.1.symm
  have hA := LocalGlobalCompatibilityCM.isModularSum_of_satake_eq W w0 hM
  by_cases hj : IsJIntegralAt₂ W v
  · exact LocalGlobalCompatibilityCM.localGlobal_compat_of_j_integral I S T X2 mf fa pg W π _ hA e ρ ι hT v (Multiset.singleton_bind _ _) hl hj
  · exact LocalGlobalCompatibilityCM.localGlobal_compat_of_j_not_integral S (TotallyRealFunctoriality.smf I) bc mz na ze W π w0 hA e ρ ι hT v hl hj

end ModularityOverCMFields
end
end
