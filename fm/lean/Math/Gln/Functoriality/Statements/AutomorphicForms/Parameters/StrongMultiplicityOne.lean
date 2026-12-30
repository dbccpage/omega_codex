import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CasimirStatements
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.BoundedTempered
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.LocalConverse
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open CharactersWithLocalConditions (Fld Gal)
open SymplecticTransfer (rt)
open AdmissibleField.In (atEm)
namespace Lt
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem strongMultiplicityOneSatake_holds₂ : RamanujanSelberg.StrongMultiplicityOneSatake := fun K _ _ n π π' n0 h v => by
  obtain rfl : π = π' := CuspFormMultiplicityOne.cusp_eq_of_satake_eventually_eq π π' n0 h
  exact ⟨⟨.refl _ _, fun _ _ => rfl⟩, .rfl, rfl⟩
theorem fix_ae (u1 : U1) (hn : 0 < n) (π : Cusp K (Fin n)) {ψ : GK K n → ℂ} (hψ : ψ ∈ π.fin) :
    ∀ᶠ v in cofinite, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) ψ = ψ := by
  obtain ⟨U, hU, hF⟩ := (((u1 K n hn π).2.2.2.1 ψ hψ.1).1 hψ).1
  filter_upwards [LocalHarmonicAnalysis.NumberFieldFlath.ev_J hU] with v hv k hk
  funext g
  have e : finitePlaceEmbeddingGL v k = (1, (finitePlaceEmbeddingGL v k).2) := Prod.ext (AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst v k) rfl
  show ψ (g * finitePlaceEmbeddingGL v k) = ψ g
  rw [e]
  exact hF _ (hv k hk) g
theorem cusp_of {π : Cusp K (Fin n)} (hn : 0 < n) (hU : π.Unitary) {e : RamanujanSelberg.G K n ≃ₜ* GK K n} (hE : IsAdelicModelComparison e) {ψ : GK K n → ℂ}
    (hψ : ψ ∈ π.fin) (h0 : ψ ≠ 0) : RamanujanSelberg.IsCuspForm fun g => ψ (e g) :=
  RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom K n e ψ hE (RamanujanSelberg.bdd K n π hn hU ψ hψ h0)
theorem sat_ae (u1 : U1) {π : Cusp K (Fin n)} (hn : 0 < n) {e : RamanujanSelberg.G K n ≃ₜ* GK K n} (hE : IsAdelicModelComparison e) {ψ : GK K n → ℂ}
    (hψ : ψ ∈ π.fin) : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v (fun g => ψ (e g)) (satR π v) := by
  filter_upwards [fix_ae u1 hn π hψ, (LocalHarmonicAnalysis.flathAll K n π).unr] with v a b
  exact CuspFormMultiplicityOne.satOf π e hE v (b _ (RamanujanSelberg.satakeLocalComponentProperties_holds K n π v).2.1) hψ a
theorem jacquetBound_of_almostSquareIntegrable (u1 : U1) {π : Cusp K (Fin n)} (hn : 0 < n) (hU : π.Unitary) {e : RamanujanSelberg.G K n ≃ₜ* GK K n} (hE : IsAdelicModelComparison e)
    {ψ : GK K n → ℂ} (hψ : ψ ∈ π.fin) (h0 : ψ ≠ 0) (v : Pl K) (t : RamanujanSelberg.HasAlmostSquareIntegrableCoefficient (RamanujanSelberg.finitePlaceEmbedding v) fun g => ψ (e g)) : RamanujanSelberg.CasselmanExponentBound₂ (π.loc v) := by
  obtain ⟨μ, h1, h2, h3⟩ := t
  obtain ⟨ad, B, hB, l, -⟩ := RamanujanSelberg.formCoefficientToAllCoefficients_holds strongMultiplicityOneSatake_holds₂ K n _ π v μ hn (cusp_of hn hU hE hψ h0) (sat_ae u1 hn hE hψ) h1 h2
  exact (RamanujanSelberg.casselmanCriterionConverse_holds K n v (π.loc v) B (RamanujanSelberg.satakeLocalComponentProperties_holds K n π v).1 ad hB).1 (l fun ν hν r hr => h3 ν hν r hr)
theorem bd_one {r C : ℝ} (h0 : 0 ≤ r) (h : ∀ m : ℕ, r ^ m ≤ C) : r ≤ 1 := by
  by_contra c
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (not_le.1 c)).eventually (eventually_gt_atTop C)).exists
  exact absurd (h m) (not_le.2 hm)
theorem ev_norm (x : WeilDeligneTheory.Pt) (a : (WeilDeligneTheory.locOf x).Irr) (h : (WeilDeligneTheory.locOf x).unr a) : ‖(WeilDeligneTheory.locOf x).ev a‖ = 1 := by
  obtain ⟨a, j⟩ := a
  obtain ⟨θ, d, ρ, sm, irr, ⟨C, hb⟩, rfl⟩ := a
  have c : ∀ g : WeilDeligneTheory.WW x.k x.P, WeilDeligneTheory.ch ρ g.1 = (ρ g).trace := fun g => by
    simp [WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃]
  have h1 : WeilDeligneTheory.ch ρ 1 = 1 := h.2 1 (one_mem _)
  have d1 : d = 1 := by
    have := c 1
    simp only [OneMemClass.coe_one, h1, map_one, Matrix.trace_one, Fintype.card_fin] at this
    exact_mod_cast this.symm
  subst d1
  have pw : ∀ (g : WeilDeligneTheory.WW x.k x.P) (m : ℕ), ρ (g ^ m) 0 0 = (ρ g 0 0) ^ m := fun g m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, map_mul, Matrix.mul_apply, pow_succ, ← ih]; simp
  have b1 : ∀ g : WeilDeligneTheory.WW x.k x.P, ‖ρ g 0 0‖ ≤ 1 := fun g =>
    bd_one (norm_nonneg _) (C := C) fun m => by
      rw [← norm_pow, ← pw]
      exact hb _ _ _
  let g : WeilDeligneTheory.WW x.k x.P := ⟨WeilDeligneTheory.Phi x.k x.P, (WeilDeligneTheory.weil.phi x).1⟩
  have e : (WeilDeligneTheory.locOf x).ev (⟨WeilDeligneTheory.ch ρ, 1, ρ, sm, irr, ⟨C, hb⟩, rfl⟩, j) = ρ g 0 0 := by
    show WeilDeligneTheory.ch ρ g.1 = _
    rw [c, Matrix.trace_fin_one]
  rw [e]
  refine le_antisymm (b1 g) ?_
  have m : ρ g 0 0 * ρ g⁻¹ 0 0 = 1 := by
    have := congrFun (congrFun (map_mul ρ g g⁻¹).symm 0) 0
    rw [mul_inv_cancel, map_one, Matrix.mul_apply] at this
    simpa using this
  have := congrArg Norm.norm m
  rw [norm_mul, norm_one] at this
  nlinarith [b1 g⁻¹, norm_nonneg (ρ g 0 0), norm_nonneg (ρ g⁻¹ 0 0)]
theorem tempered_iff_satake_norm_eq_one (x : WeilDeligneTheory.Pt) (φ : WeilDeligneTheory.Par x) (hu : SymmetricPowerDeduction.Loc.Unr φ) : SymmetricPowerDeduction.Loc.IsTemperedParameter₂ φ ↔ ∀ z ∈ SymmetricPowerDeduction.Loc.sat φ, ‖z‖ = 1 := by
  have q1 : (1 : ℝ) < ((WeilDeligneTheory.locOf x).q) := by
    show (1 : ℝ) < (x.q : ℝ)
    exact_mod_cast (WeilDeligneTheory.weil.phi x).2.2.1
  have nm : ∀ a ∈ φ, ‖(WeilDeligneTheory.locOf x).ev a.1 * (((WeilDeligneTheory.locOf x).q : ℝ) : ℂ) ^ (-(a.2 : ℂ))‖ = (WeilDeligneTheory.locOf x).q ^ (-a.2) := fun a ha => by
    rw [norm_mul, ev_norm x a.1 (hu a ha), one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by linarith), Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  constructor
  · intro t z hz
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
    rw [nm a ha, t a ha, neg_zero, Real.rpow_zero]
  · intro t a ha
    have := t _ (Multiset.mem_map_of_mem _ ha)
    rw [nm a ha] at this
    have l := congrArg Real.log this
    rw [Real.log_rpow (by linarith), Real.log_one] at l
    rcases mul_eq_zero.1 l with h | h
    · linarith
    · exact absurd h (Real.log_pos q1).ne'
end Lt
end AutomorphicRepComparison
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
open CharactersWithLocalConditions (Fld Gal)
open SymplecticTransfer (rt)
open AdmissibleField.In (atEm)
namespace Lt
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem res_re {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} (h : ∀ a ∈ φ, a.2 = 0) : ∀ p ∈ restrictRealParameterToComplex φ, p.2.re = 0 := by
  intro p hp
  obtain ⟨a, ha, hb⟩ := Multiset.mem_bind.1 hp
  have a0 := h a ha
  obtain ⟨c, x⟩ := a
  simp only at a0
  subst a0
  rcases c with c | c
  · simp at hb
    subst hb
    simp
  · simp at hb
    rcases hb with rfl | rfl <;> simp
theorem res_of {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} (h : ∀ p ∈ restrictRealParameterToComplex φ, p.2.re = 0) : ∀ a ∈ φ, a.2 = 0 := by
  intro a ha
  obtain ⟨c, x⟩ := a
  rcases c with c | c
  · have hm : ((0 : ℤ), (x : ℂ) + c.2 * I) ∈ restrictRealParameterToComplex φ := Multiset.mem_bind.2 ⟨(.inl c, x), ha, by simp⟩
    simpa using h _ hm
  · have hm : ((((c.1 : ℕ) : ℤ)), (x : ℂ) + c.2 * I) ∈ restrictRealParameterToComplex φ := Multiset.mem_bind.2 ⟨(.inr c, x), ha, by simp⟩
    simpa using h _ hm
theorem archimedeanParameter_re_eq_zero (π : Cusp K (Fin n)) (hR : ∀ w, ∀ a ∈ π.parR w, a.2 = 0) (hC : ∀ w, ∀ a ∈ π.parC w, a.2.re = 0) (τ : K →+* ℂ) :
    ∀ p ∈ atK π.parR π.parC τ, p.2.re = 0 := by
  intro p hp
  unfold atK at hp
  split_ifs at hp with h1 h2
  · exact res_re (hR _) p hp
  · exact hC _ p hp
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hp
    exact hC _ a ha
theorem jacquetBound_iff_of_isConj {k : Fld} [NumberField k] {σ : k ≃+* K} {π' : Cusp k (Fin n)} {π : Cusp K (Fin n)} (hc : IsConj σ π' π) (v : Pl K) :
    RamanujanSelberg.CasselmanExponentBound₂ (π'.loc (plE σ v)) ↔ RamanujanSelberg.CasselmanExponentBound₂ (π.loc v) := by
  obtain ⟨c, c1, c2, c3⟩ := LocalHarmonicAnalysis.locAll.2.2.2 k K σ n π' π (plE σ v) v hc (over_placeTransport σ v)
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c := ⟨c1.norm_map_of_map_zero (map_zero _), (Over.residue_card_eq_of_over (over_placeTransport σ v)).symm⟩
  have I : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.Ld.pull c (π.loc v)) (π'.loc (plE σ v)) := (LocalHarmonicAnalysis.locAll.1 k n π' (plE σ v)).2.2.1 _ c3
  exact RamanujanSelberg.CompletionIsometryTransport.both (fun _ _ => RamanujanSelberg.CompletionIsometryTransport.casselmanExponentBound_of_iso) (fun _ _ => RamanujanSelberg.CompletionIsometryTransport.casselmanExponentBound_of_iso) (fun _ => RamanujanSelberg.CompletionIsometryTransport.casselmanExponentBound_pullback tp)
    (fun _ => RamanujanSelberg.CompletionIsometryTransport.casselmanExponentBound_pullback tp.symm) I
theorem isTemperedFamily_famC_of_tempered (kit : AutomorphicHypotheses) {k : Fld} [NumberField k] {σ : k ≃+* K} {π' : Cusp k (Fin n)} {φ : Fam K n}
    (hφ : FamPar σ φ (famC π')) (T : φ.Tempered) : IsTemperedFamily (famC π') := by
  have pur : ∀ t : k →+* ℂ, ∀ p ∈ atEm (famC π') t, p.2.re = 0 := fun t => by
    have := (((kit.di.ex k K (t.comp σ.symm.toRingHom) ((t.comp σ.symm.toRingHom).comp σ.toRingHom) n (famC π')
      (BoundedParameterTempered.real_iff σ _)).2 (φ.inf _) (hφ.2 _)).2.1 0).1 (T.2 _)
    have e : (t.comp σ.symm.toRingHom).comp σ.toRingHom = t := by ext x; simp
    rwa [e] at this
  refine ⟨fun v => ?_, fun w => ?_, fun w => ?_⟩
  · obtain ⟨u, rfl⟩ := (plE σ).surjective v
    exact ((kit.df.lc k K σ u).2.2.2 n (φ.fin _) _ (hφ.1 _)).1.1 (T.1 _)
  · have h := pur w.1.embedding
    have e : InfinitePlace.mk w.1.embedding = w.1 := InfinitePlace.mk_embedding _
    have hr : (InfinitePlace.mk w.1.embedding).IsReal := by rw [e]; exact w.2
    unfold atEm at h
    rw [dif_pos hr] at h
    have e' : (⟨_, hr⟩ : RP k) = w := Subtype.ext e
    rw [e'] at h
    exact res_of h
  · have h := pur w.1.embedding
    have e : InfinitePlace.mk w.1.embedding = w.1 := InfinitePlace.mk_embedding _
    have hc : (InfinitePlace.mk w.1.embedding).IsComplex := by rw [e]; exact w.2
    have hr : ¬ (InfinitePlace.mk w.1.embedding).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 hc
    unfold atEm at h
    rw [dif_neg hr, if_pos (by rw [e])] at h
    have e' : (⟨_, InfinitePlace.not_isReal_iff_isComplex.1 hr⟩ : CP k) = w := Subtype.ext e
    rwa [e'] at h
end Lt
open Lt
theorem tLt : TLt := by
  intro kit mod lift ram jc cI a ε rec hL F _ _ n ρ φ hc hu hr
  obtain ⟨k, hk, ⟨σ⟩⟩ := mod.1 F
  obtain ⟨π', lk⟩ := (lift a ε rec hL k F σ n).1 ρ hc
  have hφ := (lk.rc φ).1 hr
  have hU' := lk.uni.1 hu
  obtain ⟨e, π, hE, hOf, hcj⟩ := lk.of
  have hn : 0 < n := hc.1
  obtain ⟨-, hV, hUn, -, -, hS, -⟩ := kit.of F n e hE hn ρ π hOf
  have hU : π.Unitary := hUn.1 hu
  have hm := (kit.di.tr k F σ n π' π hcj).1
  obtain ⟨-, hjF, -, -, -⟩ := RamanujanSelberg.isoB F n e hE
  have u1 := kit.u1
  let u' : UC k := ⟨⟨n, π'⟩, hn, hU'⟩
  let uF : UC F := ⟨⟨n, π⟩, hn, hU⟩
  have lcv : ∀ v, (φ.fin v).IsTemperedParameter ↔ SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters u').fin (plE σ v)) := fun v =>
    ((kit.df.lc k F σ v).2.2.2 n (φ.fin v) _ (hφ.1 v)).1
  have tJ : ∀ v, (φ.fin v).IsTemperedParameter ↔ RamanujanSelberg.CasselmanExponentBound₂ (π.loc v) := fun v =>
    (lcv v).trans ⟨fun t => (jacquetBound_iff_of_isConj hcj v).1 (kit.jacB k u' (plE σ v) t), fun t => jc k u' (plE σ v) ((jacquetBound_iff_of_isConj hcj v).2 t)⟩
  have vec : ∀ {f}, f ∈ ρ.V → ∃ ψ ∈ π.fin, f = fun g => ψ (e g) := fun {f} hf => by
    have : f ∈ (ρ.V : Set (AdelicFunction F n)) := hf
    rw [hV] at this
    obtain ⟨ψ, hψ, rfl⟩ := this
    exact ⟨ψ, hψ, rfl⟩
  have ne0 : ∀ {ψ : GK F n → ℂ}, (fun g => ψ (e g)) ≠ 0 → ψ ≠ 0 := fun h c => h (by rw [c]; rfl)
  have tF : ∀ v, ρ.IsTemperedAlong (RamanujanSelberg.finitePlaceEmbedding v) ↔ (φ.fin v).IsTemperedParameter := fun v => by
    rw [tJ]
    constructor
    · rintro ⟨f, hf, f0, hl⟩
      obtain ⟨ψ, hψ, rfl⟩ := vec hf
      exact jacquetBound_of_almostSquareIntegrable u1 hn hU hE hψ (ne0 f0) v hl
    · intro j
      obtain ⟨ψ, h, h0, hl⟩ := BoundedParameterTempered.core π e hn hU hE (RamanujanSelberg.finitePlaceEmbedding v) fun φ' B hB => by
        simp only [hjF]
        exact RamanujanSelberg.l2G RamanujanSelberg.l2F RamanujanSelberg.satakeLocalComponentProperties_holds F n φ' π B v hB j
      refine ⟨fun g => ψ (e g), ?_, fun z => h0 ?_, hl⟩
      · have : (fun g => ψ (e g)) ∈ (ρ.V : Set (AdelicFunction F n)) := by
          rw [hV]
          exact ⟨ψ, h, rfl⟩
        exact this
      · funext g
        simpa using congrFun z (e.symm g)
  have form : ∀ {k' : Type} [Field k'] [TopologicalSpace k'] (j : GL (Fin n) k' →* RamanujanSelberg.G F n), ρ.IsTemperedAlong j →
      ∃ (ψ : RamanujanSelberg.G F n → ℂ) (c : RamanujanSelberg.IsCuspForm ψ), RamanujanSelberg.IsVectorOf₂ ⟨n, hn, ψ, c⟩ uF ∧ RamanujanSelberg.IsTemperedAtPlace j ψ := by
    rintro k' _ _ j ⟨f, hf, f0, hl⟩
    obtain ⟨ψ, hψ, rfl⟩ := vec hf
    have c := cusp_of hn hU hE hψ (ne0 f0)
    exact ⟨_, c, ⟨rfl, sat_ae u1 hn hE hψ⟩, _, c, .of_forall fun _ _ h => h, hl⟩
  have hR : ρ.Tempered → ∀ w, ∀ a ∈ π.parR w, a.2 = 0 := fun T w => by
    obtain ⟨ψ, c, hf, ht⟩ := form _ (T.2.1 w.1 w.2)
    exact (cI F uF _ hf).1 w.1 w.2 ht
  have hC : ρ.Tempered → ∀ w, ∀ a ∈ π.parC w, a.2.re = 0 := fun T w => by
    obtain ⟨ψ, c, hf, ht⟩ := form _ (T.2.2 w.1 w.2)
    exact (cI F uF _ hf).2 w.1 w.2 ht
  refine ⟨⟨fun T => ⟨fun v => (tF v).1 (T.1 v), fun τ => ?_⟩, fun T => ?_⟩, tF, ?_, ?_⟩
  · refine (((kit.di.ex k F τ (τ.comp σ.toRingHom) n (famC π') (BoundedParameterTempered.real_iff σ τ)).2 (φ.inf τ) (hφ.2 τ)).2.1 0).2 ?_
    rw [hm.2 τ]
    exact archimedeanParameter_re_eq_zero π (hR T) (hC T) τ
  · exact (ram kit a ε rec hL k F σ n ρ π' lk hU' (isTemperedFamily_famC_of_tempered kit hφ T)).1
  · intro T
    filter_upwards [T] with v ⟨b, hb, hz⟩
    obtain ⟨s, rfl⟩ := (lk.sat v b).1 hb
    obtain ⟨p1, p2⟩ := kit.parU k u' (plE σ v)
    exact (lcv v).2 ((tempered_iff_satake_norm_eq_one _ _ (p1.1 s)).2 (by rw [p2 s]; exact hz))
  · intro T
    filter_upwards [T, (LocalHarmonicAnalysis.flathAll F n π).unr] with v t s
    have hb : ρ.HasSatakeParameters v (satR π v) := (hS v _).2 ⟨s _ (RamanujanSelberg.satakeLocalComponentProperties_holds F n π v).2.1, rfl⟩
    obtain ⟨s', e'⟩ := (lk.sat v _).1 hb
    obtain ⟨p1, p2⟩ := kit.parU k u' (plE σ v)
    refine ⟨_, hb, ?_⟩
    rw [← e']
    have := (tempered_iff_satake_norm_eq_one _ _ (p1.1 s')).1 ((lcv v).1 t)
    rwa [p2 s'] at this
end AutomorphicRepComparison
end
end
