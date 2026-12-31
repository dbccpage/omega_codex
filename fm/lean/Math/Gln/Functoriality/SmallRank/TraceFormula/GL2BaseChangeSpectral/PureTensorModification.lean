import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.GlobalFunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.PureTensorDivisibility
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.CentralIntegration
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.LandauLemma
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
open AutomorphicRepresentationsGL (Cusp RP CP Wh)
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RankinSelbergTheory (G ArchimedeanGL₃ GF PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal pW Adm AeS ψb)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
open DedekindConjecture (Pure IsUnipotentEquivariant₂)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (Wf)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem aeSpherical_update {W : ∀ v : Pl K, GLv (Fin n) v → ℂ} (h : AeS W) (v : Pl K) (Y : GLv (Fin n) v → ℂ) : AeS (Function.update W v Y) := by
  filter_upwards [h, (Set.finite_singleton v).compl_mem_cofinite] with u a b
  have e : u ≠ v := b
  rwa [Function.update_of_ne e]
def ProductAwayFromPlace (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) (v : Pl K) (x : GF K n) : ℂ := ∏ᶠ (u) (_ : u ≠ v), W u (cp u x)
theorem pW_update_apply {W : ∀ v : Pl K, GLv (Fin n) v → ℂ} (h : AeS W) (v : Pl K) (Y : GLv (Fin n) v → ℂ) (w : ArchimedeanGL₃ K n → ℂ) (g : G K n) :
    pW w (Function.update W v Y) g = w g.1 * Y (cp v g.2) * ProductAwayFromPlace W v g.2 := by
  have fs := RankinSelbergTheory.LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS (aeSpherical_update h v Y) g.2
  rw [pW, ← mul_finprod_cond_ne v fs, Function.update_self, mul_assoc]
  congr 2
  exact finprod_congr fun u => finprod_congr fun hu => by rw [Function.update_of_ne hu]
theorem unitary_cusp_local_whittaker_condition (hn : 0 < n) {b : Bool} {π : Cusp K (Fin n)} (hu : π.Unitary) (v : Pl K) : RankinSelbergTheory.IsIrreducibleGeneric₂ (π.loc v) (ψb b v) := by
  cases b
  · exact RankinSelbergTheory.C4.ψf v ▸ (RankinSelbergTheory.C4.gw RankinSelbergTheory.Main.facEx hn hu v).inv
  · exact RankinSelbergTheory.C4.ψt v ▸ RankinSelbergTheory.C4.gw RankinSelbergTheory.Main.facEx hn hu v
theorem pure_one (hn : 0 < n) {b : Bool} {π : Cusp K (Fin n)} (hu : π.Unitary) {φ : G K n → ℂ} {w W} (h : Pure b π φ w W) (v : Pl K)
    (W0 : W v ≠ 0) {X} (hX : X ∈ Wh (π.loc v) (ψb b v)) : ∃ φ₁, Pure b π φ₁ w (Function.update W v X) := by
  obtain ⟨Λ, S⟩ := unitary_cusp_local_whittaker_condition (b := b) hn hu v
  obtain ⟨hm, hs, hA, he, wc, wN⟩ := h
  obtain ⟨y₀, e₀⟩ := S.wh.1 (hA.1 v)
  obtain ⟨y₁, e₁⟩ := S.wh.1 hX
  let Pp : (π.loc v).Y → (G K n → ℂ) → Prop := fun y f => f ∈ π.1 ∧ IsSmoothBoundedCuspidal f ∧
    ∀ g, PartialWhittakerCoefficient (χb K b) 1 f g = w g.1 * Wf (π.loc v).π Λ y (cp v g.2) * ProductAwayFromPlace W v g.2
  let T : Submodule ℂ (π.loc v).Y :=
    { carrier := {y | ∃ f, Pp y f}
      zero_mem' := ⟨0, π.1.zero_mem, CyclicBaseChange.I.ConvolvedKernels.sc_0, fun g => by simp [PartialWhittakerCoefficient, Wf]⟩
      add_mem' := by
        rintro y y' ⟨f, a, s, e⟩ ⟨f', a', s', e'⟩
        refine ⟨f + f', π.1.add_mem a a', CyclicBaseChange.I.ConvolvedKernels.sc_a s s', fun g => ?_⟩
        rw [RankinSelbergTheory.H.partialWhittakerCoefficient_add (RankinSelbergTheory.L2.ps_χb b) s.cont s'.cont, Pi.add_apply, e, e']
        simp only [Wf, map_add]
        ring
      smul_mem' := by
        rintro c y ⟨f, a, s, e⟩
        refine ⟨c • f, π.1.smul_mem c a, CyclicBaseChange.I.ConvolvedKernels.sc_c s c, fun g => ?_⟩
        rw [RankinSelbergTheory.H.partialWhittakerCoefficient_smul, Pi.smul_apply, e]
        simp only [Wf, map_smul, smul_eq_mul]
        ring }
  have inv : ∀ (x : GLv (Fin n) v) y, y ∈ T → (π.loc v).π x y ∈ T := by
    rintro x y ⟨f, a, s, e⟩
    refine ⟨SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x) f, π.rinv _ _ a, RankinSelbergTheory.L2.smoothCuspidal_rightTranslate s _, fun g => ?_⟩
    rw [DedekindConjecture.pureTensorSpan.whittaker_rightTranslate₂]
    show PartialWhittakerCoefficient (χb K b) 1 f (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x) = _
    rw [e]
    have e1 : (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x).1 = g.1 := by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]
    have e2 : cp v (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x).2 = cp v g.2 * x := by
      rw [Prod.snd_mul, map_mul, AutomorphicRepresentationsGL.Loc.cp_jF_snd]
    have e3 : ProductAwayFromPlace W v (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x).2 = ProductAwayFromPlace W v g.2 :=
      finprod_congr fun u => finprod_congr fun hu => by
        rw [Prod.snd_mul, map_mul, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ hu, mul_one]
    rw [e1, e2, e3]
    simp only [Wf, map_mul, Module.End.mul_apply]
  have m₀ : y₀ ∈ T := ⟨φ, hm, hs, fun g => by
    rw [he, ← e₀, ← pW_update_apply hA.2, Function.update_eq_self]⟩
  rcases S.i.2 T inv with z | z
  · exfalso
    have : y₀ = 0 := by simpa [z] using m₀
    exact W0 (by rw [e₀, this]; funext g; simp [Wf])
  · obtain ⟨f, a, s, e⟩ : y₁ ∈ T := by rw [z]; trivial
    have adm : Adm b π (Function.update W v X) := ⟨fun u => by
      by_cases c : u = v
      · subst c; simpa using hX
      · rw [Function.update_of_ne c]; exact hA.1 u, aeSpherical_update hA.2 v X⟩
    exact ⟨f, a, s, adm, funext fun g => by rw [e, pW_update_apply hA.2, e₁], wc, wN⟩
theorem pure_fin (hn : 0 < n) {b : Bool} {π : Cusp K (Fin n)} (hu : π.Unitary) {φ : G K n → ℂ} {w W} (h : Pure b π φ w W)
    (h0 : ∀ v, W v ≠ 0) (S : Finset (Pl K)) : ∀ {W₁ : ∀ v : Pl K, GLv (Fin n) v → ℂ}, (∀ v ∉ S, W₁ v = W v) →
      (∀ v ∈ S, W₁ v ∈ Wh (π.loc v) (ψb b v)) → ∃ φ₁, Pure b π φ₁ w W₁ := by
  induction S using Finset.induction_on with
  | empty =>
    intro W₁ a _
    obtain rfl : W₁ = W := funext fun v => a v (by simp)
    exact ⟨φ, h⟩
  | insert v S hv ih =>
    intro W₁ a c
    obtain ⟨φ₂, p₂⟩ := ih (W₁ := Function.update W₁ v (W v)) (fun u hu' => by
        by_cases e : u = v
        · subst e; simp
        · rw [Function.update_of_ne e]; exact a u (by simp [e, hu']))
      (fun u hu' => by
        have e : u ≠ v := fun e => hv (e ▸ hu')
        rw [Function.update_of_ne e]; exact c u (by simp [hu']))
    obtain ⟨φ₁, p₁⟩ := pure_one hn hu p₂ v (by simpa using h0 v) (c v (by simp))
    rw [Function.update_idem, Function.update_eq_self] at p₁
    exact ⟨φ₁, p₁⟩
end CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
open AutomorphicRepresentationsGL (Cusp RP CP Wh PsiE)
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RankinSelbergTheory (G ArchimedeanGL₃ GF PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal pW Adm AeS ψb AdmΦ IsLocalFactorData)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs quot_iff)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
open DedekindConjecture (Pure IsUnipotentEquivariant₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem fin_aux (hn : 0 < n) {π π' : Cusp K (Fin n)} (u : π.Unitary) (u' : π'.Unitary) {W W'} {Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ}
    {P Pd ε} (hW : Adm true π W) (hW' : Adm false π' W') (hΦ : AdmΦ Φ) (J : IsLocalFactorData π π' P Pd ε) :
    ∃ S₀ : Finset (Pl K), (∀ v ∉ S₀, Φ v = SymplecticTransfer.integralVectorIndicator n v) ∧
      ∀ᶠ s in lR, ∀ v ∉ S₀, PsiE (W v) (W' v) (Φ v) s * (P v).eval (Xs v s) = 1 := by
  obtain ⟨D⟩ := RankinSelbergTheory.C4.exDat RankinSelbergTheory.Main.facEx RankinSelbergTheory.HeckeEigenvalueBound.crude_holds₂ hn hn u u'
  have h1 : ∀ v, W v ∈ Wh (π.loc v) (psi v) := fun v => RankinSelbergTheory.C4.ψt v ▸ hW.1 v
  have h2 : ∀ v, W' v ∈ Wh (π'.loc v) (psi v)⁻¹ := fun v => RankinSelbergTheory.C4.ψf v ▸ hW'.1 v
  have e := ((hW.2.and hW'.2).and hΦ.2).and D.S.finite_toSet.compl_mem_cofinite
  have k := fun v (hv : v ∉ e.toFinset) => not_not.1 fun z => hv ((Set.Finite.mem_toFinset e).2 z)
  let D' : RankinSelbergTheory.C4.Dat π π' := ⟨e.toFinset, D.α, D.β, D.C, W, W', D.g, D.g', fun v h => D.u v (k v h).2,
    fun v h => D.h v (k v h).2, fun v h => D.h' v (k v h).2, fun v h => D.b v (k v h).2, fun v h => D.b' v (k v h).2,
    fun v h => ⟨h1 v, RankinSelbergTheory.cs_of_fix (D.g v) (D.h v (k v h).2) (D.u v (k v h).2) (h1 v) (k v h).1.1.1.1 (k v h).1.1.1.2⟩,
    fun v h => ⟨h2 v, RankinSelbergTheory.cs_of_fix (D.g' v).inv (D.h' v (k v h).2) (RankinSelbergTheory.unram_inv (D.u v (k v h).2)) (h2 v) (k v h).1.1.2.1
      (k v h).1.1.2.2⟩⟩
  refine ⟨e.toFinset, fun v h => (k v h).1.2, ?_⟩
  filter_upwards [D'.unramified_zetaIntegral_mul_eval_eq_one hn J] with s hs v hv
  rw [(k v hv).1.2]
  exact (hs v hv).1
theorem ex_loc {v : Pl K} {ρ ρ' : AutomorphicComparison.Rp (GLv (Fin n) v)} {P Pd ε} (L : AutomorphicRepresentationsGL.LEpsilonFactorsOfEq ρ ρ' (psi v) P Pd ε) :
    ∃ X X' Y, X ∈ Wh ρ (psi v) ∧ X' ∈ Wh ρ' (psi v)⁻¹ ∧ Y ∈ SymplecticTransfer.SchwartzBruhatSpace n v ∧ ∃ᶠ s in lR, PsiE X X' Y s ≠ 0 := by
  obtain ⟨ι, _, W, W', Φ, a, b⟩ := RankinSelbergTheory.sum_zetaIntegral_lFactor_of_eq (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) L
  by_contra hc
  push Not at hc
  have z : ∀ i, ∀ᶠ s in lR, PsiE (W i) (W' i) (Φ i) s = 0 := fun i => by
    have := hc _ _ _ (a i).1 (a i).2.1 (a i).2.2
    simpa [Filter.Frequently] using this
  obtain ⟨s, h1, h2⟩ := ((eventually_all.2 z).and b).exists
  simp [h1] at h2
theorem prod_ne {ι : Type} (S : Finset ι) (E : ι → ℂ → ℂ) (d : ∀ i, Differentiable ℂ (E i)) (h : ∀ i ∈ S, E i ≠ 0) :
    Differentiable ℂ (fun s => ∏ i ∈ S, E i s) ∧ (fun s => ∏ i ∈ S, E i s) ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨by simp, fun z => by simpa using congrFun z 0⟩
  | insert a S ha ih =>
    obtain ⟨i1, i2⟩ := ih fun i m => h i (Finset.mem_insert_of_mem m)
    have e : (fun s => ∏ i ∈ insert a S, E i s) = fun s => E a s * ∏ i ∈ S, E i s := funext fun s => Finset.prod_insert ha
    rw [e]
    refine ⟨(d a).mul i1, fun z => ?_⟩
    have a1 : AnalyticOnNhd ℂ (E a) Set.univ := fun s _ => (d a).analyticAt s
    have a2 : AnalyticOnNhd ℂ (fun s => ∏ i ∈ S, E i s) Set.univ := fun s _ => i1.analyticAt s
    rcases a1.eq_zero_or_eq_zero_of_mul_eq_zero a2 (fun s _ => congrFun z s) isPreconnected_univ with c | c
    · exact h a (Finset.mem_insert_self _ _) (funext fun s => c s (Set.mem_univ s))
    · exact i2 (funext fun s => c s (Set.mem_univ s))
theorem ex_data (hn : 0 < n) {π π' : Cusp K (Fin n)} (u : π.Unitary) (u' : π'.Unitary) {φ φ' : G K n → ℂ} {w w' W W'} {P Pd ε}
    (p : Pure true π φ w W) (p' : Pure false π' φ' w' W') (h0 : φ ≠ 0) (h0' : φ' ≠ 0) (J : IsLocalFactorData π π' P Pd ε) :
    ∃ (φ₂ φ₂' : G K n → ℂ) (W₂ W₂' : ∀ v : Pl K, GLv (Fin n) v → ℂ) (Φ₂ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ) (e : ℂ → ℂ) (x : ℝ),
      Pure true π φ₂ w W₂ ∧ Pure false π' φ₂' w' W₂' ∧ AdmΦ Φ₂ ∧ Differentiable ℂ e ∧ e ≠ 0 ∧ ∀ s : ℂ, x < s.re →
        ∀ a, HasProd (fun v => ((P v).eval (Xs v s))⁻¹) a → HasProd (fun v => PsiE (W₂ v) (W₂' v) (Φ₂ v) s) (e s * a) := by
  obtain ⟨D⟩ := RankinSelbergTheory.C4.exDat RankinSelbergTheory.Main.facEx RankinSelbergTheory.HeckeEigenvalueBound.crude_holds₂ hn hn u u'
  have nz : ∀ {b} {ρ : Cusp K (Fin n)} {f : G K n → ℂ} {a A}, Pure b ρ f a A → f ≠ 0 → ∀ v, A v ≠ 0 := fun {b ρ f a A} q h v z => by
    obtain ⟨m, -, hA, e, -⟩ := q
    exact h (RankinSelbergTheory.WhittakerModels.eq_zero_of_WK_eq_zero hn (RankinSelbergTheory.WhittakerModels.additiveCharacter_property b) m fun g => by rw [e]; exact RankinSelbergTheory.LocalIntegrandEulerProduct.pW_eq_zero_of_local_eq_zero hA.2 a z g)
  obtain ⟨S₀, s1, s2⟩ := fin_aux hn u u' p.2.2.1 p'.2.2.1 RankinSelbergTheory.ZetaIntegralConvergence₂.admOne J
  choose X X' Y x1 x2 x3 x4 using fun v => ex_loc (RankinSelbergTheory.C4.le_eq (J v))
  let W₂ : ∀ v : Pl K, GLv (Fin n) v → ℂ := fun v => if v ∈ S₀ then X v else W v
  let W₂' : ∀ v : Pl K, GLv (Fin n) v → ℂ := fun v => if v ∈ S₀ then X' v else W' v
  let Φ₂ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ := fun v => if v ∈ S₀ then Y v else SymplecticTransfer.integralVectorIndicator n v
  have eo : ∀ v ∉ S₀, W₂ v = W v ∧ W₂' v = W' v ∧ Φ₂ v = SymplecticTransfer.integralVectorIndicator n v := fun v h => by simp [W₂, W₂', Φ₂, h]
  have ei : ∀ v ∈ S₀, W₂ v = X v ∧ W₂' v = X' v ∧ Φ₂ v = Y v := fun v h => by simp [W₂, W₂', Φ₂, h]
  obtain ⟨φ₂, p₂⟩ := pure_fin hn u p (nz p h0) S₀ (W₁ := W₂) (fun v h => (eo v h).1) fun v h => by
    rw [(ei v h).1, RankinSelbergTheory.C4.ψt]; exact x1 v
  obtain ⟨φ₂', p₂'⟩ := pure_fin hn u' p' (nz p' h0') S₀ (W₁ := W₂') (fun v h => (eo v h).2.1) fun v h => by
    rw [(ei v h).2.1, RankinSelbergTheory.C4.ψf]; exact x2 v
  have hΦ₂ : AdmΦ Φ₂ := ⟨fun v => by
    by_cases c : v ∈ S₀
    · rw [(ei v c).2.2]; exact x3 v
    · rw [(eo v c).2.2]; exact SymplecticTransfer.integralIndicator_mem_schwartzBruhat, S₀.finite_toSet.compl_mem_cofinite |> Filter.Eventually.mono <| fun v h => (eo v h).2.2⟩
  have h1 : ∀ v, W₂ v ∈ Wh (π.loc v) (psi v) := fun v => RankinSelbergTheory.C4.ψt v ▸ p₂.2.2.1.1 v
  have h2 : ∀ v, W₂' v ∈ Wh (π'.loc v) (psi v)⁻¹ := fun v => RankinSelbergTheory.C4.ψf v ▸ p₂'.2.2.1.1 v
  choose E hE using fun v => (RankinSelbergTheory.C4.le_eq (J v)).1.2.1 _ ⟨W₂ v, h1 v, W₂' v, h2 v, Φ₂ v, hΦ₂.1 v, rfl⟩
  have dE := fun v => (RankinSelbergTheory.quot_ent (hE v)).1
  obtain ⟨E₀, y, -, hy⟩ := (D.ep hn hn J).1
  have ne : ∀ v ∈ S₀, E v ≠ 0 := fun v hv z => by
    have a1 := (quot_iff.1 (hE v)).2
    have a2 : ∀ᶠ s in lR, PsiE (X v) (X' v) (Y v) s = 0 := by
      filter_upwards [a1, ev_lR.2 ⟨y, hy⟩] with s b1 b2
      rw [z, (ei v hv).1, (ei v hv).2.1, (ei v hv).2.2] at b1
      have := b2.2.1 v
      simpa [this, eq_comm] using b1
    exact x4 v (a2.mono fun s h c => c h)
  obtain ⟨de, e0⟩ := prod_ne S₀ E dE ne
  obtain ⟨x, hx⟩ := ev_lR.1 (s2.and ((ev_lR.2 ⟨y, hy⟩).and
    ((Filter.eventually_all_finset S₀).2 fun v _ => (quot_iff.1 (hE v)).2)))
  refine ⟨φ₂, φ₂', W₂, W₂', Φ₂, _, x, p₂, p₂', hΦ₂, de, e0, fun s hs a ha => ?_⟩
  obtain ⟨q1, q2, q3⟩ := hx s hs
  rw [mul_comm]
  refine RankinSelbergTheory.C4.hp_mod (f := fun v => ((P v).eval (Xs v s))⁻¹) ha (fun v hv => ?_) fun v hv => ?_
  · have := q2.2.1 v
    rw [q3 v hv]; field_simp
  · have e1 := q1 v hv
    obtain ⟨b1, b2, b3⟩ := eo v hv
    rw [b1, b2, b3]
    exact eq_inv_of_mul_eq_one_left e1
end CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
end
end
