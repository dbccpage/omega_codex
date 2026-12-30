import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.EulerProducts
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.FamiliesAndTraces
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
import Gln.Functoriality.SmallRank.LFunctions.LandauLemma.ExponentBound
import Gln.Functoriality.SmallRank.LFunctions.LandauLemma.ConjugateParameter
section
open NumberField Filter Topology IsDedekindDomain Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData EulerProductAnalysis
namespace SteinbergAndConvergenceLemmas
theorem landau {W : AutomorphicData} {K : TotallyRealSubfield} (lf : LocalFacts W) (sh : AutomorphicComparison.LocalFactorShape W) {θ : W.Fam K} {N : ℕ}
    (hN : ∀ v, parameterDim (θ (.inl v)) = N) (hb : ∀ v, ∀ a ∈ θ v, |a.2| < 1) {S : Finset (Pl K)}
    (u : ∀ v, Sum.inl v ∉ S → Unr (θ (.inl v))) {c : TotallyRealFieldFinitePlace K → ℕ → ℝ} (c0 : ∀ v k, 0 ≤ c v k)
    (hc : ∀ v, Sum.inl v ∉ S → ∀ k, tr θ v k = c v k)
    {f Q : ℂ → ℂ} (hf : Differentiable ℂ f) (hQ : Differentiable ℂ Q) (Q0 : ∀ s : ℂ, 1 < s.re → Q s ≠ 0) {x₀ : ℝ}
    (h : ∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v => (ParameterLFactorInv (θ (.inl v)) s)⁻¹) a ∧
      f s * ∏ w, ParameterLFactorInv (θ (.inr w)) s = Q s * a) (s : ℝ) (hs : 1 < s) :
    Summable (DirichletSeriesPositivity.logEulerSeriesTerm (fun v : Out S => (qv v.1 : ℝ)) (fun v k => c v.1 k) s) := by
  have e : ∀ s, term (tr θ) S s = term (fun v k => (c v k : ℂ)) S s := fun s => funext fun x => by
    rw [term, term, hc _ x.1.2]
  have sm : ∀ s : ℂ, 2 < s.re → Summable (term (tr θ) S s) := fun s hs => (eul_diff (n := N) (b := 1)
    (fun v hv k => by
      have := tr_bound lf (u v hv) (fun a ha => (hb _ a ha).le) k
      rwa [hN] at this) (by linarith)).1
  have dL : ∀ v, Differentiable ℂ (ParameterLFactorInv (θ v)) := fun v => ((lf.laws K v).diff_L _).1
  refine DirichletSeriesPositivity.landauExp (Out S) (fun v => (qv v.1 : ℝ)) (fun v k => c v.1 k) (fun s => f s * (∏ w, ParameterLFactorInv (θ (.inr w)) s) *
    (∏ v ∈ S.toLeft, ParameterLFactorInv (θ (.inl v)) s) / Q s) 1 (max x₀ 2 + 1)
    (fun v => Nat.one_le_cast.2 (one_le_two.trans (two_le_qv₂ v.1))) (fun v => c0 v.1) ?_ ?_ (fun z hz => ?_) s hs
  · exact (FamiliesAndTraces.ser_iff S c _).2 ((congrArg (Summable ·) (e _)).mp
      (sm _ (by rw [Complex.ofReal_re]; linarith [le_max_right x₀ 2])))
  · have d1 : Differentiable ℂ fun s => ∏ w, ParameterLFactorInv (θ (.inr w)) s := .fun_finsetProd fun w _ => dL (.inr w)
    have d2 : Differentiable ℂ fun s => ∏ v ∈ S.toLeft, ParameterLFactorInv (θ (.inl v)) s :=
      .fun_finsetProd fun w _ => dL (.inl w)
    exact ((hf.fun_mul d1).fun_mul d2).differentiableOn.fun_div hQ.differentiableOn Q0
  · have z2 : 2 < z.re := by linarith [le_max_right x₀ 2]
    obtain ⟨a, a1, a2⟩ := h z (by linarith [le_max_left x₀ 2])
    have hb' : ∀ v, ∀ a ∈ θ v, |a.2| < z.re := fun v a ha => by linarith [hb v a ha]
    have p := AutomorphicComparison.eul_prod lf sh u hb' (sm z z2).hasSum
    have := ((S.toLeft.hasProd fun v => (ParameterLFactorInv (θ (.inl v)) z)⁻¹).mul_isCompl (t := {v | Sum.inl v ∉ S})
      (by rw [← eq_compl_iff_isCompl, eq_comm, compl_eq_comm]; ext v; simp) p).unique a1
    have n : ∏ v ∈ S.toLeft, ParameterLFactorInv (θ (.inl v)) z ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun v _ => AutomorphicComparison.parameterLFactorInv_ne_zero sh v _ (hb' _)
    have q := Q0 z (by linarith)
    have e2 : ∑' x, DirichletSeriesPositivity.logEulerSeriesTermComplex (fun v : Out S => (qv v.1 : ℝ)) (fun v k => c v.1 k) z x =
      ∑' x, term (tr θ) S z x :=
      tsum_congr fun x => by rw [e, term, DirichletSeriesPositivity.logEulerSeriesTermComplex, Complex.ofReal_natCast]
    rw [a2, ← this, Finset.prod_inv_distrib, e2]
    field_simp
open WeilDeligneTheory
theorem dual_par (B : Bas) (L : LocalGLRepresentationTheorems) {n} (x : Pt) (π : Cusp x.k (Fin n)) : π.dual.par x = dualP (π.par x) := by
  obtain ⟨a1, -, -, -, -, -, a7, -⟩ := B.locF _ n π x.v
  have R := (Classical.epsilon_spec L.ht : IsRecs rec').1 x
  let ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v) := ⟨(π.loc x.v).Y,
    { toFun := fun g => (π.loc x.v).π (SymplecticTransfer.starGL g)
      map_one' := by rw [show SymplecticTransfer.starGL (1 : AutomorphicComparison.GLv (Fin n) x.v) = 1 from Units.ext (by
        simp only [SymplecticTransfer.starGL, inv_one, Units.val_one, transpose_one]
        exact submatrix_one_equiv Fin.revPerm), map_one]
      map_mul' := fun g h => by
        rw [← map_mul]; congr 1; refine Units.ext ?_
        simp only [SymplecticTransfer.starGL, _root_.mul_inv_rev, Units.val_mul, transpose_mul]
        exact (submatrix_mul_equiv _ _ Fin.rev Fin.revPerm Fin.rev).symm }⟩
  have h := a7 ρ ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩
  exact (R.iso _ _ (Equiv.refl _) ρ _ h.1 (((B.locF _ n _ x.v).2.2.1 ρ h).imp fun _ he g y => he g y)).symm.trans
    (R.dual _ _ _ a1.1 h.1 (L.gk x n _ ρ a1.1 ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩))
theorem tr_conj {T : Multiset ℂ} (h : DirichletSeriesPositivity.Stable T) (k : ℕ) :
    DirichletSeriesPositivity.trPow (T.map (·⁻¹)) k = starRingEnd ℂ (DirichletSeriesPositivity.trPow T k) := by
  conv_lhs => rw [← h]
  simp [DirichletSeriesPositivity.trPow, map_multiset_sum]
variable (B : Bas) (L : LocalGLRepresentationTheorems) (sha : ShalikaCuspidalComponentsGeneric) (ex : Exp) (rs : RS) (hE : WeilDeligneTheory.T.EpsLoc)
include B L sha ex rs hE
theorem diag {K : TotallyRealSubfield} (π : UC K.K) {S : Finset (SymmetricPowerDeduction.Pl K)} (u : ∀ v, Sum.inl v ∉ S → Unr (π.par (.inl v)))
    (s : ℝ) (hs : 1 < s) : Summable (DirichletSeriesPositivity.logEulerSeriesTerm (fun v : Out S => (SymmetricPowerDeduction.qv v.1 : ℝ))
      (fun v k => ‖DirichletSeriesPositivity.trPow (sat (π.par (.inl v.1))) k‖ ^ 2) s) := by
  have lf : LocalFacts W0 := localFacts weil hE _
  have R := fun x => (Classical.epsilon_spec L.ht : IsRecs rec').1 x
  have gd := fun (ρ : UC K.K) v => (B.locF _ _ ρ.1.2 v).1.1
  have gp := fun v => (psi'.std (pt K v)).2
  have gn := fun (ρ : UC K.K) v => sha K v _ ρ.1.2 _ (gp v)
  choose P Pd ε h using fun v => L.jacquetPiatetskiShapiroShalika (pt K v) _ _ _ _ _ π.2.1 π.dual.2.1 (gd π v) (gd π.dual v) (gp v)
    (gn π v) (gn π.dual v)
  have k := fun v => (R (pt K v)).pair _ _ _ _ _ _ _ _ π.2.1 π.dual.2.1 (gd π v) (gd π.dual v) (gp v)
    (gn π v) (gn π.dual v) (h v)
  obtain ⟨f, g, Q, x₀, df, -, c, h1, -⟩ := rs K π π.dual P Pd ε h
  have d : ∀ v, π.dual.par (.inl v) = dualP (π.par (.inl v)) := fun v => by
    refine Eq.trans ?_ (dual_par B L (pt K v) π.1.2)
    have := π.dual_val
    generalize π.dual = ρ at this
    obtain ⟨_, _⟩ := ρ
    obtain rfl := this
    rfl
  refine landau lf (localShape_world weil hE _) (θ := tensorFamily₂ (W0.par π) (W0.par π.dual)) (N := π.1.1 * π.dual.1.1)
    (c := fun v k => ‖DirichletSeriesPositivity.trPow (sat (π.par (.inl v))) k‖ ^ 2)
    (fun v => ?_) (fun v x hx => ?_) (fun v hv => ?_) (fun _ _ => sq_nonneg _) (fun v hv k => ?_) df (Q := Q)
    ?_ (fun s hs => ?_) (x₀ := x₀) (fun s hs => ?_) s hs
  · exact ((lf.laws K _).dim_tensorParameter _ _).trans (congrArg₂ _
      (((R (pt K v)).dim _ _ (gd π v)).trans (Fintype.card_fin _))
      (((R (pt K v)).dim _ _ (gd π.dual v)).trans (Fintype.card_fin _)))
  · obtain ⟨a, ha, c, hc, -, e⟩ := mem_tensorParameter.1 hx
    rw [e]
    linarith [abs_add_le a.2 c.2, (ex K π _).1 a ha, (ex K π.dual _).1 c hc]
  · exact (lf.laws K (.inl v)).unramified_tensorParameter (u v hv) 
      ((congrArg Unr (d v)).mpr ((lf.laws K (.inl v)).unramified_dualParameter (u v hv)))
  · have H := lf.laws K (.inl v)
    have q : 0 < (W0.loc K (.inl v)).q := by
      rw [lf.q_eq]; have := two_le_qv₂ v; exact_mod_cast (by omega)
    show DirichletSeriesPositivity.trPow (sat (tenP (π.par (.inl v)) (π.dual.par (.inl v)))) k = _
    rw [d, H.trPow_satake_tensorParameter q.ne' (u v hv) (H.unramified_dualParameter (u v hv)), H.sat_dual (u v hv),
      tr_conj (H.stable_sat q (u v hv) (ex K π _).2), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · rcases c with ⟨-, rfl, -⟩ | ⟨t, -, -, rfl⟩
    exacts [differentiable_const _, by fun_prop]
  · rcases c with ⟨-, rfl, -⟩ | ⟨t, -, -, rfl⟩
    · exact one_ne_zero
    · refine mul_ne_zero (fun e => ?_) fun e => ?_ <;>
      · have := congrArg Complex.re e; simp at this; linarith
  · obtain ⟨a, -, a1, -, a2, -⟩ := h1 s hs
    exact ⟨a, by convert a1 using 3 with v; exact (k v s).1.symm, a2⟩
end SteinbergAndConvergenceLemmas
theorem rankinSelbergAbsConvergence_of_generic (B : Bas) (L : LocalGLRepresentationTheorems) (sha : ShalikaCuspidalComponentsGeneric) (ex : Exp) (rs : RS) (hE : WeilDeligneTheory.T.EpsLoc) : JacquetShalikaRankinSelbergConvergence := by
  intro K π π' S u s hs
  have lf : LocalFacts W0 := WeilDeligneTheory.localFacts WeilDeligneTheory.weil hE _
  refine ((SteinbergAndConvergenceLemmas.diag B L sha ex rs hE π (fun v hv => (u v hv).1) _ hs).add
    (SteinbergAndConvergenceLemmas.diag B L sha ex rs hE π' (fun v hv => (u v hv).2) _ hs)).of_norm_bounded fun x => ?_
  have q : (W0.loc K (.inl x.1.1)).q ≠ 0 := by
    rw [lf.q_eq]; have := two_le_qv₂ x.1.1; exact_mod_cast (by omega)
  rw [norm_term, (lf.laws K (.inl x.1.1)).trPow_satake_tensorParameter q (u _ x.1.2).1 (u _ x.1.2).2, norm_mul, DirichletSeriesPositivity.logEulerSeriesTerm, DirichletSeriesPositivity.logEulerSeriesTerm,
    ← add_div, ← add_mul]
  gcongr
  nlinarith [sq_nonneg (‖DirichletSeriesPositivity.trPow (sat (π.par (.inl x.1.1))) (x.2 + 1)‖ -
    ‖DirichletSeriesPositivity.trPow (sat (π'.par (.inl x.1.1))) (x.2 + 1)‖), norm_nonneg (DirichletSeriesPositivity.trPow (sat (π.par (.inl x.1.1))) (x.2 + 1)),
    norm_nonneg (DirichletSeriesPositivity.trPow (sat (π'.par (.inl x.1.1))) (x.2 + 1))]
end AutomorphicRepresentationsGL
end
end
section
open NumberField Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData WeilDeligneTheory
namespace Ex
theorem flip_of {l : SymmetricPowerDeduction.Loc} (H : l.Laws) {φ : l.Par} (h : dualP φ = φ.map fun a => (l.dual a.1, a.2)) :
    φ.map (fun a => (a.1, -a.2)) = φ := by
  simpa [dualP, H.dual_dual] using congrArg (Multiset.map fun a : l.Irr × ℝ => (l.dual a.1, a.2)) h
theorem isLoc_bar {K : Type} [Field K] [NumberField K] {n : ℕ} {π π' : Cusp K (Fin n)} (e : π'.1 = T.conjFunctionSubmodule π.1)
    {v ρ} (h : π.IsLoc v ρ) : π'.IsLoc v (cj ρ) := by
  obtain ⟨g, j, j0, j1, j2⟩ := h
  refine ⟨(isComplexConjugateRep_conj ρ).good g, ⟨⟨fun y => star (j (ofC ρ.Y y)), fun a b => by simp⟩, fun c a => by simp⟩,
    fun z => j0 (LinearMap.ext fun y => star_eq_zero.1 (LinearMap.congr_fun z y)),
    fun y => e ▸ Loc.mem_conjSubmodule_iff.2 (by simpa using j1 _), fun g y => congrArg star (j2 g y)⟩
variable (W : WeilGroupTheorems) (B : Bas) (L : LocalGLRepresentationTheorems) (smo : StrongMultiplicityOne₃)
include B L smo
theorem bar_eq {K : TotallyRealSubfield} {n : ℕ} (π : Cusp K.K (Fin n)) (u : π.Unitary) : π.dual.1 = T.conjFunctionSubmodule π.1 := by
  let π' : Cusp K.K (Fin n) := ⟨_, (B.cusps _ n π).2.2.1⟩
  refine congrArg Subtype.val (smo _ _ π.dual π' (.of_forall fun v => ?_))
  have R := Lc.isRec L.ht (pt K v)
  have g := fun ρ : Cusp K.K (Fin n) => (B.locF _ _ ρ v).1.1
  exact R.inj _ _ _ (g _) (g _) ((SteinbergAndConvergenceLemmas.dual_par B L (pt K v) π).trans
    (R.dual _ _ _ (g _) (g _) ((B.locF _ _ π v).2.2.2.2.2.2.2 u π' rfl)).symm)
include W
theorem symm {K : TotallyRealSubfield} (π : UC K.K) : ∀ v, (π.par v).map (fun a => (a.1, -a.2)) = π.par v
  | .inl v => by
    have h := isLoc_bar (bar_eq B L smo π.1.2 π.2.2) (B.locF _ _ π.1.2 v).1
    exact flip_of (W.laws _) ((SteinbergAndConvergenceLemmas.dual_par B L (pt K v) π.1.2).symm.trans
      ((Red.rec_iso L.ht h.1 ((B.locF _ _ _ v).2.2.1 _ h)).symm.trans
        (langlandsParam_complexConjugate W L.ht L.z1 L.z93 (B.locF _ _ π.1.2 v).1.1 (isComplexConjugateRep_conj _))))
  | .inr w => by
    have h := (B.locInf _ _ π.1.2).1 ⟨w, K.tr.isReal w⟩
    exact flip_of laws_real (h.2.1.symm.trans (h.2.2.1 _ (bar_eq B L smo π.1.2 π.2.2)))
end Ex
theorem exp' (W : WeilGroupTheorems) (B : Bas) (L : LocalGLRepresentationTheorems) (fl : FlathTheorem) (smo : StrongMultiplicityOne₃) (sha : ShalikaCuspidalComponentsGeneric) (rs : RS)
    (hE : WeilDeligneTheory.T.EpsLoc) : Exp := by
  intro K π v
  refine ⟨?_, Ex.symm W B L smo π v⟩
  have : Fact CharCusp := ⟨B.gl1.1⟩
  have lf : LocalFacts W0 := localFacts weil hE _
  have R := fun x => Lc.isRec L.ht x
  have gd := fun (ρ : UC K.K) v => (B.locF _ _ ρ.1.2 v).1.1
  have gp := fun v => (W.psi.std (pt K v)).2
  have gn := fun (ρ : UC K.K) v => sha K v _ ρ.1.2 _ (gp v)
  choose P Pd ε h using fun v => L.jacquetPiatetskiShapiroShalika (pt K v) _ _ _ _ _ π.2.1 π.dual.2.1 (gd π v) (gd π.dual v) (gp v)
    (gn π v) (gn π.dual v)
  have k := fun v => (R (pt K v)).pair _ _ _ _ _ _ _ _ π.2.1 π.dual.2.1 (gd π v) (gd π.dual v) (gp v)
    (gn π v) (gn π.dual v) (h v)
  obtain ⟨f, g, Q, x₀, df, -, c, h1, -, f0⟩ := rs K π π.dual P Pd ε h
  have d : ∀ v, π.dual.par v = dualP (π.par v) := fun v => by
    have := π.dual_val
    generalize π.dual = ρ at this
    obtain ⟨_, _⟩ := ρ
    obtain rfl := this
    rcases v with v | w
    exacts [SteinbergAndConvergenceLemmas.dual_par B L (pt K v) π.1.2, ((B.locInf _ _ π.1.2).1 _).2.1]
  obtain ⟨t, ht, -, rfl⟩ := c.resolve_left fun c => c.1 0 (UC.abs_zero _).symm
  obtain rfl := UC.abs_eq ht
  refine Ex.small lf (localShape_world weil hE _) (φ := W0.par π) π.2.1 ?_ ?_ (Ex.symm W B L smo π)
    ((fl _ _ π.1.2).unr.mono fun v h => (L.cas (pt K v) _ _ (gd π v)).1 (h _ (B.locF _ _ _ v).1))
    df f0 (x₀ := x₀) (fun s hs => ?_) v
  · rintro (v | w)
    exacts [((R (pt K v)).dim _ _ (gd π v)).trans (Fintype.card_fin _),
      parR_dim ((((B.locInf _ _ π.1.2).1 ⟨w, K.tr.isReal w⟩).1 _).2 rfl)]
  · rintro (v | w)
    · rw [(localShape_world weil hE _).unr K v _ (lf.unr_one K v).1, (lf.unr_one K v).2]; simp
    · show (Complex.Gammaℝ _)⁻¹ = 0
      simp [Complex.Gammaℝ]
  · obtain ⟨a, -, a1, -, a2, -⟩ := h1 s hs
    refine ⟨a, ?_, ?_⟩
    · convert a1 using 3 with v
      exact (congrArg (fun φ => ParameterLFactorInv (tenP (π.par (.inl v)) φ) s) (d (.inl v)).symm).trans (k v s).1.symm
    · simp only [d] at a2
      exact a2.trans (by simp)
theorem rankinSelbergAbsConvergence_of_flath_of_generic (W : WeilGroupTheorems) (B : Bas) (L : LocalGLRepresentationTheorems) (fl : FlathTheorem) (smo : StrongMultiplicityOne₃) (sha : ShalikaCuspidalComponentsGeneric) (rs : RS)
    (hE : WeilDeligneTheory.T.EpsLoc) : JacquetShalikaRankinSelbergConvergence := rankinSelbergAbsConvergence_of_generic B L sha (exp' W B L fl smo sha rs hE) rs hE
end AutomorphicRepresentationsGL
end
end
