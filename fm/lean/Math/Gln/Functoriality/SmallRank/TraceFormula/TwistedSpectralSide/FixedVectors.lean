import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeExponents
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.CuspidalData
section
open NumberField Matrix Set
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.LeviCongruenceConjugation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt IntegralGLSubgroup)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open RamanujanSelberg.FiniteVectorLocalAveraging
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem finite_quotient_open_subgroupOf {v : Pl K} {C U : Subgroup (GLv (Fin n) v)} (Co : IsOpen (C : Set (GLv (Fin n) v)))
    (Ck : C ≤ IntegralGLSubgroup v (Fin n)) (hU : IsOpen (U : Set (GLv (Fin n) v))) : Finite (C ⧸ U.subgroupOf C) := by
  have hc : IsCompact (C : Set (GLv (Fin n) v)) :=
    (SymplecticTransfer.integralGLSubgroup_compact (v := v) (ι := Fin n)).of_isClosed_subset (C.isClosed_of_isOpen Co) Ck
  have := isCompact_iff_compactSpace.1 hc
  exact Subgroup.quotient_finite_of_isOpen _ (hU.preimage continuous_subtype_val)
theorem exists_translate_average_ne_zero (π : Cusp K (Fin n)) (v : Pl K) {C : Subgroup (GLv (Fin n) v)} (Co : IsOpen (C : Set (GLv (Fin n) v)))
    (Ck : C ≤ IntegralGLSubgroup v (Fin n)) {y0 : (π.loc v).Y} (y00 : y0 ≠ 0) (fy : ∀ k ∈ C, (π.loc v).π k y0 = y0)
    {ψ : RamanujanSelberg.GK K n → ℂ} (h : ψ ∈ π.fin) (h0 : ψ ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → GLv (Fin n) v), (∑ i, tv v (t i) ψ) ≠ 0 ∧
      ∀ k ∈ C, tv v k (∑ i, tv v (t i) ψ) = ∑ i, tv v (t i) ψ := by
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective π.1.subtype (Submodule.ker_subtype _)
  let I : (RamanujanSelberg.GK K n → ℂ) →ₗ[ℂ] D.E.E := D.i ∘ₗ r
  have hI : ∀ φ (m : φ ∈ π.1), I φ = D.i ⟨φ, m⟩ := fun φ m => congrArg D.i (LinearMap.congr_fun hr ⟨φ, m⟩)
  have hI0 : ∀ φ ∈ π.1, φ ≠ 0 → I φ ≠ 0 := fun φ m n0 e => by
    rw [hI φ m] at e
    exact n0 (congrArg Subtype.val (D.inj (e.trans (map_zero D.i).symm)))
  have hIg : ∀ g, ∀ φ ∈ π.1, I (rt g φ) = Complex.exp (D.s * AutomorphicRepresentationsGL.tG g) • D.E.ρ g (I φ) := fun g φ m => by
    rw [hI _ (π.rinv g _ m), hI _ m]
    exact D.eqv g ⟨φ, m⟩
  have hIk : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ φ ∈ π.1, I (tv v k φ) = D.E.ρ (finitePlaceEmbeddingGL v k) (I φ) := fun k hk φ m => by
    rw [localRightTranslate_apply, hIg _ _ m, LocalHarmonicAnalysis.NumberFieldFlath.tG_eq_zero_of_mem_KA (LocalHarmonicAnalysis.NumberFieldFlath.jF_mem_KA_of_integral hk)]; simp
  let l : (RamanujanSelberg.GK K n → ℂ) →ₗ[ℂ] ℂ := (innerₛₗ ℂ (I ψ)) ∘ₗ I
  have hl : ∀ φ, l φ = ⟪I ψ, I φ⟫_ℂ := fun φ => rfl
  have l0 : l ψ ≠ 0 := by
    rw [hl]; exact inner_self_ne_zero.2 (hI0 ψ h.1 h0)
  obtain ⟨U0, -, -, m0⟩ := fin_lev π v h
  obtain ⟨j, y, hj, hy⟩ : ∃ j y, IsLocalComponentMap π v j ∧ l (j y) ≠ 0 := by
    by_contra! c
    refine l0 ((Submodule.span_le (p := LinearMap.ker l)).2 ?_ m0)
    rintro _ ⟨j, y, a, -, rfl⟩
    exact c j y a
  have irr := (LocalHarmonicAnalysis.locAll.1 K n π v).1.1.2
  let W : Submodule ℂ (π.loc v).Y := Submodule.span ℂ (range fun g => (π.loc v).π g y0)
  have hW : W = ⊤ := by
    refine (irr.2 W fun g ξ hξ => (Submodule.span_le (p := W.comap ((π.loc v).π g))).2 ?_ hξ).resolve_left fun e => ?_
    · rintro _ ⟨x, rfl⟩
      refine Submodule.subset_span ⟨g * x, ?_⟩
      simp
    · have : y0 ∈ W := Submodule.subset_span ⟨1, by simp⟩
      rw [e] at this
      exact y00 ((Submodule.mem_bot ℂ).1 this)
  obtain ⟨g, hg⟩ : ∃ g, l (j ((π.loc v).π g y0)) ≠ 0 := by
    by_contra! c
    refine hy ((Submodule.span_le (p := LinearMap.ker (l ∘ₗ j))).2 ?_ (hW ▸ Submodule.mem_top : y ∈ W))
    rintro _ ⟨x, rfl⟩
    exact c x
  have hx := hj.1 y0
  have fx : ∀ k ∈ C, tv v k (j y0) = j y0 := fun k hk => by rw [← hj.2, fy k hk]
  rw [hj.2] at hg
  have m1 := tv_mem_fin v g⁻¹ h
  have e1 : ⟪I (tv v g⁻¹ ψ), I (j y0)⟫_ℂ ≠ 0 := by
    have a1 := hIg (finitePlaceEmbeddingGL v g⁻¹) ψ h.1
    have a2 := hIg (finitePlaceEmbeddingGL v g) _ hx.1
    rw [hl, localRightTranslate_apply, a2, inner_smul_right] at hg
    rw [localRightTranslate_apply, a1, inner_smul_left, map_inv, adj]
    refine mul_ne_zero ?_ (right_ne_zero_of_mul hg)
    simp [Complex.exp_ne_zero]
  obtain ⟨U, Uo, Uk, mU⟩ := fin_lev π v m1
  obtain ⟨ι, _, _, t, tK, ht⟩ := coset (tv (n := n) v) C U (finite_quotient_open_subgroupOf Co Ck Uo)
  have hs1 : ∀ i, ⟪I (tv v (t i) (tv v g⁻¹ ψ)), I (j y0)⟫_ℂ = ⟪I (tv v g⁻¹ ψ), I (j y0)⟫_ℂ := fun i => by
    have := congrArg I (fx _ (tK i))
    rw [hIk _ (Ck (tK i)) _ hx.1] at this
    rw [hIk _ (Ck (tK i)) _ m1.1]
    conv_lhs => rw [← this]
    rw [LinearIsometryEquiv.inner_map_map]
  refine ⟨ι, inferInstance, fun i => t i * g⁻¹, fun e => ?_, fun k hk => ?_⟩
  · simp only [map_mul, Module.End.mul_apply] at e
    have := congrArg (fun f => ⟪I f, I (j y0)⟫_ℂ) e
    simp only [map_sum, sum_inner, hs1, Finset.sum_const, map_zero, inner_zero_left] at this
    rw [← Nat.cast_smul_eq_nsmul ℂ] at this
    exact (smul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_univ.trans_ne Fintype.card_ne_zero)) e1) this
  · simp only [map_mul, Module.End.mul_apply]
    exact ht _ (fun u hu => tv_eq_self_of_mem_AL mU hu) k hk
set_option synthInstance.maxHeartbeats 400000 in
theorem ex_S {J : Subgroup (GL (Fin n) (FiniteAdeles₄ K))} (Jo : IsOpen (J : Set (GL (Fin n) (FiniteAdeles₄ K)))) :
    ∃ S : Finset (Pl K), ∀ h ∈ Loc.Kf K (Fin n), (∀ v ∈ S, Loc.cp v h = 1) → h ∈ J := by
  obtain ⟨S, hS⟩ := (Loc.Kf_compact.diff Jo).elim_finite_subfamily_closed (fun v : Pl K => Loc.cp v ⁻¹' {1})
    (fun v => isClosed_singleton.preimage (Loc.continuous_localComponent₂ v)) (Set.disjoint_left.2 fun g a b => a.2 (by
      rw [show g = 1 from Loc.gl_ext fun v => (mem_iInter.1 b v).trans (map_one _).symm]; exact J.one_mem))
  refine ⟨S, fun h hK h1 => ?_⟩
  by_contra c
  exact Set.eq_empty_iff_forall_notMem.1 hS.inter_eq h ⟨⟨hK, c⟩, mem_iInter₂.2 h1⟩
theorem glob (π : Cusp K (Fin n)) (C : ∀ v : Pl K, Set (GLv (Fin n) v)) (Ck : ∀ v, C v ⊆ IntegralGLSubgroup v (Fin n))
    (hy : ∀ v, ∃ y : (π.loc v).Y, y ≠ 0 ∧ ∀ k ∈ C v, (π.loc v).π k y = y) :
    ∃ φ ∈ π.fin, φ ≠ 0 ∧ ∀ h : GL (Fin n) (FiniteAdeles₄ K), (∀ v, Loc.cp v h ∈ C v) →
      ∀ a, φ (a * ((1, h) : RamanujanSelberg.GK K n)) = φ a := by
  classical
  choose y y0 fy using hy
  let Cs : ∀ v : Pl K, Subgroup (GLv (Fin n) v) := fun v => st (π.loc v).π (y v) ⊓ IntegralGLSubgroup v (Fin n)
  have Co : ∀ v, IsOpen (Cs v : Set (GLv (Fin n) v)) := fun v =>
    ((LocalHarmonicAnalysis.locAll.1 K n π v).2.1.1 (y v)).inter SymplecticTransfer.integralGLSubgroup_open
  have Cl : ∀ v, Cs v ≤ IntegralGLSubgroup v (Fin n) := fun v => inf_le_right
  have Cf : ∀ v, ∀ k ∈ Cs v, (π.loc v).π k (y v) = y v := fun v k hk => hk.1
  obtain ⟨ψ0, h0, n0⟩ := (LocalHarmonicAnalysis.flathAll K n π).ne
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨J, Jo, hJ⟩ := GT.Bd.lev D LocalHarmonicAnalysis.NumberFieldFlath.tp (φ := ⟨ψ0, h0.1⟩) h0
  obtain ⟨S, hS⟩ := ex_S Jo
  let F : (RamanujanSelberg.GK K n → ℂ) → Prop := fun ψ => ∀ h ∈ Loc.Kf K (Fin n), (∀ v ∈ S, Loc.cp v h = 1) →
    ∀ g, ψ (g * ((1, h) : RamanujanSelberg.GK K n)) = ψ g
  have key : ∀ T : Finset (Pl K), T ⊆ S → ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ F ψ ∧ ∀ v ∈ T, ∀ k ∈ Cs v, tv v k ψ = ψ := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨ψ0, h0, n0, fun h hK h1 g => hJ _ (hS h hK h1) g, by simp⟩
    | insert a T ha ih =>
      intro hT
      obtain ⟨ψ, m, n1, f1, f2⟩ := ih ((Finset.subset_insert _ _).trans hT)
      obtain ⟨ι, _, t, e0, e1⟩ := exists_translate_average_ne_zero π a (Co a) (Cl a) (y0 a) (Cf a) m n1
      refine ⟨_, fin_sum a t m, e0, fun h hK h1 g => ?_, fun v hv k hk => ?_⟩
      · have ha' : Loc.cp a h = 1 := h1 a (hT (Finset.mem_insert_self _ _))
        simp only [Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        show ψ (g * ((1, h) : RamanujanSelberg.GK K n) * finitePlaceEmbeddingGL a (t i)) = ψ (g * finitePlaceEmbeddingGL a (t i))
        rw [mul_assoc, UnitaryConverseTheorem.B.mul_localEmbedding_comm_of_component_eq_one (w := ((1, h) : RamanujanSelberg.GK K n)) ha', ← mul_assoc]
        exact f1 h hK h1 _
      · by_cases e : v = a
        · subst e; exact e1 k hk
        · rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => by
            rw [localRightTranslate_comm_of_ne e, f2 v ((Finset.mem_insert.1 hv).resolve_left e) k hk]
  obtain ⟨ψ, m, n1, f1, f2⟩ := key S subset_rfl
  refine ⟨ψ, m, n1, fun h hh a => ?_⟩
  have fin : ∀ T : Finset (Pl K), T ⊆ S → ∀ h ∈ Loc.Kf K (Fin n), (∀ v ∈ T, Loc.cp v h ∈ Cs v) →
      (∀ v ∈ S, v ∉ T → Loc.cp v h = 1) → ∀ g, ψ (g * ((1, h) : RamanujanSelberg.GK K n)) = ψ g := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ h hK _ h1 g => f1 h hK (fun v hv => h1 v hv (by simp)) g
    | insert b T hb ih =>
      intro hT h hK h1 h2 g
      set c := Loc.cp b h with hc
      let h' : GL (Fin n) (FiniteAdeles₄ K) := h * ((finitePlaceEmbeddingGL b c).2)⁻¹
      have cb : Loc.cp b h' = 1 := by
        show Loc.cp b (h * ((finitePlaceEmbeddingGL b c).2)⁻¹) = 1
        rw [map_mul, map_inv, Loc.cp_jF_snd, ← hc, mul_inv_cancel]
      have cn : ∀ v, v ≠ b → Loc.cp v h' = Loc.cp v h := fun v e => by
        show Loc.cp v (h * ((finitePlaceEmbeddingGL b c).2)⁻¹) = _
        rw [map_mul, map_inv, Loc.localComponent_finiteEmbedding_of_ne₂ e, inv_one, mul_one]
      have e : ((1, h) : RamanujanSelberg.GK K n) = ((1, h') : RamanujanSelberg.GK K n) * finitePlaceEmbeddingGL b c := Prod.ext (by simp [finitePlaceEmbeddingGL]) (by
        show h = h * ((finitePlaceEmbeddingGL b c).2)⁻¹ * (finitePlaceEmbeddingGL b c).2
        rw [inv_mul_cancel_right])
      have hK' : h' ∈ Loc.Kf K (Fin n) := Loc.mem_Kf.2 fun v => by
        by_cases ev : v = b
        · subst ev; rw [cb]; exact one_mem _
        · rw [cn v ev]; exact Loc.mem_Kf.1 hK v
      have s1 : ψ (g * ((1, h) : RamanujanSelberg.GK K n)) = ψ (g * ((1, h') : RamanujanSelberg.GK K n)) := by
        rw [e, ← mul_assoc]
        exact congrFun (f2 b (hT (Finset.mem_insert_self _ _)) c (h1 b (Finset.mem_insert_self _ _))) _
      rw [s1]
      refine ih ((Finset.subset_insert _ _).trans hT) h' hK' (fun v hv => ?_) (fun v hv hn => ?_) g
      · have ev : v ≠ b := fun e => hb (e ▸ hv)
        rw [cn v ev]; exact h1 v (Finset.mem_insert_of_mem hv)
      · by_cases ev : v = b
        · subst ev; exact cb
        · rw [cn v ev]; exact h2 v hv (fun z => (Finset.mem_insert.1 z).elim ev hn)
  have sub : ∀ v, C v ⊆ Cs v := fun v k hk => ⟨fy v k hk, Ck v hk⟩
  exact fin S subset_rfl h (Loc.mem_Kf.2 fun v => Ck v (hh v)) (fun v _ => sub v (hh v)) (fun v hv z => absurd hv z) a
end TwistedTraceFormula.S.LeviCongruenceConjugation
end
end
section
open NumberField Matrix Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.KTypeDegreeTranslates
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt IntegralGLSubgroup)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open RamanujanSelberg.FiniteVectorLocalAveraging
open TwistedTraceFormula.S.LeviCongruenceConjugation
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem glob' (π : Cusp K (Fin n)) (C : ∀ v : Pl K, Set (GLv (Fin n) v)) (Ck : ∀ v, C v ⊆ IntegralGLSubgroup v (Fin n))
    (hy : ∀ v, ∃ y : (π.loc v).Y, y ≠ 0 ∧ ∀ k ∈ C v, (π.loc v).π k y = y)
    (Q : (RamanujanSelberg.GK K n → ℂ) → Prop) (hQ : ∀ (v : Pl K) (ι : Type) [Fintype ι] (t : ι → GLv (Fin n) v) (ψ : RamanujanSelberg.GK K n → ℂ),
      Q ψ → Q (∑ i, tv v (t i) ψ)) {ψ0 : RamanujanSelberg.GK K n → ℂ} (h0 : ψ0 ∈ π.fin) (n0 : ψ0 ≠ 0) (q0 : Q ψ0) :
    ∃ φ ∈ π.fin, φ ≠ 0 ∧ Q φ ∧ ∀ h : GL (Fin n) (FiniteAdeles₄ K), (∀ v, Loc.cp v h ∈ C v) →
      ∀ a, φ (a * ((1, h) : RamanujanSelberg.GK K n)) = φ a := by
  classical
  choose y y0 fy using hy
  let Cs : ∀ v : Pl K, Subgroup (GLv (Fin n) v) := fun v => st (π.loc v).π (y v) ⊓ IntegralGLSubgroup v (Fin n)
  have Co : ∀ v, IsOpen (Cs v : Set (GLv (Fin n) v)) := fun v =>
    ((LocalHarmonicAnalysis.locAll.1 K n π v).2.1.1 (y v)).inter SymplecticTransfer.integralGLSubgroup_open
  have Cl : ∀ v, Cs v ≤ IntegralGLSubgroup v (Fin n) := fun v => inf_le_right
  have Cf : ∀ v, ∀ k ∈ Cs v, (π.loc v).π k (y v) = y v := fun v k hk => hk.1
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨J, Jo, hJ⟩ := GT.Bd.lev D LocalHarmonicAnalysis.NumberFieldFlath.tp (φ := ⟨ψ0, h0.1⟩) h0
  obtain ⟨S, hS⟩ := ex_S Jo
  let F : (RamanujanSelberg.GK K n → ℂ) → Prop := fun ψ => ∀ h ∈ Loc.Kf K (Fin n), (∀ v ∈ S, Loc.cp v h = 1) →
    ∀ g, ψ (g * ((1, h) : RamanujanSelberg.GK K n)) = ψ g
  have key : ∀ T : Finset (Pl K), T ⊆ S → ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ Q ψ ∧ F ψ ∧ ∀ v ∈ T, ∀ k ∈ Cs v, tv v k ψ = ψ := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨ψ0, h0, n0, q0, fun h hK h1 g => hJ _ (hS h hK h1) g, by simp⟩
    | insert a T ha ih =>
      intro hT
      obtain ⟨ψ, m, n1, q1, f1, f2⟩ := ih ((Finset.subset_insert _ _).trans hT)
      obtain ⟨ι, _, t, e0, e1⟩ := exists_translate_average_ne_zero π a (Co a) (Cl a) (y0 a) (Cf a) m n1
      refine ⟨_, fin_sum a t m, e0, hQ a ι t ψ q1, fun h hK h1 g => ?_, fun v hv k hk => ?_⟩
      · have ha' : Loc.cp a h = 1 := h1 a (hT (Finset.mem_insert_self _ _))
        simp only [Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        show ψ (g * ((1, h) : RamanujanSelberg.GK K n) * finitePlaceEmbeddingGL a (t i)) = ψ (g * finitePlaceEmbeddingGL a (t i))
        rw [mul_assoc, UnitaryConverseTheorem.B.mul_localEmbedding_comm_of_component_eq_one (w := ((1, h) : RamanujanSelberg.GK K n)) ha', ← mul_assoc]
        exact f1 h hK h1 _
      · by_cases e : v = a
        · subst e; exact e1 k hk
        · rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => by
            rw [localRightTranslate_comm_of_ne e, f2 v ((Finset.mem_insert.1 hv).resolve_left e) k hk]
  obtain ⟨ψ, m, n1, q1, f1, f2⟩ := key S subset_rfl
  refine ⟨ψ, m, n1, q1, fun h hh a => ?_⟩
  have fin : ∀ T : Finset (Pl K), T ⊆ S → ∀ h ∈ Loc.Kf K (Fin n), (∀ v ∈ T, Loc.cp v h ∈ Cs v) →
      (∀ v ∈ S, v ∉ T → Loc.cp v h = 1) → ∀ g, ψ (g * ((1, h) : RamanujanSelberg.GK K n)) = ψ g := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ h hK _ h1 g => f1 h hK (fun v hv => h1 v hv (by simp)) g
    | insert b T hb ih =>
      intro hT h hK h1 h2 g
      set c := Loc.cp b h with hc
      let h' : GL (Fin n) (FiniteAdeles₄ K) := h * ((finitePlaceEmbeddingGL b c).2)⁻¹
      have cb : Loc.cp b h' = 1 := by
        show Loc.cp b (h * ((finitePlaceEmbeddingGL b c).2)⁻¹) = 1
        rw [map_mul, map_inv, Loc.cp_jF_snd, ← hc, mul_inv_cancel]
      have cn : ∀ v, v ≠ b → Loc.cp v h' = Loc.cp v h := fun v e => by
        show Loc.cp v (h * ((finitePlaceEmbeddingGL b c).2)⁻¹) = _
        rw [map_mul, map_inv, Loc.localComponent_finiteEmbedding_of_ne₂ e, inv_one, mul_one]
      have e : ((1, h) : RamanujanSelberg.GK K n) = ((1, h') : RamanujanSelberg.GK K n) * finitePlaceEmbeddingGL b c := Prod.ext (by simp [finitePlaceEmbeddingGL]) (by
        show h = h * ((finitePlaceEmbeddingGL b c).2)⁻¹ * (finitePlaceEmbeddingGL b c).2
        rw [inv_mul_cancel_right])
      have hK' : h' ∈ Loc.Kf K (Fin n) := Loc.mem_Kf.2 fun v => by
        by_cases ev : v = b
        · subst ev; rw [cb]; exact one_mem _
        · rw [cn v ev]; exact Loc.mem_Kf.1 hK v
      have s1 : ψ (g * ((1, h) : RamanujanSelberg.GK K n)) = ψ (g * ((1, h') : RamanujanSelberg.GK K n)) := by
        rw [e, ← mul_assoc]
        exact congrFun (f2 b (hT (Finset.mem_insert_self _ _)) c (h1 b (Finset.mem_insert_self _ _))) _
      rw [s1]
      refine ih ((Finset.subset_insert _ _).trans hT) h' hK' (fun v hv => ?_) (fun v hv hn => ?_) g
      · have ev : v ≠ b := fun e => hb (e ▸ hv)
        rw [cn v ev]; exact h1 v (Finset.mem_insert_of_mem hv)
      · by_cases ev : v = b
        · subst ev; exact cb
        · rw [cn v ev]; exact h2 v hv (fun z => (Finset.mem_insert.1 z).elim ev hn)
  have sub : ∀ v, C v ⊆ Cs v := fun v k hk => ⟨fy v k hk, Ck v hk⟩
  exact fin S subset_rfl h (Loc.mem_Kf.2 fun v => Ck v (hh v)) (fun v _ => sub v (hh v)) (fun v hv z => absurd hv z) a
end TwistedTraceFormula.S.KTypeDegreeTranslates
end
end
section
open NumberField Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
namespace LeviCongruenceConjugation
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SymplecticTransfer (Blocks IntegralGLSubgroup qv)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL)
open UnitaryConverseTheorem (Lev)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
theorem r_K (l : Lev n) (i) {k : GL (Fin (l.m i)) (Fv K v)} (hk : k ∈ IntegralGLSubgroup v (Fin (l.m i))) :
    l.r _ i k ∈ IntegralGLSubgroup v (l.β.B i) := by
  have h := SymplecticTransfer.mem_integralGLSubgroup.1 hk
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => h.1 (l.e i a) (l.e i b), fun a b => ?_⟩
  rw [← map_inv]
  exact h.2 (l.e i a) (l.e i b)
theorem levi_K (l : Lev n) {v : Pl K} {m : ∀ i, GL (Fin (l.m i)) (Fv K v)} (hm : ∀ i, m i ∈ IntegralGLSubgroup v (Fin (l.m i))) :
    l.β.levi (fun i => l.r _ i (m i)) ∈ IntegralGLSubgroup v (Fin n) := UnitaryConverseTheorem.B.levi_mem_integralGLSubgroup fun i => r_K l i (hm i)
theorem inv_residueCard_pow_pos (v : Pl K) (e : ℕ) : (0 : ℝ) < ((qv v : ℝ) ^ e)⁻¹ := inv_pos.2 (pow_pos (zero_lt_one.trans (SymplecticTransfer.one_lt_residueCard₇ v)) e)
theorem inv_residueCard_pow_nonneg (v : Pl K) (e : ℕ) : (0 : ℝ) ≤ ((qv v : ℝ) ^ e)⁻¹ := (inv_residueCard_pow_pos v e).le
theorem one_mem_localPrincipalCongruenceSet (v : Pl K) (r e : ℕ) : (1 : GLv (Fin r) v) ∈ LocalPrincipalCongruenceSet v r e :=
  ⟨one_mem _, fun a b => by simpa using inv_residueCard_pow_nonneg v e⟩
theorem localPrincipalCongruenceSet_mem_nhds_one (v : Pl K) (r e : ℕ) : LocalPrincipalCongruenceSet v r e ∈ 𝓝 (1 : GLv (Fin r) v) := by
  have hq := inv_residueCard_pow_pos v e
  have c : ∀ a b, ∀ᶠ g : GLv (Fin r) v in 𝓝 1, ‖g.val a b - (1 : Matrix (Fin r) (Fin r) (Fv K v)) a b‖ < ((qv v : ℝ) ^ e)⁻¹ := fun a b => by
    have c0 : Continuous fun g : GLv (Fin r) v => ‖g.val a b - (1 : Matrix (Fin r) (Fin r) (Fv K v)) a b‖ :=
      ((SymplecticTransfer.gl_entry_cont a b).sub continuous_const).norm
    refine (c0.tendsto 1).eventually_lt_const ?_
    simpa using hq
  filter_upwards [SymplecticTransfer.integralGLSubgroup_open.mem_nhds (one_mem (IntegralGLSubgroup v (Fin r))), eventually_all.2 fun a => eventually_all.2 (c a)] with g h1 h2
  exact ⟨h1, fun a b => (h2 a b).le⟩
theorem conj_mem_localPrincipalCongruenceSet {v : Pl K} {r e : ℕ} {k g : GLv (Fin r) v} (hk : k ∈ IntegralGLSubgroup v (Fin r)) (hg : g ∈ LocalPrincipalCongruenceSet v r e) :
    k⁻¹ * g * k ∈ LocalPrincipalCongruenceSet v r e := by
  refine ⟨mul_mem (mul_mem (inv_mem hk) hg.1) hk, fun a b => ?_⟩
  have hK := SymplecticTransfer.mem_integralGLSubgroup.1 hk
  have e1 : (k⁻¹ * g * k).val - 1 = (k⁻¹).val * (g.val - 1) * k.val := by
    simp [Units.val_mul, mul_sub, sub_mul]
  rw [← Matrix.sub_apply, e1, Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (inv_residueCard_pow_nonneg v e) fun c _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hK.1 c b)).trans ?_
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (inv_residueCard_pow_nonneg v e) fun d _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hK.2 a d)).trans (hg.2 d c)
theorem levi_mem_localPrincipalCongruenceSet (l : Lev n) {v : Pl K} {e : ℕ} {m : ∀ i, GL (Fin (l.m i)) (Fv K v)} (hm : ∀ i, m i ∈ LocalPrincipalCongruenceSet v (l.m i) e) :
    l.β.levi (fun i => l.r _ i (m i)) ∈ LocalPrincipalCongruenceSet v n e := by
  refine ⟨levi_K l fun i => (hm i).1, fun a b => ?_⟩
  rw [Blocks.levi_val]
  by_cases h : l.β.blk b = l.β.blk a
  · simp only [Blocks.leviMatrix, dif_pos h]
    have e1 : (1 : Matrix (Fin n) (Fin n) (Fv K v)) a b =
        (1 : Matrix _ _ (Fv K v)) (l.e _ ⟨a, rfl⟩) (l.e _ ⟨b, h⟩) := by
      by_cases ab : a = b
      · subst ab; simp
      · rw [Matrix.one_apply_ne ab, Matrix.one_apply_ne]
        intro z
        exact ab (congrArg Subtype.val ((l.e _).injective z))
    rw [e1, UnitaryConverseTheorem.B.r_val]
    exact (hm _).2 _ _
  · have ab : a ≠ b := by rintro rfl; exact h rfl
    simp only [Blocks.leviMatrix, dif_neg h, Matrix.one_apply_ne ab, sub_zero, norm_zero]
    exact inv_residueCard_pow_nonneg v e
end LeviCongruenceConjugation
open LeviCongruenceConjugation
open SymplecticTransfer (IntegralGLSubgroup)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL)
theorem sphericalOfConstantTerm_holds : SphericalOfConstantTerm := fun K _ n l ρ z R Φ v hΦ hK i => by
  refine loc_fix R (v := v) hΦ (fun i => (IntegralGLSubgroup v (Fin (l.m i)) : Set _)) (fun i => one_mem _)
    (fun i => SymplecticTransfer.integralGLSubgroup_open.mem_nhds (one_mem _)) (fun i => subset_rfl) (fun m hm k hk a => ?_) i
  have hg : k⁻¹ * l.β.levi (fun i => l.r _ i (m i)) * k ∈ IntegralGLSubgroup v (Fin n) :=
    mul_mem (mul_mem (inv_mem hk) (levi_K l hm)) hk
  exact hK (finitePlaceEmbeddingGL v _).2 (by rw [show GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) _ = _ from AutomorphicRepresentationsGL.Loc.cp_jF_snd v _]; exact hg)
    (fun u hu => AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ hu _) a
theorem levelOfConstantTerm_holds : LevelOfConstantTerm := fun K _ n l ρ z R Φ e hΦ _ hP i => by
  obtain ⟨φ, m, n1, hf⟩ := glob (ρ i) (fun v => LocalPrincipalCongruenceSet v (l.m i) (e v)) (fun v k hk => hk.1) fun v =>
    loc_fix R hΦ (fun j => LocalPrincipalCongruenceSet v (l.m j) (e v)) (fun j => one_mem_localPrincipalCongruenceSet v _ _) (fun j => localPrincipalCongruenceSet_mem_nhds_one v _ _) (fun j k hk => hk.1)
      (fun m hm k hk a => hP (finitePlaceEmbeddingGL v _).2 (fun u => by
        by_cases h : u = v
        · subst h
          rw [show GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) _ = _ from AutomorphicRepresentationsGL.Loc.cp_jF_snd u _]
          exact conj_mem_localPrincipalCongruenceSet hk (levi_mem_localPrincipalCongruenceSet l hm)
        · rw [show GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev u) _ = _ from AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h _]
          exact one_mem_localPrincipalCongruenceSet u _ _) a) i
  refine ⟨φ, m.1, n1, ?_, fun h hh a => hf h hh a⟩
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k φ) '' (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K (l.m i) : Set _))) := m.2
  have hs : ArchimedeanMaximalCompactSet K (l.m i) ⊆ (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K (l.m i) : Set _) := fun g hg =>
    Subgroup.subset_closure ⟨hg.1, hg.2.1, fun v => by rw [hg.2.2, map_one]; exact one_mem _⟩
  exact Submodule.finiteDimensional_of_le (Submodule.span_mono (Set.image_mono hs))
end TwistedTraceFormula.S
end
end
