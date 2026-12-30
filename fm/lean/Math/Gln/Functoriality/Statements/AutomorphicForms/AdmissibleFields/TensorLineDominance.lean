import Gln.Functoriality.Statements.Statements.AdmissibleFields.TensorDominance
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.TwistDominance
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace AdmissibleField.TensorTrivialTwistPlace
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData CMBaseChange
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open AdmissibleField.UnramifiedLineDominance (unramifiedSegments RamifiedProductsRamified)
section
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ}
theorem mu_triv [Fact CharCusp] (I : AutomorphicTensorProduct.In) (hH : SolubleTowers.FiniteOrderCharactersWithComponents) (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) {X Z : Isob k}
    {A : Cusp k (Fin (2 * n + 1)) → Isob k} (hZ : AutomorphicTensorProduct.Unit Z) (hX0 : X ≠ 0) (hF : IsWeakTensorFamily T l Z A) {v : AutomorphicTensorProduct.Pl k} (hv : v ∉ T.S) :
    ∃ μ, Fin0 μ ∧ IsStableForAllTwists T l X A μ ∧ lch μ v = 1 := by
  have hN : ∀ w : AutomorphicTensorProduct.Pl k, ∃ N, w ∈ T.S → ∀ ξ : Chr (ptV k w), Continuous ξ → Even (WeilDeligneTheory.cond (ptV k w) ξ) → N ≤ WeilDeligneTheory.cond (ptV k w) ξ →
      ∀ τ, Tw T l τ →
      MeromorphicEq (multisetGammaFactor ((isobaricSupport X w).map (tw ξ)) (isobaricSupport (A τ) w) (ψv w)) (multisetGammaFactor ((S0 X w).map (tw ξ)) (isobaricSupport (A τ) w) (ψv w)) ∧
        ∀ s, FF ((isobaricSupport X w).map (tw ξ)) (isobaricSupport (A τ) w) s = 0 := fun w => by
    by_cases hw : w ∈ T.S
    · obtain ⟨N, h⟩ := local_gamma_stable_under_twist I T l hZ hX0 hF hw
      exact ⟨N, fun _ => h⟩
    · exact ⟨0, fun a => absurd a hw⟩
  choose N hN using hN
  choose ξ c f e g using fun w : AutomorphicTensorProduct.Pl k => ex_even (ptV k w) (N w)
  obtain ⟨μ, hμ, -, h⟩ := hH k (insert v T.S) (Function.update ξ v 1) (fun w m => by
    by_cases e' : w = v
    · subst e'
      rw [Function.update_self]
      exact ⟨continuous_const, isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, MonoidHom.ext fun a => by simp⟩⟩
    · rw [Function.update_of_ne e']
      obtain ⟨n', n0, hn⟩ := f w
      exact ⟨c w, isOfFinOrder_iff_pow_eq_one.2 ⟨n', n0, MonoidHom.ext fun a => by simpa using hn a⟩⟩)
  refine ⟨μ, hμ, fun w hw τ hτ => ?_, by rw [h v (Finset.mem_insert_self _ _), Function.update_self]⟩
  have ne : w ≠ v := fun e' => hv (e' ▸ hw)
  rw [h w (Finset.mem_insert_of_mem hw), Function.update_of_ne ne]
  exact hN w hw (ξ w) (c w) (e w) (g w) τ hτ
end
section
variable {k : Fld} [NumberField k]
theorem localCharacter_inv_eq_one {μ : Hecke k} {v : AutomorphicTensorProduct.Pl k} (h : lch μ v = 1) : lch (μ.pow (-1)) v = 1 := by
  rw [(localCharacter_zpow μ (-1) v).trans (zpow_neg_one (lch μ v)), h]
  exact MonoidHom.ext fun a => by simp
theorem seg_triv (I : AutomorphicTensorProduct.In) {μ : Hecke k} {v : AutomorphicTensorProduct.Pl k} (h : lch μ v = 1) (A : Isob k) : isobaricSegments (twI μ A) v = isobaricSegments A v := by
  rw [isobaricSegments_twist I, h]
  conv_rhs => rw [← Multiset.map_id (isobaricSegments A v)]
  exact Multiset.map_congr rfl fun p _ => Prod.ext (tw_one _) rfl
theorem sup_triv (I : AutomorphicTensorProduct.In) {μ : Hecke k} {v : AutomorphicTensorProduct.Pl k} (h : lch μ v = 1) (A : Isob k) : isobaricSupport (twI μ A) v = isobaricSupport A v := by
  rw [support_eq_isobaricSegments_bind I, support_eq_isobaricSegments_bind I, seg_triv I h]
theorem tens_unr (I : AutomorphicTensorProduct.In) (hb : CMBaseChange.Comb) {X Z B' : Isob k} {μ : Hecke k} {v : AutomorphicTensorProduct.Pl k} (h1 : lch μ v = 1)
    {D : Multiset (Cl (ptV k v))} (hD : D = TwistedClebschGordanDatum X Z μ v) (hs : PS (isobaricSupport X v)) (hz : PS (isobaricSupport Z v)) (eB : isobaricSupport B' v = D.bind supp)
    (hm : PS (D.bind supp) → RamifiedProductsRamified (D.bind supp) → CyclicBaseChange.CentresDominated (unramifiedSegments (D.bind sg)) (unramifiedSegments (isobaricSegments B' v)))
    (hi : RamifiedProductsRamified (isobaricSupport (twI (μ.pow (-1)) B') v)) :
    CyclicBaseChange.CentresDominated (unramifiedSegments (cgM (isobaricSegments X v) (isobaricSegments Z v))) (unramifiedSegments (isobaricSegments (twI (μ.pow (-1)) B') v)) := by
  have cC := cuspidalMultisegment_cgM (cuspidalMultisegment_isobaricSegments I X v) (cuspidalMultisegment_isobaricSegments I Z v)
  have eD : D = (cgM (isobaricSegments X v) (isobaricSegments Z v)).map qs := by rw [hD, TwistedClebschGordanDatum, seg_triv I h1]
  have eS : D.bind supp = (isobaricSupport X v).bind fun c => (isobaricSupport Z v).map (tw (cc c)) := by
    rw [eD, cg_supp I hb hs, tenL_bind_supp I]
  have pD : PS (D.bind supp) := fun a m => by
    rw [eS] at m
    obtain ⟨c, hc, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 m
    rw [rank_class_twist (cc_cont (by rw [hs c hc]; exact one_pos))]
    exact hz e he
  rw [sup_triv I (localCharacter_inv_eq_one h1), eB] at hi
  have := hm pD hi
  rwa [eD, CyclicBaseChange.UnitaryTwistDominance.bind_segments_map_eq_self cC, ← seg_triv I (localCharacter_inv_eq_one h1) B'] at this
end
def TensorUnramifiedLineDominance : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (n : ℕ) (T : Types k (2 * n + 1)), IsUnramifiedCMField k →
  (2 * n + 1).Prime → ∃ κ0 : ℕ, ∀ l : ArithProgressionWeights k, (∀ φ, κ0 ≤ l.st φ) → ∀ (X Z : Isob k) A, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → X ≠ 0 → Z ≠ 0 →
  rank X * rank Z ≤ n → (∀ v ∉ T.S, PS (isobaricSupport X v)) → CMBaseChange.IsTypeTensorFamily T l Z A → ArchimedeanGammaIndependent T l X Z A → ∀ v ∉ T.S, PS (isobaricSupport Z v) →
  ∃ B, CMBaseChange.IsClebschGordanTensor T.S X Z B ∧ (RamifiedProductsRamified (isobaricSupport B v) → CyclicBaseChange.CentresDominated (unramifiedSegments (cgM (isobaricSegments X v) (isobaricSegments Z v))) (unramifiedSegments (isobaricSegments B v)))
theorem tensL (I : AutomorphicTensorProduct.In) (hH : SolubleTowers.FiniteOrderCharactersWithComponents) (hb : CMBaseChange.Comb) (he : CMBaseChange.SmallTensorExactness) (hL : CMBaseChange.LocLp) (h : AdmissibleField.In.ConvL) : TensorUnramifiedLineDominance := by
  intro k _ _ n T hk hp
  have hκ : ∀ N' : ℕ, ∃ κ : ℕ, 1 ≤ N' → N' ≤ n → ∀ l : ArithProgressionWeights k, (∀ f, κ ≤ l.st f) → ∀ φ : CD T.S N',
      φ.Bd (n + 1) → IsNiceConverseDatum T l φ 2 → ∃ A : Isob k, rank A = N' ∧ φ.Concl A ∧ ∀ v ∉ T.S, PS ((φ.D v).bind supp) →
        RamifiedProductsRamified ((φ.D v).bind supp) → CyclicBaseChange.CentresDominated (unramifiedSegments ((φ.D v).bind sg)) (unramifiedSegments (isobaricSegments A v)) := fun N' => by
    by_cases h' : 1 ≤ N' ∧ N' ≤ n
    · obtain ⟨κ, hκ⟩ := h k n N' T (n + 1) 2 hk h'.1 h'.2 hp; exact ⟨κ, fun _ _ => hκ⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h'⟩
  choose κ hκ using hκ
  refine ⟨(Finset.range (n + 1)).sup κ, fun l hl X Z A hX hZ hX0 hZ0 hr hsX hFam hArch v hv hsZ => ?_⟩
  have h1 : 1 ≤ rank X * rank Z := Nat.mul_le_mul (rank_ge_one hX0) (rank_ge_one hZ0)
  have hW : IsWeakTensorFamily T l Z A := fun τ hτ => let ⟨a, b, c, _⟩ := hFam τ hτ; ⟨a, b, c⟩
  have hEx : ∀ τ, Tw T l τ → ∀ v ∉ T.S, Exact2 (A τ) Z {cfT τ} v := fun τ hτ v hv =>
    let ⟨a, _, c, d⟩ := hFam τ hτ
    he k _ _ _ v a hZ (Ar.unit_one' hτ.choose_spec.1) c (d v hv)
  obtain ⟨μ, hμ, hst, h1μ⟩ := mu_triv I hH T l hZ hX0 hW hv
  obtain ⟨φ, hφ⟩ := exists_twistedClebschGordanDatum I hb hμ hX hZ hsX
  obtain ⟨B', hr', hc', hm⟩ := hκ _ h1 hr l
    (fun f => (Finset.le_sup (f := κ) (Finset.mem_range.2 (by omega))).trans (hl f)) φ
    (dat_bd2 I hb hμ hX hZ hX0 hZ0 hsX hr φ hφ) (twistedClebschGordanDatum_nice I hb hL T l hX hZ hX0 hr hsX hW hEx hArch hμ hst φ hφ)
  exact ⟨_, isClebschGordanTensor_of_datum I hb hμ hX hZ hsX φ hφ hc' hr',
    tens_unr I hb h1μ (congrFun hφ v) (hsX v hv) hsZ (hc' v hv).1 (hm v hv)⟩
end AdmissibleField.TensorTrivialTwistPlace
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace AdmissibleField
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData CMBaseChange
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open AdmissibleField.UnramifiedLineDominance (unramifiedSegments RamifiedProductsRamified)
namespace TensorTrivialTwistPlace
open CyclicBaseChange
theorem tensor_lines_of_twisted_tensor (C : AutomorphicTensorProduct.Core) (w2 : CMBaseChange.W2I) (tn : TensorUnramifiedLineDominance) : AdmissibleField.In.TensorDominanceUnramifiedLines := fun k _ _ B π₁ π₂ D v u₁ u₂ wt ⟨s, p, p'⟩ hI => by
  have I := C.gl
  let bad : Finset (AutomorphicTensorProduct.Pl k) := {v, cv v}
  have cb : CSt bad := fun w m => by
    simp only [bad, Finset.mem_insert, Finset.mem_singleton] at m ⊢
    rcases m with rfl | rfl
    · exact .inr rfl
    · exact .inl (conjPlace_conjPlace₂ _)
  obtain ⟨u, su, hu⟩ := (split_infinite k).exists_notMem_finset bad
  obtain ⟨U, c1, c2, c3, c4, c5⟩ := exists_split_finset_spherical_outside I {π₁, π₂} cb su hu s
  obtain ⟨n, a1, a2, a3, w2⟩ := w2 (π₁.rk * π₂.rk) π₂.rk
  obtain ⟨T, t1, t2, t3, t4, w2⟩ := w2 k U bad u B c1 c2 c3 c4 cb
  have out : ∀ w ∉ T.S, w ∉ bad → SphI {π₁, π₂} w := fun w h b => c5 w (fun m => h (t1 m)) b
  have ps : ∀ w ∉ T.S, PS (isobaricSupport {π₁, π₂} w) := fun w h => by
    by_cases b : w ∈ bad
    · simp only [bad, Finset.mem_insert, Finset.mem_singleton] at b
      rcases b with rfl | rfl
      exacts [p, p']
    · exact principalSeries_of_spherical I (out w h b)
  have l₁ : ({π₁} : Isob k) ≤ {π₁, π₂} := Multiset.singleton_le.2 (by simp)
  have l₂ : ({π₂} : Isob k) ≤ {π₁, π₂} := Multiset.singleton_le.2 (by simp)
  obtain ⟨u', su', nu'⟩ := (split_infinite k).exists_notMem_finset (T.S ∪ bad)
  have nS : u' ∉ T.S := fun m => nu' (Finset.mem_union_left _ m)
  have nb : u' ∉ bad := fun m => nu' (Finset.mem_union_right _ m)
  obtain ⟨b, b1, b2, b3⟩ := types k u' (2 * n + 1) (Nat.succ_pos _)
  let T' := T.add {u'} (Function.update (fun _ => ch 1) u' b) (fun w h => by
      rw [Finset.mem_singleton] at h ⊢; exact h ▸ su') (fun w h => Finset.mem_singleton.1 h ▸ nS) fun w h => by
    obtain rfl := Finset.mem_singleton.1 h; rw [Function.update_self]; exact ⟨b1, b2⟩
  have sub : T.S ⊆ T'.S := fun v h => Types.mem_S.2 ((Types.mem_S.1 h).imp (Finset.mem_union_left _) (Finset.mem_union_left _))
  have nT : ∀ w ∈ bad, w ∉ T'.S := fun w m h => by
    have e : ∀ y ∈ bad, y ∉ T'.S1 := fun y my hy => (Finset.mem_union.1 hy).elim
      (fun h => Finset.disjoint_left.1 t4 (Types.mem_S.2 (.inl h)) my) fun h => nb (Finset.mem_singleton.1 h ▸ my)
    exact (Types.mem_S.1 h).elim (e w m) (e _ (cb w m))
  obtain ⟨κ, tn⟩ := tn k n T' B.1 a3
  obtain ⟨l, hl, w2⟩ := w2 κ
  have p₁ := unit_one.2 u₁
  have p₂ := unit_one.2 u₂
  have key : ∃ B', IsClebschGordanTensor T'.S {π₁} {π₂} B' ∧ (RamifiedProductsRamified (isobaricSupport B' v) → CyclicBaseChange.CentresDominated (unramifiedSegments (cgM (isobaricSegments {π₁} v) (isobaricSegments {π₂} v))) (unramifiedSegments (isobaricSegments B' v))) := by
    refine CyclicBaseChange.UnitaryTwistDominance.step I sub p₁ p₂ _ (fun A c d => tn l (fun φ => (hl φ).2) {π₁} {π₂} A p₁ p₂ (by simp) (by simp)
      (by rw [AutomorphicTensorProduct.rank_one, AutomorphicTensorProduct.rank_one]; exact a1) (fun w h => principalSeries_support_mono l₁ (ps w fun m => h (sub m))) c d v (nT v (by simp [bad])) (principalSeries_support_mono l₂ (ps v fun m => nT v (by simp [bad]) (sub m)))) fun τ t' => ?_
    obtain ⟨y, t⟩ := Types.add_tw t'
    obtain ⟨A, hA⟩ := w2 {π₂} p₂ (by simp) (by rw [AutomorphicTensorProduct.rank_one]) (fun w h => principalSeries_support_mono l₂ (ps w h)) τ ⟨y, t⟩
    obtain ⟨y', t''⟩ := t'
    have e : localComponentClass τ u' = tw (nu _ (y' u')) b := by
      have := t''.2.2.2 u' (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      simpa only [T', Types.add, Finset.mem_singleton, if_true, Function.update_self] using this
    have cu : Cu (localComponentClass τ u') := e ▸ b1.tw (nu_cont _)
    have s2 : (π₂.f.loc u').Sph := (out u' nS nb) π₂ (by simp)
    obtain ⟨σ, uσ, rfl⟩ := tensorCuspidalOfNoSelfTwist_of_core C k u u' _ _ π₂ (cfT τ) A _ B a3 (by omega) su t3 u₂ t.1 (t.2.2.2 u t2) s2 cu
      (fun z h => b3 z (tw_inj (nu _ (y' u')) (by rw [tw_comm]; exact e ▸ h))) (by
        have s0 : isobaricSegments {cfT τ} u' = {(localComponentClass τ u', 0)} := by rw [isobaricSegments_singleton]; exact sg_eq_of_isUnlinkedSegmentProduct₂ (isUnlinkedSegmentProduct_singleton_of_cu cu)
        rw [(hA.2.2 u' nS).1, s0, support_eq_isobaricSegments_bind I, isobaricSegments_singleton]
        exact clebschGordan_singleton_bind_string (segment_length_zero_of_spherical I s2)) hA.2.1
    exact ⟨σ, uσ, hA⟩
  obtain ⟨B', hB, hm⟩ := key
  obtain rfl : B' = D := strongMultiplicityOneNonunitary_holds I k _ _ ((hB.2.1.and wt).mono fun v h => h.1.trans h.2.symm)
  exact hm hI

end TensorTrivialTwistPlace
theorem tensor_line_dominance_of_converse (H : Prerequisites₂) (h : AdmissibleField.In.ConvL) : AdmissibleField.In.TensorDominanceUnramifiedLines :=
  TensorTrivialTwistPlace.tensor_lines_of_twisted_tensor H.O.core H.w2 (TensorTrivialTwistPlace.tensL H.I H.xH CMBaseChange.comb (CMBaseChange.ex2 H.I) (CMBaseChange.local_LFactor_poles H.I) h)
end AdmissibleField
end
end
