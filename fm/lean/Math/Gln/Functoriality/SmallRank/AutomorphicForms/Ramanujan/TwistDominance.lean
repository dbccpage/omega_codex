import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.SegmentLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.TwistingCharacter
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace UnitaryTwistDominance
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData CMBaseChange
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
section loc
variable {x : Pt} {M N : Multiset (Cl x × ℕ)} {χ χ' : Chr x}
theorem nx_tw_of_norm_eq_one {a : Cl x} (k : Continuous χ) (hu : ∀ u, ‖(χ u : ℂ)‖ = 1) (h : Cu a) : nx (tw χ a) = nx a := by
  refine AutomorphicTensorProduct.Ex.nx (by rw [rank_class_twist k]; exact h.pos) fun u => ?_
  have e := AutomorphicTensorProduct.hasCentralExponent_of_cuspidal h u
  rw [cc_tw k h.pos, rank_class_twist k]
  simpa [hu] using e
theorem hg_tw (k : Continuous χ) (hu : ∀ u, ‖(χ u : ℂ)‖ = 1) (c : CuspidalMultisegment M) (θ : ℝ) :
    hg θ (M.map fun p => (tw χ p.1, p.2)) = hg θ M := by
  rw [hg, hg, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun p m => ?_)
  simp only [Function.comp_apply]
  rw [rank_class_twist k, nx_tw_of_norm_eq_one k hu (c p m)]
theorem centresDominated_map_twist (k : Continuous χ) (hu : ∀ u, ‖(χ u : ℂ)‖ = 1) (k' : Continuous χ') (hu' : ∀ u, ‖(χ' u : ℂ)‖ = 1)
    (c : CuspidalMultisegment M) (c' : CuspidalMultisegment N) (h : CentresDominated (M.map fun p => (tw χ p.1, p.2)) N) : CentresDominated M (N.map fun p => (tw χ' p.1, p.2)) := fun θ => by
  rw [hg_tw k' hu' c', ← hg_tw k hu c]
  exact h θ
theorem bind_segments_map_eq_self (c : CuspidalMultisegment M) : (M.map qs).bind sg = M := by
  rw [Multiset.bind_map, Multiset.bind_congr fun r m => sg_eq_of_isUnlinkedSegmentProduct₂ (isUnlinkedSegmentProduct_qs_singleton (c r m)), Multiset.bind_singleton, Multiset.map_id']
end loc
variable {k : Fld} [NumberField k]
theorem maj_cgM_segI_twI_inv (I : In) {X Z B' : Isob k} {μ : Hecke k} {v : AutomorphicTensorProduct.Pl k} (hμ : Fin0 μ) (hs : PS (isobaricSupport X v))
    (h : CentresDominated ((TwistedClebschGordanDatum X Z μ v).bind sg) (isobaricSegments B' v)) :
    CentresDominated (cgM (isobaricSegments X v) (isobaricSegments Z v)) (isobaricSegments (twI (μ.pow (-1)) B') v) := by
  have kχ := TensorLocalData.continuous_localHeckeChar μ v
  have cC := cuspidalMultisegment_cgM (cuspidalMultisegment_isobaricSegments I X v) (cuspidalMultisegment_isobaricSegments I Z v)
  have cC' := cuspidalMultisegment_cgM (cuspidalMultisegment_isobaricSegments I (twI μ X) v) (cuspidalMultisegment_isobaricSegments I Z v)
  have eC : cgM (isobaricSegments (twI μ X) v) (isobaricSegments Z v) = (cgM (isobaricSegments X v) (isobaricSegments Z v)).map fun r => (tw (lch μ v) r.1, r.2) := by
    rw [isobaricSegments_twist I, cg_tw kχ (isobaricSegments_dim_eq_one I hs)]
  rw [TwistedClebschGordanDatum, bind_segments_map_eq_self cC', eC] at h
  rw [isobaricSegments_twist I]
  refine centresDominated_map_twist kχ (norm_localHeckeChar_eq_one hμ v) (TensorLocalData.continuous_localHeckeChar _ v) (fun u => ?_) cC (cuspidalMultisegment_isobaricSegments I B' v) h
  have el : lch (μ.pow (-1)) v = (lch μ v)⁻¹ := (localCharacter_zpow μ (-1) v).trans (zpow_neg_one (lch μ v))
  rw [el]
  simp [norm_localHeckeChar_eq_one hμ]
end UnitaryTwistDominance
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData CMBaseChange
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem tensorProductWithDominance_holds (I : AutomorphicTensorProduct.In) (hb : CMBaseChange.Comb) (he : CMBaseChange.SmallTensorExactness) (hL : CMBaseChange.LocLp) (h : ConvD) : TensorProductWithDominance := by
  intro k _ _ n T hk hp
  have hκ : ∀ N' : ℕ, ∃ κ : ℕ, 1 ≤ N' → N' ≤ n → ∀ l : ArithProgressionWeights k, (∀ f, κ ≤ l.st f) → ∀ φ : CD T.S N',
      φ.Bd (n + 1) → IsNiceConverseDatum T l φ 2 → ∃ A, rank A = N' ∧ φ.Concl A ∧ ∀ v ∉ T.S, CentresDominated ((φ.D v).bind sg) (isobaricSegments A v) := fun N' => by
    by_cases h' : 1 ≤ N' ∧ N' ≤ n
    · obtain ⟨κ, hκ⟩ := h k n N' T (n + 1) 2 hk h'.1 h'.2 hp; exact ⟨κ, fun _ _ => hκ⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h'⟩
  choose κ hκ using hκ
  refine ⟨(Finset.range (n + 1)).sup κ, fun l hl X Z A hX hZ hX0 hZ0 hr hsX hFam hArch => ?_⟩
  have h1 : 1 ≤ rank X * rank Z := Nat.mul_le_mul (rank_ge_one hX0) (rank_ge_one hZ0)
  have hW : IsWeakTensorFamily T l Z A := fun τ hτ => let ⟨a, b, c, _⟩ := hFam τ hτ; ⟨a, b, c⟩
  have hEx : ∀ τ, Tw T l τ → ∀ v ∉ T.S, Exact2 (A τ) Z {cfT τ} v := fun τ hτ v hv =>
    let ⟨a, _, c, d⟩ := hFam τ hτ
    he k _ _ _ v a hZ (Ar.unit_one' hτ.choose_spec.1) c (d v hv)
  obtain ⟨μ, hμ, hst⟩ := exists_isStableForAllTwists I T l hX hZ hX0 hr hW
  obtain ⟨φ, hφ⟩ := exists_twistedClebschGordanDatum I hb hμ hX hZ hsX
  obtain ⟨B', hr', hc', hm⟩ := hκ _ h1 hr l
    (fun f => (Finset.le_sup (f := κ) (Finset.mem_range.2 (by omega))).trans (hl f)) φ
    (dat_bd2 I hb hμ hX hZ hX0 hZ0 hsX hr φ hφ) (twistedClebschGordanDatum_nice I hb hL T l hX hZ hX0 hr hsX hW hEx hArch hμ hst φ hφ)
  refine ⟨_, isClebschGordanTensor_of_datum I hb hμ hX hZ hsX φ hφ hc' hr', fun v hv => UnitaryTwistDominance.maj_cgM_segI_twI_inv I hμ (hsX v hv) ?_⟩
  have := hm v hv
  rwa [hφ] at this
theorem UnitaryTwistDominance.step (I : In) {k : Fld} [NumberField k] [IsCMField k] {n : ℕ}
    {T : Types k (2 * n + 1)} {l : ArithProgressionWeights k} {S : Finset (AutomorphicTensorProduct.Pl k)} (hS : S ⊆ T.S) {X : Isob k} {q : CF k} (uX : AutomorphicTensorProduct.Unit X) (uq : AutomorphicTensorProduct.Unit {q})
    (P : Isob k → Prop) (tn : ∀ A, IsTypeTensorFamily T l {q} A → ArchimedeanGammaIndependent T l X {q} A → ∃ B, P B)
    (h : ∀ τ, Tw T l τ → ∃ σ : CF k, σ.f.Unitary ∧ IsClebschGordanTensor S {q} {cfT τ} {σ}) : ∃ B, P B := by
  by_cases ex : ∃ τ, Tw T l τ
  swap
  · exact tn (fun _ => 0) (fun τ t => (ex ⟨_, t⟩).elim) fun _ _ => ⟨0, fun τ t => (ex ⟨_, t⟩).elim⟩
  have hr : 0 < q.rk * (2 * n + 1) := Nat.mul_pos q.2 (Nat.succ_pos _)
  have e1 : ∀ τ, Tw T l τ → ∃ σ : Cusp k (Fin (q.rk * (2 * n + 1))), σ.Unitary ∧ IsClebschGordanTensor S {q} {cfT τ} {cf σ hr} := fun τ t => by
    obtain ⟨σ, uσ, hA⟩ := h τ t
    obtain ⟨σ', rfl⟩ := exists_cusp_cast_cf_eq σ hr (by simpa [AutomorphicTensorProduct.rank_one] using hA.1)
    exact ⟨σ', uσ, hA⟩
  have e2 : ∀ τ, ∃ σ : Cusp k (Fin (q.rk * (2 * n + 1))), Tw T l τ → σ.Unitary ∧ IsClebschGordanTensor S {q} {cfT τ} {cf σ hr} := fun τ => by
    by_cases t : Tw T l τ
    · exact (e1 τ t).imp fun _ h _ => h
    · exact (e1 _ ex.choose_spec).imp fun _ _ h => (t h).elim
  choose σ hσ using e2
  refine tn (fun τ => {cf (σ τ) hr}) (fun τ t => ⟨unit_one.2 (hσ τ t).1, by simp [AutomorphicTensorProduct.rank_one], (hσ τ t).2.2.1, fun v hv =>
      (((hσ τ t).2.2.2 v fun m => hv (hS m)).2 (unit_one.2 (hσ τ t).1)).2⟩)
    (archimedean_jpss_data_exists_arch_factor_unique I k n _ hr T l _ _ σ uX uq fun τ t => ⟨(hσ τ t).1, fun τ' t' => ?_⟩)
  obtain ⟨y, ty⟩ := t
  obtain ⟨y', ty'⟩ := t'
  exact sameType_of I k _ _ (Nat.succ_pos _) hr {q} τ τ' _ _ uq ty.1 ty'.1 (hσ τ ⟨y, ty⟩).1 (hσ τ' ⟨y', ty'⟩).1
    (I.twC k _ T l τ y τ' y' ty ty').1 (hσ τ ⟨y, ty⟩).2.2.1 (hσ τ' ⟨y', ty'⟩).2.2.1
theorem nonunitaryTensorDominance_of_tensorDominance (C : AutomorphicTensorProduct.Core) (w2 : CMBaseChange.W2I) (tn : TensorProductWithDominance) : NonunitaryTensorAtSplitPrincipalSeries := fun k _ _ B π₁ π₂ D v u₁ u₂ wt ⟨s, p, p'⟩ => by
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
  have key : ∃ B', IsClebschGordanTensor T'.S {π₁} {π₂} B' ∧ ∀ v ∉ T'.S, CentresDominated (cgM (isobaricSegments {π₁} v) (isobaricSegments {π₂} v)) (isobaricSegments B' v) := by
    refine UnitaryTwistDominance.step I sub p₁ p₂ _ (fun A => tn l (fun φ => (hl φ).2) {π₁} {π₂} A p₁ p₂ (by simp) (by simp)
      (by rw [AutomorphicTensorProduct.rank_one, AutomorphicTensorProduct.rank_one]; exact a1) fun w h => principalSeries_support_mono l₁ (ps w fun m => h (sub m))) fun τ t' => ?_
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
  exact hm v (nT v (by simp [bad]))
end CyclicBaseChange
end
end
