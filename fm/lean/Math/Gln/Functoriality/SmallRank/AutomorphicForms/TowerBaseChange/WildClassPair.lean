import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem small_fin (k : Fld) [NumberField k] (M : ℕ) : {v : Pl k | Small M v}.Finite := by
  refine ((Set.finite_le_nat M).biUnion (t := fun p => {v : Pl k | p ≠ 0 ∧ (p : 𝓞 k) ∈ v.asIdeal}) fun p _ => ?_).subset
    fun v ⟨p, a, b, c⟩ => Set.mem_biUnion b ⟨a.ne_zero, c⟩
  by_cases h : p = 0
  · simp [h]
  · refine (Ideal.finite_factors (I := Ideal.span {(p : 𝓞 k)}) (by simpa using h)).subset fun v m => ?_
    exact Ideal.dvd_span_singleton.2 m.2
theorem wildClassAuxiliaryPair_holds (I : In) (gu : SupercuspidalGlobalisation₂) (te : TypeEx) (w2 : W2) (tn : Tens) (ct : TensorCuspidalityTwoPrimes) (b7u : B7u) (eo : ExactOf) (st : TensorSameArchimedeanComponents)
    (aa : ArchimedeanCuspidalFamily) : WildClassAuxiliaryPair := fun c₀ => by
  obtain ⟨m, m1, m2, m3⟩ := ex_prime c₀
  obtain ⟨n, M, a1, a2, a3, w2⟩ := w2 ((2 * m + 1) * (2 * m + 1) + m + 1) (2 * m + 1)
  refine ⟨M, 2 * m + 1, fun k _ _ B sm w a sw ca da => ?_⟩
  obtain ⟨u, su, uw⟩ := (split_infinite k).exists_notMem_finset (hull {w})
  obtain ⟨b, hb, -⟩ := te k B.1 u _ m3 su
  obtain ⟨Q, tQ, ⟨z₁, eu⟩, sQ', z, R, e, pR⟩ := gu k (2 * m + 1) u w b a (fun h => uw (h ▸ mem_hull.2 (.inl (by simp))))
    hb.1 hb.2.1 ca (by omega)
  have sQ : ∀ v, Split v ∨ (Q.loc v).Sph := fun v => by
    by_cases a : v = u
    · exact .inl (a ▸ su)
    by_cases b : v = w
    · exact .inl (b ▸ sw)
    exact .inr (sQ' v a b)
  let q : CF k := cfT Q
  have uq : Unit {q} := unit_one.2 tQ
  have fin : {v | ¬ SphI {q} v ∨ Small M v}.Finite := Set.Finite.union (sph_ev I {q}) (small_fin k M)
  have mem : ∀ v, v ∈ insert u fin.toFinset ↔ v = u ∨ ¬ SphI {q} v ∨ Small M v := fun v => by simp
  obtain ⟨T, t1, t2, t3, -, w2⟩ := w2 k (hull (insert u fin.toFinset)) ∅ u B (split_hull fun v h => by
      rcases (mem v).1 h with rfl | h | h
      exacts [su, (sQ v).resolve_right fun s => h (isobaric_spherical_singleton_iff.2 s), sm v h])
    (cst_hull _) (mem_hull.2 (.inl ((mem u).2 (.inl rfl)))) (by simp) (by simp [CSt])
    (.inr fun v h => mem_hull.2 (.inl ((mem v).2 (.inr (.inr h)))))
  have out : ∀ v ∉ T.S, SphI {q} v := fun v h => by
    by_contra m; exact h (t1 (mem_hull.2 (.inl ((mem v).2 (.inr (.inl m))))))
  obtain ⟨κ, tn⟩ := tn k n T B.1 a3
  obtain ⟨l, hl, w2⟩ := w2 κ
  replace w2 := w2 {q} uq (by simp) (by rw [rank_one]) out
  have ud : Unit (dualI {q}) := by
    simp only [dualI, Multiset.map_singleton]
    exact unit_one.2 ((cusps k _ Q).2.2.2.2.2.1 tQ)
  have sd : ∀ v ∉ T.S, SphI (dualI {q}) v := fun v h => by
    simp only [dualI, Multiset.map_singleton]
    exact isobaric_spherical_singleton_iff.2 (sat_dual I.glob I.exp q.2 tQ (isobaric_spherical_singleton_iff.1 (out v h))).1
  have hn : rank (dualI {q}) * rank {q} ≤ n := by
    simp only [dualI, Multiset.map_singleton, rank_one]
    show (2 * m + 1) * (2 * m + 1) ≤ n; omega
  have fin2 : ∀ Y, IsConverseTensorProduct T.S (dualI {q}) {q} Y → ∃ (Q : CF k) (Y : Isob k) (z : ℂ) (R : _), Q.rk = 2 * m + 1 ∧
      Q.f.Unitary ∧ Unit Y ∧ IsWeakTensorProduct₂ (dualI {Q}) {Q} Y ∧ supp (localComponentClass Q.f w) = tw (nu _ z) a ::ₘ R ∧ PS R := fun Y hY =>
    ⟨q, Y, z, R, rfl, tQ, b7u k B.1 u _ b Y q _ m3 hb tQ eu hY.2.1, hY.2.1, e, pR⟩
  have hk : ∀ φ, κ ≤ l.st φ := fun φ => (hl φ).2
  by_cases ex : ∃ τ, Tw T l τ
  swap
  · exact (tn l hk _ {q} (fun _ => 0) ud uq (by simp [dualI]) (by simp) hn sd (fun τ t => (ex ⟨_, t⟩).elim)
      fun _ _ => ⟨0, fun τ t => (ex ⟨_, t⟩).elim⟩).elim fin2
  have hr : 0 < (2 * m + 1) * (2 * n + 1) := by positivity
  have e1 : ∀ τ, Tw T l τ → ∃ σ : Cusp k (Fin ((2 * m + 1) * (2 * n + 1))), σ.Unitary ∧ IsConverseTensorProduct T.S {q} {cfT τ} {cf σ hr} := by
    rintro τ ⟨y, t⟩
    obtain ⟨A, hA⟩ := w2 τ ⟨y, t⟩
    obtain ⟨σ, uσ, rfl⟩ := ct k B.1 u _ _ b _ A q (cfT τ) _ _ m3 a3 (by omega) hb t3 tQ t.1 eu (t.2.2.2 u t2) hA.2.1
    obtain ⟨σ', rfl⟩ := exists_cusp_cast_cf_eq σ hr (by simpa [rank_one] using hA.1)
    exact ⟨σ', uσ, hA⟩
  have e2 : ∀ τ, ∃ σ : Cusp k (Fin ((2 * m + 1) * (2 * n + 1))), Tw T l τ → σ.Unitary ∧ IsConverseTensorProduct T.S {q} {cfT τ} {cf σ hr} := fun τ => by
    by_cases t : Tw T l τ
    · exact (e1 τ t).imp fun _ h _ => h
    · exact (e1 _ ex.choose_spec).imp fun _ _ h => (t h).elim
  choose σ hσ using e2
  refine (tn l hk _ {q} (fun τ => {cf (σ τ) hr}) ud uq (by simp [dualI]) (by simp) hn sd
    (fun τ t => ⟨unit_one.2 (hσ τ t).1, by simp [rank_one]; rfl, (hσ τ t).2.2.1, fun v hv =>
      eo k T.S _ _ _ uq (unit_one.2 (hσ τ t).1) t.unit (hσ τ t).2 v hv (out v hv)⟩)
    (aa k n _ hr T l _ _ σ ud uq fun τ t => ⟨(hσ τ t).1, fun τ' t' => ?_⟩)).elim fin2
  obtain ⟨y, ty⟩ := t
  obtain ⟨y', ty'⟩ := t'
  exact st k _ _ (Nat.succ_pos _) hr {q} τ τ' _ _ uq ty.1 ty'.1 (hσ τ ⟨y, ty⟩).1 (hσ τ' ⟨y', ty'⟩).1
    (I.twC k _ T l τ y τ' y' ty ty').1 (hσ τ ⟨y, ty⟩).2.2.1 (hσ τ' ⟨y', ty'⟩).2.2.1
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem step3 (I : In) (eo : ExactOf) (st : TensorSameArchimedeanComponents) (aa : ArchimedeanCuspidalFamily) {k : Fld} [NumberField k] [IsCMField k] {n : ℕ}
    {T : Types k (2 * n + 1)} {l : ArithProgressionWeights k} {S : Finset (Pl k)} (hS : S ⊆ T.S) {X : Isob k} {q : CF k} (uX : Unit X) (uq : Unit {q})
    (out : ∀ v ∉ S, SphI {q} v)
    (tn : ∀ A, IsExactTensorFamily T l {q} A → ArchimedeanGammaIndependent T l X {q} A → ∃ B, IsConverseTensorProduct T.S X {q} B)
    (h : ∀ τ, Tw T l τ → ∃ σ : CF k, σ.f.Unitary ∧ IsConverseTensorProduct S {q} {cfT τ} {σ}) : ∃ B, IsConverseTensorProduct T.S X {q} B := by
  by_cases ex : ∃ τ, Tw T l τ
  swap
  · exact tn (fun _ => 0) (fun τ t => (ex ⟨_, t⟩).elim) fun _ _ => ⟨0, fun τ t => (ex ⟨_, t⟩).elim⟩
  have hr : 0 < q.rk * (2 * n + 1) := Nat.mul_pos q.2 (Nat.succ_pos _)
  have e1 : ∀ τ, Tw T l τ → ∃ σ : Cusp k (Fin (q.rk * (2 * n + 1))), σ.Unitary ∧ IsConverseTensorProduct S {q} {cfT τ} {cf σ hr} := fun τ t => by
    obtain ⟨σ, uσ, hA⟩ := h τ t
    obtain ⟨σ', rfl⟩ := exists_cusp_cast_cf_eq σ hr (by simpa [rank_one] using hA.1)
    exact ⟨σ', uσ, hA⟩
  have e2 : ∀ τ, ∃ σ : Cusp k (Fin (q.rk * (2 * n + 1))), Tw T l τ → σ.Unitary ∧ IsConverseTensorProduct S {q} {cfT τ} {cf σ hr} := fun τ => by
    by_cases t : Tw T l τ
    · exact (e1 τ t).imp fun _ h _ => h
    · exact (e1 _ ex.choose_spec).imp fun _ _ h => (t h).elim
  choose σ hσ using e2
  refine tn (fun τ => {cf (σ τ) hr}) (fun τ t => ⟨unit_one.2 (hσ τ t).1, by simp [rank_one], (hσ τ t).2.2.1, fun v hv =>
      eo k S _ _ _ uq (unit_one.2 (hσ τ t).1) t.unit (hσ τ t).2 v (fun m => hv (hS m)) (out v fun m => hv (hS m))⟩)
    (aa k n _ hr T l _ _ σ uX uq fun τ t => ⟨(hσ τ t).1, fun τ' t' => ?_⟩)
  obtain ⟨y, ty⟩ := t
  obtain ⟨y', ty'⟩ := t'
  exact st k _ _ (Nat.succ_pos _) hr {q} τ τ' _ _ uq ty.1 ty'.1 (hσ τ ⟨y, ty⟩).1 (hσ τ' ⟨y', ty'⟩).1
    (I.twC k _ T l τ y τ' y' ty ty').1 (hσ τ ⟨y, ty⟩).2.2.1 (hσ τ' ⟨y', ty'⟩).2.2.1
theorem ex_U (I : In) {k : Fld} [NumberField k] [IsCMField k] (X Z : Isob k) {u : Pl k} (su : Split u)
    (s : ∀ v, Split v ∨ (SphI X v ∧ SphI Z v)) :
    ∃ U : Finset (Pl k), (∀ v ∈ U, Split v) ∧ CSt U ∧ u ∈ U ∧ ∀ v ∉ U, SphI X v ∧ SphI Z v := by
  have fin : {v | ¬ (SphI X v ∧ SphI Z v)}.Finite := (sph_ev I X).and (sph_ev I Z)
  have mem : ∀ v, v ∈ insert u fin.toFinset ↔ v = u ∨ ¬ (SphI X v ∧ SphI Z v) := fun v => by simp
  refine ⟨hull (insert u fin.toFinset), split_hull fun v m => ?_, cst_hull _, mem_hull.2 (.inl ((mem u).2 (.inl rfl))), fun v h => ?_⟩
  · rcases (mem v).1 m with rfl | m
    exacts [su, (s v).resolve_right m]
  · by_contra m; exact h (mem_hull.2 (.inl ((mem v).2 (.inr m))))
theorem tensorPrimeRankInducedType_of_hilbertNinety (I : In) (w2 : W2) (hf : HilbertNinetyBaseFields) (tn : Tens) (ct : TensorCuspidalityTwoPrimes) (eo : ExactOf) (st : TensorSameArchimedeanComponents) (aa : ArchimedeanCuspidalFamily) : TensorPrimeRankInducedType :=
  fun k _ _ u N a X Q z B p su ai uX uQ eu s => by
  by_cases nX : X = 0
  · exact ⟨0, .of_forall fun v => by simp [nX, satI, tens]⟩
  have uq : Unit {Q} := unit_one.2 uQ
  obtain ⟨n, M, a1, a2, a3, w2⟩ := w2 (rank X * Q.rk + N) Q.rk
  obtain ⟨U, u1, u2, u3, u4⟩ := ex_U I X {Q} su fun v => (s v).imp_right fun h => ⟨h.1, isobaric_spherical_singleton_iff.2 h.2⟩
  obtain ⟨T, t1, t2, t3, -, w2⟩ := w2 k U ∅ u B u1 u2 u3 (by simp) (by simp [CSt]) (.inl (hf k B))
  have out : ∀ v ∉ T.S, SphI X v ∧ SphI {Q} v := fun v h => u4 v fun m => h (t1 m)
  obtain ⟨κ, tn⟩ := tn k n T B.1 a3
  obtain ⟨l, hl, w2⟩ := w2 κ
  refine (step3 I eo st aa le_rfl uX uq (fun v h => (out v h).2) (fun A => tn l (fun φ => (hl φ).2) X {Q} A uX uq nX (by simp)
    (by rw [rank_one]; omega) fun v h => (out v h).1) fun τ ⟨y, t⟩ => ?_).imp fun _ h => h.2.1
  obtain ⟨A, hA⟩ := w2 {Q} uq (by simp) (by rw [rank_one]) (fun v h => (out v h).2) τ ⟨y, t⟩
  obtain ⟨σ, uσ, rfl⟩ := ct k B.1 u _ _ a _ A Q (cfT τ) _ _ p a3 (by omega) ai t3 uQ t.1 eu (t.2.2.2 u t2) hA.2.1
  exact ⟨σ, uσ, hA⟩
theorem mem_sup' (I : In) {k : Fld} [NumberField k] {A : Isob k} {v a} (m : a ∈ isobaricSupport A v) : 0 < dm a := by
  obtain ⟨π, -, m2⟩ := Multiset.mem_bind.1 m
  exact (allCuspidal_support ((I.glob k _ π.f v π.2).2.2.2.1.symm ▸ π.2) a m2).pos
theorem exists_weak_tensor_of_split_or_spherical (I : In) (w2 : W2) (hf : HilbertNinetyBaseFields) (tn : Tens) (ts : ExistsCuspidalNoSelfTwist) (cq : TensorCuspidalOfNoSelfTwist) (eo : ExactOf) (st : TensorSameArchimedeanComponents) (aa : ArchimedeanCuspidalFamily)
    (k : Fld) [NumberField k] [IsCMField k] (π₁ π₂ : CF k) (B : Base k) (u₁ : π₁.f.Unitary) (u₂ : π₂.f.Unitary)
    (s : ∀ v, Split v ∨ ((π₁.f.loc v).Sph ∧ (π₂.f.loc v).Sph)) : ∃ C, rank C = π₁.rk * π₂.rk ∧ IsWeakTensorProduct₂ {π₁} {π₂} C := by
  obtain ⟨u, su⟩ := (split_infinite k).nonempty
  obtain ⟨n, M, a1, a2, a3, w2⟩ := w2 (π₁.rk * π₂.rk) π₂.rk
  obtain ⟨U, u1, u2, u3, u4⟩ := ex_U I {π₁} {π₂} su fun v => (s v).imp_right fun h => ⟨isobaric_spherical_singleton_iff.2 h.1, isobaric_spherical_singleton_iff.2 h.2⟩
  obtain ⟨T, t1, t2, t3, -, w2⟩ := w2 k U ∅ u B u1 u2 u3 (by simp) (by simp [CSt]) (.inl (hf k B))
  have out : ∀ v ∉ T.S, SphI {π₁} v ∧ SphI {π₂} v := fun v h => u4 v fun m => h (t1 m)
  obtain ⟨u', su', nu'⟩ := (split_infinite k).exists_notMem_finset T.S
  obtain ⟨b, b1, b2, b3⟩ := ts k u' (2 * n + 1) (Nat.succ_pos _)
  let T' := T.add {u'} (Function.update (fun _ => ch 1) u' b) (fun w h => by
      rw [Finset.mem_singleton] at h ⊢; exact h ▸ su') (fun w h => Finset.mem_singleton.1 h ▸ nu') fun w h => by
    obtain rfl := Finset.mem_singleton.1 h; rw [Function.update_self]; exact ⟨b1, b2⟩
  have sub : T.S ⊆ T'.S := fun v h => Types.mem_S.2 ((Types.mem_S.1 h).imp (Finset.mem_union_left _) (Finset.mem_union_left _))
  obtain ⟨κ, tn⟩ := tn k n T' B.1 a3
  obtain ⟨l, hl, w2⟩ := w2 κ
  have p₁ := unit_one.2 u₁
  have p₂ := unit_one.2 u₂
  refine (step3 I eo st aa sub p₁ p₂ (fun v h => (out v h).2) (fun A => tn l (fun φ => (hl φ).2) {π₁} {π₂} A p₁ p₂ (by simp)
    (by simp) (by rw [rank_one, rank_one]; exact a1) fun v h => (out v fun m => h (sub m)).1) fun τ t' => ?_).imp
    fun _ h => ⟨h.1.trans (by rw [rank_one, rank_one]), h.2.1⟩
  obtain ⟨y, t⟩ := Types.add_tw t'
  obtain ⟨A, hA⟩ := w2 {π₂} p₂ (by simp) (by rw [rank_one]) (fun v h => (out v h).2) τ ⟨y, t⟩
  obtain ⟨y', t''⟩ := t'
  have e : localComponentClass τ u' = tw (nu _ (y' u')) b := by
    have := t''.2.2.2 u' (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    simpa only [T', Types.add, Finset.mem_singleton, if_true, Function.update_self] using this
  have cu : Cu (localComponentClass τ u') := e ▸ b1.tw (nu_cont _)
  obtain ⟨σ, uσ, rfl⟩ := cq k u u' _ _ π₂ (cfT τ) A _ B a3 (by omega) su t3 u₂ t.1 (t.2.2.2 u t2) (isobaric_spherical_singleton_iff.1 (out u' nu').2) cu
    (fun z h => b3 z (tw_inj (nu _ (y' u')) (by rw [tw_comm]; exact e ▸ h))) (by
      rw [(hA.2.2 u' nu').1, localTensorMultiset, Multiset.bind_assoc, ← Multiset.bind_singleton]
      refine Multiset.bind_congr fun c m => ?_
      simp only [isobaricLocalClasses, Multiset.map_singleton, Multiset.singleton_bind]
      exact (cu.tw (cc_cont (mem_sup' I m))).supp) hA.2.1
  exact ⟨σ, uσ, hA⟩
end AutomorphicTensorProduct
end
end
