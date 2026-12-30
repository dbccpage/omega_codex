import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem ex_prime (n₀ : ℕ) : ∃ n, n₀ ≤ n ∧ 1 ≤ n ∧ (2 * n + 1).Prime := by
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (2 * n₀ + 3)
  obtain ⟨n, rfl⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨n, by omega, by omega, hp⟩
variable {k : Fld} [NumberField k]
theorem exists_cusp_cast_cf_eq (σ : CF k) {r : ℕ} (hr : 0 < r) (e : σ.rk = r) : ∃ σ' : Cusp k (Fin r), cf σ' hr = σ := by
  subst e; exact ⟨σ.f, rfl⟩
theorem rank_one (σ : CF k) : rank {σ} = σ.rk := by simp [rank]
theorem unit_one {σ : CF k} : Unit {σ} ↔ σ.f.Unitary := by simp [Unit]
theorem rank_pos {A : Isob k} (h : A ≠ 0) : 0 < rank A := by
  obtain ⟨π, m⟩ := Multiset.exists_mem_of_ne_zero h
  exact π.2.trans_le (Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ m))
variable [IsCMField k]
theorem half (U : Finset (Pl k)) (u : Pl k) (hs : ∀ v ∈ U, Split v) (hc : CSt U) (hu : u ∈ U) :
    ∃ U1 ⊆ U, u ∈ U1 ∧ (∀ w ∈ U1, cv w ∉ U1) ∧ ∀ v ∈ U, v ∈ U1 ∨ cv v ∈ U1 := by
  let r : Pl k → Pl k → Prop := WellOrderingRel
  refine ⟨U.filter fun w => w = u ∨ (cv w ≠ u ∧ r w (cv w)), Finset.filter_subset _ _, by simp [hu], ?_, ?_⟩
  · intro w h h'
    simp only [Finset.mem_filter, conjPlace_conjPlace₂] at h h'
    rcases h.2 with rfl | ⟨a, b⟩
    · rcases h'.2 with c | ⟨c, -⟩
      · exact hs _ hu c
      · exact c rfl
    · rcases h'.2 with c | ⟨-, c⟩
      · exact a c
      · exact asymm b c
  · intro v hv
    simp only [Finset.mem_filter, conjPlace_conjPlace₂, hv, hc v hv, true_and]
    by_cases a : v = u
    · exact .inl (.inl a)
    by_cases b : cv v = u
    · exact .inr (.inl b)
    rcases trichotomous_of r v (cv v) with c | c | c
    · exact .inl (.inr ⟨b, c⟩)
    · exact (hs v hv c.symm).elim
    · exact .inr (.inr ⟨a, c⟩)
variable {N : ℕ}
theorem Types.mem_S {T : Types k N} {v : Pl k} : v ∈ T.S ↔ v ∈ T.S1 ∨ cv v ∈ T.S1 := by
  simp only [Types.S, Finset.mem_union, Finset.mem_image]
  exact or_congr_right ⟨fun ⟨w, a, b⟩ => by rw [← b, conjPlace_conjPlace₂]; exact a, fun h => ⟨_, h, conjPlace_conjPlace₂ v⟩⟩
theorem Types.cst (T : Types k N) : CSt T.S := fun v h => by
  rw [Types.mem_S] at h ⊢; rw [conjPlace_conjPlace₂]; exact h.symm
theorem Types.split (T : Types k N) {v} (h : v ∈ T.S) : Split v := fun e => by
  rcases Types.mem_S.1 h with a | a
  · exact T.sp v a (e.symm ▸ a)
  · exact T.sp _ a (by rw [conjPlace_conjPlace₂, ← e]; exact a)
theorem Types.S_congr {N'} {T : Types k N} {T' : Types k N'} (e : T.S1 = T'.S1) : T.S = T'.S := by simp [Types.S, e]
def Types.add (T : Types k N) (U1 : Finset (Pl k)) (a : ∀ w : Pl k, Cl (ptV k w)) (h1 : ∀ w ∈ U1, cv w ∉ U1)
    (h2 : ∀ w ∈ U1, w ∉ T.S) (h3 : ∀ w ∈ U1, Cu (a w) ∧ dm (a w) = N) : Types k N where
  S1 := T.S1 ∪ U1
  ne := T.ne.mono Finset.subset_union_left
  sp w h h' := by
    rcases Finset.mem_union.1 h with b | b <;> rcases Finset.mem_union.1 h' with c | c
    · exact T.sp w b c
    · exact h2 _ c (Types.mem_S.2 (.inr (by rw [conjPlace_conjPlace₂]; exact b)))
    · exact h2 _ b (Types.mem_S.2 (.inr c))
    · exact h1 w b c
  τ0 w := if w ∈ U1 then a w else T.τ0 w
  cu w h := by
    split_ifs with b
    · exact h3 w b
    · exact T.cu w ((Finset.mem_union.1 h).resolve_right b)
theorem Types.add_tw {n} {T : Types k (2 * n + 1)} {U1 a h1 h2 h3 l τ} (h : Tw (T.add U1 a h1 h2 h3) l τ) : Tw T l τ := by
  obtain ⟨z, a, b, c, d⟩ := h
  refine ⟨z, a, b, c, fun w m => ?_⟩
  rw [d w (Finset.mem_union_left _ m)]
  simp only [Types.add, if_neg fun e => h2 w e (Types.mem_S.2 (.inl m))]
theorem Tw.cu {n} {T : Types k (2 * n + 1)} {l τ} (h : Tw T l τ) {w} (m : w ∈ T.S1) : Cu (localComponentClass τ w) := by
  obtain ⟨z, -, -, -, d⟩ := h
  rw [d w m]; exact (T.cu w m).1.tw (nu_cont _)
theorem Tw.unit {n} {T : Types k (2 * n + 1)} {l τ} (h : Tw T l τ) : τ.Unitary := h.choose_spec.1
theorem Small.mono {M M'} {v : Pl k} (e : M ≤ M') : Small M v → Small M' v := fun ⟨p, a, b, c⟩ => ⟨p, a, b.trans e, c⟩
theorem noSelfTwist_hasTypeAndWeights {x : Pt} {a : Cl x} {χ : Chr x} (h : ¬ NoSelfTwist {a}) : ¬ NoSelfTwist {tw χ a} := fun h' => h fun b m η c e => by
  obtain rfl := Multiset.mem_singleton.1 m
  exact h' _ (Multiset.mem_singleton_self _) η c (by rw [tw_comm, e])
def SelfTwistConjugatePlace : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (n : ℕ) (τ : Cusp k (Fin n)) (w : Pl k), 0 < n →
  τ.cj (IsCMField.complexConj k).toRingEquiv = τ.dual → ¬ NoSelfTwist {localComponentClass τ w} → ¬ NoSelfTwist {localComponentClass τ (cv w)}
end AutomorphicTensorProduct
end
end
section
namespace AutomorphicTensorProduct
structure Core : Prop where
  gl : In
  tt : TT
  nv : NonVan
  mb : BaseChangeAndInduction.MaassBC
structure TensorProductIngredients : Prop where
  fl : Fl
  gb : SupercuspidalGlobalisation₂
  tens : Tens
  g2 : G2
  te : TypeEx
  b70 : WeakProductUnitaryCharSupport
  b7 : B7
  b7u : B7u
  ct : TensorCuspidalityTwoPrimes
  rk : RkT
  cs : SelfTwistConjugatePlace
  bct : BaseChangeAlongTowers
  term : Term
  hilbertNinetyTame₂ : HilbertNinetyTame
  hilbertNinetyPrincipalSeries₂ : HilbertNinetyPrincipalSeries
  keep : Keep
  dw : WildClassBreaks
  sel : W2 → HilbertNinetyBaseFields → Pow → RamanujanOverBaseField → SelbergOverBaseField
def Final : Prop := Core → Head
def Final2 : Prop := Core → TensorMaassType
end AutomorphicTensorProduct
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem w2 (I : In) (tt : TT) (te : TypeEx) (ht : HilbertNinetyTame) (cs : SelfTwistConjugatePlace) (tn : Tens) (g2 : G2) (rk : RkT) (st : TensorSameArchimedeanComponents)
    (aa : ArchimedeanCuspidalFamily) : W2 := fun n₀ R => by
  obtain ⟨n, a1, a2, a3⟩ := ex_prime n₀
  obtain ⟨n', b1, -, b3⟩ := ex_prime (R * (2 * n + 1) + n + 1)
  refine ⟨n, 2 * n' + 1, a1, a2, a3, fun k _ _ U bad u B hs hc hu hd hb H => ?_⟩
  obtain ⟨T0, T0', e0, d0, tt⟩ := tt k n n' (U ∪ bad) B a2 (by omega) a3 b3
  obtain ⟨U1, s1, u1, c1, c2⟩ := half U u hs hc hu
  have ty : ∀ N, N.Prime → ∃ a : ∀ w : Pl k, Cl (ptV k w), ∀ w ∈ U1, AIt w N (a w) ∧ ¬ NoSelfTwist {a w} := fun N p => by
    have : ∀ w : Pl k, ∃ a, w ∈ U1 → AIt w N a ∧ ¬ NoSelfTwist {a} := fun w => by
      by_cases m : w ∈ U1
      · obtain ⟨a, h, η, c, ne, e⟩ := te k B.1 w N p (hs w (s1 m))
        exact ⟨a, fun _ => ⟨h, fun h' => ne (h' a (Multiset.mem_singleton_self _) η c e)⟩⟩
      · exact ⟨ch 1, fun h => (m h).elim⟩
    exact ⟨fun w => (this w).choose, fun w => (this w).choose_spec⟩
  obtain ⟨a, ha⟩ := ty _ a3
  obtain ⟨a', ha'⟩ := ty _ b3
  have eS : T0.S = T0'.S := Types.S_congr e0
  have h2 : ∀ w ∈ U1, w ∉ T0.S := fun w m m' => Finset.disjoint_left.1 d0 m' (Finset.mem_union_left _ (s1 m))
  let T := T0.add U1 a c1 h2 fun w m => ⟨(ha w m).1.1, (ha w m).1.2.1⟩
  let T' := T0'.add U1 a' c1 (eS ▸ h2) fun w m => ⟨(ha' w m).1.1, (ha' w m).1.2.1⟩
  have e1 : T.S1 = T'.S1 := by simp only [T, T', Types.add, e0]
  have e2 : T.S = T'.S := Types.S_congr e1
  have mT : ∀ w ∈ U1, w ∈ T.S1 := fun w m => Finset.mem_union_right _ m
  have sub : T0.S ⊆ T.S := fun v h => Types.mem_S.2 ((Types.mem_S.1 h).imp (Finset.mem_union_left _) (Finset.mem_union_left _))
  have τu : ∀ w ∈ U1, T.τ0 w = a w := fun w m => if_pos m
  have τu' : ∀ w ∈ U1, T'.τ0 w = a' w := fun w m => if_pos m
  refine ⟨T, fun v h => Types.mem_S.2 ((c2 v h).imp (mT _) (mT _)), mT u u1, τu u u1 ▸ (ha u u1).1, ?_, fun K => ?_⟩
  · refine Finset.disjoint_left.2 fun v h m => ?_
    have : ∀ w ∈ bad, w ∉ T.S1 := fun w m h => (Finset.mem_union.1 h).elim
      (fun h => Finset.disjoint_left.1 d0 (Types.mem_S.2 (.inl h)) (Finset.mem_union_right _ m))
      fun h => Finset.disjoint_left.1 hd (s1 h) m
    exact (Types.mem_S.1 h).elim (this v m) (this _ (hb v m))
  obtain ⟨κ, tn⟩ := tn k n' T' B.1 b3
  obtain ⟨l, l', hl, tt⟩ := tt (max K κ)
  refine ⟨l, fun φ => ⟨(hl φ).1, (le_max_left _ _).trans (hl φ).2.2.1⟩, fun Y uY nY rY sY τ tτ => ?_⟩
  have key : ∀ {m} (X : Types k (2 * m + 1)) (lx : ArithProgressionWeights k) (ρ : Cusp k (Fin (2 * m + 1))), Tw X lx ρ → (∀ w ∈ U1, w ∈ X.S1) →
      (∀ w ∈ U1, ¬ NoSelfTwist {X.τ0 w}) → ∀ v ∈ U, Cu (localComponentClass ρ v) ∧ ¬ NoSelfTwist {localComponentClass ρ v} := fun X lx ρ t m h v hv => by
    obtain ⟨z, tz⟩ := t
    have k1 : ∀ w ∈ U1, ¬ NoSelfTwist {localComponentClass ρ w} := fun w mw => by rw [tz.2.2.2 w (m w mw)]; exact noSelfTwist_hasTypeAndWeights (h w mw)
    rcases c2 v hv with c | c
    · exact ⟨Tw.cu ⟨z, tz⟩ (m v c), k1 v c⟩
    · have := (I.twC k _ X lx ρ z ρ z tz tz).2 _ (m _ c)
      have k2 := cs k _ ρ _ (Nat.succ_pos _) tz.2.1 (k1 _ c)
      have k3 := this.2.1
      rw [conjPlace_conjPlace₂] at k2 k3
      exact ⟨k3, k2⟩
  have ex : ∀ τ', Tw T' l' τ' → ∃ σ : CF k, IsWeakTensorParahoricOutside T0.S (cfT τ) (cfT τ') σ := fun τ' t' => by
    refine tt τ τ' (Types.add_tw tτ) (Types.add_tw t') ?_
    obtain ⟨w, mw⟩ := T0.ne
    have un : Unit ({cfT τ, cfT τ'} : Isob k) := by
      intro π m; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
      rcases m with rfl | rfl
      exacts [tτ.unit, t'.unit]
    have sc : ScS T0.S ({cfT τ, cfT τ'} : Isob k) := by
      intro π m; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
      refine ⟨w, Types.mem_S.2 (.inl mw), ?_⟩
      rcases m with rfl | rfl
      exacts [(Types.add_tw tτ).cu mw, (Types.add_tw t').cu (e0 ▸ mw)]
    rcases H with H | H
    · exact H _ _ T0.cst un sc
    refine ht k B.1 _ _ T0.cst un sc fun v _ π m => ?_
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
    by_cases hv : v ∈ U
    · rcases m with rfl | rfl
      · exact .inr ⟨a3, key T l τ tτ mT (fun w m => τu w m ▸ (ha w m).2) v hv⟩
      · exact .inr ⟨b3, key T' l' τ' t' (e1 ▸ mT) (fun w m => τu' w m ▸ (ha' w m).2) v hv⟩
    · refine .inl fun s => hv (H v (s.mono ?_))
      rcases m with rfl | rfl
      · show 2 * n + 1 ≤ _; omega
      · exact le_rfl
  have hr : 0 < (2 * n + 1) * (2 * n' + 1) := by positivity
  have hk : ∀ φ, κ ≤ l'.st φ := fun φ => by
    have := hl φ
    exact (le_max_right K κ).trans (this.2.2.1.trans (le_trans (Nat.le_mul_of_pos_left _ (by omega)) this.2.2.2))
  have hn : rank Y * rank {cfT τ} ≤ n' := by
    rw [rank_one]
    exact (Nat.mul_le_mul_right _ rY).trans (by show R * (2 * n + 1) ≤ n'; omega)
  rw [e2] at sY ⊢
  by_cases e : ∃ τ'', Tw T' l' τ''
  swap
  · exact tn l' hk Y {cfT τ} (fun _ => 0) uY (unit_one.2 tτ.unit) nY (by simp) hn sY (fun τ' t' => (e ⟨_, t'⟩).elim)
      fun _ _ => ⟨0, fun τ' t' => (e ⟨_, t'⟩).elim⟩
  have ex' : ∀ τ', ∃ σ : Cusp k (Fin ((2 * n + 1) * (2 * n' + 1))), Tw T' l' τ' → IsWeakTensorParahoricOutside T0.S (cfT τ) (cfT τ') (cf σ hr) := by
    intro τ'
    by_cases t' : Tw T' l' τ'
    · obtain ⟨σ, h⟩ := ex τ' t'
      obtain ⟨σ', e⟩ := exists_cusp_cast_cf_eq σ hr (by simpa [rank_one] using rk k _ _ _ h.2.1)
      exact ⟨σ', fun _ => e ▸ h⟩
    · obtain ⟨τ'', t''⟩ := e
      obtain ⟨σ, h⟩ := ex τ'' t''
      obtain ⟨σ', -⟩ := exists_cusp_cast_cf_eq σ hr (by simpa [rank_one] using rk k _ _ _ h.2.1)
      exact ⟨σ', fun h => (t' h).elim⟩
  choose σ hσ using ex'
  refine tn l' hk Y {cfT τ} (fun τ' => {cf (σ τ') hr}) uY (unit_one.2 tτ.unit) nY (by simp) hn sY
    (fun τ' t' => ⟨unit_one.2 (hσ τ' t').1, by simp [rank_one], (hσ τ' t').2.1, fun v hv =>
      g2 k T0.S _ _ _ B.1 tτ.unit t'.unit (hσ τ' t') v fun m => hv (e2 ▸ sub m)⟩)
    (aa k n' _ hr T' l' Y _ σ uY (unit_one.2 tτ.unit) fun τ' t' => ⟨(hσ τ' t').1, fun τ'' t'' => ?_⟩)
  obtain ⟨z, tz⟩ := t'
  obtain ⟨z', tz'⟩ := t''
  exact st k _ _ (Nat.succ_pos _) hr {cfT τ} τ' τ'' _ _ (unit_one.2 tτ.unit) tz.1 tz'.1 (hσ τ' ⟨z, tz⟩).1 (hσ τ'' ⟨z', tz'⟩).1
      (I.twC k _ T' l' τ' z τ'' z' tz tz').1 (hσ τ' ⟨z, tz⟩).2.1 (hσ τ'' ⟨z', tz'⟩).2.1
end AutomorphicTensorProduct
end
end
