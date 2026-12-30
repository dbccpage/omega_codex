import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.WildClassPair
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ConverseTheoremConclusion
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SimpleSupercuspidalClasses
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.T1
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem step3' (I : In) (eo : ExactOf) (st : TensorSameArchimedeanComponents) (aa : ArchimedeanCuspidalFamily) {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {P : Prop}
    {T : Types k (2 * n + 1)} {l : ArithProgressionWeights k} {S : Finset (Pl k)} (hS : S ⊆ T.S) {X : Isob k} {q : CF k} (uX : Unit X) (uq : Unit {q})
    (out : ∀ v ∉ S, SphI {q} v) (tn : ∀ A, IsExactTensorFamily T l {q} A → ArchimedeanGammaIndependent T l X {q} A → P)
    (h : ∀ τ, Tw T l τ → ∃ σ : CF k, σ.f.Unitary ∧ IsConverseTensorProduct S {q} {cfT τ} {σ}) : P := by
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
theorem ex_U' (I : In) {k : Fld} [NumberField k] [IsCMField k] (X Z : Isob k) {u : Pl k} (su : Split u)
    (s : ∀ v, Split v ∨ (SphI X v ∧ SphI Z v)) (bad : Finset (Pl k)) (cb : CSt bad) (sb : ∀ v ∈ bad, SphI X v ∧ SphI Z v)
    (ub : u ∉ bad) : ∃ U : Finset (Pl k), (∀ v ∈ U, Split v) ∧ CSt U ∧ u ∈ U ∧ Disjoint U bad ∧ ∀ v ∉ U, SphI X v ∧ SphI Z v := by
  have fin : {v | ¬ (SphI X v ∧ SphI Z v)}.Finite := (sph_ev I X).and (sph_ev I Z)
  have mem : ∀ v, v ∈ insert u fin.toFinset ↔ v = u ∨ ¬ (SphI X v ∧ SphI Z v) := fun v => by simp
  refine ⟨hull (insert u fin.toFinset), split_hull fun v m => ?_, cst_hull _, mem_hull.2 (.inl ((mem u).2 (.inl rfl))),
    Finset.disjoint_left.2 fun v m b => ?_, fun v h => ?_⟩
  · rcases (mem v).1 m with rfl | m
    exacts [su, (s v).resolve_right m]
  · have : ∀ v ∈ bad, v ∉ insert u fin.toFinset := fun v b m => ((mem v).1 m).elim (fun e => ub (e ▸ b)) fun m => m (sb v b)
    exact (mem_hull.1 m).elim (this v b) (this _ (cb v b))
  · by_contra m; exact h (mem_hull.2 (.inl ((mem v).2 (.inr m))))
theorem key (I : In) (w2 : W2) (hf : HilbertNinetyBaseFields) (tn : TensorSphericalAtFinset) (ts : ExistsCuspidalNoSelfTwist) (cq : TensorCuspidalOfNoSelfTwist) (eo : ExactOf) (st : TensorSameArchimedeanComponents) (aa : ArchimedeanCuspidalFamily)
    {k : Fld} [NumberField k] [IsCMField k] (π₁ π₂ : CF k) (B : Base k) (u₁ : π₁.f.Unitary) (u₂ : π₂.f.Unitary)
    (s : ∀ v, Split v ∨ ((π₁.f.loc v).Sph ∧ (π₂.f.loc v).Sph)) (bad : Finset (Pl k)) (cb : CSt bad)
    (sb : ∀ v ∈ bad, (π₁.f.loc v).Sph ∧ (π₂.f.loc v).Sph) :
    ∃ (S : Finset (Pl k)) (C : Isob k), Disjoint S bad ∧ IsConverseTensorProduct S {π₁} {π₂} C ∧ ∀ v ∈ bad, SphI C v := by
  obtain ⟨u, su, ub⟩ := (split_infinite k).exists_notMem_finset bad
  obtain ⟨n, M, a1, a2, a3, w2⟩ := w2 (π₁.rk * π₂.rk) π₂.rk
  obtain ⟨U, u1, u2, u3, u4, u5⟩ := ex_U' I {π₁} {π₂} su (fun v => (s v).imp_right fun h => ⟨isobaric_spherical_singleton_iff.2 h.1, isobaric_spherical_singleton_iff.2 h.2⟩) bad cb
    (fun v m => ⟨isobaric_spherical_singleton_iff.2 (sb v m).1, isobaric_spherical_singleton_iff.2 (sb v m).2⟩) ub
  obtain ⟨T, t1, t2, t3, t4, w2⟩ := w2 k U bad u B u1 u2 u3 u4 cb (.inl (hf k B))
  have out : ∀ v ∉ T.S, SphI {π₁} v ∧ SphI {π₂} v := fun v h => u5 v fun m => h (t1 m)
  obtain ⟨u', su', nu''⟩ := (split_infinite k).exists_notMem_finset (T.S ∪ bad)
  have nu' : u' ∉ T.S := fun m => nu'' (Finset.mem_union_left _ m)
  have nb : u' ∉ bad := fun m => nu'' (Finset.mem_union_right _ m)
  obtain ⟨b, b1, b2, b3⟩ := ts k u' (2 * n + 1) (Nat.succ_pos _)
  let T' := T.add {u'} (Function.update (fun _ => ch 1) u' b) (fun w h => by
      rw [Finset.mem_singleton] at h ⊢; exact h ▸ su') (fun w h => Finset.mem_singleton.1 h ▸ nu') fun w h => by
    obtain rfl := Finset.mem_singleton.1 h; rw [Function.update_self]; exact ⟨b1, b2⟩
  have sub : T.S ⊆ T'.S := fun v h => Types.mem_S.2 ((Types.mem_S.1 h).imp (Finset.mem_union_left _) (Finset.mem_union_left _))
  have aux : ∀ w ∈ T'.S1, w ∉ bad := fun w m => (Finset.mem_union.1 m).elim
    (fun m b => Finset.disjoint_left.1 t4 (Types.mem_S.2 (.inl m)) b) fun m b => nb (Finset.mem_singleton.1 m ▸ b)
  have dis : Disjoint T'.S bad := Finset.disjoint_left.2 fun v m b => (Types.mem_S.1 m).elim (fun m => aux v m b)
    fun m => aux _ m (cb v b)
  obtain ⟨κ, tn⟩ := tn k n T' B.1 a3
  obtain ⟨l, hl, w2⟩ := w2 κ
  have p₁ := unit_one.2 u₁
  have p₂ := unit_one.2 u₂
  have R : ∃ C, IsConverseTensorProduct T'.S {π₁} {π₂} C ∧ ∀ v ∈ bad, v ∉ T'.S → SphI {π₂} v → SphI C v := by
    refine step3' I eo st aa sub p₁ p₂ (fun v h => (out v h).2) (fun A fa ar => tn l (fun φ => (hl φ).2) {π₁} {π₂} A bad p₁ p₂
      (by simp) (by simp) (by rw [rank_one, rank_one]; exact a1) (fun v h => (out v fun m => h (sub m)).1) fa ar) fun τ t' => ?_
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
  obtain ⟨C, hC, hs⟩ := R
  exact ⟨T'.S, C, dis, hC, fun v m => hs v m (fun h => Finset.disjoint_left.1 dis h m) (isobaric_spherical_singleton_iff.2 (sb v m).2)⟩
theorem exists_satakeTensor_cusp (I : In) (w2 : W2) (hf : HilbertNinetyBaseFields) (tn : TensorSphericalAtFinset) (ts : ExistsCuspidalNoSelfTwist) (cq : TensorCuspidalOfNoSelfTwist) (sm : StrongMultiplicityOneNonunitary) (eo : ExactOf) (st : TensorSameArchimedeanComponents)
    (aa : ArchimedeanCuspidalFamily) {k : Fld} [NumberField k] [IsCMField k] (π₁ π₂ : CF k) (B : Base k) (u₁ : π₁.f.Unitary) (u₂ : π₂.f.Unitary)
    (s : ∀ v, Split v ∨ ((π₁.f.loc v).Sph ∧ (π₂.f.loc v).Sph)) :
    ∃ C, IsSatakeTensor (fun v => (π₁.f.loc (cv v)).Sph ∧ (π₂.f.loc (cv v)).Sph) {π₁} {π₂} C := by
  have K := key I w2 hf tn ts cq eo st aa π₁ π₂ B u₁ u₂ s
  obtain ⟨S, C, -, hC, -⟩ := K ∅ (by simp [CSt]) (by simp)
  refine ⟨C, hC.1, fun v g s₁ s₂ => ?_, fun v p₁ p₂ => ps_sup I (unit_one.2 u₁) (unit_one.2 u₂) hC.2.1 p₁ p₂⟩
  obtain ⟨S', C', e, hC', sp⟩ := K (hull {v}) (cst_hull _) fun w m => by
    rcases mem_hull.1 m with m | m <;> rw [Finset.mem_singleton] at m
    · exact m ▸ ⟨isobaric_spherical_singleton_iff.1 s₁, isobaric_spherical_singleton_iff.1 s₂⟩
    · obtain rfl : w = cv v := by rw [← m, conjPlace_conjPlace₂]
      exact g
  obtain rfl : C = C' := sm k _ _ (by filter_upwards [hC.2.1, hC'.2.1] with w e e'; rw [e, e'])
  have hv : v ∈ hull {v} := mem_hull.2 (.inl (by simp))
  have nS : v ∉ S' := fun m => Finset.disjoint_left.1 e m hv
  exact ⟨sp v hv, TensorLocalData.satake_eq_tens_of_support_eq I s₁ s₂ (sp v hv) (hC'.2.2 v nS).1⟩
section sum
variable {k : Fld} [NumberField k]
theorem tens_add_left₃ (s s' t : Multiset ℂ) : tens (s + s') t = tens s t + tens s' t := Multiset.add_bind _ _ _
theorem tens_add_right₃ (s t t' : Multiset ℂ) : tens s (t + t') = tens s t + tens s t' := by
  simp only [tens, Multiset.map_add, Multiset.bind_add]
theorem rank_add' (A B : Isob k) : rank (A + B) = rank A + rank B := by simp [rank]
theorem spherical_add_iff_and {A B : Isob k} {v} : SphI (A + B) v ↔ SphI A v ∧ SphI B v := by
  simp only [SphI, Multiset.mem_add, or_imp, forall_and]
theorem isobaric_satake_add₂ (A B : Isob k) (v) : satI (A + B) v = satI A v + satI B v := Multiset.add_bind _ _ _
theorem support_isobaric_add (A B : Isob k) (v) : isobaricSupport (A + B) v = isobaricSupport A v + isobaricSupport B v := Multiset.add_bind _ _ _
theorem ps_add {x : Pt} {S T : Multiset (Cl x)} : PS (S + T) ↔ PS S ∧ PS T := by
  simp only [PS, Multiset.mem_add, or_imp, forall_and]
variable {G : Pl k → Prop}
theorem isSatakeTensor_add_left {X X' Z B B' : Isob k} (h : IsSatakeTensor G X Z B) (h' : IsSatakeTensor G X' Z B') : IsSatakeTensor G (X + X') Z (B + B') := by
  refine ⟨by rw [rank_add', rank_add', h.1, h'.1, add_mul], fun v g a b => ?_, fun v a b => ?_⟩
  · obtain ⟨a₁, a₂⟩ := spherical_add_iff_and.1 a
    obtain ⟨c₁, d₁⟩ := h.2.1 v g a₁ b
    obtain ⟨c₂, d₂⟩ := h'.2.1 v g a₂ b
    exact ⟨spherical_add_iff_and.2 ⟨c₁, c₂⟩, by rw [isobaric_satake_add₂, isobaric_satake_add₂, tens_add_left₃, d₁, d₂]⟩
  · rw [support_isobaric_add] at a
    obtain ⟨a₁, a₂⟩ := ps_add.1 a
    rw [support_isobaric_add, support_isobaric_add, Multiset.add_bind, h.2.2 v a₁ b, h'.2.2 v a₂ b]
theorem isSatakeTensor_add_right {X Z Z' B B' : Isob k} (h : IsSatakeTensor G X Z B) (h' : IsSatakeTensor G X Z' B') : IsSatakeTensor G X (Z + Z') (B + B') := by
  refine ⟨by rw [rank_add', rank_add', h.1, h'.1, mul_add], fun v g a b => ?_, fun v a b => ?_⟩
  · obtain ⟨b₁, b₂⟩ := spherical_add_iff_and.1 b
    obtain ⟨c₁, d₁⟩ := h.2.1 v g a b₁
    obtain ⟨c₂, d₂⟩ := h'.2.1 v g a b₂
    exact ⟨spherical_add_iff_and.2 ⟨c₁, c₂⟩, by rw [isobaric_satake_add₂, isobaric_satake_add₂, tens_add_right₃, d₁, d₂]⟩
  · rw [support_isobaric_add] at b
    obtain ⟨b₁, b₂⟩ := ps_add.1 b
    simp only [support_isobaric_add, Multiset.map_add, Multiset.bind_add]
    rw [h.2.2 v a b₁, h'.2.2 v a b₂]
theorem isSatakeTensor_zero_left (Z : Isob k) : IsSatakeTensor G 0 Z 0 :=
  ⟨by simp [rank], fun v _ _ _ => ⟨by simp [SphI], by simp [satI, tens]⟩, fun v _ _ => by simp [isobaricSupport]⟩
theorem isSatakeTensor_zero_right (X : Isob k) : IsSatakeTensor G X 0 0 :=
  ⟨by simp [rank], fun v _ _ _ => ⟨by simp [SphI], by simp [satI, tens]⟩, fun v _ _ => by simp [isobaricSupport]⟩
end sum
theorem t1s (I : In) (w2 : W2) (hf : HilbertNinetyBaseFields) (tn : TensorSphericalAtFinset) (ts : ExistsCuspidalNoSelfTwist) (cq : TensorCuspidalOfNoSelfTwist) (sm : StrongMultiplicityOneNonunitary) (eo : ExactOf) (st : TensorSameArchimedeanComponents)
    (aa : ArchimedeanCuspidalFamily) : T1s := fun k _ _ X Z B uX uZ s => by
  have one : ∀ π₁ ∈ X, ∀ π₂ ∈ Z, ∃ C, IsSatakeTensor (fun v => SphI (X + Z) (cv v)) {π₁} {π₂} C := fun π₁ m₁ π₂ m₂ => by
    have e₁ : π₁ ∈ X + Z := Multiset.mem_add.2 (.inl m₁)
    have e₂ : π₂ ∈ X + Z := Multiset.mem_add.2 (.inr m₂)
    obtain ⟨C, h⟩ := exists_satakeTensor_cusp I w2 hf tn ts cq sm eo st aa π₁ π₂ B (uX _ m₁) (uZ _ m₂)
      fun v => (s v).imp_right fun h => ⟨h _ e₁, h _ e₂⟩
    exact ⟨C, h.1, fun v g => h.2.1 v ⟨g _ e₁, g _ e₂⟩, h.2.2⟩
  have row : ∀ π₁ ∈ X, ∀ Z' : Isob k, (∀ π ∈ Z', π ∈ Z) → ∃ C, IsSatakeTensor (fun v => SphI (X + Z) (cv v)) {π₁} Z' C := by
    intro π₁ m₁ Z'
    induction Z' using Multiset.induction_on with
    | empty => exact fun _ => ⟨0, isSatakeTensor_zero_right _⟩
    | cons π Z' ih =>
      intro h
      obtain ⟨C, hC⟩ := ih fun ρ m => h ρ (Multiset.mem_cons_of_mem m)
      obtain ⟨D, hD⟩ := one π₁ m₁ π (h π (Multiset.mem_cons_self _ _))
      rw [← Multiset.singleton_add]
      exact ⟨_, isSatakeTensor_add_right hD hC⟩
  have all : ∀ X' : Isob k, (∀ π ∈ X', π ∈ X) → ∃ C, IsSatakeTensor (fun v => SphI (X + Z) (cv v)) X' Z C := by
    intro X'
    induction X' using Multiset.induction_on with
    | empty => exact fun _ => ⟨0, isSatakeTensor_zero_left _⟩
    | cons π X' ih =>
      intro h
      obtain ⟨C, hC⟩ := ih fun ρ m => h ρ (Multiset.mem_cons_of_mem m)
      obtain ⟨D, hD⟩ := row π (h π (Multiset.mem_cons_self _ _)) Z fun _ m => m
      rw [← Multiset.singleton_add]
      exact ⟨_, isSatakeTensor_add_left hD hC⟩
  exact all X fun _ m => m
end AutomorphicTensorProduct.T1
namespace AutomorphicTensorProduct
theorem t1s (I : In) (w2 : W2) (hf : HilbertNinetyBaseFields) (tn : TensorSphericalAtFinset) (ts : ExistsCuspidalNoSelfTwist) (cq : TensorCuspidalOfNoSelfTwist) (sm : StrongMultiplicityOneNonunitary) (eo : ExactOf) (st : TensorSameArchimedeanComponents)
    (aa : ArchimedeanCuspidalFamily) : T1s := T1.t1s I w2 hf tn ts cq sm eo st aa
end AutomorphicTensorProduct
