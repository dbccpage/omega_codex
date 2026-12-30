import Gln.Functoriality.Statements.Statements.LanglandsQuotients.Duality
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.TranslationStep
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.OrthogonalProjection
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.LastBlock
section
open Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.ProdUOperators
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk

theorem blk_list {α : Type} {n : ℕ} (l : List α) (d : α → ℕ)
    (hd : ∀ a ∈ l, 0 < d a) (hn : (l.map d).sum = n) : ∃ (β : SymplecticTransfer.Blocks n) (a : Fin β.r → α),
    List.ofFn a = l ∧ ∀ i, Fintype.card (β.B i) = d (a i) := by
  let c : Composition n := ⟨l.map d, fun hi => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi; exact hd a ha, by simpa using hn⟩
  have hlen : c.length = l.length := by simp [c, Composition.length]
  let a : Fin c.length → α := fun i => l.get (i.cast hlen)
  have hb : ∀ i, c.blocksFun i = d (a i) := fun i => by simp [c, a, Composition.blocksFun]
  have mono : Monotone c.index := fun j j' h => by
    by_contra hc
    have h1 := c.lt_sizeUpTo_index_succ j'
    have h2 := c.sizeUpTo_index_le j
    have h3 : c.sizeUpTo (c.index j').succ ≤ c.sizeUpTo (c.index j) :=
      c.monotone_sizeUpTo (by have := not_le.1 hc; simp only [Fin.val_succ]; omega)
    have : (j : ℕ) ≤ j' := h
    omega
  refine ⟨⟨c.length, c.index, mono, fun i => ⟨_, c.index_embedding i ⟨0, c.one_le_blocksFun i⟩⟩⟩, a, ?_,
    fun i => ?_⟩
  · apply List.ext_get <;> simp [a, hlen]
  · rw [← hb]
    refine (Fintype.card_congr (Equiv.ofBijective (fun j : Fin (c.blocksFun i) =>
      (⟨c.embedding i j, c.index_embedding i j⟩ : {j // c.index j = i})) ⟨fun j j' e => ?_, fun j => ?_⟩)).symm.trans
      (Fintype.card_fin _)
    · exact (c.embedding i).injective (congrArg Subtype.val e)
    · obtain ⟨k, hk⟩ := c.mem_range_embedding_iff'.2 j.2.symm
      exact ⟨k, Subtype.ext hk⟩

theorem dim_pos (p : SymmetricPowerDeduction.RI) : 0 < p.dim := by
  rcases p with p | p <;> simp [SymmetricPowerDeduction.RI.dim]

theorem data_list {n : ℕ} (l : List ((SymmetricPowerDeduction.RI × ℝ) × ℕ)) (hn : (l.map fun p => p.1.1.dim).sum = n) :
    ∃ (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ), Card β a ∧
      (List.ofFn fun t => (a t, ε t)) = l := by
  obtain ⟨β, a, h, c⟩ := blk_list l (fun p => p.1.1.dim) (fun p _ => dim_pos _) hn
  exact ⟨β, fun t => (a t).1, fun t => (a t).2, fun i => by convert c i, h⟩

theorem sum_dim {n : ℕ} {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} (ε : Fin β.r → ℕ) (c : Card β a) :
    ((List.ofFn fun t => (a t, ε t)).map fun p => p.1.1.dim).sum = n := by
  rw [List.map_ofFn, List.sum_ofFn]
  have h1 : ∀ i, (a i).1.dim = Fintype.card {x : Fin n // β.blk x = i} := fun i => by
    rw [← c i]
  simp only [Function.comp, h1]
  rw [← Fintype.card_sigma]
  exact (Fintype.card_congr (Equiv.sigmaFiberEquiv β.blk)).trans (Fintype.card_fin n)

theorem split {X : Type} (k : X → ℝ) (x : ℝ) (l : List X) (hp : l.Pairwise fun a b => k b ≤ k a)
    (hx : ∀ y ∈ l, x ≤ k y) : ∃ l₁ l₂, l = l₁ ++ l₂ ∧ (∀ y ∈ l₁, x < k y) ∧ ∀ y ∈ l₂, k y = x := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons h t ih =>
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 hp
    rcases (hx h (by simp)).eq_or_lt with e | e
    · refine ⟨[], h :: t, rfl, by simp, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact e.symm
      · exact le_antisymm (e ▸ p1 y hy) (hx y (by simp [hy]))
    · obtain ⟨l₁, l₂, rfl, a1, a2⟩ := ih p2 fun y hy => hx y (by simp [hy])
      refine ⟨h :: l₁, l₂, rfl, fun y hy => ?_, a2⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact e
      · exact a1 y hy

end InducedModule.ProdUOperators
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.ProdUOperators
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData)
open InducedModule.IsRegularModulo (EU_eq_of_inl EU_eq_of_inr_of_exists_lt EU_eq_of_inr_of_not_exists_lt)

theorem nr_inj {r : ℕ} {a : Fin r → SymmetricPowerDeduction.RI × ℝ} (nr : NoRep (Finset.univ.val.map a)) {s t : Fin r}
    (e : a s = a t) (hs : (a s).1.isRight) : s = t := by
  have h := nr (a s) (Multiset.mem_map_of_mem _ (Finset.mem_univ_val s)) hs
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val] at h
  exact Finset.card_le_one.1 h s (by simp) t (by simp [e])

theorem peel {n : ℕ} (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ)
    (h : ∀ s t, (a s).2 = (a t).2) (hc : ∀ s t, s ≤ t → (a s).1.isRight → (a t).1.isRight)
    (nr : NoRep (Finset.univ.val.map a)) : Peel β a ε := by
  intro b hb
  rcases hab : a (β.blk b) with ⟨c0 | c0, x⟩
  · refine Or.inr fun t ht => ⟨?_, (h t (β.blk b)).trans (by rw [hab])⟩
    by_contra hl
    have := hc t _ ht (by simpa using hl)
    simp [hab] at this
  · refine Or.inl fun c hcb e => ?_
    have nb : ¬ ∃ y, b < y ∧ β.blk y = β.blk b := fun ⟨y, l, q⟩ => hb y l q
    have k0 : (0 : ℝ) < ((c0.1 : ℕ) : ℝ) := by exact_mod_cast c0.1.pos
    rw [EU_eq_of_inr_of_not_exists_lt hab nb] at e
    simp only at e
    have hx : ∀ y, (a (β.blk c)).2 = y → y = x := fun y q => by
      rw [← q, h _ (β.blk b), hab]
    rcases hac : a (β.blk c) with ⟨c1 | c1, y⟩
    · rw [EU_eq_of_inl hac] at e
      have := hx y (by rw [hac])
      have := congrArg Complex.re e
      simp at this
      linarith
    · have yx := hx y (by rw [hac])
      by_cases tp : ∃ z, c < z ∧ β.blk z = β.blk c
      · rw [EU_eq_of_inr_of_exists_lt hac tp] at e
        have k1 : (0 : ℝ) < ((c1.1 : ℕ) : ℝ) := by exact_mod_cast c1.1.pos
        have := congrArg Complex.re e
        simp at this
        linarith
      · rw [EU_eq_of_inr_of_not_exists_lt hac tp] at e
        have e1 := congrArg Complex.re e
        have e2 := congrArg Complex.im e
        simp at e1 e2
        have kk : ((c1.1 : ℕ) : ℝ) = ((c0.1 : ℕ) : ℝ) := by linarith
        have kn : (c1.1 : ℕ) = (c0.1 : ℕ) := by exact_mod_cast kk
        have cc : c1 = c0 := Prod.ext (PNat.eq kn) e2
        have same : a (β.blk c) = a (β.blk b) := by rw [hac, hab, cc, yx]
        have := nr_inj nr same (by simp [hac])
        exact tp ⟨b, hcb, this.symm⟩

theorem temperedIrreducibility_noRepeat (hR : PeelableUniqueMaximalSubmodule) : TemperedIrreducibility NoRep := fun n β a ε c h hc nr =>
  hR.1 n β a ε c (fun i j _ => (h j i).le) (peel β a ε h hc nr)

end InducedModule.ProdUOperators
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.ProdUOperators
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk

theorem mem_of {X : Type} {r r' : ℕ} {a : Fin r → X} {a' : Fin r' → X}
    (m : Finset.univ.val.map a = Finset.univ.val.map a') (i : Fin r') : ∃ j, a' i = a j := by
  have h : a' i ∈ Finset.univ.val.map a := m ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  obtain ⟨j, -, e⟩ := Multiset.mem_map.1 h
  exact ⟨j, e.symm⟩

theorem transp (hO : StandardModulePermutationOnto) (hF : DiscreteSeriesSignFlip) {n : ℕ} (β β' : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ)
    (a' : Fin β'.r → SymmetricPowerDeduction.RI × ℝ) (ε' : Fin β'.r → ℕ) (c : Card β a) (c' : Card β' a')
    (m : Finset.univ.val.map a = Finset.univ.val.map a') (sm : ∀ s t, (a s).2 < (a t).2 + 1)
    (U : HasUniqueMaximalSubmodule (realStandardModule β' a' ε')) : HasUniqueMaximalSubmodule (realStandardModule β a ε) := by
  have sm' : ∀ s t, (a' s).2 < (a' t).2 + 1 := fun s t => by
    obtain ⟨i, hi⟩ := mem_of m s
    obtain ⟨j, hj⟩ := mem_of m t
    rw [hi, hj]; exact sm i j
  have o1 := hO n β β' a ε a' ε' c c' m (Or.inl sm)
  obtain ⟨A, -, sj⟩ := hO n β' β a' ε' a ε c' c m.symm (Or.inl sm')
  have ne : realStandardModule β a ε ≠ ⊥ := fun e => by
    obtain ⟨R, hR, -⟩ := U
    obtain ⟨f, hf, hn⟩ := SetLike.exists_of_lt hR
    obtain ⟨f', hf', q⟩ := sj f hf
    rw [e, Submodule.mem_bot] at hf'
    rw [hf', map_zero] at q
    exact hn (q ▸ R.zero_mem)
  exact (hF.2 ℝ n).2.1 _ _ (InducedModule.StandardModuleBlocks.isGK_stdR _ _ _) (InducedModule.StandardModuleBlocks.isGK_stdR _ _ _) o1 ne U

theorem sum_dim_eq_of_card {n : ℕ} {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} (c : Card β a) :
    ((Finset.univ.val.map a).map fun p => p.1.dim).sum = n := by
  have h := sum_dim (fun _ => 0) c
  rw [List.map_ofFn, List.sum_ofFn] at h
  rw [Multiset.map_map]
  exact h

theorem cst (hO : StandardModulePermutationOnto) (hF : DiscreteSeriesSignFlip) {H : Multiset (SymmetricPowerDeduction.RI × ℝ) → Prop} (hT : TemperedIrreducibility H) {n : ℕ} (β : SymplecticTransfer.Blocks n)
    (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) (c : Card β a) (h : ∀ s t, (a s).2 = (a t).2)
    (hH : H (Finset.univ.val.map a)) : HasUniqueMaximalSubmodule (realStandardModule β a ε) := by
  obtain ⟨β', a', e, c', an⟩ := AutomorphicComparison.exists_blocks (Finset.univ.val.map a) (fun p => p.1.dim)
    (fun p => if p.1.isLeft then 1 else 0) (fun p _ => dim_pos _) (sum_dim_eq_of_card c)
  have m : Finset.univ.val.map a = Finset.univ.val.map a' := e.trans (AutomorphicComparison.sum_sing a')
  have C' : Card β' a' := fun i => by convert c' i
  have h' : ∀ s t, (a' s).2 = (a' t).2 := fun s t => by
    obtain ⟨i, hi⟩ := mem_of m s
    obtain ⟨j, hj⟩ := mem_of m t
    rw [hi, hj]; exact h i j
  have fst : ∀ s t, s ≤ t → (a' s).1.isRight → (a' t).1.isRight := fun s t st hs => by
    by_contra ht
    have q := an st
    have hs' : (a' s).1.isLeft = false := by simpa using hs
    have ht' : (a' t).1.isLeft = true := by simpa using ht
    simp [hs', ht'] at q
    linarith
  exact transp hO hF β β' a ε a' (fun _ => 0) c C' m (fun s t => by rw [h s t]; linarith)
    (hT n β' a' _ C' h' fst (m ▸ hH))

end InducedModule.ProdUOperators
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.ProdUOperators
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk

abbrev PP := (SymmetricPowerDeduction.RI × ℝ) × ℕ

theorem pos_sum (l : List PP) (h : l ≠ []) : 0 < (l.map fun p => p.1.1.dim).sum := by
  cases l with
  | nil => exact absurd rfl h
  | cons p t =>
    have := dim_pos p.1.1
    simp only [List.map_cons, List.sum_cons]
    omega

theorem mul_eq {r : ℕ} (a : Fin r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin r → ℕ) : Finset.univ.val.map a =
    (((List.ofFn fun t => (a t, ε t)).map Prod.fst : List _) : Multiset _) := by
  rw [Fin.univ_val_map, List.map_ofFn]
  rfl

theorem anti_of {r : ℕ} {a : Fin r → SymmetricPowerDeduction.RI × ℝ} {ε : Fin r → ℕ}
    (h : (List.ofFn fun t => (a t, ε t)).Pairwise fun p q : PP => q.1.2 ≤ p.1.2) :
    Antitone fun i => (a i).2 := fun i j ij => by
  rcases ij.eq_or_lt with rfl | l
  · exact le_rfl
  · exact List.pairwise_ofFn.1 h l

theorem mem_pair {r : ℕ} (a : Fin r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin r → ℕ) (i : Fin r) :
    (a i, ε i) ∈ List.ofFn fun t => (a t, ε t) :=
  List.mem_ofFn.2 ⟨i, rfl⟩

theorem anti (hL : LanglandsLemmaTwoBlocks) (hD : SimpleOfHermitianDualSimple) (hO : StandardModulePermutationOnto) (hF : DiscreteSeriesSignFlip) {H : Multiset (SymmetricPowerDeduction.RI × ℝ) → Prop}
    (hm : ∀ φ ψ, ψ ≤ φ → H φ → H ψ) (hT : TemperedIrreducibility H) (m : ℕ) : ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ)
    (ε : Fin β.r → ℕ), β.r = m → Card β a → H (Finset.univ.val.map a) → (Antitone fun i => (a i).2) →
    HasUniqueMaximalSubmodule (realStandardModule β a ε) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n β a ε hr c hH an
  by_cases h : ∀ s t, (a s).2 = (a t).2
  · exact cst hO hF hT β a ε c h hH
  push Not at h
  obtain ⟨s0, t0, hst⟩ := h
  have r0 : 0 < β.r := by have := s0.2; omega
  let last : Fin β.r := ⟨β.r - 1, by omega⟩
  have hx : ∀ i, (a last).2 ≤ (a i).2 := fun i => an (Fin.le_def.2 (by have := i.2; show i.val ≤ β.r - 1; omega))
  have hp : (List.ofFn fun t => (a t, ε t)).Pairwise fun p q : PP => q.1.2 ≤ p.1.2 :=
    List.pairwise_ofFn.2 fun i j ij => an ij.le
  obtain ⟨l₁, l₂, e, h1, h2⟩ := split (fun p : PP => p.1.2) (a last).2 _ hp (fun y hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact hx i)
  have mem : ∀ i, (a i, ε i) ∈ l₁ ∨ (a i, ε i) ∈ l₂ := fun i => by
    have := mem_pair a ε i
    rw [e] at this
    exact List.mem_append.1 this
  have n1 : l₁ ≠ [] := fun q => by
    subst q
    have f : ∀ i, (a i).2 = (a last).2 := fun i => by
      rcases mem i with y | y
      · simp at y
      · exact h2 _ y
    exact hst ((f s0).trans (f t0).symm)
  have n2 : l₂ ≠ [] := fun q => by
    subst q
    rcases mem last with y | y
    · exact lt_irrefl _ (h1 _ y)
    · simp at y
  have ej : n = (l₁.map fun p => p.1.1.dim).sum + (l₂.map fun p => p.1.1.dim).sum := by
    have := sum_dim ε c
    rw [e, List.map_append, List.sum_append] at this
    exact this.symm
  obtain ⟨γ₁, a₁, ε₁, c₁, f₁⟩ := data_list (n := (l₁.map fun p => p.1.1.dim).sum) l₁ rfl
  obtain ⟨γ₂, a₂, ε₂, c₂, f₂⟩ := data_list (n := (l₂.map fun p => p.1.1.dim).sum) l₂ rfl
  have eM : Finset.univ.val.map a = Finset.univ.val.map a₁ + Finset.univ.val.map a₂ := by
    rw [mul_eq a ε, mul_eq a₁ ε₁, mul_eq a₂ ε₂, e, f₁, f₂, List.map_append]
    rfl
  have lenr : γ₁.r < m := by
    have q := congrArg List.length e
    have q1 := congrArg List.length f₁
    have q2 : 0 < l₂.length := List.length_pos_iff.2 n2
    simp only [List.length_ofFn, List.length_append] at q q1
    omega
  rw [e, List.pairwise_append] at hp
  have an₁ : Antitone fun i => (a₁ i).2 := anti_of (ε := ε₁) (by rw [f₁]; exact hp.1)
  have m₁ : ∀ i, (a₁ i, ε₁ i) ∈ l₁ := fun i => f₁ ▸ mem_pair a₁ ε₁ i
  have m₂ : ∀ i, (a₂ i, ε₂ i) ∈ l₂ := fun i => f₂ ▸ mem_pair a₂ ε₂ i
  have lt : ∀ s t, (a₂ t).2 < (a₁ s).2 := fun s t => by
    have p := h2 _ (m₂ t)
    have q := h1 _ (m₁ s)
    simp only at p q
    rw [p]; exact q
  have k₂ : ∀ s t, (a₂ s).2 = (a₂ t).2 := fun s t => (h2 _ (m₂ s)).trans (h2 _ (m₂ t)).symm
  have H₁ : H (Finset.univ.val.map a₁) := hm _ _ (eM ▸ Multiset.le_add_right _ _) hH
  have H₂ : H (Finset.univ.val.map a₂) := hm _ _ (eM ▸ Multiset.le_add_left _ _) hH
  have U₁ := ih _ lenr _ γ₁ a₁ ε₁ rfl c₁ H₁ an₁
  have S₂ := (hD _ γ₂ a₂ ε₂ c₂).2 k₂ (cst hO hF hT γ₂ a₂ ε₂ c₂ k₂ H₂)
  exact InducedModule.IsRegularModulo.lq' hL ej γ₁ a₁ ε₁ γ₂ a₂ ε₂ β a ε c₁ c₂ c an (e.trans (by rw [f₁, f₂])) lt
    (pos_sum _ n1) (pos_sum _ n2) U₁ S₂

end InducedModule.ProdUOperators

theorem InducedModule.uniqueQuotientImplication_holds : InducedModule.UniqueQuotientImplication := fun hR hL hD hF hO => by
  refine ⟨InducedModule.ProdUOperators.temperedIrreducibility_noRepeat hR, fun H hm hT n β a ε c hH h => ?_⟩
  rcases h with an | sm
  · exact InducedModule.ProdUOperators.anti hL hD hO hF hm hT _ n β a ε rfl c hH an
  · obtain ⟨β', a', e, c', an⟩ := AutomorphicComparison.exists_blocks (Finset.univ.val.map a) (fun p => p.1.dim)
      Prod.snd (fun p _ => InducedModule.ProdUOperators.dim_pos _) (InducedModule.ProdUOperators.sum_dim_eq_of_card c)
    have m : Finset.univ.val.map a = Finset.univ.val.map a' := e.trans (AutomorphicComparison.sum_sing a')
    have C' : InducedModule.Card β' a' := fun i => by convert c' i
    exact InducedModule.ProdUOperators.transp hO hF β β' a ε a' (fun _ => 0) c C' m sm
      (InducedModule.ProdUOperators.anti hL hD hO hF hm hT _ n β' a' _ rfl C' (m ▸ hH) an)

end
end
