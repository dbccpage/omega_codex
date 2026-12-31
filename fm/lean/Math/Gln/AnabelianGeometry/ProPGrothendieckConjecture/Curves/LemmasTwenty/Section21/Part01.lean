import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.U
section
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
def ascendingInvariantsChain : ℕ → Submodule k V
  | 0 => ⊥
  | n + 1 => ⨅ g, (ascendingInvariantsChain n).comap (ρ g - 1)
theorem mem_ascendingInvariantsChain_succ {n v} : v ∈ ascendingInvariantsChain ρ (n + 1) ↔ ∀ g, ρ g v - v ∈ ascendingInvariantsChain ρ n := by simp [ascendingInvariantsChain]
theorem br_W_le_succ : ∀ n, ascendingInvariantsChain ρ n ≤ ascendingInvariantsChain ρ (n + 1)
  | 0 => bot_le
  | n + 1 => fun _ h => (mem_ascendingInvariantsChain_succ ρ).2 fun g => br_W_le_succ n ((mem_ascendingInvariantsChain_succ ρ).1 h g)
theorem br_W_le_comap (n g) : ascendingInvariantsChain ρ n ≤ (ascendingInvariantsChain ρ n).comap (ρ g) := fun v h => by
  simpa using (ascendingInvariantsChain ρ n).add_mem ((mem_ascendingInvariantsChain_succ ρ).1 (br_W_le_succ ρ n h) g) h
def chainLoweringEndomorphisms (d : ℕ) : AddSubgroup (Module.End k V) where
  carrier := {a | ∀ i, ∀ v ∈ ascendingInvariantsChain ρ i, a v ∈ ascendingInvariantsChain ρ (i - d)}
  zero_mem' := fun _ _ _ => Submodule.zero_mem _
  add_mem' := fun a b i v h => Submodule.add_mem _ (a i v h) (b i v h)
  neg_mem' := fun a i v h => Submodule.neg_mem _ (a i v h)
theorem mul_mem_chainLoweringEndomorphisms {d e f a b} (ha : a ∈ chainLoweringEndomorphisms ρ d) (hb : b ∈ chainLoweringEndomorphisms ρ e) (h : f ≤ d + e) : a * b ∈ chainLoweringEndomorphisms ρ f := fun i v m =>
  monotone_nat_of_le_succ (br_W_le_succ ρ) (by omega) (ha _ _ (hb i v m))
theorem sub_one_mem_chainLoweringEndomorphisms (g) : ρ g - 1 ∈ chainLoweringEndomorphisms ρ 1
  | 0, v, h => by rw [show v = 0 from h]; simp
  | _ + 1, _, h => (mem_ascendingInvariantsChain_succ ρ).1 h g
def deepDifferenceFunctions (B : Type) [Fintype B] [DecidableEq B] : Submonoid (Finset B → Module.End k V) where
  carrier := {f | ∃ a : Finset B → Module.End k V, (∀ T, a T ∈ chainLoweringEndomorphisms ρ T.card) ∧ ∀ S, f S = ∑ T, if T ⊆ S then a T else 0}
  one_mem' := ⟨Pi.single ∅ 1, fun T => by
    by_cases h : T = ∅
    · subst h; exact fun i v m => by simpa using m
    · simp [h], fun S => by rw [Finset.sum_eq_single ∅] <;> simp +contextual⟩
  mul_mem' := by
    rintro f f' ⟨a, ha, e⟩ ⟨b, hb, e'⟩
    refine ⟨fun U => ∑ T, ∑ T', if T ∪ T' = U then a T * b T' else 0, fun U => sum_mem fun T _ => sum_mem fun T' _ => ?_, fun S => ?_⟩
    · split_ifs with h
      · exact mul_mem_chainLoweringEndomorphisms ρ (ha T) (hb T') (h ▸ Finset.card_union_le _ _)
      · exact zero_mem _
    · have : ∀ U, (if U ⊆ S then ∑ T, ∑ T', if T ∪ T' = U then a T * b T' else 0 else 0) = ∑ T, ∑ T', if T ∪ T' = U then (if U ⊆ S then a T * b T' else 0) else 0 := fun U => by
        split_ifs <;> simp
      rw [Pi.mul_apply, e, e', Finset.sum_mul_sum, Finset.sum_congr rfl fun U _ => this U, Finset.sum_comm (s := Finset.univ) (f := fun U T => ∑ T', if T ∪ T' = U then (if U ⊆ S then a T * b T' else 0) else 0)]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T' _ => ?_
      rw [Finset.sum_ite_eq]
      by_cases h : T ⊆ S <;> by_cases h' : T' ⊆ S <;> simp [h, h', Finset.union_subset_iff]
theorem deepDifferenceFunctions_eq_one_of_card_le {B : Type} [Fintype B] [DecidableEq B] {N} (hN : ascendingInvariantsChain ρ N = ⊤) {f} (hf : f ∈ deepDifferenceFunctions ρ B) (h : ∀ S, S.card ≤ N → f S = 1) (S) : f S = 1 := by
  obtain ⟨a, ha, e⟩ := hf
  have e0 : a ∅ = 1 := by rw [← h ∅ (by simp), e, Finset.sum_eq_single ∅] <;> simp +contextual
  have z : ∀ T, T ≠ ∅ → a T = 0 := fun T => by
    induction T using Finset.strongInduction with
    | H T ih =>
      intro n
      by_cases c : T.card ≤ N
      · have := h T c
        rw [e, Finset.sum_eq_add ∅ T n.symm (fun U _ u => ?_) (by simp) (by simp)] at this
        · simpa [e0] using this
        · split_ifs with s
          · exact ih U (s.ssubset_of_ne u.2) u.1
          · rfl
      · ext v
        have := ha T N v (hN ▸ trivial)
        rwa [show N - T.card = 0 by omega] at this
  rw [e, Finset.sum_eq_single ∅] <;> simp +contextual [e0, z]
end
theorem ascendingInvariantsChain_finrank_eq_top {p : ℕ} [Fact p.Prime] {G V : Type} [Group G] [AddCommGroup V] [Module (ZMod p) V] [Finite V] (hG : IsPGroup p G) (ρ : Representation (ZMod p) G V) :
    ascendingInvariantsChain ρ (Module.finrank (ZMod p) V) = ⊤ := by
  have st : ∀ n, ascendingInvariantsChain ρ n ≠ ⊤ → ascendingInvariantsChain ρ n < ascendingInvariantsChain ρ (n + 1) := fun n h => by
    let σ := ρ.quotient (ascendingInvariantsChain ρ n) (br_W_le_comap ρ n)
    let _ : MulAction G (V ⧸ ascendingInvariantsChain ρ n) := MulAction.compHom _ σ
    have : Nontrivial (V ⧸ ascendingInvariantsChain ρ n) := Submodule.Quotient.nontrivial_iff.2 h
    have : Finite (V ⧸ ascendingInvariantsChain ρ n) := .of_surjective _ (Submodule.mkQ_surjective _)
    obtain ⟨b, hb, n0⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point (V ⧸ ascendingInvariantsChain ρ n) (a := 0)
      (by rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]; exact dvd_pow_self _ Module.finrank_pos.ne') fun g => map_zero (σ g)
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    refine lt_of_le_of_ne (br_W_le_succ ρ n) fun e => n0 ((Submodule.Quotient.mk_eq_zero _).2 ?_).symm
    rw [e]
    exact (mem_ascendingInvariantsChain_succ ρ).2 fun g => (Submodule.Quotient.eq _).1 (hb g)
  have : ∀ n, ascendingInvariantsChain ρ n = ⊤ ∨ n ≤ Module.finrank (ZMod p) (ascendingInvariantsChain ρ n) := fun n => by
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      by_cases h : ascendingInvariantsChain ρ n = ⊤
      · exact .inl (top_le_iff.1 (h ▸ br_W_le_succ ρ n))
      · exact .inr ((ih.resolve_left h).trans_lt (Submodule.finrank_lt_finrank_of_lt (st n h)))
  exact (this _).elim id fun h => Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) h)
theorem boundedLengthWords_holds : BoundedLengthWords := by
  intro p _ F _ _ _ _ _ r x _ fe G _ _ t y hG lt t0 t1 H
  classical
  let ρ : Representation (ZMod p) G (G → ZMod p) :=
    { toFun := fun g => LinearMap.funLeft _ _ (· * g)
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp [mul_assoc] }
  have fa : ∀ g, ρ g = 1 → g = 1 := fun g h => by
    have : (Pi.single 1 1 : G → ZMod p) (1 * g) = (Pi.single 1 1 : G → ZMod p) 1 := congrFun (LinearMap.congr_fun h (Pi.single 1 1)) 1
    by_contra n
    simp [n] at this
  have := Fintype.ofFinite G
  have top := ascendingInvariantsChain_finrank_eq_top hG ρ
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at top
  let M := (deepDifferenceFunctions ρ (Fin r)).comap (MonoidHom.compLeft ρ (Finset (Fin r)))
  let K : Subgroup (Finset (Fin r) → G) := { M with
    inv_mem' := fun {g} h => by
      rw [show g⁻¹ = g ^ (orderOf g - 1) by rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]]
      exact M.pow_mem h _ }
  obtain ⟨e, he⟩ := hG.exists_card_eq
  have ex : ∀ g : G, g ^ p ^ e = 1 := fun g => he ▸ pow_card_eq_one'
  have hK : IsPGroup p K := fun g => ⟨e, Subtype.ext (funext fun S => ex _)⟩
  let α : Fin (r + 2) → K := Fin.cons 1 (Fin.cons 1 fun m => ⟨fun S => if m ∈ S then t (x m.succ.succ) else 1, Pi.single ∅ 1 + Pi.single {m} (ρ (t (x m.succ.succ)) - 1), fun T => by
    refine add_mem ?_ ?_
    · by_cases h : T = ∅
      · subst h; exact fun i v m => by simpa using m
      · simp [h]
    · by_cases h : T = {m}
      · subst h; simpa using sub_one_mem_chainLoweringEndomorphisms ρ _
      · simp [h], fun S => by
    rw [Finset.sum_eq_add ∅ {m} (Finset.singleton_ne_empty m).symm (fun U _ u => by simp [u.1, u.2]) (by simp) (by simp)]
    by_cases h : m ∈ S <;> simp [h, (Finset.singleton_ne_empty m).symm]⟩)
  obtain ⟨τ, ⟨lτ, eτ⟩, -⟩ := fe.2 K hK α
  let s : Finset (Fin r) → F →* G := fun S => ((Pi.evalMonoidHom _ S).comp K.subtype).comp τ
  have ls : ∀ S, IsLocallyConstant (s S) := fun S => lτ.comp fun z : K => z.1 S
  have es : ∀ S i, s S (x i) = (α i).1 S := fun S i => congrArg (fun z : K => z.1 S) (congrFun eτ i)
  have : t = s Finset.univ := (fe.2 G hG (t ∘ x)).unique ⟨lt, rfl⟩ ⟨ls _, funext fun i => by
    rw [Function.comp_apply, es]
    refine Fin.cases t0.symm (Fin.cases t1.symm fun m => ?_) i
    simp [α]⟩
  rw [this]
  refine fa _ (deepDifferenceFunctions_eq_one_of_card_le ρ top (τ y).2 (fun S c => ?_) _)
  obtain ⟨S', hS, a, ha, hy⟩ := H S c
  have : s S y = 1 := closure_minimal (t := {z | s S z = 1}) (Subgroup.normalClosure_le_normal (N := (s S).ker) ?_) ((ls S).isClosed_fiber 1) hy
  · exact (congrArg ρ this).trans (map_one ρ)
  rintro _ (⟨m, hm, rfl⟩ | ⟨z, rfl⟩)
  · exact (es _ _).trans (by simp [α, mt (@hS m) hm])
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 (he ▸ ha))
    show s S (z ^ _) = 1
    rw [map_pow, pow_add, pow_mul, ex, one_pow]
end ProPGrothendieck.CurveTowers.T.U
