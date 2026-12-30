import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.FrobeniusReciprocity
noncomputable section
namespace ArtinSoluble.X.CyclicBaseChange₂.BaseChangeParameter₂
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction LocalLanglandsCorrespondence LocalLanglandsCorrespondence.ga Finset
open scoped Classical
variable {x y : Pt} {μ : x.Kˣ →* ℂˣ} {d n m : ℕ} {θ φ : G → ℂ} {M N : Multiset (G → ℂ)}

variable (x θ M) in
structure Parts : Prop where
  irr : ∀ φ ∈ M, ∃ n, IrC x n φ
  eq : M.sum = θ

theorem exists_parts (h : IC x n θ) : ∃ M, Parts x θ M := let ⟨_, k, e, _⟩ := exists_irred_decomposition_of_isWeilChar h; ⟨_, Multiset.forall_mem_map_iff.2 fun a m => ⟨_, k a m⟩, e⟩

namespace Parts
theorem ic (h : Parts x θ M) : ∃ n, IC x n θ := h.eq ▸ exists_ic_multiset_sum _ fun φ m => (h.irr φ m).imp fun _ => ic_of_irC
theorem single (h : IrC x n θ) : Parts x θ {θ} := ⟨by simpa using ⟨_, h⟩, by simp⟩
theorem add (h : Parts x θ M) (k : Parts x φ N) : Parts x (θ + φ) (M + N) :=
  ⟨fun a m => (Multiset.mem_add.1 m).elim (h.irr a) (k.irr a), by simp [h.eq, k.eq]⟩
theorem sum {ι : Type} (s : Finset ι) {f : ι → G → ℂ} {M : ι → _} (h : ∀ i, Parts x (f i) (M i)) : Parts x (∑ i ∈ s, f i) (∑ i ∈ s, M i) :=
  sum_hom_rel (r := Parts x) ⟨by simp, rfl⟩ fun i _ _ => (h i).add
theorem split (h : Parts x θ M) (l : N ≤ M) : ∃ n φ, IC x n φ ∧ θ = N.sum + φ := by
  obtain ⟨R, rfl⟩ := exists_add_of_le l
  exact (ic (M := R) ⟨fun a m => h.irr a (by simp [m]), rfl⟩).imp fun _ k => ⟨_, k, by simp [← h.eq]⟩

theorem count (h : Parts x θ M) (k : IrC x n φ) : m1 x (θ * dv φ) = M.count φ := by
  rw [← h.eq, ← M.map_id', ← Multiset.sum_map_mul_right, m1_multiset_sum _ (Multiset.forall_mem_map_iff.2 fun a m =>
    ⟨_, isWeilChar_mul (ic_of_irC (h.irr a m).choose_spec) (ic_of_irC (irC_dv_of_irC k))⟩), Multiset.map_map,
    Multiset.sum_map_eq_nsmul_single φ fun a ne m => by simp [trivialMult_irred_mul_dual (h.irr a m).choose_spec k, ne]]
  simp [trivialMult_irred_mul_dual k k]

theorem unique (h : Parts x θ M) (k : Parts x φ N) (e : θ = φ) : M = N := Multiset.ext' fun a => by
  by_cases i : ∃ n, IrC x n a
  · rw [← h.count i.choose_spec, e, k.count i.choose_spec]
  · simp [mt (h.irr a) i, mt (k.irr a) i]

theorem pair (h : Parts x θ M) (k : Parts x φ N) : m1 x (θ * dv φ) = ∑ a ∈ N.toFinset, N.count a • M.count a := by
  rw [← k.eq, show dv N.sum = (N.map dv).sum from map_multiset_sum (AddMonoidHom.mk' dv fun _ _ => rfl) N, ← Multiset.sum_map_mul_left,
    m1_multiset_sum _ (Multiset.forall_mem_map_iff.2 fun a m => ⟨_, isWeilChar_mul h.ic.choose_spec (ic_of_irC (irC_dv_of_irC (k.irr a m).choose_spec))⟩), Multiset.map_map, ← sum_multiset_map_count]
  exact congrArg _ (Multiset.map_congr rfl fun a m => h.count (k.irr a m).choose_spec)
end Parts

def precompConj (t : G) : (G → ℂ) →+ G → ℂ := .mk' (fun θ g => θ (t⁻¹ * g * t)) fun _ _ => rfl

namespace Step
variable (S : Step x y μ d) {t : G}
include S

theorem conj_mem_weilGroup_iff (ht : t ∈ x.W) (g) : t⁻¹ * g * t ∈ y.W ↔ g ∈ y.W := by
  by_cases m : g ∈ x.W
  · exact (conj_mem (μ.comp (weilReciprocityMap x)) S.ker ht m).trans (S.ker _)
  · rw [WeilDeligneTheory.E.memW S.le, WeilDeligneTheory.E.memW S.le, mul_mem_cancel_right ht, mul_mem_cancel_left (inv_mem ht)]; simp [m]

theorem irreducible_precompConj (ht : t ∈ x.W) (h : IrC y n φ) : IrC y n (precompConj t φ) := by
  obtain ⟨ρ, ⟨N, hN, a⟩, i, rfl⟩ := h
  obtain ⟨M, m1, m2, m3, m4⟩ := exists_normal_gal_le_gal hN y.fd
  let f : y.W →* y.W := .mk' (fun g => ⟨_, (S.conj_mem_weilGroup_iff ht g).2 g.2⟩) fun _ _ => Subtype.ext (by simp [mul_assoc])
  refine ⟨ρ.comp f, ⟨M, m1, fun g u v => a _ ⟨?_, m4 (m2.conj_mem' _ v t)⟩ (m3 (m2.conj_mem' _ v t))⟩,
    i.comp f fun g => ⟨⟨_, (S.conj_mem_weilGroup_iff (inv_mem ht) g).2 g.2⟩, Subtype.ext (by simp [f, mul_assoc])⟩, funext fun g => by simp [WeilDeligneTheory.ch, precompConj, subgroupExtendByZero₃, S.conj_mem_weilGroup_iff ht, f]⟩
  show t⁻¹ * g * t ∈ Ine y.P
  have e := mem_Dec.1 ((weil.le x).2 ht).1
  rw [S.le.2] at e; rw [← AutomorphyLiftingStatement.mem_Ine_smul, e]; exact u.1

theorem count_precompConj (ht : t ∈ x.W) (h : Parts y θ M) (e : precompConj t θ = θ) (φ) : M.count (precompConj t φ) = M.count φ := by
  rw [← M.count_map_eq_count' (precompConj t) (fun a b e => funext fun g => by simpa [precompConj, mul_assoc] using congrFun e (t * g * t⁻¹)) φ,
    Parts.unique (M := M.map (precompConj t)) ⟨Multiset.forall_mem_map_iff.2 fun a m => (h.irr a m).imp fun _ => S.irreducible_precompConj ht, by rw [← map_multiset_sum, h.eq]⟩ h e]

theorem orbit (h : IrC x n θ) (p : Parts y (restrictConjCharacter y.W 1 θ) M) {a b} (ha : a ∈ M) (hb : b ∈ M) : ∃ t ∈ x.W, b = precompConj t a := by
  obtain ⟨_, -, -, -, fi, -⟩ := (weil.sub x y S.le).2
  obtain ⟨T, _, r, hr⟩ := exists_reps x.W y.W fi
  have := (hr.ex 1 (one_mem _)).nonempty
  have ind := fun {n θ} (h : IC y n θ) => exists_parts (IsSmoothCharacterBounded.ind weil S.le (isWeilCharacter_iff.1 h)).isWeilCharacter₂
  have eq := fun {n θ} (h : IC y n θ) {g} (m : g ∈ x.W) => induceCharacter_eq_sum hr θ (fun u _ hu g => ClassFieldsTheory.X.cls h hu g) m
  obtain ⟨_, ia⟩ := p.irr a ha
  obtain ⟨_, c, ic, e⟩ := p.split (Multiset.singleton_le.2 ha)
  rw [Multiset.sum_singleton] at e
  obtain ⟨A, pa⟩ := ind (ic_of_irC ia)
  obtain ⟨B, pc⟩ := ind ic
  have up := (Parts.sum (range d) fun _ => pa.add pc).unique (.sum ((univ : Finset T) ×ˢ range d) fun j => .single (isIrredWeilChar_mul_of_dim_one h (S.ic j.2))) (by
    ext g
    by_cases m : g ∈ x.W; swap
    · simp [induceCharacter, chQ, subgroupExtendByZero_of_not_mem _ m]
    simp only [Finset.sum_apply, Pi.add_apply, eq (ic_of_irC ia) m, eq ic m, sum_product, ← sum_add_distrib, show ∀ g, a g + c g = _ from congrFun e.symm]
    by_cases o : μ (weilReciprocityMap x ⟨g, m⟩) = 1
    · simp [restrictConjCharacter, chQ, subgroupExtendByZero₃, S.conj_mem_weilGroup_iff (hr.mem _), (S.ker _).1 o, m, o, fun t => ClassFieldsTheory.X.cls (ic_of_irC h) (hr.mem t) g, mul_left_comm]
    · simp [restrictConjCharacter, chQ, subgroupExtendByZero₃, S.conj_mem_weilGroup_iff (hr.mem _), mt (S.ker _).2 o, m, o, ← mul_sum, geom_sum_eq, S.pow])
  have down : restrictConjCharacter y.W 1 (induceCharacter x.W y.W a) = ∑ t, precompConj (r t) a := funext fun g => by
    by_cases m : g ∈ y.W
    · simp [restrictConjCharacter, subgroupExtendByZero₃, m, eq (ic_of_irC ia) ((WeilDeligneTheory.E.memW S.le).1 m).1, precompConj]
    · obtain ⟨ρ, -, -, rfl⟩ := ia; simp [restrictConjCharacter, subgroupExtendByZero₃, m, precompConj, WeilDeligneTheory.ch, S.conj_mem_weilGroup_iff (hr.mem _)]
  have q := Parts.sum univ fun t => .single (S.irreducible_precompConj (hr.mem t) ia)
  obtain ⟨Φ, m⟩ := Multiset.exists_mem_of_ne_zero (s := A) fun z => by
    simpa using q.unique (N := 0) ⟨by simp, rfl⟩ (by rw [← down, ← pa.eq, z]; exact res_zero _)
  obtain ⟨j, -, k⟩ := Multiset.mem_sum.1 (Multiset.mem_of_le up.le (Multiset.mem_sum.2 ⟨0, mem_range.2 S.pos, Multiset.mem_add.2 (.inl m)⟩))
  obtain ⟨_, c, ic, e⟩ := pa.split (Multiset.singleton_le.2 m)
  rw [e, Multiset.sum_singleton, Multiset.mem_singleton.1 k, res_add, S.res] at down
  obtain ⟨t, -, k⟩ := Multiset.mem_sum.1 (Multiset.mem_of_le ((p.add (exists_parts (isWeilChar_restrict S.le ic)).choose_spec).unique q down).le (Multiset.mem_add.2 (.inl hb)))
  exact ⟨_, hr.mem t, Multiset.mem_singleton.1 k⟩

theorem norm_dvd (h : IrC x n θ) : m1 y (restrictConjCharacter y.W 1 θ * dv (restrictConjCharacter y.W 1 θ)) ∣ d := by
  have it (j : ℕ) : θ * chQ x (μ ^ j) = (· * chQ x μ)^[j] θ := by
    obtain ⟨ρ, -, -, rfl⟩ := h; ext g; by_cases m : g ∈ x.W <;> simp [chQ, WeilDeligneTheory.ch, subgroupExtendByZero₃, m]
  obtain ⟨e, he⟩ : ∃ e, ∀ j : ℕ, θ * chQ x (μ ^ j) = θ ↔ e ∣ j := ⟨Function.minimalPeriod (· * chQ x μ) θ, fun j => by
    rw [it]; exact Function.isPeriodicPt_iff_minimalPeriod_dvd⟩
  have ed := (he d).1 (by rw [show μ ^ d = 1 from MonoidHom.ext fun a => Units.ext (S.pow a), mul_reciprocityChar_one (ic_of_irC h)])
  rw [← restrict_dualCharacter, ← res_mul, S.frob (isWeilChar_mul (ic_of_irC h) (ic_of_irC (irC_dv_of_irC h)))]
  simp only [mul_right_comm θ (dv θ), trivialMult_irred_mul_dual (isIrredWeilChar_mul_of_dim_one h (S.ic _)) h, he, ← card_filter, ← Nat.modEq_zero_iff_dvd (n := e)]
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (Nat.pos_of_dvd_of_pos ed S.pos)]
  simpa [Nat.mod_eq_zero_of_dvd ed] using Nat.div_dvd_of_dvd ed

theorem clifford (hd : d.Prime) (h : IrC x n θ) (k : IC y m φ) (inv : ∀ t ∈ x.W, precompConj t φ = φ) (ne : m1 y (φ * dv (restrictConjCharacter y.W 1 θ)) ≠ 0) :
    ∃ m ψ, IC y m ψ ∧ φ = restrictConjCharacter y.W 1 θ + ψ := by
  obtain ⟨M, p⟩ := exists_parts (isWeilChar_restrict S.le (ic_of_irC h))
  obtain ⟨N, q⟩ := exists_parts k
  obtain ⟨a, ha, ne⟩ := exists_ne_zero_of_sum_ne_zero (q.pair p ▸ ne)
  have c (b) (hb : b ∈ M.toFinset) : M.count b = M.count a ∧ N.count b = N.count a := by
    obtain ⟨t, ht, rfl⟩ := S.orbit h p (Multiset.mem_toFinset.1 ha) (Multiset.mem_toFinset.1 hb)
    exact ⟨S.count_precompConj ht p (funext fun g => by simp [precompConj, restrictConjCharacter, subgroupExtendByZero₃, S.conj_mem_weilGroup_iff ht, ClassFieldsTheory.X.cls (ic_of_irC h) ht]) a, S.count_precompConj ht q (inv t ht) a⟩
  have one := Nat.isUnit_iff.1 (hd.squarefree (M.count a) (dvd_trans (p.pair p ▸ dvd_sum fun b hb => by rw [(c b hb).1]; rfl) (S.norm_dvd h)))
  refine p.eq ▸ q.split (Multiset.le_iff_count.2 fun b => ?_)
  by_cases hb : b ∈ M
  · have := c b (Multiset.mem_toFinset.2 hb); rw [one, one_smul] at ne; omega
  · simp [hb]

end ArtinSoluble.X.CyclicBaseChange₂.BaseChangeParameter₂.Step
