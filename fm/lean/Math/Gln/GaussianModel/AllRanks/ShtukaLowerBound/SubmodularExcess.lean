import Gln.GaussianModel.AllRanks.ShtukaLowerBound.NonincreasingFunctionsCost

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {ι κ : Type} [Finite ι] [Finite κ] {N A B : Ω.Sub ι} {K Q : Ω.Sub Unit} {Λ : ℝ} {M X : Sys Ω}

omit [Tensor Ω] in
@[simp] theorem top_pow : (⊤ : Ω.Sub Unit).pow ι = ⊤ := by ext; simp

theorem excess_top_eq_card_sub_rk (A : Ω.Sub ι) : exc ⊤ A = Nat.card ι - rk A := by simp [exc]

theorem rawHull_relImage_le {R : Ω.Sub (ι ⊕ κ)} (c : k R) (l : 0 ≤ Λ) (N A : Ω.Sub ι) : rawHull k Λ (R.relImage N) (R.relImage A) ≤ rawHull k Λ N A :=
  le_rawHull fun K m => by grw [rawHull_le l (k.relImage c m), exc_relImage_le₂, exc_relImage_le₂]; simp

def independentExcess (k : SubField Ω) (K : Ω.Sub Unit) (Λ : ℝ) (A : Ω.Sub ι) : ℝ := rawHull k Λ ⊤ (A ⊔ K.pow ι) - exc ⊤ A * rawHull k Λ ⊤ K

theorem independentExcess_perm (g) : independentExcess k (perm g K) Λ (perm g A) = independentExcess k K Λ A := by
  rw [independentExcess, independentExcess, ← unnormalisedHull_perm g Λ ⊤ K, ← unnormalisedHull_perm g Λ ⊤ (A ⊔ _)]; simp [excess_top_eq_card_sub_rk]

theorem independentExcess_copy {g} (i : Indep A K) (j : Indep A (perm g K)) : independentExcess k (perm g K) Λ A = independentExcess k K Λ A := by
  obtain ⟨S, T, s, t, d, a, b⟩ := i.exists_countable
  obtain ⟨U, a', b'⟩ := j
  obtain ⟨u, p, q⟩ := Site.exists_glue₂ (S := S ∩ U) (T := T ∩ g ⁻¹' Uᶜ) (s.mono Set.inter_subset_left) (t.mono Set.inter_subset_left) 1 g
    (d.mono Set.inter_subset_left Set.inter_subset_left)
    ((disjoint_compl_right (a := U)).mono (by simp) (Set.image_subset_iff.2 Set.inter_subset_right))
  rw [← independentExcess_perm u (K := K), On.congr (On.inter a a') p, On.congr (On.inter b (on_perm.1 b')) q, perm_one]

def excessOf (k : SubField Ω) (K : Ω.Sub Unit) (Λ : ℝ) (A : Ω.Sub ι) : ℝ := independentExcess k (perm (exists_indep A K).choose K) Λ A / exc ⊤ K

theorem excessOf_eq {g} (i : Indep A (perm g K)) : excessOf k K Λ A = independentExcess k (perm g K) Λ A / exc ⊤ K := by
  have j := (exists_indep A K).choose_spec
  rw [excessOf, ← independentExcess_copy (g := (exists_indep A K).choose * g⁻¹) i] <;> simp only [perm_mul, perm_inv_perm, j]

theorem exists_indep₂ (A : Ω.Sub ι) (B : Ω.Sub κ) {μ : Type} [Finite μ] (K : Ω.Sub μ) : ∃ g, Indep A (perm g K) ∧ Indep B (perm g K) := by
  obtain ⟨S, s, a, b⟩ := Site.exists_large ((eventually_on A).and (eventually_on B))
  exact (exists_on_compl s K).imp fun _ o => ⟨On.indep_compl a o, On.indep_compl b o⟩

theorem independentExcess_submodular (l : 0 ≤ Λ) (i : Indep A K) (j : Indep B K) :
    independentExcess k K Λ (A ⊔ B) + independentExcess k K Λ (A ⊓ B) ≤ independentExcess k K Λ A + independentExcess k K Λ B := by
  have s := unnormalisedHull_submodular (k := k) l ⊤ (A ⊔ K.pow ι) ⊤ (B ⊔ K.pow ι)
  rw [← inf_sup_pow i j, ← sup_sup_distrib_right, sup_idem, inf_idem] at s
  simp only [independentExcess, excess_top_eq_card_sub_rk]
  linear_combination s + rawHull k Λ ⊤ K * rk_sup_add_inf A B

theorem excessOf_le_add (l : 0 ≤ Λ) (A B : Ω.Sub ι) : excessOf k K Λ A ≤ excessOf k K Λ B + Λ * dist A B := by
  obtain ⟨g, i, j⟩ := exists_indep₂ A B K
  rw [excessOf_eq i, excessOf_eq j]
  obtain z | p := (exc_nonneg ⊤ K).eq_or_lt
  · simp only [← z, div_zero]; positivity
  have u := unnormalisedHull_le_add_kernel (k := k) l ⊤ (A ⊔ (perm g K).pow ι) (B ⊔ (perm g K).pow ι)
  have v := unnormalisedHull_le_mul (A := perm g K) k.top l
  rw [excess_sup_pow₂ j i] at u
  rw [div_add' _ _ _ p.ne', div_le_div_iff_of_pos_right p, dist_eq_excess_add_excess]
  simp only [independentExcess, excess_top_eq_card_sub_rk, Emb.rk_eq, Nat.card_unique, Nat.cast_one] at u v ⊢
  linarith [mul_le_mul_of_nonneg_left v (exc_nonneg A B), mul_le_mul_of_nonneg_right (rk_le_rk_add_excess A B) (unnormalisedHull_nonneg (k := k) (N := ⊤) (A := perm g K) l)]

variable [Complete Ω]

theorem rawHull_inf_pow_le (l : 0 ≤ Λ) (n : k N) (q : k Q) (i : Indep N Q) (j : Indep A Q) : rawHull k Λ (N ⊓ Q.pow ι) A ≤ rk Q * rawHull k Λ N A := by
  have m := isMinimiser n l A
  have o := indep_minimiser (k := k) l i j
  grw [rawHull_le l (k.inf m.mem (k.pow q)), excess_inf_pow₃ i o, excess_mono₃ le_rfl (inf_le_left (a := A) (b := Q.pow ι)), excess_inf_pow₃ o j, m.eq]
  exact le_of_eq (by ring)

theorem rawHull_pow_le (l : 0 ≤ Λ) (n : k N) (i : Indep N K) (A) : rawHull k Λ N (A ⊔ K.pow ι) ≤ rk N * rawHull k Λ ⊤ K := by
  have m := isMinimiser k.top l K
  have o := (indep_minimiser (k := k) l Indep.top_left i.symm).symm
  grw [rawHull_le l (k.inf n (k.pow m.mem)), excess_self_inf₃, exc_pow_eq_rk_mul_one_sub o, excess_mono₃ le_rfl (show N ⊓ K.pow ι ≤ A ⊔ K.pow ι by order),
    exc_inf_pow_eq_rk_mul o i, m.eq, excess_top_eq_card_sub_rk]
  exact le_of_eq (by simp; ring)

variable (r : k.Rich) (l : 0 ≤ Λ)
include r l

theorem le_rawHull_pow (n : k N) (i : Indep N K) (j : Indep A K) : exc N A * rawHull k Λ ⊤ K ≤ rawHull k Λ N (A ⊔ K.pow ι) := by
  obtain e | _ := isEmpty_or_nonempty ι
  · rw [excess_eq_zero₂.2 fun x _ => Subsingleton.elim 0 x ▸ zero_mem A, zero_mul]; exact unnormalisedHull_nonneg l
  obtain ⟨S, s, oN, oA, oK⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on K)))
  obtain ⟨Φ, p, m, o⟩ := exists_packing r ι s
  have iN := On.indep_compl oN o
  have iA := On.indep_compl oA o
  have iK := On.indep_compl oK o
  have e (X : Ω.Sub ι) : pack Φ X = Φ.relImage X := by rw [pack, relImage, inf_comm]
  have u := (rawHull_relImage_le m l ..).trans (rawHull_inf_pow_le (A := A ⊔ K.pow ι) l n (k.packBase m) iN.base (Indep.base (by indep)))
  rw [← e, ← e, p.packs.pack_inf_base, p.packs.pack_sup iA.base (Indep.base (by indep)), p.packs.pack_pow iK.symm, pow_unit, p.rk_base] at u
  obtain ⟨T, a, b⟩ := Indep.exists_common (X := fun _ : Unit => K) (Y := ![pack Φ N, pack Φ A]) fun _ =>
    Fin.forall_fin_two.2 ⟨Indep.symm ((Apart K).pack iK.symm i), Indep.symm ((Apart K).pack iK.symm j)⟩
  have v := le_unnormalisedHull_inf_sup (M := pack Φ N) (B := pack Φ A) r l k.top (k.pack m n) (Class.top _) (a ()) (b 0) (b 1)
  rw [top_inf_eq, sup_comm, p.excess_pack_eq_div_card iN iA] at v
  have c : (0 : ℝ) < (Nat.card ι : ℝ)⁻¹ := by simpa using Nat.card_pos
  exact le_of_mul_le_mul_left (by linear_combination u + v) c

theorem independentExcess_nonneg (i : Indep A K) : 0 ≤ independentExcess k K Λ A := sub_nonneg.2 (le_rawHull_pow r l k.top Indep.top_left i)

theorem rawHull_eq_add_excess (n : k N) (i : Indep N K) (j : Indep A K) : rawHull k Λ N (A ⊔ K.pow ι) = exc N A * rawHull k Λ ⊤ K + independentExcess k K Λ (N ⊓ A) := by
  obtain ⟨E, e, o, c⟩ := exists_compl_indep r n i.symm
  have u := unnormalisedHull_add_quot n l le_top (N ⊓ A ⊔ K.pow ι)
  have v := unnormalisedHull_sup_le (k := k) l N E (N ⊓ A ⊔ K.pow ι)
  have w := rk_sup_add_inf N E
  have x := le_rawHull_pow r l k.top Indep.top_left i
  have y := rawHull_pow_le l e o.symm (N ⊓ A)
  rw [unnormalisedHull_congr n l (A' := N ⊓ A ⊔ K.pow ι) (by rw [inf_sup_pow i j, ← inf_assoc, inf_sup_self])]
  rw [sup_right_comm, sup_of_le_right (inf_le_left : N ⊓ A ≤ N)] at u
  simp only [c.sup_eq_top, c.inf_eq_bot, rk_bot, rk_top, independentExcess, excess_top_eq_card_sub_rk] at v w x ⊢
  rw [excess_eq_rank_sub_rank_inf₂]
  apply le_antisymm
  · linear_combination u + x
  · linear_combination v + y - rawHull k Λ ⊤ K * w

theorem independentExcess_const (n : k N) (i : Indep N K) : independentExcess k K Λ N = 0 := by
  simpa [unnormalisedHull_eq_zero n l le_sup_left] using (rawHull_eq_add_excess r l n i i).symm

theorem independentExcess_inf_le (i : Indep A K) (j : Indep B K) : independentExcess k K Λ (A ⊓ B) ≤ independentExcess k K Λ A + independentExcess k K Λ B := by
  linarith [independentExcess_submodular (k := k) l i j, independentExcess_nonneg r l (i.sup_left j)]

variable (K) in
@[simps] def excessCostFunctional : Cost k where
  toFun := excessOf k K Λ
  const {_ _ A} a := by obtain ⟨g, i⟩ := exists_indep A K; rw [excessOf_eq i, independentExcess_const r l a i, zero_div]
  inf_le A B := by
    obtain ⟨g, i, j⟩ := exists_indep₂ A B K
    rw [excessOf_eq i, excessOf_eq j, excessOf_eq (i.inf_left j), ← add_div]
    exact div_le_div_of_nonneg_right (independentExcess_inf_le r l i j) (exc_nonneg ..)
  perm_eq u A := by
    obtain ⟨g, i⟩ := exists_indep A K
    rw [excessOf_eq i, excessOf_eq (g := u * g) (perm_mul u g K ▸ i.perm u), perm_mul, independentExcess_perm]
  comap_le {ι _ _ _} f A := by
    obtain ⟨g, i⟩ := exists_indep A K
    rw [excessOf_eq i, excessOf_eq (g := g) (by indep)]
    refine div_le_div_of_nonneg_right ?_ (exc_nonneg ..)
    generalize perm g K = K at i
    have j : Indep (map f ⊤) K := by indep
    have u := rawHull_relImage_le (k.relSymm (k.relOfMat (f := f))) l (map f ⊤) (A ⊔ K.pow ι)
    simp only [relImage_relSymm, relPreimage_relOfMat, comap_map, top_sup_eq, comap_sup_pow i, rawHull_eq_add_excess r l (k.map k.top) j i] at u
    rw [independentExcess, excess_top_eq_card_sub_rk, rk_comap]
    linarith [independentExcess_inf_le r l j i, independentExcess_const r l (k.map k.top) j]
  map_le {ι κ _ _} f A := by
    obtain ⟨g, i⟩ := exists_indep A K
    rw [excessOf_eq i, excessOf_eq (g := g) (by indep)]
    refine div_le_div_of_nonneg_right ?_ (exc_nonneg ..)
    generalize perm g K = K at i
    have j : Indep (ker f) K := by indep
    have u := rawHull_relImage_le (k.relOfMat (f := f)) l ⊤ (A ⊔ ker f ⊔ K.pow ι)
    have le : (A ⊔ ker f ⊔ K.pow ι).map f ≤ A.map f ⊔ K.pow κ := by rw [map_le_iff, comap_sup_pow (by indep), comap_map]
    have v := rawHull_eq_add_excess r l (N := map f ⊤) (A := A.map f) (K := K) (k.map k.top) (by indep) (by indep)
    have w := rawHull_eq_add_excess r l k.top Indep.top_left (i.sup_left j)
    have e : exc ⊤ (A ⊔ ker f) = exc (map f ⊤) (A.map f) := by rw [← comap_map, excess_top_eq_card_sub_rk, rk_comap, sub_sub_cancel]
    simp only [relImage_relOfMat, top_inf_eq, e, inf_eq_right.2 (map_mono f le_top)] at u v w
    linarith [unnormalisedHull_mono (k := k) (N := map f ⊤) l le_rfl le_rfl le, independentExcess_submodular (k := k) l i j, independentExcess_nonneg r l (i.inf_left j),
      independentExcess_const r l (k.comap k.bot) j]
  inf_pow_le {ι _ A Q} q o := by
    obtain ⟨g, i, j⟩ := exists_indep₂ A Q K
    rw [excessOf_eq i, excessOf_eq (g := g) (by indep), ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (exc_nonneg ..)
    generalize perm g K = K at i j
    have j' := j.symm
    have u := rawHull_inf_pow_le (A := A ⊔ K.pow ι) l k.top q Indep.top_left (by indep)
    rw [top_inf_eq, rawHull_eq_add_excess r l (k.pow q) (by indep) i, excess_eq_rank_sub_rank_inf₂, inf_comm, rk_inf_pow o, rk_pow] at u
    conv_rhs => rw [independentExcess, excess_top_eq_card_sub_rk]
    linarith

omit l in
theorem exists_full (m : k M.source) : ∃ K, exc ⊤ K = M.rank ∧ (∀ h : Cost k, h K ≤ h (M.source ⊓ M.kernel)) ∧
    ∀ (X : Sys Ω) Λ, k X.source → 0 ≤ Λ → (X * M).raw k Λ = (X * sys ⊤ K).raw k Λ := by
  obtain ⟨E, e, c⟩ := r.exists_isCompl (le_baseConstantPart m)
  have i : M.source ⊓ (M.source ⊓ M.kernel ⊔ E) = M.source ⊓ M.kernel := by
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_left, c.symm.inf_eq_bot, sup_bot_eq]
  refine ⟨M.source ⊓ M.kernel ⊔ E, ?_, fun h => by grw [h.sup_le, h.const e, add_zero], fun X Λ x l => ?_⟩
  · rw [Sys.rank, ← excess_self_inf₃ M.source M.kernel]
    conv_rhs => rw [← i, excess_self_inf₃, exc, sup_left_comm, c.sup_eq_top]
    simp [exc]
  conv_lhs => rw [← M.sys_source]
  rw [mul_comm X, mul_comm X, ← Sys.unnormalizedHull_mul_congr m x l i]
  refine (Sys.unnormalizedHull_mul_mono l le_top le_rfl X).antisymm ?_
  obtain ⟨P, B, S, a, b, d, -, p, q, rfl⟩ := X.exists_apart₄ M.source E (M.source ⊓ M.kernel ⊔ E) E
  rw [sys_mul a d p q, sys_mul (Class.top _) d p q, ← c.sup_eq_top, (On.indep_compl a p).sup_inf (On.indep_compl b p),
    Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, unnormalisedHull_sup_of_le (k.inf e (Sys.source_mem_sys.1 x)) l (by order)]

variable (M) in
omit l in
def full (k : SubField Ω) : Ω.Sub Unit := Classical.epsilon fun K => exc ⊤ K = M.rank ∧ (∀ h : Cost k, h K ≤ h (M.source ⊓ M.kernel)) ∧
  ∀ (X : Sys Ω) Λ, k X.source → 0 ≤ Λ → (X * M).raw k Λ = (X * sys ⊤ K).raw k Λ

omit l in
theorem rankExcess_top_full (m : M.Over k F) : exc ⊤ (full M k) = M.rank := (Classical.epsilon_spec (exists_full r m.source)).1

omit l in
theorem cost_apply_full_le_sys_mul_rank (m : M.Over k F) (h : Cost k) : h (full M k) ≤ h.sys M * M.rank := by
  rw [Cost.sys, div_mul_cancel₀ _ m.pos.ne']; exact (Classical.epsilon_spec (exists_full r m.source)).2.1 h

theorem raw_mul_eq_raw_mul_sys_full (m : M.Over k F) (x : k X.source) : (X * M).raw k Λ = (X * sys ⊤ (full M k)).raw k Λ :=
  (Classical.epsilon_spec (exists_full r m.source)).2.2 X Λ x l

theorem rawHull_full (m : M.Over k F) : rawHull k Λ ⊤ (full M k) = M.rank * M.hull k Λ := by
  simpa [m.raw_eq_rank_mul_hull] using (raw_mul_eq_raw_mul_sys_full r l m (Sys.Over.one (F := F)).source).symm

variable (M) in
def excess : Cost k := excessCostFunctional (full M k) r l

theorem hull_mul_eq {F'} (x : X.Over k F') (m : M.Over k F) : (X * M).hull k Λ = M.hull k Λ + (excess M r l).sys X := by
  obtain ⟨N, A, S, o, -, -, -, n, a, rfl⟩ := X.exists_apart₄ (full M k) ⊤ ⊤ ⊤
  obtain ⟨c, -, p⟩ := Sys.over_sys.1 x
  have u := rawHull_eq_add_excess r l c (On.indep_compl o n).symm (On.indep_compl o a).symm
  have q := m.pos
  rw [pow_unit, rawHull_full r l m] at u
  rw [Sys.hull_eq_div, raw_mul_eq_raw_mul_sys_full r l m x.source, Sys.rank_mul, mul_comm (sys N A), sys_mul (Class.top _) o n a, Sys.raw_sys_eq_unnormalisedHull, top_inf_eq, sup_comm, u, Cost.sys_sys,
    excess, excessCostFunctional_toFun, excessOf_eq (g := 1) (by rw [perm_one]; sites), perm_one, rankExcess_top_full r m, Sys.rank_sys]
  field_simp

theorem excess_le_add (A B : Ω.Sub ι) : excess M r l A ≤ excess M r l B + Λ * dist A B := excessOf_le_add l A B

theorem excess_submodular (A B : Ω.Sub ι) : excess M r l (A ⊔ B) + excess M r l (A ⊓ B) ≤ excess M r l A + excess M r l B := by
  obtain ⟨g, i, j⟩ := exists_indep₂ A B (full M k)
  simp only [excess, excessCostFunctional_toFun, excessOf_eq i, excessOf_eq j, excessOf_eq (i.inf_left j), excessOf_eq (i.sup_left j), ← add_div]
  exact div_le_div_of_nonneg_right (independentExcess_submodular l i j) (exc_nonneg ..)

end Grand.Lower
