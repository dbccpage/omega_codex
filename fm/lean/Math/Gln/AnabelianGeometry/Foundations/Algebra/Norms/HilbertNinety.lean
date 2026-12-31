import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.LocalNorms
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.Lo
section
variable {E A : Type} [Field E] [Ring A] [Algebra E A] (th : A →+* A) (s : E →+* E) {n : ℕ}
def partialNorm (x : A) (i : ℕ) : A := ((List.range i).map fun j => th^[j] x).prod
theorem partialNorm_succ₂ (x : A) (i : ℕ) : partialNorm th x (i + 1) = partialNorm th x i * th^[i] x := by simp [partialNorm, List.range_succ]
theorem partialNorm_succ_left₂ (x : A) (i : ℕ) : partialNorm th x (i + 1) = x * th (partialNorm th x i) := by
  induction i with
  | zero => simp [partialNorm]
  | succ i ih => 
    conv_rhs => rw [partialNorm_succ₂]
    rw [partialNorm_succ₂, ih, map_mul, mul_assoc, Function.iterate_succ_apply']
theorem mul_map_sum_smul_partialNorm (hs : ∀ c x, th (c • x) = s c • th x) (sn : ∀ c, s^[n] c = c) {e : A} (he : partialNorm th e n = 1) (c : E) :
    e * th (∑ i ∈ Finset.range n, s^[i] c • partialNorm th e i) = ∑ i ∈ Finset.range n, s^[i] c • partialNorm th e i := by
  have := (Finset.sum_range_succ' (fun i => s^[i] c • partialNorm th e i) n).symm.trans (Finset.sum_range_succ _ n)
  rw [he, sn] at this
  conv_rhs => rw [← add_right_cancel this]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs, partialNorm_succ_left₂, mul_smul_comm, Function.iterate_succ_apply']
theorem mul_sub_one_mem_of_sub_one_mem {J : Submodule E A} (m : ∀ x ∈ J, ∀ y ∈ J, x * y ∈ J) {x y : A} (a : x - 1 ∈ J) (b : y - 1 ∈ J) : x * y - 1 ∈ J := by
  rw [show x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) by noncomm_ring]
  exact add_mem (add_mem a b) (m _ a _ b)
theorem exists_mul_map_eq_self_of_partialNorm_eq_one (hs : ∀ c x, th (c • x) = s c • th x) (sn : ∀ c, s^[n] c = c)
    (li : ∀ w : ℕ → E, (∀ c, ∑ i ∈ Finset.range n, s^[i] c * w i = 0) → w 0 = 0)
    (J : Submodule E A) (m : ∀ x ∈ J, ∀ y ∈ J, x * y ∈ J) (t : ∀ x ∈ J, th x ∈ J) {e : A} (h : e - 1 ∈ J) (he : partialNorm th e n = 1) :
    ∃ u, u - 1 ∈ J ∧ e * th u = u := by
  have p : ∀ i, partialNorm th e i - 1 ∈ J := fun i => by
    induction i with
    | zero => simp [partialNorm]
    | succ i ih => rw [partialNorm_succ_left₂]; exact mul_sub_one_mem_of_sub_one_mem m h (by simpa using t _ ih)
  obtain ⟨c, hc⟩ := not_forall.1 (mt (li 1) one_ne_zero)
  simp only [Pi.one_apply, mul_one] at hc
  set τ := ∑ i ∈ Finset.range n, s^[i] c with e1
  have f : s τ = τ := by
    have := (Finset.sum_range_succ' (fun i => s^[i] c) n).symm.trans (Finset.sum_range_succ _ n)
    rw [sn] at this
    rw [e1, map_sum, ← add_right_cancel this]
    simp only [Function.iterate_succ_apply']
  refine ⟨τ⁻¹ • _, ?_, by rw [hs, map_inv₀, f, mul_smul_comm, mul_map_sum_smul_partialNorm th s hs sn he c]⟩
  have := J.smul_mem τ⁻¹ (J.sum_mem (t := Finset.range n) fun i _ => J.smul_mem (s^[i] c) (p i))
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at this
  rwa [← e1, inv_smul_smul₀ hc] at this
private theorem cnt {G : Type} [Group G] [Finite G] (N D : G →* G) (a : N.ker ≤ D.range) (b : N.range ≤ D.ker) : N.range = D.ker := by
  refine Subgroup.eq_of_le_of_card_ge b ?_
  have h1 := N.ker.card_mul_index
  have h2 := D.ker.card_mul_index
  rw [Subgroup.index_ker] at h1 h2
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := N.ker))
  rw [h1, ← h2, mul_comm]
  exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le a)
theorem exists_partialNorm_eq_of_fixed [Finite A] (tn : ∀ x, th^[n] x = x) (S : Submonoid A) (u : ∀ x ∈ S, IsUnit x) (c : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (t : ∀ x ∈ S, th x ∈ S) (H : ∀ e ∈ S, partialNorm th e n = 1 → ∃ u ∈ S, e * th u = u) (g) (hg : g ∈ S) (f : th g = g) :
    ∃ e ∈ S, partialNorm th e n = g := by
  letI : CommMonoid S := { S.toMonoid with mul_comm := fun x y => Subtype.ext (c _ x.2 _ y.2) }
  letI : CommGroup S := commGroupOfIsUnit fun x => isUnit_iff_exists_inv.2
    (Finite.surjective_of_injective (f := (x * ·)) (fun a b h => Subtype.ext ((u _ x.2).mul_left_cancel (congrArg Subtype.val h))) 1)
  let T : S →* S := ((th : A →* A).comp S.subtype).codRestrict S fun x => t _ x.2
  have ex : ∀ i, ∃ N : S →* S, ∀ x, (N x : A) = partialNorm th x i := fun i => by
    induction i with
    | zero => exact ⟨1, fun x => rfl⟩
    | succ i ih =>
      obtain ⟨N, h⟩ := ih
      exact ⟨MonoidHom.id S * T.comp N, fun x => by rw [partialNorm_succ_left₂, ← h]; rfl⟩
  obtain ⟨N, h⟩ := ex n
  have := cnt N (MonoidHom.id S / T) (fun x hx => by
    obtain ⟨w, hw, e⟩ := H x x.2 (by rw [← h, hx]; rfl)
    exact ⟨⟨w, hw⟩, div_eq_iff_eq_mul.2 (Subtype.ext e.symm)⟩) (by
    rintro _ ⟨x, rfl⟩
    refine div_eq_one.2 (Subtype.ext ((u _ x.2).mul_left_cancel ?_))
    change _ * (N x : A) = _ * th (N x)
    rw [c _ x.2 _ (N x).2, h, ← partialNorm_succ_left₂, partialNorm_succ₂, tn])
  obtain ⟨e, he⟩ : (⟨g, hg⟩ : S) ∈ N.range := this ▸ div_eq_one.2 (Subtype.ext f.symm)
  exact ⟨e, e.2, by rw [← h, he]⟩
end
private theorem idem {M : Type} [Monoid M] [Finite M] (x : M) : ∃ t, x ^ (t + 1) * x ^ (t + 1) = x ^ (t + 1) := by
  obtain ⟨a, b, l, h⟩ : ∃ a b : ℕ, a < b ∧ x ^ a = x ^ b := by
    obtain ⟨a, b, l, h⟩ := Finite.exists_ne_map_eq_of_infinite fun a : ℕ => x ^ a
    rcases lt_or_gt_of_ne l with l | l
    exacts [⟨a, b, l, h⟩, ⟨b, a, l, h.symm⟩]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt l
  have : ∀ m, x ^ (m * (d + 1) + a) = x ^ a := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [show (m + 1) * (d + 1) + a = m * (d + 1) + (a + d + 1) by ring, pow_add, ← h, ← pow_add, ih]
  refine ⟨a + (a * d + d), ?_⟩
  rw [← pow_add, show a + (a * d + d) + 1 + (a + (a * d + d) + 1) = (a + 1) * (d + 1) + a + (a * d + d + 1) by ring,
    pow_add, this, ← pow_add, add_assoc a]
theorem exists_isUnit_mul_apply_eq_of_norm_eq_one {E A : Type} [Field E] [CommRing A] [Algebra E A] [Finite A] [Finite E] (th : A →+* A) (s : E →+* E) {n : ℕ}
    (hs : ∀ c x, th (c • x) = s c • th x) (sn : ∀ c, s^[n] c = c)
    (li : ∀ w : ℕ → E, (∀ c, ∑ i ∈ Finset.range n, s^[i] c * w i = 0) → w 0 = 0) {e : A} (he : partialNorm th e n = 1) :
    ∃ u, IsUnit u ∧ e * th u = u := by
  have ue : IsUnit e := by
    cases n with
    | zero => exact absurd (li 1 (by simp)) one_ne_zero
    | succ n => rw [partialNorm_succ_left₂] at he; exact IsUnit.of_mul_eq_one _ he
  have key : ∀ T : Finset A, (∀ w ∈ T, e * th w = w) → ∃ u, e * th u = u ∧ ∀ m : Ideal A, m.IsPrime → u ∈ m → ∀ w ∈ T, w ∈ m := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨0, by simp, by simp⟩
    | insert w T _ ih =>
      intro h
      obtain ⟨u, hu, q⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
      obtain ⟨t, ht⟩ := idem (u, e)
      have h1 : u ^ (t + 1) * u ^ (t + 1) = u ^ (t + 1) := congrArg Prod.fst ht
      have h2 : e ^ (t + 1) = 1 := (ue.pow _).mul_left_cancel ((congrArg Prod.snd ht).trans (mul_one _).symm)
      have h3 : th u ^ (t + 1) = u ^ (t + 1) := by
        conv_rhs => rw [← hu, mul_pow, h2, one_mul]
      have hw := h w (Finset.mem_insert_self _ _)
      refine ⟨u + (1 - u ^ (t + 1)) * w, ?_, fun m pm hm => ?_⟩
      · simp only [map_add, map_mul, map_sub, map_one, map_pow, h3]
        linear_combination hu + (1 - u ^ (t + 1)) * hw
      · have um : u ∈ m := pm.mem_of_pow_mem (t + 2) (by
          convert m.mul_mem_left (u ^ (t + 1)) hm using 1
          linear_combination w * h1)
        refine Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, q m pm um⟩
        convert m.add_mem hm (m.mul_mem_left (u ^ t * w - 1) um) using 1
        ring
  have := Fintype.ofFinite A
  obtain ⟨u, hu, q⟩ := key (Finset.univ.filter fun w => e * th w = w) (by simp)
  refine ⟨u, by_contra fun nu => ?_, hu⟩
  obtain ⟨m, mm, um⟩ := exists_max_ideal_of_mem_nonunits nu
  obtain ⟨f, f1, f0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := m.restrictScalars E) (x := 1)
    ((Ideal.ne_top_iff_one m).1 mm.ne_top) inferInstance
  refine f1 (li (fun i => f (partialNorm th e i)) fun c => ?_)
  have := Submodule.mem_map_of_mem (f := f) (p := m.restrictScalars E)
    (q m mm.isPrime um _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, mul_map_sum_smul_partialNorm th s hs sn he c⟩))
  rw [f0, Submodule.mem_bot, map_sum] at this
  simpa only [map_smul, smul_eq_mul] using this
end PadicSections.G.FunctionFieldLanglands.Lo
