import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.TorusRationalValues

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Set

variable {k F₀ K L F E ι : Type} [OpField k] [OpField F₀] [OpField K] [OpField L] [OpField F] [Consts k F₀] [Consts L F] [AddCommGroup E]

theorem exists_shift {S T : Finset E} {p : K} (π : Mx.Packing p S) (full : ∑ i, π.inj i * π.proj i = 1) (sub : T ⊆ S) {a} (h : ∀ t ∈ T, a + t ∈ S) :
    ∃ Φ, ∀ (c : K →+* F) (u : E → F) (ω), (∀ a b, u (a + b) = u a * u b) → error c ω (∑ i : S, u i * c (π.proj i)) (u a) Φ ≤ (S.card - T.card) * ‖p‖ := by
  classical
  refine ⟨∑ t : T, π.inj ⟨_, h t t.2⟩ * π.proj ⟨t, sub t.2⟩, fun c u ω add => le_of_eq_of_le (congrArg (weight c ω) ?_)
    ((weight_const (c := c) (ω := ω) (v := u a * ∑ i : S, u i * c (π.proj i)) (∑ t : ↥(S \ T), π.inj ⟨t, Finset.sdiff_subset t.2⟩ * π.proj ⟨t, Finset.sdiff_subset t.2⟩)).trans ?_)⟩
  · have pick (i j) : (∑ i : S, u i * c (π.proj i)) * c (π.inj i * π.proj j) = u i * c (π.proj j) := by
      rw [Finset.sum_mul, Fintype.sum_eq_single i fun l o => by rw [mul_assoc, ← map_mul, ← mul_assoc, π.proj_inj_of_ne o]; simp, mul_assoc, ← map_mul, ← mul_assoc, π.proj_inj]; simp [π.mul_proj]
    let f (t : E) := if m : t ∈ S then u (a + t) * c (π.proj ⟨t, m⟩) else 0
    have sum {A : Finset E} (l : A ⊆ S) : ∑ t : A, u (a + t) * c (π.proj ⟨t, l t.2⟩) = ∑ t ∈ A, f t := A.sum_coe_sort f ▸ Finset.sum_congr rfl fun t _ => by simp [f, l t.2]
    rw [map_sum, map_sum, mul_assoc, Finset.mul_sum _ _ (Finset.sum ..), Finset.mul_sum _ _ (Finset.sum ..)]
    simp only [pick]
    simp only [Finset.mul_sum, ← mul_assoc, ← add]
    rw [sum le_rfl, sum sub, sum Finset.sdiff_subset, Finset.sum_sdiff_eq_sub sub]
  refine (norm_sum_le_of_le _ (n := fun _ => ‖p‖) fun t _ => by grw [rank_mul_le_right, ← π.mul_proj, rank_mul_le_left]).trans ?_
  simp [Finset.card_sdiff_of_subset sub, Nat.cast_sub (Finset.card_le_card sub)]

theorem Product.exists_twist [Serves L F] (T : Product k F₀ L F ι) (add : ∀ a b, T.z (a + b) = T.z a * T.z b) (c : AddChar T.E L) :
    ∃ θ : F →+* F, (∀ a ∈ field (range (emb L F) ∪ ⋃ i, range (T.f i)), θ a = ev a) ∧ ∀ w, θ (T.z w) = T.z w * od (emb L F (c w)) := by
  classical
  obtain ⟨K, _, j, e⟩ := exists_subfield (s := range (emb L F) ∪ ⋃ i, range (T.f i)) _ (swaps_range L F) (subset_union_left.trans (subset_field _))
    (by rintro g _ (⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, a, rfl⟩); exacts [.inl ⟨g • a, map_smul ..⟩, .inr (mem_iUnion.2 ⟨i, g • a, map_smul ..⟩)])
  have fixed (a) : T.Δ (j a) = .diag late (j a) := field_le (isSub_eq T.Δ.toRingHom (UltraPower.diag late).toRingHom)
    (union_subset (range_subset_iff.2 T.Δ_base) (iUnion_subset fun i => range_subset_iff.2 (T.Δ_factor i))) (e.le ⟨a, rfl⟩)
  let I := Finset T.E × Finset {A : Set Site // A.Countable} × ℕ
  choose A S pos card sum using fun i : I => Cover.Model.exists_folner (insert 0 i.1) (lt_add_of_pos_right 1 (Nat.one_div_pos_of_nat (n := i.2.2)))
  have sub (i) : A i ⊆ S i := fun t m => by simpa using sum i 0 (by simp) t m
  have n0 (i) : 0 < (S i).card := lt_of_lt_of_le (mod_cast pos i) (Finset.card_le_card (sub i))
  have (i : I) : ∃ (p : K) (π : Mx.Packing p (S i)), ‖p‖ = ((S i).card : ℝ)⁻¹ ∧ ∑ l, π.inj l * π.proj l = 1 ∧ Lies (⋃ A ∈ i.2.1, A.1)ᶜ (p, π.proj) := by
    obtain ⟨π, full⟩ := Mx.exists_packing (S i) (corner_spec (K := K) (n := (S i).card)).1 (by rw [Fintype.card_coe, rank_corner (n0 i)])
    obtain ⟨g, off⟩ := exists_copy_off (corner K (S i).card, π.proj) (i.2.1.countable_toSet.biUnion fun A _ => A.2)
    exact ⟨_, π.map (MulSemiringAction.toRingHom 𝔖 K g), (rank_smul ..).trans corner_spec.2,
      by simpa [Finset.smul_sum] using! congrArg (g • ·) (full (by rw [Fintype.card_coe, rank_corner (n0 i)])), off⟩
  choose p π rank full lies using this
  have off {B : Set Site} (n : B.Countable) : ∀ᶠ i : I in atTop, Lies Bᶜ (p i) ∧ Lies Bᶜ (π i).proj := (eventually_ge_atTop ((∅, {⟨B, n⟩}, 0) : I)).mono fun i l =>
    lies_prod.1 ((lies i).mono (compl_subset_compl.2 (subset_biUnion_of_mem (u := Subtype.val) (l.2.1 (Finset.mem_singleton_self _)))))
  have central (w s) : Commute (T.z w) s := (Apart.of_fixed (T.scalar · w)).commute
  have frames (J) (v : T.E → F) (unit : ∀ w, IsUnit (v w)) (fix : ∀ w, T.Δ (v w) = .diag late (v w)) (comm : ∀ w s, Commute (v w) (moveHom J s)) :
      AreFrames ((moveHom J).comp j.toRingHom) atTop (‖p ·‖) fun i => ∑ l : S i, T.z l * v l * moveHom J (j ((π i).proj l)) := by
    refine ⟨fun i => by simp [rank, Finset.card_pos.1 (n0 i)], fun x => let ⟨B, n, on⟩ := exists_lies x; (off (n.preimage J.injective)).mono fun i o =>
      ⟨moveHom J (j (p i)), Finset.dvd_sum fun l _ => ?_, by rw [norm_hom, j.rank_map], ?_⟩, fun ε q => .of_forall fun i a => ?_⟩
    · rw [← (π i).mul_proj, map_mul, map_mul, ((central ..).mul_left (comm ..)).left_comm]; exact dvd_mul_right ..
    · rw [moveHom_apply, (on.apart (lies_move J (j.lies_iff.2 o.1)) (disjoint_compl_right.mono_right (image_subset_iff.2 le_rfl))).rank_mul, move, rank_smul, j.rank_map, mul_comm]
    let f := (moveHom J).comp j.toRingHom
    refine le_trans ?_ ((rank_le_chi T.rat (a := f a) (fun l : S i => v l * (f ((π i).proj l) * f a)) fun y k => ?_).trans_eq (.trans (congrArg _ ?_) (T.Δ.rank_map _)))
    · rw [norm_hom, rank, inv_mul_eq_div]; gcongr; linarith
    · replace k (l : S i) : f ((π i).proj l) * (f a * y) = 0 := (unit l).mul_right_eq_zero.1 (by simpa only [mul_assoc] using k l)
      rw [← one_mul (_ * y), ← f.map_one, ← full i, map_sum, Finset.sum_mul]
      exact Finset.sum_eq_zero fun l _ => by rw [map_mul, mul_assoc, k, mul_zero]
    have same (a) : T.Δ (moveHom J (j a)) = .diag late (moveHom J (j a)) := by rw [moveHom_apply, ← hom_move, fixed]
    rw [← Finset.sum_fn, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun l _ => (map_mul (UltraPower.mk late) _ fun _ => _).trans ?_
    simp only [map_mul, RingHom.comp_apply, OpHom.coe_toRingHom, fix, same, T.Δ_scalar, UltraPower.mk_const, mul_assoc, f]
  have same (s : F) : moveHom (.refl _) s = s := move_eq_self _ (Nominal.lies s) fun _ _ => rfl
  have one := frames (.refl _) (fun _ => 1) (by simp) (by simp) (by simp)
  have two := frames TestsBoundedBy.even (od <| emb L F <| c ·) (fun w => ((c.val_isUnit w).map _).map _) (by simp [T.Δ_base]) fun _ _ => (commute_evenEmbedding_oddEmbedding ..).symm
  have main := exists_hom_of_frames one two
  generalize eq : Paired (K := K) (R := F) (R' := F) (I := I) _ _ _ _ _ _ = Q at main
  have old (a) (m : a ∈ field (range (emb L F) ∪ ⋃ i, range (T.f i))) : Q (a, ev a) := by
    obtain ⟨a, rfl⟩ := e.ge m
    obtain ⟨B, n, on⟩ := exists_lies a
    refine eq ▸ fun ε q => (off n).mono fun i o => ?_
    have ap (l) := (on.apart (o.2.apply l) disjoint_compl_right).commute.map j
    exact ⟨a, le_of_eq_of_le (congrArg (error _ _ _ · a) (same (j a)).symm)
      ((error_const (c := (moveHom (.refl _)).comp j.toRingHom) (Φ := a) (.sum_right _ _ _ fun l _ => ((central ..).symm.mul_right (.one_right _)).mul_right
      ((ap l).map (moveHom _)))).trans q.le),
      (error_const (c := ev.comp j.toRingHom) (Φ := a) (.sum_right _ _ _ fun l _ => ((central ..).symm.mul_right (commute_evenEmbedding_oddEmbedding ..)).mul_right ((ap l).map ev))).trans q.le⟩
  have new (w) : Q (T.z w, T.z w * od (emb L F (c w))) := eq ▸ fun ε q => let ⟨n, small⟩ := exists_nat_one_div_lt q; (eventually_ge_atTop (({w}, ∅, n) : I)).mono fun i l => by
    obtain ⟨Φ, h⟩ := exists_shift (F := F) (π i) (full i) (sub i) (sum i w (Finset.mem_insert_of_mem (l.1 (by simp))))
    have le : ((S i).card - (A i).card) * ‖p i‖ ≤ ε := by
      grw [rank, ← div_eq_mul_inv, div_le_iff₀ (mod_cast n0 i), ← small, ← Nat.one_div_le_one_div l.2.2]
      linarith [card i, mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card (sub i))) (Nat.one_div_pos_of_nat (α := ℝ) (n := i.2.2)).le]
    exact ⟨Φ, le_of_eq_of_le (congrArg (error _ _ _ · Φ) (mul_one _).symm) ((h _ (T.z · * 1) _ (by simp [add])).trans le),
      (h _ (fun w => T.z w * od (emb L F (c w))) _ fun a b => by rw [add, c.map_add_eq_mul, map_mul, map_mul, (central b _).mul_mul_mul_comm]).trans le⟩
  exact (main (top_unique (T.top ▸ field_mono (union_right_comm .. ▸ union_subset (fun a m => ⟨_, old a (subset_field _ m), rfl⟩) (range_subset_iff.2 (⟨_, new ·, rfl⟩)))))).imp
    fun θ h => ⟨fun a m => h _ (old a m), (h _ <| new ·)⟩

theorem unipotent {n : ℕ} {e : Fin n → F} (one : ∑ i, e i = 1) (comm : ∀ i s, Commute (e i) (ev s)) (idem : ∀ i, e i * e i = e i) (θ : F →+* F) {s : Set F} (top : field s = ⊤)
    (h : ∀ a ∈ s, ∀ i j, i ≤ j → e i * (θ a - ev a) * e j = 0) (a) : ∀ i j, i ≤ j → e i * (θ a - ev a) * e j = 0 := by
  have step {a b i j} (h : ∀ j, i ≤ j → e i * (θ a - ev a) * e j = 0) (k : ∀ l < i, e l * (θ b - ev b) * e j = 0) (le : i ≤ j) :
      e i * (θ (a * b) - ev (a * b)) * e j = ev a * (e i * (θ b - ev b) * e j) := by
    have : e i * (θ a - ev a) * (∑ l, e l) * (θ b - ev b) * e j = 0 := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_eq_zero fun l _ => (le_or_gt i l).elim (by rw [h l ·, zero_mul, zero_mul]) fun o => by rw [mul_assoc _ (e l), mul_assoc, k l o, mul_zero]
    rw [one, mul_one] at this
    rw [show e i * (θ (a * b) - ev (a * b)) * e j = e i * (θ a - ev a) * (θ b - ev b) * e j + e i * (θ a - ev a) * (ev b * e j) + e i * ev a * (θ b - ev b) * e j by
      simp only [map_mul]; noncomm_ring, this, ← (comm j b).eq, ← mul_assoc, h j le, (comm i a).eq]; simp [mul_assoc]
  refine field_le (S := ⟨⟨⟨⟨{a | ∀ i j, i ≤ j → e i * (θ a - ev a) * e j = 0}, fun h k i j l => by rw [step (h i) (fun _ o => k _ j (o.le.trans l)) l, k i j l, mul_zero]⟩, by simp⟩,
    fun h k i j l => by rw [map_add, map_add, add_sub_add_comm, mul_add, add_mul, h i j l, k i j l, add_zero], by simp⟩,
    fun h i j l => by rw [map_neg, map_neg, ← neg_sub', mul_neg, neg_mul, h i j l, neg_zero]⟩) ⟨?_, fun {u} h i => ?_⟩ h (top.ge (Subring.mem_top a))
  · have c (f : F →+* F) := (AddMonoidHomClass.isometry_of_norm f (norm_hom f)).continuous
    show IsClosed {a | _}; simp only [setOf_forall]
    exact isClosed_iInter fun _ => isClosed_biInter fun _ _ => isClosed_eq ((continuous_const.mul ((c θ).sub (c ev))).mul continuous_const) continuous_const
  induction i using WellFoundedLT.induction with | _ i ih =>
  exact fun j l => (u.isUnit.map ev).mul_right_eq_zero.1 ((step (h i) (fun _ o => ih _ o j (o.le.trans l)) l).symm.trans (by rw [u.mul_inv]; simp))

end FormsAsCovers.Summit.Diagonal.True
