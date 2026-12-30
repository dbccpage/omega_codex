import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.RamifiedCharacter

noncomputable section
namespace FiniteCoverTheory.Forms.AllPrimesCuspForms
open NumberField Automorphic Standard
open GaussianFoundations.Ideles hiding Near pnorm_pos
variable {F : Type} [Field F] [NumberField F]

theorem exists_char {H : Subgroup (Class F)} (closed : IsClosed (H : Set (Class F))) (p : ∀ h ∈ H, pos h = 0) {c : Class F} (z : pos c = 0) (n : c ∉ H) :
    ∃ χ : Class F →ₜ* Circle, χ c ≠ 1 ∧ ∀ h ∈ H, χ h = 1 := by
  let K : Subgroup (Class F) := ⟨⟨⟨{c | pos c = 0}, by simp +contextual⟩, pos_one⟩, by simp⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 isCompact_ker
  have : IsClosed (H.subgroupOf K : Set K) := closed.preimage continuous_subtype_val
  obtain ⟨χ, h⟩ := GaussianFoundations.HeckeCharacters₂.exists_char (G := K ⧸ H.subgroupOf K) (a := (⟨c, z⟩ : K)) (mt (QuotientGroup.eq_one_iff _).1 n)
  have m (c) : c / real F (pos c) ∈ K := by simp [K]
  let r : Class F →ₜ* K := ⟨.mk' (fun c => ⟨_, m c⟩) fun _ _ => by simp [real_add, div_mul_div_comm], (continuous_id.div' (continuous_real.comp continuous_pos)).subtype_mk m⟩
  let q : K →ₜ* Circle := χ.comp ⟨QuotientGroup.mk' _, continuous_quot_mk⟩
  have e {c} (z : pos c = 0) : q (r c) = q ⟨c, z⟩ := congrArg q (Subtype.ext (div_eq_self.2 (by simp [z])))
  exact ⟨q.comp r, (e z).trans_ne h, fun h m => (e (p h m)).trans ((congrArg χ ((QuotientGroup.eq_one_iff (⟨h, _⟩ : K)).2 m)).trans (map_one χ))⟩

theorem exists_ramified (v : Place F) {r : ℝ} (p : 0 < r) : ∃ χ : Class F →ₜ* Circle, (∀ w ≠ v, ∀ u, ‖u.1‖ = 1 → χ (atFin w u) = 1) ∧
    ∃ u : (v.adicCompletion F)ˣ, ‖u.1‖ = 1 ∧ ‖u.1 - 1‖ < r ∧ χ (atFin v u) ≠ 1 := by
  obtain ⟨N, n, l⟩ := exists_nat_small {v} fun _ => lt_min p one_pos
  replace l := lt_min_iff.1 (l v (by simp))
  have e : ‖(1 + N : v.adicCompletion F)‖ = 1 := by rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (norm_one.trans_ne l.2.ne'), norm_one, max_eq_left l.2.le]
  let u := Units.mk0 _ (norm_ne_zero_iff.1 (ne_zero_of_eq_one e))
  have near {w : Place F} {u : (w.adicCompletion F)ˣ} (e : ‖u.1‖ = 1) : Near ⊤ (atFin w u) := near_atFin e ((norm_sub_le_max ..).trans (by simp [e]))
  obtain ⟨χ, ne, one⟩ := exists_char (H := (level F 1 ⊓ (fin v).ker).map (QuotientGroup.mk' _))
    (IsCompact.isClosed (X := Class F) ((isCompact_level.inter_right (isClosed_eq (continuous_fin v) continuous_const)).image continuous_quot_mk))
    (by rintro _ ⟨y, m, rfl⟩; exact Near.pos_eq (𝔠 := ⊤) (by simpa [Near] using mem_level.1 m.1)) (near (u := u) e).pos_eq fun ⟨y, ⟨m, k⟩, h⟩ => by
      obtain ⟨a, (h : diag a = _)⟩ := QuotientGroup.eq.1 h
      rw [eq_inv_mul_iff_mul_eq] at h
      have : a.1 = 1 := mixedEmbedding_injective F (by
        simpa only [Units.val_mul, map_mul, (mem_level.1 m).1, one_mul, diag_val, arch_algebraMap, arch_atFin, map_one] using congr(arch ($h).1))
      rw [Units.val_eq_one.1 this, map_one, mul_one] at h
      replace k : (fin v y).1 = 1 := congrArg Units.val k
      rw [h, fin_eq_ev, ev_atFin] at k; simp [u, n] at k
  exact ⟨χ, fun w n u e => one _ ⟨_, ⟨(near e).level, Units.ext ((fin_eq_ev ..).trans (ev_atFin_ne n.symm ..))⟩, rfl⟩, u, e, by simpa [u] using l.1, ne⟩

theorem exists_conductor (f : Eigenform F) (χ : Class F →ₜ* Circle) (ram : ∀ v : Place F, v.asIdeal ∣ f.level →
    ∃ u : (v.adicCompletion F)ˣ, ‖u.1‖ = 1 ∧ ‖u.1 - 1‖ < absAt v f.level ^ 2 ∧ χ (atFin v u) ≠ 1) : ∃ X : Twist f, X.χ = χ ∧ X.Deep := by
  obtain ⟨N, n, ker⟩ := exists_U_le_ker χ
  obtain ⟨𝔠, ⟨ne, kills⟩, max⟩ := wellFounded_gt.has_min {𝔠 | 𝔠 ≠ ⊥ ∧ ∀ {u : Idele F}, Near 𝔠 u → χ u = 1}
    ⟨.span {(N : 𝓞 F)}, by simpa, fun {u} h => ker _ ⟨u, mem_level.2 (by simpa [Near, absAt_span, n] using h), rfl⟩⟩
  have deep (v : Place F) (d : v.asIdeal ∣ f.level) : pnorm v * absAt v 𝔠 ≤ absAt v f.level ^ 2 := by
    obtain ⟨u, e, l, n⟩ := ram v d
    replace l := (not_le.1 fun l => n (kills (near_atFin e l))).trans l
    rw [absAt, absAt, ← pow_mul] at l ⊢
    rw [← le_inv_mul_iff₀ (pnorm_pos v), ← pow_succ']
    exact (strictAnti_inv_pnorm v).antitone ((strictAnti_inv_pnorm v).lt_iff_gt.1 l)
  refine ⟨⟨𝔠, ne, fun v => (em _).elim (fun d => (le_mul_of_one_le_left (absAt_pos ..).le (one_lt_pnorm' v).le).trans ((deep v d).trans Twist.sq_level_le))
    fun d => absAt_eq_one d ▸ absAt_le_one .., χ, kills⟩, rfl, fun v m => ?_⟩
  obtain ⟨𝔡, rfl⟩ := (mem_primeFactors ne).1 m
  have z : 𝔡 ≠ ⊥ := right_ne_zero_of_mul ne
  have e : pnorm v * absAt v (v.asIdeal * 𝔡) = absAt v 𝔡 := by rw [absAt_mul v.ne_bot z, absAt_self, mul_inv_cancel_left₀ (pnorm_pos v).ne']
  refine ⟨(em _).elim (deep v) fun d => by simpa [e, absAt_eq_one d] using absAt_le_one v 𝔡, ?_⟩
  by_contra! h
  refine max 𝔡 ⟨z, fun {u} k => (div_eq_one.1 ?_).trans (h (fin v u) (k.2 v).1 ((k.2 v).2.trans e.ge))⟩
    (Ideal.dvdNotUnit_iff_lt.1 ⟨z, _, v.prime.not_isUnit, mul_comm ..⟩)
  rw [← map_div, ← QuotientGroup.mk_div, div_eq_mul_inv, ← map_inv]
  refine kills ⟨by rw [Units.val_mul, map_mul, arch_atFin, k.1, mul_one], fun w => ?_⟩
  rw [Units.val_mul, map_mul]
  obtain rfl | n := eq_or_ne w v
  · rw [ev_atFin, ← fin_eq_ev, Units.mul_inv]; simp [(absAt_pos ..).le]
  rw [ev_atFin_ne n, mul_one, absAt_mul v.ne_bot z, absAt_eq_one (mt place_dvd_iff.1 n), one_mul]; exact k.2 w

theorem exists_deep (f : Eigenform F) : ∃ X : Twist f, X.Deep ∧ ∀ v ∈ X.S, v.asIdeal ∣ f.level := by
  choose χ one u e l n using fun v => exists_ramified v (pow_pos (absAt_pos v f.level) 2)
  have prod (S : Finset (Place F)) (c) : (∏ v ∈ S, χ v) c = ∏ v ∈ S, χ v c := map_prod (MonoidHom.mk' (fun χ : Class F →ₜ* Circle => χ c) fun _ _ => rfl) χ S
  obtain ⟨X, eq, d⟩ := exists_conductor f (∏ v ∈ primeFactors f.level, χ v) fun v d => ⟨u v, e v, l v, by
    rw [prod, Finset.prod_eq_single_of_mem v ((mem_primeFactors f.level_ne_bot).2 d) fun w _ n => one w v n.symm _ (e v)]; exact n v⟩
  refine ⟨X, d, fun v m => by_contra fun o => ?_⟩
  obtain ⟨-, u, e, -, n⟩ := d v m
  rw [eq, prod] at n
  exact n (Finset.prod_eq_one fun w m => one w v (fun e => o (e ▸ (mem_primeFactors f.level_ne_bot).1 m)) u e)

end FiniteCoverTheory.Forms.AllPrimesCuspForms
