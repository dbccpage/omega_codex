import Gln.GaussianModel.AllRanks.HodgeSign.Main02

noncomputable section
namespace FormsAsCovers.Infinity.Phase
open Grand Grand.Sign Grand.Sign.Nullity Grand.Toric Finset Filter Topology
open Chow (of)

variable {E U J : Type} [AddCommGroup E] [AddCommGroup U] {N : Nullity U} {d j : ℕ}

def slice (N : Nullity U) (Θ : parameters U) : Nullity U where
  null Z := Submodule.comap (LinearMap.mulLeft (Chow U) Θ.1) (N.null Z)
  zero := N.zero.comap (.mulLeft ℝ Θ.1)
  mem_zero := N.mem_zero
  empty := N.mem_empty _
  union := N.union
  mul {ζ Z D} b h := show Θ.1 * (of D * ζ) ∈ N.null Z from mul_left_comm (of D) Θ.1 ζ ▸ N.mul b h
  lefschetz {Θ' φ q ϖ D D'} m x y e a b := show Θ.1 * _ ∈ N.zero from mul_assoc Θ.1 _ _ ▸
    N.lefschetz (mul_mem Θ.2 m) x y e (by rw [mul_assoc]; exact a) (by rw [mul_assoc]; exact b)

theorem isRich_slice (rich : N.HasGenericMembers) (Θ) : (slice N Θ).HasGenericMembers := fun a b => (rich a b).imp fun _ h =>
  ⟨h.neBot, h.le.mono fun _ k => (eventually_iff _).2 (Ideal.mul_mem_left (N.null _) Θ.1 (N.eventually_iff.1 k)),
    fun {Z ζ} z m => h.null (ζ := Θ.1 * ζ) z (by rw [mul_left_comm]; exact m)⟩

theorem slice_eq {Θ a b} (h : N.proj Θ.1 * N.proj a = N.proj Θ.1 * N.proj b) : (slice N Θ).proj a = (slice N Θ).proj b := by
  rw [← sub_eq_zero, ← map_sub, proj_eq_zero]
  exact (proj_eq_zero (ζ := Θ.1 * (a - b))).1 (by simp [mul_sub, h])

theorem exists_pencil (rich : N.HasGenericMembers) {ω} (p : IsPolytope ω) {S : Set N.Ring} (f : S.Finite) (h : ∀ ζ ∈ S, N.cl ω ^ 2 * ζ = 0) :
    ∃ u, ∀ ζ ∈ S, N.proj (fibre u) * ζ = N.cl ω * ζ := by
  obtain ⟨l, _, le, null⟩ := rich.members' (L := fun _ : Bool => ω) fun _ => p
  obtain ⟨c, le, null⟩ := (le.and (f.eventually_all.2 fun ζ m => null id Function.injective_id (x := ζ) .univ (by simp [h ζ m]))).exists
  refine ⟨c true - c false, fun ζ m => (sub_eq_zero.1 ?_).symm⟩
  have t : IsToric fun G : Val U => ω G - G (c false) := p.toric.sub (isToric_unit _)
  rw [← sub_mul, ← cl_sub_unit p.toric (c false), show N.proj (fibre _) = N.cl (poles (c true - c false)) from rfl, ← cl_sub t (isToric_poles _)]
  refine cl_mul (nullOn_subset (null ζ m) (le.mono fun G l n => ⟨trivial, ?_⟩))
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, poles, map_sub, id, Bool.forall_bool] at n l ⊢
  grind

theorem exists_pencils (rich : N.HasGenericMembers) {ω : J → Val U → ℝ} (p : ∀ i, IsPolytope (ω i)) (s : Finset J) {S : Set N.Ring} (f : S.Finite)
    (h : ∀ ζ ∈ S, ∀ i, N.cl (ω i) * ((∏ i ∈ s, N.cl (ω i)) * ζ) = 0) : ∃ Θ : parameters U, ∀ ζ ∈ S, N.proj Θ.1 * ζ = (∏ i ∈ s, N.cl (ω i)) * ζ := by
  induction s using Finset.cons_induction generalizing S with
  | empty => exact ⟨1, by simp⟩
  | cons a s _ ih =>
    simp only [prod_cons] at h ⊢
    obtain ⟨Θ, e⟩ := ih ((f.image (N.cl (ω a) * ·)).union (f.image (N.cl (ω a) ^ 2 * ·))) <| by
      rintro _ (⟨ζ, m, rfl⟩ | ⟨ζ, m, rfl⟩) i
      exacts [by linear_combination h ζ m i, by linear_combination N.cl (ω a) * h ζ m i]
    obtain ⟨u, k⟩ := exists_pencil rich (p a) (f.image (N.proj Θ.1 * ·)) <| Set.forall_mem_image.2 fun ζ m => by
      linear_combination e _ (.inr ⟨ζ, m, rfl⟩) + h ζ m a
    refine ⟨⟨_, fibre_mem u⟩ * Θ, fun ζ m => ?_⟩
    rw [Submonoid.coe_mul, map_mul]
    linear_combination k _ ⟨ζ, m, rfl⟩ + e _ (.inl ⟨ζ, m, rfl⟩)

variable [Module ℝ E] {Y : Numbers E (j + 1 + 1)} (powers : HasPowers Y) (steady : IsSteady Y) {Q H K : Val E → ℝ} (q : IsPolytope Q)
  (big : 0 < Y.num (of Q ^ (j + 1 + 1))) {ω : Fin j → Val E → ℝ} (p : ∀ i, IsPolytope (ω i))
include powers steady q big p

theorem exists_surfaces (h : IsToric H) (k : IsToric K) (pos : Y.num (of H * (of H * ∏ i, of (ω i))) ≠ 0) (I C : Type) [Fintype I] [Fintype C] [Nonempty C] :
    ∃ (U : Type) (_ : AddCommGroup U) (N : Nullity U) (f : I → E →+ U) (z : C → U), N.HasGenericMembers ∧
      (∀ i, N.proj (Chow.map (f i) (of H)) ^ 3 = 0 ∧ ∀ D ∈ [H, K], N.proj (Chow.map (f i) (of D)) * N.proj (Chow.map (f i) (of K)) =
        (Y.num (of D * (of K * ∏ i, of (ω i))) / Y.num (of H * (of H * ∏ i, of (ω i)))) • N.proj (Chow.map (f i) (of H)) ^ 2) ∧
      (∀ c, ∀ t ≥ (0 : ℝ), t • N.cl (poles (z c)) ∈ N.cone) ∧ (∏ i, N.proj (Chow.map (f i) (of H)) ^ 2) * ∏ c, N.cl (poles (z c)) ∉ N.kernel := by
  obtain ⟨a, u, ne⟩ := exists_fibres Y q big
  obtain ⟨U, _, N, f, z, rich, copy, real, point⟩ := powers.exists_curves steady ne I C
  have above (i) {D} (t : IsToric D) : N.proj (Chow.map (f i) (of D)) * N.proj (Chow.map (f i) (fibre a * ∏ i, fibre (u i))) = 0 := by
    rw [Chow.map_of _ t]
    exact cl_mul (proj_mem.2 (N.null_of_pinned ((copy i).pinned ne) t))
  have mem := mul_mem_degree a u
  generalize fibre a * ∏ i, fibre (u i) = pt at *
  have top (i D D') : N.proj (Chow.map (f i) (∏ i, of (ω i))) * (N.proj (Chow.map (f i) (of D)) * N.proj (Chow.map (f i) (of D'))) =
      (Y.num (of D * (of D' * ∏ i, of (ω i))) / Y.num pt) • N.proj (Chow.map (f i) pt) := by
    have := proj_eq_zero.2 <| copy i (of D * (of D' * ∏ i, of (ω i)) - (Y.num (of D * (of D' * ∏ i, of (ω i))) / Y.num pt) • pt)
      (sub_mem (by simpa [Fin.prod_univ_succ] using prod_mem_degree (Fin.cons D (Fin.cons D' ω) : _ → Val E → ℝ)) (Submodule.smul_mem _ _ mem)) (by simp [ne])
    simp only [map_sub, map_mul, map_smul] at this
    linear_combination this
  have cut (i) : ∃ Θ : parameters U, ∀ D ∈ [H, K], ∀ D' ∈ [H, K], N.proj Θ.1 * (N.proj (Chow.map (f i) (of D)) * N.proj (Chow.map (f i) (of D'))) =
      (Y.num (of D * (of D' * ∏ i, of (ω i))) / Y.num pt) • N.proj (Chow.map (f i) pt) := by
    have e : ∏ l, N.cl (fun G => ω l (G.comp (f i))) = N.proj (Chow.map (f i) (∏ i, of (ω i))) := by simp [cl, Chow.map_of _ (p _).toric]
    obtain ⟨Θ, h⟩ := exists_pencils rich (fun l => (p l).comp (f i)) univ
      ([H, K].finite_toSet.image2 (fun D D' => N.proj (Chow.map (f i) (of D)) * N.proj (Chow.map (f i) (of D'))) [H, K].finite_toSet) <| by
      rintro _ ⟨D, -, D', -, rfl⟩ l
      rw [e, top, mul_smul_comm, cl, ← Chow.map_of _ (p l).toric, above i (p l).toric, smul_zero]
    exact ⟨Θ, fun D m D' m' => by rw [h _ ⟨D, m, D', m', rfl⟩, e, top]⟩
  choose Θ cut using cut
  have same (i) {a b} (e : N.proj (Θ i).1 * N.proj a = N.proj (Θ i).1 * N.proj b) : (slice N (∏ i, Θ i)).proj a = (slice N (∏ i, Θ i)).proj b := by
    obtain ⟨c, k⟩ := dvd_prod_of_mem Θ (mem_univ i)
    refine slice_eq ?_
    rw [k, Submonoid.coe_mul, map_mul]
    linear_combination N.proj c.1 * e
  have sq' (i) := cut i H (by simp) H (by simp)
  refine ⟨U, ‹_›, slice N (∏ i, Θ i), f, z, isRich_slice rich _, fun i => ⟨?_, fun D m => ?_⟩, fun c t l => ?_, fun m => point ?_⟩
  · rw [← map_pow, ← map_zero (slice N _).proj]
    refine same i ?_
    rw [map_pow, pow_three, mul_left_comm, sq', mul_smul_comm, above i h]
    simp
  · rw [← map_mul, ← map_pow, ← map_smul]
    refine same i ?_
    rw [map_mul, map_smul, map_pow, mul_smul_comm, sq, sq', cut i D m K (by simp), smul_smul, div_mul_div_cancel₀ pos]
  · refine Eventually.mono (real c t l) fun n ⟨P, p, e⟩ => ⟨P, p, ?_⟩
    simp only [cl, ← map_smul] at e ⊢
    exact slice_eq (congrArg _ e)
  · simp only [cl, ← map_pow (slice N _).proj, ← map_prod, ← map_mul] at m
    replace m : N.proj ((∏ i, Θ i).1 * _) ∈ N.kernel := proj_mem_kernel.2 (proj_mem_kernel (N := slice N _).1 m)
    simp only [Submonoid.coe_finsetProd, map_mul, map_prod, sq] at m
    rw [← mul_assoc, ← prod_mul_distrib] at m
    simp only [sq', prod_smul, smul_mul_assoc] at m
    exact (Submodule.smul_mem_iff _ (by simp [pos, ne])).1 m

theorem index_of_sub (h : IsPolytope H) (k : IsPolytope K) (sub : IsPolytope (H - K)) (pos : 0 < Y.num (of H * (of H * ∏ i, of (ω i)))) :
    Y.num (of K * (of K * ∏ i, of (ω i))) / Y.num (of H * (of H * ∏ i, of (ω i))) ≤
      (Y.num (of H * (of K * ∏ i, of (ω i))) / Y.num (of H * (of H * ∏ i, of (ω i)))) ^ 2 := by
  by_contra! bad
  choose U _ N f z rich rel real point using fun n : ℕ => exists_surfaces powers steady q big p h.toric k.toric pos.ne' (Fin n) (Option (Fin n × Bool))
  simp only [List.forall_mem_cons] at rel
  generalize Y.num (of H * (of K * ∏ i, of (ω i))) / _ = b, Y.num (of K * (of K * ∏ i, of (ω i))) / _ = c at bad rel
  let F := Cone.pi fun i : (n : ℕ) × Fin n => (N i.1).cone
  let φ (D) (i : (n : ℕ) × Fin n) := (N i.1).proj (Chow.map (f _ i.2) (of D))
  have free {D} (p : IsPolytope D) : φ D ∈ F := fun i => by simp only [φ, Chow.map_of _ p.toric]; exact cl_mem_cone (p.comp _)
  have e₁ : φ H ^ 3 = 0 := funext fun i => (rel _ i.2).1
  have e₂ : φ H * φ K = b • φ H ^ 2 := funext fun i => (rel _ i.2).2.1
  have e₃ : φ K * φ K = c • φ H ^ 2 := funext fun i => (rel _ i.2).2.2.1
  have mH : φ H ∈ Submodule.span ℝ {φ H, φ K} := Submodule.subset_span (.inl rfl)
  have mK : φ K ∈ Submodule.span ℝ {φ H, φ K} := Submodule.subset_span (.inr rfl)
  have piece : Piece F (2 * 1) (.span ℝ {φ H, φ K}) (φ H) (φ H ^ 2) := by
    refine ⟨mH, free h, ?_, fun v m => ?_, Submodule.span_mono ?_, 1, one_pos, by simp⟩
    · rw [show 2 * 1 = 2 from rfl, sq, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, rfl | rfl, _, rfl | rfl, rfl⟩ <;> refine Submodule.mem_span_singleton.2 ?_
      exacts [⟨1, by simp [sq]⟩, ⟨b, e₂.symm⟩, ⟨b, e₂.symm.trans (mul_comm ..)⟩, ⟨c, e₃.symm⟩]
    · obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 m
      simp only [Algebra.smul_def] at e₂ ⊢
      linear_combination (algebraMap ℝ _ s + algebraMap ℝ _ t * algebraMap ℝ _ b) * e₁ + algebraMap ℝ _ t * φ H * e₂
    · rintro _ (rfl | rfl)
      exacts [⟨mH, Cone.mem_below (free h) (by simp)⟩, ⟨mK, Cone.mem_below (free k) (by
        convert free sub using 1; ext1 i; simp [φ, Chow.of_sub h.toric k.toric])⟩]
  have seed := Piece.hasSeed_even (F := F) (k := 1) piece (x := φ K - b • φ H) (s := c - b ^ 2) (w := fun i : (n : ℕ) × Fin n => (N i.1).cl (poles (z _ (some (i.2, false)))))
    (y := fun i : (n : ℕ) × Fin n => (N i.1).cl (poles (z _ (some (i.2, true))))) (by simpa using sub_mem mK (Submodule.smul_mem _ b mH))
    (by simp only [Algebra.smul_def] at e₂ ⊢; linear_combination e₂)
    (by simp only [Algebra.smul_def, map_sub, map_pow] at e₂ e₃ ⊢; linear_combination e₃ - 2 * algebraMap ℝ _ b * e₂) (by linarith)
    (funext fun _ => cl_poles_sq _) (fun _ => cl_mem_cone (isPolytope_poles _)) (funext fun _ => cl_poles_sq _) fun t l _ => real _ _ t l
  have small : Tendsto (fun n : ℕ => (n / 2 : ℝ)⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)
  obtain ⟨n, ne, ξ, seed, sq⟩ := ((eventually_ne_atTop 0).and (small.eventually seed)).exists
  have string := HasString.prod (N := N n) (ξ := fun i => ξ ⟨n, i⟩)
    (fun i => (seed.map (F' := (N n).cone) (Pi.evalAlgHom ℝ (fun i : (n : ℕ) × Fin n => (N i.1).Ring) ⟨n, i⟩) fun _ m => m ⟨n, i⟩).hasString (rich n)) univ
  rw [card_fin, show n * (n / 2 : ℝ)⁻¹ = 2 by field_simp] at string
  refine point n ((Submodule.smul_mem_iff _ (pow_ne_zero n (show -2 * (c - b ^ 2) ≠ 0 by linarith))).1 ?_)
  convert string.mem_kernel (rich n) (z n none) using 1
  have sq' (i) : ξ ⟨n, i⟩ ^ 2 = _ := congrFun sq ⟨n, i⟩
  rw [show (∏ i : Fin n, (ξ ⟨n, i⟩ : (N n).Ring) : (N n).Ring) ^ 2 = ∏ i : Fin n, ξ ⟨n, i⟩ ^ 2 from (prod_pow ..).symm]
  simp only [sq', Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, prod_smul, card_fin, mul_smul_comm, Fintype.prod_option, Fintype.prod_prod_type,
    Fintype.prod_bool, prod_mul_distrib, φ]
  congr 1
  · simp [← mul_pow]
  · ring

theorem index (h : IsPolytope H) (k : IsPolytope K) :
    Y.num (of H * (of H * ∏ i, of (ω i))) * Y.num (of K * (of K * ∏ i, of (ω i))) ≤ Y.num (of H * (of K * ∏ i, of (ω i))) ^ 2 := by
  have pos {A B} (a : IsPolytope A) (b : IsPolytope B) : 0 ≤ Y.num (of A * (of B * ∏ i, of (ω i))) := by
    obtain ⟨s, n, e⟩ := id a
    have := Y.nonneg (D := A - fun G => G n.choose) (P := Fin.cons B ω) (fun G => sub_nonneg.2 (e ▸ le_sup' G n.choose_spec)) (Fin.cases b p)
    simpa [Fin.prod_univ_succ, Chow.of_sub a.toric (isToric_unit _)] using this
  have := index_of_sub powers steady q big p (h.add k) k (by simpa)
  simp only [Chow.of_add h.toric k.toric, add_mul, mul_add, map_add, mul_left_comm (of K) (of H)] at this
  obtain z | z := (pos h h).eq_or_lt'
  · simp [z, sq_nonneg]
  have l := (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg z (pos h k)) (add_nonneg (pos h k) (pos k k)))
  replace this := this l
  field_simp at this
  nlinarith

end FormsAsCovers.Infinity.Phase
