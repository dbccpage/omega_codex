import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.PrincipalSeries.NewVectorLine
noncomputable section
namespace ArtinSoluble.L.Multivectors.PS
open Filter Topology Matrix
attribute [local irreducible] PS.K0
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} {R : Type} [CommRing R] [Algebra ℂ_[p] R]

structure Sp (θ : Fin N → Kˣ →* R) (f : GL (Fin N) K → R) : Prop where
  unr : ∀ i (u : Kˣ), ‖u.1‖ = 1 → θ i u = 1
  one : f 1 = 1
  left : ∀ (b : UpperBorel K N) g, f (b * g) = (∏ i, θ i (dg i b)) * f g
  right : ∀ k ∈ K0 K N, ∀ g, f (g * k) = f g

variable {θ θ' : Fin N → Kˣ →* R} {f f' : GL (Fin N) K → R}

theorem Sp.lv (h : Sp θ f) : HasCongruenceLevel 0 f := fun u m => h.right u (congruenceSubgroupOfDepth_le_K0 m)

theorem Sp.lc (h : Sp θ f) (g) : IsLocallyConstant fun k : K0 K N => f (k.1 * g) := h.lv.lc _ (continuous_subtype_val.mul_const g)

theorem Sp.val (h : Sp θ f) (b : UpperBorel K N) : f b = ∏ i, θ i (dg i b) := by simpa [h.one] using h.left b 1

theorem Sp.int (h : Sp θ f) (k : K0 K N) : f k = 1 := by simpa [h.one] using h.right k k.2 1

theorem exists_spherical_of_unramified (unr : ∀ i (u : Kˣ), ‖u.1‖ = 1 → θ i u = 1) : ∃ f, Sp θ f := by
  obtain ⟨f, o, r, -⟩ := exists_cellFn (χ := ∏ i, (θ i).comp (dg i)) (c := 0) 1 congruenceSubgroupOfDepth_le_K0 (fun _ _ => rfl)
    fun b k e => by simp [unr _ _ (norm_diagonal_eq_one_of_mem_K0 (b := b) (e ▸ k.2) _)]
  exact ⟨f, unr, o, fun b g => by simp [f.2.2], fun k m g => by simpa using r g ⟨k, m⟩⟩

theorem norm_det (k : K0 K N) : ‖(GeneralLinearGroup.det k.1).1‖ = 1 := by
  have le : ∀ k : K0 K N, ‖(GeneralLinearGroup.det k.1).1‖ ≤ 1 := fun k => isIntegral_iff.1 (IsIntegral.det fun i j => isIntegral_iff.2 (K0_int k.2 i j))
  have := le k⁻¹
  rw [Subgroup.coe_inv, map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (Units.norm_pos _)] at this
  exact (le k).antisymm this

theorem exists_traceless (g : GL (Fin 2) K) : ∃ k ∈ K0 K 2, (g * k) 0 0 + (g * k) 1 1 = 0 := by
  obtain ⟨⟨a, b⟩, mx⟩ := Finite.exists_max fun x : Fin 2 × Fin 2 => ‖g x.1 x.2‖
  wlog n : a ≠ b generalizing g b
  · obtain ⟨w, m, e⟩ := exists_swap (K := K) b.rev b
    obtain ⟨k, h, z⟩ := this (g * w) b.rev (fun x => by rw [e, e, Equiv.swap_apply_left]; simpa only using mx (x.1, Equiv.swap b.rev b x.2)) (by clear * - n; revert a b; decide)
    exact ⟨_, mul_mem m h, by rwa [← mul_assoc]⟩
  have le : ‖g 0 0 + g 1 1‖ ≤ ‖g a b‖ := (ball (g a b)).add_mem (mx (0, 0)) (mx (1, 1))
  obtain ⟨k, m, e⟩ := exists_shear b (Pi.single a ((g 0 0 + g 1 1) / g a b)) (by simp [n.symm])
    (single_int ((norm_div _ _).trans_le (div_le_one_of_le₀ le (norm_nonneg _))) _)
  have := mul_div_cancel_of_imp' fun z => norm_le_zero_iff.1 (le.trans (norm_le_zero_iff.2 z))
  refine ⟨k, m, ?_⟩
  rw [e, e]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by omega
  all_goals simp [this]

theorem symm_two {θ θ' : Fin 2 → Kˣ →* R} {f f'} (h : Sp θ f) (h' : Sp θ' f') (e : ∀ u, θ' 0 u = md u • θ 1 u) (e' : ∀ u, θ 0 u = md u • θ' 1 u) (g) :
    (avg p fun k : K0 K 2 => f' (k * g)) = avg p fun k : K0 K 2 => f (k * g) := by
  wlog t : g 0 0 + g 1 1 = 0 generalizing g
  · obtain ⟨k, m, t⟩ := exists_traceless g
    simpa only [← mul_assoc, h.right k m, h'.right k m] using this _ t
  have sq : ∀ k, k * g * g = (tor fun _ : Fin 2 => -1 * GeneralLinearGroup.det g).1 * k := fun k => Units.ext <| Matrix.ext fun i j => by
    rw [Units.val_mul _ k, coe_tor, diagonal_mul]
    fin_cases j <;> simp [Matrix.mul_apply, det_fin_two, eq_neg_of_add_eq_zero_left t] <;> ring
  obtain ⟨z, ez⟩ : ∃ z : GL (Fin 2) K →* R, ∀ x, z x * (θ 0 (GeneralLinearGroup.det x) * θ 1 (GeneralLinearGroup.det x)) = 1 :=
    ⟨(θ 0 * θ 1).comp GeneralLinearGroup.det⁻¹, fun x => map_mul_eq_one (θ 0 * θ 1) (inv_mul_cancel _)⟩
  have zk : ∀ k : K0 K 2, z k = 1 := fun k => by simpa only [h.unr _ _ (norm_det k), mul_one] using ez k
  obtain ⟨c, hc⟩ := (eventually_conj g⁻¹ 0).exists
  refine Eq.trans (congrArg _ (funext fun k => ?_)) ((mean_invariant (f := fun x => z x * f' x * f (x * g)) (c := c) (fun b x => ?_)
    (fun u m x => ?_) g).trans (by simp only [zk, h'.int, one_mul]))
  · simp only [sq, h.left, h.int, _root_.map_mul, zk, diag_torus_apply, h.unr _ (-1) (by simp), Fin.prod_univ_two]
    linear_combination -f' (k * g) * ez g
  · have d : GeneralLinearGroup.det b.1 = dg 0 b * dg 1 b := Units.ext ((det_of_upperTriangular b.2).trans (Fin.prod_univ_two _))
    have := ez b
    have dl : delta b = md (dg 0 b) * (md (dg 1 b))⁻¹ := by simp [delta_eq, div_eq_mul_inv]
    simp only [mul_assoc b.1, h.left, h'.left, Fin.prod_univ_two, e, ← (inv_smul_eq_iff₀ (modulus_ne_zero₂ _)).2 (e' _), dl, Algebra.smul_def, d, _root_.map_mul] at this ⊢
    linear_combination algebraMap _ R (md (dg 0 b)) * algebraMap _ R (md (dg 1 b))⁻¹ * z x * f' x * f (x * g) * this
  · exact congrArg₂ (· * ·) (by rw [z.map_mul, zk ⟨u, congruenceSubgroupOfDepth_le_K0 m⟩, mul_one, h'.right u (congruenceSubgroupOfDepth_le_K0 m)]) (h.lv.shift hc u m x)

section
variable {T : Type} [Fintype T] [DecidableEq T] (E : Fin 2 ⊕ T ≃ Fin N)

def blk : GL (Fin 2) K →* GL (Fin N) K := Units.map
  { toFun m := (fromBlocks m 0 0 1).submatrix E.symm E.symm
    map_one' := by simp
    map_mul' a b := by simp [fromBlocks_multiply] }

theorem blk_apply (m : GL (Fin 2) K) (x y) : (blk E m).1 (E x) (E y) = fromBlocks m.1 0 0 1 x y := by simp [blk]

@[fun_prop] theorem continuous_blk : Continuous (blk (K := K) E) :=
  Units.continuous_map ((continuous_id.matrix_fromBlocks continuous_const continuous_const continuous_const).matrix_submatrix _ _)

theorem blk_K0 {k} (m : k ∈ K0 K 2) : blk E k ∈ K0 K N := by
  refine le_K0 (J := (K0 K 2).map (blk E)) ?_ ⟨k, m, rfl⟩
  rintro _ ⟨k, m, rfl⟩
  refine E.surjective.forall₂.2 ?_
  rintro (x | x) (y | y) <;> rw [blk_apply]
  exacts [K0_int m x y, by simp, by simp, by rw [fromBlocks_apply₂₂, one_apply]; split_ifs <;> simp]

theorem Sp.double (h : Sp θ f) (g : GL (Fin N) K) :
    (avg p fun k : K0 K N => f (k * g)) = avg p fun k : K0 K N => avg p fun m : K0 K 2 => f (blk E m.1 * (k * g)) := by
  rw [fubini (f := fun (k : K0 K N) (m : K0 K 2) => f (blk E m.1 * (k * g))) (h.lv.lc fun z : K0 K N × K0 K 2 => blk E z.2.1 * (z.1 * g))]
  have e : ∀ a ∈ K0 K N, (avg p fun k : K0 K N => f (a * (k * g))) = avg p fun k : K0 K N => f (k * g) := fun a m =>
    avg_shift (h.lc g) ⟨a, m⟩ 1 (by simp [mul_assoc])
  simp only [fun m : K0 K 2 => e _ (blk_K0 E m.2), avg_const]

variable (adj : (E (.inl 1) : ℕ) = E (.inl 0) + 1)
include adj

theorem Sp.block (h : Sp θ f) {f₂} (h₂ : Sp (fun x => θ (E (.inl x))) f₂) (b : UpperBorel K N) {c : GL (Fin 2) K}
    (hc : ∀ x y, b.1.1 (E (.inl x)) (E (.inl y)) = c.1 x y) (m : GL (Fin 2) K) : f (blk E m * b) = (∏ t, θ (E (.inr t)) (dg (E (.inr t)) b)) * f₂ (m * c) := by
  obtain ⟨a, k, hk, e⟩ : ∃ a : UpperBorel K 2, ∃ k ∈ K0 K 2, a = m * c * k := let ⟨a, k, h, e⟩ := iwasawa (m * c); ⟨a, k⁻¹, inv_mem h, by simp [e]⟩
  have ent : ∀ x y, (blk E m * b * blk E k).1 (E x) (E y) = fromBlocks a.1.1 (of fun x t => ∑ y, m.1 x y * b.1.1 (E (.inl y)) (E (.inr t)))
      (of fun t x => ∑ y, b.1.1 (E (.inr t)) (E (.inl y)) * k.1 y x) (of fun s t => b.1.1 (E (.inr s)) (E (.inr t))) x y := by
    simp only [Units.val_mul, Matrix.mul_apply, ← E.sum_comp, blk_apply]
    rintro (x | x) (y | y) <;> simp [e, Matrix.mul_apply, one_apply, hc]
  have ex : ∀ x : Fin 2, (E (.inl x) : ℕ) = E (.inl 0) + x := by simp [adj]
  have ne : ∀ t, E (.inr t) ≠ E (.inl 0) ∧ E (.inr t) ≠ E (.inl 1) := by simp
  have up : blk E m * b * blk E k ∈ UpperBorel K N := by
    refine (E.surjective.forall₂ (p := fun i j => j < i → (blk E m * b * blk E k).1 i j = 0)).2 ?_
    rintro (x | x) (y | y) l <;> rw [ent]
    · exact a.2 (show y < x by have := ex x; have := ex y; omega)
    · exact Finset.sum_eq_zero (s := .univ) fun (z : Fin 2) _ => mul_eq_zero_of_right (m.1 x z) (b.2 (i := E (.inl z)) (j := E (.inr y)) (by have := ex x; have := ex z; have := ne y; dsimp; omega))
    · exact Finset.sum_eq_zero (s := .univ) fun (z : Fin 2) _ => mul_eq_zero_of_left (b.2 (i := E (.inr x)) (j := E (.inl z)) (by have := ex y; have := ex z; have := ne x; dsimp; omega)) _
    · exact b.2 l
  rw [← h.right _ (blk_K0 E hk), ← h₂.right k hk, ← e, h₂.val, h.val ⟨_, up⟩, ← E.prod_comp, Fintype.prod_sum_type, mul_comm]
  exact congrArg₂ _ (Finset.prod_congr rfl fun t _ => congrArg _ (Units.ext (ent (.inr t) (.inr t))))
    (Finset.prod_congr rfl fun t _ => congrArg _ (Units.ext (ent (.inl t) (.inl t))))

theorem symm_step (h : Sp θ f) (h' : Sp θ' f') (e : ∀ u, θ' (E (.inl 0)) u = md u • θ (E (.inl 1)) u)
    (e' : ∀ u, θ (E (.inl 0)) u = md u • θ' (E (.inl 1)) u) (o : ∀ t, θ' (E (.inr t)) = θ (E (.inr t))) (g) :
    (avg p fun k : K0 K N => f' (k * g)) = avg p fun k : K0 K N => f (k * g) := by
  rw [h.double E, h'.double E]
  refine congrArg _ (funext fun k => ?_)
  obtain ⟨b, u, m, eq⟩ := iwasawa (k.1 * g)
  obtain ⟨c, hc⟩ : ∃ c : GL (Fin 2) K, ∀ x y, b.1.1 (E (.inl x)) (E (.inl y)) = c.1 x y :=
    ⟨.mkOfDetNeZero (of fun x y => b.1.1 (E (.inl x)) (E (.inl y))) (by
      simp only [det_fin_two, of_apply, b.2 (i := E (.inl 1)) (j := E (.inl 0)) (by dsimp; omega), mul_zero, sub_zero]
      exact (dg _ b * dg _ b).ne_zero), fun _ _ => rfl⟩
  obtain ⟨a, ha⟩ := exists_spherical_of_unramified fun x => h.unr (E (.inl x))
  obtain ⟨a', ha'⟩ := exists_spherical_of_unramified fun x => h'.unr (E (.inl x))
  simp only [eq, ← mul_assoc, h.right u m, h'.right u m, h.block E adj ha b hc, h'.block E adj ha' b hc, o]
  rw [← mul_avg (ha.lc c), ← mul_avg (ha'.lc c), symm_two ha ha' e e']
end

def tilt (η : Fin N → Kˣ →* Rˣ) (i : Fin N) : Kˣ →* R := (algebraMap ℂ_[p] R).toMonoidHom.comp (md (K := K) ^ (i.rev : ℕ)) * (Units.coeHom R).comp (η i)

theorem tilt_apply (η : Fin N → Kˣ →* Rˣ) (i u) : tilt η i u = md u ^ (i.rev : ℕ) • (η i u : R) := (Algebra.smul_def _ _).symm

theorem symm_perm (σ : Equiv.Perm (Fin N)) {η : Fin N → Kˣ →* Rˣ} (h : Sp (tilt η) f) (h' : Sp (tilt (η ∘ σ)) f') (g) :
    (avg p fun k : K0 K N => f' (k * g)) = avg p fun k : K0 K N => f (k * g) := by
  obtain _ | n := N
  · simp only [Subsingleton.elim (_ * g) 1, h.one, h'.one]
  induction σ using Submonoid.dense_induction _ (Equiv.Perm.mclosure_swap_castSucc_succ n) generalizing η f f' with
  | one =>
    rw [show f' = f from funext fun g => let ⟨b, k, m, e⟩ := iwasawa g; by rw [e, h.right k m, h'.right k m, h.val, h'.val]; rfl]
  | mul σ τ a b =>
    obtain ⟨F, hF⟩ := exists_spherical_of_unramified (θ := tilt (η ∘ σ)) fun i u n => by simpa [tilt_apply, modulus_eq_one_of_norm_eq_one n] using h.unr (σ i) u n
    exact (b hF h').trans (a h hF)
  | mem σ m =>
    obtain ⟨i, rfl⟩ := m
    obtain ⟨T, _, E, e0, e1⟩ : ∃ (T : Type) (_ : Fintype T) (E : Fin 2 ⊕ T ≃ Fin (n + 1)), E (.inl 0) = i.castSucc ∧ E (.inl 1) = i.succ :=
      ⟨↥(Set.range ![i.castSucc, i.succ])ᶜ, inferInstance, ((Equiv.ofInjective ![i.castSucc, i.succ]
        (by simp [Function.Injective, i.castSucc_lt_succ.ne, i.castSucc_lt_succ.ne'])).sumCongr (.refl _)).trans (Equiv.Set.sumCompl _), rfl, rfl⟩
    have r : (i.castSucc.rev : ℕ) = i.succ.rev + 1 := by simp; omega
    classical
    refine symm_step E (by simp [e0, e1]) h h' (fun u => ?_) (fun u => ?_) (fun t => ?_) g
    iterate 2 rw [e0, e1, tilt_apply, tilt_apply, r, pow_succ', mul_smul]; simp
    rw [tilt, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp [← e0]) (by simp [← e1]), tilt]

theorem exists_permanent (n) (d : Fin n → Kˣ) : ∃ P : MvPolynomial Kˣ ℂ_[p], ∀ (R : Type) [CommRing R] [Algebra ℂ_[p] R] (η : Fin N → Kˣ →* Rˣ),
    MvPolynomial.aeval (fun u => ∑ k, (η k u : R)) P = ∑ e : Fin n ↪ Fin N, ∏ k, (η (e k) (d k) : R) := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    choose P hP using ih
    refine ⟨.X (d 0) * P (Fin.tail d) - ∑ j, P (Pi.mulSingle j (d 0) * Fin.tail d), fun R _ _ η => ?_⟩
    rw [_root_.map_sub, _root_.map_mul, MvPolynomial.aeval_X, map_sum]
    simp only [hP]
    rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib, ← (Equiv.embeddingFinSucc n (Fin N)).symm.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ => ?_
    have : ∀ j, ∏ k, (η (e k) ((Pi.mulSingle j (d 0) : _ → Kˣ) k) : R) = η (e j) (d 0) := fun j => by
      rw [Fintype.prod_eq_single j fun k n => by simp [n], Pi.mulSingle_eq_same]
    simp only [Pi.mul_apply, _root_.map_mul, Units.val_mul, Finset.prod_mul_distrib, this, Fin.prod_univ_succ, Equiv.coe_embeddingFinSucc_symm,
      Fin.cons_zero, Fin.cons_succ, Fin.tail, ← Finset.sum_mul, ← sub_mul]
    rw [← Finset.sum_add_sum_compl (.map e .univ), Finset.sum_map, add_sub_cancel_left]
    exact congrArg (· * _) (Finset.sum_subtype _ (by simp) _)

end ArtinSoluble.L.Multivectors.PS
