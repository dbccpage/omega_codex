import Mathlib

open Matrix

namespace HeightLimitLattices.Hi

theorem le_of_growth {s t e C : ℕ} (h : ∀ δ : ℕ, (δ + 1) ^ s ≤ C * (e * δ + 1) ^ t) : s ≤ t := by
  by_contra hst
  push_neg at hst
  set δ := C * (e + 1) ^ t with hδ
  have h1 := h δ
  have h2 : (δ + 1) ^ (t + 1) ≤ (δ + 1) ^ s := Nat.pow_le_pow_right (Nat.succ_pos _) hst
  have h3 : (e * δ + 1) ^ t ≤ ((e + 1) * (δ + 1)) ^ t := Nat.pow_le_pow_left (by nlinarith) t
  have h4 : C * ((e + 1) * (δ + 1)) ^ t = δ * (δ + 1) ^ t := by rw [mul_pow, hδ]; ring
  have h6 : 0 < (δ + 1) ^ t := by positivity
  have h7 : (δ + 1) ^ t * (δ + 1) ≤ δ * (δ + 1) ^ t := by
    calc (δ + 1) ^ t * (δ + 1) = (δ + 1) ^ (t + 1) := (pow_succ _ _).symm
      _ ≤ (δ + 1) ^ s := h2
      _ ≤ C * (e * δ + 1) ^ t := h1
      _ ≤ C * ((e + 1) * (δ + 1)) ^ t := Nat.mul_le_mul_left C h3
      _ = δ * (δ + 1) ^ t := h4
  nlinarith

theorem indep_mod {I : Type} [Fintype I] {l ρ : ℕ} [Fact l.Prime] (w : Fin ρ → I → ℤ_[l])
    (h : LinearIndependent ℚ_[l] fun k i => (w k i : ℚ_[l])) : ∃ c : ℕ, ∀ (a : ℕ) (x : Fin ρ → ZMod (l ^ a)),
      ∑ k, x k • (fun i => PadicInt.toZModPow a (w k i)) = 0 → ∀ k, (l : ZMod (l ^ a)) ^ c * x k = 0 := by
  classical
  let Wq : Matrix (Fin ρ) I ℚ_[l] := Matrix.of fun k i => (w k i : ℚ_[l])
  have hrank : Wq.rank = ρ := by
    have := LinearIndependent.rank_matrix (M := Wq) h
    simpa using this
  have htop : LinearMap.range Wq.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  have hsurj : ∀ y : Fin ρ → ℚ_[l], ∃ v : I → ℚ_[l], Wq *ᵥ v = y := by
    intro y
    have hy : y ∈ LinearMap.range Wq.mulVecLin := htop ▸ Submodule.mem_top
    obtain ⟨v, hv⟩ := hy
    exact ⟨v, by simpa using hv⟩
  choose v hv using fun k : Fin ρ => hsurj (Pi.single k 1)
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (∑ k, ∑ i, ‖v k i‖) hl1
  have hint : ∀ k i, ‖(l : ℚ_[l]) ^ m * v k i‖ ≤ 1 := by
    intro k i
    have hle : ‖v k i‖ ≤ ∑ k, ∑ i, ‖v k i‖ :=
      (Finset.single_le_sum (f := fun i => ‖v k i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun k => ∑ i, ‖v k i‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ k))
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
    have hpos : (0 : ℝ) < (l : ℝ) ^ m := by positivity
    rw [inv_mul_le_iff₀ hpos]
    linarith
  refine ⟨m, fun a x hx k => ?_⟩
  let u : I → ℤ_[l] := fun i => ⟨(l : ℚ_[l]) ^ m * v k i, hint k i⟩
  have hu : ∀ i, ((u i : ℤ_[l]) : ℚ_[l]) = (l : ℚ_[l]) ^ m * v k i := fun i => rfl
  have key : ∀ j, ∑ i, w j i * u i = if j = k then (l : ℤ_[l]) ^ m else 0 := by
    intro j
    apply PadicInt.ext
    rw [PadicInt.coe_sum]
    have hj := congrFun (hv k) j
    simp only [Matrix.mulVec, dotProduct, Wq, Matrix.of_apply] at hj
    simp only [PadicInt.coe_mul, hu]
    have : ∑ i, (w j i : ℚ_[l]) * ((l : ℚ_[l]) ^ m * v k i) =
        (l : ℚ_[l]) ^ m * ∑ i, (w j i : ℚ_[l]) * v k i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [this, hj]
    split_ifs with hjk
    · subst hjk; simp
    · simp [Pi.single_apply, hjk]
  have hx' : ∀ i, ∑ j, x j * PadicInt.toZModPow a (w j i) = 0 := by
    intro i
    have := congrFun hx i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  calc (l : ZMod (l ^ a)) ^ m * x k
      = ∑ j, x j * PadicInt.toZModPow a (if j = k then (l : ℤ_[l]) ^ m else 0) := by
        rw [Finset.sum_eq_single k (fun j _ hjk => by simp [hjk]) (by simp)]
        simp [map_pow, map_natCast]
        ring
    _ = ∑ j, x j * PadicInt.toZModPow a (∑ i, w j i * u i) := by simp_rw [key]
    _ = ∑ i, (∑ j, x j * PadicInt.toZModPow a (w j i)) * PadicInt.toZModPow a (u i) := by
        simp_rw [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    _ = 0 := by simp [hx']

theorem hilb_ge {L Γ I : Type} [Field L] [Fintype I] (x : I → Γ → L) {s : ℕ} (p : Fin s → MvPolynomial I L)
    (h : ∀ q : MvPolynomial (Fin s) L, (∀ γ, MvPolynomial.eval (fun k => MvPolynomial.eval (fun i => x i γ) (p k)) q = 0) → q = 0) :
    ∃ e : ℕ, ∀ δ : ℕ, ∃ γ : Fin ((δ + 1) ^ s) → Γ, LinearIndependent L
      fun k (d : {d : I → ℕ // ∑ i, d i ≤ e * δ}) => ∏ i, x i (γ k) ^ d.1 i := by
  classical
  refine ⟨∑ k, (p k).totalDegree, fun δ => ?_⟩
  set e := ∑ k, (p k).totalDegree with he
  let D := {d : I → ℕ // ∑ i, d i ≤ e * δ}
  haveI : Finite D := by
    refine Finite.of_injective (fun d : D => fun i => (⟨d.1 i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := d.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans d.2)⟩ :
        Fin (e * δ + 1))) ?_
    intro d d' hdd
    apply Subtype.ext; funext i
    have := congrFun hdd i
    simpa using congrArg Fin.val this
  letI : Fintype D := Fintype.ofFinite D
  let Mx := Fin s → Fin (δ + 1)
  let P : Mx → MvPolynomial I L := fun m => ∏ k, p k ^ (m k : ℕ)
  let toF : D → (I →₀ ℕ) := fun d => Finsupp.equivFunOnFinite.symm d.1
  have hinj : Function.Injective toF := fun d d' hdd =>
    Subtype.ext (Finsupp.equivFunOnFinite.symm.injective hdd)
  let QL : (Mx → L) →ₗ[L] MvPolynomial I L := Fintype.linearCombination L P
  have hQL : ∀ a, QL a = ∑ m, a m • P m := fun a => Fintype.linearCombination_apply L P a
  let cL : (Mx → L) →ₗ[L] (D → L) := LinearMap.pi fun d => (MvPolynomial.lcoeff L (toF d)).comp QL
  have hcL : ∀ a d, cL a d = (QL a).coeff (toF d) := fun a d => rfl
  let r : Γ → D → L := fun γ d => ∏ i, x i γ ^ d.1 i
  have hdeg : ∀ a, (QL a).totalDegree ≤ e * δ := by
    intro a
    rw [hQL]
    refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_finset_prod _ _).trans ?_
    rw [he, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp (m k).2)
  have heval : ∀ a γ, ∑ d, cL a d * r γ d = MvPolynomial.eval (fun i => x i γ) (QL a) := by
    intro a γ
    rw [MvPolynomial.eval_eq']
    symm
    rw [Finset.sum_subset (s₁ := (QL a).support) (s₂ := Finset.univ.map ⟨toF, hinj⟩) ?_ ?_, Finset.sum_map]
    · apply Finset.sum_congr rfl; intro d _; simp [hcL, r, toF]
    · intro f hf
      rw [Finset.mem_map]
      have hf' := MvPolynomial.le_totalDegree hf
      refine ⟨⟨⇑f, ?_⟩, Finset.mem_univ _, ?_⟩
      · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hf'; exact hf'.trans (hdeg a)
      · simp [toF]
    · intro f _ hf
      rw [MvPolynomial.notMem_support_iff.mp hf, zero_mul]
  let toG : Mx → (Fin s →₀ ℕ) := fun m => Finsupp.equivFunOnFinite.symm (fun k => (m k : ℕ))
  have hGinj : Function.Injective toG := by
    intro m m' hmm
    have h1 := Finsupp.equivFunOnFinite.symm.injective hmm
    funext k; apply Fin.ext; exact congrFun h1 k
  let q : (Mx → L) → MvPolynomial (Fin s) L := fun a => ∑ m, MvPolynomial.monomial (toG m) (a m)
  have hq_eval_rt_eq_derivative_eval : ∀ a γ, MvPolynomial.eval (fun k => MvPolynomial.eval (fun i => x i γ) (p k)) (q a) =
      MvPolynomial.eval (fun i => x i γ) (QL a) := by
    intro a γ
    rw [hQL]
    simp only [q, P, map_sum, MvPolynomial.eval_monomial, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.eval_C, map_prod, map_pow]
    apply Finset.sum_congr rfl; intro m _
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [toG]
  have hq_coeff : ∀ a m, (q a).coeff (toG m) = a m := by
    intro a m
    simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'; simp [hGinj.ne hm']
    · simp
  let R' := Submodule.span L (Set.range r)
  let Ψ : (Mx → L) →ₗ[L] R' →ₗ[L] L := LinearMap.mk₂ L (fun a v => cL a ⬝ᵥ (v : D → L))
    (by intros; simp [add_dotProduct]) (by intros; simp [smul_dotProduct])
    (by intros; simp [dotProduct_add]) (by intros; simp [dotProduct_smul])
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have h0 : ∀ γ, MvPolynomial.eval (fun i => x i γ) (QL a) = 0 := by
      intro γ
      have := LinearMap.congr_fun ha ⟨r γ, Submodule.subset_span ⟨γ, rfl⟩⟩
      rw [← heval]
      simpa [Ψ, dotProduct] using this
    have hq0 := h (q a) (fun γ => by rw [hq_eval_rt_eq_derivative_eval]; exact h0 γ)
    funext m; rw [← hq_coeff a m, hq0]; simp
  have hN : (δ + 1) ^ s ≤ Module.finrank L R' := by
    have := LinearMap.finrank_le_finrank_of_injective hΨ
    rw [Module.finrank_fintype_fun_eq_card, Subspace.dual_finrank_eq] at this
    simpa [Mx] using this
  obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent L (Set.range r)
  haveI : Finite B := hBli.finite
  letI : Fintype B := Fintype.ofFinite B
  have hcard : Module.finrank L R' = Fintype.card B := by
    show Module.finrank L (Submodule.span L (Set.range r)) = _
    rw [← hBspan, finrank_span_set_eq_card hBli, Set.toFinset_card]
  have hle : (δ + 1) ^ s ≤ Fintype.card B := hcard ▸ hN
  let emb : Fin ((δ + 1) ^ s) ↪ B :=
    (⟨Fin.castLE hle, Fin.castLE_injective hle⟩ : Fin ((δ + 1) ^ s) ↪ Fin (Fintype.card B)).trans
      (Fintype.equivFin B).symm.toEmbedding
  choose g hg using fun b : B => hBsub b.2
  refine ⟨fun k => g (emb k), ?_⟩
  have key := hBli.comp emb emb.injective
  convert key using 1
  funext k
  simp only [Function.comp]
  rw [← hg (emb k)]

end HeightLimitLattices.Hi
