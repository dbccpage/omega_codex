import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.Statements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Count
open Filter Topology Module Polynomial

namespace Monodromy

section LinearAlgebra
variable {K V G : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group G]

theorem exists_notMem_forall_apply_mem {ι : Type} (N : ι → End K V)
    (hc : ∀ i j, Commute (N i) (N j)) (hn : ∀ i, IsNilpotent (N i)) {W : Submodule K V} (hW : W ≠ ⊤) :
    ∃ v ∉ W, ∀ i, N i v ∈ W := by
  obtain ⟨M, hM⟩ := exists_minimal_of_wellFoundedLT
    (fun M : Submodule K V => ¬ M ≤ W ∧ ∀ i, M.map (N i) ≤ M) ⟨⊤, by simpa using hW⟩
  obtain ⟨v, hv, hvW⟩ := Set.not_subset.1 hM.1.1
  refine ⟨v, hvW, fun i => by_contra fun h => hM.1.1 ?_⟩
  have heq : M.map (N i) = M := by
    refine hM.eq_of_le ⟨fun h' => h (h' ⟨v, hv, rfl⟩), fun j => ?_⟩ (hM.1.2 i)
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨N j x, hM.1.2 j ⟨x, hx, rfl⟩, LinearMap.congr_fun (hc i j) x⟩
  have hpow (n : ℕ) : M.map (N i ^ n) = M := by
    induction n with
    | zero => exact M.map_id
    | succ n ih => rw [pow_succ, End.mul_eq_comp, Submodule.map_comp, heq, ih]
  obtain ⟨n, hn⟩ := hn i
  rw [← hpow n, hn, Submodule.map_zero]
  exact bot_le

theorem mem_sup_maxGenEigenspace {f : End K V} {W : Submodule K V} (hW : ∀ w ∈ W, (f - 1) w ∈ W)
    {u : V} (hu : (f - 1) u ∈ W ⊔ f.maxGenEigenspace 1) : u ∈ W ⊔ f.maxGenEigenspace 1 := by
  obtain ⟨w, hw, e, he, hwe⟩ := Submodule.mem_sup.1 hu
  obtain ⟨n, hn⟩ := ((tendsto_add_atTop_nat 1).eventually
    ((f - 1).restrict hW).eventually_codisjoint_ker_pow_range_pow).exists
  obtain ⟨a, ha, _, ⟨b, rfl⟩, hab⟩ :=
    Submodule.mem_sup.1 (hn.top_le (Submodule.mem_top (x := (⟨w, hw⟩ : W))))
  rw [End.pow_restrict] at ha hab
  have ha' : a.1 ∈ f.maxGenEigenspace 1 :=
    (f.mem_maxGenEigenspace _ _).2 ⟨n + 1, by rw [one_smul]; exact congrArg Subtype.val ha⟩
  obtain rfl : a.1 + ((f - 1) ^ (n + 1)) b.1 = w := congrArg Subtype.val hab
  obtain ⟨m, hm⟩ := (f.mem_maxGenEigenspace _ _).1 (add_mem ha' he)
  refine Submodule.mem_sup.2 ⟨_, End.pow_apply_mem_of_forall_mem n hW _ b.2, _,
    (f.mem_maxGenEigenspace _ _).2 ⟨m + 1, ?_⟩, add_sub_cancel _ u⟩
  rw [← hm, one_smul, pow_succ, End.mul_apply, map_sub (f - 1), ← hwe, pow_succ', End.mul_apply]
  congr 1
  abel

theorem dvd_finrank_maxGenEigenspace {p : ℕ} (ρ : G →* End K V) {C : Set G} {δ : G}
    (hC : ∀ τ ∈ C, ∀ g, g⁻¹ * τ * g ∈ C) (hc : ∀ σ ∈ C, ∀ τ ∈ C, Commute (ρ σ) (ρ τ))
    (hn : ∀ τ ∈ C, IsNilpotent (ρ τ - 1)) (hδ : ∀ g, δ * g * δ⁻¹ * g⁻¹ ∈ C)
    (hp : ∀ W : Submodule K V, (∀ g, ∀ w ∈ W, ρ g w ∈ W) → p ∣ finrank K W) :
    p ∣ finrank K ((ρ δ).maxGenEigenspace 1) := by
  set E := (ρ δ).maxGenEigenspace 1
  obtain ⟨W, ⟨hW, hpW⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun W : Submodule K V => (∀ g, ∀ w ∈ W, ρ g w ∈ W) ∧ p ∣ finrank K ↥(E ⊓ W))
    ⟨⊥, by simp, by rw [inf_bot_eq, finrank_bot]; exact dvd_zero p⟩
  suffices W = ⊤ by rwa [this, inf_top_eq] at hpW
  by_contra hne
  obtain ⟨W', hmem⟩ : ∃ W' : Submodule K V, ∀ v, v ∈ W' ↔ ∀ τ ∈ C, ρ τ v - v ∈ W :=
    ⟨⨅ τ ∈ C, W.comap (ρ τ - 1), by simp⟩
  have hle : W ≤ W' := fun w hw => (hmem w).2 fun τ _ => sub_mem (hW τ w hw) hw
  have hW' (g : G) (v : V) (hv : v ∈ W') : ρ g v ∈ W' := (hmem _).2 fun τ hτ => by
    simpa [Representation.self_inv_apply] using hW g _ ((hmem v).1 hv _ (hC τ hτ g))
  have hE (g : G) (n : ℕ) : ∀ v ∈ W', ((ρ δ - 1) ^ n) v = 0 → ρ g v ∈ W ⊔ E := by
    induction n with
    | zero => simp +contextual
    | succ n ih =>
      refine fun v hv h => mem_sup_maxGenEigenspace (fun w hw => sub_mem (hW δ w hw) hw) ?_
      simpa [Representation.inv_self_apply] using
        add_mem (Submodule.mem_sup_left ((hmem _).1 (hW' (g * δ) v hv) _ (hδ g)))
          (ih _ (sub_mem (hW' δ v hv) hv) h)
  have hp' := hp (W ⊔ E ⊓ W') fun g v hv => by
    obtain ⟨w, hw, e, ⟨he, he'⟩, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).1 he
    rw [map_add]
    refine add_mem (Submodule.mem_sup_left (hW g w hw)) ?_
    rw [← sup_inf_assoc_of_le _ hle]
    exact ⟨hE g n e he' (by rwa [one_smul] at hn), hW' g e he'⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W (E ⊓ W')
  rw [inf_left_comm, inf_of_le_left hle] at hdim
  obtain ⟨v, hv, hv'⟩ := exists_notMem_forall_apply_mem (fun τ : C => ρ τ - 1)
    (fun σ τ => ((hc σ σ.2 τ τ.2).sub_left (.one_left _)).sub_right (.one_right _))
    (fun τ => hn τ τ.2) hne
  exact hv (hmax ⟨hW', (Nat.dvd_add_right (hp W hW)).1 (hdim ▸ dvd_add hp' hpW)⟩ hle
    ((hmem v).2 fun τ hτ => hv' ⟨τ, hτ⟩))

theorem isNilpotent_of_aeval_pow_eq_zero {R : Type} [Ring R] [Algebra K R] {a : R} {q : ℕ}
    (hq : 1 < q) {P : K[X]} (hP : P ≠ 0) (h : ∀ i : ℕ, aeval (a ^ q ^ i) P = 0) :
    IsNilpotent (a * (a ^ (q ^ P.natDegree).factorial - 1)) := by
  suffices X * (X ^ (q ^ P.natDegree).factorial - 1) ∈ (RingHom.ker (aeval (R := K) a)).radical from
    this.imp fun n hn => by simpa using RingHom.mem_ker.1 hn
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro J ⟨hJ, _⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_pow, map_one]
  set x := Ideal.Quotient.mk J X
  have hx (i : ℕ) : aeval (x ^ q ^ i) P = 0 := by
    rw [← map_pow, ← Ideal.Quotient.mkₐ_eq_mk K, aeval_algHom_apply]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (hJ ?_)
    rw [RingHom.mem_ker, ← aeval_algHom_apply, aeval_X_pow, h]
  obtain ⟨i, j, hij, he⟩ : ∃ i j : Fin (P.natDegree + 1), i < j ∧ x ^ q ^ i.1 = x ^ q ^ j.1 := by
    by_contra! hne
    exact Polynomial.map_ne_zero (f := algebraMap K (K[X] ⧸ J)) hP
      (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Function.Injective.of_lt_imp_ne hne)
        (fun i => by simpa using hx i) (by simp))
  have hlt : q ^ i.1 < q ^ j.1 := Nat.pow_lt_pow_right hq hij
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hlt)
    ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right hq.le j.is_le))
  by_cases h0 : x = 0
  · rw [h0, zero_mul]
  have h1 : x ^ (q ^ j.1 - q ^ i.1) = 1 :=
    mul_left_cancel₀ (pow_ne_zero (q ^ i.1) h0) (by rw [pow_mul_pow_sub _ hlt.le, mul_one, he])
  rw [hm, pow_mul, h1, one_pow, sub_self, mul_zero]

end LinearAlgebra

section Matrices
variable {p l r : ℕ} [Fact l.Prime]

theorem eventually_isNilpotent_sub_one {q : ℕ} (hq : 1 < q) (Φ : (Matrix (Fin r) (Fin r) ℚ_[l])ˣ) :
    ∀ᶠ A in 𝓝 1, Φ.1 * A * Φ⁻¹.1 = A ^ q → IsNilpotent (A - 1) := by
  have hc : Continuous fun A : Matrix (Fin r) (Fin r) ℚ_[l] =>
      (A * ∑ i ∈ .range (q ^ r).factorial, A ^ i).det := by fun_prop
  filter_upwards [(hc.continuousAt (x := 1)).eventually_ne (y := 0)
    (by simp [← Matrix.diagonal_natCast, Nat.factorial_ne_zero])] with A hA h
  have hP (i : ℕ) : (A ^ q ^ i).charpoly = A.charpoly := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_mul, ← h, Units.conj_pow, Matrix.charpoly_mul_comm,
        Units.inv_mul_cancel_left, ih]
  have hn := isNilpotent_of_aeval_pow_eq_zero (a := A) hq A.charpoly_monic.ne_zero
    fun i => hP i ▸ Matrix.aeval_self_charpoly _
  rw [A.charpoly_natDegree_eq_dim, Fintype.card_fin, ← geom_sum_mul, ← mul_assoc] at hn
  have hcomm : Commute (A - 1) A := (Commute.refl A).sub_left (.one_left A)
  exact (((Matrix.isUnit_iff_isUnit_det _).2 hA.isUnit).isNilpotent_unit_mul_of_commute_iff
    (hcomm.mul_right (.sum_right _ _ _ fun i _ => hcomm.pow_right i))).1 hn

open scoped Matrix.Norms.Elementwise

theorem norm_one_add_pow_sub_le {B : Matrix (Fin r) (Fin r) ℚ_[l]} (hB : ‖B‖ ≤ 1) (n : ℕ) :
    ‖(1 + B) ^ n - 1 - n • B‖ ≤ ‖B‖ * ‖B‖ := by
  have : IsUltrametricDist (Matrix (Fin r) (Fin r) ℚ_[l]) :=
    inferInstanceAs (IsUltrametricDist (Fin r → Fin r → ℚ_[l]))
  have hmul (A : Matrix (Fin r) (Fin r) ℚ_[l]) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
    (Matrix.norm_le_iff (by positivity)).2 fun i j => by
      rw [Matrix.mul_apply]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ =>
        norm_mul_le_of_le A.norm_entry_le_entrywise_sup_norm B.norm_entry_le_entrywise_sup_norm
  induction n with
  | zero => simpa using mul_self_nonneg ‖B‖
  | succ n ih =>
    set D := (1 + B) ^ n - 1 - n • B with hD
    have h : (1 + B) ^ (n + 1) - 1 - (n + 1) • B = D + (D * B + n • (B * B)) := by
      simp only [hD, pow_succ, succ_nsmul, mul_add, sub_mul, smul_mul_assoc, mul_one, one_mul]
      abel
    rw [h]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ?_)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((hmul D).trans ((mul_le_of_le_one_right (norm_nonneg D) hB).trans ih))
        ((IsUltrametricDist.norm_nsmul_le _ n).trans (hmul B)))

theorem eventually_eq_one_of_isProElement (hp : p.Prime) (hl : l ≠ p) :
    ∀ᶠ A : Matrix (Fin r) (Fin r) ℚ_[l] in 𝓝 1, IsProElement p A → A = 1 := by
  filter_upwards [eventually_norm_sub_lt (1 : Matrix (Fin r) (Fin r) ℚ_[l]) one_pos] with A hA h
  have hnorm : ‖(p : ℚ_[l])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 hl)
  have hle : ‖A - 1‖ - ‖A - 1‖ * ‖A - 1‖ ≤ 0 := by
    refine ge_of_tendsto' (tendsto_iff_norm_sub_tendsto_zero.1 h) fun n => ?_
    have h₁ := norm_one_add_pow_sub_le hA.le (p ^ n)
    have h₂ : ‖p ^ n • (A - 1)‖ = ‖A - 1‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul, Nat.cast_pow, norm_pow, hnorm, one_pow, one_mul]
    rw [add_sub_cancel] at h₁
    linarith [norm_le_insert (A ^ p ^ n - 1) (p ^ n • (A - 1))]
  exact eq_of_norm_sub_le_zero (by nlinarith)

end Matrices

theorem eventually_forall_apply_mem {G : Type} [TopologicalSpace G] [CompactSpace G] (f : G → G → G)
    (hf : Continuous fun z : G × G => f z.1 z.2) {x y : G} (h : ∀ g, f x g = y) {U : Set G}
    (hU : U ∈ 𝓝 y) : ∀ᶠ a in 𝓝 x, ∀ g, f a g ∈ U := by
  simpa using isCompact_univ.eventually_forall_of_forall_eventually (P := fun a g => f a g ∈ U)
    fun g _ => (hf.tendsto' (x, g) y (h g)).eventually_mem hU

end Monodromy

open Monodromy in
theorem multiplicitiesDivisible {p l : ℕ} [Fact l.Prime] (hp : p.Prime) (hl : l ≠ p) :
    MultiplicitiesDivisible p l := by
  rintro G _ _ _ _ r ρ hρ ⟨I, φ, q, hq, hI, hcomm, hφ⟩ hdim
  have hρ₁ := hρ.tendsto' 1 1 ρ.map_one
  have hpro := hρ₁.eventually (eventually_eq_one_of_isProElement hp hl)
  have hU : ∀ᶠ τ in 𝓝 1, τ ∈ I → IsNilpotent (ρ τ - 1) ∧ ∀ σ ∈ I, Commute (ρ σ) (ρ τ) := by
    have hc : Continuous fun τ => φ * τ * φ⁻¹ * (τ ^ q)⁻¹ := by fun_prop
    filter_upwards [hρ₁.eventually (eventually_isNilpotent_sub_one hq (ρ.toHomUnits φ)),
      (hc.tendsto' 1 1 (by simp)).eventually hpro,
      eventually_forall_apply_mem (x := 1) (fun τ σ => σ * τ * σ⁻¹ * τ⁻¹) (by fun_prop) (by simp) hpro]
      with τ h₁ h₂ h₃ hτ
    refine ⟨h₁ ?_, fun σ hσ => ?_⟩
    · have h := congrArg (· * ρ (τ ^ q)) (h₂ (hφ τ hτ))
      simp only [← map_mul, inv_mul_cancel_right, one_mul] at h
      rwa [map_mul, map_mul, map_pow] at h
    · simpa [commute_iff_eq, ← map_mul, mul_assoc] using
        congrArg (· * ρ (τ * σ)) (h₃ σ (hcomm σ hσ τ hτ))
  have hV := eventually_forall_apply_mem (x := 1) (fun τ g => g⁻¹ * τ * g) (by fun_prop) (by simp) hU
  filter_upwards [eventually_forall_apply_mem (x := 1) (fun δ g => δ * g * δ⁻¹ * g⁻¹) (by fun_prop)
    (by simp) hV] with δ hδ
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq]
  let e := Matrix.toLinAlgEquiv' (R := ℚ_[l]) (n := Fin r)
  let J : Set G := {τ | τ ∈ I ∧ IsNilpotent (ρ τ - 1) ∧ ∀ σ ∈ I, Commute (ρ σ) (ρ τ)}
  have hJ {τ : G} (h : ∀ g, g⁻¹ * τ * g ∈ J) : τ ∈ J := by simpa using h 1
  refine dvd_finrank_maxGenEigenspace (e.toMulEquiv.toMonoidHom.comp ρ) (δ := δ)
    (C := {τ | ∀ g, g⁻¹ * τ * g ∈ J}) (fun τ hτ g h => by simpa [mul_assoc] using hτ (g * h))
    (fun σ hσ τ hτ => ((hJ hτ).2.2 σ (hJ hσ).1).map e)
    (fun τ hτ => by simpa using (hJ hτ).2.1.map e) (fun g h => ?_) hdim
  have hmem : h⁻¹ * (δ * g * δ⁻¹ * g⁻¹) * h ∈ I := by
    simpa [mul_assoc] using hI (h⁻¹ * δ * h) (h⁻¹ * g * h)
  exact ⟨hmem, hδ g h hmem⟩

end MainClauses.AnabelianReciprocity.PadicSection.Count
