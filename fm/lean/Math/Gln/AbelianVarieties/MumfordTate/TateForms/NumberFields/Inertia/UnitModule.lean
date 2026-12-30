import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem forall_pos_of_exists_pos_of_mem_ker {C : Type} [Fintype C] (a : C → C → ℝ)
    (hsum : ∀ c, ∑ c', a c' c = 0) (hneg : ∀ c c', c' ≠ c → a c' c < 0) (x : C → ℝ)
    (hx : ∀ c', ∑ c, x c * a c' c = 0) (h0 : ∃ c, 0 < x c) : ∀ c, 0 < x c := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨c1, hc1⟩ := hcon
  obtain ⟨c0, hc0⟩ := h0
  obtain ⟨P, hP⟩ : ∃ P : Finset C, P = Finset.univ.filter (fun c => 0 < x c) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset C, Q = Finset.univ.filter (fun c => ¬ 0 < x c) := ⟨_, rfl⟩
  have hmP : ∀ c, c ∈ P ↔ 0 < x c := fun c => by simp [hP]
  have hmQ : ∀ c, c ∈ Q ↔ ¬ 0 < x c := fun c => by simp [hQ]
  have hc1Q : c1 ∈ Q := (hmQ c1).mpr (not_lt.mpr hc1)
  have hsplit : ∀ c, ∑ c' ∈ P, a c' c + ∑ c' ∈ Q, a c' c = 0 := by
    intro c
    rw [hP, hQ, Finset.sum_filter_add_sum_filter_not]
    exact hsum c
  have key : ∑ c, x c * ∑ c' ∈ P, a c' c = 0 := by
    have h : ∑ c' ∈ P, ∑ c, x c * a c' c = 0 := Finset.sum_eq_zero (fun c' _ => hx c')
    rw [Finset.sum_comm] at h
    simpa [Finset.mul_sum] using h
  have hQneg : ∀ c, 0 < x c → ∑ c' ∈ Q, a c' c < 0 := by
    intro c hc
    apply Finset.sum_neg
    · intro c' hc'
      apply hneg
      intro h
      rw [h] at hc'
      exact (hmQ c).mp hc' hc
    · exact ⟨c1, hc1Q⟩
  have hterm : ∀ c, 0 ≤ x c * ∑ c' ∈ P, a c' c := by
    intro c
    by_cases hc : 0 < x c
    · have h1 := hQneg c hc
      have h2 := hsplit c
      exact (mul_pos hc (by linarith)).le
    · have hPn : ∑ c' ∈ P, a c' c ≤ 0 := by
        apply Finset.sum_nonpos
        intro c' hc'
        apply le_of_lt
        apply hneg
        intro h
        rw [h] at hc'
        exact hc ((hmP c).mp hc')
      exact mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hc) hPn
  have hpos : 0 < x c0 * ∑ c' ∈ P, a c' c0 := by
    have h1 := hQneg c0 hc0
    have h2 := hsplit c0
    exact mul_pos hc0 (by linarith)
  have : 0 < ∑ c, x c * ∑ c' ∈ P, a c' c :=
    Finset.sum_pos' (fun c _ => hterm c) ⟨c0, Finset.mem_univ _, hpos⟩
  linarith

theorem ker_pos_or_neg_or_zero {C : Type} [Fintype C] (a : C → C → ℝ)
    (hsum : ∀ c, ∑ c', a c' c = 0) (hneg : ∀ c c', c' ≠ c → a c' c < 0) (x : C → ℝ)
    (hx : ∀ c', ∑ c, x c * a c' c = 0) :
    (∀ c, 0 < x c) ∨ (∀ c, x c < 0) ∨ x = 0 := by
  by_cases hp : ∃ c, 0 < x c
  · exact Or.inl (forall_pos_of_exists_pos_of_mem_ker a hsum hneg x hx hp)
  by_cases hn : ∃ c, x c < 0
  · refine Or.inr (Or.inl fun c => ?_)
    have hx' : ∀ c', ∑ c, (-x) c * a c' c = 0 := by
      intro c'
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hx c', neg_zero]
    obtain ⟨c2, hc2⟩ := hn
    have := forall_pos_of_exists_pos_of_mem_ker a hsum hneg (-x) hx' ⟨c2, by simp [hc2]⟩
    simpa using this c
  · push_neg at hp hn
    exact Or.inr (Or.inr (funext fun c => le_antisymm (hp c) (hn c)))

theorem exists_ker_ne_zero_and_range_finiteIndex {C U : Type} [Fintype C] [AddCommGroup U] [Module.Finite ℤ U]
    (π : (C → ℤ) →ₗ[ℤ] U) (hU : Module.finrank ℤ U + 1 = Fintype.card C) (c0 : C)
    (hk : ∀ x, π x = 0 → x c0 = 0 → x = 0) :
    (∃ x, x ≠ 0 ∧ π x = 0) ∧ (LinearMap.range π).toAddSubgroup.FiniteIndex := by
  have hfin : Module.finrank ℤ (C → ℤ) = Fintype.card C := Module.finrank_fintype_fun_eq_card ℤ
  constructor
  · by_contra h
    push_neg at h
    have hinj : Function.Injective π := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hx0
      exact h x hx0 hx
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hfin] at this
    omega
  · have hker : Module.finrank ℤ (LinearMap.ker π) ≤ 1 := by
      let e : LinearMap.ker π →ₗ[ℤ] ℤ := (LinearMap.proj c0).comp (LinearMap.ker π).subtype
      have he : Function.Injective e := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        exact Subtype.ext (hk x (LinearMap.mem_ker.mp x.2) hx)
      have := LinearMap.finrank_le_finrank_of_injective he
      simpa using this
    have h1 := (LinearMap.ker π).finrank_quotient_add_finrank
    rw [LinearEquiv.finrank_eq π.quotKerEquivRange, hfin] at h1
    have h2 := (LinearMap.range π).finrank_quotient_add_finrank
    have h3 : Module.finrank ℤ (U ⧸ LinearMap.range π) = 0 := by omega
    have htor := (Module.finrank_eq_zero_iff_isTorsion).mp h3
    haveI hfq : Finite (U ⧸ LinearMap.range π) := Module.finite_of_fg_torsion _ htor
    haveI : Finite (U ⧸ (LinearMap.range π).toAddSubgroup) := hfq
    exact AddSubgroup.finiteIndex_of_finite_quotient

theorem shift_invariant_submodule_eq_multiples {P : Type} [Fintype P] {m : ℕ} [NeZero m] (K : Submodule ℤ (P × ZMod m → ℤ))
    (c0 : P × ZMod m) (hne : ∃ x ∈ K, x ≠ 0) (hz : ∀ x ∈ K, x c0 = 0 → x = 0)
    (hs : ∀ x ∈ K, x ≠ 0 → ∑ c, x c ≠ 0)
    (hsh : ∀ x ∈ K, (fun s : P × ZMod m => x (s.1, s.2 - 1)) ∈ K) :
    ∃ ρ : P → ℤ, ρ ≠ 0 ∧ ∀ x, x ∈ K ↔ ∃ t : ℤ, x = fun s => t * ρ s.1 := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Submodule ℤ ℤ, I = K.map (LinearMap.proj c0) := ⟨_, rfl⟩
  obtain ⟨g, hgK, hg0⟩ : ∃ g ∈ K, g c0 = Submodule.IsPrincipal.generator I := by
    have hgm := Submodule.IsPrincipal.generator_mem I
    rw [hI] at hgm ⊢
    obtain ⟨g, hg, hgx⟩ := Submodule.mem_map.mp hgm
    exact ⟨g, hg, hgx⟩
  have hgen : ∀ x ∈ K, ∃ t : ℤ, x = t • g := by
    intro x hx
    have hxI : x c0 ∈ I := by
      rw [hI]
      exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨t, ht⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hxI
    refine ⟨t, ?_⟩
    have hmem : x - t • g ∈ K := K.sub_mem hx (K.smul_mem t hgK)
    have h0 : (x - t • g) c0 = 0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, hg0, ht, sub_self]
    exact sub_eq_zero.mp (hz _ hmem h0)
  have hgne : g ≠ 0 := by
    obtain ⟨y, hy, hy0⟩ := hne
    obtain ⟨t, rfl⟩ := hgen y hy
    rintro rfl
    exact hy0 (smul_zero t)
  obtain ⟨u, hu⟩ := hgen _ (hsh g hgK)
  have hsum_shift : ∑ c : P × ZMod m, g (c.1, c.2 - 1) = ∑ c, g c :=
    Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl P) (Equiv.subRight (1 : ZMod m))) _ _
      (fun c => rfl)
  have hu1 : u = 1 := by
    have h := congrArg (fun f : P × ZMod m → ℤ => ∑ c, f c) hu
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
    rw [hsum_shift] at h
    have hS := hs g hgK hgne
    have h' : (u - 1) * ∑ c, g c = 0 := by rw [sub_mul, ← h]; ring
    rcases mul_eq_zero.mp h' with h'' | h''
    · linarith
    · exact absurd h'' hS
  subst hu1
  have hstep : ∀ p j, g (p, j - 1) = g (p, j) := fun p j => by
    have := congrFun hu (p, j)
    simpa using this
  have hconst : ∀ p (k : ℕ), g (p, (k : ZMod m)) = g (p, 0) := by
    intro p k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, ← hstep p ((k + 1 : ℕ) : ZMod m)]
      have hk : ((k + 1 : ℕ) : ZMod m) - 1 = (k : ZMod m) := by push_cast; ring
      rw [hk]
  have hgρ : g = fun s => g (s.1, 0) := by
    funext s
    obtain ⟨p, j⟩ := s
    have := hconst p j.val
    rwa [ZMod.natCast_zmod_val] at this
  refine ⟨fun p => g (p, 0), ?_, ?_⟩
  · intro h0
    apply hgne
    rw [hgρ]
    funext s
    exact congrFun h0 s.1
  · intro x
    constructor
    · intro hx
      obtain ⟨t, rfl⟩ := hgen x hx
      refine ⟨t, ?_⟩
      funext s
      conv_lhs => rw [hgρ]
      simp
    · rintro ⟨t, rfl⟩
      have : (fun s : P × ZMod m => t * g (s.1, 0)) = t • g := by
        funext s
        conv_rhs => rw [hgρ]
        simp
      rw [this]
      exact K.smul_mem t hgK


theorem exists_unit_module {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    [NumberField.IsTotallyComplex F] (τ : L ≃ₐ[F] L) (hτ : ∀ x, x ∈ Subgroup.zpowers τ)
    (σ : Module.End ℤ (Additive (𝓞 L)ˣ))
    (hσ : ∀ x, (((σ x).toMul : 𝓞 L) : L) = τ ((x.toMul : 𝓞 L) : L)) {m : ℕ} [NeZero m]
    (hm : m = Module.finrank F L) (h1 : 1 < m) :
    ∃ (π : (NumberField.InfinitePlace F × ZMod m → ℤ) →ₗ[ℤ] Additive (𝓞 L)ˣ)
      (ρ : NumberField.InfinitePlace F → ℤ), (∀ x, π (fun s => x (s.1, s.2 - 1)) = σ (π x)) ∧
      (LinearMap.range π).toAddSubgroup.FiniteIndex ∧ ρ ≠ 0 ∧
      ∀ x, π x = 0 ↔ ∃ t : ℤ, x = fun s => t * ρ s.1 := by
  classical
  haveI : Fact (1 < m) := ⟨h1⟩
  haveI : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  haveI : NumberField.IsTotallyComplex L := NumberField.isTotallyComplex_of_algebra F L
  have hord : orderOf τ = m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hτ, IsGalois.card_aut_eq_finrank, hm]
  have hτm : τ ^ m = 1 := hord ▸ pow_orderOf_eq_one τ
  have hinj : ∀ x y : Additive (𝓞 L)ˣ,
      ((x.toMul : 𝓞 L) : L) = ((y.toMul : 𝓞 L) : L) → x = y := by
    intro x y h
    exact Additive.toMul.injective (Units.ext (NumberField.RingOfIntegers.coe_injective h))
  have hσk : ∀ (k : ℕ) (x : Additive (𝓞 L)ˣ),
      ((((σ ^ k) x).toMul : 𝓞 L) : L) = (τ ^ k) ((x.toMul : 𝓞 L) : L) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, hσ, ih, pow_succ', AlgEquiv.mul_apply]
  have hσm : σ ^ m = 1 := by
    refine LinearMap.ext fun x => hinj _ _ ?_
    rw [hσk, hτm]
    simp
  have hσpow : ∀ k : ℕ, σ ^ (k % m) = σ ^ k := by
    intro k
    conv_rhs => rw [← Nat.mod_add_div k m, pow_add, pow_mul, hσm, one_pow, mul_one]
  have hcomap : ∀ (g : L ≃ₐ[F] L) (w : NumberField.InfinitePlace L),
      (g • w).comap (algebraMap F L) = w.comap (algebraMap F L) := by
    intro g w
    rw [NumberField.InfinitePlace.comap_smul]
    congr 1
    ext x
    simp
  have hstab : ∀ (w : NumberField.InfinitePlace L) (g : L ≃ₐ[F] L), g • w = w → g = 1 := by
    intro w g hg
    have hun : NumberField.InfinitePlace.IsUnramified F w :=
      NumberField.InfinitePlace.isUnramified_iff.mpr
        (Or.inr (NumberField.IsTotallyComplex.isComplex _))
    have hmem : g ∈ MulAction.stabilizer (L ≃ₐ[F] L) w := hg
    rw [hun.stabilizer_eq_bot] at hmem
    exact Subgroup.mem_bot.mp hmem
  have hsurjF : ∀ v : NumberField.InfinitePlace F, ∃ w : NumberField.InfinitePlace L,
      w.comap (algebraMap F L) = v := fun v => NumberField.InfinitePlace.comap_surjective v
  choose wv hwv using hsurjF
  choose u hu using fun v => NumberField.Units.dirichletUnitTheorem.exists_unit (K := L) (w₁ := wv v)
  obtain ⟨r, hr⟩ : ∃ r : NumberField.InfinitePlace F × ZMod m → NumberField.InfinitePlace L,
      ∀ c, r c = (τ ^ c.2.val) • wv c.1 := ⟨_, fun _ => rfl⟩
  have vl_injective_pair : Function.Injective r := by
    rintro ⟨v, j⟩ ⟨v', j'⟩ h
    rw [hr, hr] at h
    have hv : v = v' := by
      have := congrArg (fun w => w.comap (algebraMap F L)) h
      simpa [hcomap, hwv] using this
    subst hv
    have h2 : ((τ ^ j'.val)⁻¹ * τ ^ j.val) • wv v = wv v := by
      rw [mul_smul, h, inv_smul_smul]
    have h3 := hstab _ _ h2
    rw [inv_mul_eq_one, pow_eq_pow_iff_modEq, hord] at h3
    have h4 : j'.val = j.val := by
      have h5 : j'.val % m = j.val % m := h3
      rwa [Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at h5
    rw [ZMod.val_injective m h4]
  have hr_surj : Function.Surjective r := by
    intro w
    obtain ⟨g, hg⟩ := NumberField.InfinitePlace.exists_smul_eq_of_comap_eq
      (hwv (w.comap (algebraMap F L)))
    have hgp : g ∈ Submonoid.powers τ :=
      (isOfFinOrder_of_finite τ).mem_powers_iff_mem_zpowers.mpr (hτ g)
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff g τ).mp hgp
    have hkm : τ ^ (k % m) = τ ^ k := by
      conv_rhs => rw [← pow_mod_orderOf, hord]
    refine ⟨(w.comap (algebraMap F L), (k : ZMod m)), ?_⟩
    rw [hr]
    simp only
    rw [ZMod.val_natCast, hkm, hk, hg]
  let e : (NumberField.InfinitePlace F × ZMod m) ≃ NumberField.InfinitePlace L :=
    Equiv.ofBijective r ⟨vl_injective_pair, hr_surj⟩
  have hU : Module.finrank ℤ (Additive (𝓞 L)ˣ) + 1 =
      Fintype.card (NumberField.InfinitePlace F × ZMod m) := by
    rw [NumberField.Units.finrank_eq, NumberField.Units.rank, Fintype.card_congr e]
    have : 0 < Fintype.card (NumberField.InfinitePlace L) := Fintype.card_pos
    omega
  obtain ⟨π₀, hπ₀⟩ : ∃ π₀ : NumberField.InfinitePlace F × ZMod m → Additive (𝓞 L)ˣ,
      ∀ c, π₀ c = (σ ^ c.2.val) (Additive.ofMul (u c.1)) := ⟨_, fun _ => rfl⟩
  have hstep : ∀ p (j : ZMod m), σ (π₀ (p, j)) = π₀ (p, j + 1) := by
    intro p j
    simp only [hπ₀]
    rw [ZMod.val_add, ZMod.val_one, hσpow, pow_succ', Module.End.mul_apply]
  obtain ⟨π, hπ⟩ : ∃ π : (NumberField.InfinitePlace F × ZMod m → ℤ) →ₗ[ℤ] Additive (𝓞 L)ˣ,
      ∀ x, π x = ∑ c, x c • π₀ c := ⟨Fintype.linearCombination ℤ π₀, fun x => rfl⟩
  have hequiv : ∀ x, π (fun s => x (s.1, s.2 - 1)) = σ (π x) := by
    intro x
    rw [hπ, hπ, map_sum]
    simp only [map_zsmul]
    exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.subRight (1 : ZMod m))) _ _
      (fun c => by
        rcases c with ⟨p, j⟩
        show _ = x (p, j - 1) • σ (π₀ (p, j - 1))
        rw [hstep, sub_add_cancel])
  obtain ⟨lg, hlg⟩ : ∃ lg : NumberField.InfinitePlace L → Additive (𝓞 L)ˣ →+ ℝ,
      ∀ w x, lg w x = Real.log (w ((x.toMul : (𝓞 L)ˣ) : L)) := by
    refine ⟨fun w => AddMonoidHom.mk' (fun x => Real.log (w ((x.toMul : (𝓞 L)ˣ) : L))) ?_,
      fun w x => rfl⟩
    · intro x y
      simp only [toMul_add, NumberField.Units.coe_mul, map_mul]
      exact Real.log_mul
        (NumberField.InfinitePlace.pos_iff.mpr (NumberField.Units.coe_ne_zero _)).ne'
        (NumberField.InfinitePlace.pos_iff.mpr (NumberField.Units.coe_ne_zero _)).ne'
  have hlog_pi : ∀ w x, lg w (π x) = ∑ c, (x c : ℝ) * lg w (π₀ c) := by
    intro w x
    rw [hπ, map_sum]
    simp [map_zsmul, zsmul_eq_mul]
  have hsum0 : ∀ y : Additive (𝓞 L)ˣ, ∑ w, lg w y = 0 := by
    intro y
    have h := NumberField.Units.sum_mult_mul_log (y.toMul)
    simp only [NumberField.IsTotallyComplex.mult_eq, Nat.cast_ofNat] at h
    rw [← Finset.mul_sum] at h
    simp only [hlg]
    linarith
  have hcoe : ∀ c, (((π₀ c).toMul : (𝓞 L)ˣ) : L) = (τ ^ c.2.val) (((u c.1 : (𝓞 L)ˣ)) : L) := by
    intro c
    rw [hπ₀]
    exact hσk _ _
  have hneg : ∀ c c', c' ≠ c → lg (r c') (π₀ c) < 0 := by
    intro c c' hcc
    rw [hlg, hcoe]
    have hne : (τ ^ c.2.val)⁻¹ • r c' ≠ wv c.1 := by
      intro h
      apply hcc
      apply vl_injective_pair
      rw [inv_smul_eq_iff] at h
      rw [h, hr c]
    have key : ((τ ^ c.2.val)⁻¹ • r c') (((u c.1 : (𝓞 L)ˣ)) : L) =
        r c' ((τ ^ c.2.val) (((u c.1 : (𝓞 L)ˣ)) : L)) := by
      rw [NumberField.InfinitePlace.smul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_symm]
    rw [← key]
    exact hu c.1 _ hne
  have hsumA : ∀ c, ∑ c', lg (r c') (π₀ c) = 0 := by
    intro c
    rw [Fintype.sum_equiv e (fun c' => lg (r c') (π₀ c)) (fun w => lg w (π₀ c)) (fun c' => rfl)]
    exact hsum0 _
  have hrel : ∀ x, π x = 0 → ∀ c', ∑ c, (x c : ℝ) * lg (r c') (π₀ c) = 0 := by
    intro x hx c'
    rw [← hlog_pi, hx, map_zero]
  have hsign : ∀ x, π x = 0 → (∀ c, 0 < (x c : ℝ)) ∨ (∀ c, (x c : ℝ) < 0) ∨
      (fun c => (x c : ℝ)) = 0 := fun x hx =>
    ker_pos_or_neg_or_zero (fun c' c => lg (r c') (π₀ c)) hsumA hneg (fun c => (x c : ℝ)) (hrel x hx)
  obtain ⟨v0⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  have hk : ∀ x, π x = 0 → x (v0, 0) = 0 → x = 0 := by
    intro x hx h0
    rcases hsign x hx with h | h | h
    · have := h (v0, 0)
      simp [h0] at this
    · have := h (v0, 0)
      simp [h0] at this
    · funext c
      have := congrFun h c
      simpa using this
  have hs : ∀ x ∈ LinearMap.ker π, x ≠ 0 → ∑ c, x c ≠ 0 := by
    intro x hx hx0 hs0
    have hs0' : ∑ c, (x c : ℝ) = 0 := by rw [← Int.cast_sum, hs0, Int.cast_zero]
    rcases hsign x (LinearMap.mem_ker.mp hx) with h | h | h
    · have := Finset.sum_pos (fun c _ => h c) (Finset.univ_nonempty (α := NumberField.InfinitePlace F × ZMod m))
      linarith
    · have := Finset.sum_neg (fun c _ => h c) (Finset.univ_nonempty (α := NumberField.InfinitePlace F × ZMod m))
      linarith
    · apply hx0
      funext c
      have := congrFun h c
      simpa using this
  obtain ⟨⟨x1, hx1, hx1k⟩, hfi⟩ := exists_ker_ne_zero_and_range_finiteIndex π hU (v0, 0) hk
  obtain ⟨ρ, hρ, hK⟩ := shift_invariant_submodule_eq_multiples (LinearMap.ker π) (v0, 0) ⟨x1, LinearMap.mem_ker.mpr hx1k, hx1⟩
    (fun x hx => hk x (LinearMap.mem_ker.mp hx)) hs
    (fun x hx => LinearMap.mem_ker.mpr (by rw [hequiv, LinearMap.mem_ker.mp hx, map_zero]))
  refine ⟨π, ρ, hequiv, hfi, hρ, fun x => ?_⟩
  rw [← LinearMap.mem_ker]
  exact hK x

end MumfordTateTateForms
