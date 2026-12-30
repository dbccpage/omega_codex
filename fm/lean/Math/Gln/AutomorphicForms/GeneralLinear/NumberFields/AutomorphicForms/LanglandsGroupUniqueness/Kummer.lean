import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas

open Filter Topology Matrix Function NumberField IsDedekindDomain
open GaussianFoundations.Motives (GalQ Qbar)
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.KummerP

theorem push {Γ Δ A : Type} [Group Γ] [TopologicalSpace Γ] [Group Δ] [Fintype Δ] [AddCommMonoid A] (res : Γ →* Δ) (s : Surjective res) (V B : Subgroup Γ)
    (l : res.ker ≤ V) (c : Γ → Δ → A) (h1 : IsLocallyConstant c) (h2 : ∀ σ τ x, c (σ * τ) x = c σ x + c τ ((res σ)⁻¹ * x)) (h3 : ∀ w, ∃ b ∈ B, c b = w) :
    ∃ c : Γ → Γ ⧸ V → A, IsLocallyConstant c ∧ (∀ σ τ x, c (σ * τ) x = c σ x + c τ (σ⁻¹ • x)) ∧ ∀ w, ∃ b ∈ B, c b = w := by
  let π (δ : Δ) : Γ ⧸ V := QuotientGroup.mk (surjInv s δ)
  have p (σ : Γ) : π (res σ) = QuotientGroup.mk σ := QuotientGroup.eq.2 (l (by simp [MonoidHom.mem_ker, surjInv_eq]))
  have q (σ : Γ) (δ : Δ) : π ((res σ)⁻¹ * δ) = σ⁻¹ • π δ := by
    obtain ⟨τ, rfl⟩ := s δ
    rw [← map_inv, ← map_mul, p, p]; rfl
  refine ⟨fun τ x => ∑ y, if π y = x then c τ y else 0, h1.comp fun f x => ∑ y, if π y = x then f y else 0, fun σ τ x => ?_, fun w => ?_⟩
  · dsimp only
    rw [← Equiv.sum_comp (Equiv.mulLeft (res σ)⁻¹) fun y => if π y = σ⁻¹ • x then c τ y else 0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.coe_mulLeft, q, smul_left_cancel_iff, h2]
    split_ifs <;> simp
  · obtain ⟨b, m, e⟩ := h3 fun y => if y = res (π y).out then w (π y) else 0
    refine ⟨b, m, funext fun x => ?_⟩
    have : π (res x.out) = x := by rw [p, QuotientGroup.out_eq']
    dsimp only
    rw [e, Finset.sum_eq_single (res x.out) _ (by simp)]
    · simp [this]
    · intro y _ n
      split_ifs with a
      · simp [a, n]
      · rfl

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsGalois k K] [IsAlgClosed K] (E : IntermediateField k K) [FiniteDimensional k E] [IsGalois k E]

theorem cocycle {m : ℕ} (hm : m.Prime) {ζ : E} (hζ : IsPrimitiveRoot ζ m) {a : E} (a0 : a ≠ 0)
    (ha : ∀ (n : Gal(E/k) → ℕ) (x : E), ∏ δ, δ a ^ n δ = x ^ m → ∀ δ, m ∣ n δ) :
    ∃ c : Gal(K/k) → Gal(E/k) → ZMod m, IsLocallyConstant c ∧ (∀ σ τ x, c (σ * τ) x = c σ x + c τ ((AlgEquiv.restrictNormalHom E σ)⁻¹ * x)) ∧
      ∀ w, ∃ b ∈ E.fixingSubgroup, c b = w := by
  have : Fact m.Prime := ⟨hm⟩
  set res : Gal(K/k) →* Gal(E/k) := AlgEquiv.restrictNormalHom E
  have rs (σ : Gal(K/k)) (δ : Gal(E/k)) (x : E) : σ ((((res σ)⁻¹ * δ) x : E) : K) = δ x := by
    rw [← AlgEquiv.restrictNormalHom_apply, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
  have fx {σ : Gal(K/k)} (h : σ ∈ E.fixingSubgroup) : res σ = 1 := by rwa [← E.restrictNormalHom_ker] at h
  let χ := AddChar.zmodChar m hζ.pow_eq_one
  have χi : Injective χ := fun x y e => ZMod.val_injective m (hζ.pow_inj x.val_lt y.val_lt e)
  choose r hr using fun δ : Gal(E/k) => IsAlgClosed.exists_pow_nat_eq ((δ a : E) : K) hm.pos
  have r0 (δ) : r δ ≠ 0 := fun e => by
    have := hr δ
    rw [e, zero_pow hm.ne_zero, eq_comm] at this
    exact a0 (by simpa using this)
  have ex (τ : Gal(K/k)) (δ : Gal(E/k)) : ∃ c, τ (r ((res τ)⁻¹ * δ)) = (δ (χ c) : E) * r δ := by
    have p : IsPrimitiveRoot ((δ ζ : E) : K) m := (hζ.map_of_injective δ.injective).map_of_injective (f := E.val) Subtype.val_injective
    obtain ⟨i, -, e⟩ := p.eq_pow_of_pow_eq_one (ξ := τ (r ((res τ)⁻¹ * δ)) / r δ) (by
      rw [div_pow, ← map_pow, hr, rs, ← hr, div_self (pow_ne_zero _ (r0 δ))])
    exact ⟨i, by rw [AddChar.zmodChar_apply', map_pow, SubmonoidClass.coe_pow, e, div_mul_cancel₀ _ (r0 δ)]⟩
  choose c hc using ex
  have un {τ δ x} (h : τ (r ((res τ)⁻¹ * δ)) = (δ (χ x) : E) * r δ) : c τ δ = x :=
    χi (δ.injective (Subtype.val_injective (mul_right_cancel₀ (r0 δ) ((hc τ δ).symm.trans h))))
  have co (σ τ x) : c (σ * τ) x = c σ x + c τ ((res σ)⁻¹ * x) := un (by
    rw [map_mul, _root_.mul_inv_rev, mul_assoc, AlgEquiv.mul_apply, hc, map_mul, rs, hc, AddChar.map_add_eq_mul, map_mul, MulMemClass.coe_mul]; ring)
  have ze {τ} (h : τ ∈ E.fixingSubgroup) (h' : ∀ δ, τ (r δ) = r δ) (δ) : c τ δ = 0 := un (by simp [fx h, h'])
  refine ⟨c, (IsLocallyConstant.iff_eventually_eq c).2 fun σ => ?_, co, ?_⟩
  · have : ∀ᶠ τ in 𝓝 (1 : Gal(K/k)), τ ∈ E.fixingSubgroup ∧ ∀ δ, τ (r δ) = r δ :=
      Eventually.and (E.fixingSubgroup_isOpen.mem_nhds (one_mem _)) (eventually_all.2 fun δ => (stabilizer_isOpen_of_isIntegral (r δ)).mem_nhds (one_mem _))
    rw [← map_mul_left_nhds_one, eventually_map]
    filter_upwards [this] with τ h
    ext x
    rw [co, ze h.1 h.2, add_zero]
  let φ : E.fixingSubgroup →* Multiplicative (Gal(E/k) → ZMod m) := .mk' (fun τ => .ofAdd (c τ)) fun σ τ => funext fun x => by
    have := co σ τ x
    rwa [fx σ.2, inv_one, one_mul] at this
  let S := AddSubgroup.toZModSubmodule m (Subgroup.toAddSubgroup' φ.range)
  suffices S = ⊤ by
    intro w
    obtain ⟨b, e⟩ : w ∈ S := this ▸ Submodule.mem_top
    exact ⟨b, b.2, e⟩
  by_contra ne
  obtain ⟨f, f0, hf⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 ne)
  let l (δ : Gal(E/k)) : ZMod m := f (Pi.single δ 1)
  choose j _ hj using fun δ : Gal(E/k) => hζ.eq_pow_of_pow_eq_one (ξ := δ⁻¹ ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
  have hχ (δ : Gal(E/k)) (x) : δ (χ x) ^ j δ = χ x := by
    rw [AddChar.zmodChar_apply, ← map_pow, pow_right_comm, hj, map_pow, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have mem : ∏ δ, r δ ^ (j δ * (l δ).val) ∈ E := by
    refine (InfiniteGalois.fixedField_fixingSubgroup E).le ((IntermediateField.mem_fixedField_iff _ _).2 fun τ h => ?_)
    have t (δ) : τ (r δ) = (δ (χ (c τ δ)) : E) * r δ := by simpa [fx h] using hc τ δ
    have z : ∑ δ, (l δ).val • c τ δ = 0 := by
      have : f (c τ) = 0 := hf ⟨⟨τ, h⟩, rfl⟩
      rw [← this, LinearMap.pi_apply_eq_sum_univ]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, smul_eq_mul, mul_comm]
      exact congrArg (_ * f ·) (by ext; simp [Pi.single_apply, eq_comm])
    have o : ∏ δ : Gal(E/k), δ (χ (c τ δ)) ^ (j δ * (l δ).val) = 1 := by
      simp only [pow_mul, hχ, ← AddChar.map_nsmul_eq_pow]
      refine (map_prod χ.toMonoidHom (fun δ => .ofAdd ((l δ).val • c τ δ)) _).symm.trans ?_
      rw [← ofAdd_sum, z]; simp
    have o' := congrArg E.val o
    simp only [map_prod, map_pow, map_one, IntermediateField.coe_val] at o'
    simp only [map_prod, map_pow, t, mul_pow, Finset.prod_mul_distrib, o', one_mul]
  have dv := ha (fun δ => j δ * (l δ).val) ⟨_, mem⟩ (Subtype.ext (by
    simp only [SubmonoidClass.coe_pow, IntermediateField.coe_prod, ← hr, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun δ _ => pow_right_comm _ _ _))
  refine f0 (LinearMap.pi_ext' fun δ => LinearMap.ext_ring ?_)
  rcases hm.dvd_mul.1 (dv δ) with d | d
  · have := hj δ
    rw [(hζ.pow_eq_one_iff_dvd _).2 d, eq_comm, map_eq_one_iff _ (AlgEquiv.injective _)] at this
    exact (hζ.ne_one hm.one_lt this).elim
  · exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt d (ZMod.val_lt _))

omit E in
theorem wreath [CharZero K] (h : ∀ (E : IntermediateField k K) [FiniteDimensional k E], ∃ a : E, a ≠ 0 ∧ ∀ (m : ℕ) (n : Gal(E/k) → ℕ) (x : E), ∏ δ, δ a ^ n δ = x ^ m → ∀ δ, m ∣ n δ) :
    Wreath Gal(K/k) := by
  intro V B m hV hB l hm
  have : NeZero m := ⟨hm.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K m
  obtain ⟨E, s⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).1
    ((hB.2.inter (stabilizer_isOpen_of_isIntegral ζ)).mem_nhds ⟨one_mem _, one_mem _⟩)
  have z : ζ ∈ E.toIntermediateField := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E.toIntermediateField, IntermediateField.mem_fixedField_iff]
    exact fun τ t => (s t).2
  obtain ⟨a, a0, ha⟩ := h E.toIntermediateField
  obtain ⟨c, h1, h2, h3⟩ := cocycle E.toIntermediateField hm (ζ := ⟨ζ, z⟩) (.of_map_of_injective (f := E.toIntermediateField.val) hζ Subtype.val_injective) a0 (ha m)
  refine push _ (AlgEquiv.restrictNormalHom_surjective K) V B ?_ c h1 h2 fun w => (h3 w).imp fun b t => ⟨(s t.1).1, t.2⟩
  rw [IntermediateField.restrictNormalHom_ker]
  exact fun τ t => l (s t).1

end GeneralLinearForms.Unique.KummerP

open GeneralLinearForms.Unique KummerP in
theorem GeneralLinearForms.Unique.s_kummer (h7 : St_value) : St_kummer := by
  refine wreath fun E _ => ?_
  have : NumberField E := {}
  exact h7 E
