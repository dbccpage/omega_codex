import Gln.ArtinConjecture.AllFields.IwahoriLevel.Membership
import Gln.ArtinConjecture.AllFields.Assembly.NullHomotopy.CayleyHamilton
noncomputable section
open CategoryTheory Topology
namespace ArtinAllFields.Top.StageAnnihilator
open Loc
variable {F Λ : Type} [NormedField F] [CommRing Λ] {A U U' : Subgroup Fˣ} {ϖ : Fˣ}

theorem exists_zpow_mul (h : IsUniformizer ϖ) (x : Fˣ) : ∃ n : ℤ, ∃ u ∈ units F, x = ϖ ^ n * u := by
  have p := norm_pos_iff.2 ϖ.ne_zero
  obtain ⟨n, a, b⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 x.ne_zero) ((one_lt_inv₀ p).2 h.1)
  rw [inv_zpow] at a b
  have e : ‖((ϖ ^ (n + 1) * x : Fˣ) : F)‖ = ‖(ϖ : F)‖ ^ (n + 1) * ‖(x : F)‖ := by simp
  refine ⟨-(n + 1), ϖ ^ (n + 1) * x, IwahoriGroup₂.mem_units.2 (le_antisymm ?_ (not_lt.1 fun l => (h.2 _ l).not_gt ?_)), by group⟩ <;> rw [e]
  · rwa [← le_inv_mul_iff₀ (zpow_pos p _), mul_one]
  · rw [zpow_add_one₀ p.ne', mul_right_comm]
    exact lt_mul_of_one_lt_left p ((inv_lt_iff_one_lt_mul₀' (zpow_pos p _)).1 a)

theorem exists_decomp (h : IsUniformizer ϖ) (hU : U ⊔ U' = units F) (z : Fˣ ⧸ A) :
    ∃ (n : ℤ) (x : U.map (QuotientGroup.mk' A)) (y : U'.map (QuotientGroup.mk' A)), z = QuotientGroup.mk (ϖ ^ n) * x.1 * y.1 := by
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨n, u, hu, rfl⟩ := exists_zpow_mul h z
  obtain ⟨x, hx, y, hy, rfl⟩ := Subgroup.mem_sup.1 (hU.ge hu)
  exact ⟨n, ⟨_, x, hx, rfl⟩, ⟨_, y, hy, rfl⟩, by simp [mul_assoc]⟩

theorem zpow_mul_eq_one (h : IsUniformizer ϖ) (hA : A ≤ units F) (hU : U ≤ units F) (n : ℤ) (x : U.map (QuotientGroup.mk' A))
    (e : QuotientGroup.mk (ϖ ^ n) * x.1 = 1) : n = 0 ∧ x = 1 := by
  suffices n = 0 from ⟨this, by simpa [this] using e⟩
  obtain ⟨_, u, hu, rfl⟩ := x
  have := IwahoriGroup₂.mem_units.1 (hA ((QuotientGroup.eq_one_iff (ϖ ^ n * u)).1 e))
  exact (zpow_eq_one_iff_right₀ (norm_nonneg _) h.1.ne).1 (by simpa [IwahoriGroup₂.mem_units.1 (hU hu)] using this)

theorem le_units_of_compact (h : IsCompact (A : Set Fˣ)) : A ≤ units F := by
  obtain ⟨x, hx, m⟩ := h.exists_isMaxOn ⟨1, A.one_mem⟩ (Units.continuous_val (M := F)).norm.continuousOn
  have l (u) (hu : u ∈ A) : ‖(u : F)‖ ≤ 1 := by simpa using isMaxOn_iff.1 m _ (A.mul_mem hx hu)
  exact fun u hu => IwahoriGroup₂.mem_units.2 ((l u hu).antisymm ((inv_le_one₀ (norm_pos_iff.2 u.ne_zero)).1 (by simpa using l _ (A.inv_mem hu))))

theorem isOpen_of_tame (h : IsTame A) : IsOpen (A : Set Fˣ) :=
  A.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset
    ((isOpen_lt (Units.continuous_val.sub (continuous_const (y := (1 : F)))).norm (continuous_const (y := 1))).mem_nhds (by simp)) h.mem)

theorem relIndex_units [ProperSpace F] (h : IsOpen (A : Set Fˣ)) : A.relIndex (units F) ≠ 0 := by
  have : IsCompact (units F : Set Fˣ) := by
    rw [show (units F : Set Fˣ) = Units.val ⁻¹' Metric.sphere (0 : F) 1 by ext; simp [IwahoriGroup₂.mem_units]]
    exact Units.isEmbedding_val₀.isInducing.isCompact_preimage' (isCompact_sphere _ _) fun x hx => ⟨.mk0 x (by rintro rfl; simp at hx), rfl⟩
  have : CompactSpace (units F) := isCompact_iff_compactSpace.1 this
  have := (A.subgroupOf (units F)).quotient_finite_of_isOpen (h.preimage continuous_subtype_val)
  exact Subgroup.index_ne_zero_of_finite

theorem exists_descend {G M : Type} [CommGroup G] [Monoid M] {A U W : Subgroup G} (le : U ≤ W) (e : W →* M) (h : ∀ u : W, u.1 ∈ A → e u = 1) :
    ∃ e' : U.map (QuotientGroup.mk' A) →* M, ∀ u, e' ((QuotientGroup.mk' A).subgroupMap U u) = e (Subgroup.inclusion le u) :=
  ⟨(Units.coeHom M).comp (MonoidHom.liftOfSurjective _ ((QuotientGroup.mk' A).subgroupMap_surjective U)
    ⟨(e.comp (Subgroup.inclusion le)).toHomUnits, fun u hu => Units.ext (h _ ((QuotientGroup.eq_one_iff u.1).1 (congrArg Subtype.val hu)))⟩), by simp⟩

theorem isNilpotent_of_ne_top [Finite Λ] [IsLocalRing Λ] {I : Ideal Λ} (h : I ≠ ⊤) : IsNilpotent I := by
  obtain ⟨n, e⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal Λ).1 inferInstance
  exact ⟨n, bot_unique ((Ideal.pow_right_mono (IsLocalRing.le_maximalIdeal h) n).trans e.le)⟩

theorem pow_sub_one_mem {M : Ideal Λ} {p : ℕ} (hp : (p : Λ) ∈ M) {x : Λ} (h : x - 1 ∈ M) (n : ℕ) : x ^ p ^ n - 1 ∈ M ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_mul, ← mul_geom_sum]
    refine Ideal.mul_mem_mul ih (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    simpa [Ideal.Quotient.eq.2 h] using Ideal.Quotient.eq_zero_iff_mem.2 hp

theorem exists_exponent [Finite Λ] [IsLocalRing Λ] {p : ℕ} (hp : IsNilpotent (p : Λ)) :
    ∃ a, ((p ^ a : ℕ) : Λ) = 0 ∧ ∀ I : Ideal Λ, I ≠ ⊤ → ∀ f : Polynomial Λ, f - 1 ∈ I.map Polynomial.C → f ^ p ^ a = 1 := by
  obtain ⟨n, e⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal Λ).1 inferInstance
  have m : (p : Λ) ∈ IsLocalRing.maximalIdeal Λ := hp.not_isUnit
  refine ⟨n, by simpa [e] using Ideal.pow_mem_pow m n, fun I hI f hf => ?_⟩
  have := pow_sub_one_mem (p := p) (by simpa using Ideal.mem_map_of_mem Polynomial.C m) (Ideal.map_mono (IsLocalRing.le_maximalIdeal hI) hf) n
  simpa [← Ideal.map_pow, e, sub_eq_zero] using this

theorem distinguished_prod {I : Ideal Λ} {g : ℕ} {f : ℕ → Polynomial Λ} (n : ℕ) (h : ∀ i < n, Distinguished I g (f i)) :
    Distinguished I (g * n) (∏ i ∈ Finset.range n, f i) := by
  refine ⟨(Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i m => (h i (Finset.mem_range.1 m)).1).trans (by simp [mul_comm])),
    Ideal.mem_map_C_iff.1 (Ideal.Quotient.eq.1 ?_)⟩
  rw [map_prod, Finset.prod_congr rfl fun i m => Ideal.Quotient.eq.2 (Ideal.mem_map_C_iff.2 (h i (Finset.mem_range.1 m)).2)]
  simp [pow_mul]

theorem null_eqEnd_of_dvd {B V Γ Δ : Type} [CommRing B] [Algebra Λ B] [AddCommGroup V] [Module Λ V] [Module B V] [IsScalarTower Λ B V] [Group Γ]
    {ρ : Representation B Γ V} {δ e : Δ → B} {b c : B} {k : ℕ} (h : Null (eqEnd Λ ρ δ e b) k) (d : b ∣ c) : Null (eqEnd Λ ρ δ e c) k := by
  obtain ⟨x, rfl⟩ := d
  rw [show eqEnd Λ ρ δ e (b * x) = eqEnd Λ ρ δ e x ≫ eqEnd Λ ρ δ e b from Rep.hom_ext (DFunLike.ext _ _ fun v : eqOn V δ e => mul_smul b x v)]
  exact h.comp_left _
end ArtinAllFields.Top.StageAnnihilator
