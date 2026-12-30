import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.Cusp

variable {G H : Type} [Group G] [Group H] {ℓ : ℕ} [Fact ℓ.Prime] {g n : ℕ} {a b : Fin g → G}
  {c : Fin n → G}

theorem map_zpow_of_map_mul {φ : G → ℚ_[ℓ]} (h : ∀ x y, φ (x * y) = φ x + φ y) (x : G) (m : ℤ) :
    φ (x ^ m) = m * φ x :=
  (congrArg Multiplicative.toAdd
    (map_zpow (MonoidHom.mk' (fun x => Multiplicative.ofAdd (φ x)) h) x m)).trans (zsmul_eq_mul _ _)

theorem sum_eq_zero_of_map_mul {A : Type} [AddCommGroup A] (hw : surfaceWord a b c = 1) {φ : G → A}
    (h : ∀ x y, φ (x * y) = φ x + φ y) : ∑ i, φ (c i) = 0 := by
  let f : G →* Multiplicative A := .mk' (fun x => .ofAdd (φ x)) h
  have : ∏ i, f (c i) = 1 := by
    simpa [surfaceWord, List.prod_ofFn] using
      (Layers.Cusps.map_surfaceWord f).symm.trans (congrArg f hw)
  exact this

theorem exists_forall_zpow_mem (U : Subgroup G) [Finite (G ⧸ U)] :
    ∃ m : ℤ, (m : ℚ_[ℓ]) ≠ 0 ∧ ∀ x : G, x ^ m ∈ U := by
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨U.normalCore.index, by simpa using Subgroup.FiniteIndex.index_ne_zero,
    fun x => by simpa using U.normalCore_le (U.normalCore.pow_index_mem x)⟩

theorem inv_conj_zpow (d x : G) (m : ℤ) : (d⁻¹ * x * d) ^ m = d⁻¹ * x ^ m * d := by
  simpa using conj_zpow (a := d⁻¹) (b := x) (i := m)

theorem zpow_smul_eq_self {U : Subgroup G} {m : ℤ} (hm : ∀ x : G, x ^ m ∈ U) (x : G) (s : G ⧸ U) :
    x ^ m • s = s := by
  induction s using QuotientGroup.induction_on with | H d => ?_
  refine (QuotientGroup.eq.2 ?_).symm
  simpa only [smul_eq_mul, ← mul_assoc, inv_conj_zpow] using hm (d⁻¹ * x * d)

variable [TopologicalSpace G] [TopologicalSpace H]

structure IsHomogeneous (ψ : G → ℚ_[ℓ]) : Prop where
  continuous : Continuous ψ
  map_zpow : ∀ (x : G) (m : ℤ), ψ (x ^ m) = m * ψ x

structure IsAdditiveOn (U : Subgroup G) (ψ : G → ℚ_[ℓ]) : Prop extends IsHomogeneous ψ where
  map_mul : ∀ x ∈ U, ∀ y ∈ U, ψ (x * y) = ψ x + ψ y

variable {U : Subgroup G} {ψ : G → ℚ_[ℓ]}

theorem IsHomogeneous.comp (h : IsHomogeneous ψ) (f : H →* G) (hf : Continuous f) :
    IsHomogeneous fun x => ψ (f x) :=
  ⟨h.continuous.comp hf, fun x m => by rw [f.map_zpow, h.map_zpow]⟩

theorem isAdditiveOn_extend [IsTopologicalGroup G] {m : ℤ} (hm : ∀ x : G, x ^ m ∈ U) {φ : U → ℚ_[ℓ]}
    (hc : Continuous φ) (h : ∀ x y, φ (x * y) = φ x + φ y) :
    IsAdditiveOn U fun x => φ ⟨x ^ m, hm x⟩ / (m : ℚ_[ℓ]) where
  continuous := by fun_prop
  map_zpow x k := by
    rw [← mul_div_assoc, ← map_zpow_of_map_mul h]
    exact congrArg (φ · / (m : ℚ_[ℓ])) (Subtype.ext (zpow_comm x k m))
  map_mul x hx y hy := by
    change φ ((⟨x, hx⟩ * ⟨y, hy⟩) ^ m) / m = φ (⟨x, hx⟩ ^ m) / m + φ (⟨y, hy⟩ ^ m) / m
    simp only [map_zpow_of_map_mul h, h, mul_add, add_div]

theorem IsAdditiveOn.map_conj [Finite (G ⧸ U)] (h : IsAdditiveOn U ψ) {u : G} (hu : u ∈ U) (x : G) :
    ψ (u * x * u⁻¹) = ψ x := by
  obtain ⟨m, h0, hm⟩ := exists_forall_zpow_mem (ℓ := ℓ) U
  refine mul_left_cancel₀ h0 (add_right_cancel (b := ψ u) ?_)
  rw [← h.map_zpow, ← h.map_zpow, ← h.map_mul _ (hm _) _ hu, conj_zpow, inv_mul_cancel_right,
    h.map_mul _ hu _ (hm _), add_comm]

theorem IsAdditiveOn.exists_transfer [Fintype (G ⧸ U)] (h : IsAdditiveOn U ψ) :
    ∃ φ : G → ℚ_[ℓ], (∀ x y, φ (x * y) = φ x + φ y) ∧
      ∀ x, φ x = ∑ s : G ⧸ U, ψ (s.out⁻¹ * x * s.out) := by
  obtain ⟨m, h0, hm⟩ := exists_forall_zpow_mem (ℓ := ℓ) U
  have hU (x : G) (s : G ⧸ U) : (x • s).out⁻¹ * x * s.out ∈ U := by
    rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq']
    exact (MulAction.Quotient.mk_smul_out U x s).symm
  let φ (x : G) := ∑ s : G ⧸ U, ψ ((x • s).out⁻¹ * x * s.out)
  have hφ (x y) : φ (x * y) = φ x + φ y := by
    simp only [φ]
    rw [← (MulAction.bijective y).sum_comp fun s : G ⧸ U => ψ ((x • s).out⁻¹ * x * s.out),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← h.map_mul _ (hU _ _) _ (hU _ _)]
    simp [mul_assoc, mul_smul]
  refine ⟨φ, hφ, fun x => mul_left_cancel₀ h0 ?_⟩
  rw [← map_zpow_of_map_mul hφ, Finset.mul_sum]
  simp only [φ, zpow_smul_eq_self hm, ← h.map_zpow, inv_conj_zpow]

theorem IsAdditiveOn.sum_loops [Fintype (G ⧸ U)] (h : IsAdditiveOn U ψ)
    (hw : surfaceWord a b c = 1) : ∑ i, ∑ s : G ⧸ U, ψ (s.out⁻¹ * c i * s.out) = 0 := by
  obtain ⟨φ, hφ, he⟩ := h.exists_transfer
  simpa only [he] using sum_eq_zero_of_map_mul hw hφ

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.Cusp
