import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootLifting.FiniteOrderCharacters

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Polynomial Matrix Multiplicative Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SO.U (proP_surfaceGroup₂ u_as)

theorem exists_lt_one_lt_pow {ε : ℝ} (ε0 : 0 ≤ ε) (ε1 : ε < 1) (D : ℕ) : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ε < t ^ D := by
  have d0 : (0 : ℝ) < D + 1 := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (1 - ε) / (D + 1) := ⟨_, rfl⟩
  have e : (D + 1) * x = 1 - ε := by rw [hx]; field_simp
  have x0 : 0 < x := hx ▸ div_pos (sub_pos.2 ε1) d0
  have x1 : x ≤ 1 := by
    rw [hx, div_le_one d0]
    have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    linarith
  have b := one_add_mul_le_pow (a := -x) (by linarith) D
  refine ⟨1 + -x, by linarith, by linarith, lt_of_lt_of_le ?_ b⟩
  nlinarith

theorem pow_card_le_multiset_prod₂ {α : Type} (f : α → ℝ) {t : ℝ} (t0 : 0 ≤ t) (s : Multiset α) (h : ∀ μ ∈ s, t ≤ f μ) : t ^ s.card ≤ (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (h a (Multiset.mem_cons_self a s)) (ih fun μ m => h μ (Multiset.mem_cons_of_mem m)) (pow_nonneg t0 _) (t0.trans (h a (Multiset.mem_cons_self a s)))

theorem exists_lt_of_multiset_prod_le {α : Type} (f : α → ℝ) {ε t : ℝ} {D : ℕ} (t0 : 0 ≤ t) (t1 : t < 1) (h : ε < t ^ D) (s : Multiset α) (c : s.card ≤ D) (le : (s.map f).prod ≤ ε) : ∃ μ ∈ s, f μ < t := by
  by_contra! H
  have a := pow_card_le_multiset_prod₂ f t0 s H
  have b := pow_le_pow_of_le_one t0 t1.le c
  linarith

variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}

theorem continuous_and_map_mul_restrict {W : Subgroup Y.Q} {κ : MulAut Y.Q} (cκ : Continuous κ) {κ' : W → W} (h : ∀ y, (κ' y : Y.Q) = κ y) : Continuous κ' ∧ ∀ u v, κ' (u * v) = κ' u * κ' v :=
  ⟨continuous_induced_rng.2 ((cκ.comp continuous_subtype_val).congr fun y => (h y).symm), fun u v => Subtype.ext (by simp [h])⟩

theorem exists_near_eigenvalues_of_abelian_step {V O N : Subgroup Y.Q} (ab : IsOpenAbelianQuotient O V) (no : N ≤ O) (cr : IsOpenCharacteristicSubgroup N) {κ : MulAut Y.Q} (cκ : Continuous κ) (hκ : ∀ y, κ y * y⁻¹ ∈ N) :
    ∃ (δ : ℝ) (D : ℕ), 0 ≤ δ ∧ δ < 1 ∧ ∀ (ψ : V →* ℂ_[p]) (κV : V → V) (κO : O → O), (∀ y, (κV y : Y.Q) = κ y) → (∀ y, (κO y : Y.Q) = κ y) → Continuous ψ → (∃ n, ∀ u, ψ u ^ p ^ n = 1) → (∀ u, ψ (κV u) = ψ u) →
      (∀ μ, isCohomologyEigenvalue ψ κV μ → ‖μ‖ ≤ 1) → ∀ y₀ : V, δ < ‖ψ y₀ - 1‖ → ∀ t, isCohomologyEigenvalue (ψ.comp (Subgroup.inclusion ab.2.1)) κO t →
      ∃ s : Multiset ℂ_[p], s.card ≤ D ∧ (∀ μ ∈ s, isCohomologyEigenvalue ψ κV μ) ∧ (s.map fun μ => ‖t - μ‖).prod ≤ δ / ‖ψ y₀ - 1‖ := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨h, x, h0, cV, dn, kz⟩ := exists_generators_cocycle_values (p := p) (Subgroup.isOpen_mono ab.2.1 ab.1)
  obtain ⟨h', x', -, -, -, kz'⟩ := exists_generators_cocycle_values (p := p) ab.1
  obtain ⟨e, he⟩ := Y.pro ⟨N, cr.1⟩
  have nn : N.Normal := ⟨fun y m q => cr.2 (MulAut.conj q) (show Continuous fun y => q * y * q⁻¹ by fun_prop) y m⟩
  obtain ⟨δ, δ0, δ1, hδ⟩ := exists_norm_root_of_unity_sub_one_le (p := p) e
  refine ⟨δ, Fintype.card (Fin h ⊕ Fin h), δ0, δ1, fun ψ κV κO hV hO cψ ⟨n, pn⟩ kψ hμ y₀ hy t ev => ?_⟩
  obtain ⟨cκV, mκV⟩ := continuous_and_map_mul_restrict cκ hV
  obtain ⟨cκO, mκO⟩ := continuous_and_map_mul_restrict cκ hO
  have n1 : ∀ u, ‖ψ u‖ ≤ 1 := fun u => (norm_eq_one_of_pow_eq_one_padicComplex (pow_ne_zero n hp.ne_zero) (pn u)).le
  have cζ : ∀ ζ : charactersTrivialOnSubgroup p ab.2.1, Continuous (ψ * ζ.1) := fun ζ => cψ.mul (trivialOn_mem_finiteOrderCharacters ab ζ).continuous
  have kζ : ∀ (ζ : charactersTrivialOnSubgroup p ab.2.1) u, ζ.1 (κV u) = ζ.1 u := fun ζ u => by
    have m : (κV u * u⁻¹).1 ∈ O := by
      change (κV u : Y.Q) * (u : Y.Q)⁻¹ ∈ O
      rw [hV]
      exact no (hκ u)
    calc ζ.1 (κV u) = ζ.1 (κV u * u⁻¹ * u) := by rw [inv_mul_cancel_right]
    _ = ζ.1 u := by rw [map_mul, trivialCharacter_apply_eq_one_of_mem ab ζ m, one_mul]
  obtain ⟨ζ, evζ⟩ := exists_twist_isCohomologyEigenvalue ab cψ (fun y => Subtype.ext ((hO y).trans (hV (Subgroup.inclusion ab.2.1 y)).symm)) cκV mκV cκO mκO kψ kζ (fun ζ => (finite_cocycles_and_finrank_le_card (kz _ (cζ ζ)).2).1) (finite_cocycles_and_finrank_le_card (kz' _ (cψ.comp (continuous_inclusion ab.2.1))).2).1 ev
  have ζp : ∀ u, ζ.1 u ^ p ^ e = 1 := fun u => by
    rw [← map_pow]
    refine trivialCharacter_apply_eq_one_of_mem ab ζ (no ?_)
    have := N.pow_index_mem (u : Y.Q)
    rwa [show N.index = p ^ e from he] at this
  have hd : ∀ u, ‖ψ u - (ψ * ζ.1) u‖ ≤ δ := fun u => by
    rw [MonoidHom.mul_apply, show ψ u - ψ u * ζ.1 u = -(ψ u * (ζ.1 u - 1)) by ring, norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (n1 u)).trans (hδ _ (ζp u))
  have : Nonempty (Fin h ⊕ Fin h) := ⟨.inl ⟨0, h0⟩⟩
  obtain ⟨i₀, mx⟩ := Finite.exists_max fun i => ‖ψ (x i) - 1‖
  have le : ‖ψ y₀ - 1‖ ≤ ‖ψ (x i₀) - 1‖ := dn (nearOneSubgroup ψ n1 _ (norm_nonneg _)) (isClosed_le (cψ.sub continuous_const).norm continuous_const) mx y₀
  have dr := hy.trans_le le
  obtain ⟨l1, l2⟩ := exists_near_cocycle_lift dn cψ (fun w => ((kz ψ cψ).1 w).1) (fun c hc => ((kz _ (cζ ζ)).1 _).2 ⟨c, hc, rfl⟩) n1 hd i₀ mx dr
  have := (finite_cocycles_and_finrank_le_card (kz ψ cψ).2).1
  obtain ⟨A, on⟩ := exists_induced_cohomology_operator (fun c m => comp_mem_continuousTwistedCocycles₂ cκV mκV kψ m) kψ
  obtain ⟨s, sc, se, an⟩ := exists_eigenvalues_aeval_mem_Bc on
  refine ⟨s, sc.trans_le (finite_cocycles_and_finrank_le_card (kz ψ cψ).2).2, se, (prod_norm_sub_eigenvalue_le (cζ ζ) l1 rfl hd dr kψ (fun u => by
    change ψ (κV u) * ζ.1 (κV u) = ψ u * ζ.1 u
    rw [kψ, kζ]) l2 s (fun μ m => hμ μ (se μ m)) an evζ).trans ?_⟩
  exact div_le_div_of_nonneg_left δ0 (δ0.trans_lt hy) le
end ProPGrothendieck.SO.A
