import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Sections
noncomputable section
open Filter Topology Set
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_left productMap_right)
namespace ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition.HoledPerfectoidDisc
open C.Rec Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] {Ω Ω' : Geo p} (𝔅 : FarguesFontaineRing Λ) {Z : Set (Pt p R)} {Z' : Set (Pt p S)}
  {φ ψ : Hol Λ.B1.D →ₐ[ℂ_[p]] Ω} {ρ r : ℝ}

variable (Λ) in
def rt (n : ℕ) : Hol Λ.B1.D := BerkovichPoints.coordChar Λ.B1.D 0 (ppow p (-n))

theorem root_zero_eq_coord : rt Λ 0 = Hol.coord _ 0 1 := congrArg (Hol.coord _ 0) (Subtype.ext (by simp [ppow]))
theorem root_add_pow₂ (m k) : rt Λ (m + k) ^ p ^ k = rt Λ m := by
  rw [rt, rt, ← AddChar.map_nsmul_eq_pow]
  exact congrArg _ (Subtype.ext (by rw [AddSubmonoidClass.coe_nsmul]; simp [ppow, zpow_add₀, hp.out.ne_zero]))
theorem root_pow_eq_coord (k) : rt Λ k ^ p ^ k = Hol.coord _ 0 1 := by simpa [root_zero_eq_coord] using root_add_pow₂ (Λ := Λ) 0 k

theorem frob (h : .of φ ∈ spec Λ.B1.D) (h' : .of ψ ∈ spec Λ.B1.D) (m k) : ‖φ (rt Λ (m + k)) - ψ (rt Λ (m + k))‖ ≤ 1 ∧ ∃ c, ‖c‖ ≤ ‖(p : ℂ_[p])‖ ∧
    φ (rt Λ m) - ψ (rt Λ m) = (φ (rt Λ (m + k)) - ψ (rt Λ (m + k))) ^ p ^ k + c * (φ (rt Λ (m + k)) - ψ (rt Λ (m + k))) := by
  have int {φ : Hol Λ.B1.D →ₐ[ℂ_[p]] Ω} (h : .of φ ∈ spec Λ.B1.D) : ∃ a : (NormedField.valuation (K := Ω)).integer, φ (rt Λ (m + k)) = a :=
    ⟨⟨_, show ‖φ (rt Λ (m + k))‖ ≤ 1 from (pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ (m + k)))).1
      (by rw [← norm_pow, ← map_pow, root_pow_eq_coord]; exact (BerkovichPoints.coord_lt h 0).le)⟩, rfl⟩
  obtain ⟨a, ha⟩ := int h
  obtain ⟨b, hb⟩ := int h'
  obtain ⟨c, e⟩ := exists_add_pow_prime_pow_eq hp.out (a - b) b k
  rw [← root_add_pow₂ m k, map_pow, map_pow, ha, hb]
  replace e := congrArg Subtype.val e
  push_cast at e
  refine ⟨(a - b).2, p * (b * c), ?_, by linear_combination e⟩
  rw [norm_mul, ← map_natCast (algebraMap ℂ_[p] Ω), norm_algebraMap']
  exact mul_le_of_le_one_right (norm_nonneg _) (b * c).2

theorem near_iff (hρ : ‖(p : ℂ_[p])‖ < ρ) (h : .of φ ∈ spec Λ.B1.D) (h' : .of ψ ∈ spec Λ.B1.D) (m k) :
    ρ ≤ ‖φ (rt Λ (m + k)) - ψ (rt Λ (m + k))‖ ^ p ^ k ↔ ρ ≤ ‖φ (rt Λ m) - ψ (rt Λ m)‖ := by
  obtain ⟨le, c, hc, e⟩ := frob h h' m k
  rw [e, ← norm_pow, le_iff_le_iff_lt_iff_lt, ← mem_ball_zero_iff, ← mem_ball_zero_iff]
  exact ((IsUltrametricDist.ball_openAddSubgroup Ω ((norm_nonneg _).trans_lt hρ)).1.add_mem_cancel_right
    (mem_ball_zero_iff.2 ((norm_mul_le_of_le hc le).trans_lt (by rwa [mul_one])))).symm

theorem eq_of_near (hρ : ρ ∈ Ioo ‖(p : ℂ_[p])‖ 1) (h : .of φ ∈ spec Λ.B1.D) (h' : .of ψ ∈ spec Λ.B1.D) (e : ∀ m, ‖φ (rt Λ m) - ψ (rt Λ m)‖ ≤ ρ) : φ = ψ := by
  have le (k m) : ‖φ (rt Λ m) - ψ (rt Λ m)‖ ≤ ρ ^ k := by
    induction k generalizing m with
    | zero => exact (e m).trans (by simpa using hρ.2.le)
    | succ k ih =>
      obtain ⟨le, c, hc, eq⟩ := frob h h' m 1
      rw [eq, pow_one, pow_succ']
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (norm_mul_le_of_le (hc.trans hρ.1.le) (ih _)))
      grw [norm_pow, pow_le_pow_of_le_one (norm_nonneg _) le hp.out.two_le, sq, ← norm_mul]
      exact norm_mul_le_of_le (e _) (ih _)
  refine BerkovichPoints.hom_ext h h' (Fin.forall_fin_one.2 fun a => ?_)
  obtain ⟨n, m, rfl⟩ : ∃ n m : ℕ, a = n • ppow p (-m) := let ⟨n, m, e⟩ := a.2; ⟨m, n, Subtype.ext (by
    rw [AddSubmonoidClass.coe_nsmul]; simp [← e, ppow, hp.out.ne_zero])⟩
  simp only [← BerkovichPoints.coords_apply, AddChar.map_nsmul_eq_pow]
  exact congrArg (· ^ n) (eq_of_norm_sub_le_zero (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one ((norm_nonneg _).trans hρ.1.le) hρ.2) (le · m)))

theorem sec_diff (hρ : ρ ∈ Ioo 0 1) : IsCompact (times (ball Λ.B1.D ρ) (ball Λ.B1.D ρ)) ∧
    Sec 𝔅 (times (ball Λ.B1.D ρ) (ball Λ.B1.D ρ)) fun _ φ => 𝔅.one (φ.comp includeLeft) - 𝔅.one (φ.comp includeRight) :=
  ⟨BerkovichPoints.isCompact_times (isCompact_ball _ hρ.2) (isCompact_ball _ hρ.2), .sub (.one _ fun _ h => ball_le hρ h.1) (.one _ fun _ h => ball_le hρ h.2)⟩

theorem norm_bdd (hρ : ρ ∈ Ioo 0 1) : ∃ M, ∀ {Ω : Geo p} (φ : Hol Λ.B1.D →ₐ[ℂ_[p]] Ω), .of φ ∈ ball Λ.B1.D ρ → ‖𝔅.one φ‖ ≤ M := by
  obtain ⟨n, c, e⟩ := (Sec.one (𝔅 := 𝔅) (Z := ball Λ.B1.D ρ) (.id _ _) (ball_le hρ)).cont
  obtain ⟨M, h⟩ := (isCompact_ball _ hρ.2).bddAbove_image c
  exact ⟨M, fun φ m => h ⟨_, m, e _ φ m⟩⟩

theorem of_norm (hρ : ρ ∈ Ioo 0 1) (f : Hol Λ.B1.D) (hr : 0 < r) : ∃ δ > 0, ∀ {Ω : Geo p} (φ ψ : Hol Λ.B1.D →ₐ[ℂ_[p]] Ω),
    .of φ ∈ ball Λ.B1.D ρ → .of ψ ∈ spec Λ.B1.D → ‖𝔅.one φ - 𝔅.one ψ‖ < δ → ‖φ f - ψ f‖ < r := by
  obtain ⟨M, hM⟩ := norm_bdd 𝔅 hρ
  obtain ⟨σ, hσ, bd⟩ := (bdd 𝔅 (M + 1)).exists
  obtain ⟨n, c, e⟩ := (sec_diff 𝔅 hσ).2.cont
  obtain ⟨δ, δ0, H⟩ := ((sec_diff 𝔅 hσ).1.inter_right (isClosed_le (continuous_const (y := r)) (Pt.continuous_val (f ⊗ₜ 1 - 1 ⊗ₜ f)))).exists_forall_le'
    (c.mono inter_subset_left) (a := 0) fun z h => by
      obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
      rw [e _ _ h.1, norm_sub_pos_iff]
      intro e
      have : φ (f ⊗ₜ 1) = φ (1 ⊗ₜ f) := AlgHom.congr_fun ((𝔅.isSec_one Ω).bij.2.1 (by exact ball_le hσ h.1.1) (by exact ball_le hσ h.1.2) e) f
      simpa [this, hr.not_ge] using h.2
  refine ⟨min δ 1, by positivity, fun φ ψ a b lt => not_le.1 fun ge => ?_⟩
  rw [lt_min_iff] at lt
  have := hM φ a
  have m := mem_times (bd φ (ball_le hρ a) (by linarith)) (bd ψ b (by linarith [norm_le_insert (𝔅.one φ) (𝔅.one ψ)]))
  have := H _ ⟨m, by simpa⟩
  rw [e _ _ m, productMap_left, productMap_right] at this
  exact lt.1.not_ge this

theorem to_norm (hρ : ρ ∈ Ioo 0 1) (pρ : ‖(p : ℂ_[p])‖ < ρ) (hr : 0 < r) : ∀ᶠ m in atTop, ∀ {Ω : Geo p} (φ ψ : Hol Λ.B1.D →ₐ[ℂ_[p]] Ω),
    .of φ ∈ ball Λ.B1.D ρ → .of ψ ∈ ball Λ.B1.D ρ → r ≤ ‖𝔅.one φ - 𝔅.one ψ‖ → ρ ≤ ‖φ (rt Λ m) - ψ (rt Λ m)‖ := by
  obtain ⟨k, s⟩ := sec_diff 𝔅 hρ
  obtain ⟨n, c, e⟩ := s.cont
  obtain ⟨t, H⟩ := (k.of_isClosed_subset (c.preimage_isClosed_of_isClosed k.isClosed (isClosed_Ici (a := r))) inter_subset_left).elim_finite_subcover
    (fun m => {z | ρ < z (rt Λ m ⊗ₜ 1 - 1 ⊗ₜ rt Λ m)}) (fun _ => isOpen_lt continuous_const (Pt.continuous_val _)) fun z h => by_contra fun k => by
      obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
      have : φ.comp includeLeft = φ.comp includeRight := eq_of_near ⟨pρ, hρ.2⟩ (ball_le hρ h.1.1) (ball_le hρ h.1.2) (by simpa using k)
      simpa [e _ _ h.1, this, hr.not_ge] using h.2
  filter_upwards [t.eventually_all.2 fun m _ => eventually_ge_atTop m] with m hm Ω φ ψ a b le
  obtain ⟨j, hj, lt⟩ := mem_iUnion₂.1 (H ⟨mem_times a b, by rwa [mem_preimage, e _ _ (mem_times a b), productMap_left, productMap_right]⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hm j hj)
  exact ((near_iff pρ (ball_le hρ a) (ball_le hρ b) j k).2 (le_of_lt (by simpa using lt))).trans
    (pow_le_of_le_one (norm_nonneg _) (frob (ball_le hρ a) (ball_le hρ b) j k).1 (NeZero.ne _))

theorem proper {L E : Type} [NormedField L] [NormedAlgebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] [NormedAddCommGroup E] [NormedSpace L E]
    (V : Submodule L E) [FiniteDimensional L V] : ProperSpace V ∧ IsClosed (V : Set E) :=
  let _ : NontriviallyNormedField L := .ofNormNeOne (let ⟨c, a, b⟩ := NormedField.exists_norm_lt_one ℚ_[p]
    ⟨algebraMap _ L c, by simpa using a, by simpa using b.ne⟩)
  have := FiniteDimensional.proper ℚ_[p] L
  ⟨FiniteDimensional.proper L V, V.closed_of_finiteDimensional⟩

theorem near_trans {a b c : Ω} (h : ‖a - b‖ < r) (k : ‖b - c‖ < r) : ‖a - c‖ < r := by
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)

theorem exists_net (hρ : ρ ∈ Ioo 0 1) (f : Hol Λ.B1.D) (hr : 0 < r) (V : Submodule K (𝔅.B Ω)) [FiniteDimensional K V] :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Hol Λ.B1.D →ₐ[ℂ_[p]] Ω), (∀ j, .of (χ j) ∈ ball Λ.B1.D ρ ∧ 𝔅.one (χ j) ∈ V) ∧
      (∀ i j, i ≠ j → r ≤ ‖χ i f - χ j f‖) ∧ ∀ φ, 𝔅.one φ ∈ V → .of φ ∈ ball Λ.B1.D ρ → ∃ j, ‖φ f - χ j f‖ < r := by
  let s : Setoid {φ : Hol Λ.B1.D →ₐ[ℂ_[p]] Ω // .of φ ∈ ball Λ.B1.D ρ ∧ 𝔅.one φ ∈ V} :=
    ⟨fun a b => ‖a.1 f - b.1 f‖ < r, fun _ => by simpa, fun h => by rwa [norm_sub_rev], near_trans⟩
  suffices Finite (Quotient s) from ⟨Quotient s, .ofFinite _, (·.out.1), (·.out.2),
    fun i j n => not_lt.1 fun h => n (Quotient.out_equiv_out.1 h), fun φ a b => ⟨_, s.symm' (Quotient.mk_out (s := s) ⟨φ, b, a⟩)⟩⟩
  obtain ⟨M, hM⟩ := norm_bdd 𝔅 hρ
  obtain ⟨δ, δ0, H⟩ := of_norm 𝔅 hρ f hr
  have := (proper (p := p) V).1
  obtain ⟨t, -, fin, ht⟩ := (isCompact_closedBall (0 : V) M).finite_cover_balls δ0
  choose c m lt using fun j : Quotient s => mem_iUnion₂.1 (ht (a := ⟨_, j.out.2.2⟩) (mem_closedBall_zero_iff.2 (hM _ j.out.2.1)))
  refine @Finite.of_injective _ t fin _ (Function.Injective.codRestrict m fun i j e => Quotient.out_equiv_out.1 (H _ _ i.out.2.1 (ball_le hρ j.out.2.1) ?_))
  rw [← dist_eq_norm]
  exact (dist_triangle_max _ (c i).1 _).trans_lt (max_lt (lt i) (by rw [e, dist_comm]; exact lt j))

theorem exists_outside (V : Submodule K (𝔅.B Ω)) [FiniteDimensional K V] : ∃ φ, 𝔅.one φ ∉ V ∧ .of φ ∈ spec Λ.B1.D := by
  have hρ : (2⁻¹ : ℝ) ∈ Ioo 0 1 := by norm_num
  obtain ⟨J, _, χ, -, -, H⟩ := exists_net 𝔅 hρ (Hol.coord _ 0 1) (r := 4⁻¹) (by norm_num) V
  obtain ⟨u, hu, k⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset (show (4⁻¹ : ℝ) < 2⁻¹ by norm_num)).1
    ((nhdsGT_le_nhdsNE _).trans (nhdsNE_le_cofinite _) (finite_range fun j => ‖χ j (Hol.coord _ 0 1)‖).compl_mem_cofinite)
  obtain ⟨z, hz⟩ := Ser.exists_norm_btwn p (by norm_num) hu.1
  obtain ⟨t, rfl⟩ := Ser.exists_addChar one_ne_zero z
  obtain ⟨φ, m, e, -⟩ := BerkovichPoints.exists_point Λ.B1.D hρ (fun _ => (algebraMap ℂ_[p] Ω).toMonoidHom.compAddChar t) (by simpa using hz.2.le.trans hu.2)
  refine ⟨φ, fun h => k hz ((H φ h m).imp fun j lt => ?_), ball_le hρ m⟩
  rw [show ‖t 1‖ = ‖φ (Hol.coord _ 0 1)‖ by simp [e]] at hz ⊢
  rw [norm_sub_rev] at lt
  simpa [(lt.trans hz.1).le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (lt.trans hz.1).ne

end ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition.HoledPerfectoidDisc
