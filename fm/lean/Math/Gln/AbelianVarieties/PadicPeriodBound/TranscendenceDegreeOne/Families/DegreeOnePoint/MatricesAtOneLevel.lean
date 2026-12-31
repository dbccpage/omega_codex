import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.DegreeOnePoint.RowsOfJets

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw MumfordTateTateForms.LU Rc Cx Cx.Pt
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
variable {e : BoxSides c.b c.V} {i : Fin n} {x : ℂ_[p]} {H : ℕ → ℕ} {rep : ∀ j, (c.X j).G → (c.X j).G} {L : IntermediateField π.Kx ℂ_[p]} {ι : ExponentialSizeIndexSets c.b}
abbrev Au (π : c.Pt p) := ℂ_[p] ≃ₐ[π.Kx] ℂ_[p]
variable (rep L e x H) in
structure OLv (Λ : π.Loc) (o : BoxSides c.b (Fin n)) (t : ∀ j, (c.X j).G → Equiv.Perm (ι.ι j)) {Γ : Type} [Group Γ] [Fintype Γ] (res : Au π →* Γ) (ϑ : ℂ_[p]) (η j : ℕ)
    (κ : (c.X j).G → Γ) (mv : (c.X j).G → Γ → (c.X j).G) (a : ℂ_[p]) (M B : Matrix (c.X j).G (c.X j).G ℂ_[p])
    (P : Matrix (((ι.ι j × ExponentBox₅ (Λ.a.e j)) × ExponentBox₅ (o.e j) × (c.X j).G) × Γ × Fin c.d₀) ((ι.ι j × ((c.X j).G × Fin c.d₀) × ExponentBox₅ (e.e j)) × Γ) (MvPolynomial Bool ℤ)) : Prop where
  cls : ∀ σ τ, κ σ = res τ ↔ ∃ τ' : Au π, (∀ x ∈ L, τ' x = τ x) ∧ ∀ f, π.φ j (σ.1 f) = τ' (π.φ j ((rep j σ).1 f))
  mem : (∀ τ : Au π, τ ϑ ∈ PadicFieldIntegerSubring (π.o.k j)) ∧ a ∈ PadicFieldIntegerSubring (π.o.k j) ∧ π.o.PadicMatrixCondition j M ∧ π.o.PadicMatrixCondition j B ∧ ∀ y z, a * JetRowsData π e o Λ.a Λ.w j y z ∈ PadicFieldIntegerSubring (π.o.k j)
  big : ((p : ℝ) ^ η)⁻¹ ≤ ‖a‖
  low : ∀ y z, Low (H j) (P y z)
  crd : ∀ γ, Nat.card {σ // κ σ = γ} * Nat.card Γ = Nat.card (c.X j).G
  inv : ∀ σ σ' s s', κ σ = κ σ' → ∑ y, M y (mv σ s) * B (mv σ' s') y = if σ = σ' ∧ s = s' then (p : ℂ_[p]) ^ η else 0
  row : ∀ (τ : Au π) σ s i g m d z, κ σ = res τ → ∑ y, M y (mv σ s) * MvPolynomial.aeval (cond · (τ ϑ) x) (P (((t j (rep j σ) i, g), m, y), 1, d) z) =
    if z.1.1 = i ∧ z.2 = s then (p : ℂ_[p]) ^ η * (a * JetRowsData π e o Λ.a Λ.w j ((m, σ, g), d) z.1.2) else 0
  left : ∀ τ : Au π, ∃ T : Matrix _ _ ℂ_[p], π.o.PadicMatrixCondition j T ∧ ∀ z z', ∑ y, T z y * MvPolynomial.aeval (cond · (τ ϑ) x) (P y z') = if z = z' then (p : ℂ_[p]) ^ η else 0
theorem k1 {I : Type} (d : DecidableEq I) (z z' : I) (d' : Decidable (z = z')) (a : ℂ_[p]) : a * (1 : Matrix I I ℂ_[p]) z z' = @ite _ (z = z') d' a 0 := by
  rw [Matrix.one_apply]; split_ifs <;> simp
theorem exists_matrices_at_one_level (F : π.Fre i x H) (td : Algebra.trdeg ℚ π.Kx = 1) (R : π.Rep' rep L) (Λ : π.Loc) (o : BoxSides c.b (Fin n)) (t : ∀ j, (c.X j).G → Equiv.Perm (ι.ι j)) (sm : Λ.SideSmallnessCondition e H) (rt : Λ.Rat H)
    (ho : ∀ᶠ j in c.UU, (∀ u, Λ.a.e j u = e.e j (Sum.inr u)) ∧ ∀ i, o.e j i = e.e j (Sum.inl i)) :
    ∃ (ϑ : ℂ_[p]) (f : _) (Γ : Type) (_ : Group Γ) (_ : Fintype Γ) (res : Au π →* Γ) (η : ℕ → ℕ), (∀ τ : Au π, OCurve π.io x (τ ϑ) f) ∧ Lil c.b (η ·) (π.r ·) ∧
      ∀ᶠ j in c.UU, c.τ j ^ 4 ≤ π.r j ∧ ∃ κ mv a M B P, OLv e x H rep L Λ o t res ϑ (η j) j κ mv a M B P := by
  haveI := Fact.mk c.std.1
  obtain ⟨hx, -, C₁, s, ρ, -, fr⟩ := F
  have h4 : ∀ᶠ j in c.UU, c.τ j ^ 4 ≤ H j ∧ H j ≤ s j := (sm.and fr).mono fun j a =>
    ⟨le_trans (Nat.le_mul_of_pos_left _ (e.pos j (Sum.inl i))) (a.1.1 _), (Nat.le_self_pow (by omega) _).trans a.2.2.1⟩
  obtain ⟨j₀, k₀⟩ := π.ok.exists
  have φ₀ : ∀ f, π.φ₀ f = π.φ j₀ (Subring.inclusion (c.X j₀).le f) := fun f => k₀.1 ▸ rfl
  have xe := hx ⟨_, pol_le (coordinate_mem_polynomialSubring i)⟩ rfl
  obtain ⟨ϑ, f, Γ, _, _, res, C, cu, h⟩ := oEnt' _ _ _ l Φ K c.std.2.1 c.std.2.2.1 inferInstance c.std.2.2.2.1 p π.io π.φ₀ x L Ax c.d₀ ⟨_, xe⟩
    (xe ▸ φ₀ _ ▸ (mem_admissible_iff.1 (k₀.2.1 _)).2) (free_tr fun s' => (fr.and (h4.and (c.τ_top.eventually_ge_atTop s'))).exists.elim fun j a =>
      ⟨_, free_mono a.1.1 (a.2.2.trans ((Nat.le_self_pow (by omega) _).trans (a.2.1.1.trans a.2.1.2)))⟩) td R.1 R.2.1 fun f r e => (φ₀ f).trans (k₀.2.2.1 _ r e)
  obtain ⟨B, hB⟩ := eventually_nice_and_card_le_two_pow c
  refine ⟨ϑ, f, Γ, _, inferInstance, res, fun j => ρ j + s j + ∑ u, (Λ.N j + 1) * Λ.a.e j u, fun τ => (cu τ).2, ?_, ?_⟩
  · have a : Lil c.b (fun j => (ρ j + s j : ℕ)) (π.r ·) := squeeze_zero' (.of_forall fun _ => by positivity) ((fr.and (h4.and c.τ_pos)).mono fun j a => by
      rw [Function.comp, Function.comp, inv_eq_one_div, div_le_div_iff₀ (Nat.cast_pos.2 (π.o.fin j).2.1) (Nat.cast_pos.2 a.2.2), one_mul, mul_comm]
      beta_reduce
      exact_mod_cast le_trans (Nat.mul_le_mul_right _ ((Nat.le_self_pow (by omega) _).trans (a.2.1.1.trans a.2.1.2))) a.1.2.2.1)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp c.τ_top))
    simpa [Lil, add_div, Finset.sum_div] using Tendsto.add a (tendsto_finset_sum Finset.univ fun u _ => Λ.tame u)
  filter_upwards [fr, h4, π.ok, R.2.2, sm, rt, ho, hB, Λ.eq, c.scale_pow_le_two_pow_eventually 1, c.τ_top.eventually_gt_atTop (3 * C * ((B + 6) * (B + 6) + 1) + B * (n + 2))]
    with j fr h4 ok R sm ⟨t', d, r₁, r₂, r₃⟩ ho hB eq q2 big
  have sr : s j ≤ π.r j := le_trans ((Nat.le_mul_self _).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))) fr.2.2.1
  have z : 0 < c.τ j := by omega
  have eM : ∀ v, e.e j v ≤ H j / c.τ j ^ 4 := fun v => (Nat.le_div_iff_mul_le (pow_pos z _)).2 (sm.1 v)
  have nb := num_b (B := B) (by nlinarith) h4.1 le_rfl
  have lg : Nat.log 2 (H j / c.τ j ^ 4 + 2) ≤ 6 * c.τ j := (Nat.log_lt_of_lt_pow (x := 4 * c.τ j + 2) (Nat.succ_ne_zero _) (by
    have := (Nat.div_le_self (H j) (c.τ j ^ 4)).trans (h4.2.trans (sr.trans (fr.2.2.2.1.trans (by simpa using q2 : _ ≤ 2 ^ (4 * c.τ j)))))
    have := Nat.one_le_two_pow (n := 4 * c.τ j); rw [pow_add 2]; omega)).le.trans (by omega)
  obtain ⟨κ, mv, a, cl, ⟨a', rfl⟩, ba, ia, hP⟩ := h _ _ (π.φ j) (rep j) (H j / c.τ j ^ 4) (H j / c.τ j) (B * c.τ j) t' (ρ j) (H j) (fS' c j) (fS' c j) (aS' c j) d
    (o.e j) (Λ.a.e j) (e.e j) (Λ.w j) (JetRowsData π e o Λ.a Λ.w j) ok.1 R ho.2 (fun u => ⟨ho.1 u, (Nat.le_div_iff_mul_le z).2 (r₁ u)⟩) eM
    (fun y => ⟨((hB.1 y).mono c.st le_rfl nb).sz c.st, (hB.1 y).mono c.st le_rfl nb⟩) (hB.2.2.trans (Nat.pow_le_pow_right two_pos nb)) rfl r₂ r₃
    (num_a (B := B + 6) (by omega) h4.1 (by rw [add_mul]; omega)) (free_mono fr.1 h4.2) rfl
  choose P lo hP using hP _ (t j)
  have n1 := fun f => mem_admissible_iff.1 (ok.2.1 f)
  obtain ⟨M, mb, bM⟩ := exists_left_inverse_conjugate_matrix_norm_le (π.φ j) (fun f => (n1 f).2) (ok.2.2.2.2 _ fun _ _ => rfl).1
  have ob : ∀ f, OBd (π.o.k j) 1 (towerPadicTaylorSeries _ (π.φ j) f) := fun f β => ⟨div_mem (n1 _).1 (natCast_mem _ _), (c.X j).tay_int _ c.st (fun f => (n1 f).2) f β⟩
  obtain ⟨J', jj, bJ⟩ := oInv' n p (π.o.k j) (c.X j).G Ax c.d₀ (Λ.N j) (o.e j) (Λ.a.e j) (e.e j) (fun σ y => towerPadicTaylorSeries _ (π.φ j) (σ.1 (fS' c j y))) _ (fun i => π.φ j ((c.X j).y i))
    (Λ.w j) M _ ho.2 ho.1 (one_le_pow₀ one_le_two) (fun _ _ => ob _) (ob (aS' c j)) (fun _ => n1 _) (fun u β => pow_mul_mem_integers_iff.1 ((eq.2 u).2 β))
    (Eq.trans (congrArg _ (Matrix.ext fun _ _ => (c.X j).tay_const c.std.2.1 _ _)) mb) bM
  have T := fun γ => sheet_sums_holds p (π.o.k j) _ Γ _ _ _ _ _ κ mv (fun σ => t j (rep j σ)) (fun σ y => π.φ j (σ.1 (fS' c j y))) M (JetRowsData π e o Λ.a Λ.w j) J' γ _ _ cl.1 (mb.trans (by congr!)) (by convert jj) (fun _ _ => (n1 _).1) bM (by positivity) (by positivity) bJ
  have p2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.2 (Fact.out : p.Prime).two_le
  have p1 : (1 : ℝ) ≤ p := one_le_two.trans p2
  have a0 : 0 < ‖π.φ j a'‖ := lt_of_lt_of_le (by positivity) ba
  have nu : c.C₀ * c.ν j ^ 2 * (∑ i, o.e j i + 1 + 1) ≤ s j := by
    have a : ∑ i, o.e j i ≤ n * (H j / c.τ j ^ 4) := (Finset.sum_le_sum fun i _ => (ho.2 i).trans_le (eM _)).trans (by simp)
    have a' := (e.pos j (Sum.inl i)).trans_le (eM _)
    calc _ ≤ B * c.τ j ^ 2 * ((n + 2) * (H j / c.τ j ^ 4)) := Nat.mul_le_mul hB.2.1 (by rw [add_mul]; omega)
      _ = H j / c.τ j ^ 4 * (B * (n + 2) * 1 * c.τ j ^ 2) := by ring
      _ ≤ H j / c.τ j ^ 4 * (c.τ j * c.τ j * c.τ j ^ 2) := by gcongr <;> omega
      _ = H j / c.τ j ^ 4 * c.τ j ^ 4 := by ring
      _ ≤ _ := (Nat.div_mul_le_self _ _).trans h4.2
  have nR : ∀ m ≤ s j, (2 : ℝ) ^ m ≤ p ^ s j := fun m h => (pow_le_pow_left₀ zero_le_two p2 m).trans (pow_le_pow_right₀ p1 h)
  refine ⟨h4.1.trans (h4.2.trans sr), κ, mv, _, (p : ℂ_[p]) ^ (ρ j + s j + ∑ u, (Λ.N j + 1) * Λ.a.e j u) • M, fun σ y => π.φ j (σ.1 (fS' c j y)), P, cl.2.2,
    ⟨fun τ => mem_admissible_iff.2 ⟨cl.2.1 (π.o.k j).toSubfield (fun f => (n1 f).1) _ (cu τ).1, (cu τ).2.2.2.2 _ (cu τ).2.2.2.1⟩, ok.2.1 a', fun y σ => pow_mul_mem_integers_iff.2 ⟨(T 1).1 _ _,
      (bM _ _).trans ((nR _ (le_trans (Nat.le_mul_of_pos_right _ (by omega)) nu)).trans (pow_le_pow_right₀ p1 (by omega)))⟩, fun _ _ => ok.2.1 _,
      fun y z => (ia y z).elim fun f e => e ▸ ok.2.1 f⟩, le_trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ p1 (by omega))) ba, lo, fun γ => (T γ).2.1,
    fun σ σ' s s' h => ?_, fun τ σ r i g m d z h => ?_, fun τ => ?_⟩
  · simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [(T 1).2.2.1 σ σ' s s' h]; split_ifs <;> simp
  · have b := congrArg ((p : ℂ_[p]) ^ (ρ j + s j + ∑ u, (Λ.N j + 1) * Λ.a.e j u) * π.φ j a' * ·) ((T (res τ)).2.2.2.1 σ r 1 i g m d z (h.trans (mul_one _).symm))
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) ((Finset.mul_sum _ _ _).symm.trans (b.trans (by split_ifs <;> simp [mul_assoc])))
    exact (congrArg (_ * ·) (hP _ z τ)).trans (mul_mul_mul_comm _ _ _ _)
  · obtain ⟨T', tt, bT⟩ := (T (res τ)).2.2.2.2
    refine ⟨fun z y => (p : ℂ_[p]) ^ (ρ j + s j + ∑ u, (Λ.N j + 1) * Λ.a.e j u) * ((π.φ j a')⁻¹ * T' z y), fun z y => pow_mul_mem_integers_iff.2 ⟨mul_mem (inv_mem (n1 _).1) (bT z y).1, ?_⟩, fun z z' => ?_⟩
    · rw [norm_mul, norm_inv, pow_add, pow_add, mul_assoc]
      refine mul_le_mul (inv_le_of_inv_le₀ (by positivity) ba) ((bT z y).2.trans ?_) (norm_nonneg _) (by positivity)
      rw [← mul_assoc, ← pow_succ', ← pow_mul]
      exact mul_le_mul_of_nonneg_right (nR _ nu) (by positivity)
    · have b := congrArg ((p : ℂ_[p]) ^ (ρ j + s j + ∑ u, (Λ.N j + 1) * Λ.a.e j u) * ·) (Matrix.mul_apply.symm.trans (congrFun₂ tt z z'))
      refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) ((Finset.mul_sum _ _ _).symm.trans (b.trans (k1 _ _ _ _ _)))
      refine (congrArg (_ * ·) (hP y z' τ)).trans ?_
      beta_reduce
      rw [mul_assoc, mul_mul_mul_comm, inv_mul_cancel₀ (norm_pos_iff.1 a0), one_mul]

end TranscendenceDegreeOne.E
