import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.IwasawaCartan

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection.CasselmanCriteria
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

theorem pow_bounded {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (a : A) (h : ∀ c ∈ spectrum ℂ a, ‖c‖ < 1) : ∃ C, ∀ j : ℕ, ‖a ^ j‖ ≤ C := by
  obtain _ | _ := subsingleton_or_nontrivial A
  · exact ⟨0, fun j => by simp [Subsingleton.elim (a ^ j) 0]⟩
  have : IsBoundedUnder (· ≤ ·) atTop fun j : ℕ => ‖a ^ j‖ := by
    refine ⟨1, eventually_map.2 ?_⟩
    filter_upwards [(spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually_lt_const (spectrum.spectralRadius_lt_of_forall_lt a (r := 1) h)] with j b
    exact not_lt.1 fun c => (Real.one_le_rpow c.le (z := 1 / j) (by positivity)).not_gt (by simpa using b)
  exact this.bddAbove_range.imp fun _ b j => b ⟨j, rfl⟩
theorem dual_bounded {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A] (f : Module.Dual ℂ A) (C : ℝ) : ∃ D, ∀ a, ‖a‖ ≤ C → ‖f a‖ ≤ D :=
  ⟨_, fun _ => (LinearMap.toContinuousLinearMap f).le_opNorm_of_le⟩
theorem le_one {a q : ℝ} (hq : 0 < q) (k : ℝ) (h : ∀ σ > (0 : ℝ), ∃ C, ∀ j : ℕ, a ^ j ≤ C * q ^ (σ * k * j)) : a ≤ 1 := by
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun σ : ℝ => q ^ (σ * k)) (tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop (disch := positivity) : Continuous _).tendsto' _ _ (by simp))) ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  obtain ⟨C, b⟩ := h σ hσ
  have c := Real.rpow_pos_of_pos hq (σ * k)
  refine not_lt.1 fun d => ?_
  obtain ⟨j, i⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div c).2 d)).eventually_gt_atTop C).exists
  rw [div_pow, lt_div_iff₀ (pow_pos c j), ← Real.rpow_mul_natCast hq.le] at i
  exact i.not_ge (b j)

variable {n : ℕ}
theorem antitone_steps (j : ℤ) (d : Fin n → ℕ) (s : Finset (Fin n)) : Antitone ((fun _ => j) + ∑ i ∈ s, step (n + 1) (i.val + 1) (d i)) :=
  antitone_const.add (Finset.sum_induction _ Antitone (fun _ _ => Antitone.add) antitone_const fun _ _ => antitone_step (Int.natCast_nonneg _))
theorem summable_gap {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : Summable fun l : {l : Fin (n + 1) → ℤ // Antitone l ∧ l 0 = 0} => t ^ (l.1 0 - l.1 (Fin.last n)) := by
  choose d a b c using fun l : {l : Fin (n + 1) → ℤ // Antitone l ∧ l 0 = 0} => exists_steps l.2.1
  refine ((Proofs₂.HolomorphicSeriesIntegral.summable_pow_sum_nat_tuple n t h0 h1).comp_injective (i := d) fun l l' h => Subtype.ext ?_).congr fun l => by simp [← b, ← zpow_natCast]
  have := b l
  rw [h, b, l.2.2, l'.2.2, sub_right_inj] at this
  rw [c l, c l', h, this]

variable {E : Type} [AddCommGroup E] [Module ℂ E]
def Mult (B : (Fin n → ℤ) → Module.End ℂ E) : Prop := B 0 = 1 ∧ ∀ l l', Antitone l → Antitone l' → B (l + l') = B l * B l'
theorem Mult.step {B : (Fin n → ℤ) → Module.End ℂ E} (h : Mult B) (k j : ℕ) : B (step n k j) = B (step n k 1) ^ j := by
  induction j with
  | zero => exact (congrArg B (by ext; simp [LocalBijection.step])).trans h.1
  | succ j ih =>
    rw [pow_succ, ← ih, ← h.2 _ _ (antitone_step (Int.natCast_nonneg _)) (antitone_step zero_le_one)]
    exact congrArg B (by ext; simp only [LocalBijection.step, Pi.add_apply]; split_ifs <;> simp)
variable [FiniteDimensional ℂ E] {B : (Fin (n + 1) → ℤ) → Module.End ℂ E} (h : Mult B)
theorem nilpotent {T : Module.End ℂ E} (a : ∀ c, T.HasEigenvalue c → c = 0) : IsNilpotent T := Module.End.isNilpotent_iff_of_finite.2 fun x => by
  have : ⊤ ≤ T.maxGenEigenspace 0 := T.iSup_maxGenEigenspace_eq_top ▸ iSup_le fun c => by
    by_cases b : T.maxGenEigenspace c = ⊥
    · exact b ▸ bot_le
    · rw [a c (Module.End.HasUnifEigenvalue.lt zero_lt_one b)]
  simpa using this (Submodule.mem_top (x := x))
include h
omit [FiniteDimensional ℂ E] in
theorem Mult.insert (j : ℤ) (d : Fin n → ℕ) {s : Finset (Fin n)} {i} (hi : i ∉ s) : B ((fun _ => j) + ∑ i ∈ insert i s, LocalBijection.step (n + 1) (i.val + 1) (d i)) =
    B (LocalBijection.step (n + 1) (i.val + 1) 1) ^ d i * B ((fun _ => j) + ∑ i ∈ s, LocalBijection.step (n + 1) (i.val + 1) (d i)) := by
  rw [Finset.sum_insert hi, add_left_comm, h.2 _ _ (antitone_step (Int.natCast_nonneg _)) (antitone_steps ..), h.step]
open scoped Matrix.Norms.Operator in
theorem Mult.bounded (const : ∀ j, ∃ c : ℂ, ‖c‖ ≤ 1 ∧ B (fun _ => j) = c • 1) (eig : ∀ (i : Fin n) c, (B (LocalBijection.step (n + 1) (i.val + 1) 1)).HasEigenvalue c → ‖c‖ < 1)
    (Λ : Module.Dual ℂ E) (x : E) : ∃ C, ∀ l, Antitone l → ‖Λ (B l x)‖ ≤ C := by
  let φ := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ E)
  have := FiniteDimensional.complete ℂ (Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ)
  have (s : Finset (Fin n)) : ∃ C, ∀ j (d : Fin n → ℕ), ‖φ (B ((fun _ => j) + ∑ i ∈ s, LocalBijection.step (n + 1) (i.val + 1) (d i)))‖ ≤ C := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨‖φ 1‖, fun j _ => ?_⟩
      obtain ⟨c, a, b⟩ := const j
      rw [Finset.sum_empty, add_zero, b, map_smul, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) a
    | insert i s hi ih =>
      obtain ⟨C, a⟩ := ih
      obtain ⟨D, b⟩ := pow_bounded (φ _) fun c z => eig i c (Module.End.hasEigenvalue_iff_mem_spectrum.2 (AlgEquiv.spectrum_eq φ _ ▸ z))
      refine ⟨D * C, fun j d => ?_⟩
      rw [h.insert j d hi, map_mul, map_pow]
      exact (norm_mul_le _ _).trans (mul_le_mul (b _) (a j d) (norm_nonneg _) ((norm_nonneg _).trans (b 0)))
  obtain ⟨C, a⟩ := this Finset.univ
  refine (dual_bounded (Λ ∘ₗ LinearMap.applyₗ x ∘ₗ φ.symm.toLinearMap) C).imp fun D f l hl => ?_
  obtain ⟨d, -, -, b⟩ := exists_steps hl
  have := f _ (a (l (Fin.last n)) d)
  rw [← b] at this
  simpa using this
theorem Mult.support (eig : ∀ (i : Fin n) c, (B (LocalBijection.step (n + 1) (i.val + 1) 1)).HasEigenvalue c → c = 0) :
    ∃ F : Set (Fin (n + 1) → ℤ), F.Finite ∧ ∀ l, Antitone l → B l ≠ 0 → ∃ j, ∃ l' ∈ F, l = (fun _ => j) + l' := by
  choose D a using fun i => nilpotent (eig i)
  refine ⟨_, (Set.finite_Iic D).image fun d => ∑ i, LocalBijection.step (n + 1) (i.val + 1) (d i), fun l hl z => ?_⟩
  obtain ⟨d, -, -, b⟩ := exists_steps hl
  refine ⟨_, _, ⟨d, fun i => not_lt.1 fun c => z ?_, rfl⟩, b⟩
  rw [b, ← Finset.insert_erase (Finset.mem_univ i), h.insert _ d (Finset.notMem_erase _ _), pow_eq_zero_of_le c.le (a i), zero_mul]

end GeneralLinearForms.LocalBijection.CasselmanCriteria
