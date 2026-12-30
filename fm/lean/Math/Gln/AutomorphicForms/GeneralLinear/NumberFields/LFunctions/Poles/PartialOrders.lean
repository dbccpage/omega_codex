import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.Lemmas

open NumberField Filter RamanujanSelberg Matrix Complex
open ModelCorollaries.Statement (Rep HasSharpMean Corresponds InHalfPlane fixed mat factor)
open Automorphic (IsChar)
open SteinbergRankThree.Full.Input (Mean mean_const)
open ModelCorollaries.Primes (mean_fixed)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.LFunctionPoles₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

theorem oneParameterFrequencies_holds : OneParameterFrequencies := by
  intro Γ _ _ d ρ z c a m hd s
  have i : Fin d := ⟨0, hd⟩
  choose f e using fun y => s (mat ρ (z y)) fun g => (m y g).map (mat ρ)
  replace e (y) : (ρ (z y)).1 = f y • 1 := e y
  have inj {a b : ℂ} (h : a • (1 : Matrix (Fin d) (Fin d) ℂ) = b • 1) : a = b := by simpa using congrFun (congrFun h i) i
  obtain ⟨u, hu⟩ := Proofs₂.IdeleCharacters.circ_hom f
    (((continuous_subtype_val.comp (ρ.continuous.comp c)).matrix_elem i i).congr fun y => by simpa using congrFun (congrFun (e y) i) i)
    (fun x y => inj (by rw [← e, a, map_mul, Submonoid.coe_mul, e, e, smul_mul_smul_comm, one_mul])) fun y => by
      have := (ρ (z y)).2.2
      rw [e, star_smul, star_one, smul_mul_smul_comm, one_mul] at this
      have := congrArg norm (inj (this.trans (one_smul ℂ _).symm))
      rw [norm_mul, norm_star, norm_one] at this
      nlinarith [norm_nonneg (f y)]
  exact ⟨-u, fun y => by rw [e, hu, expImaginary]; simp⟩

namespace UnitaryFrequencyOrders
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {d : ℕ} {p : Γ → ℝ} {u : ℝ} {ρ σ : Rep Γ d}

theorem fixed_twist (e : ∀ w, (σ w).1 = expImaginary (-u) (p w) • (ρ w).1) :
    fixed (fun w => (σ w).1) = Set.finrank ℂ {x : Fin d → ℂ | ∀ w, (ρ w).1 *ᵥ x = expImaginary u (p w) • x} := by
  unfold fixed
  refine congrArg (Set.finrank ℂ) (Set.ext fun x => forall_congr' fun w => ?_)
  simp only [e, smul_mulVec]
  rw [eq_inv_of_mul_eq_one_left (expImaginary_neg_mul_self u (p w)), inv_smul_eq_iff₀ (expImaginary_ne_zero _ _)]

theorem mean_twist (e : ∀ w, (σ w).1 = expImaginary (-u) (p w) • (ρ w).1) : Mean (fun w => (ρ w).1.trace * expImaginary (-u) (p w)) (fixed fun w => (σ w).1) := by
  have := mean_fixed σ
  rwa [show (fun w => (σ w).1.trace) = fun w => (ρ w).1.trace * expImaginary (-u) (p w) from funext fun w => by rw [e, trace_smul, smul_eq_mul, mul_comm]] at this

theorem fixed_neg {w : Γ} (h : (σ w).1 = -1) : fixed (fun w => (σ w).1) = 0 := by
  rw [fixed, Set.finrank, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  intro x k
  have := k w
  rw [h, neg_mulVec, one_mulVec] at this
  exact funext fun i => CharZero.neg_eq_self_iff.1 (congrFun this i)

end UnitaryFrequencyOrders
open UnitaryFrequencyOrders

theorem s_main (K : Type) [Field K] [NumberField K] (h : St_sums K) : St_main K := by
  intro Γ _ _ F d ρ
  have tw {d} := exists_twist (d := d) F.pos.continuous F.pos_mul
  obtain ⟨T, p, m⟩ := Automorphic.Curve.char_induction
    (P := fun _ f => ∃ T, PrimeSum (fun v => f (F.Fr v)) T ∧ ∀ u, Mean (fun w => f w * expImaginary (-u) (F.pos w)) (T.count u)) (ModelCorollaries.Statement.isChar_mat ρ)
    ⟨0, by simp [PrimeSum, Asymptotics.isBigO_zero], fun u => by simpa using mean_const (G := Γ) 0⟩
    (fun _ _ ⟨T, p, m⟩ ⟨T', p', m'⟩ => ⟨T + T', h.add _ _ _ _ p p', fun u => by
      simpa only [Multiset.count_add, Nat.cast_add, Pi.add_def, add_mul] using (m u).add (m' u)⟩) fun {d} r c w s => by
      let ρ : Rep Γ (d + 1) := ⟨r.codRestrict _ fun g => mem_unitaryGroup_iff.2 (by rw [← w, ← map_mul, mul_inv_cancel, map_one]), c.subtype_mk _⟩
      obtain ⟨τ, z⟩ := oneParameterFrequencies_holds Γ _ ρ F.z F.z.continuous F.z_add F.comm d.succ_pos s
      obtain ⟨σ, e⟩ := tw (-τ) ρ
      have k := h.twist _ _ τ (F.sharp _ σ fun y => Subtype.ext (by rw [e, z, F.pos_z, smul_smul, expImaginary_neg_mul_self, one_smul]; rfl))
      refine ⟨_, h.congr _ _ _ k (.of_forall fun v => ?_), fun u => ?_⟩
      · simp only [e, trace_smul, smul_eq_mul, F.pos_Fr]
        rw [mul_right_comm, expImaginary_neg_mul_self, one_mul]; rfl
      rcases eq_or_ne τ u with rfl | ne
      · rw [Multiset.count_replicate_self]; exact mean_twist (ρ := ρ) (p := F.pos) e
      · obtain ⟨σ', e'⟩ := tw (-u) ρ
        rw [Multiset.count_replicate, if_neg ne, ← fixed_neg (σ := σ') (w := F.z (Real.pi / (-u + τ)))
          (by rw [e', z, F.pos_z, smul_smul, ← expImaginary_add_left, wv_pi_div_eq_neg_one (fun h => ne (by linarith)), neg_smul, one_smul])]
        exact mean_twist (ρ := ρ) (p := F.pos) e'
  refine ⟨T, p, fun u => ⟨m u, ?_⟩⟩
  obtain ⟨σ, e⟩ := tw (-u) ρ
  rw [← fixed_twist e]
  exact_mod_cast (m u).unique (mean_twist e)

variable {K : Type} [Field K] [NumberField K] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow}
  {N : GaussianFoundations.Integers.Cover Θ Z}

theorem UnitaryFrequencyOrders.factor_twist (v : Pl K) (b : Multiset ℂ) (u : ℝ) (s : ℂ) : factor v (b.map (expImaginary (-u) (lg v) * ·)) s = factor v b (s + u * I) := by
  have n : (v.asIdeal.absNorm : ℂ) ≠ 0 := by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot
  have : (v.asIdeal.absNorm : ℂ) ^ (-(s + u * I)) = expImaginary (-u) (lg v) * v.asIdeal.absNorm ^ (-s) := by
    rw [neg_add, cpow_add _ _ n, mul_comm, cpow_def_of_ne_zero n, expImaginary, lg, ← natCast_log]; congr 2; push_cast; ring
  simp only [factor, Multiset.map_map, Function.comp, this, mul_assoc, mul_left_comm]

theorem s_part (o : St_order) (h : St_sums K) (Λ : LanglandsGroupTheory.Labels N K) : St_part Λ := by
  intro d ρ γ k
  obtain ⟨F, pos, -, fr⟩ := s_flow Λ
  obtain ⟨T, p, c⟩ := s_main K h _ F d ρ
  rw [funext pos] at c
  have e := ModelCorollaries.Primes.roots_eq k fr
  refine ⟨T, ⟨h.congr _ _ _ p (e.mono fun v e => (trace_eq_sum _).trans (congrArg _ e)), e.mono fun v e z m => FiniteCoverTheory.Join.norm_unitary_root (e ▸ m), fun S b => ?_⟩, c⟩
  obtain ⟨f, hf, -⟩ := k.half_plane b
  refine ⟨f, hf, fun u => ?_⟩
  obtain ⟨σ, e, k'⟩ := corresponds_twist k (-u)
  obtain ⟨g, hg, og⟩ := k'.half_plane (S := S) fun v n z m => by
    obtain ⟨x, m', rfl⟩ := Multiset.mem_map.1 m
    rw [norm_mul, norm_expImaginary, one_mul]; exact b v n x m'
  rw [(c u).2, ← fixed_twist e, ← og, ← meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt]
  refine o _ _ 1 rfl ((hf.2 _ (by simp)).comp_analyticAt (g := (· + u * I)) (by fun_prop)) (hg.2 _ (by simp)) fun z l => (hf.1 (z + u * I) (by simpa using l)).unique ?_
  simpa only [factor_twist] using hg.1 z l

end GeneralLinearForms.Link.LFunctionPoles₂
