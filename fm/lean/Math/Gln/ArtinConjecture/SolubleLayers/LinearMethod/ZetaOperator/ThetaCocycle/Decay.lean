import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaCocycle.SummationByParts
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.KernelDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.TameSchwartz
noncomputable section
open Matrix NumberField
open scoped ComplexOrder
namespace ArtinSoluble.L.Op.Th
open Z.K (herm)
variable {k J I : Type} [Field k] [NumberField k] [Fintype J] [DecidableEq J] [Fintype I] {σ : k →+* ℂ} {ϕ : (J → k) → ℂ}

open scoped MatrixOrder in
theorem exists_root {H : Matrix J J ℂ} (h : H.PosSemidef) : ∃ A : (J → ℂ) →ₗ[ℂ] EuclideanSpace ℂ J,
    (∀ z w, herm H z w = inner ℂ (A w) (A z)) ∧ ∀ z, herm H z z = (‖A z‖ ^ 2 : ℝ) := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.1 h.nonneg
  refine ⟨(WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ B.vecMulLinear, (and_iff_left_of_imp fun h z => by rw [h, inner_self_eq_norm_sq_to_K]; simp).2 fun z w => ?_⟩
  change _ = (z ᵥ* B) ⬝ᵥ star (w ᵥ* B)
  rw [herm, ← mulVec_mulVec, dotProduct_mulVec, star_vecMul]; rfl

theorem herm_sum (H : I → Matrix J J ℂ) (t : I → ℝ) (z) : herm (∑ i, (t i : ℂ) • H i) z z = ∑ i, t i * herm (H i) z z := by
  simp only [herm, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem le_det {H : Matrix J J ℂ} (h : H.IsHermitian) {c : ℝ} (c0 : 0 ≤ c) (hc : ∀ z, c * ∑ j, ‖z j‖ ^ 2 ≤ (herm H z z).re) : c ^ Fintype.card J ≤ ‖H.det‖ := by
  rw [h.det_eq_prod_eigenvalues, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => c0) fun i _ => ?_
  rw [RCLike.norm_ofReal, h.eigenvalues_eq]
  refine le_trans ?_ (le_abs_self _)
  simpa [herm, ← EuclideanSpace.norm_sq_eq] using hc (star (h.eigenvectorBasis i).1)

def ext (σ : k →+* ℂ) (f : Module.Dual k (J → k)) : Module.Dual ℂ (J → ℂ) := ∑ j, σ (f (Pi.single j 1)) • LinearMap.proj j

theorem ext_apply (f : Module.Dual k (J → k)) (l : J → k) : ext σ f (σ ∘ l) = σ (f l) := by
  conv_rhs => rw [← (Pi.basisFun k J).sum_repr l]
  simp [ext, mul_comm]

theorem form_ge {U H} (h : IsForm σ U H) {A : (J → ℂ) →ₗ[ℂ] EuclideanSpace ℂ J} (hA : ∀ z, herm H z z = (‖A z‖ ^ 2 : ℝ))
    (f : Module.Dual k (J → k)) (hf : ∀ u ∈ U, f u = 0) : ∃ C > 0, ∀ z, ‖ext σ f z‖ ≤ C * ‖A z‖ := by
  obtain ⟨g, e⟩ := A.range_dualMap_eq_dualAnnihilator_ker.ge ((Submodule.mem_dualAnnihilator (ext σ f)).2 fun z hz =>
    (Submodule.span_le (p := LinearMap.ker (ext σ f))).2 (by rintro _ ⟨u, hu, rfl⟩; simp [ext_apply, hf u hu]) ((h.ker z).1 (by simpa [hA] using hz)))
  rw [← e]; exact g.toContinuousLinearMap.bound.imp fun C h => ⟨h.1, fun z => h.2 (A z)⟩

theorem exists_supp (h : IsTame 1 ϕ) : ∃ S : Finset (J → k), ∀ l, ϕ l ≠ 0 → l ∈ AddSubgroup.closure (S : Set (J → k)) := by
  obtain ⟨L, ⟨⟨S, rfl⟩, -⟩, h⟩ := h.supp
  exact ⟨S, fun l hl => by obtain ⟨n, hn⟩ := h l hl; simpa using hn⟩

theorem exists_level (U : I → Submodule k (J → k)) (h : iInf U = ⊥) {t : I → ℝ} (ht : ∀ i, 0 < t i) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ sInf (U '' {i | s ^ 2 ≤ t i}) = ⊥ ∧ (sInf (U '' {i | s ^ 2 < t i}) = ⊥ → s = 1) := by
  have fin := (Set.finite_range t).insert 1
  have up : ∀ m < 1, sInf (U '' {i | m < t i}) = ⊥ → ∃ x ∈ {x ∈ insert 1 (Set.range t) | x ≤ 1 ∧ sInf (U '' {i | x ≤ t i}) = ⊥}, m < x := fun m m1 hm => by
    obtain ⟨x, hx, le⟩ := Set.exists_min_image _ id (fin.sep (m < ·)) ⟨1, .inl rfl, m1⟩
    exact ⟨x, ⟨hx.1, le 1 ⟨.inl rfl, m1⟩, eq_bot_mono (sInf_le_sInf (Set.image_mono fun i hi => le _ ⟨.inr ⟨i, rfl⟩, hi⟩)) hm⟩, hx.2⟩
  obtain ⟨x, hx, x0⟩ := up 0 one_pos (by simpa [ht, sInf_range])
  obtain ⟨m, hm, le⟩ := Set.exists_max_image _ id (fin.sep _) ⟨x, hx⟩
  have m0 : 0 < m := x0.trans_le (le x hx)
  refine ⟨√m, Real.sqrt_pos.2 m0, Real.sqrt_le_one.2 hm.2.1, ?_⟩
  rw [Real.sq_sqrt m0.le, Real.sqrt_eq_one]
  exact ⟨hm.2.2, fun h => hm.2.1.eq_of_not_lt fun lt => (up m lt h).elim fun y hy => hy.2.not_ge (le y hy.1)⟩

variable (hk : Module.finrank ℚ k = 2) (hσ : ¬ ComplexEmbedding.IsReal σ)
include hk hσ

theorem gap (S : Finset (J → k)) (f : Module.Dual k (J → k)) : ∃ C > 0, ∀ l ∈ AddSubgroup.closure (S : Set (J → k)), f l ≠ 0 → 1 ≤ C * ‖σ (f l)‖ := by
  classical
  obtain ⟨n, n0, hn⟩ := exists_integral_multiples ℤ ℚ (S.image f)
  refine ⟨|(n : ℝ)|, by positivity, fun l hl l0 => ?_⟩
  have int : IsIntegral ℤ (n • f l) := (AddSubgroup.closure_le ((integralClosure ℤ k).toSubring.toAddSubgroup.comap (n • f).toAddMonoidHom)).2
    (fun x hx => hn _ (Finset.mem_image_of_mem f hx)) hl
  obtain ⟨τ, hτ : 1 ≤ ‖τ (n • f l)‖⟩ := exists_conjugate_one_le_norm (K := k) (α := ⟨_, int⟩) fun h => smul_ne_zero n0 l0 (congrArg Subtype.val h)
  have := (Finset.eq_univ_of_card {ComplexEmbedding.conjugate σ, σ} (by rw [Embeddings.card, hk, Finset.card_pair hσ])).ge (Finset.mem_univ τ)
  rw [Finset.mem_insert, Finset.mem_singleton] at this
  obtain rfl | rfl := this <;> simpa using hτ

theorem form_gap {U H} (h : IsForm σ U H) (t : IsTame 1 ϕ) (m : ∀ u ∈ U, ϕ u = 0) : ∃ ε > 0, ∀ l, ϕ l ≠ 0 → ε ≤ (herm H (σ ∘ l) (σ ∘ l)).re := by
  obtain ⟨S, hS⟩ := exists_supp t
  obtain ⟨A, -, hA⟩ := exists_root h.pos
  have b := Module.finBasis k (_ ⧸ U)
  choose C C0 hC using fun i => form_ge h hA (b.coord i ∘ₗ U.mkQ) fun u hu => by simp [(Submodule.Quotient.mk_eq_zero U).2 hu]
  choose D D0 hD using fun i => gap hk hσ S (b.coord i ∘ₗ U.mkQ)
  obtain ⟨ε, e0, he⟩ := Pi.exists_forall_pos_add_lt (x := 0) fun i => inv_pos.2 (mul_pos (D0 i) (C0 i))
  refine ⟨ε ^ 2, by positivity, fun l hl => ?_⟩
  obtain ⟨i, hi⟩ := not_forall.1 fun h => hl (m l ((Submodule.Quotient.mk_eq_zero U).1 (b.forall_coord_eq_zero_iff.1 h)))
  rw [hA, Complex.ofReal_re]; gcongr
  refine ((zero_add ε).ge.trans (he i).le).trans ((inv_le_iff_one_le_mul₀' (mul_pos (D0 i) (C0 i))).2 ((hD i l (hS l hl) hi).trans ?_))
  rw [← ext_apply, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC i _) (D0 i).le

theorem summable_weight (t : IsTame 1 ϕ) : ∃ d : ℕ, Summable fun l => ‖ϕ l‖ * ‖σ ∘ l‖⁻¹ ^ d := by
  obtain ⟨S, hS⟩ := exists_supp t
  let L : Submodule ℤ (J → ℂ) := ((AddSubgroup.closure (S : Set (J → k))).map (σ.toAddMonoidHom.compLeft J)).toIntSubmodule
  choose D D0 hD using fun j => gap hk hσ S (.proj j)
  obtain ⟨ε, e0, he⟩ := Pi.exists_forall_pos_add_lt (x := 0) fun i => inv_pos.2 (D0 i)
  have : DiscreteTopology L := .of_forall_le_norm e0 (by
    rintro ⟨_, l, hl, rfl⟩ n
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (show l ≠ 0 from fun h => n (Subtype.ext (by simp [h])))
    exact ((zero_add ε).ge.trans (he j).le).trans (((inv_le_iff_one_le_mul₀' (D0 j)).2 (hD j l hl hj)).trans (norm_le_pi_norm (σ ∘ l) j)))
  obtain ⟨M, hM⟩ := (t.finite_range one_ne_zero).isBounded.exists_norm_le
  have s := ((ZLattice.summable_norm_pow_inv L _ (Nat.lt_succ_self _)).comp_injective (i := fun l : {l // ϕ l ≠ 0} => ⟨σ ∘ l.1, l, hS l l.2, rfl⟩)
    fun a b h => Subtype.ext (σ.injective.comp_left (congrArg Subtype.val h))).mul_left M
  refine ⟨Module.finrank ℤ L + 1, ((Subtype.val_injective (p := fun l => ϕ l ≠ 0)).summable_iff (by simp +contextual)).1 ?_⟩
  exact s.of_nonneg_of_le (fun l => by dsimp; positivity) fun l => mul_le_mul_of_nonneg_right (hM _ ⟨_, rfl⟩) (by positivity)

theorem theta {U : I → Submodule k (J → k)} {H : I → Matrix J J ℂ} (hH : ∀ i, IsForm σ (U i) (H i)) (h : iInf U = ⊥)
    (hϕ : IsThetaAdmissible 1 (Set.range U) ϕ) (R : MvPolynomial (J ⊕ J) ℂ) (n : ℕ) : ∃ C : ℝ, ∃ ε > 0, ∀ t : I → ℝ, (∀ i, 0 < t i) → ∃ x,
      HasSum (fun l : J → k => ϕ l * R.eval (Sum.elim (σ ∘ l) (star (σ ∘ l))) * Complex.exp (-herm (∑ i, (t i : ℂ) • H i) (σ ∘ l) (σ ∘ l))) x ∧
        ‖x‖ ≤ C * ‖(∑ i, (t i : ℂ) • H i).det‖ ^ n * Real.exp (-ε * ∑ i, t i) := by
  classical
  have pos : ∀ t : I → ℝ, (∀ i, 0 < t i) → (∑ i, (t i : ℂ) • H i).PosSemidef := fun t ht =>
    posSemidef_sum _ fun i _ => (hH i).pos.smul (Complex.zero_le_real.2 (ht i).le)
  choose B _ hB using fun i => exists_root (hH i).pos
  choose! A _ hA using fun t ht => exists_root (pos t ht)
  have AB : ∀ t, (∀ i, 0 < t i) → ∀ z, ‖A t z‖ ^ 2 = ∑ i, t i * ‖B i z‖ ^ 2 := fun t ht z => Complex.ofReal_injective (by
    rw [← hA t ht, herm_sum]; simp [hB])
  choose e e0 he using fun i => form_gap hk hσ (hH i) hϕ.tame (hϕ.miss _ ⟨i, rfl⟩)
  obtain ⟨ε, ε0, hε⟩ := Pi.exists_forall_pos_add_lt (x := 0) e0
  choose! s s0 s1 s2 s3 using fun t => exists_level U h (t := t)
  obtain ⟨d, sw⟩ := summable_weight hk hσ hϕ.tame
  let ty := fun t : I → ℝ => ({i | s t ^ 2 ≤ t i}, {i | s t ^ 2 < t i})
  suffices key : ∀ S, ∃ C, ∀ t : {t // (∀ i, 0 < t i) ∧ ty t = S}, ∃ x, HasSum (fun l : J → k => ϕ l * R.eval (Sum.elim (σ ∘ l) (star (σ ∘ l))) *
      Real.exp (-‖A t (σ ∘ l)‖ ^ 2)) x ∧ ‖x‖ ≤ C * ‖(∑ i, (t.1 i : ℂ) • H i).det‖ ^ n * Real.exp (-(ε / 2 * ∑ i, t.1 i)) by
    choose C hC using key
    obtain ⟨M, hM⟩ := Finite.exists_le C
    refine ⟨M, _, half_pos ε0, fun t ht => (hC _ ⟨t, ht, rfl⟩).imp fun x h => ⟨?_, h.2.trans (by rw [neg_mul]; gcongr; exact hM _)⟩⟩
    simpa only [hA t ht, Complex.ofReal_exp, Complex.ofReal_neg] using h.1
  rintro ⟨S, S'⟩
  set T := {t // (∀ i, 0 < t i) ∧ ty t = (S, S')}
  have e1 : ∀ t : T, {i | s t ^ 2 ≤ t.1 i} = S := fun t => congrArg Prod.fst t.2.2
  have e2 : ∀ t : T, {i | s t ^ 2 < t.1 i} = S' := fun t => congrArg Prod.snd t.2.2
  obtain _ | ⟨⟨t₀⟩⟩ := isEmpty_or_nonempty T
  · exact ⟨0, isEmptyElim⟩
  obtain ⟨D, D0, hD⟩ : ∃ D > 0, ∀ (t : T) z j, s t * ‖z j‖ ≤ D * ‖A t z‖ := by
    have : ∀ f : Module.Dual k (J → k), ∃ D, ∀ (t : T) z, s t * ‖ext σ f z‖ ≤ D * ‖A t z‖ := fun f => by
      have hf : f ∈ ⨆ i : S, (U i).dualAnnihilator := by
        rw [← Subspace.dualAnnihilator_iInf_eq, ← sInf_image', ← e1 t₀, s2 _ t₀.2.1]; simp
      induction hf using Submodule.iSup_induction' with
      | zero => exact ⟨0, by simp [ext]⟩
      | add f g _ _ a b =>
        obtain ⟨C, a⟩ := a; obtain ⟨D, b⟩ := b
        refine ⟨C + D, fun t z => ?_⟩
        rw [show ext σ (f + g) z = ext σ f z + ext σ g z by simp [ext, add_mul, Finset.sum_add_distrib]]
        nlinarith [a t z, b t z, s0 t t.2.1, norm_add_le (ext σ f z) (ext σ g z)]
      | mem i f hf =>
        obtain ⟨C, C0, hC⟩ := form_ge (hH i) (hB i) f ((Submodule.mem_dualAnnihilator f).1 hf)
        refine ⟨C, fun t z => ?_⟩
        have : s t * ‖B i z‖ ≤ ‖A t z‖ := le_of_sq_le_sq (by
          rw [AB t t.2.1, mul_pow]
          exact le_trans (by gcongr; exact (e1 t).ge i.2) (Finset.single_le_sum (fun i _ => mul_nonneg (t.2.1 i).le (sq_nonneg ‖B i z‖)) (Finset.mem_univ i.1))) (norm_nonneg _)
        nlinarith [hC z, s0 t t.2.1]
    choose D hD using fun j => this (.proj j)
    obtain ⟨M, hM⟩ := Finite.exists_le D
    exact ⟨max M 1, by positivity, fun t z j => le_trans (by simp [ext, Pi.single_apply]) ((hD j t z).trans (by gcongr; simp [hM]))⟩
  obtain ⟨C, hC⟩ := decay (A := fun t : T => AddMonoidHom.mk' (fun l : J → k => A t (σ ∘ l)) (by simp)) (s := fun t => s t) (φ := ϕ) (d := d)
    (m := fun t => ε / 2 * ∑ i, t.1 i) (fun t => s0 t t.2.1) (fun t => s1 t t.2.1) (sw.mul_right (D ^ d)) (fun l => by positivity)
    (fun t l hl => by
      have s0 := s0 t t.2.1
      simp only [AddMonoidHom.mk'_apply]
      constructor
      · simp only [mul_assoc, ← mul_pow]; gcongr
        rw [le_inv_mul_iff₀ (norm_pos_iff.2 fun h => hl (by rw [show l = 0 from funext fun j => by simpa using congrFun h j, hϕ.origin])),
          ← le_div_iff₀ s0, pi_norm_le_iff_of_nonneg (by positivity)]
        exact fun j => (le_div_iff₀' s0).2 (hD t _ j)
      · rw [AB t t.2.1, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have := (hε i).trans_le (he i l hl)
        rw [hB, Complex.ofReal_re, Pi.zero_apply] at this; nlinarith [t.2.1 i])
    ((em (sInf (U '' S') = ⊥)).imp (fun h t => s3 t t.2.1 (by rwa [e2])) fun h => by
      obtain ⟨c, c0, r, m, u, hu, h⟩ := hϕ.kill _ (Set.image_subset_range _ _) h
      have : NeZero c := ⟨c0⟩
      refine ⟨_, _, inferInstance, _, fun a => ?_, h⟩
      have mem : -∑ i, (a i : ℕ) • u i ∈ sInf (U '' S') := neg_mem (sum_mem fun i _ => nsmul_mem (hu i).1 _)
      generalize -∑ i, (a i : ℕ) • u i = v at *
      refine ⟨√(∑ i, ‖B i (σ ∘ v)‖ ^ 2), Real.sqrt_nonneg _, fun t => le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (s0 t t.2.1).le)⟩
      rw [AddMonoidHom.mk'_apply, AB t t.2.1, mul_pow, Real.sq_sqrt (by positivity), mul_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      obtain h | h := le_or_gt (t.1 i) (s t ^ 2)
      · gcongr
      · have : B i (σ ∘ v) = 0 := by
          simpa [hB] using ((hH i).ker (σ ∘ v)).2 (Submodule.subset_span ⟨v, Submodule.mem_sInf.1 mem _ ⟨i, (e2 t).le h, rfl⟩, rfl⟩)
        simp [this])
    (fun j => .mk' (fun l => Sum.elim (σ ∘ l) (star (σ ∘ l)) j) (by cases j <;> simp))
    (fun j => ⟨D, fun t l => by obtain j | j := j <;> simpa using hD t (σ ∘ l) j⟩) R (2 * Fintype.card J * n)
  obtain ⟨E, E0, hE⟩ : ∃ E > 0, Fintype.card J * D ^ 2 ≤ E := ⟨_, by positivity, (lt_add_one _).le⟩
  refine ⟨|C| * (E ^ Fintype.card J) ^ n, fun t => (hC t).imp fun x h => ⟨h.1, h.2.trans ?_⟩⟩
  have s0 := s0 t t.2.1
  rw [mul_assoc |C|, ← mul_pow, pow_mul, pow_mul]; gcongr
  · exact le_abs_self C
  rw [← div_le_iff₀' (by positivity), ← div_pow]
  refine le_det (pos t t.2.1).1 (by positivity) fun z => ?_
  rw [hA t t.2.1, Complex.ofReal_re, div_mul_eq_mul_div, div_le_iff₀' E0, Finset.mul_sum]
  calc _ ≤ ∑ _j : J, (D * ‖A t z‖) ^ 2 := Finset.sum_le_sum fun j _ => by rw [← mul_pow]; gcongr ?_ ^ 2; exact hD t z j
    _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_pow, ← mul_assoc]; gcongr; exact hE

end ArtinSoluble.L.Op.Th
