import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Dirac.DistributionRules
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.MeasureTranspose
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology ArtinSoluble.C.Rec
variable {p N h : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) {s : Bool} {V : Type} {c : ℝ}
  [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [CompleteSpace V]

theorem prod_cm {R : Type} [CommMonoid R] (s) (f : L.Emb p K → R) : ∏ σ ∈ cmType K s, f σ = ∏ i, f (F.emb (s, i)) := by
  rw [cmType, Finset.prod_filter, ← F.emb.prod_comp, Fintype.prod_prod_type]
  cases s <;> simp

theorem cc_ball (a : Matrix (Fin N) (Fin N) K) {r : ℝ} (hr : r ≠ 0) :
    IsCc fun x : Matrix (Fin N) (Fin N) K => if ∀ i j, ‖x i j - a i j‖ ≤ r then (1 : ℂ_[p]) else 0 := by
  have : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  let U : Set (Fin N → Fin N → K) := Set.univ.pi fun i => Set.univ.pi fun j => Metric.closedBall (a i j) r
  have e (x : Fin N → Fin N → K) : (∀ i j, ‖x i j - a i j‖ ≤ r) ↔ x ∈ U := by simp only [U, Set.mem_univ_pi, mem_closedBall_iff_norm]
  have k : IsCompact U := isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_closedBall ..
  have o : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ => isOpen_set_pi Set.finite_univ fun j _ => IsUltrametricDist.isOpen_closedBall _ hr
  change IsCc fun x : Fin N → Fin N → K => if ∀ i j, ‖x i j - a i j‖ ≤ r then (1 : ℂ_[p]) else 0
  refine ⟨?_, .intro k fun x n => if_neg (mt (e x).1 n)⟩
  convert (LocallyConstant.charFn ℂ_[p] (show IsClopen U from ⟨k.isClosed, o⟩)).isLocallyConstant using 1
  ext x
  change _ = U.indicator 1 x
  simp only [e, Set.indicator_apply, Pi.one_apply]

theorem exists_classicalFunction_of_mem_doms {g} (m : g ∈ doms N K s h) : ∃ Ψ P Q, IsCc Ψ ∧ g = cfn F s Ψ P Q := by
  obtain ⟨u, ⟨a, m, -, hu⟩, v, ⟨n, -, hv⟩, rfl⟩ := m
  refine ⟨_, ∏ t, ∏ i, ∏ j, ((.X (t, i, j) - .C (embIn ℂ_[p] (F.emb (!s, t)) (a i j))) * .C ((p : ℂ_[p]) / p ^ h)) ^ m (F.emb (!s, t)) i j,
    ∏ t, ∏ i, ∏ j, .X (t, j, i) ^ n (F.emb (s, t)) i j, cc_ball a (r := (p : ℝ)⁻¹ ^ h) (by simp [NeZero.ne]), funext fun x => ?_⟩
  simp only [Pi.mul_apply, hu, hv, cfn, prod_cm F, map_prod, map_pow, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, mul_div_assoc,
    Finset.prod_div_distrib, ite_mul, one_mul, zero_mul, ite_div, zero_div]

theorem tr_apply (x : GL (Fin N) K) (i j) : (idOrInverseTranspose false x⁻¹) i j = x j i := rfl
theorem tr_inv (x : GL (Fin N) K) (i j) : (idOrInverseTranspose false x⁻¹)⁻¹ i j = x⁻¹ j i := rfl
theorem tr_det (x : GL (Fin N) K) : (idOrInverseTranspose false x⁻¹).det = x.det := Units.ext x.val.det_transpose

theorem comp_ori_inv_mem_doms {g} (m : g ∈ doms N K s h) : (fun x => g (idOrInverseTranspose false x⁻¹)) ∈ doms N K s h := by
  obtain ⟨u, ⟨a, m, ha, hu⟩, v, ⟨n, hn, hv⟩, rfl⟩ := m
  refine ⟨fun x => u (idOrInverseTranspose false x⁻¹), ⟨a.transpose, fun σ i j => m σ j i, fun i j => ha j i, fun x => (hu _).trans ?_⟩,
    fun x => v (idOrInverseTranspose false x⁻¹), ⟨fun σ i j => n σ j i, fun σ i j => hn σ j i, fun x => (hv _).trans ?_⟩, rfl⟩
  · simp only [tr_apply, Matrix.transpose_apply]
    exact if_congr forall_comm (Finset.prod_congr rfl fun σ _ => Finset.prod_comm) rfl
  · simp only [tr_inv, tr_det]
    exact Finset.prod_congr rfl fun σ _ => by rw [Finset.prod_comm]

theorem tt_cfn_transpose {Ψ : Matrix (Fin N) (Fin N) K → ℂ_[p]} (hΨ : IsCc Ψ) (P Q α) :
    tt F s (fun x => cfn F s Ψ P Q (idOrInverseTranspose false x⁻¹)) α = tt F s (cfn F s Ψ P Q) (subPole (Prod.map id .swap) α) := by
  let e : F.Idx N ≃ F.Idx N := .prodCongr (.refl _) (.prodComm _ _)
  let t : Matrix (Fin N) (Fin N) K ≃ₜ Matrix (Fin N) (Fin N) K :=
    ⟨⟨.transpose, .transpose, fun _ => rfl, fun _ => rfl⟩, continuous_id.matrix_transpose, continuous_id.matrix_transpose⟩
  have : (fun x => cfn F s Ψ P Q (idOrInverseTranspose false x⁻¹)) = cfn F s (Ψ ∘ t) (P.rename e) (Q.rename e) := by
    ext x
    simp only [cfn, tr_det, tr_apply, tr_inv, MvPolynomial.eval_rename]; rfl
  have ok : F.Ok s Ψ fun x => P.eval fun i => F.coord s (F.emb (!s, i.1)) x i.2.1 i.2.2 := by
    refine ⟨F.isZeros s, hΨ.1, hΨ.2, Disc.hol_le_ratOn ?_⟩
    clear this
    induction P using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.eval_C]; exact Disc.const_mem trivial
    | add P Q a b => simp only [map_add]; exact add_mem a b
    | mul_X P i a => simp only [map_mul, MvPolynomial.eval_X]; exact mul_mem a (F.coord_mem _ _ _ _)
  rw [this, distribution_classicalFunction F s hΨ, distribution_classicalFunction F s ⟨hΨ.1.comp_continuous t.continuous, hΨ.2.comp_homeomorph t⟩]
  simp only [polynomialClassVector, MvPolynomial.eval_rename]
  exact (DFunLike.congr_fun (FProd.dfrac_rename (D := 𝔈.disc (F.Idx N)) (E := 𝔈.disc (F.Idx N)) (e := e) (φ := (· ∘ e)) (v := F.pt s) (v' := F.pt s)
    (fun _ _ => rfl) t rfl ok (F.isZeros s) (fun _ => rfl) Q) α :)

theorem under_tr {f : GL (Fin N) K → V} (hf : Under (doms N K s h) c f) : Under (doms N K s h) c fun x => f (idOrInverseTranspose false x⁻¹) :=
  (hf.comp (fun x => idOrInverseTranspose false x⁻¹) zero_le_one fun _ m => .of_mem (comp_ori_inv_mem_doms m)).mono (mul_one c).le

theorem tt_tr {f : GL (Fin N) K → V} (hf : Under (doms N K s h) c f) (α) :
    tt F s (fun x => f (idOrInverseTranspose false x⁻¹)) α = tt F s f (subPole (Prod.map id .swap) α) := by
  refine eq_of_forall_dist_le fun δ hδ => ?_
  obtain ⟨ε, hε, lt⟩ := exists_pos_mul_lt hδ (4 * c)
  obtain ⟨n, a, b⟩ := ((tt_approx N h F s V hε).and (tt_approx N h F s ℂ_[p] hε)).exists
  have := hf ((dirac N F s n).sum (fun x v => .single (idOrInverseTranspose false x⁻¹) (v α)) -
    (dirac N F s n).sum fun x v => .single x (v (subPole (Prod.map id .swap) α))) (1 * ε + 1 * ε) (by positivity)
  simp only [map_sub, map_finsuppSum, Finsupp.linearCombination_single, ← dist_eq_norm] at this a b
  refine (dist_triangle4_right _ _ _ _).trans <| (add_le_add (add_le_add (a _ _ (under_tr hf) α) (a _ _ hf _)) (this fun g m => ?_)).trans (by linarith)
  refine (dist_triangle_left _ _ _).trans (add_le_add ?_ (b _ _ (.of_mem m) _))
  have := b _ _ (.of_mem (comp_ori_inv_mem_doms m)) α
  obtain ⟨Ψ, P, Q, k, rfl⟩ := exists_classicalFunction_of_mem_doms F m
  rwa [tt_cfn_transpose F k] at this

end ArtinAllFields.EF.An.MeasureTranspose
