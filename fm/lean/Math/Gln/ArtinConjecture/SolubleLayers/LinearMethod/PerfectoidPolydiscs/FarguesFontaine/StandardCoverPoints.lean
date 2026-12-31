import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.CommonTeichmullerDigits
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far.CoverSections
open C.Rec
open P.Phase (frobeniusZPow frobenius_frobenius frobeniusIterate_zero frobeniusIterate_natCast frobenius_pow_prime_pow norm_frobeniusIterate pw)
open Tower₄ (TiltCp co)
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [IsUltrametricDist K] {U : Unif p K} {ι κ X Y : Type} [Fintype ι] [Fintype κ] {D : Disc p ι X} {E : Disc p κ Y} {ρ ε : ℝ}
  {Ω : Geo p} {φ : Hol D →ₐ[ℂ_[p]] Ω} {j : ℕ} [NeZero j] {x y : Fin j → (ut U Ω).T}
open Per

theorem smul_term (c : ℕ) (x : (ut U Ω).T) (i) : U.π ^ c • (ut U Ω).P.term j x i = U.π ^ (c - i * j) • (ut U Ω).P.tm (frobeniusZPow p (U.f * i) x) := by
  rw [term, smul_smul, ← zpow_natCast, ← zpow_add₀ U.ne]; rfl

variable (U Ω j) in
theorem sec_near (l : ρ < 1) (e : 0 < ε) (t) : ∀ᶠ s : Finset ℤ in atTop, ∀ x : Fin j → (ut U Ω).T, ‖x‖ ≤ ρ →
    (ut U Ω).P.N t (sec x - ∑ i ∈ s, ∑ c : Fin j, U.π ^ (c.1 - i * j) • (ut U Ω).P.tm (frobeniusZPow p (U.f * i) (x c))) ≤ ε := by
  filter_upwards [lam_uniform (U := U) (NeZero.ne j) l e t] with s H x b
  rw [Finset.sum_comm, sec, ← Finset.sum_sub_distrib]
  refine gaussNorm_sum_le₂ e.le fun c _ => ?_
  simp only [← smul_term, ← Finset.smul_sum, ← smul_sub, N_smul, norm_pow]
  exact (mul_le_of_le_one_left (apply_nonneg _ _) (pow_le_one₀ (norm_nonneg _) U.lt.le)).trans (H _ _ _ _ ((norm_le_pi_norm x c).trans b) t le_rfl)

theorem sec_mem (h : ‖x‖ < 1) : sec x ∈ (ut U Ω).P.E j :=
  sum_mem fun c _ => Submodule.smul_mem _ _ (lam_mem _ (NeZero.ne j) ((norm_le_pi_norm x c).trans_lt h))

theorem term_le (h : ‖x‖ < 1) (e : 0 < ε) (b : (ut U Ω).P.N 0 (sec x) ≤ ε) (i : ℤ) (c : Fin j) :
    ‖U.π‖ ^ (c.1 - i * j) * ‖frobeniusZPow p (U.f * i) (x c)‖ ≤ ε := by
  obtain ⟨s, H, m⟩ := ((sec_near U Ω j h e 0).and (eventually_ge_atTop {i})).exists
  obtain ⟨d, hd⟩ : ∃ d : ℤ × Fin j ≃ ℤ, ∀ i c, d (i, c) = c.1 - i * j :=
    ⟨((Equiv.neg ℤ).prodCongr (.refl _)).trans (Int.divModEquiv j).symm, fun i c => by simp; ring⟩
  have := (ut U Ω).P.orth 0 ((s ×ˢ .univ).map d.toEmbedding) (fun n => frobeniusZPow p (U.f * (d.symm n).1) (x (d.symm n).2)) (d (i, c)) (by simpa using m)
  simp only [Finset.sum_map, Finset.sum_product, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at this
  simp only [hd, N_smul, NormTeichmuller, Real.exp_zero, Real.rpow_one, norm_zpow] at this
  exact this.trans (nle (gaussNorm_sub_le_symm (H x le_rfl)) b)

variable (U j) in
theorem sec_bdd (M : ℝ) : ∃ ρ ∈ Set.Ioo 0 1, ∀ (Ω : Geo p) (x : Fin j → (ut U Ω).T), ‖x‖ < 1 → (ut U Ω).P.N 0 (sec x) ≤ M → ‖x‖ ≤ ρ := by
  have π0 := pi_pos U
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt (max M 1) ((one_lt_inv₀ π0).2 U.lt)
  have T := ((Real.continuousAt_rpow_const 1 ((p : ℝ) ^ (U.f * (n + 1) : ℤ)) (.inl one_ne_zero)).tendsto.const_mul (‖U.π‖ ^ (-n : ℤ))).eventually_const_lt
    (u := max M 1) (by simpa using h)
  obtain ⟨ρ, T, l⟩ := ((T.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT one_pos)).exists
  refine ⟨ρ, l, fun Ω x h b => (pi_norm_le_iff_of_nonneg l.1.le).2 fun c => not_lt.1 fun lt => T.not_ge
    (le_trans ?_ (term_le h (by positivity) (le_max_of_le_left b) (n + 1) c))⟩
  rw [norm_frobeniusIterate]
  have := l.1
  exact mul_le_mul (zpow_le_zpow_right_of_le_one₀ π0 U.lt.le (by nlinarith [c.2, c.pos])) (by gcongr) (by positivity) (by positivity)

variable (U Ω j) in
theorem sec_small (e : 0 < ε) : ∀ᶠ x : Fin j → (ut U Ω).T in 𝓝 0, (ut U Ω).P.N 0 (sec x) ≤ ε := by
  obtain ⟨s, H⟩ := (sec_near U Ω j one_half_lt_one e 0).exists
  have (k : K) (l : ℤ) (c : Fin j) : ∀ᶠ x : Fin j → (ut U Ω).T in 𝓝 0, (ut U Ω).P.N 0 (k • (ut U Ω).P.tm (frobeniusZPow p l (x c))) ≤ ε := by
    have : (0 : ℝ) < p ^ l := by have := hp.out.pos; positivity
    simp only [N_smul, NormTeichmuller, Real.exp_zero, Real.rpow_one, norm_frobeniusIterate]
    exact ((((continuous_apply c).norm.rpow_const fun _ => .inr this.le).tendsto (0 : Fin j → (ut U Ω).T)).const_mul ‖k‖).eventually_le_const (by simpa [this.ne'])
  filter_upwards [Metric.closedBall_mem_nhds 0 one_half_pos, s.eventually_all.2 fun i _ => eventually_all.2 fun c : Fin j => this (U.π ^ (c.1 - i * j)) (U.f * i) c] with x m b
  exact nle (H x (by simpa using m)) (gaussNorm_sum_le₂ e.le fun i m => gaussNorm_sum_le₂ e.le fun c _ => b i m c)

variable (U E) in
def tiltCoordinates (ψ : X → Y) (φ : Hol D →ₐ[ℂ_[p]] Ω) (c : κ) : (ut U Ω).T := flat U φ fun x => co E (ψ x) c

theorem norm_coord_lt_one {ψ} (h : D.IsMor E (CompletedUnramifiedIntegers p K) ψ) (m : .of φ ∈ spec D) : ‖tiltCoordinates U E ψ φ‖ < 1 :=
  (pi_norm_lt_iff one_pos).2 fun c => flat_lt m (Tower₄.isMor_iff.1 h c) fun _ => Tower₄.co_lt _ _ _

theorem transfer (l : ρ ∈ Set.Ioo 0 1) (m : .of φ ∈ ball D ρ) (u v : κ → ring K D) {δ : ℝ} (e : 0 ≤ ε)
    (h : ∀ x, D.rad x ≤ (ρ + 1) / 2 → (∀ i, ‖(u i).1 x‖ ≤ δ) → ∀ i, ‖(v i).1 x‖ ≤ ε) (b : ‖fun i => flat U φ (u i).1‖ < δ) :
    ‖fun i => flat U φ (v i).1‖ ≤ ε := (pi_norm_le_iff_of_nonneg e).2 fun i => not_lt.1 fun n => by
  have b (i : κ) := (norm_flat (hol (u i))).symm.trans_lt ((norm_le_pi_norm (fun i => flat U φ (u i).1) i).trans_lt b)
  rw [norm_flat (hol (v i))] at n
  obtain ⟨_, ⟨x, r, rfl⟩, A, B⟩ := ((mem_closure_iff_frequently.1 (ball_subset_closure D (ρ' := (ρ + 1) / 2) l.1 (by linarith [l.2]) (by linarith [l.2]) m)).and_eventually
    ((eventually_all.2 fun i => ((Pt.continuous_val _).tendsto _).eventually_le_const (b i)).and (((Pt.continuous_val _).tendsto _).eventually_const_lt n))).exists
  simp only [cpt, Pt.of_apply, ev_sh (hol (u _)), ev_sh (hol (v _)), frobeniusIterate_zero, Tower₄.norm_sharp] at A B
  exact B.not_ge (h x r A i)

theorem rad_prod (z : X × Y) : (D.prod E).rad z ≤ ρ ↔ D.rad z.1 ≤ ρ ∧ E.rad z.2 ≤ ρ := by classical exact Disc.ReciprocityFractions.rad_prod_le

section
variable {G : Cover p K (Fin j)} (hG : G.IsStd U)
include hG

theorem rep {ψ} (h : D.IsMor G.D (CompletedUnramifiedIntegers p K) ψ) (σ) : Rep (D := D) (fun _ φ => sec (tiltCoordinates U G.D ψ φ)) σ fun x => G.q σ (ψ x) := by
  have H := Tower₄.isMor_iff.1 h
  refine ⟨fun ρ l => (src U D l).sec (fun c => ⟨_, H c⟩) fun c => ?_, fun x => HasSum.unique ?_ (hG σ _)⟩
  · obtain ⟨r, -, l, b⟩ := (H c).bound (fun _ => Tower₄.co_lt _ _ _) l.2
    exact ⟨r, l, fun ξ => flat_le ξ.mem (H c) b⟩
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e =>
    (sec_near U (PadicComplexField₂ p) j (norm_coord_lt_one (U := U) (Ω := PadicComplexField₂ p) h (cpt_mem D x)) e (Real.log (p ^ U.d σ))).mono fun s b => ?_
  simpa only [mem_closedBall_iff_norm', map_sub, map_sum, l_smul (U := U) (Ω := PadicComplexField₂ p), (ut U (PadicComplexField₂ p)).apply_teichmuller, ← map_pow Tower₄.sharp, frobenius_pow_prime_pow, tiltCoordinates, sharp_fro_flat (U := U) (Ω := PadicComplexField₂ p) (H _), ev_sh (H _),
    Tower₄.T_eq, smul_eq_mul, map_zpow₀] using ((ut U (PadicComplexField₂ p)).l_le σ _).trans (b _ le_rfl)

theorem sec_add {ψ χ} (h : D.IsMor G.D (CompletedUnramifiedIntegers p K) ψ) (k : D.IsMor G.D (CompletedUnramifiedIntegers p K) χ) (m : .of φ ∈ spec D) :
    sec (tiltCoordinates U G.D (fun x => ψ x + χ x) φ) = sec (tiltCoordinates U G.D ψ φ) + sec (tiltCoordinates U G.D χ φ) :=
  (rep hG (G.add_mor.comp (h.prod k)) IsAlgClosed.lift).unique ((rep hG h _).add (rep hG k _)) (fun _ => G.q_add _ _ _) m

theorem sec_smul {ψ} (h : D.IsMor G.D (CompletedUnramifiedIntegers p K) ψ) (k : K) (m : .of φ ∈ spec D) : sec (tiltCoordinates U G.D (fun x => k • ψ x) φ) = k • sec (tiltCoordinates U G.D ψ φ) :=
  (rep hG ((G.smul_mor k).comp h) IsAlgClosed.lift).unique ((rep hG h _).smul k) (fun _ => G.q_smul _ _ _) m

theorem sec_sub (l : ρ ∈ Set.Ioo 0 1) (e : 0 < ε) : ∃ δ > 0, ∀ x y : Fin j → (ut U Ω).T, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
    ∃ z : Fin j → _, ‖z‖ < 1 ∧ sec z = sec x - sec y ∧ (‖z‖ < δ → ‖x - y‖ ≤ ε) ∧ (‖x - y‖ < δ → ‖z‖ ≤ ε) := by
  have N : (G.D.prod G.D).IsMor G.D (CompletedUnramifiedIntegers p K) fun x => (-1 : K) • x.2 := (G.smul_mor (-1)).comp Disc.isMor_snd
  have S : (G.D.prod G.D).IsMor G.D (CompletedUnramifiedIntegers p K) fun x => x.1 + (-1 : K) • x.2 := (G.add_mor.comp (Disc.isMor_fst.prod N) :)
  have l' : (ρ + 1) / 2 < 1 := by linarith [l.2]
  obtain ⟨a, a0, A⟩ := Tower₄.mor_uniform G.add_mor l' e
  obtain ⟨b, b0, B⟩ := Tower₄.mor_uniform S l' e
  have ρ0 := l.1
  have Z : co G.D 0 = 0 := norm_eq_zero.1 ((Tower₄.rad_eq _).symm.trans G.rad_zero)
  have C1 (z i) : co (G.D.prod G.D) z (.inl i) = co G.D z.1 i := rfl
  have C2 (z i) : co (G.D.prod G.D) z (.inr i) = co G.D z.2 i := rfl
  refine ⟨min (min a b) ((ρ + 1) / 2), by positivity, fun x y hx hy => ?_⟩
  have le : ∀ i, ‖Sum.elim x y i‖ ≤ ρ := Sum.rec (fun i => (norm_le_pi_norm x i).trans hx) fun i => (norm_le_pi_norm y i).trans hy
  obtain ⟨φ, ⟨m, q⟩, -⟩ := existsUnique_flat (G.D.prod G.D) fun i => (le i).trans_lt l.2
  have mb := (mem_ball_iff _ l).2 ⟨m, fun i => by rw [← norm_co (U := U), q]; exact le i⟩
  let u (c) : ring K (G.D.prod G.D) := ⟨_, Tower₄.isMor_iff.1 S c⟩
  let v (c) : ring K (G.D.prod G.D) := ⟨_, Tower₄.Hol.coord (.inl c)⟩ - ⟨_, Tower₄.Hol.coord (.inr c)⟩
  rw [show x - y = fun c => flat U φ (v c).1 from funext fun c => by rw [← hom_apply m, map_sub, hom_apply, hom_apply, q, q]; rfl]
  refine ⟨_, norm_coord_lt_one S m, ?_, transfer l mb u v e.le fun z r h => ?_, transfer l mb v u e.le fun z r h => ?_⟩
  · rw [sec_add hG Disc.isMor_fst N m, sec_smul hG Disc.isMor_snd _ m, neg_one_smul, ← sub_eq_add_neg]
    exact congrArg₂ (sec · - sec ·) (funext fun c => q (.inl c)) (funext fun c => q (.inr c))
  all_goals simp only [le_min_iff, forall_and] at h; have r2 := ((rad_prod z).1 r).2
  · simpa [v, C1, C2] using A (z.1 + (-1 : K) • z.2, z.2) (0, z.2) ((rad_prod _).2 ⟨(Tower₄.rad_eq _).trans_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 h.2), r2⟩)
      ((rad_prod _).2 ⟨G.rad_zero.trans_le (by positivity), r2⟩) (by simpa [C1, C2, Z, a0.le, u] using h.1.1)
  · simpa [u, Z] using B z (z.2, z.2) r ((rad_prod _).2 ⟨r2, r2⟩) (by simpa [C1, C2, b0.le, v] using h.1.2)

theorem sec_unif (l : ρ ∈ Set.Ioo 0 1) (e : 0 < ε) :
    ∃ δ > 0, ∀ x y : Fin j → (ut U Ω).T, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → (ut U Ω).P.N 0 (sec x - sec y) ≤ δ → ‖x - y‖ ≤ ε := by
  obtain ⟨δ, d, H⟩ := sec_sub (Ω := Ω) hG l e
  have π0 := pi_pos U
  refine ⟨‖U.π‖ ^ j * (δ / 2), by positivity, fun x y a b h => ?_⟩
  obtain ⟨z, l, q, H, -⟩ := H x y a b
  rw [← q] at h
  refine H ((pi_norm_lt_iff d).2 fun c => (le_of_mul_le_mul_left (le_trans ?_ (term_le l (by positivity) h 0 c)) (by positivity)).trans_lt (half_lt_self d))
  simpa using mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one π0.le U.lt.le c.2.le) (norm_nonneg (z c))

theorem sec_inj (a : ‖x‖ < 1) (b : ‖y‖ < 1) (h : sec x = sec y) : x = y := eq_of_forall_dist_le fun ε e => by
  obtain ⟨ρ, r0, r1, l⟩ := Ser.exists_rho (max_lt a b)
  obtain ⟨δ, d, H⟩ := sec_unif (Ω := Ω) hG ⟨r0, r1⟩ e
  rw [dist_eq_norm]
  exact H x y (max_le_iff.1 l).1 (max_le_iff.1 l).2 (by simp [h, d.le])

end

theorem sec_surj {G : Cover p K (Fin 1)} (hG : G.IsStd U) {w} (m : w ∈ (ut U Ω).P.E 1) : ∃ x : Fin 1 → (ut U Ω).T, ‖x‖ < 1 ∧ sec x = w := by
  have S {w} (m : w ∈ (ut U Ω).P.E 1) : ∃ x : Fin 1 → (ut U Ω).T, ‖x‖ < 1 ∧ (ut U Ω).P.N 0 (w - sec x) ≤ ‖U.π‖ * (ut U Ω).P.N 0 w :=
    let ⟨x, h⟩ := exists_lam_near _ m; ⟨fun _ => x, by simpa [sec] using h⟩
  have (n : ℕ) : ∃ x : Fin 1 → (ut U Ω).T, ‖x‖ < 1 ∧ (ut U Ω).P.N 0 (w - sec x) ≤ ‖U.π‖ ^ n * (ut U Ω).P.N 0 w := by
    induction n with
    | zero => exact (S m).imp fun x h => ⟨h.1, h.2.trans (by rw [pow_zero]; gcongr; exact U.lt.le)⟩
    | succ n ih =>
      obtain ⟨x, a, h⟩ := ih
      obtain ⟨y, b, k⟩ := S (sub_mem (sec_mem a) m)
      obtain ⟨ρ, r0, r1, l⟩ := Ser.exists_rho (max_lt a b)
      obtain ⟨δ, -, H⟩ := sec_sub (Ω := Ω) hG ⟨r0, r1⟩ one_pos
      obtain ⟨z, l, e, -⟩ := H x y (max_le_iff.1 l).1 (max_le_iff.1 l).2
      exact ⟨z, l, gaussNorm_sub_le_symm (gaussNorm_le_of_eq (k.trans (by rw [pow_succ', mul_assoc]; gcongr; exact gaussNorm_sub_le_symm h)) (by rw [e]; ring))⟩
  choose x lt h using this
  obtain ⟨ρ, l, B⟩ := sec_bdd U 1 ((ut U Ω).P.N 0 w)
  have B (n : ℕ) := B Ω _ (lt n) (nle (gaussNorm_sub_le_symm ((h n).trans (mul_le_of_le_one_left (apply_nonneg _ _) (pow_le_one₀ (norm_nonneg _) U.lt.le)))) le_rfl)
  have T {ε : ℝ} (e : 0 < ε) : ∀ᶠ n in atTop, (ut U Ω).P.N 0 (w - sec (x n)) ≤ ε :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) U.lt).mul_const ((ut U Ω).P.N 0 w)).eventually_le_const (u := ε) (by simpa)).mono fun n => (h n).trans
  obtain ⟨y, t⟩ := cauchySeq_tendsto_of_complete (u := x) <| Metric.uniformity_basis_dist_le.cauchySeq_iff.2 fun ε e => by
    obtain ⟨δ, d, H⟩ := sec_unif (Ω := Ω) hG l e
    exact (eventually_atTop.1 (T d)).imp fun N h a i b k => (dist_eq_norm _ _).trans_le (H _ _ (B a) (B b) (ntr (gaussNorm_sub_le_symm (h a i)) (h b k)))
  have hy := le_of_tendsto' t.norm B
  refine ⟨y, hy.trans_lt l.2, sub_eq_zero.1 (((ut U Ω).P.N 0).nonpos_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε e => ?_))⟩
  obtain ⟨η, e', s⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (sec_small U Ω 1 e)
  obtain ⟨δ, d, H⟩ := sec_sub (Ω := Ω) hG l e'
  obtain ⟨n, a, b⟩ := ((T e).and ((tendsto_iff_norm_sub_tendsto_zero.1 t).eventually_lt_const d)).exists
  obtain ⟨z, -, q, -, H⟩ := H _ _ (B n) hy
  exact gaussNorm_sub_le_symm (ntr a (gaussNorm_le_of_eq (s (mem_closedBall_zero_iff.2 (H b))) q.symm))

end ArtinSoluble.L.BerkovichSpaces.Far.CoverSections
