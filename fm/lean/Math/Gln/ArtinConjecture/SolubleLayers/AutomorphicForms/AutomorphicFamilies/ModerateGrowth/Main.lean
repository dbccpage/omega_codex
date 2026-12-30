import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.ModerateGrowth.Local
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.ThetaInfinitesimalCharacter
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.Continuity
noncomputable section
namespace ArtinSoluble.X.Fr.Bd
open Filter Topology Set NumberField MeasureTheory ArtinGalois.SliceCentralCharacter ArtinGaloisProofs.ThetaRegularity
open EisensteinContinuation.K (IteratedDifference₅)
open ArtinGalois.KA (entrywiseNorm)
open ArtinGalois.AutomorphicAnalyticInputs (cpt)
open scoped Classical Matrix.Norms.Elementwise
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N L L' κ : ℕ} (g : GlobalChoices k) {x y s : RamanujanSelberg.G k N} {Φa Φf : RamanujanSelberg.G k N → ℂ}

def Den (L : ℕ) (x : RamanujanSelberg.G k N) : Prop := ∀ w i j, Valued.v ((L : w.adicCompletion k) * (cpt w x).val i j) ≤ 1

theorem den_iff : Den L x ↔ ∀ w i j, ‖(L • x.val i j).2 w‖ ≤ 1 := forall₃_congr fun w i j => by
  rw [← nsmul_eq_mul]; exact Valued.toNormedField.norm_le_one_iff.symm

theorem Den.mul (h : Den L x) (h' : Den L' y) : Den (L * L') (x * y) := fun w i j => by
  rw [map_mul (cpt w), Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
  refine Valuation.map_sum_le _ fun a _ => ?_
  rw [Nat.cast_mul, mul_mul_mul_comm, map_mul]
  exact mul_le_one' (h w i a) (h' w a j)

theorem Den.bar (std : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (h : Den L x) : Den L (g.bar x) := den_iff.2 fun w i j => by
  change ‖(L • g.c (x.val i j)).2 w‖ ≤ 1
  rw [← map_nsmul, (std k _ g.hc).2]; exact den_iff.1 h _ i j

theorem exists_den {Ω} (h : IsCompact Ω) : ∃ L ≠ 0, ∀ x : RamanujanSelberg.G k N, fp x ∈ Ω → Den L x := by
  obtain ⟨L, n, H⟩ := Z.K.Ad.absorb (k := k) (h.image (continuous_pi fun i : Fin N × Fin N => Units.continuous_val.matrix_elem i.1 i.2))
    (set_pi_mem_nhds finite_univ fun _ _ => AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.mem_nhds (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k).zero_mem)
  exact ⟨L, n, fun x m => den_iff.2 fun w i j => H _ ⟨_, m, rfl⟩ (i, j) trivial w⟩

theorem archComponent_conj (w) : cI w (g.bar x) = (cI w x).map star := congrArg Units.val (InfP.pr_bar_eq_conj g w (x := x))

theorem archComponent_inv (w) : cI w x⁻¹ = (cI w x)⁻¹ := (Matrix.inv_eq_left_inv (by rw [← complexComponent_of_mul, inv_mul_cancel, complexComponent_one_eq_one])).symm

theorem archComponent_act (w) : cI w (g.act s x) = tw (cI w s) (cI w x) := by rw [GlobalChoices.act, complexComponent_of_mul, complexComponent_of_mul, archComponent_conj, archComponent_inv, tw]

def wt (κ : ℕ) (s : RamanujanSelberg.G k N) : ℝ := ∏ w, entrywiseNorm (cI w s) ^ (-(κ : ℝ))

theorem wt_eq : wt κ s = ∏ w, (entrywiseNorm (cI w s) ^ κ)⁻¹ := by simp only [wt, Real.rpow_neg (mnorm_nonneg _), Real.rpow_natCast]

theorem wt_nonneg : 0 ≤ wt κ s := Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (mnorm_nonneg _) _

theorem wt_act (p : 0 < N) {R} (h : Small x R) : wt κ (g.act s x) ≤ R ^ (2 * κ * Fintype.card (InfinitePlace k)) * wt κ s := by
  rw [wt_eq, wt_eq, pow_mul, pow_mul, Fintype.card, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  have pos (w) (s : RamanujanSelberg.G k N) := pow_pos (mnorm_pos p w s) κ
  refine Finset.prod_le_prod₀ (fun w _ => (inv_pos.2 (pos w _)).le) fun w _ => ?_
  rw [le_mul_inv_iff₀ (pos w s), inv_mul_le_iff₀' (pos w _), ← mul_pow]
  exact pow_le_pow_left₀ (mnorm_nonneg _) (by
    rw [archComponent_act]; exact le_tw (Matrix.isUnits_det_units (InfP.pr w x)) (h w).1 (by rw [← archComponent_inv]; exact (h w).2)) _

open Matrix in
theorem arch_unif {l} (a : Arch l κ Φa) : ∃ (c : ℂ) (Φ : InfinitePlace k → _ → ℂ), (∀ s, Φa s = c * ∏ w, Φ w (cI w s)) ∧
    ∀ w, UnifAt (fun (s : {s : Matrix (Fin N) (Fin N) ℂ // s * s.map star = 1}) a => entrywiseNorm s.1 ^ κ • Φ w (tw s.1 a)) 1 := by
  obtain ⟨c, Φ, v, e, H⟩ := a
  refine ⟨c, Φ, e, fun w => ?_⟩
  obtain ⟨⟨m, -, -, ps⟩, -, sm, ⟨μ, _, -, int⟩, bd⟩ := H w
  have : BorelSpace (orthogonalGroup (Fin N) ℝ) := ⟨rfl⟩
  have : CompactSpace (orthogonalGroup (Fin N) ℝ) := isCompact_iff_compactSpace.1 ((isCompact_closedBall (0 : ℝ) 1).matrix.of_isClosed_subset
    isClosed_unitary fun a h i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary h i j))
  have sm' := sm.mono (t := {a | a.det ≠ 0}) fun _ h => Ne.isUnit h
  obtain ⟨F, hF, eq⟩ := ((InfP.eig_id_and_eig_conj (f := fun h => v w h.val) m ⟨v w, sm', fun _ => rfl⟩
    fun b h t => ps b.val h.val t (isUnits_det_units b) (isUnits_det_units h)).1.compact (μ := μ) (.inl rfl)
    (o := fun o => GeneralLinearGroup.map (algebraMap ℝ ℂ) (Unitary.toUnits o)) (continuous_subtype_val.matrix_map Complex.continuous_ofReal)).1
  refine unifAt (Φ := Φ w) (fun a u => ?_) bd
  have eq' (b : Matrix (Fin N) (Fin N) ℂ) (u : IsUnit b.det) : Φ w (tw 1 b) = F b := by rw [tw, mul_one, int b u]; exact eq (b.nonsingInvUnit u)
  replace hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun b : Matrix (Fin N) (Fin N) ℂ => F (of.symm b)) {a | a.det ≠ 0} := hF
  exact (hF.contDiffAt (x := a) ((eventually_unit u).mono fun _ h => h.ne_zero)).congr_of_eventuallyEq ((eventually_unit u).mono eq')

theorem norm_iteratedDifference_arch_le (p : 0 < N) {l} (a : Arch l κ Φa) (J : ℕ) : ∃ C ≥ 0, ∃ δ > (0 : ℝ), ∀ s, g.InAdelicSymmetricSpace s → ∀ η ∈ Icc 0 δ, ∀ l : List (RamanujanSelberg.G k N), l.length = J →
    (∀ y ∈ l, Near η y) → ‖IteratedDifference₅ (l.map fun y u => u * y) (fun u => Φa (g.act s u)) 1‖ ≤ C * η ^ J * wt κ s := by
  obtain ⟨c, Φ, e, H⟩ := arch_unif a
  obtain ⟨C, δ, pos, H⟩ := (UnifAt.prod H).gd (LinearMap.mul ℝ (InfinitePlace k → Matrix (Fin N) (Fin N) ℂ)).flip J
  refine ⟨|C * ‖c‖|, abs_nonneg _, δ, pos, fun s hs η hη l len hl => ?_⟩
  have : Nonempty {Y : InfinitePlace k → Matrix (Fin N) (Fin N) ℂ // ‖Y‖ ≤ 1} := ⟨0, by simp⟩
  have ex (y : RamanujanSelberg.G k N) (h : Near η y) : ∃ Y : {Y : InfinitePlace k → Matrix (Fin N) (Fin N) ℂ // ‖Y‖ ≤ 1}, ∀ w, η • Y.1 w = cI w y - 1 := by
    obtain ⟨Y, m, e⟩ := (Set.ext_iff.1 (smul_unitClosedBall_of_nonneg hη.1) fun w => cI w y - 1).2
      (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hη.1).2 fun w => (Matrix.norm_le_iff hη.1).2 (h.2 w)))
    exact ⟨⟨Y, mem_closedBall_zero_iff.1 m⟩, congrFun e⟩
  choose! Y hY using ex
  replace H := norm_mul_le_of_le (H (fun w => ⟨cI w s, by rw [← archComponent_conj g, ← complexComponent_of_mul, hs, complexComponent_one_eq_one]⟩) η hη (l.map Y) (by simpa)) (le_refl ‖c * wt κ s‖)
  rw [← EisensteinContinuation.K.iteratedDifference_mul_const] at H
  refine le_trans (le_of_eq (congrArg _ (iteratedDifference_eq_of_rel (fun u a => ∀ w, cI w u = a w) (fun u a h => ?_) ?_ complexComponent_one_eq_one))) (H.trans ?_)
  · rw [e, mul_left_comm, wt_eq, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun w _ => ?_)
    rw [archComponent_act, h, mul_comm, ← Complex.real_smul, inv_smul_smul₀ (pow_pos (mnorm_pos p w s) κ).ne']
  · simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro y m u a h w
    change _ = a w + η • (a w * (Y y).1 w)
    rw [← mul_smul_comm, hY y (hl y m), complexComponent_of_mul, h, mul_sub_one, add_sub_cancel]
  · rw [norm_mul, Complex.norm_of_nonneg wt_nonneg, ← mul_assoc, mul_right_comm C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hη.1 J)) wt_nonneg

theorem moderate (std : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (p : 0 < N) {l B r} (a : Arch l κ Φa) (sz : Size g Φf B L r)
    (fin : ∀ x y, g.InAdelicSymmetricSpace x → g.InAdelicSymmetricSpace y → fp x = fp y → Φf x = Φf y) (conv : ∀ x, Summable fun s : g.RationalSymmetricSpaceModCenter N => (Φa * Φf) (g.act s.out.1.1 x))
    (cnt : ∀ L, 0 < L → Summable fun s : g.RationalSymmetricSpaceModCenter N =>
      if ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ Den L (RamanujanSelberg.blockScalarDiagonal N z * s.out.1.1) then wt κ s.out.1.1 else 0) : Moderate (g.θ (Φa * Φf)) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, ∀ (s x : RamanujanSelberg.G k N) R, Small x R → wt κ (g.act s x) ≤ R ^ e * wt κ s := ⟨_, fun _ _ _ => wt_act g p⟩
  refine ⟨e, fun Ω hΩ J => ?_⟩
  obtain ⟨D, ne, hD⟩ := exists_den (hΩ.union hΩ.inv)
  obtain ⟨C, C0, δ, pos, H⟩ := norm_iteratedDifference_arch_le g p a J
  obtain ⟨T, hT⟩ := cnt (D * L * D) (by have := sz.pos; positivity)
  refine ⟨C * B * T, δ, pos, fun x R hx sm η hη l len hl => ?_⟩
  refine ((iteratedDifference_hasSum (fun u => (conv (x * u)).hasSum) _ 1).norm_le_of_bounded (hT.mul_left (C * η ^ J * R ^ e * B)) fun s => ?_).trans_eq (by ring)
  have hs := s.out.2
  generalize s.out.1.1 = s at hs ⊢
  have ins := symmetricSpace_act_mem_of_standardConj std g hs
  rw [iteratedDifference_eq_of_rel (g := fun u => Φa (g.act (g.act s x) u) * Φf (g.act s x)) (fun u v => u = v ∧ fp u = 1) ?_
    (List.forall₂_same.2 (List.forall_mem_map.2 fun y m u v h => ⟨by rw [h.1], by rw [map_mul, h.2, (hl y m).1, mul_one]⟩)) ⟨rfl, map_one _⟩, EisensteinContinuation.K.iteratedDifference_mul_const]
  · split_ifs with h
    · exact (norm_mul_le_of_le ((H _ (ins x) η hη l len hl).trans (mul_le_mul_of_nonneg_left (he s x R sm) (mul_nonneg C0 (pow_nonneg hη.1 J))))
        (sz.sup _ (ins x))).trans_eq (by ring)
    rw [mul_zero]
    refine norm_le_zero_iff.2 (mul_eq_zero_of_right _ (by_contra fun n => h ((sz.supp _ (ins x) n).imp fun z d => ⟨d.1, ?_⟩)))
    have := ((hD x (.inl hx)).mul d.2).mul ((hD x⁻¹ (.inr (by rwa [map_inv, Set.inv_mem_inv]))).bar g std)
    rwa [← ArtinGaloisProofs.ThetaSpectralExpansion.act_scalar_mul₂, GlobalChoices.act, bar_inv, mul_assoc x, mul_inv_cancel_right, mul_inv_cancel_left] at this
  · rintro u _ ⟨rfl, h⟩
    rw [Pi.mul_apply, fin _ _ (ins _) (ins x) (fp_act std g s (by rw [map_mul, h, mul_one])), act_mul]

theorem eq_zero (std : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (p : 0 < N) {l B r} (a : Arch l κ Φa) (sz : Size g Φf B L r) {c : ℂ} (lt : 1 < ‖c‖)
    (e : ∀ s, g.InAdelicSymmetricSpace s → (Φa * Φf) (g.act s x) = c * (Φa * Φf) s) (hs : g.InAdelicSymmetricSpace s) : (Φa * Φf) s = 0 := by
  obtain ⟨C, C0, δ, pos, H⟩ := norm_iteratedDifference_arch_le g p a 0
  have bd (m : ℕ) : ‖c ^ m * (Φa * Φf) s‖ ≤ C * B := by
    induction m generalizing s with
    | succ m ih => rw [pow_succ, mul_assoc, ← e s hs]; exact ih (symmetricSpace_act_mem_of_standardConj std g hs x)
    | zero =>
      rw [pow_zero, one_mul]
      refine norm_mul_le_of_le (le_trans (b := C * wt κ s) ?_ (mul_le_of_le_one_right C0 (Finset.prod_le_one₀ (fun _ _ => Real.rpow_nonneg (mnorm_nonneg _) _)
        fun w _ => Real.rpow_le_one_of_one_le_of_nonpos (one_le_mnorm_of_mul_map_star_eq_one p _ (by rw [← archComponent_conj g, ← complexComponent_of_mul, hs, complexComponent_one_eq_one])) (by simp)))) (sz.sup s hs)
      simpa [IteratedDifference₅, GlobalChoices.act, GlobalChoices.bar] using H s hs δ ⟨pos.le, le_rfl⟩ []
  by_contra n
  obtain ⟨m, h⟩ := pow_unbounded_of_one_lt (C * B / ‖(Φa * Φf) s‖) lt
  rw [div_lt_iff₀ (norm_pos_iff.2 n), ← norm_pow, ← norm_mul] at h
  exact h.not_ge (bd m)

end Bd

open Bd ArtinGaloisProofs.ThetaSpectralExpansion ArtinGalois.SliceCentralCharacter in
theorem thetaSeries_bounded : ArtinGalois.AutomorphicHeckeAnalysis.Sq.XBd := by
  intro hZ std hU hC hIn hT hSat hF k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₁, h₁⟩ := hU hIn hT hSat hF k k' L K hS T gc hB g n O hn
  obtain ⟨κ₂, h₂⟩ := hC hIn hT hSat hF k k' L K hS T gc hB g n O hn
  obtain ⟨κ₃, h₃⟩ := hZ k k' L K hS T gc hB g n O hn
  obtain ⟨κ₄, h₄⟩ := ArtinGaloisProofs.ThetaRegularity.repCnt std k g (2 * n + 1)
  refine ⟨κ₁ + κ₂ + κ₃ + κ₄, fun κ hκ Tw hN S t ht i => ?_⟩
  have off : IsSupportedOffS T Tw n gc 0 := fun p h => absurd h (Finset.notMem_empty p)
  obtain ⟨ct, maj⟩ := h₁ κ (by omega) Tw hN S i 0 off
  obtain ⟨⟨ω, mem, hω⟩, rat⟩ := h₃ κ (by omega) Tw hN S i
  obtain ⟨Lv, -, sz⟩ := S.size.choose_spec i 0 off
  have mod : Moderate (g.θ (S.Φ i 0)) := by
    refine moderate g std (by omega) S.arch sz (fun x y hx hy e => ?_) (fun x => ?_) (h₄ κ (by omega))
    · obtain ⟨_, -, -, _, _, h, -⟩ := S.pure i 0 off
      refine (h x hx).trans (.trans ?_ (h y hy).symm)
      simp only [ArtinGaloisProofs.ThetaRegularity.cpt_of_fp e]
    · obtain ⟨u, su, h⟩ := maj [] {x} isCompact_singleton
      exact su.of_norm_bounded fun s => h s x rfl
  refine (bounded (theta_cont g _ ct (maj [])) mod ?_ (theta_inv g (by omega) _ fun s z => rat 0 s z off) (fun z x => ?_)
    fun r a b μ _ D fd y => ?_).imp fun _ h _ => h _
  · filter_upwards [(ArtinGaloisProofs.ThetaRegularity.isOpen_congruenceOpenNeighbourhood Lv).mem_nhds (ArtinGaloisProofs.ThetaRegularity.one_mem_congruenceOpenNeighbourhood Lv)] with u m e
    exact theta_lev S i Lv sz.lev u e (ArtinGaloisProofs.ThetaRegularity.congruence_of_mem_congruenceOpenNeighbourhood sz.pos m)
  · rw [theta_cen S i ω fun s z => hω 0 s z off, norm_mul]
    obtain le | lt := le_or_gt ‖ω z‖ 1
    · exact mul_le_of_le_one_left (norm_nonneg _) le
    rw [show g.θ (S.Φ i 0) x = 0 from (tsum_congr fun s =>
      eq_zero g std (by omega) S.arch sz lt (fun s => hω 0 s z off) (ArtinGaloisProofs.ThetaRegularity.symmetricSpace_act_mem_of_standardConj std g s.out.2 x)).trans tsum_zero, norm_zero, mul_zero]
  · simpa only [mul_assoc, mul_inv_cancel, mul_one] using h₂ κ (by omega) Tw hN S t ht i r a b μ D fd (y * t)

end ArtinSoluble.X.Fr
