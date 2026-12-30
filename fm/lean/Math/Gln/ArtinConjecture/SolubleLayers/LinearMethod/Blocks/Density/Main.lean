import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.Shifts
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.MatrixSystems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeFormExistence
open Matrix (diagonal)
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Dens
open Chars Classical
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C G ι : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C] [CharZero C]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] [HasQuad K] [Fintype ι] {r R : Rad C} {φ : Kˣ →ₜ* G} {g : Chars G C → C} {w : Emb p K → C}

instance : Nontrivial (Emb p K) := by
  obtain ⟨w, e⟩ := deg_surjective (p := p) 1
  refine ⟨(gal w).toAlgHom.comp K.val, K.val, ne_of_apply_ne side ?_⟩
  rw [side_eq (w := w) fun _ => rfl, side_eq (w := 1) (by simp)]; simp [e]

theorem Data.mul_mem_largeIntegerWeightTwists (D : Data φ r) : ∀ χ ∈ LargeIntegerWeightTwists φ w 0, ∀ τ σ (m k j : ℕ), χ * (D.x τ ^ m * D.x σ ^ k * D.α ^ j) ∈ LargeIntegerWeightTwists φ w 0 := fun χ h τ σ m k j ρ =>
  let ⟨n, n0, e⟩ := h ρ; ⟨n + m * (if ρ = τ then D.M else 0) + k * (if ρ = σ then D.M else 0), by omega, by simp [← add_assoc, e]⟩

theorem line_ne (hr : r.1 < (p : ℝ)⁻¹) {f : Chars G C → C} (h : IsVectorFunctionOver (hol G r) f) {ζ} (m : ζ ∈ bl G r) {j : ℤ} (z : f (ζ ^ j) ≠ 0) :
    ∀ᶠ k : ℤ in cofinite, f (ζ ^ k) ≠ 0 :=
  Set.Finite.compl_mem_cofinite <| by_contra fun i =>
    z (h.approx.strassmann_circle hr m i ((bl G r).zpow_mem m j) (IsUltrametricDist.norm_intCast_le_one C j) (padicLog_zpow_apply ζ j))

variable (p2 : p ≠ 2) (F : Frame K) {η : ι → Kˣ →ₜ* Cˣ} (inj : Function.Injective η) (hw : ∀ i σ, wt (η i) σ = w σ) (h : ∀ i, IsGenOnBall R (twist (η i) φ))
  (alg : ∀ i, ∃ χ ∈ bl G R, ∃ m, ∀ u : Kˣ, ‖(u : K)‖ = 1 → twist (η i) φ χ u = algebraMap _ C (mono m u))
include p2 inj hw h alg

set_option maxHeartbeats 800000 in
theorem Data.sys (D : Data φ r) (hr : r.1 < (p : ℝ)⁻¹) (le : r ≤ R) (hg : IsVectorFunctionOver (hol G R) g) (g0 : ∀ᶠ χ in gen G R, g χ ≠ 0)
    (c : ∀ i, Coord R (twist (η i) φ) g) {E : Chars G C → Mat ι (Emb p K) C} (hE : ∀ χ i, (c i).mat χ (F.exp _) = E χ i) : Sys R D.x D.α (LargeIntegerWeightTwists φ w 0) E := by
  have hw' (i) (χ : Chars G C) (σ) : wt (twist (η i) φ χ) σ = w σ + lw φ σ χ := by rw [wt_twist, hw]
  have my (τ σ) (n : ℕ) := pow_mem (div_mem (D.mem σ) (D.mem τ)) n
  choose A hA exp det neg using fun τ σ (ne : τ ≠ σ) (n : ℕ) i => (c i).exists_shift (k := D.M * n) p2 F (h i) (hw' i) g0 D (characterBall_mono le (my τ σ n)) ne fun χ u => by
    obtain ⟨a, b⟩ := mul_ne_zero_iff.1 (D.eq τ u ▸ (D.x τ (φ u)).ne_zero)
    simp only [twist_apply, Algebra.algebraMap_self_apply, Chars.mul_apply, Chars.pow_apply, Chars.div_apply, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_div_eq_div_val, D.eq, mul_div_mul_right _ _ b, pow_mul, mul_assoc, ← mul_pow, div_mul_cancel₀ _ a]
  simp only [hE] at exp neg
  have cp (τ σ ne n) : Compat R (LargeIntegerWeightTwists φ w 0) E ((D.x σ / D.x τ) ^ n) fun χ i => A τ σ ne n i χ := by
    choose κ _ e using exp τ σ ne n
    exact ⟨.pi (hA τ σ ne n), fun χ m a b => ⟨_, funext fun i => e i χ m a b⟩⟩
  have bas (i) {χ} (m : χ ∈ bl G R) (po : χ ∈ LargeIntegerWeightTwists φ w 0) := F.exists_basis_exp p2 (δ := twist (η i) φ χ)
    (fun σ => by rw [Pos, hw']; exact po σ) (offCollisions_of_mem_characterBall (h i) m).2 fun k => (IsGen.avoids (h i) m k).1
  refine ⟨fun σ => characterBall_mono le (D.mem σ), D.mul_mem_largeIntegerWeightTwists, fun χ po => (D.germDense_largeIntegerWeightTwists (w := w) (χ := χ) (fun σ => let ⟨k, _, e⟩ := po σ; ⟨k, by simpa⟩) 0).mono fun _ => And.left,
    ?_, fun χ m po i => ?_, ?_, fun U hU χ m po => ?_, fun i => ?_⟩
  · filter_upwards [g0, gen_mem G R] with χ z m po
    exact isUnit_mat.2 fun i => let ⟨b, e⟩ := bas i m po; by rw [← hE, ← e]; exact (c i).det_ne m z b
  · choose s hs e using exists_exp_sec p2 F (h i) (hw' i) po
    have k {ψ} (k : ψ ∈ bl G R) (a ρ) (z : lw φ ρ (χ * ψ) = lw φ ρ χ) : (c i).mat (χ * ψ) (s · _) a ρ = E (χ * ψ) i a ρ := by
      simp only [← hE, Coord.mat, Matrix.of_apply, e ρ _ (mul_mem m k) z]
    exact ⟨_, (((c i).sc_mat hs).left m).toGerm, Matrix.ext fun a ρ => k (one_mem _) a ρ (by rw [mul_one]), fun σ =>
      ((nr_tiny (D.x σ) D.α).eventually (tiny_mem R)).mono fun q h a ρ ne => k h a ρ (by simp [ne])⟩
  · filter_upwards [g0, gen_mem G R] with χ z m po τ σ ne
    rw [← mul_one χ] at z
    filter_upwards [eventually_le_atBot R, ((hg.left m).toGerm.inv z).small, eventually_characterBall_forall ((hg.left m).toGerm.tendsto.eventually_ne z)] with r' l gi z
    filter_upwards [eventually_pow_mem_characterBall (D.x σ / D.x τ) r'] with n y
    have a (i) := ((hA τ σ ne n i).left m).mono l
    refine ⟨_, fun ψ => (g (χ * ψ))⁻¹ ^ 2, cp τ σ ne n, fun i => ⟨y, (gi.pow 2).smul (a i), ?_, ?_⟩⟩
    · have pw {f} (h : DividesAlphaFree r' D.α f) (N : ℕ) : DividesAlphaFree r' D.α (f · ^ N) := by
        induction N with
        | zero => simpa using DividesAlphaFree.one
        | succ N ih => simpa only [pow_succ] using ih.mul h
      have g' := (hg.left m).mono l
      have q (σ) := (pw (DividesAlphaFree.one.of_dvd g' gi fun ψ k => mul_inv_cancel₀ (z ψ k)) 2).mul (g := fun ψ => wq φ (χ * ψ) w σ (D.M * n))
        ⟨((isVectorFunctionOver_weightProd R φ w σ _).left m).mono l, _, _, .const 1, fun _ _ => mul_one _, by simp [wq], (gen_left m (D.eventually_weightProd_ne_zero w σ _)).filter_mono (gen_mono l)⟩
      obtain ⟨d, N, hd, e⟩ := det τ σ ne n i
      simp only [Matrix.det_smul]
      exact (pw (pw (DividesAlphaFree.one.of_dvd gi g' fun ψ k => inv_mul_cancel₀ (z ψ k)) 2) _).mul ((pw (((q τ).right y).mul (q σ)) N).of_dvd (.det (a i).entry)
        ((hd.left m).mono l) fun ψ k => by rw [e _ (mul_mem m (characterBall_mono l k)), mul_assoc χ])
    obtain ⟨κ, κ0, e⟩ := exp τ σ ne n i
    refine ⟨fun s t a => .mk0 _ (mul_ne_zero (Dens.weightProd_ne_zero_of_mem (σ := σ) (k := D.M * n) (D.mul_mem_largeIntegerWeightTwists χ po τ σ (s + n) t 0)) (κ0 a)), fun s t j ψ eψ k => ?_⟩
    have : wq φ (χ * (D.x τ ^ (s + n) * D.x σ ^ t * D.α ^ 0)) w σ (D.M * n) = wq φ (χ * ψ) w σ (D.M * n) := by simp [wq, eψ]
    rw [Matrix.smul_mul, e _ (mul_mem m (characterBall_mono l k)) (eψ ▸ D.mul_mem_largeIntegerWeightTwists χ po _ _ _ _ _) (by rw [mul_assoc, pt_shift eψ]; apply D.mul_mem_largeIntegerWeightTwists χ po), mul_assoc χ,
      ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    refine congrArg (_ * diagonal ·) (funext fun a => ?_)
    rw [Units.val_mk0, this]; simp [mul_assoc, z ψ k]
  · choose n _ hn using id po
    obtain ⟨ζ, ⟨hk, (mζ : ζ ∈ bl G r)⟩, u, z, m'⟩ := ((gen_dense ((D.dense (t := -D.M) (by simp [D.pos.ne']) n).inter_ball r.2.pos)).and_eventually
      (gen_left m (Eventually.and hU (g0.and (gen_mem G R))))).exists
    choose k nk hk using hk
    have wn (ρ) : w ρ + lw φ ρ (χ * ζ) = -(D.M * k ρ - n ρ : ℕ) := by
      rw [Nat.cast_sub ((nk ρ).le.trans (Nat.le_mul_of_pos_left _ D.pos)), ← hn, characterWeight_mul, hk]; push_cast; ring
    choose b hb using fun i => IsGen.exists_basis_neg F p2 (h i) m' fun ρ => (hw' i _ ρ).trans (wn ρ)
    refine ⟨_, u, fun i => (c i).mat _ (b i), isUnit_mat.2 fun i => (c i).det_ne m' z (b i), fun τ => ?_⟩
    obtain ⟨σ, ne⟩ := exists_ne τ
    have mξ := div_mem mζ (my τ σ (k τ))
    have l0 : lw φ τ (ζ / (D.x σ / D.x τ) ^ k τ) = 0 := by simp [hk, ne.symm, mul_comm]
    choose S T hS hT s0 t0 rel using fun i => neg τ σ ne.symm (k τ) i χ m po _ (div_mem m' (characterBall_mono le (my τ σ (k τ))))
      (by rw [mul_div_assoc, characterWeight_mul, l0, add_zero]) _ (div_mul_cancel _ _) _ wn (b i) (hb i)
    refine ⟨σ, k τ, _, fun χ i => S i χ, fun χ i => T i χ, _, cp τ σ ne.symm _, .pi hS, .pi hT, (isVectorFunctionOver_characterWeight φ R τ).sub (.const (lw φ τ χ)), funext s0, funext t0, ?_, ?_⟩
    · filter_upwards [g0, gen_mem G R, D.eventually_weightProd_ne_zero w σ (D.M * k τ), D.eventually_weight_add_ne_zero τ (-lw φ τ χ)] with ψ z m q l
      exact ⟨by rwa [sub_eq_add_neg], _, mul_ne_zero (pow_ne_zero 2 z) q, funext fun i => rel i ψ m q⟩
    rw [mul_div_assoc]
    generalize ζ / (D.x σ / D.x τ) ^ k τ = ξ at mξ l0
    intro f g hf hg a b
    obtain ⟨j, a, b⟩ := ((line_ne hr ((hf.left m).mono le) mξ (j := 0) (by simpa)).and (line_ne hr ((hg.left m).mono le) mξ (j := 1) (by simpa))).exists
    exact ⟨_, mul_mem m (characterBall_mono le (zpow_mem mξ j)), by simp [l0], mul_ne_zero a b⟩
  obtain ⟨B⟩ := nonempty_bd p2 F
  obtain ⟨χ₀, m₀, k, a⟩ := alg i
  obtain ⟨V, hV⟩ : ∃ V : ι → Chars G C → C, ∀ i χ, V i χ = B.vol (twist (η i) φ χ) (F.exp _) := ⟨_, fun _ _ => rfl⟩
  refine ((D.wild p2 B hr inj hw hV m₀ a).and_eventually ((gen_mem G R).and (gen_tiny (g0.and (gen_mem G R))))).mono ?_
  rintro χ ⟨⟨po, wild⟩, m, near⟩
  refine ⟨po, fun τ => ?_⟩
  have (i : ι) : ∃ u, Tame u ∧ ∀ᶠ q in nr, u q.1 q.2 * (E (χ * (D.x τ ^ q.1 * D.α ^ q.2)) i).det = V i (χ * (D.x τ ^ q.1 * D.α ^ q.2)) := by
    obtain ⟨z, m1⟩ := at_one near
    refine ⟨_, .germ ((IsVectorFunctionOver.prod .univ fun _ : Emb p K => (hg.left m).toGerm.inv z).mul
      ((IsVectorFunctionOver.of_mem (A := hol G R) (IsGen.vol p2 (h i) B (c i).hs).approx).left m).toGerm) (fun e => ?_) (D.x τ) D.α, ?_⟩
    · refine top_ne_bot ((B.span_vol (offCollisions_of_mem_characterBall (h i) m1)).symm.trans (Ideal.span_eq_bot.2 (Set.forall_mem_range.2 fun v => ?_)))
      rw [(c i).vol_eq m1 z, e, zero_mul]
    filter_upwards [(nr_tiny (D.x τ) D.α).eventually near] with q k
    rw [hV, (c i).vol_eq k.2 k.1 _ (F.exp _), hE]
  choose u tu e using this
  refine ⟨fun t => (wild τ).1 (((tu i).mul t).congr (e i)), fun j ne N N0 t => (wild τ).2 j ne N N0
    (((Tame.prod (.range N) fun _ => (tu i).mul (tu j).inv).mul t).congr ?_)⟩
  filter_upwards [e i, e j] with q a b
  rw [← a, ← b, Finset.prod_const, Finset.card_range]; ring

theorem main (full : Full fun _ : Unit => φ) {P} (hP : IsPoly (monomials G C) (ball C .univ R.1) (fun a : ι × Emb p K => twist (η a.1) φ) P)
    {χ₀ : Chars G C} (m₀ : χ₀ ∈ bl G R) (int : ∀ σ, ∃ k : ℤ, w σ + lw φ σ χ₀ = k) {ε : ℝ} (hε : 0 < ε) (N : ℕ)
    (z : ∀ χ ∈ bl G R, χ / χ₀ ∈ ball C .univ ε → χ ∈ LargeIntegerWeightTwists φ w N → ∀ c : ι × Emb p K → C, P χ (fun a => c a • F.exp _ a.2) = 0) :
    ∀ χ ∈ bl G R, ∀ v, P χ v = 0 := by
  obtain ⟨r, hr⟩ := exists_rad p C (lt_min hε (lt_min (Pow.inv_p_pos p) R.2.pos))
  simp only [lt_min_iff] at hr
  obtain ⟨D⟩ := nonempty_data full r
  obtain ⟨g, hg, g0, ⟨c⟩⟩ := exists_coords p2 h
  have Y := D.sys p2 F inj hw h alg hr.2.1 hr.2.2.le hg g0 c fun _ _ => rfl
  have poly (s : ∀ i, Emb p K → ∀ χ : Chars G C, H (twist (η i) φ χ)) (hs : ∀ i a, Sct R (s i a)) :
      ∃ Q : Chars G C → Pol ι (Emb p K) C, IsVectorFunctionOver (hol G R) Q ∧ ∀ χ X, val X (Q χ) = P χ fun a => ∑ b, X a.1 b a.2 • s a.1 b χ := by
    clear z
    induction hP with
    | const k => exact ⟨_, .single k.approx 1, by simp⟩
    | form a k => exact ⟨_, .sum .univ fun b => .single (k _ (hs a.1 b)).approx (.X (a.1, b, a.2)), by simp [mul_comm]⟩
    | add _ _ a b => exact let ⟨_, a, e⟩ := a; let ⟨_, b, f⟩ := b; ⟨_, a.add b, by simp [e, f]⟩
    | mul _ _ a b => exact let ⟨_, a, e⟩ := a; let ⟨_, b, f⟩ := b; ⟨_, a.mul b, by simp [e, f]⟩
  suffices k : ∀ᶠ χ in gen G R, ∀ v, P χ v = 0 by
    intro χ m v
    choose s hs s0 using fun i a => (h i).toIsFam.exists_sec p2 m (offCollisions_of_mem_characterBall (h i) m).2 (v (i, a))
    obtain ⟨Q, hQ, e⟩ := poly s hs
    simpa [e, Matrix.one_apply, s0] using (hQ.map (val 1).toLinearMap).eq_zero (k.frequently.mono fun χ k => (e χ 1).trans (k _)) m
  obtain ⟨Q, hQ, e⟩ := poly _ fun i => (c i).hs
  let l (N : ℕ) := gen G R ⊓ 𝓟 {χ | χ / χ₀ ∈ bl G r ∧ χ ∈ LargeIntegerWeightTwists φ w N}
  have : (⨅ N, l N).NeBot := iInf_neBot_of_directed (Antitone.directed_ge fun a b k => inf_le_inf_left _ (principal_mono.2 fun χ h =>
      ⟨h.1, fun σ => (h.2 σ).imp fun _ h => ⟨k.trans_lt h.1, h.2⟩⟩)) fun N =>
    frequently_iff_neBot.1 (gen_dense' m₀ (((D.germDense_largeIntegerWeightTwists int N).inter_ball r.2.pos).mono fun _ h => ⟨by rw [mul_div_cancel_left]; exact h.2, h.1.1⟩))
  have le : ⨅ N, l N ≤ gen G R := (iInf_le l 0).trans inf_le_left
  have ev (N) : ∀ᶠ χ in ⨅ N, l N, χ / χ₀ ∈ bl G r ∧ χ ∈ LargeIntegerWeightTwists φ w N := le_principal_iff.1 ((iInf_le l N).trans inf_le_right)
  filter_upwards [g0, gen_mem G R] with χ ne m v
  suffices Q χ = 0 by
    simpa [this, mul_smul, ← Finset.smul_sum, (c _).sum_L m ne, ne] using (e χ fun i => .of fun b a => (g χ)⁻¹ * (c i).L χ (v (i, a)) b).symm
  refine Y.density le ((ev 0).mono fun _ => And.right) (fun τ σ n => tendsto_iInf.2 fun N => ?_) hQ ?_ m
  · have y := pow_mem (div_mem (D.mem σ) (D.mem τ)) n
    refine tendsto_inf.2 ⟨fun S k => le (gen_right (characterBall_mono hr.2.2.le y) k), tendsto_principal.2 ((ev (N + n * D.M)).mono fun χ k =>
      ⟨by rw [mul_div_right_comm]; exact mul_mem k.1 y, fun ρ => ?_⟩)⟩
    obtain ⟨k, lt, e⟩ := k.2 ρ
    have : n * (if ρ = τ then D.M else 0) ≤ n * D.M := by split_ifs <;> simp
    refine ⟨k + n * (if ρ = σ then D.M else 0) - n * (if ρ = τ then D.M else 0), by omega, ?_⟩
    rw [Nat.cast_sub (by omega)]; simp only [characterWeight_mul, characterWeight_pow, lw_div_eq_sub, D.lw_weightTwist_eq_ite, Nat.cast_add, Nat.cast_mul, ← e]; ring
  filter_upwards [ev N, (g0.and (gen_mem G R)).filter_mono le] with χ k ⟨ne, m⟩ t
  refine (e _ _).trans (.trans (congrArg _ (funext fun a => ?_)) (z χ m (ball_mono hr.1.le k.1) k.2 fun a => t a.1 a.2 * g χ))
  rw [mul_smul, ← (c a.1).sum_L m ne, Finset.smul_sum]
  simp [Coord.mat, smul_smul, mul_comm]

end ArtinSoluble.L.Blk.Dens
