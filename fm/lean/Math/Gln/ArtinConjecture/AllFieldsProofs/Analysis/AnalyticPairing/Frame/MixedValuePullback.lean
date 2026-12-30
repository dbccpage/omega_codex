import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing.Frame
open Filter Topology Function Matrix
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Vec ArtinSoluble.L.Vec.Val ArtinSoluble.L.Loc ArtinSoluble.L.Vec.Res
open ArtinSoluble.C.Rec (M Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} (F : Model 𝔈 K)

variable (N) in
theorem exists_Δ_mixed : ∃ d : (𝔈.disc (Two N F)).hol, d.1 = Δ F ∧
    ∀ (f f' : Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (w : Emb p K → ℕ), mNum F f f' w ∈ locAt _ d := by
  let A (e s i) : Matrix (Fin N) (Fin N) (𝔈.disc (Two N F)).hol := .of fun r c => ⟨_, coord_mem F e s (F.emb (!s, i)) r c⟩
  have key (e s) (d) (hd : ∀ i, (A e s i).det ∣ d) (f) (w : Emb p K → ℕ) : (fun x => F.num s f (fun σ => w σ) (x ∘ e)) ∈ locAt _ d := by
    have h1 (i) : (fun x => (F.coord s (F.emb (!s, i)) (x ∘ e)).det⁻¹) ∈ locAt _ d := by
      convert inv_mem_locAt (hd i) using 2 with x
      exact congrArg _ ((at' x).map_det (A e s i)).symm
    simp only [Model.num, _root_.zpow_neg, zpow_natCast, ← inv_pow]
    rw [← Finset.prod_fn]
    refine prod_mem fun i _ => mul_mem (a := fun x => (f _).eval _) ?_ (pow_mem (h1 i) _)
    induction f (F.emb (!s, i)) using MvPolynomial.induction_on with
    | C c => simpa using hol_le_locAt d (ArtinSoluble.C.Rec.Disc.ReciprocityFractions.cmem c)
    | add P Q h k => simp only [map_add]; exact add_mem h k
    | mul_X P l h =>
      simp only [map_mul, MvPolynomial.eval_X, inv_def, Ring.inverse_eq_inv] at h ⊢
      refine mul_mem h (mul_mem (b := fun x => adjugate _ l.1 l.2) (h1 i) ?_)
      convert hol_le_locAt d ((A e s i).adjugate l.1 l.2).2 using 2 with x
      exact (congrFun₂ ((at' x).map_adjugate (A e s i)) l.1 l.2).symm
  refine ⟨(∏ i, (A .inr false i).det ^ N) * ∏ i, (A .inl true i).det ^ N, funext fun x => ?_, fun f f' w => ?_⟩
  · rw [show ∀ d : (𝔈.disc (Two N F)).hol, d.1 x = at' x d from fun _ => rfl]
    simp only [map_mul, map_prod, map_pow, RingHom.map_det]; rfl
  have dv (e s i) : (A e s i).det ∣ ∏ i, (A e s i).det ^ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; rw [Matrix.det_isEmpty]; exact one_dvd _
    · exact (dvd_pow_self _ h0.ne').trans (Finset.dvd_prod_of_mem (fun i => (A e s i).det ^ N) (Finset.mem_univ i))
  exact mul_mem (key .inl true _ (fun i => (dv _ _ i).mul_left _) f fun σ => w σ + N)
    (key .inr false _ (fun i => (dv _ _ i).mul_right _) f' fun σ => w σ + N)

theorem pull_pol₂_mixed (𝔉 : Frame N F) (m : ℕ) {Ψ : Mat K N × Mat K N → ℂ_[p]} (hΨ : IsCc Ψ)
    (hu : ∀ k, Ψ k ≠ 0 → IsUnit k.1 ∧ IsUnit k.2) (w : Emb p K → ℕ) (f f' : Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) :
    𝔈.pull (𝔉.change m) (pol₂ F Ψ f f' fun σ => (w σ + N : ℕ)) =
    (𝔈.disc (Two N F)).dfrac (fun l => (holomorphicDenominator 𝔉 m l).1) (𝔉.pt m) Ψ (mNum F f f' w ∘ 𝔈.lin (𝔉.change m)) (mixedDiffOpPoly F f f' w) := by
  obtain ⟨d, hd, h⟩ := exists_Δ_mixed N F
  obtain ⟨n, hn⟩ := Eventually.exists (h f f' w)
  have ok : (𝔈.disc (Two N F)).IsRationalFractionData (den N F) (pt₂ F) Ψ (mNum F f f' w) :=
    ⟨isZeros_den F, hΨ.1, hΨ.2, _, pow_mem d.2 n, Set.forall_mem_image.2 fun k hk => pow_ne_zero n (hd ▸ Δ_pt F (hu k hk)), hn⟩
  exact ok.pull_dfrac (s := id) _ (𝔈.isAdic_lin (𝔉.isUnit_change m)) (funext (𝔉.lin_pt m)) ⟨𝔉.isZeros m, hΨ.1, hΨ.2,
    ArtinSoluble.C.Rec.Disc.ratOn_mono (by rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, (𝔉.lin_pt m k).symm⟩) ((isMor 𝔉 m).comp_mem_ratOn ok.rat)⟩

theorem value_aux_mixed_aux (𝔉 : Frame N F) (j : ℕ) {Ψ : Mat K N × Mat K N → ℂ_[p]} {m M : ℕ} (hm : 1 ≤ m) {T : ℂ_[p]}
    (hT : ‖T‖ = cyc p m) {κ : (Two N F →₀ ℕ) → Pole p (Two N F) → ℂ_[p]}
    (hκ : IsWeilKernel 𝔈 𝔉.ω 𝔉.o 𝔉.γ T (𝔉.g j) κ) {h : (Two N F → ℕ) → ℂ_[p]}
    (per : ∀ k k', (∀ i, k i ≡ k' i [MOD p ^ M]) → h k = h k')
    (hW : ∀ i, ∀ k ∈ ord 𝔉, Res.at' ((setting 𝔉 j hm hT).v k) ((setting 𝔉 j hm hT).W i) ^ p ^ M = 1)
    (hh : ∀ m, ‖mahlerCoefficient (centre 𝔉.o T) (fun k => h k) m‖ ≤ (‖T‖ ^ (p ^ 3 + 1)) ^ m.degree)
    (eΨ : (setting 𝔉 j hm hT).Ψ (fun ζ => avg (p ^ M) fun k => h k * ∏ i, (ζ i)⁻¹ ^ k i) = Ψ) (hΨ : IsCc Ψ)
    (hu : ∀ k, Ψ k ≠ 0 → IsUnit k.1 ∧ IsUnit k.2) (w : Emb p K → ℕ) {n : ℕ} (C : Fin n → ℂ_[p])
    (f f' : Fin n → Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (P : Mat K N → ℂ_[p]) (d : ℕ)
    (hP : ∀ x : Two N F → 𝔈.X, Δ F x ≠ 0 → ∀ κ' : Mat K N,
      Δ F x * ∑ t, C t * mNum F (f t) (f' t) w x * (mixedDiffOpPoly F (f t) (f' t) w).eval (row F x κ') = P κ')
    (hd : ∀ (c : ℚ_[p]) (κ' : Mat K N), P (c • κ') = algebraMap ℚ_[p] ℂ_[p] c ^ d * P κ') {c : ℂ_[p]}
    (hc : c * (jacobian (idx N F) (𝔉.b j)).det * ((p : ℂ_[p]) ^ (2 * (m + j)))⁻¹ ^ (Fintype.card (Two N F) + d) = 1)
    (a : Pole p (Two N F)) :
    HasSum (fun m => mahlerCoefficient (centre 𝔉.o T) (fun k => h k * P (latPt (𝔉.b j) k)) m * κ m a)
      ((c • 𝔈.pull (𝔉.change m) (mPol F Ψ C f f' fun σ => (w σ + N : ℕ))) a) := by
  have t0 := cyc_pos (p := p) m
  rw [IsWeilKernel, hT, show 𝔉.g j = ((setting 𝔉 j hm hT).W₀ * ∏ i, (setting 𝔉 j hm hT).W i).1 by
    rw [Subring.coe_mul, SubmonoidClass.coe_finsetProd]; rfl] at hκ
  rw [hT] at hh
  have := (setting 𝔉 j hm hT).residue_periodic hκ (by positivity) ?_ (x₀ := 𝔉.pt m (1, 1)) ?_ per
    (fun a ha i => hW i a ((pre_box 𝔉 m).le ha)) hh (T := Fin n)
    (g := fun t => mNum F (f t) (f' t) w ∘ 𝔈.lin (𝔉.change m)) (fun t => ?_) (fun t => c • C t • mixedDiffOpPoly F (f t) (f' t) w)
    (fun k => P (latPt (𝔉.b j) k)) (fun x hx k => ?_) a
  · let ev : ArtinSoluble.C.Rec.M p (Two N F) →+ ℂ_[p] := .mk' (· a) fun _ _ => rfl
    rw [show ∀ α : ArtinSoluble.C.Rec.M p (Two N F), α a = ev α from fun _ => rfl]
    simp only [mPol, map_sum, map_smul, pull_pol₂_mixed F 𝔉 m hΨ hu, Finset.smul_sum]
    simp only [eΨ, map_smul] at this
    exact this
  · change cyc p m ^ (p ^ 3 + 1) * _ < 1
    rw [pow_succ', mul_inv_cancel_right₀ (by positivity)]; exact cyc_lt m
  · rw [setting_det, 𝔉.lin_pt]
    exact mul_ne_zero (mul_ne_zero (by simp [NeZero.ne p]) (right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one hc)))
      (Δ_pt F ⟨isUnit_one, isUnit_one⟩)
  · obtain ⟨d', hd', h'⟩ := exists_Δ_mixed N F
    obtain ⟨c', hc'⟩ : ∃ c', ∀ x, (setting 𝔉 j hm hT).A.det.1 x = c' * Δ F (𝔈.lin (𝔉.change m) x) :=
      ⟨_, setting_det 𝔉 j hm hT⟩
    refine Eventually.mono (h' (f t) (f' t) w) fun n' hn => ?_
    refine Set.mem_of_eq_of_mem (funext fun x => ?_) (ArtinSoluble.C.Rec.Disc.ReciprocityFractions.smul_mem_hol (c' ^ n') ((isMor 𝔉 m).comp_mem hn))
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, Function.comp_apply, hc', hd', smul_eq_mul]; ring
  · rw [setting_det] at hx ⊢
    rw [setting_vec, Finset.mul_sum]
    have e := hP _ (right_ne_zero_of_mul hx) (((p : ℚ_[p]) ^ (2 * (m + j)))⁻¹ • latPt (𝔉.b j) k)
    rw [hd, map_inv₀, map_pow, map_natCast] at e
    simp only [MvPolynomial.smul_eval, Function.comp_apply]
    generalize ((p : ℂ_[p]) ^ (2 * (m + j)))⁻¹ = q at e hc ⊢
    rw [← Finset.mul_sum]
    simp only [mul_left_comm _ c, ← Finset.mul_sum]
    simp only [mul_assoc, mul_left_comm (C _)] at e
    linear_combination -(P (latPt (𝔉.b j) k)) * hc - q ^ Fintype.card (Two N F) * (jacobian (idx N F) (𝔉.b j)).det * c * e

end ArtinAllFieldsProofs.AnalyticPairing.Frame
