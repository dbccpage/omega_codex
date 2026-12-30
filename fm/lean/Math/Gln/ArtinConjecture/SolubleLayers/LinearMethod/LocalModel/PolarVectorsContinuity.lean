import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.PolarVectors
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main

open Filter Topology Function

namespace ArtinSoluble.L.Loc.LocalModelProperties
open C.Rec C.Rec.Disc.RF
open C.Rec.Disc

variable {p : ℕ} [hp : Fact p.Prime] {ι κ X V S : Type} [Fintype ι] [Fintype κ] {D : Disc p ι X} {g w : X → ℂ_[p]}
  [DecidableEq ι] [TopologicalSpace V] {f : ι → X → ℂ_[p]} {v : V → X} {Ψ : V → ℂ_[p]} {l : Filter S}

theorem rationalFractionSymbol_bounded (h : D.IsRationalFractionData f v Ψ g) (hw : w ∈ D.hol) :
    ∃ C, ∀ g ∈ D.ratOn (v '' support Ψ), ‖D.rationalFractionSymbol f v Ψ (w * g)‖ ≤ C * ‖D.rationalFractionSymbol f v Ψ g‖ := by
  obtain ⟨Q, d, hd, hQ, -, H⟩ := model h
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℂ_[p] ‖D.mul w (D.inv Q)‖
  obtain ⟨r, r1, r2⟩ := (hQ.norm_le_iff hw c).1 hc.le
  refine ⟨‖c‖, fun g hg => ?_⟩
  obtain ⟨u, u1, u2, u3⟩ := exists_hol (to' h hg)
  have m := Div.smul_hol c (mul_mem (mem_hol r1) u1)
  have ok := to' h (hol_le_ratOn u1)
  rw [_root_.mul_comm w, u3 _ (hol_le_ratOn hw), H _ (mul_mem u1 hw),
    Div.inv_congr hQ (mul_mem m hd) (ReciprocityFractions.ofEq (ReciprocityFractions.lmul (mul_mem u1 hd) r2) (by simp only [Algebra.smul_def]; ring)), ← H _ m,
    RF.smul (ratOk_hol_mul ok (mem_hol r1)), ← mul' ok (mem_hol r1), norm_smul, u2]
  exact mul_le_mul_of_nonneg_left (by simpa using Disc.norm_mul_le (mem_hol r1) (Div.le_one r1) _) (norm_nonneg _)

theorem rationalFractionSymbol_poly (h : D.IsRationalFractionData f v Ψ g) (hw : w ∈ D.hol) (h1 : ∀ a, Ψ a ≠ 0 → ‖w (v a)‖ = 1) :
    ∃ C, ∀ g ∈ D.ratOn (v '' support Ψ), ∀ P : Polynomial ℤ,
      P.aeval w * g ∈ D.ratOn (v '' support Ψ) ∧ ‖D.rationalFractionSymbol f v Ψ (P.aeval w * g)‖ ≤ C * ‖D.rationalFractionSymbol f v Ψ g‖ := by
  obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt_one ℂ_[p]
  obtain ⟨N, N0, hN⟩ := zpow_near h hw h1 c0 c1
  choose C hC using fun i : Fin N => rationalFractionSymbol_bounded h (pow_mem hw i)
  obtain ⟨B, hB⟩ := Finite.exists_le C
  have : IsUltrametricDist (M p ι) := ultra
  refine ⟨B, fun g hg P => ?_⟩
  induction P using Polynomial.induction_on' with
  | add _ _ a b =>
    rw [map_add, _root_.add_mul, RF.add (to' h a.1) b.1]
    exact ⟨add_mem a.1 b.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a.2 b.2)⟩
  | monomial n a =>
    have m (n) := mul_mem (hol_le_ratOn (pow_mem hw n)) hg
    rw [Polynomial.aeval_monomial, eq_intCast, mul_assoc]
    refine ⟨mul_mem (intCast_mem _ _) (m n), ?_⟩
    rw [← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul ℂ_[p], RF.smul (to' h (m n)), norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans ?_
    have e := norm_near c1 ((hN (N * (n / N) : ℕ) (by simp)).2 g hg)
    rw [zpow_natCast] at e
    rw [← n.mod_add_div N, pow_add, mul_assoc, ← e]
    exact (hC ⟨_, n.mod_lt N0⟩ _ (m _)).trans (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))

theorem ppow_near (h : D.IsRationalFractionData f v Ψ g) (hw : w ∈ D.hol) (h1 : ∀ a, Ψ a ≠ 0 → ‖w (v a) - 1‖ < ‖(p : ℂ_[p])‖) {ε : ℝ}
    (c0 : 0 < ε) (c1 : ε < 1) : ∃ j : ℕ, ∀ n : ℤ, (p : ℤ) ^ j ∣ n → w ^ n ∈ nearOne h c0.le c1 := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  obtain ⟨C, hC⟩ := rationalFractionSymbol_poly h (add_mem (Div.smul_hol (p : ℂ_[p])⁻¹ (sub_mem hw (one_mem _))) (one_mem _)) fun a ha => by
    have : ‖(p : ℂ_[p])⁻¹ * (w (v a) - 1)‖ < ‖(1 : ℂ_[p])‖ := by
      simpa [inv_mul_lt_one₀ (norm_pos_iff.2 p0)] using h1 a ha
    exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne).trans ((max_eq_right this.le).trans norm_one)
  obtain ⟨j, hj⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (ReciprocityFractions.p_lt (p := p))).norm.mul_const C).eventually
    (eventually_lt_nhds (b := ε) (by simpa))).exists
  have A : w ^ p ^ j ∈ nearOne h c0.le c1 := ⟨hol_le_ratOn (pow_mem hw _), fun g hg => by
    obtain ⟨P, hP⟩ := (pow_dvd_pow _ j.le_succ).trans
      (dvd_sub_pow_of_dvd_sub (R := Polynomial ℤ) (p := p) (a := p * (.X - 1) + 1) (b := 1) (by simp) j)
    obtain ⟨m, le⟩ := hC g hg P
    have e := congrArg (Polynomial.aeval ((p : ℂ_[p])⁻¹ • (w - 1) + 1)) hP
    rw [map_mul] at e
    generalize Polynomial.aeval ((p : ℂ_[p])⁻¹ • (w - 1) + 1) P = y at e m le
    have : w ^ p ^ j * g = g + (p : ℂ_[p]) ^ j • (y * g) := funext fun x => by
      have : w x ^ p ^ j - 1 = p ^ j * y x := by simpa [p0] using congrFun e x
      simp; linear_combination g x * this
    rw [this, RF.add (to' h hg) (by exact mul_mem (hol_le_ratOn (ReciprocityFractions.cmem ((p : ℂ_[p]) ^ j))) m), RF.smul (to' h m), dist_eq_norm,
      add_sub_cancel_left, norm_smul]
    grw [le, ← mul_assoc, hj]⟩
  have t0 (a) (ha : Ψ a ≠ 0) : (w ^ p ^ j) (v a) ≠ 0 :=
    pow_ne_zero _ fun z => by simpa [z] using (h1 a ha).trans ReciprocityFractions.p_lt
  have ti := inv_mem_ratOn A.1 (Set.forall_mem_image.2 t0)
  have B : (w ^ p ^ j)⁻¹ ∈ nearOne h c0.le c1 := ⟨ti, fun g hg => by
    have := A.2 _ (mul_mem ti hg)
    rwa [← norm_near c1 this, inv_cancel (to' h hg) A.1 t0, dist_comm] at this⟩
  refine ⟨j, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [zpow_mul, ← Nat.cast_pow, zpow_natCast]
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  exacts [by simpa using pow_mem A n, by simpa using pow_mem B n]

theorem tendsto_dfrac (h : D.IsRationalFractionData f v Ψ g) (P) {u : κ → X → ℂ_[p]} (hu : ∀ j, u j ∈ D.hol)
    (h1 : ∀ j a, Ψ a ≠ 0 → ‖u j (v a) - 1‖ < ‖(p : ℂ_[p])‖) {n : S → κ → ℤ}
    (hn : ∀ j, Tendsto (fun s => (n s j : ℂ_[p])) l (𝓝 0)) :
    Tendsto (fun s => D.dfrac f v Ψ ((∏ j, u j ^ n s j) * g) P) l (𝓝 (D.dfrac f v Ψ g P)) := by
  have dvd (j) (k : ℕ) : ∀ᶠ s in l, (p : ℤ) ^ k ∣ n s j := by
    filter_upwards [Metric.tendsto_nhds.1 (hn j) _ (zpow_pos (Nat.cast_pos.2 hp.1.pos) (-k))] with s hs
    rw [← Padic.norm_int_le_pow_iff_dvd, ← norm_algebraMap' ℂ_[p], map_intCast, ← dist_zero_right]; exact hs.le
  induction P using MvPolynomial.induction_on' with
  | add _ _ a b => simpa only [map_add] using a.add b
  | monomial m c =>
    simp only [dfrac_monomial]
    refine .const_smul (Metric.tendsto_nhds.2 fun ε hε => ?_) _
    obtain ⟨δ, δ0, δ1⟩ := exists_pos_mul_lt hε ‖D.rationalFractionSymbol (fun i => f i ^ (m i + 1)) v Ψ g‖
    obtain ⟨c, c0, c1⟩ := exists_between (lt_min one_pos δ0)
    rw [lt_min_iff] at c1
    choose N H using fun j => ppow_near (isRationalFractionData_pow h m) (hu j) (h1 j) c0 c1.1
    filter_upwards [eventually_all.2 fun j => dvd j (N j)] with s hs
    refine ((prod_mem (t := .univ) fun j _ => H j _ (hs j)).2 g h.rat).trans_lt (lt_of_le_of_lt ?_ δ1)
    rw [_root_.mul_comm]; exact mul_le_mul_of_nonneg_left c1.2.le (norm_nonneg _)

theorem tendsto_pol {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} (F : Model 𝔈 K) (s : Bool)
    {Φ : GL (Fin N) K → ℂ_[p]} (hΦ : IsCc Φ) (a : Kˣ) (near : ∀ g, Φ g ≠ 0 → ‖(g.det / a).val - 1‖ < ‖(p : ℂ_[p])‖)
    {n : S → Emb p K → ℤ} (hs : ∀ᶠ x in l, ∀ i, n x (F.emb (s, i)) = 0)
    (hn : ∀ σ, Tendsto (fun x => (n x σ : ℂ_[p])) l (𝓝 0)) (f k) :
    Tendsto (fun x => (∏ σ, embIn ℂ_[p] σ a ^ n x σ) • F.pol s Φ f (k + n x)) l (𝓝 (F.pol s Φ f k)) := by
  let u (i) := (embIn ℂ_[p] (F.emb (!s, i)) a)⁻¹ • fun x => (F.coord (N := N) s (F.emb (!s, i)) x).det
  have hu (i) : u i ∈ (𝔈.disc (F.Idx N)).hol := Div.smul_hol _ (by
    let A : Matrix (Fin N) (Fin N) (𝔈.disc (F.Idx N)).hol := .of fun r c => ⟨_, F.coord_mem s (F.emb (!s, i)) r c⟩
    convert A.det.2 using 1
    exact funext fun x => (((Pi.evalRingHom (fun _ => ℂ_[p]) x).comp (𝔈.disc (F.Idx N)).hol.subtype).map_det A).symm)
  have h1 (i y) (hy : ext0 Φ y ≠ 0) : ‖u i (F.pt s y) - 1‖ < ‖(p : ℂ_[p])‖ := by
    obtain ⟨g, rfl⟩ := not_imp_comm.1 (extendByZeroFromUnits_of_not_isUnit Φ) hy
    rw [extendByZeroFromUnits_val] at hy
    refine lt_of_eq_of_lt (.trans (congrArg norm ?_) (norm_emb (cEmb (F.emb (!s, i))) _)) (near g hy)
    simp only [u, Pi.smul_apply, smul_eq_mul]
    rw [F.coord_pt, if_neg (by simp), det_at, map_sub, map_one, Units.val_div_eq_div_val, map_div₀, div_eq_inv_mul]; rfl
  refine (tendsto_dfrac (Model.ok_ext0_num hΦ f k) (F.weightDetPolynomial s f k) hu h1 (n := fun x i => -n x (F.emb (!s, i)))
    fun i => by simpa using (hn _).neg).congr' (hs.mono fun x hx => ?_)
  have ok : F.Ok s _ _ := Model.ok_ext0_num hΦ f (k + n x)
  beta_reduce
  rw [Model.pol, Model.cls, ← LinearMap.smul_apply, ← ok.smul_right,
    show F.weightDetPolynomial s f (k + n x) = F.weightDetPolynomial s f k by simp only [Model.weightDetPolynomial, Pi.add_apply, hx, add_zero]]
  refine LinearMap.congr_fun (IsRationalFractionData.congr_right (by exact ratOk_hol_mul ok (ReciprocityFractions.cmem (∏ σ, embIn ℂ_[p] σ a ^ n x σ)))
    (prod_mem (t := .univ) fun i _ => hu i) (fun y hy => ?_) fun y hy => ?_) _
  · rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.2 fun i _ z => by simpa [z] using (h1 i y hy).trans ReciprocityFractions.p_lt
  · rw [Finset.prod_apply, Finset.prod_ne_zero_iff] at hy
    simp only [F.prod_sides s, hx, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, Pi.add_apply, Finset.prod_apply, smul_eq_mul,
      Model.num, ← Finset.prod_mul_distrib, u]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [neg_add, zpow_add₀ (right_ne_zero_of_mul (hy i hi)), mul_zpow, inv_zpow', neg_neg, zpow_zero]; ring

end ArtinSoluble.L.Loc.LocalModelProperties
