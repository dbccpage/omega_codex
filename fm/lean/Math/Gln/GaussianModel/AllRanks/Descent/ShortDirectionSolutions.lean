import Gln.GaussianModel.AllRanks.Descent.ResidueClassSolutions
import Gln.GaussianModel.AllRanks.Descent.ResidueClassProgression
import Gln.GaussianModel.AllRanks.Descent.GaussianMarks
import Gln.GaussianModel.AllRanks.AmbientModel.MonomialModel
import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.ChangingMarks

namespace Grand.Descent
open GaussianFoundations Maass Maass.Legs RankTwoForms.Planes Finset Filter Polynomial
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ}

theorem count_le_rk [Q.Linear] (F : RankTwoForms.Planes.Frame W Q) (p : 0 < Q.scale) {Y : Marked ℚ L} (o : ∀ b, On F.sitesᶜ (Y b)) {θ : ℝ} (q : 0 < θ) :
    count W.rat.toMatrices Y (θ * Q.scale) Q.scale ≤ Q.scale * rk (Y.support.inf fun b => F.kernel Unit 1 b θ ⊔ Y b) := by
  have oper T : F.oper Unit Unit T = F.act (operMatrix Q Q T) := by
    have z (u) : (Finite.equivFin Unit u).1 = 0 := by simpa using (Finite.equivFin Unit u).2
    ext x u; simp [Acts.oper_eq_blocks, Acts.blocks, z]; rfl
  have one : W.rat.act (F.chart.kernel fun _ => 1) = 1 := by rw [← F.act_eq _ .one]; simpa using F.act_one
  let T : Polys W.rat.toMatrices :=
    { ι i := Fin (Q i), chart := F.chart, poly _ u := X ^ u.1, width := Q.scale, width_pos := p, tendsto := by simpa [Width.Ratio] using Q.ratio_scale
      degree_lt := by simp
      admissible := .of_zero_one (by simp [em'])
      inverse := ⟨fun i => .of fun u k => if u = k then 1 else 0, .of_zero_one (by simp [em']), .of_forall fun i k l => by
        rw [Fintype.card_fin] at l
        lift k to Fin (Q i) using l; simp [Fin.val_inj]⟩
      ne_zero h := by
        have : (1 : L.Map Unit Unit) = 0 := by rw [← one]; convert h
        simpa using congrArg (rk ·.range) this }
  have unit : T.unit = Q.scale⁻¹ := by
    have : T.whole = (1 : L.Map Unit Unit).range := by rw [← one, Polys.whole, Exact.op]; congr!
    rw [Polys.unit, T.K_zero, this]; simp [T]
  have := (ExactLines.out W.rat).rk_sols T (mul_pos q p) o
  rw [unit, eq_inv_mul_iff_mul_eq₀ p.ne'] at this
  refine this.ge.trans (mul_le_mul_of_nonneg_left (rk_mono (inf_le_of_right_le (inf_mono_fun fun b _ => sup_le_sup_right ?_ _))) p.le)
  have r : Q.Ratio (fun i => ⌊θ * Q.scale * τ.N i⌋₊) θ := by
    have := ((Width.N τ).ratio_len (mul_pos q p).le).div Q.ratio_scale p.ne'
    rw [mul_div_cancel_right₀ _ p.ne'] at this
    exact this.congr fun i => div_div_div_cancel_right₀ (by simpa using (τ.N_pos i).ne') ..
  have rem := IsMonic.pow (R := Adm) (.adm (b : Qbar)) r
  rw [F.kernel_eq (.adm _) q.le, Acts.multiples, F.polys_eq_top (by simp), top_inf_eq, ← F.rem_pow (.adm _) r, Acts.rem, oper]
  refine iSup₂_le fun m a => iSup_le fun d y h => ?_
  obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 h
  rw [Lin.Map.mem_preimage, Lin.Sub.mem_bot, ← F.act_eq _ a, ← Lin.Map.mul_apply, ← F.act_mul (rem.rem.entries Width.Linear.short) (.of_admissible _ a)]
  convert (show F.act (operMatrix Q Q fun _ _ => 0) x = 0 by rw [← oper]; simp) using 3
  ext i u v
  have := (modByMonic_eq_zero_iff_dvd (rem.monic i)).2 (by simpa [T, Polynomial.map_sum] using Polynomial.map_dvd (Rat.castHom Qbar) (d i v b) :
    _ ∣ ∑ u : Fin (Q i), (m i u v : Qbar) • (X ^ u.1 : Qbar[X]))
  rw [← modByMonicHom_apply, map_sum] at this
  simpa [Matrix.mul_apply, operMatrix, mul_comm] using congrArg (coeff · u) this

variable (W) in
theorem exists_rk_int {c : ℝ} (pc : 0 < c) (half : c ≤ 1 / 2) (C₁ : ℕ) : ∃ M : ℕ, ∀ᶠ q : ℕ in atTop, ∀ {ι : Type} (S : Finset ι) (s : ι → ℤ) (Y : ι → L.Sub Unit)
    {Q : Width τ} [Q.Linear] (F : RankTwoForms.Planes.Frame W Q), 0 < Q.scale → Set.InjOn s S → (∀ t ∈ S, |s t| ≤ C₁ * q) → (∀ t, Neutral (Y t) ∧ On F.sitesᶜ (Y t)) →
    (∀ p : ℕ, 0 < p → q ≤ M * p → ∀ t ∈ S, ∃ Z, ∀ u ∈ S, ↑p ∣ s u - s t → rk Z / 2 + c ≤ rk (Z ⊓ Y u)) →
      ∀ θ > (0 : ℝ), θ * (#S + q) ≤ 2 → c / 4 * (θ * #S) ≤ rk (S.inf fun t => F.kernel Unit 1 (s t) θ ⊔ Y t) := by
  refine (exists_count_int W.rat (half_pos pc) (C₁ + 1)).imp fun M h => h.mono fun q h ι S s Y Q _ F p inj small y tilt θ pθ l => ?_
  obtain ⟨Z₀, n, o, r⟩ := (Integers.ample (L := L) le_rfl).exists_rk F.finite.countable (t := 1 - c / 2) (by linarith) (by linarith)
  have ne {Z} : Z₀ ⊓ Z ≠ ⊤ := fun e => by rw [(inf_eq_top_iff.1 e).1] at r; simp at r; linarith
  let A := S.image s ∪ Ico (0 : ℤ) q
  let Y' : Marked ℚ L := ⟨fun b => if b ∈ A.image (↑) then Z₀ ⊓ {t ∈ S | s t = b}.inf Y else ⊤,
    (A.image Int.cast).finite_toSet.subset fun b h => by_contra fun n => h (ite_eq_right n), fun b => by
    split; exacts [Class.inf _ n (Class.finsetInf _ fun t _ => (y t).1), Class.top _]⟩
  have val {b} (i : b ∈ A) : Y' b = Z₀ ⊓ {t ∈ S | s t = b}.inf Y := by simp [Y', i]
  have mem {t} (i : t ∈ S) : s t ∈ A := mem_union_left _ (mem_image_of_mem _ i)
  have val' {t} (i : t ∈ S) : Y' (s t) = Z₀ ⊓ Y t := by
    rw [val (mem i), show {u ∈ S | s u = s t} = {t} from eq_singleton_iff_unique_mem.2 ⟨by simpa, fun u j => inj (mem_filter.1 j).1 i (mem_filter.1 j).2⟩, inf_singleton]
  have supp : Y'.support = A.image (↑) := by
    ext b; rw [Marked.mem_support]
    exact ⟨fun h => by_contra fun n => h (ite_eq_right n), fun i => (ite_eq_left i).trans_ne ne⟩
  have cut Z B (h : rk Z / 2 + c ≤ rk (Z ⊓ B)) : rk Z / 2 + c / 2 ≤ rk (Z ⊓ (Z₀ ⊓ B)) := by
    rw [inf_left_comm]; linarith [rk_sup_add_inf Z₀ (Z ⊓ B), rk_le_one (Z₀ ⊔ Z ⊓ B)]
  have other {b} (i : b ∈ A) (n : ∀ t ∈ S, s t ≠ b) : Y' b = Z₀ ⊓ ⊤ := by rw [val i, filter_false_of_mem n, inf_empty]
  have main := h A Y' subset_union_right (forall_mem_union.2 ⟨forall_mem_image.2 fun t i => (small t i).trans (by gcongr; simp), fun a i => by
    rw [mem_Ico] at i; rw [abs_of_nonneg i.1]; push_cast; nlinarith [i.2]⟩) supp (fun p z l a => by
    by_cases e : ∃ t ∈ S, ↑p ∣ s t - a
    · obtain ⟨t, i, d⟩ := e
      refine (tilt p z l t i).imp fun Z z b j e => ?_
      by_cases! k : ∃ u ∈ S, s u = b
      · obtain ⟨u, k, rfl⟩ := k
        exact val' k ▸ cut _ _ (z u k (by simpa using dvd_sub e d))
      exact other j k ▸ cut _ _ ((z t i (by simp)).trans (by gcongr; simp))
    exact ⟨⊤, fun b j d => other j (fun t i k => e ⟨t, i, k ▸ d⟩) ▸ cut _ _ (by simp; linarith)⟩) _ (mul_pos pθ p)
  have hi : (#A : ℝ) ≤ #S + q := by exact_mod_cast (card_union_le ..).trans (add_le_add card_image_le (by simp))
  have lo : (#S : ℝ) ≤ #A := by exact_mod_cast card_le_card_of_injOn s (fun _ => mem) inj
  have := (main.trans (Box.count_mono (ExactLines.out W.rat) (mul_pos pθ p) (D' := Q.scale) (by nlinarith [mul_pos pθ p]))).trans
    (count_le_rk F p (fun b => by dsimp [Y']; split; exacts [Class.inf _ o (Class.finsetInf _ fun t _ => (y t).2), Class.top _]) pθ)
  refine le_of_mul_le_mul_left (le_trans ?_ (this.trans (mul_le_mul_of_nonneg_left (rk_mono (Finset.le_inf fun t i =>
    (inf_le (b := (s t : ℚ)) (supp ▸ mem_image_of_mem _ (mem i))).trans ?_)) p.le))) p
  · nlinarith [mul_pos pc (mul_pos pθ p)]
  rw [val' i, Rat.cast_intCast]; gcongr; simp

def cube (n X : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Ico 0 X

@[simp] theorem mem_cube {n X t} : t ∈ cube n X ↔ ∀ i, 0 ≤ t i ∧ t i < X := by simp [cube]
@[simp] theorem card_cube (n X) : #(cube n X) = X ^ n := by simp [cube]

variable (W) in
theorem exists_rk_cube (n : ℕ) [NeZero n] {c : ℝ} (pc : 0 < c) (C₁ : ℕ) : ∃ R : ℕ, ∀ᶠ X : ℕ in atTop, ∀ (α : (Fin n → ℤ) →+ ℤ) (Y : (Fin n → ℚ) → L.Sub Unit)
    {Q : Width τ} [Q.Linear] (F : RankTwoForms.Planes.Frame W Q), 0 < Q.scale → (∀ d : Fin n → ℤ, (∀ i, |d i| ≤ X) → |α d| ≤ C₁ * X ^ n ∧ (α d = 0 → d = 0)) →
    (∀ t, Neutral (Y t) ∧ On F.sitesᶜ (Y t)) → Tilts Y n R c →
      2 / 5 * c ≤ rk ((cube n X).inf fun t => F.kernel Unit 1 (α t) (1 / (5 / 8 * X ^ n)) ⊔ Y (t ·)) := by
  by_cases! half : 1 / 2 < c
  · refine ⟨0, .of_forall fun X α Y Q _ F _ _ _ t => ?_⟩
    obtain ⟨Z, z⟩ := t 0 0
    linarith [(z 0 (by simp)).trans (rk_mono inf_le_left), rk_le_one Z]
  obtain ⟨M, main⟩ := exists_rk_int W pc half (8 * C₁)
  obtain ⟨R, john⟩ := exists_length n (8 * C₁ * M)
  refine ⟨R, ?_⟩
  filter_upwards [((Nat.tendsto_div_const_atTop four_ne_zero).comp (tendsto_pow_atTop (NeZero.ne n))).eventually (main.and (eventually_gt_atTop 0)),
    eventually_gt_atTop 0] with X ⟨main, pq⟩ pX α Y Q _ F p short y tilt
  simp only [Function.comp] at main pq
  have short (d : Fin n → ℤ) (l : ∀ i, |d i| ≤ X) : |α d| ≤ (8 * C₁ : ℕ) * (X ^ n / 4 : ℕ) ∧ _ := (short d l).imp_left fun h => h.trans (by
    norm_cast; rw [mul_comm 8, mul_assoc]; gcongr; omega)
  have diff {t u} (i : t ∈ cube n X) (j : u ∈ cube n X) k : |(u - t) k| ≤ X := by
    have := mem_cube.1 i k; have := mem_cube.1 j k; rw [Pi.sub_apply, abs_le]; omega
  refine le_trans (le_of_eq ?_) (main (cube n X) α (fun t => Y (t ·)) F p (fun u j t i e => sub_eq_zero.1 ((short _ (diff i j)).2 (by simp [e])))
    (fun t i => (short t fun k => by have := mem_cube.1 i k; rw [abs_le]; omega).1) (fun _ => y _) (fun p z l t i => ?_) _ (by positivity) ?_)
  · rw [card_cube]; push_cast; field_simp; norm_num
  · obtain ⟨u, h⟩ := john X p α pX z fun d k => (short d k).imp_left fun h => h.trans (by norm_cast; rw [mul_assoc _ M]; gcongr)
    refine (tilt (t ·) u).imp fun Z z x j d => ?_
    obtain ⟨a, l, e⟩ := h _ (diff i j) (by simpa)
    have := z a l
    rw [e] at this; simpa [Pi.add_def] using this
  have : ((X ^ n / 4 : ℕ) : ℝ) ≤ (X ^ n : ℕ) / (4 : ℕ) := Nat.cast_div_le
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), card_cube]; push_cast at this ⊢; linarith

end Grand.Descent
