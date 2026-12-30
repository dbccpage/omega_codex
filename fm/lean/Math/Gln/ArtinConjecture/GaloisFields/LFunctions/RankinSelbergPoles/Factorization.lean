import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPoles.LocalFactor
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_claim
open ArtinGalois.Pair
variable {F : Type} [Field F] [NumberField F]

theorem shift (v : RamanujanSelberg.Pl F) (u w : ℂ) (x : ℝ) (m : ℕ) :
    u / ((m + 1 : ℂ) * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((m + 1 : ℂ) * (1 + (w + x)))) =
      ((RamanujanSelberg.q v ^ (-(x * ((m + 1 : ℕ) : ℝ))) : ℝ) : ℂ) * u / ((m + 1 : ℂ) * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((m + 1 : ℂ) * (1 + w))) := by
  have hq := ArtinGaloisProofs.e_adj.qpos v
  have hqc : ((RamanujanSelberg.q v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  have hm : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have key : ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((m + 1 : ℂ) * (1 + (w + x))) =
      ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((m + 1 : ℂ) * (1 + w)) * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((m + 1 : ℕ) : ℂ) * x) := by
    rw [← Complex.cpow_add _ _ hqc]; congr 1; push_cast; ring
  have key2 : ((RamanujanSelberg.q v ^ (-(x * ((m + 1 : ℕ) : ℝ))) : ℝ) : ℂ) = (((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((m + 1 : ℕ) : ℂ) * x))⁻¹ := by
    rw [Complex.ofReal_cpow hq.le, ← Complex.cpow_neg]; congr 1; push_cast; ring
  have h1 : ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((m + 1 : ℂ) * (1 + w)) ≠ 0 := fun h => hqc ((Complex.cpow_eq_zero_iff _ _).1 h).1
  have h2 : ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((m + 1 : ℕ) : ℂ) * x) ≠ 0 := fun h => hqc ((Complex.cpow_eq_zero_iff _ _).1 h).1
  rw [key, key2]
  field_simp

theorem term_split (B : Finset (RamanujanSelberg.Pl F)) {a b c0 d : Dat F} {S : RamanujanSelberg.RealIsobaricSum F}
    (hA : ∀ v ∉ B, ∀ m, 0 < m → a v m = c0 v m * d v m)
    (hS : ∀ v ∉ B, ∀ m, 0 < m → isobaricSumDatum S v m = star (c0 v m) * b v m) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) :
    term (cut B a) b z p = ∑ i, term (cut B d) (cuspFormDatum (S.f i)) (z + S.x i) p := by
  simp only [term_cut]
  by_cases h : p.1 ∈ B
  · simp [h]
  simp only [h, if_false]
  have ha := hA p.1 h (p.2 + 1) (Nat.succ_pos _)
  have hs := hS p.1 h (p.2 + 1) (Nat.succ_pos _)
  have hst : c0 p.1 (p.2 + 1) * star (b p.1 (p.2 + 1)) = star (isobaricSumDatum S p.1 (p.2 + 1)) := by
    rw [hs, star_mul', star_star]
  unfold term
  simp only [shift p.1 _ z (S.x _) p.2]
  rw [← Finset.sum_div]
  congr 1
  rw [ha, mul_comm (c0 _ _), mul_assoc, hst]
  simp only [isobaricSumDatum, star_sum, Finset.mul_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem factor (B : Finset (RamanujanSelberg.Pl F)) {a b c0 : Dat F} (π'' : RamanujanSelberg.Form F) (S : RamanujanSelberg.RealIsobaricSum F)
    (hA : ∀ v ∉ B, ∀ m, 0 < m → a v m = c0 v m * cuspFormDatum π'' v m)
    (hS : ∀ v ∉ B, ∀ m, 0 < m → isobaricSumDatum S v m = star (c0 v m) * b v m)
    (hd : Conv (cuspFormDatum π'')) (hg : ∀ i, Conv (cuspFormDatum (S.f i)))
    (H : Fin S.r → ℂ → ℂ) (hH : ∀ i z, 0 < z.re → H i z = exp (Z (cuspFormDatum π'') (cuspFormDatum (S.f i)) z)) :
    ∃ (P : ℂ → ℂ) (R : ℝ), Differentiable ℂ P ∧
      ∀ z : ℂ, R < z.re → exp (Z (cut B a) b z) = (∏ i, H i (z + S.x i)) * P z := by
  choose Rf hRf0 hRf using fun (i : Fin S.r) (v : RamanujanSelberg.Pl F) =>
    loc_series (sat π''.φ v) (sat (S.f i).φ v) (ArtinGaloisProofs.e_adj.one_lt_residueCard₁₈ v)
  set D : Fin S.r → RamanujanSelberg.Pl F → Multiset ℂ := fun i v => (sat π''.φ v ×ˢ sat (S.f i).φ v).map fun p => p.1 * star p.2
  set P : ℂ → ℂ := fun z => ∏ i, ∏ v ∈ B, loc (D i v) (RamanujanSelberg.q v) (z + S.x i)
  set R : ℝ := ∑ i, (|S.x i| + ∑ v ∈ B, Rf i v)
  refine ⟨P, R, ?_, fun z hz => ?_⟩
  · refine Differentiable.fun_finsetProd fun i _ => Differentiable.fun_finsetProd fun v _ => ?_
    exact (loc_diff (D i v) (ArtinGaloisProofs.e_adj.qpos v)).comp (differentiable_id.add (differentiable_const _))
  have hRi : ∀ i, |S.x i| + ∑ v ∈ B, Rf i v ≤ R := fun i =>
    Finset.single_le_sum (f := fun i => |S.x i| + ∑ v ∈ B, Rf i v)
      (fun j _ => add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun v _ => hRf0 j v)) (Finset.mem_univ i)
  have hRv : ∀ i, ∀ v ∈ B, Rf i v < (z + S.x i).re := by
    intro i v hv
    have h1 := hRi i
    have h2 : Rf i v ≤ ∑ v ∈ B, Rf i v := Finset.single_le_sum (fun w _ => hRf0 i w) hv
    have h3 := neg_abs_le (S.x i)
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hpos : ∀ i, 0 < (z + S.x i).re := by
    intro i
    have h1 := hRi i
    have h2 : 0 ≤ ∑ v ∈ B, Rf i v := Finset.sum_nonneg fun v _ => hRf0 i v
    have h3 := neg_abs_le (S.x i)
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hsum : HasSum (fun p => term (cut B a) b z p) (∑ i, Z (cut B (cuspFormDatum π'')) (cuspFormDatum (S.f i)) (z + S.x i)) := by
    have := hasSum_sum fun i (_ : i ∈ Finset.univ) =>
      (ArtinGaloisProofs.e_adj.summable_term (conv_cut B hd) (hg i) (hpos i)).hasSum
    convert this using 1
    all_goals first | rfl | (funext p; exact term_split B hA hS z p)
  have hZ : Z (cut B a) b z = ∑ i, Z (cut B (cuspFormDatum π'')) (cuspFormDatum (S.f i)) (z + S.x i) := hsum.tsum_eq
  rw [hZ, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  set w := z + S.x i
  have hl : ∀ v ∈ B, ∃ s, HasSum (fun m => term (cuspFormDatum π'') (cuspFormDatum (S.f i)) w (v, m)) s ∧ exp (-s) = loc (D i v) (RamanujanSelberg.q v) w :=
    fun v hv => hRf i v w (hRv i v hv)
  choose! s hs hse using hl
  have hoff := hasSum_off B (ArtinGaloisProofs.e_adj.summable_term hd (hg i) (hpos i)) s hs
  have hcut : Z (cut B (cuspFormDatum π'')) (cuspFormDatum (S.f i)) w = Z (cuspFormDatum π'') (cuspFormDatum (S.f i)) w - ∑ v ∈ B, s v := by
    exact (tsum_congr fun p => term_cut B _ _ w p).trans hoff.tsum_eq
  rw [hcut, sub_eq_add_neg, Complex.exp_add, ← hH i w (hpos i), ← Finset.sum_neg_distrib, Complex.exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun v hv => hse v hv

end ArtinGaloisProofs.e_claim
