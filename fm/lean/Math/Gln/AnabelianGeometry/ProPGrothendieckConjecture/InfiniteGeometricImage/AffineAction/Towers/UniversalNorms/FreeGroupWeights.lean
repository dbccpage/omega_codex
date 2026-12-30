import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.UniversalNorms.EigenvaluePolynomial
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.UniversalNorms.ExponentialEigenvalues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.UniversalNorms.IndexGrowth

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Filter Topology Polynomial NormedSpace ProPGrothendieck.IR ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical
theorem w2_of : W2 := by
  intro p hp F _ _ _ s S h2 hF ⟨h, a, fs⟩ pp hS H l m hl hm
  have fr : HyperbolicCurves.njF p fun i => (a i).1 := fun P _ _ g α => by
    obtain ⟨t, ⟨t1, t2⟩, t3⟩ := fs P g α
    refine ⟨t.comp ((MonoidHom.id F).codRestrict ⊤ fun _ => trivial), ⟨t1.comp_continuous (continuous_id.subtype_mk _), funext t2⟩, fun u o => ?_⟩
    rw [← t3 (u.comp (Subgroup.subtype _)) ⟨o.1.comp_continuous continuous_subtype_val, congrFun o.2⟩]; rfl
  generalize (fun i => (a i).1) = x at fr
  have ad {A : Type} [AddGroup A] [TopologicalSpace A] {l : F → A} (o : IsZeroExtendedHom ⊤ l) y z := o.2.2 y trivial z trivial
  by_cases ss : ∀ i j : Fin h, i = j
  · have k y z (o : ∀ i, l (x i) * m z = l z * m (x i)) : l y * m z = l z * m y := sub_eq_zero.1 (additive_eq_zero_of_generators hF fr (φ := fun y => l y * m z - l z * m y) ((hl.1.mul continuous_const).sub (continuous_const.mul hm.1))
      (fun u v => by rw [ad hl, ad hm]; ring) (fun i => sub_eq_zero.2 (o i)) y)
    exact fun y z => k y z fun i => (k z (x i) fun j => by rw [ss i j]).symm
  exfalso
  push Not at ss
  obtain ⟨i, j, ij⟩ := ss
  have fin : Finite {f : F → ZMod p // IsZeroExtendedHom ⊤ f} := .of_injective (fun f => f.1 ∘ x) fun f g e => Subtype.ext (funext fun y => sub_eq_zero.1 (additive_eq_zero_of_generators hF fr (f.2.1.sub g.2.1)
    (fun u v => by simp only [Pi.sub_apply, ad f.2, ad g.2]; ring) (fun i => sub_eq_zero.2 (congrFun e i)) y))
  obtain ⟨d, hd⟩ : ∃ d, d = S.length := ⟨_, rfl⟩
  have crU := divisibilityLevel_characteristic_open hF (U := (⊤ : Subgroup F)) ⟨isOpen_univ, fun _ _ _ _ => trivial⟩ (d + 1)
  obtain ⟨c, dp⟩ := dp_of p F _ hF fin crU
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt)
  have p0 : 0 < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.1.pos)
  have P0 : 0 < (S.map (‖·‖)).prod := List.prod_pos fun b o => by
    obtain ⟨μ, hμ, rfl⟩ := List.mem_map.1 o
    exact norm_pos_iff.2 fun z => hS (z ▸ hμ)
  have hB : ∀ μ ∈ S, ‖μ‖ ≤ (S.map (‖·‖)).sum + 1 := fun μ hμ => (List.single_le_sum (fun b o => by
    obtain ⟨ν, -, rfl⟩ := List.mem_map.1 o
    exact norm_nonneg ν) _ (List.mem_map.2 ⟨μ, hμ, rfl⟩)).trans (le_add_of_nonneg_right zero_le_one)
  have B0 : 0 < (S.map (‖·‖)).sum + 1 := add_pos_of_nonneg_of_pos (List.sum_nonneg fun b o => by
    obtain ⟨ν, -, rfl⟩ := List.mem_map.1 o
    exact norm_nonneg ν) one_pos
  generalize (S.map (‖·‖)).sum + 1 = B at hB B0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min (mul_pos (pow_pos p0 (c * d)) P0) (div_pos p0 B0)) p1
  have cr := divisibilityLevel_characteristic_open hF crU n
  obtain ⟨u1, u2⟩ := dp s pp n (divisibilityLevel p (divisibilityLevel p ⊤ (d + 1)) n) fun y => Iff.rfl
  have nc : ‖(p : ℂ_[p]) ^ (n + c)‖ = (p : ℝ)⁻¹ ^ (n + c) := by rw [norm_pow, norm_prime_padicComplex₁₁]
  have sm : ∀ μ ∈ S, ‖(p : ℂ_[p]) ^ (n + c) * μ‖ ≤ (p : ℝ)⁻¹ := fun μ hμ => by
    rw [norm_mul, nc]
    calc (p : ℝ)⁻¹ ^ (n + c) * ‖μ‖ ≤ (p : ℝ)⁻¹ ^ n * B := mul_le_mul (pow_le_pow_of_le_one p0.le p1.le (Nat.le_add_right n c)) (hB μ hμ) (norm_nonneg _) (pow_pos p0 n).le
      _ ≤ (p : ℝ)⁻¹ / B * B := mul_le_mul_of_nonneg_right (hn.le.trans (min_le_right _ _)) B0.le
      _ = (p : ℝ)⁻¹ := div_mul_cancel₀ _ B0.ne'
  have := w2_key hF fr cr pp.1 u1 (P := ((S.map fun μ => exp ((p : ℂ_[p]) ^ (n + c) * μ)).map fun a => X - C a).prod) (norm_coeff_prod_X_sub_C_le_one _ fun b o => by
      obtain ⟨μ, hμ, rfl⟩ := List.mem_map.1 o
      have := IsUltrametricDist.norm_add_le_max (exp ((p : ℂ_[p]) ^ (n + c) * μ) - 1) 1
      rw [sub_add_cancel, exp_norm ex_holds₂ h2 (by simp) (sm μ hμ)] at this
      exact this.trans (max_le ((sm μ hμ).trans p1.le) (by simp))) fun l β o l0 e => by
    have w N : l ∘ ⇑(s ^ N) = β ^ N • l := N.rec (by simp) fun N i => by rw [pow_succ, pow_succ, mul_smul, ← e]; exact congrArg (· ∘ s) i
    obtain ⟨μ, hμ, q⟩ := w2_wt h2 l0 e (norm_eigenvalue_sub_one_le_inv o l0 (w _) u2) (H _ cr l o)
    rw [q]; exact eval_prod_X_sub_C_eq_zero_of_mem (List.mem_map.2 ⟨μ, hμ, rfl⟩)
  obtain ⟨e, he⟩ := pow_dvd_index_divisibilityLevel hF fr ij (d + 1) n (d + 1) (Nat.lt_pow_self hp.1.one_lt).le crU
  rw [w2_ev h2 S _ sm, nc, ← hd, he, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_prime_padicComplex₁₁] at this
  have k : (p : ℝ)⁻¹ ^ (n * d) * ((p : ℝ)⁻¹ ^ (c * d) * (S.map (‖·‖)).prod) ≤ (p : ℝ)⁻¹ ^ (n * d) * (p : ℝ)⁻¹ ^ n :=
    calc _ = ((p : ℝ)⁻¹ ^ (n + c)) ^ d * (S.map (‖·‖)).prod := by ring
      _ ≤ (p : ℝ)⁻¹ ^ (n * (d + 1)) * ‖(e : ℂ_[p])‖ := this
      _ ≤ (p : ℝ)⁻¹ ^ (n * (d + 1)) * 1 := mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one _ _) (pow_pos p0 _).le
      _ = _ := by ring
  exact ((hn.trans_le (min_le_left _ _)).trans_le (le_of_mul_le_mul_left k (pow_pos p0 _))).false
end ProPGrothendieck.SO.A.B
