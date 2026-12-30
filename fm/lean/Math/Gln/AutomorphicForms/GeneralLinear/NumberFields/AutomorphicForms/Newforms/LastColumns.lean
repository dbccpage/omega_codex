import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.FrickeSteps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.IndependentRows

open NumberField Filter Complex RamanujanSelberg Matrix IsUltrametricDist
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Newforms.Chain
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂ Rows
open GeneralLinearForms.LocalLevelBound (Row)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Proofs₂.HermiteNormalFormExistence (Res)

theorem coef {H ι : Type} [Monoid H] (s : Finset ι) (χ : ι → H →* ℂ) (a : ι → ℂ) (c : ℂ) (h : ∀ g, ∑ i ∈ s, a i * χ i g = c) :
    ∑ i ∈ s.filter (χ · = 1), a i = c := by
  have := linearIndependent_iff.1 (linearIndependent_monoidHom H ℂ) (∑ i ∈ s, Finsupp.single (χ i) (a i) - Finsupp.single 1 c) (by
    funext g; simp [h])
  have := DFunLike.congr_fun this 1
  simpa [Finsupp.single_apply, sub_eq_zero, Finset.sum_filter, Finsupp.finsetSum_apply] using this

variable {k : Type} [Field k] [NumberField k] {m n : ℕ} {v : Pl k}

instance : IsUltrametricDist (kv v) := .isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => (((adelic_analysis_basis_statement k).nrm v x).2.2 y).2

theorem mem_integralGL_iff₆ {x : GL (Fin n) (kv v)} : x ∈ KO v n ↔ (∀ a b, ‖x.val a b‖ ≤ 1) ∧ ‖x.val.det‖ = 1 :=
  LocalGaussSumMatrix.mem_maximalCompact_iff_isIntegralUnimodular (adelic_analysis_basis_statement k) (adelicAnalysis_aux_three_holds k n) v x

def pm (π : Equiv.Perm (Fin n)) : GL (Fin n) (kv v) := ⟨(1 : Matrix _ _ _).submatrix π (Equiv.refl _), (1 : Matrix _ _ _).submatrix (Equiv.refl _) π,
  by rw [submatrix_mul_equiv]; simp, by rw [submatrix_mul_equiv]; simp⟩
theorem permMatrix_val₃ (π : Equiv.Perm (Fin n)) (a b) : (pm (v := v) π).val a b = if π a = b then 1 else 0 := rfl
theorem permMatrix_mem_integralGL₃ (π : Equiv.Perm (Fin n)) : pm π ∈ KO v n := ((adelicAnalysis_aux_three_holds k n).ko v _).2 fun a b => by
  simp only [pm, submatrix_apply, one_apply]; constructor <;> split_ifs <;> simp
theorem permMatrix_inv_mul_val (π : Equiv.Perm (Fin n)) (x : GL (Fin n) (kv v)) (a b) : ((pm π)⁻¹ * x).val (π a) b = x.val a b := by
  show ((1 : Matrix _ _ _).submatrix (Equiv.refl _) π * x.val : Matrix _ _ _) _ _ = _
  simp [mul_apply, one_apply]
theorem mul_permMatrix_val (π : Equiv.Perm (Fin n)) (x : GL (Fin n) (kv v)) (a b) : (x * pm π).val a (π b) = x.val a b := by
  simp [mul_apply, permMatrix_val₃]

theorem det_upperUnitriangular₃ (A : Fin n → Fin n → kv v) : (of fun a b => if a < b then A a b else if a = b then 1 else 0).det = 1 := by
  rw [det_of_isUpperTriangular fun a b (l : b < a) => by simp [l.ne', l.not_gt]]; simp
def un (A : Fin n → Fin n → kv v) : GL (Fin n) (kv v) := GeneralLinearGroup.mkOfDetNeZero _ ((det_upperUnitriangular₃ A).trans_ne one_ne_zero)
theorem unitriangular_val₂ (A : Fin n → Fin n → kv v) (a b) : (un A).val a b = if a < b then A a b else if a = b then 1 else 0 := rfl
theorem unipotent_unitriangular (A : Fin n → Fin n → kv v) : Uni (un A) := fun a b l => by rw [unitriangular_val₂, ite_eq_right l.not_gt]
theorem unitriangular_mem_integralGL {A : Fin n → Fin n → kv v} (h : ∀ a b, ‖A a b‖ ≤ 1) : un A ∈ KO v n :=
  mem_integralGL_iff₆.2 ⟨fun a b => by rw [unitriangular_val₂]; split_ifs <;> simp [h], (congrArg _ (det_upperUnitriangular₃ A)).trans norm_one⟩

def LastColumnsCongruent (t : kv v) (x y : GL (Fin (m + 1)) (kv v)) : Prop := ∀ i, ‖x.val i (Fin.last m) - y.val i (Fin.last m)‖ ≤ ‖t‖
def IsLastColumnTransversal (t : kv v) (B : Finset (KO v (m + 1))) : Prop := ∀ κ : KO v (m + 1), ∃! b, b ∈ B ∧ LastColumnsCongruent t κ.1 b.1
def Good (t : kv v) (s : Fin (m + 1)) (x : GL (Fin (m + 1)) (kv v)) : Prop := ∀ j, s ≤ j → ‖x.val j (Fin.last m) - if j = s then 1 else 0‖ ≤ ‖t‖

theorem LastColumnsCongruent.mul {t : kv v} {g x y : GL (Fin (m + 1)) (kv v)} (hg : g ∈ KO v (m + 1)) (h : LastColumnsCongruent t x y) : LastColumnsCongruent t (g * x) (g * y) := fun i => by
  simp only [Units.val_mul, mul_apply, ← Finset.sum_sub_distrib, ← mul_sub]
  refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((mem_integralGL_iff₆.1 hg).1 _ _)).trans (h j)

theorem IsLastColumnTransversal.mul {t : kv v} {B : Finset (KO v (m + 1))} (h : IsLastColumnTransversal t B) (g : KO v (m + 1)) : IsLastColumnTransversal t (B.map (Equiv.mulLeft g).toEmbedding) := fun κ => by
  obtain ⟨b, ⟨hb, c⟩, u⟩ := h (g⁻¹ * κ)
  refine ⟨g * b, ⟨Finset.mem_map_of_mem _ hb, by simpa using c.mul g.2⟩, fun b' ⟨hb', c'⟩ => ?_⟩
  obtain ⟨b'', h'', rfl⟩ := Finset.mem_map.1 hb'
  rw [u b'' ⟨h'', by simpa using c'.mul (inv_mem g.2)⟩]; rfl

theorem col {π : Equiv.Perm (Fin (m + 1))} {s} (hπ : π s = Fin.last m) (c : Fin (m + 1) → kv v) (j) :
    (un (fun a _ => c a) * pm π).val j (Fin.last m) = if j < s then c j else if j = s then 1 else 0 := by rw [← hπ, mul_permMatrix_val, unitriangular_val₂]

theorem reps {ϖ : kv v} {e : ℕ} {Q : ℝ} {T : Finset (kv v)} (hT : Res ϖ e Q T) :
    ∃ B : Finset (KO v (m + 1)), IsLastColumnTransversal (ϖ ^ e) B ∧ ∀ s, ((B.filter fun b => Good (ϖ ^ e) s b.1).card : ℝ) = Q ^ s.val := by
  obtain ⟨c, i, u⟩ := hT
  simp only [ExistsUnique, ← norm_pow] at u
  choose! ρ h1 h2 using u
  have eq : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (‖x - y‖ ≤ ‖ϖ ^ e‖ ↔ ρ x = ρ y) := fun x y hx hy => by
    refine ⟨fun h => (h2 x hx _ ⟨(h1 y hy).1, ?_⟩).symm, fun h => ?_⟩
    · rw [← sub_add_sub_cancel x y]; exact (norm_add_le_max _ _).trans (max_le h (h1 y hy).2)
    · rw [← sub_sub_sub_cancel_right x y (ρ y)]; exact (ultrametric_norm_sub_le_max₁₄ _ _).trans (max_le (h ▸ (h1 x hx).2) (h1 y hy).2)
  let f : KO v (m + 1) → Fin (m + 1) → kv v := fun κ j => ρ (κ.1.val j (Fin.last m))
  have n1 : ∀ (κ : KO v (m + 1)) j, ‖κ.1.val j (Fin.last m)‖ ≤ 1 := fun κ j => (mem_integralGL_iff₆.1 κ.2).1 _ _
  have cg : ∀ κ κ' : KO v (m + 1), LastColumnsCongruent (ϖ ^ e) κ.1 κ'.1 ↔ f κ = f κ' := fun κ κ' =>
    (forall_congr' fun j => eq _ _ (n1 _ _) (n1 _ _)).trans funext_iff.symm
  obtain ⟨S, im, inj⟩ := Set.exists_image_eq_injOn_of_subset_range (f := f) subset_rfl
  have sj : ∀ κ, ∃ b ∈ S, f b = f κ := fun κ => (im.ge ⟨κ, rfl⟩ :)
  lift S to Finset (KO v (m + 1)) using Set.Finite.of_injOn (f := f) (t := ↑(Fintype.piFinset fun _ : Fin (m + 1) => T))
    (fun κ _ => Finset.mem_coe.2 <| Fintype.mem_piFinset.2 fun j => (h1 _ (n1 κ j)).1) inj (Finset.finite_toSet _)
  refine ⟨S, fun κ => ?_, fun s => ?_⟩
  · obtain ⟨b, hb, e⟩ := sj κ
    exact ⟨b, ⟨hb, (cg _ _).2 e.symm⟩, fun b' h => inj h.1 hb (((cg _ _).1 h.2).symm.trans e.symm)⟩
  have e1 : ∀ j, ‖(if j = s then 1 else 0 : kv v)‖ ≤ 1 := fun j => by split_ifs <;> simp
  have g : ∀ b : KO v (m + 1), Good (ϖ ^ e) s b.1 ↔ f b ∈ Fintype.piFinset fun j => if j < s then T else {ρ (if j = s then 1 else 0)} := fun b => by
    rw [Fintype.mem_piFinset]
    refine forall_congr' fun j => ?_
    rw [eq _ _ (n1 _ _) (e1 _)]
    by_cases l : j < s
    · simpa [l, l.not_ge] using (h1 _ (n1 b j)).1
    · simp [l, not_lt.1 l, f]
  rw [Finset.card_nbij f (t := Fintype.piFinset fun j => if j < s then T else {ρ (if j = s then 1 else 0)})
    (fun b h => (g b).1 (Finset.mem_filter.1 h).2) (inj.mono (Finset.filter_subset _ _)) fun x hx => ?_]
  · simp [apply_ite Finset.card, Finset.prod_ite, c, Finset.filter_gt_eq_Iio]
  have hx' := Fintype.mem_piFinset.1 hx
  have xT : ∀ j, x j ∈ T := fun j => by
    have := hx' j
    split_ifs at this <;> first | exact this | (rw [Finset.mem_singleton.1 this]; exact (h1 _ (by simp)).1)
  obtain ⟨b, hb, e⟩ := sj ⟨_, mul_mem (unitriangular_mem_integralGL fun a _ => i _ (xT a)) (permMatrix_mem_integralGL₃ (Equiv.swap s (Fin.last m)))⟩
  obtain rfl : f b = x := e.trans <| funext fun j => by
    simp only [f, col (Equiv.swap_apply_left ..)]
    by_cases l : j < s
    · rw [ite_eq_left l]; exact (h2 _ (i _ (xT j)) _ ⟨xT j, by simp⟩).symm
    · simpa [l, eq_comm] using hx' j
  exact ⟨b, Finset.mem_filter.2 ⟨hb, (g b).2 hx⟩, rfl⟩

end GeneralLinearForms.Newforms.Chain
