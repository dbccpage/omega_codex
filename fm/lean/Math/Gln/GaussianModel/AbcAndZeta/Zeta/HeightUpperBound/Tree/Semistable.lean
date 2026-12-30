import Gln.GaussianModel.AbcAndZeta.Zeta.HeightUpperBound.UniformPoints
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.HarderNarasimhan.Defs
later_mathlib

open Function Discrete CatZeroCone EuclideanCone ModP ParabolicBundle LimitBundleFiltration
open scoped NNReal RealInnerProductSpace

namespace ModP

open CenteredFamily

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X] [EntropyCone X] {G : Type}
  [Fintype G] [AddCommGroup G]

local notation "F" => info X

theorem info_add_coneAdd {V E : SampleSpace → G} {g : G → G} {A R : CenteredFamily X G}
    (h : Uniform (pair V E))
    (linear : A ≤ A) (le : LeAlong g (1 ∔ A) R) :
      F (V + g ∘ E) ∔ (A V ∔ R E) = F V ∔ (A V ∔ R E) := by
  have regroup {V} (h : Uniform (pair V E)) : F V ∔ (A V ∔ R E) = (1 ∔ A) V ∔ R E := by
    simpa [h.fst] using coneAdd_coneAdd 1 A h.fst h.independent (.zero E) (R.dependsOnVar h.snd)
  calc _ = F (V + g ∘ E) ∔ (A (V + g ∘ E) ∔ R E) := by
        rw [(LeAlong.of_le_left (linear.coneAdd_left 1) le).eq h]
    _ = _ := by rw [regroup (h.shear g), le.eq h, regroup h]

theorem exists_leAlong_two_nsmul {r : ℕ} (χ : G →+ G) (nilpotent : 2 ^ r • χ = 0) :
    ∃ A : CenteredFamily X G, A ≤ A ∧ LeAlong (2 • ·) (infoComp X χ ∔ (infoComp X χ ∔ A)) A := by
  induction r generalizing χ with
  | zero =>
    have trivial : infoComp X χ = 0 :=
      ext fun E hE => by simp_all [infoComp_apply, comp_def, info_const]
    exact ⟨0, .zero_left, by simpa [trivial] using .zero_left⟩
  | succ r ih =>
    let y := infoComp X (2 • χ :)
    obtain ⟨A, linear, le : LeAlong (2 • ·) (y ∔ (y ∔ A)) A⟩ :=
      ih (2 • χ) (by rwa [smul_smul, ← pow_succ])
    have absorbs (χ' : G →+ G) {f} (eq : χ' ∘ f = (2 • χ :)) : LeAlong f (infoComp X χ') y :=
      ((HeightUpperBound.HasSmallCarry.addMonoidHom χ').leAlong_infoComp_of_factorsThrough
        (eq ▸ .rfl)).mono (mul_zero 2).le
    have rung : y ≤ y := absorbs _ rfl
    have double : LeAlong (2 • ·) (infoComp X χ) y := absorbs χ (funext (map_nsmul χ 2))
    exact ⟨y ∔ (y ∔ A), rung.leAlong_coneAdd (rung.leAlong_coneAdd linear),
      double.leAlong_coneAdd (double.leAlong_coneAdd le)⟩

theorem harderNarasimhanFiltration₂_fourForms_eq_const_of_nilpotent {K : Type} [Field K] [Infinite K]
    {M : RankModule K} [WeightCone K M X] {r : ℕ} (nilpotent : 2 ^ r • AddMonoidHom.id G = 0)
    {U V : SampleSpace → G} (h : Uniform (pair U V)) (ν : Fin 4 ↪ OnePoint K) (a : ℝ≥0) :
    harderNarasimhanFiltration₂ ν (fun v => a • F (![V + U, U + 2 • V, U, V] v)) =
      const ((2 * a) • F (pair U V)) := by
  obtain ⟨A, linear, le⟩ := exists_leAlong_two_nsmul (X := X) (.id G) nilpotent
  have once : 1 ∔ A ≤ 1 ∔ A := one_le_one.leAlong_coneAdd linear
  let n := (1 ∔ A) U ∔ A V
  have first : F (V + U) ∔ n = F V ∔ n := by
    simpa only [n, coneAdd_comm (A V)] using! info_add_coneAdd h.swap linear once
  have second : F (U + 2 • V) ∔ n = F U ∔ n := info_add_coneAdd h once le
  set form := ![V + U, U + 2 • V, U, V]
  let p := ![0, a, a, 0]
  let q := ![a, 0, 0, a]
  have absorbed (v) : a • F (form v) ∔ a • n = p v • F U ∔ q v • F V ∔ a • n := by
    fin_cases v <;>
      simp [form, p, q, ← smul_coneAdd, first, second, EuclideanCone.zero_smul, -nsmul_eq_mul]
  let m := (2 * a) • F (pair U V)
  have total : (∑ v, p v) • F U ∔ (∑ v, q v) • F V = m := by
    simp [m, p, q, Fin.sum_univ_four, two_mul, info_pair h.independent, smul_coneAdd]
  have constant : harderNarasimhanFiltration₂ ν (fun v => p v • F U ∔ q v • F V) = const m := by
    rw [harderNarasimhanFiltration₂_smul_coneAdd_smul, total]
  have linear (s t : ℝ≥0) : ⟪s • F U ∔ t • F V, n⟫ = s * ⟪1, 1 ∔ A⟫ + t * ⟪1, A⟫ := by
    simp [n, ← CenteredFamily.one_apply h.fst, ← CenteredFamily.one_apply h.snd,
      ← nnreal_smul_apply,
      ← prod_pair h, EuclideanCone.inner_smul_left, -CenteredFamily.add_apply]
  have tight : ⟪harderNarasimhanFiltration₂ ν fun v => p v • F U ∔ q v • F V, const n⟫ =
      ∑ v, ⟪p v • F U ∔ q v • F V, n⟫ := by
    simp [constant, ← total, inner_const_const, linear, Finset.sum_add_distrib, Finset.sum_mul]
  have added : harderNarasimhanFiltration₂ ν (fun v => a • F (form v) ∔ a • n) =
      const (m ∔ (∑ _ : Fin 4, a) • n) := by
    rw [funext absorbed, harderNarasimhanFiltration₂_coneAdd_smul_of_inner_le ν tight.le, constant,
      const_coneAdd m, const_smul n]
  have uniform : ∀ v, Uniform (form v)
    | 0 => h.swap.add
    | 1 => (h.shear ((2 : ℕ) • ·)).fst
    | 2 => h.fst
    | 3 => h.snd
  have half (v) : ⟪F (form v), F (pair U V)⟫ = ‖F (pair U V)‖ ^ 2 / 2 := by
    have known : (form v).FactorsThrough (pair U V) :=
      fun _ _ => by fin_cases v <;> simp +contextual [form]
    rw [inner_comm, h.inner_info known, (uniform v).norm_info_sq, h.norm_info_sq]
    simp [Real.log_mul]
  refine harderNarasimhanFiltration₂_eq_const_of_coneAdd_smul ν added (le_of_eq ?_)
  simp [inner_smul_smul, half, EuclideanCone.norm_smul]
  ring

end ModP
