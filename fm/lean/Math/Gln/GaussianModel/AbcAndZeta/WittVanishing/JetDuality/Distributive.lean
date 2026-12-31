import Gln.ForMathlib.Probability.Shear
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.Vector
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Function Discrete ModP CatZeroCone EuclideanCone RealFiltration
open scoped RealInnerProductSpace NNReal

variable {p n : ℕ} [Fact p.Prime]

variable {K : Type} [Field K] {W : GaussianModel K} [W.IsModP p]

namespace ModP

theorem iInf_step_inf_iSup_step_le {B : Type} [Fintype B] [DecidableEq B] {Γ : B → Type}
    {E : ∀ β, SampleSpace → Γ β}
    (hE : Uniform (tuple E)) {x l t : B → W.M.Filtration}
    [∀ β, IsCentered (x β)] [∀ β, IsCentered (l β)] [∀ β, IsCentered (t β)]
    (hx : ∀ β, DependsOnVar (x β) (E β))
    (hl : ∀ β, DependsOnVar (l β) (E β)) (ht : ∀ β, DependsOnVar (t β) (E β))
    (central : ∀ β, ⟪t β, l β ∔ x β⟫ = ⟪t β, l β⟫ + ⟪t β, x β⟫) (a c d : B → ℝ) :
    (⨅ β, (x β).step (a β)) ⊓ ⨆ β, (l β).step (c β) ⊔ (t β).step (d β) ≤
      ⨆ β, (x β ∔ l β).step (a β + c β) ⊔ (t β).step (d β) := by
  let u (q : B × Fin 3) := ![l q.1, x q.1, t q.1] q.2
  let s (β) := l β ∔ x β ∔ t β
  have above (z) : ∑ q, ⟪u q, z⟫ ≤ ⟪coneSum .univ s, z⟫ := by
    grw [inner_comm, ← sum_inner_le_inner_coneSum, ← inner_add_inner_le, ← inner_add_inner_le]
    simp [u, Fintype.sum_prod_type, Fin.sum_univ_three, inner_comm z]
  have hs (β) : DependsOnVar (s β) (E β) := ((hl β).coneAdd (hx β)).coneAdd (ht β)
  have block (β) : ‖s β‖ ^ 2 = ∑ j, ∑ i, ⟪u (β, i), u (β, j)⟫ := by
    rw [norm_coneAdd_sq, norm_coneAdd_sq, inner_comm _ (t β), central]
    simp [u, Fin.sum_univ_three, inner_self, inner_comm _ (t β), inner_comm (x β) (l β)]
    ring
  have apart (β j β') (ne : β' ≠ β) : ∑ i, ⟪u (β', i), u (β, j)⟫ = 0 := by
    have zero {v w : B → W.M.Filtration} [∀ β, IsCentered (v β)] [∀ β, IsCentered (w β)]
        (hv : ∀ β, DependsOnVar (v β) (E β)) (hw) : ⟪v β', w β⟫ = 0 :=
      (hE.splitAt β).swap.independent.inner_eq_zero
        ((hv β').mono (factorsThrough_tuple (fun j : {j // j ≠ β} => E j) ⟨β', ne⟩)) hw
    fin_cases j <;> simp [u, Fin.sum_univ_three, zero, hl, hx, ht]
  have short := calc ‖coneSum .univ s‖ ^ 2
    _ = ∑ β, ‖s β‖ ^ 2 := by simp only [← inner_self, inner_coneSum_of_independent hE hs hs]
    _ = ∑ q, ∑ q', ⟪u q', u q⟫ := by
        simp only [block, Fintype.sum_prod_type, Fintype.sum_eq_single _ (apart _ _)]
  obtain ⟨K, flat, mem⟩ := exists_isFlat_of_norm_sq_le above short.le
  obtain ⟨D, distrib, -, steps⟩ := flat.exists_isDistributive
  cases isEmpty_or_nonempty B
  · simp
  set V := ⨅ β, (x β).step (a β)
  set T := ⨆ β, (x β ∔ l β).step (a β + c β) ⊔ (t β).step (d β)
  have hV : V ∈ D := D.infClosed.iInf_mem_of_nonempty fun β => steps _ (mem (β, 1)) _
  let 𝒥 := {J ∈ D | V ⊓ J ≤ T}
  have closed : SupClosed 𝒥 := fun J hJ J' hJ' =>
    ⟨D.sup_mem hJ.1 hJ'.1, (distrib V hV J hJ.1 J' hJ'.1).trans_le (sup_le hJ.2 hJ'.2)⟩
  have hl (β) : (l β).step (c β) ∈ 𝒥 := ⟨steps _ (mem (β, 0)) _,
    calc _ ≤ (x β).step (a β) ⊓ (l β).step (c β) := inf_le_inf_right _ (iInf_le _ β)
      _ ≤ (x β ∔ l β).step (a β + c β) := step_inf_step_le_step_coneAdd ..
      _ ≤ T := le_iSup_of_le β le_sup_left⟩
  have ht (β) : (t β).step (d β) ∈ 𝒥 :=
    ⟨steps _ (mem (β, 2)) _, inf_le_of_right_le (le_iSup_of_le β le_sup_right)⟩
  exact (closed.iSup_mem_of_nonempty fun β => closed (hl β) (ht β)).2

namespace SpectralMeasure

open DigitProfile CenteredFamily

variable (S : SpectralMeasure W p) (γ : Profile) {m : ℕ} (lt : m < n)
  {X V : SampleSpace → ZMod (p ^ n)} (hXV : Uniform (pair X V))
include lt hXV

local notation "ζ" j:max => S.filtration n (onLowDigits j γ)

theorem filtration_coneAdd_pow_mul : (ζ (m + 1)) X ∔ (ζ (m + 1)) (fun ω => X ω + p ^ m * V ω) =
    (ζ (m + 1)) X ∔ (ζ m) X ∔ (ζ 1) V := by
  let g := nsmulAddMonoidHom (α := ZMod (p ^ n)) (p ^ m)
  have head : (ζ (m + 1)).meetAlong 0 g = ζ m := eq_of_step fun θ pos => by
    have le : (ζ m).step θ ≤ (ζ (m + 1)).step θ :=
      step_le_step (S.filtration_mono fun i _ => onLowDigits_le_onLowDigits m.le_succ γ i) le_rfl
    rw [step_meetAlong, step_eq_bot (CenteredFamily.zero_le _) pos]
    simp only [S.step_filtration_onLowDigits γ pos] at le ⊢
    exact le_antisymm (inf_le_inf_right _ inf_le_left) (le_inf le inf_le_right)
  have tail : (ζ (m + 1)).restrict g = ζ 1 := S.restrict_pow lt γ
  have sum_eq : (ζ (m + 1)).prod 0 ∔ (ζ (m + 1)).comap _ (isBalanced_coprod g) =
      (ζ (m + 1) ∔ ζ m).prod (ζ 1) := by
    rw [prod_zero_add_comap, head, tail, coneAdd_comm]
  simpa [g, hXV, prod_pair, comp_def] using congr($sum_eq (pair X V))

theorem inner_coneAdd_pow_mul :
    let x := (ζ (m + 1)) X
    let l := (ζ (m + 1)) fun ω => X ω + p ^ m * V ω
    let t := x ∔ S.filtration n (onAllDigits γ) V
    ⟪t, l ∔ x⟫ = ⟪t, l⟫ + ⟪t, x⟫ := by
  intro x l t
  let c := ‖S.filtration 1 (onAllDigits γ)‖ ^ 2
  let u := S.filtration n (onAllDigits γ)
  have digits {a j} (le : j ≤ n) (eq : ∀ i < j, a i = γ) : ⟪S.filtration n a, ζ j⟫ = j * c :=
    S.inner_filtration_onLowDigits le eq
  have all : ⟪ζ (m + 1), ζ (m + 1)⟫ = (m + 1 : ℕ) * c := digits lt (by simp +contextual)
  have head : ⟪ζ (m + 1), ζ m⟫ = m * c := digits lt.le (by simp +contextual [le_of_lt])
  have tail : ⟪u, ζ 1⟫ = (1 : ℕ) * c := digits lt.pos (by simp)
  have line {Y} (hYV : Uniform (pair Y V)) :
      ⟪(ζ (m + 1)) Y ∔ u V, (ζ (m + 1)) Y⟫ = (m + 1 : ℕ) * c := by
    simpa [prod_pair hYV, inner_prod, all] using
      inner_apply ((ζ (m + 1)).prod u) ((ζ (m + 1)).prod 0) (pair Y V)
  have t_eq : l ∔ u V = t := S.filtration_add_mul_coneAdd γ hXV _
  have with_l : ⟪t, l⟫ = (m + 1 : ℕ) * c := t_eq ▸ line (hXV.shear _)
  calc _ = ⟪(ζ (m + 1)).prod u, (ζ (m + 1) ∔ ζ m).prod (ζ 1)⟫ := by
        rw [coneAdd_comm, S.filtration_coneAdd_pow_mul γ lt hXV, ← inner_apply _ _ (pair X V)]
        simp [prod_pair hXV, t, x, u]
    _ = (m + 1 : ℕ) * c + m * c + (1 : ℕ) * c := by
        rw [inner_prod, ← filtration_add, inner_filtration_add, all, head, tail]
    _ = _ := by
        rw [with_l, line hXV, add_assoc, ← add_mul, ← Nat.cast_add]

end SpectralMeasure

end ModP
