import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.Orbit.Grading
later_mathlib

open Function Discrete CatZeroCone EuclideanCone ParabolicBundle RealFiltration ModP.DigitProfile
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.SpectralMeasure

open CenteredFamily

variable {K : Type} [Field K] {p n : ℕ} [Fact p.Prime] {W : GaussianModel K} [W.IsModP p]
  {S : SpectralMeasure W p} {δ : Profile}

omit [Fact p.Prime] in
theorem _root_.ParabolicBundle.harderNarasimhanFibre_swap {Y : Type*} [CatZeroCone Y]
    [WeightCone K W.M Y] (x y z : Y) (t : K) :
    harderNarasimhanFibre (zeroOneInfty K) ![y, x, z] t = harderNarasimhanFibre (zeroOneInfty K) ![x, y, z]
    (1 - t : K) := by
  have data : ![y, x, z] = (![x, y, z] <| Equiv.swap 0 1 ·) :=
    funext fun v => by fin_cases v <;> rfl
  rw [data, harderNarasimhanFibre_comp_equiv _ _ (neg_ne_zero.2 one_ne_zero) 1, neg_one_mul,
    neg_add_eq_sub]
  simp [Fin.forall_fin_succ, coe_zeroOneInfty, Equiv.swap_apply_def]

open Matrix ValuedModule MetricLattice IsSelfAbsorbing

variable {c : ZMod (p ^ n)} {ϱ : ℝ≥0} {s t : Kˣ}

local notation "R" => ZMod (p ^ n)
local notation "ζ" a:max => S.piFiltration n (onAllDigits ∘ a)

omit [Fact p.Prime] in
theorem isBalanced_vecMul_col (c : R) :
    IsBalanced (replicateCol Unit ![1, c]).vecMulLinear.toAddMonoidHom :=
  .of_surjective_addMonoidHom _ fun v => ⟨![v (), 0], by simp [funext_iff, vecHead]⟩

variable (S δ c) in
def line : (S.characters n δ).Sub (Fin 2) := .map (replicateCol Unit ![1, c]) ⊤

@[simp] theorem mem_line {a} : a ∈ S.line δ c ↔ c • a 0 = a 1 := by
  simpa [line, Sub.mem_map, funext_iff, onTuples_apply] using
    ⟨fun ⟨_, first, second⟩ => first ▸ second, fun eq => ⟨fun _ => a 0, rfl, eq⟩⟩

local notation "ℓ" c:max => Sub.family (S.line δ c)
local notation "N" => orbitMap ![0, 1]
local notation "h" t:max => harderNarasimhanFibre (zeroOneInfty K) ![ℓ 0, ℓ c, ζ ![0, δ]] (t : K)

theorem family_line : ℓ c = (ζ fun _ => δ).comap _ (isBalanced_vecMul_col c) := by
  rw [line, family_map_eq_comap, family_top]
  rfl

theorem family_line_zero : ℓ 0 = ζ ![δ, 0] := by
  rw [family_line]
  refine eq_of_le_of_inner_one_le
    ((piFiltration_onAllDigits_leAlong (by simp)).comap_left _ _ rfl) ?_
  rw [inner_one_comap]
  simp [← S.piFiltration_one_eq, inner_piFiltration]

variable (le : ∀ μ, δ μ ≤ ϱ)
include le

local notation "T" => ζ fun _ => δ
local notation "T'" => ζ fun _ => Profile.const ϱ - δ

theorem inner_line_le : ⟪ℓ c, ϱ • 1⟫ ≤ ⟪ℓ c, T⟫ + ⟪ℓ c, T'⟫ := by
  let V := ζ fun _ : Unit => δ
  have seen (γ) : ⟪V, ζ fun _ => γ⟫ ≤ ⟪ℓ c, ζ fun _ => γ⟫ := by
    rw [family_line]
    exact (piFiltration_onAllDigits_leAlong (by simp)).inner_le_inner_comap exists_le.choose_spec _
  calc _ = ⟪V, ϱ • 1⟫ := by
        simp [family_line, V, EuclideanCone.inner_smul_right, inner_comm _ (1 : CenteredFamily _ _)]
    _ = ⟪V, T⟫ + ⟪V, T'⟫ := by
        rw [← piFiltration_coneAdd_sub fun _ => le, ← piFiltration_add, inner_piFiltration_add]
    _ ≤ _ := add_le_add (seen _) (seen _)

theorem family_orbitMap_line : (N t (S.line δ c)).family ∔ ϱ • 1 = h t ∔ T' := by
  let z := ![ℓ 0, ℓ c, ζ ![0, δ]]
  have sum : T ∔ T' = ϱ • 1 := piFiltration_coneAdd_sub (σ := Fin 2) fun _ => le
  have additive : ∀ v, ⟪z v, ϱ • 1⟫ ≤ ⟪z v, T⟫ + ⟪z v, T'⟫
    | 0 | 1 => inner_line_le le
    | 2 => by simp [z, ← sum, ← piFiltration_add, inner_piFiltration_add]
  have tight := calc ∑ v, ⟪z v, T⟫ + ⟪h t, T'⟫
    _ ≤ ⟪h t, ϱ • 1⟫ := by grw [sum_inner_le_inner_harderNarasimhanFibre, inner_add_inner_le, sum]
    _ = ∑ v, ⟪z v, ϱ • 1⟫ := by
        simp only [EuclideanCone.inner_smul_right, inner_comm _ (1 : CenteredFamily _ _), z,
          inner_one_harderNarasimhanFibre, Finset.mul_sum]
    _ ≤ ∑ v, ⟪z v, T⟫ + ∑ v, ⟪z v, T'⟫ := by grw [additive, Finset.sum_add_distrib]
  have bound : ∀ i μ, (![0, 1] i • δ) μ ≤ ϱ := by simp [le]
  have weights (i) : ![0, 1] i • δ = ![0, δ] i := by fin_cases i <;> simp
  have first : (ζ fun i => .const ϱ - ![0, δ] i) = ℓ 0 ∔ T' := by
    rw [family_line_zero, ← piFiltration_add]
    congr 1 with i
    fin_cases i <;> simp [le]
  calc _ = harderNarasimhanFibre (zeroOneInfty K) ![ℓ 0 ∔ T', ℓ c, ζ ![0, δ]] (t : K) := by
        simp only [family_orbitMap_coneAdd bound, weights, first]
    _ = _ := harderNarasimhanFibre_triple_coneAdd (le_of_add_le_add_left tight)

omit le

theorem reflection_mem_hom (sum : (s : K) + t = 1) :
    !![1, 0; c, -1] ∈ (N t (S.line δ c)).hom (N s (S.line δ c)) := by
  obtain ⟨ϱ, le⟩ := δ.exists_upper_bound
  have fibres : (h t).LeAlong !![1, 0; c, -1].vecMulLinear (h s) := by
    rw [eq_sub_of_add_eq sum, ← harderNarasimhanFibre_swap]
    exact .harderNarasimhanFibre _ _ fun
      | 0 | 1 => mem_hom_iff_leAlong.1 fun a mem => by simp [onTuples_apply, ← mem_line.1 mem]
      | 2 => piFiltration_onAllDigits_leAlong fun i j _ μ => by
        fin_cases i <;> fin_cases j <;> simp_all
  refine mem_hom_iff_leAlong.2 (.of_add_smul_one (θ := ϱ) ?_)
  rw [family_orbitMap_line le, family_orbitMap_line le]
  exact fibres.leAlong_coneAdd (piFiltration_onAllDigits_leAlong (by simp))

local notation "ℙ" => primeFieldPoint p K
local notation "V" => S.filtration n (onAllDigits δ)

theorem hasOrbit_line (saturates : Saturates ℙ (multiples p (.mulLeft (-c))) V V) :
    HasOrbit (S.line δ c) ![0, 1] := by
  let y := translates (multiples p (.mulLeft (-c))) V 0 V
  let e : R × R →+ Fin 2 → R := .pi ![.fst R R, -.snd R R]
  have line (a : ZMod p) : (ℓ (a.val • c)).LeAlong e (y a) := by
    have shear : (V).LeAlong (fun d : R × R => d.1 - a.val • c * d.2) (y a) :=
      (leAlong_shear (f := V)).congr (by simp [mul_assoc, sub_eq_add_neg])
    have form : (T).LeAlong (fun (d : R × R) (_ : Unit) => d.1 - a.val • c * d.2) (y a) :=
      .pi_left fun _ => shear
    rw [family_line]
    exact form.comap_left _ _
      (by simp [e, funext_iff, vecMul, dotProduct, mul_comm, sub_eq_add_neg])
  have among : ∀ k, (![ℓ 0, ℓ c, ζ ![0, δ]] k).LeAlong e (y (zeroOneInfty (ZMod p) k))
    | 0 => by simpa using! line 0
    | 1 => by simpa [ZMod.val_one] using! line 1
    | 2 => .pi_left fun
      | 0 => S.filtration_zero ▸ .zero_left
      | 1 => le_self.prod_snd.neg
  have fewer : (h (1 : Kˣ)).LeAlong e (harderNarasimhanFibre ℙ y (ℙ (.some 1))) := by
    have nodes : zeroOneInfty K = (zeroOneInfty (ZMod p)).trans ℙ :=
      DFunLike.ext _ _ fun k => (map_zeroOneInfty (ZMod.castHom (dvd_refl p) K) k).symm
    have one : ℙ (.some 1) = .some 1 := (DFunLike.congr_fun nodes 1).symm
    rw [one, nodes]
    exact .harderNarasimhanFibre_of_embedding _ _ _ among
  let J : Matrix Unit (Fin 2) R := of fun _ => ![c, -1]
  have graph : (harderNarasimhanFibre ℙ y (ℙ (.some 1))).LeAlong (fun d => (c * d, d)) V :=
    (saturates.leAlong_graphHom 1).congr (by simp [ZMod.val_one])
  have saturated : (h (1 : Kˣ)).LeAlong (fun d => e (c * d, d)) V := fewer.trans graph
  have along : (h (1 : Kˣ)).LeAlong J.vecMulLinear T := by
    have row (d : Unit → R) : e (c * d (), d ()) = J.vecMulLinear d := by
      simp [e, J, funext_iff, vecMul, dotProduct, mul_comm]
    exact (saturated.pi_right (s := ())).congr row
  obtain ⟨ϱ, le⟩ := δ.exists_upper_bound
  have shifted : ((N 1 (S.line δ c)).family ∔ ϱ • 1).LeAlong J.vecMulLinear (ϱ • 1) := by
    rw [family_orbitMap_line le, ← piFiltration_coneAdd_sub fun _ => le]
    exact along.leAlong_coneAdd (piFiltration_onAllDigits_leAlong (by simp))
  have cancelled : (N 1 (S.line δ c)).family.LeAlong J.vecMulLinear 0 :=
    .of_add_smul_one (θ := ϱ) (by rwa [zero_coneAdd])
  have killed : J ∈ (N 1 (S.line δ c)).hom ⊥ := by rwa [mem_hom_iff_leAlong, family_bot]
  have below : N 1 (S.line δ c) ≤ S.line δ c := Sub.le_def.2 fun a mem => by
    simpa [J, funext_iff, onTuples_apply, add_neg_eq_zero] using killed a mem
  exact .of_le below (by simpa)

end ModP.SpectralMeasure
