import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Saturation.Basic
later_mathlib

open Discrete CatZeroCone EuclideanCone ParabolicBundle
open scoped NNReal

noncomputable section

namespace ModP.CenteredFamily

open IsSelfAbsorbing

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {G : GaussianModel K} [G.IsModP p] {Γ Δ : Type}
  [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {φ : Δ →+ Γ}
  {f x : CenteredFamily G.M.Filtration Γ} {f' w : CenteredFamily G.M.Filtration Δ}

variable (p φ) in
def multiples (a : ZMod p) : Δ →+ Γ := a.val • φ

omit [Fact p.Prime] [Fintype Γ] [Fintype Δ] in
@[simp] theorem multiples_apply (a d) : multiples p φ a d = a.val • φ d := rfl

local notation "ℙ" => primeFieldPoint p K

theorem saturates_smul_self [f.IsSelfAbsorbing] :
    Saturates ℙ (multiples p (.id Γ)) f ((p : ℝ≥0) • f) := by
  simpa using Saturates.of_leAlong (ν := ℙ) fun a => (le_self.zsmul a.val).congr (natCast_zsmul · _)

theorem saturates_multiples_smul_iff (k : ℕ) :
    Saturates ℙ (multiples p φ) ((p : ℝ≥0) ^ k • f) ((p : ℝ≥0) ^ k • w) ↔
      Saturates ℙ (multiples p φ) f w := by
  rw [← Nat.cast_pow]
  refine saturates_iff_of_hasFibres (φ := multiples p φ) (j := id) (ρ := .pow K (p ^ k)) ?_
  convert RationalMap.hasFibres_pow_char (map_pow_primeFieldPoint (p := p) (K := K) k) with v
  · exact OnePoint.map_id
  · cases v <;> simp

local notation "𝒮" =>
  Set.ofPred fun w => IsSelfAbsorbing w ∧ Saturates ℙ (multiples p (AddMonoidHom.id Γ)) f w

variable (p f) in
def leastSaturating : CenteredFamily G.M.Filtration Γ := Classical.epsilon (IsLeast 𝒮)

variable [f.IsSelfAbsorbing]

theorem isLeast_leastSaturating : IsLeast 𝒮 (leastSaturating p f) := by
  have bound : (p : ℝ≥0) • f ∈ 𝒮 := ⟨inferInstance, saturates_smul_self⟩
  obtain ⟨c, ⟨self, greatest⟩, least⟩ :=
    exists_isLeast_mem_upperBounds (S := lowerBounds 𝒮) fun _ lower => lower bound
  have below : c ∈ lowerBounds 𝒮 := fun w mem => least ⟨mem.1, fun _ lower => lower mem⟩
  let σ := graphHom (multiples p (.id Γ) 0)
  let y := harderNarasimhanFibre ℙ (translates (multiples p (.id Γ)) f 0 c) (ℙ (.some 0))
  have lower : y.restrict σ ∈ lowerBounds 𝒮 := fun w ⟨absorbing, h⟩ =>
    restrict_leAlong_iff.2 (h.leAlong_graphHom_comp le_self (below ⟨absorbing, h⟩) 0)
  have saturates : Saturates ℙ (multiples p (.id Γ)) f c :=
    .of_leAlong_graphHom (restrict_leAlong_iff.1 (greatest lower))
  exact Classical.epsilon_spec ⟨c, ⟨self, saturates⟩, below⟩

instance : (leastSaturating p f).IsSelfAbsorbing := isLeast_leastSaturating.left.left

theorem saturates_leastSaturating : Saturates ℙ (multiples p (.id Γ)) f (leastSaturating p f) :=
  isLeast_leastSaturating.left.right

theorem Saturates.leastSaturating_le [hx : x.IsSelfAbsorbing]
    (h : Saturates ℙ (multiples p (.id Γ)) f x) : leastSaturating p f ≤ x :=
  isLeast_leastSaturating.2 ⟨hx, h⟩

theorem leastSaturating_le : leastSaturating p f ≤ (p : ℝ≥0) • f :=
  saturates_smul_self.leastSaturating_le

theorem le_leastSaturating : f ≤ leastSaturating p f := by
  let z := translates (multiples p (.id Γ)) f 0 (leastSaturating p f)
  have absorbs : LeAlong ((AddMonoidHom.id Γ).coprod (multiples p (.id Γ) 1)) f
      (harderNarasimhanFibre ℙ z (ℙ (.some 0))) := .harderNarasimhanFibre_right ℙ _ (.some 1) leAlong_shear
  exact (absorbs.trans (saturates_leastSaturating.leAlong_graphHom 0)).congr
    (by simp [ZMod.val_one])

theorem LeAlong.leastSaturating [f'.IsSelfAbsorbing] (le : LeAlong φ f f') :
    LeAlong φ (f.leastSaturating p) (f'.leastSaturating p) := by
  let m := (f.leastSaturating p).meetAlong (f'.leastSaturating p) φ
  have right : LeAlong φ m (f'.leastSaturating p) := meetAlong_leAlong_right le_self
  have saturates : Saturates ℙ (multiples p (.id Γ)) f m :=
    .of_leAlong_graphHom <| leAlong_meetAlong
      (saturates_leastSaturating.leAlong_graphHom_comp le_self (meetAlong_le le_self) 0)
      (saturates_leastSaturating.leAlong_graphHom_comp le right 0)
  exact .of_le_left saturates.leastSaturating_le right

theorem leastSaturating_smul :
    ((p : ℝ≥0) • f).leastSaturating p = (p : ℝ≥0) • f.leastSaturating p := by
  set u := ((p : ℝ≥0) • f).leastSaturating p
  have ne : (p : ℝ≥0) ≠ 0 := NeZero.ne _
  have up : Saturates ℙ (multiples p (.id Γ)) ((p : ℝ≥0) • f)
      ((p : ℝ≥0) • f.leastSaturating p) := by
    simpa using (saturates_multiples_smul_iff 1).2 (saturates_leastSaturating (p := p) (f := f))
  have down : Saturates ℙ (multiples p (.id Γ)) f ((p : ℝ≥0)⁻¹ • u) :=
    (saturates_multiples_smul_iff 1).1 (by simp [u, ne, saturates_leastSaturating])
  have ge : (p : ℝ≥0) • f.leastSaturating p ≤ u := by
    simpa [ne] using smul_le_smul down.leastSaturating_le p
  exact eq_of_le_of_ge up.leastSaturating_le ge

instance (c : ℝ≥0) : (f.dilate c).IsSelfAbsorbing :=
  ⟨le_self.dilate c, (exists_le (x := f)).elim fun ϱ le =>
    ⟨ϱ * c, by simpa only [dilate_smul, dilate_one, mul_smul] using! le.dilate c⟩⟩

theorem dilate_leastSaturating_le {c : ℝ≥0} (ne : c ≠ 0) :
    (f.leastSaturating p).dilate c ≤ (f.dilate c).leastSaturating p := by
  set u := (f.dilate c).leastSaturating p
  have back : Saturates ℙ (multiples p (.id Γ)) f (u.dilate c⁻¹) := by
    simpa [dilate_dilate, ne] using (saturates_leastSaturating (f := f.dilate c)).dilate c⁻¹
  simpa [dilate_dilate, ne] using! back.leastSaturating_le.dilate c

end ModP.CenteredFamily
