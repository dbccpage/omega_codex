import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.ZetaIntegralPoles
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.RodierTheorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties lastRow₄ up transposeInverse₃)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
open GeneralLinearForms.Pairs
open GeneralLinearForms.Pairs.Equation (residueCardCpow_ne norm_residueCardCpow)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Place v} {R : Family} {par : Map v t} {n m m' k : ℕ}

namespace InducedParameterContainment
open ZetaIntegralPoles
variable {A : Space L n} {B : Space L m}

def Extends (A : Space L n) (B : Space L m) (le : m ≤ n) : Prop := ∀ w' ∈ B.W, ∃ w ∈ A.W, ∃ r ≥ (1 : ℝ), ∀ b,
  w (up le b) = absPow ((n - m) / 2) (GeneralLinearGroup.det b) * w' b * if ‖lastRow₄ b‖ ≤ r then 1 else 0

theorem zeta_eq {f f' : GLv v k → ℂ} (h : ∀ g, f g = absPow ((n - m) / 2) (GeneralLinearGroup.det g) * f' g) : zeta L.μ L.ϖ n f = zeta L.μ L.ϖ m f' := by
  funext s
  unfold zeta
  congr 1; funext l; congr 1; funext g
  rw [power, power, h, absPow, mul_right_comm, ← exp_add, mul_comm, GeneralLinearGroup.val_det_apply]
  congr 2; ring
theorem norm_lastRow_up_le_one (lt : k < m) (g : GLv v k) : ‖lastRow₄ (up lt.le g)‖ ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt lt)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  rw [lastRow_succ, up_apply, dite_eq_right (by simp; omega)]
  split_ifs <;> simp

theorem le_of_extends [Footing] (H : Setting t L R) (hpar : ByLimits L R par) {π : Irr v n} {τ : Irr v m} {σ : Irr v k} (lt : m < n) (hπ : π.Tempered) (hτ : τ.Tempered) (hσ : σ.Tempered)
    (hA : π.Fits A) (hB : τ.Fits B) (h : Extends A B lt.le) (i : Irred (par σ)) : ip (par τ) (par σ) ≤ ip (par π) (par σ) := by
  rcases lt_or_ge k m with lt' | le
  · obtain ⟨C, -, hC⟩ := H.fits hσ
    obtain ⟨β, _, _, -, e, c⟩ := equation H hpar (lt'.trans lt).le hπ hσ hA hC
    obtain ⟨β', _, _, -, e', c'⟩ := equation H hpar lt'.le hτ hσ hB hC
    rw [← c, ← c']
    refine Multiset.count_le_of_le _ (roots_le e e' fun d hd => ?_)
    obtain ⟨w, hw, r, hr, b⟩ := h _ hd.1
    refine ⟨⟨w, d.W', d.Φ⟩, ⟨hw, hd.2⟩, zeta_eq fun g => ?_⟩
    have := b (up lt'.le g)
    rw [((Main.Top.reductionTheory_matrix_holds _ _).reductionTheoryField1.2 _ _ _ _).1, ite_eq_left ((norm_lastRow_up_le_one lt' g).trans hr), ((Main.Top.reductionTheory_matrix_holds _ _).up _ lt'.le g).1] at this
    simp only [left_of_lt (lt'.trans lt), left_of_lt lt', this]; ring
  rcases (ip (par τ) (par σ)).eq_zero_or_pos with z | z
  · exact z ▸ Nat.zero_le _
  rw [Cuspidal.UnitaryCharacterTheory.innerProduct_comm₃ (hpar.eff hτ) i.1] at z
  obtain ⟨j, c⟩ := (Cuspidal.UnitaryCharacterTheory.le_innerProduct_iff_effective_sub i (hpar.eff hτ) 1).1 z
  obtain rfl : j = 0 := by
    have := c.map_one
    rw [one_smul, Pi.sub_apply, hpar.map_one hτ, hpar.map_one hσ, sub_eq_iff_eq_add] at this
    norm_cast at this; omega
  have e := Cuspidal.eq_zero_of_isChar c
  rw [one_smul, sub_eq_zero] at e
  obtain ⟨β, _, _, -, b, c⟩ := equation H hpar lt.le hπ hτ hA hB
  obtain ⟨w', hw', h1⟩ := B.exists_one
  obtain ⟨w, hw, r, hr, a⟩ := h _ hw'
  obtain ⟨F, -, f, -⟩ := b.2.2.equation _ (Space.mk_mem hw hw' (test_ball one_pos).1 (test_ball one_pos).2)
  rw [e, Cuspidal.UnitaryCharacterTheory.innerProduct_self_of_irred i, ← e, ← c]
  refine Multiset.one_le_count_iff_mem.2 (one_mem_roots hw' (h1 ▸ one_ne_zero) hr f.1 fun s hs => ?_)
  rw [f.2.2 s hs, zeta_eq (m := m) fun g => ?_]
  simp only [left_of_lt lt, left_self, a]; ring

variable {B' : Space L m'} (h : m + m' = n) (e : ∀ w₁ ∈ B.W, ∀ w₂ ∈ B'.W, ∃ w ∈ A.W, ∃ r ≥ (1 : ℝ), Restricts h w w₁ w₂ r)
theorem weyl_eq : weylUnit _ n.zero_le = permUnit v Fin.revPerm := Units.ext (Matrix.ext fun i j => by simp [permUnit_apply, weylUnit, partialLongWeylElement, Fin.ext_iff]; congr 1; ext; omega)
theorem weyl_bd (h' : m' + m = n) (g : GLv v m) : weylUnit _ n.zero_le * bd h (g, 1) * weylUnit _ n.zero_le = bd h' (1, weylUnit _ m.zero_le * g * weylUnit _ m.zero_le) := by
  have w {n} (g : GLv v n) a b : (weylUnit _ n.zero_le * g * weylUnit _ n.zero_le).val a b = g.val a.rev b.rev := by
    have := permUnit_conj Fin.revPerm g a b
    rwa [← weyl_eq] at this
  have l i : (lo h' i).rev = hi h i.rev := Fin.ext (by simp; omega)
  have l' i : (hi h' i).rev = lo h i.rev := Fin.ext (by simp; omega)
  refine Units.ext (Matrix.ext ((forall_lo_hi h').2 ⟨fun i => (forall_lo_hi h').2 ⟨fun j => ?_, fun j => ?_⟩, fun i => (forall_lo_hi h').2 ⟨fun j => ?_, fun j => ?_⟩⟩)) <;>
    simp only [w, l, l', bd_val, blockMatrix_apply_upper_left, blockMatrix_apply_upper_right, blockMatrix_apply_lower_left, blockMatrix_apply_lower_right, Matrix.zero_apply, Units.val_one, one_apply, Fin.rev_inj]
include e
theorem extends_right : Extends A B' (by omega) := fun w₂ h₂ => by
  obtain ⟨w₁, h₁, a⟩ := B.exists_one
  obtain ⟨w, hw, r, hr, c⟩ := e w₁ h₁ w₂ h₂
  refine ⟨w, hw, r, hr, fun b => ?_⟩
  have : (∀ i i₀ : Fin m, i₀.val = 0 → ‖lastRow₄ b‖ * ‖(1 : GLv v m)⁻¹.val i i₀‖ ≤ r) ↔ ‖lastRow₄ b‖ ≤ r :=
    ⟨fun h => by simpa using h ⟨0, B.pos⟩ ⟨0, B.pos⟩ rfl, fun h i j _ => (mul_le_of_le_one_right (norm_nonneg _) (by simpa using entry_one i j)).trans h⟩
  rw [← bd_left ((add_comm m' m).trans h), c _ (bd_mem_diagBlocks _ _ _) b 1 (blocks_bd ..), ← sqrtDelta, sqrtDelta_eq, a]
  simp only [this]
  simp [absPow_one, ← h]
theorem extends_left : Extends A B (by omega) := fun w₁ h₁ => by
  have h' := (add_comm m' m).trans h
  obtain ⟨w₂, h₂, a⟩ := B'.exists_one
  obtain ⟨w, hw, r, hr, c⟩ := e _ (B.flip _ h₁) w₂ h₂
  refine ⟨_, A.flip _ (Space.right_mem hw (weylUnit _ n.zero_le * bd h' (1, weylUnit _ m.zero_le))), r, hr, fun b => ?_⟩
  have : (∀ i i₀ : Fin m, i₀.val = 0 → ‖lastRow₄ (1 : GLv v m')‖ * ‖(weylUnit _ m.zero_le * transposeInverse₃ b)⁻¹.val i i₀‖ ≤ r) ↔ ‖lastRow₄ b‖ ≤ r := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero B.pos.ne'
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero B'.pos.ne'
    simp only [← diagPow_zero L.ϖ, norm_lastRow_diagPow, _root_.mul_inv_rev, weyl_eq, mul_permUnit_inv_apply, lastRow_succ b, pi_norm_le_iff_of_nonempty]
    simp [transposeInverse₃]
  rw [Pi.star_apply, sharp_eq le_rfl, weylUnit_self, mul_one, ← bd_left h, transposeInv_blockDiagonal, transposeInv_one, ← mul_assoc, weyl_bd h h', ← bd_mul, mul_one, mul_assoc, weylUnit_mul_self, mul_one,
    c _ (bd_mem_diagBlocks _ _ _) 1 _ (blocks_bd ..), ← sqrtDelta, sqrtDelta_eq, a, Pi.star_apply, sharp_eq le_rfl, weylUnit_self, mul_one]
  simp only [this, transposeInv_mul, transposeInv_weylUnit, transposeInv_transposeInv₃, ← mul_assoc, weylUnit_mul_self, map_mul, absPow_mul, absPow_det_of_mem_maximalCompact _ (weylUnit_mem_KO _)]
  simp [absPow, ← h, apply_ite conj, ← exp_conj, transposeInverse₃, map_ofNat, neg_div]
end InducedParameterContainment
open InducedParameterContainment

theorem s_contained [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} (H : Setting t L R) {par : Map v t} (hpar : ByLimits L R par) : St_contained par := by
  intro n m m' r h π τ τ' σ em hτ hτ' hσ i
  obtain ⟨hπ, ℓ, hℓ⟩ := ((s_tempered H).2 n m m' h τ τ' hτ hτ').2 π em
  obtain ⟨A, -, Λ, a⟩ := H.fits hπ
  obtain ⟨B, -, Λ₁, b⟩ := H.fits hτ
  obtain ⟨B', -, Λ₂, b'⟩ := H.fits hτ'
  have e : ∀ w₁ ∈ B.W, ∀ w₂ ∈ B'.W, ∃ w ∈ A.W, ∃ r ≥ (1 : ℝ), Restricts h w w₁ w₂ r := fun w₁ h₁ w₂ h₂ => by
    obtain ⟨y, -, rfl⟩ := b.surjOn h₁
    obtain ⟨y', -, rfl⟩ := b'.surjOn h₂
    obtain ⟨x, c⟩ := (rodier_induced_whittaker L n m m' h _ τ τ' ℓ Λ₁ Λ₂ Λ hℓ ((s_regular L _ _ (H.regular hτ ⟨_, b⟩)).2 _ _ b).2.1 ((s_regular L _ _ (H.regular hτ' ⟨_, b'⟩)).2 _ _ b').2.1
      (Lim.whittaker a).2 (Lim.whittaker a).1).2 y y'
    exact ⟨_, a.mapsTo trivial, c⟩
  have := τ.pos
  have := τ'.pos
  exact max_le (le_of_extends H hpar (by omega) hπ hτ hσ ⟨_, a⟩ ⟨_, b⟩ (extends_left h e) i) (le_of_extends H hpar (by omega) hπ hτ' hσ ⟨_, a⟩ ⟨_, b'⟩ (extends_right h e) i)

end GeneralLinearForms.LocalBijection
