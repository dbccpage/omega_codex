import Gln.Functoriality.Statements.Statements.LanglandsQuotients.RepeatedDiscreteSeries
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.TranslationTuples
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.Casimir
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.Multipliers
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.FourierCoefficientsGL2
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.RealExistence
section
open Matrix
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace InducedModule.CasimirCommutes
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc InducedModule.TranslationTuples
open LocalHarmonicAnalysis.Lr (Eqv)
open LocalHarmonicAnalysis.Lr.D (ch PD Adj Good AdjacentPairsDisjoint isGK_PD)
open InducedModule.CasimirScalarAction (bl bl_apply₃ inv_sum bil)
variable {n : ℕ} {f : GLFunction n ℝ}
theorem smoothG_casimir (h : SmoothG f) : SmoothG (CasimirOperatorGL n f) := by
  rw [CC_eq h]
  exact (SmS ℝ (Fin n)).sum_mem fun i _ => (SmS ℝ (Fin n)).sum_mem fun j _ => smoothG_lieDerivative (smoothG_lieDerivative h _) _
theorem casimir_rt (h : SmoothG f) (k) : CasimirOperatorGL n (rt k f) = rt k (CasimirOperatorGL n f) := by
  have F := smoothG_rightTranslate h k
  have hm : k.val * (k⁻¹).val = 1 := by simp
  have t := inv_sum (bl F) hm
  simp only [bl_apply₃, ← rt_lD_eq_lD_conj] at t
  rw [CC_eq F, CC_eq h, ← t]
  funext g; simp [rt]
theorem ad_sum {W : Type} [AddCommGroup W] [Module ℝ W]
    (B : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] W) (X : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, B (X * single i j 1) (single j i 1) = ∑ i, ∑ j, B (single i j 1) (single j i 1 * X) := by
  have a (i j : Fin n) : X * single i j (1 : ℝ) = ∑ a, X a i • single a j 1 := by
    ext p q; simp [mul_apply, single_apply, Matrix.sum_apply, ite_and]
  have b (i j : Fin n) : single j i (1 : ℝ) * X = ∑ a, X i a • single j a 1 := by
    ext p q; simp [mul_apply, single_apply, Matrix.sum_apply, ite_and]
  simp only [a, b, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
theorem casimir_lD (h : SmoothG f) (X) : CasimirOperatorGL n (lD X f) = lD X (CasimirOperatorGL n f) := by
  have s (Y Z) := smoothG_lieDerivative (smoothG_lieDerivative h Y) Z
  have e1 : lD X (CasimirOperatorGL n f) = ∑ i, ∑ j, lD X (lD (single i j (1 : ℝ)) (lD (single j i (1 : ℝ)) f)) := by
    rw [← LL_eq_lD X (smoothG_casimir h), CC_eq h]
    simp only [map_sum, LL_eq_lD X (s _ _)]
  have e2 (Y Z : Matrix (Fin n) (Fin n) ℝ) : lD X (lD Y (lD Z f)) = lD Y (lD Z (lD X f)) +
      (bl h (X * Y) Z - bl h (Y * X) Z + (bl h Y (X * Z) - bl h Y (Z * X))) := by
    rw [← map_sub, ← LinearMap.sub_apply, ← map_sub, bl_apply₃, bl_apply₃, AutomorphicRepresentationsGL.ArchimedeanBaseChange.lieDerivative_lieDerivative_bracket (smoothG_lieDerivative h Z) Y X, AutomorphicRepresentationsGL.ArchimedeanBaseChange.lieDerivative_lieDerivative_bracket h Z X,
      ← LL_eq_lD Y (show _ ∈ SmS ℝ (Fin n) from add_mem (smoothG_lieDerivative h _) (s _ _)), map_add, LL_eq_lD Y (smoothG_lieDerivative h _), LL_eq_lD Y (s _ _)]
    abel
  have a1 := ad_sum (bl h) X
  have a2 := ad_sum (bl h).flip X
  simp only [LinearMap.flip_apply] at a2
  rw [Finset.sum_comm] at a2
  rw [Finset.sum_comm (f := fun i j => bl h (single j i 1 * X) _)] at a2
  rw [e1, CC_eq (smoothG_lieDerivative h X)]
  simp only [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, a1, a2]
  abel
theorem smoothG_QQ (c) (h : SmoothG f) (k) : SmoothG (ShiftedOperatorProduct n c k f) := by
  induction k with
  | zero => exact h
  | succ k ih => exact (SmS ℝ (Fin n)).sub_mem (smoothG_casimir ih) ((SmS ℝ (Fin n)).smul_mem _ ih)
theorem QQ_rt_comm (c) (h : SmoothG f) (y) (k) : ShiftedOperatorProduct n c k (rt y f) = rt y (ShiftedOperatorProduct n c k f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [ShiftedOperatorProduct, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, ih,
      casimir_rt (smoothG_QQ c h k)]
    rfl
theorem QQ_lD_comm (c) (h : SmoothG f) (X) (k) : ShiftedOperatorProduct n c k (lD X f) = lD X (ShiftedOperatorProduct n c k f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have s := smoothG_QQ c h k
    have s' := smoothG_QQ c h (k + 1)
    simp only [ShiftedOperatorProduct, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at s' ⊢
    rw [ih, ← LL_eq_lD X s', map_sub, map_smul, LL_eq_lD X s, LL_eq_lD X (smoothG_casimir s), casimir_lD s]
variable {N : Submodule ℂ (GLFunction n ℝ)} {H : Fin n → GLFunction n ℝ}
theorem rt_mem_TT (gk : IsGK N) (h : H ∈ TT N) {k} (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) : (fun c => rt k (H c)) ∈ TT N := mem_TT.2 fun j => by
  have : hh (fun c => rt k (H c)) j = rt k (∑ i, en i j k⁻¹ • hh H i) := by
    funext g
    have (c : Fin n) : en c j g = ∑ i, en c i (g * k) * en i j k⁻¹ := by rw [← en_mul_eq_sum, mul_inv_cancel_right]
    rw [hh_apply, Finset.sum_congr rfl fun c _ => by rw [this c]]
    simp only [rt, hh_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  exact (gk _ (N.sum_mem fun i _ => N.smul_mem _ (mem_TT.1 h i))).2.2.1 k hk
end InducedModule.CasimirCommutes
end
end
section
open Matrix hiding row
open Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace InducedModule.CasimirCommutes
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc InducedModule.TranslationTuples InducedModule.IsSignStableMul LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
variable {n : ℕ} {e : Fin n → ℕ} {u : Fin n → ℂ} {D : Set (Adj n)} {κ : Adj n → ℕ} {H : Fin n → GLFunction n ℝ}
theorem PD_le_PR : PD e u D κ ≤ PrincipalSeriesSubmodule₂ (ch e u) := fun f h => h.1
theorem iv_eq_row_of_mem_KK {k : G ℝ n} (hk : k ∈ MaximalCompactGL ℝ n) (j c) : iv j c k = row c j k := by
  have h0 : k.valᴴ * k.val = 1 := mem_unitaryMaximalCompact.1 hk
  have : (k⁻¹).val = k.valᴴ := by
    rw [← mul_one (k⁻¹).val, ← mul_eq_one_comm.1 h0, ← mul_assoc]; simp
  simp [iv, row, this]
theorem H_K (H : Fin n → GLFunction n ℝ) (c) {k : G ℝ n} (hk : k ∈ MaximalCompactGL ℝ n) : H c k = (∑ j, row c j * hh H j) k := by
  conv_lhs => rw [← HH_hh_cancel H]
  simp only [HH_apply₂, iv_eq_row_of_mem_KK hk, Finset.sum_apply, Pi.mul_apply, mul_comm]
theorem Fc_finset_sum (q : Adj n) {f : Fin n → GLFunction n ℝ} (s : ∀ j, SmoothG (f j)) (m k) : Fc q m (∑ j, f j) k = ∑ j, Fc q m (f j) k := by
  simp only [Fc, Finset.sum_apply]
  exact FI_finset_sum _ (fun j _ => sl_cont q (s j) k) m
theorem into (g : Good e u D κ) (k0 : ∀ q ∈ D, 0 < κ q) (dj : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → AdjacentPairsDisjoint p q) {q} (hq : q ∈ D)
    (h : H ∈ TT (PD e u D κ)) (z : ∀ c < q.b, H c = 0) :
    H q.b ∈ PD (Function.update e q.b (e q.b + 1)) (Function.update u q.b (u q.b - 1)) D (Function.update κ q (κ q + 1)) := by
  have gk := isGK_PD g
  have hS := mem_TT.1 h
  have F (c p m k) (hk : k ∈ MaximalCompactGL ℝ n) : Fc p m (H c) k = ∑ j, Fc p m (row c j * hh H j) k := by
    rw [Fc_congr_on_KK (fun k hk => H_K H c hk) m hk, Fc_finset_sum p fun j => smoothG_mul (smoothG_row _ _) (hS j).1.1]
  refine ⟨⟨smoothG_of_mem_TT gk h _, TT_fin gk h _, TT_eqv PD_le_PR h _ z⟩, fun p hp m l k hk => ?_⟩
  by_cases c : p = q
  · subst c
    rw [Function.update_self, abs_le] at l
    have a := F p.a p m k hk
    rw [z _ p.lt, show Fc p m 0 k = 0 by simp [Fc, CircleFourierIntegral]] at a
    have := k0 p hp
    rw [F _ p m k hk]
    simp only [Fc_row_a_mul p (hS _).1.1, Fc_row_b_mul p (hS _).1.1] at a ⊢
    by_cases c : 0 ≤ m
    · have w (j) := (hS j).2 p hp (m - 1) (by rw [abs_le]; omega) k hk
      simp only [w, mul_zero, zero_add, mul_div_assoc, mul_assoc, ← Finset.mul_sum] at a ⊢
      simpa using a
    · have w (j) := (hS j).2 p hp (m + 1) (by rw [abs_le]; omega) k hk
      simp only [w, mul_zero, add_zero, mul_div_assoc, mul_assoc, ← Finset.mul_sum] at a ⊢
      simpa using a
  · rw [Function.update_of_ne c] at l
    have d := dj p hp q hq c
    rw [F _ p m k hk]
    exact Finset.sum_eq_zero fun j _ => by rw [Fc_row_mul_of_ne p j d.2.1.symm d.2.2.2.symm, (hS j).2 p hp m l k hk, mul_zero]
theorem shift (q : Adj n) {f : GLFunction n ℝ} (s : SmoothG f) {r : ℕ} (v : ∀ m : ℤ, |m| ≤ (r + 1 : ℕ) → Van q m f) (a j) (m : ℤ)
    (l : |m| ≤ r) : Van q m (row a j * f) := fun k hk => by
  rw [abs_le] at l
  have v1 := v (m - 1) (by rw [abs_le]; omega) k hk
  have v2 := v (m + 1) (by rw [abs_le]; omega) k hk
  by_cases x : a = q.a
  · rw [x, Fc_row_a_mul q s, v1, v2]; simp
  by_cases y : a = q.b
  · rw [y, Fc_row_b_mul q s, v1, v2]; simp
  rw [Fc_row_mul_of_ne q j x y, v m (by rw [abs_le]; omega) k hk, mul_zero]
theorem onto (G' : Good e u D κ) (dj : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → AdjacentPairsDisjoint p q) {q} (hq : q ∈ D) {g}
    (hg : g ∈ PD (Function.update e q.b (e q.b + 1)) (Function.update u q.b (u q.b - 1)) D (Function.update κ q (κ q + 1))) :
    ∃ H ∈ TT (PD e u D κ), (∀ c < q.b, H c = 0) ∧ H q.b = g := by
  have gk := isGK_PD G'
  choose h hP hK using fun j => extRow q.b j (e := e) u (fun c => by
    by_cases x : c = q.b
    · subst x; simp [add_assoc, Nat.even_add]
    · simp [x]) hg.1
  have m : TupleInverseContraction h ∈ TT (PD e u D κ) := mem_TT.2 fun j => by
    rw [hh_HH_cancel]
    refine ⟨hP j, fun p hp m l k hk => ?_⟩
    rw [Fc_congr_on_KK (hK j) m hk]
    by_cases c : p = q
    · subst c
      exact shift p hg.1.1 (fun m l => hg.2 p hp m (by rwa [Function.update_self])) _ _ m l k hk
    · have d := dj p hp q hq c
      rw [Fc_row_mul_of_ne p j d.2.1.symm d.2.2.2.symm, hg.2 p hp m (by rwa [Function.update_of_ne c]) k hk, mul_zero]
  have K (c k) (hk : k ∈ MaximalCompactGL ℝ n) : TupleInverseContraction h c k = (if c = q.b then 1 else 0) * g k := by
    rw [H_K (TupleInverseContraction h) c hk, hh_HH_cancel, ← orth hk]
    simp only [Finset.sum_apply, Pi.mul_apply, hK _ k hk, Finset.sum_mul, mul_assoc]
  have P (c) (z : ∀ d < c, TupleInverseContraction h d = 0) : TupleInverseContraction h c ∈ PrincipalSeriesSubmodule₂ (ch (Function.update e c (e c + 1)) (Function.update u c (u c - 1))) :=
    ⟨smoothG_of_mem_TT gk m _, TT_fin gk m _, TT_eqv PD_le_PR m _ z⟩
  have z : ∀ c < q.b, TupleInverseContraction h c = 0 := fun c => by
    induction c using WellFoundedLT.induction with
    | ind c ih => exact fun l => K_ext (P c fun d x => ih d x (x.trans l)) (zero_mem _) fun k hk => by rw [K c k hk, if_neg l.ne]; simp
  exact ⟨_, m, z, K_ext (P _ z) hg.1 fun k hk => by rw [K _ k hk]; simp⟩
theorem high (dj : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → AdjacentPairsDisjoint p q) (u : Fin n → ℂ) (N : ℕ) : ∀ r : Fin n → ℕ, ∑ c, r c = N → ∀ e : Fin n → ℕ,
    ∃ f ∈ PrincipalSeriesSubmodule₂ (ch e u), f ≠ 0 ∧ ∀ q ∈ D, ∀ m : ℤ, |m| < r q.b → Van q m f := by
  induction N with
  | zero =>
      intro r s e
      obtain ⟨f, a, b⟩ := (Submodule.ne_bot_iff _).1 (InducedModule.DiscreteSeriesFourierCoeff.principalSeries_ne_bot e u)
      refine ⟨f, a, b, fun q _ m l => ?_⟩
      rw [Finset.sum_eq_zero_iff.1 s _ (Finset.mem_univ _)] at l
      exact absurd l (by simp)
  | succ N ih =>
    intro r s e₁
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s ▸ N.succ_ne_zero : ∑ c, r c ≠ 0)
    let e := Function.update e₁ b (e₁ b + 1)
    have par (c) : Even (e₁ c) ↔ Even (e c + if c = b then 1 else 0) := by
      by_cases x : c = b
      · subst x; simp [e, add_assoc, Nat.even_add]
      · simp [e, x]
    obtain ⟨f, hf, f0, v⟩ := ih (Function.update r b (r b - 1)) (by
      rw [Finset.sum_update_of_mem (Finset.mem_univ _)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), Finset.erase_eq] at s; omega) e
    by_cases ex : ∃ p ∈ D, p.b = b
    swap
    · obtain ⟨f, hf, f0, v⟩ := ih (Function.update r b (r b - 1)) (by
        rw [Finset.sum_update_of_mem (Finset.mem_univ _)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), Finset.erase_eq] at s; omega) e₁
      exact ⟨f, hf, f0, fun q hq m l => v q hq m (by rwa [Function.update_of_ne fun x => ex ⟨q, hq, x⟩])⟩
    obtain ⟨p, hp, rfl⟩ := ex
    choose g hg gK using fun j => extRow p.b j u par hf
    let e' : Fin n → ℕ := fun c => if c = p.a ∨ c = p.b then e c + 1 else e c
    have sy : AdjacentFourierRelation p e' e fun m => (m.sign : ℂ) := ⟨fun i x y => by simp [e', x, y], by simp only [e']; grind, fun m => by
      rw [Odd.neg_one_pow (by simp only [e']; grind)]; simp⟩
    obtain ⟨h, hh, gr, cm⟩ := ex_Gr (u := u) LocalHarmonicAnalysis.Lr.ext sy hf
    choose g' hg' gK' using fun j => extRow p.a j (e := e₁) u (fun c => by
      have := p.ne
      rw [par]; simp only [e']; grind) hh
    have P (j) : g j + I • g' j ∈ PrincipalSeriesSubmodule₂ (ch e₁ u) := add_mem (hg j) (Submodule.smul_mem _ _ (hg' j))
    have : ∃ j, g j + I • g' j ≠ 0 := by
      by_contra! z
      refine f0 (K_ext hf (zero_mem _) fun k hk => ?_)
      have o1 := orth hk p.b p.b; have o2 := orth hk p.b p.a
      rw [if_pos rfl] at o1; rw [if_neg p.ne.symm] at o2
      have : ∑ j, row p.b j k * (g j + I • g' j) k = 0 := Finset.sum_eq_zero fun j _ => by rw [z j]; simp
      simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gK _ k hk, gK' _ k hk, mul_add,
        mul_left_comm _ I, Finset.sum_add_distrib, ← Finset.mul_sum] at this
      simp only [← mul_assoc, ← Finset.sum_mul, o1, o2] at this
      simpa using this
    obtain ⟨j, j0⟩ := this
    refine ⟨_, P j, j0, fun q hq m l k hk => ?_⟩
    rw [Fc_add_of_smooth (hg j).1 (smoothG_smul _ (hg' j).1), Fc_const_smul, Fc_congr_on_KK (gK j) m hk, Fc_congr_on_KK (gK' j) m hk]
    by_cases c : q = p
    · subst c
      have v := v q hq
      rw [Function.update_self] at v
      rw [abs_lt] at l
      rw [Fc_row_b_mul q hf.1, Fc_row_a_mul q hh.1, gr _ k hk, gr _ k hk]
      have x : (1 + ((m - 1).sign : ℂ)) * Fc q (m - 1) f k = 0 := by
        by_cases z : m - 1 < 0
        · simp [Int.sign_eq_neg_one_of_neg z]
        · rw [v _ (by rw [abs_lt]; omega) k hk, mul_zero]
      have y : (1 - ((m + 1).sign : ℂ)) * Fc q (m + 1) f k = 0 := by
        by_cases z : 0 < m + 1
        · simp [Int.sign_eq_one_of_pos z]
        · rw [v _ (by rw [abs_lt]; omega) k hk, mul_zero]
      have := I_sq
      grind
    · have d := dj q hq p hp c
      have w := v q hq m (by rwa [Function.update_of_ne d.2.2.2])
      rw [Fc_row_mul_of_ne q j d.2.1.symm d.2.2.2.symm, Fc_row_mul_of_ne q j d.1.symm d.2.2.1.symm, w k hk, cm q m d.cm w k hk]; simp
end InducedModule.CasimirCommutes
end
end
section
open Matrix hiding row
open Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace InducedModule.CasimirCommutes
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc InducedModule.TranslationTuples InducedModule.IsSignStableMul LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
section alg
variable {A : Type} [Ring A] [Algebra ℂ A]
def ad (Ψ : A) : Module.End ℂ A := LinearMap.mulRight ℂ Ψ - LinearMap.mulLeft ℂ Ψ
theorem ad_ap (Ψ T : A) : ad Ψ T = T * Ψ - Ψ * T := rfl
theorem ad_mul (Ψ S T : A) : ad Ψ (S * T) = S * ad Ψ T + ad Ψ S * T := by simp only [ad_ap]; noncomm_ring
def RecursiveShiftedProduct (D : A) (d : ℕ → ℂ) : ℕ → A
  | 0 => 1
  | k + 1 => (D + d k • 1) * RecursiveShiftedProduct D d k
variable {Ψ D B : A}
theorem ad_pow (h : ad Ψ D = B) (h' : ad Ψ B = 0) (z : ℂ) (R : A) (m : ℕ) : (ad Ψ ^ (m + 1)) ((D + z • 1) * R) =
    (D + z • 1) * (ad Ψ ^ (m + 1)) R + ((m : ℂ) + 1) • (B * (ad Ψ ^ m) R) := by
  have h1 : ad Ψ (D + z • 1) = B := by rw [map_add, map_smul, h]; simp [ad_ap]
  induction m with
  | zero => simp only [zero_add, pow_one, pow_zero, ad_mul, h1, Nat.cast_zero, one_smul, Module.End.one_apply]
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, ad_mul, ad_mul, h1, h', zero_mul, add_zero,
      ← Module.End.mul_apply (ad Ψ) (ad Ψ ^ m), ← pow_succ', ← Module.End.mul_apply (ad Ψ), ← pow_succ']
    push_cast; module
theorem ad_pow_RR_eq_factorial_smul (h : ad Ψ D = B) (h' : ad Ψ B = 0) (d) (k : ℕ) : (ad Ψ ^ k) (RecursiveShiftedProduct D d k) = (k.factorial : ℂ) • B ^ k := by
  have z (k : ℕ) : ad Ψ (B ^ k) = 0 := by
    induction k with
    | zero => simp [ad_ap]
    | succ k ih => rw [pow_succ, ad_mul, ih, h']; simp
  induction k with
  | zero => simp [RecursiveShiftedProduct]
  | succ k ih =>
    rw [RecursiveShiftedProduct, ad_pow h h', pow_succ' (ad Ψ), Module.End.mul_apply, ih, map_smul, z, smul_zero, mul_zero, zero_add,
      mul_smul_comm, smul_smul, ← pow_succ', Nat.factorial_succ]
    push_cast; rfl
theorem ad_kill {X : Type} [AddCommGroup X] [Module ℂ X] (Ψ : Module.End ℂ X) (f : X) (m : ℕ) :
    ∀ T : Module.End ℂ X, (∀ j ≤ m, T ((Ψ ^ j) f) = 0) → (ad Ψ ^ m) T f = 0 := by
  induction m with
  | zero => exact fun T h => h 0 le_rfl
  | succ m ih =>
    intro T h
    rw [pow_succ, Module.End.mul_apply]
    refine ih _ fun j l => ?_
    have := h (j + 1) (by omega)
    rw [pow_succ', Module.End.mul_apply] at this
    rw [ad_ap, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, this, h j (by omega), map_zero, sub_zero]
end alg
variable {n : ℕ} {H : Fin n → GLFunction n ℝ}
theorem smoothG_hh (s : ∀ c, SmoothG (H c)) (j) : SmoothG (hh H j) :=
  show ∑ c, H c * en c j ∈ SmS ℝ (Fin n) from (SmS ℝ (Fin n)).sum_mem fun c _ => smoothG_mul (s c) (smoothG_en c j)
theorem hh_lD_single (s : ∀ c, SmoothG (H c)) (a b j : Fin n) : hh (fun c => lD (single a b (1 : ℝ)) (H c)) j =
    LL (single a b (1 : ℝ)) (hh H j) - if b = j then hh H a else 0 := by
  rw [hh_lD_eq_lD_hh_sub s, LL_eq_lD _ (smoothG_hh s j), Finset.sum_eq_single a (fun i _ l => by simp [single_apply, l.symm]) (by simp)]
  by_cases h : b = j <;> simp [single_apply, h]
theorem hh_CC_eq (s : ∀ c, SmoothG (H c)) (j) : hh (fun c => CasimirOperatorGL n (H c)) j =
    CasimirOperatorGL n (hh H j) + (-2 : ℂ) • ∑ b, LL (single j b (1 : ℝ)) (hh H b) + (n : ℂ) • hh H j := by
  have : (fun c => CasimirOperatorGL n (H c)) = ∑ a, ∑ b, fun c => lD (single a b (1 : ℝ)) (lD (single b a (1 : ℝ)) (H c)) := by
    funext c; rw [CC_eq (s c)]; simp only [Finset.sum_apply]
  rw [this]
  simp only [map_sum, Finset.sum_apply, hh_lD_single (fun c => smoothG_lieDerivative (s c) _), hh_lD_single s, map_sub, if_true, apply_ite (LL _), map_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, CasimirOperatorGL, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [Finset.sum_comm (f := fun a b => if a = j then _ else _)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ]
  module
abbrev XX (n : ℕ) := Fin n → SmS ℝ (Fin n)
def dS (X : MM n) : Module.End ℂ (SmS ℝ (Fin n)) := (lL X).codRestrict _ fun f => smoothG_lieDerivative f.2 X
def mS {ψ : GLFunction n ℝ} (s : SmoothG ψ) : Module.End ℂ (SmS ℝ (Fin n)) :=
  (LinearMap.mulLeft ℂ ψ).restrict fun f hf => smoothG_mul s hf
def DerivativeTupleOperator (n : ℕ) : Module.End ℂ (XX n) := LinearMap.pi fun j => (-2 : ℂ) • ∑ b, dS (single j b 1) ∘ₗ LinearMap.proj b
variable {ψ : GLFunction n ℝ} (s : SmoothG ψ)
def DiagonalMulOperator : Module.End ℂ (XX n) := LinearMap.pi fun j => mS s ∘ₗ LinearMap.proj j
def CasimirCrossTermOperator : Module.End ℂ (XX n) := LinearMap.pi fun j => (-2 : ℂ) • ∑ b, mS (smoothG_lieDerivative s (single j b 1)) ∘ₗ LinearMap.proj b
theorem Dm_apply₃ (w : XX n) (j) : (DerivativeTupleOperator n w j).1 = (-2 : ℂ) • ∑ b, lD (single j b (1 : ℝ)) (w b).1 := by
  simp only [DerivativeTupleOperator, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply, Submodule.coe_smul, Submodule.coe_sum]; rfl
theorem Pm_apply_val (w : XX n) (j) : (DiagonalMulOperator s w j).1 = ψ * (w j).1 := rfl
theorem Am_ap (w : XX n) (j) : (CasimirCrossTermOperator s w j).1 = (-2 : ℂ) • ∑ b, lD (single j b (1 : ℝ)) ψ * (w b).1 := by
  simp only [CasimirCrossTermOperator, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply, Submodule.coe_smul, Submodule.coe_sum]; rfl
theorem ad_D : ad (DiagonalMulOperator s) (DerivativeTupleOperator n) = CasimirCrossTermOperator s := by
  refine LinearMap.ext fun w => funext fun j => Subtype.ext ?_
  have l (X) (f : SmS ℝ (Fin n)) : lD X (ψ * f.1) = ψ * lD X f.1 + lD X ψ * f.1 := funext fun g => by
    have := lD_eq_of_hasDerivAt (f := ψ * f.1) ((hasDerivAt_lD_of_smoothG s X g).mul (hasDerivAt_lD_of_smoothG f.2 X g))
    simp only [this, expG_zero, mul_one, Pi.add_apply, Pi.mul_apply]; ring
  simp only [ad_ap, LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, Submodule.coe_sub, Dm_apply₃, Pm_apply_val, Am_ap, l,
    Finset.sum_add_distrib, ← Finset.mul_sum, mul_smul_comm, smul_add, add_sub_cancel_left]
theorem ad_A : ad (DiagonalMulOperator s) (CasimirCrossTermOperator s) = 0 := by
  refine LinearMap.ext fun w => funext fun j => Subtype.ext ?_
  simp only [ad_ap, LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, Submodule.coe_sub, Pm_apply_val, Am_ap,
    mul_smul_comm, Finset.mul_sum, mul_left_comm ψ, sub_self]
  rfl
theorem Am_pow (up : ∀ j b : Fin n, j ≤ b → lD (single j b (1 : ℝ)) ψ 1 = 0)
    (dn : ∀ j b : Fin n, j.val = b + 1 → lD (single j b (1 : ℝ)) ψ 1 ≠ 0) (w : XX n)
    (w0 : ∀ c : Fin n, c.val = 0 → (w c).1 1 ≠ 0) (k : ℕ) :
    ∀ c : Fin n, (c.val < k → ((CasimirCrossTermOperator s ^ k) w c).1 1 = 0) ∧ (c.val = k → ((CasimirCrossTermOperator s ^ k) w c).1 1 ≠ 0) := by
  induction k with
  | zero => exact fun c => ⟨fun l => absurd l (by omega), w0 c⟩
  | succ k ih =>
    intro c
    rw [pow_succ', Module.End.mul_apply, Am_ap]
    simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul]
    have z (b : Fin n) (h : c ≤ b ∨ b.val < k) : lD (single c b (1 : ℝ)) ψ 1 * ((CasimirCrossTermOperator s ^ k) w b).1 1 = 0 := by
      rcases h with h | h
      · rw [up c b h, zero_mul]
      · rw [(ih b).1 h, mul_zero]
    refine ⟨fun l => by rw [Finset.sum_eq_zero fun b _ => z b (by rw [Fin.le_def]; omega), mul_zero], fun l => ?_⟩
    rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin n) (fun b _ x => z b (by
      rw [Fin.le_def]; have : b.val ≠ k := fun y => x (Fin.ext y); omega)) (by simp)]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (dn _ _ l) ((ih _).2 rfl))
end InducedModule.CasimirCommutes
end
end
section
open Matrix hiding row
open Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace InducedModule.CasimirCommutes
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc InducedModule.TranslationTuples InducedModule.IsSignStableMul LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
variable {n : ℕ} {e : Fin (n + 1) → ℕ} {u : Fin (n + 1) → ℂ} {D : Set (Adj (n + 1))} {κ : Adj (n + 1) → ℕ}
theorem ext2 {f} (hf : f ∈ PrincipalSeriesSubmodule₂ (ch e u)) : ∃ f' ∈ PrincipalSeriesSubmodule₂ (ch e u), ∀ k ∈ MaximalCompactGL ℝ (n + 1),
    f' k = (∑ i : Fin n, row i.castSucc i.castSucc * (row i.castSucc i.succ * f)) k := by
  have x (a j j' : Fin (n + 1)) : ∃ g ∈ PrincipalSeriesSubmodule₂ (ch e u), ∀ k ∈ MaximalCompactGL ℝ (n + 1), g k = (row a j * (row a j' * f)) k := by
    obtain ⟨g₁, h₁, k₁⟩ := extRow a j' (e := Function.update e a (e a + 1)) u (fun c => by
      by_cases x : c = a
      · subst x; simp
      · simp [x]) hf
    obtain ⟨g₂, h₂, k₂⟩ := extRow a j (e := e) u (fun c => by
      by_cases x : c = a
      · subst x; simp [add_assoc, Nat.even_add]
      · simp [x]) h₁
    exact ⟨g₂, h₂, fun k hk => by rw [k₂ k hk, Pi.mul_apply, k₁ k hk]; rfl⟩
  choose g hg gK using x
  exact ⟨∑ i : Fin n, g i.castSucc i.castSucc i.succ, Submodule.sum_mem _ fun i _ => hg _ _ _, fun k hk => by
    simp only [Finset.sum_apply, gK _ _ _ k hk]⟩
theorem cB_ch_neg_rhoB_eq_one {b : G ℝ (n + 1)} (hb : b.val.BlockTriangular id) : cB (ch (fun _ => 0) fun c => -rhoB (n + 1) c) b = 1 :=
  Finset.prod_eq_one fun a _ => by
    have : ((|b.val a a| : ℝ) : ℂ) ≠ 0 := by simpa using tri_ne hb a
    simp only [ch, chR, pow_zero, one_mul, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs]
    rw [← cpow_add _ _ this]; simp
theorem exψ (n : ℕ) : ∃ ψ : GLFunction (n + 1) ℝ, SmoothG ψ ∧ (∀ j b : Fin (n + 1), j ≤ b → lD (single j b (1 : ℝ)) ψ 1 = 0) ∧
    (∀ j b : Fin (n + 1), j.val = b + 1 → lD (single j b (1 : ℝ)) ψ 1 ≠ 0) ∧ ∀ e u, ∀ f ∈ PrincipalSeriesSubmodule₂ (ch e u), ψ * f ∈ PrincipalSeriesSubmodule₂ (ch e u) ∧
      ∀ k ∈ MaximalCompactGL ℝ (n + 1), (ψ * f) k = (∑ i : Fin n, row i.castSucc i.castSucc * (row i.castSucc i.succ * f)) k := by
  have one : (1 : GLFunction (n + 1) ℝ) ∈ PrincipalSeriesSubmodule₂ (ch (fun _ => 0) fun c => -rhoB (n + 1) c) :=
    ⟨smoothG_const 1, AutomorphicRepresentationsGL.BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem (Submodule.span ℂ {1}) fun k _ => Submodule.subset_span rfl, fun b g hb => by
      have := cB_ch_neg_rhoB_eq_one hb
      rw [cB] at this; rw [this]; simp⟩
  obtain ⟨ψ, hψ, K⟩ := ext2 one
  have up (j b : Fin (n + 1)) (l : j ≤ b) : lD (single j b (1 : ℝ)) ψ 1 = 0 := by
    rw [InducedModule.CasimirScalarAction.lieDeriv_blockTriangular_one hψ.2.2 (InducedModule.CasimirScalarAction.tri_single l)]; simp
  refine ⟨ψ, hψ.1, up, fun j b l => ?_, fun e u f hf => ?_⟩
  · have a := (lX hψ.1).map_add (single j b (1 : ℝ) - single b j 1) (single b j 1)
    rw [sub_add_cancel] at a
    have a' : lD (single j b (1 : ℝ)) ψ 1 = lD (single j b (1 : ℝ) - single b j 1) ψ 1 + lD (single b j (1 : ℝ)) ψ 1 := congrFun a 1
    have sk := skew_K (Z := single j b (1 : ℝ) - single b j 1) (by simp)
    have d := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin n) _ =>
      (row_der i.castSucc i.castSucc (single j b (1 : ℝ) - single b j 1) 1).fun_mul
        (row_der i.castSucc i.succ (single j b (1 : ℝ) - single b j 1) 1)
    rw [a', up b j (by rw [Fin.le_def]; omega), add_zero, lD_eq_of_hasDerivAt (f := ψ) (d.congr_of_eventuallyEq (.of_forall fun t => by
      simp only [one_mul, K _ (sk t), Finset.sum_apply, Pi.mul_apply, Pi.one_apply, mul_one]))]
    obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin n, b = i.castSucc ∧ j = i.succ :=
      ⟨⟨b, by omega⟩, Fin.ext rfl, Fin.ext l⟩
    have r (a c : Fin (n + 1)) : row a c 1 = if a = c then 1 else 0 := by
      simp only [row, Units.val_one, one_apply]; split_ifs <;> simp
    have ne (c : Fin n) : c.castSucc ≠ c.succ := (Fin.castSucc_lt_succ).ne
    simp only [expG_zero, mul_one, r, if_neg (ne _), if_true, mul_zero, zero_add, one_mul, mul_ite, Finset.sum_ite_eq,
      Finset.mem_univ]
    rw [Finset.sum_eq_single i (fun c _ x => ?_) (by simp)]
    · simp [single_apply, (ne i).symm]
    · have : c.val ≠ i.val := fun y => x (Fin.ext y)
      simp only [Matrix.sub_apply, single_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      rw [if_neg (by omega), if_neg (by omega)]; simp
  · have kk (k) (hk : k ∈ MaximalCompactGL ℝ (n + 1)) :
        (ψ * f) k = (∑ i : Fin n, row i.castSucc i.castSucc * (row i.castSucc i.succ * f)) k := by
      simp only [K k hk, Finset.sum_apply, Pi.mul_apply, Pi.one_apply, mul_one, Finset.sum_mul, mul_assoc]
    obtain ⟨f', hf', K'⟩ := ext2 hf
    have : ψ * f = f' := funext fun g => by
      obtain ⟨b, k, hk, hb, rfl⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ g
      have := cB_ch_neg_rhoB_eq_one hb
      rw [cB] at this
      rw [hf'.2.2 b k hb, K' k hk, ← kk k hk, Pi.mul_apply, Pi.mul_apply, hψ.2.2 b k hb, this, hf.2.2 b k hb]; ring
    exact ⟨this ▸ hf', kk⟩
theorem link (g : Good e u D κ) (c : ℕ → ℂ) {γ : ℂ} (hγ : ∀ f ∈ PD e u D κ, CasimirOperatorGL (n + 1) f = γ • f)
    (hQ : ∀ H ∈ TT (PD e u D κ), ∀ k, (fun a => ShiftedOperatorProduct (n + 1) c k (H a)) ∈ TT (PD e u D κ))
    (w : XX (n + 1)) (hw : ∀ j, (w j).1 ∈ PD e u D κ) (k : ℕ) (j) :
    hh (fun a => ShiftedOperatorProduct (n + 1) c k (TupleInverseContraction (fun j => (w j).1) a)) j = (RecursiveShiftedProduct (DerivativeTupleOperator (n + 1)) (fun k => γ + (n + 1 : ℕ) - c k) k w j).1 := by
  have m : TupleInverseContraction (fun j => (w j).1) ∈ TT (PD e u D κ) := mem_TT.2 (by rw [hh_HH_cancel]; exact hw)
  induction k generalizing j with
  | zero => exact congrFun (hh_HH_cancel _) j
  | succ k ih =>
    have t := hQ _ m k
    have : (fun a => ShiftedOperatorProduct (n + 1) c (k + 1) (TupleInverseContraction (fun j => (w j).1) a)) = (fun a => CasimirOperatorGL (n + 1) (ShiftedOperatorProduct (n + 1) c k (TupleInverseContraction (fun j => (w j).1) a))) -
      c k • fun a => ShiftedOperatorProduct (n + 1) c k (TupleInverseContraction (fun j => (w j).1) a) := rfl
    rw [this, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, hh_CC_eq (smoothG_of_mem_TT (isGK_PD g) t), hγ _ (mem_TT.1 t j), RecursiveShiftedProduct,
      Module.End.mul_apply, LinearMap.add_apply, Pi.add_apply, Submodule.coe_add, Dm_apply₃]
    have L (X) (f : SmS ℝ (Fin (n + 1))) : TranslationTuples.LL X f.1 = lD X f.1 := LL_eq_lD X f.2
    simp only [ih, L, LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, Submodule.coe_smul]
    module
theorem jet (g : Good e u D κ) (dj : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → AdjacentPairsDisjoint p q) (c : ℕ → ℂ) {γ : ℂ}
    (hγ : ∀ f ∈ PD e u D κ, CasimirOperatorGL (n + 1) f = γ • f)
    (hQ : ∀ H ∈ TT (PD e u D κ), ∀ k, (fun a => ShiftedOperatorProduct (n + 1) c k (H a)) ∈ TT (PD e u D κ))
    (z : ∀ H ∈ TT (PD e u D κ), (fun a => ShiftedOperatorProduct (n + 1) c n (H a)) = 0) : False := by
  obtain ⟨ψ, s, up, dn, mu⟩ := exψ n
  obtain ⟨f₀, hf₀, f0, v₀⟩ := high dj u _ (fun b => if h : ∃ q ∈ D, q.b = b then κ h.choose + 2 * n + 1 else 0) rfl e
  obtain ⟨y, hk⟩ : ∃ k ∈ MaximalCompactGL ℝ (n + 1), f₀ k ≠ 0 := by
    by_contra! x
    exact f0 (K_ext hf₀ (zero_mem _) x)
  let f := rt y f₀
  have hf : f ∈ PrincipalSeriesSubmodule₂ (ch e u) := rightTranslate_mem_principalSeriesKFinite hf₀ hk.1
  have v (q) (hq : q ∈ D) (m : ℤ) (l : |m| ≤ (κ q + 2 * n : ℕ)) : Van q m f := fun x hx => by
    have h : ∃ p ∈ D, p.b = q.b := ⟨q, hq, rfl⟩
    have : h.choose = q := by_contra fun x => (dj _ h.choose_spec.1 q hq x).2.2.2 h.choose_spec.2
    simpa only [f, Fc, rt, mul_assoc] using v₀ q hq m (by simp only [dif_pos h, this]; omega) _ (mul_mem hx hk.1)
  let w : XX (n + 1) := fun _ => ⟨f, hf.1⟩
  have P (i : ℕ) (l : i ≤ n) (j) : ((DiagonalMulOperator s ^ i) w j).1 ∈ PrincipalSeriesSubmodule₂ (ch e u) ∧
      ∀ q ∈ D, ∀ m : ℤ, |m| ≤ (κ q + 2 * (n - i) : ℕ) → Van q m ((DiagonalMulOperator s ^ i) w j).1 := by
    induction i with
    | zero => exact ⟨hf, v⟩
    | succ i ih =>
      obtain ⟨a, b⟩ := ih (by omega)
      rw [pow_succ', Module.End.mul_apply, Pm_apply_val]
      refine ⟨(mu e u _ a).1, fun q hq m x k hk => ?_⟩
      rw [Fc_congr_on_KK (mu e u _ a).2 m hk]
      simp only [Fc, Finset.sum_apply]
      rw [FI_finset_sum _ fun i _ => sl_cont q (smoothG_mul (smoothG_row _ _) (smoothG_mul (smoothG_row _ _) a.1)) k]
      exact Finset.sum_eq_zero fun i' _ => shift q (smoothG_mul (smoothG_row _ _) a.1)
        (fun m x => shift q a.1 (fun m x => b q hq m (by omega)) _ _ m x) _ _ m x k hk
  have kill := ad_kill (DiagonalMulOperator s) w n (RecursiveShiftedProduct (DerivativeTupleOperator (n + 1)) (fun k => γ + (n + 1 : ℕ) - c k) n) fun i l => funext fun j => Subtype.ext (by
    have hw (j) : ((DiagonalMulOperator s ^ i) w j).1 ∈ PD e u D κ := ⟨(P i l j).1, fun q hq m x => (P i l j).2 q hq m (by omega)⟩
    rw [← link g c hγ hQ _ hw, z _ (mem_TT.2 (by rw [hh_HH_cancel]; exact hw)), map_zero]; rfl)
  rw [ad_pow_RR_eq_factorial_smul (ad_D s) (ad_A s), LinearMap.smul_apply, smul_eq_zero] at kill
  refine (Am_pow s up dn w (fun _ _ => by simpa [w, f, rt] using hk.2) n (Fin.last n)).2 rfl ?_
  rw [kill.resolve_left (by exact_mod_cast n.factorial_ne_zero)]; rfl
end InducedModule.CasimirCommutes
end
end
section
open Matrix hiding row
open Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace InducedModule.CasimirCommutes
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc InducedModule.TranslationTuples InducedModule.IsSignStableMul LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
theorem factor {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (U : Submodule ℂ V) (φ p : V →ₗ[ℂ] W)
    (h : ∀ x ∈ U, φ x = 0 → p x = 0) : ∃ T : W →ₗ[ℂ] W, ∀ x ∈ U, T (φ x) = p x := by
  obtain ⟨s, hs⟩ := (φ ∘ₗ U.subtype).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨T, hT⟩ := (p ∘ₗ U.subtype ∘ₗ s).exists_extend
  refine ⟨T, fun x hx => ?_⟩
  let y : LinearMap.range (φ ∘ₗ U.subtype) := ⟨φ x, ⟨x, hx⟩, rfl⟩
  have a : T (φ x) = p (s y) := LinearMap.congr_fun hT y
  have b : φ (s y) = φ x := congrArg Subtype.val (LinearMap.congr_fun hs y)
  have := h (s y - x) (sub_mem (s y).2 hx) (by rw [map_sub, b, sub_self])
  rwa [map_sub, sub_eq_zero, ← a] at this
theorem QQ_CC_comm {n : ℕ} (c) (f : GLFunction n ℝ) (k) : ShiftedOperatorProduct n c k (CasimirOperatorGL n f) = CasimirOperatorGL n (ShiftedOperatorProduct n c k f) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [ShiftedOperatorProduct, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, ih, map_sub, map_smul]
end InducedModule.CasimirCommutes
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc InducedModule.TranslationTuples InducedModule.IsSignStableMul LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D InducedModule.CasimirCommutes
theorem repeatedDiscreteSeriesImage_holds : RepeatedDiscreteSeriesImage := fun n e u D κ g k0 dj hu => by
  obtain ⟨c₀, hc₀⟩ := casimirScalarAction_holds (n + 1)
  let c : ℕ → ℂ := fun k => ∑ b, u b ^ 2 - 2 * (if h : k < n + 1 then u ⟨k, h⟩ else 0) + 1 + c₀
  have hc : ∀ (a : Fin (n + 1)) f, SmoothG f →
      Eqv (ch (Function.update e a (e a + 1)) (Function.update u a (u a - 1))) f → CasimirOperatorGL (n + 1) f = c a • f := fun a f s q => by
    rw [CC_eq s, hc₀ _ _ f s q, sum_update_sub_one_sq]
    simp only [c, dif_pos a.2]
  have gk := isGK_PD g
  let p : (Fin (n + 1) → GLFunction (n + 1) ℝ) →ₗ[ℂ] GLFunction (n + 1) ℝ := ShiftedOperatorProduct (n + 1) c n ∘ₗ LinearMap.proj (Fin.last n)
  have pa (H) : p H = ShiftedOperatorProduct (n + 1) c n (H (Fin.last n)) := rfl
  have key (N) (le : N ≤ PrincipalSeriesSubmodule₂ (ch e u)) (gN : IsGK N) (H) (m : H ∈ TranslationTuples.TT N) :
      p H ∈ PrincipalSeriesSubmodule₂ (ch (eDn e) (lowerLastExponent u)) ∧ ∀ j, lastRow j * p H ∈ N := by
    obtain ⟨a, z⟩ := QQ_mem_TT_and_eq_zero_of_lt hc le gN m n
    refine ⟨⟨smoothG_of_mem_TT gN a _, TT_fin gN a _, TT_eqv le a (Fin.last n) fun d l => z d l⟩, fun j => ?_⟩
    have := mem_TT.1 a j
    rwa [hh_eq_lastRow_mul_last z] at this
  have prt (H) (m : H ∈ TranslationTuples.TT (PD e u D κ)) (k) : p (fun a => rt k (H a)) = rt k (p H) := QQ_rt_comm c (smoothG_of_mem_TT gk m _) k n
  have plD (H) (m : H ∈ TranslationTuples.TT (PD e u D κ)) (X) : p (fun a => lD X (H a)) = lD X (p H) := QQ_lD_comm c (smoothG_of_mem_TT gk m _) X n
  refine ⟨(TranslationTuples.TT (PD e u D κ)).map p, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨H, m, rfl⟩
    obtain ⟨a, b⟩ := key _ PD_le_PR gk H m
    exact ((principalSeriesMultipliers_holds n e u D κ g k0 dj).2.1 _ a).2 b
  · rintro _ ⟨H, m, rfl⟩
    obtain ⟨a, b⟩ := key _ PD_le_PR gk H m
    exact ⟨a.1, a.2.1, fun k hk => ⟨_, rt_mem_TT gk m hk, prt H m k⟩, fun X => ⟨_, lD_mem_TT gk m X, plD H m X⟩⟩
  · rintro N₁ l₁ N₂ l₂ g₁ g₂ s _ ⟨H, m, rfl⟩
    choose h₁ a₁ h₂ a₂ a using fun j => Submodule.mem_sup.1 (s ▸ mem_TT.1 m j : hh H j ∈ N₁ ⊔ N₂)
    obtain ⟨x₁, y₁⟩ := key _ (l₁.trans PD_le_PR) g₁ (TranslationTuples.TupleInverseContraction h₁) (mem_TT.2 (by rw [hh_HH_cancel]; exact a₁))
    obtain ⟨x₂, y₂⟩ := key _ (l₂.trans PD_le_PR) g₂ (TranslationTuples.TupleInverseContraction h₂) (mem_TT.2 (by rw [hh_HH_cancel]; exact a₂))
    refine ⟨_, x₁, _, x₂, ?_, fun j => ⟨y₁ j, y₂ j⟩⟩
    rw [← map_add, ← map_add, show h₁ + h₂ = hh H from funext a, HH_hh_cancel]
  let Z : ℕ → Prop := fun k => ∀ H ∈ TranslationTuples.TT (PD e u D κ), (∀ a : Fin (n + 1), a.val < k → H a = 0) → p H = 0
  have z0 : ¬ Z 0 := fun z => jet g dj c (γ := ∑ a, u a ^ 2 + c₀) (fun f hf => by rw [CC_eq hf.1.1, hc₀ _ _ f hf.1.1 hf.1.2.2])
    (fun H m k => (QQ_mem_TT_and_eq_zero_of_lt hc PD_le_PR gk m k).1) fun H m => funext fun a => by
      induction a using Fin.lastCases with
      | last => exact z H m fun a l => absurd l (Nat.not_lt_zero _)
      | cast a => exact (QQ_mem_TT_and_eq_zero_of_lt hc PD_le_PR gk m n).2 _ a.2
  have z1 : Z (n + 1) := fun H _ z => by rw [pa, z _ (Fin.last n).2, map_zero]
  obtain ⟨a, na, za⟩ : ∃ a : Fin (n + 1), ¬ Z a ∧ Z (a + 1) := by
    by_contra! x
    have (k) (l : k ≤ n + 1) : ¬ Z k := by
      induction k with
      | zero => exact z0
      | succ k ih => exact x ⟨k, l⟩ (ih (by omega))
    exact this _ le_rfl z1
  let U : Submodule ℂ (Fin (n + 1) → GLFunction (n + 1) ℝ) := TranslationTuples.TT (PD e u D κ) ⊓ Submodule.pi {d | d < a} fun _ => ⊥
  have mU (H) : H ∈ U ↔ H ∈ TranslationTuples.TT (PD e u D κ) ∧ ∀ d < a, H d = 0 := by simp [U, Submodule.mem_pi]
  have kr (H) (m : H ∈ U) (z : H a = 0) : p H = 0 := za H ((mU H).1 m).1 fun d l => by
    rcases (show d ≤ a from Nat.lt_succ_iff.1 l).eq_or_lt with x | x
    · rw [x, z]
    · exact ((mU H).1 m).2 d x
  obtain ⟨T, hT⟩ := factor U (LinearMap.proj a) p kr
  simp only [Z, not_forall] at na
  obtain ⟨H, m, z, ne⟩ := na
  obtain ⟨q, hq, rfl⟩ := hu a (by
    have e1 := kr ((fun d => CasimirOperatorGL (n + 1) (H d)) - c a • H) ((mU _).2 ⟨sub_mem (TT_CC gk m) (Submodule.smul_mem _ _ m),
      fun d l => by simp [z d l]⟩) (sub_eq_zero.2 (hc a _ (smoothG_of_mem_TT gk m a) (TT_eqv PD_le_PR m a z)))
    obtain ⟨x, -⟩ := key _ PD_le_PR gk H m
    rw [map_sub, map_smul, pa fun d => _, QQ_CC_comm, ← pa, hc (Fin.last n) _ x.1 x.2.2, ← sub_smul, smul_eq_zero] at e1
    have e2 := e1.resolve_right ne
    simp only [c, dif_pos (Fin.last n).2, dif_pos a.2, Fin.eta] at e2
    linear_combination e2 / 2) 
  refine ⟨q, hq, ?_, T, ⟨H q.b, into g k0 dj hq m z, ?_⟩, fun f hf => ?_⟩
  · have e1 := kr ((fun d => CasimirOperatorGL (n + 1) (H d)) - c q.b • H) ((mU _).2 ⟨sub_mem (TT_CC gk m) (Submodule.smul_mem _ _ m),
      fun d l => by simp [z d l]⟩) (sub_eq_zero.2 (hc _ _ (smoothG_of_mem_TT gk m _) (TT_eqv PD_le_PR m _ z)))
    obtain ⟨x, -⟩ := key _ PD_le_PR gk H m
    rw [map_sub, map_smul, pa fun d => _, QQ_CC_comm, ← pa, hc (Fin.last n) _ x.1 x.2.2, ← sub_smul, smul_eq_zero] at e1
    have e2 := e1.resolve_right ne
    simp only [c, dif_pos (Fin.last n).2, dif_pos q.b.2, Fin.eta] at e2
    linear_combination e2 / 2
  · exact fun x => ne ((hT H ((mU H).2 ⟨m, z⟩)).symm.trans x)
  obtain ⟨F, mF, zF, rfl⟩ := onto g dj hq hf
  have t : T (F q.b) = p F := hT F ((mU F).2 ⟨mF, zF⟩)
  refine ⟨⟨F, mF, t.symm⟩, fun k hk => ?_, fun X => ?_⟩
  · have : T (rt k (F q.b)) = _ := hT (fun d => rt k (F d)) ((mU _).2 ⟨rt_mem_TT gk mF hk, fun d l => by simp only [zF d l]; rfl⟩)
    rw [this, t, prt F mF]; exact (Submodule.mem_bot ℂ).2 (sub_self _)
  · have : T (lD X (F q.b)) = _ := hT (fun d => lD X (F d)) ((mU _).2 ⟨lD_mem_TT gk mF X, fun d l => by
      simp only [zF d l, ← LL_eq_lD X (zero_mem (SmS ℝ (Fin (n + 1)))), map_zero]⟩)
    rw [this, t, plD F mF]; exact (Submodule.mem_bot ℂ).2 (sub_self _)
end InducedModule
end
end
