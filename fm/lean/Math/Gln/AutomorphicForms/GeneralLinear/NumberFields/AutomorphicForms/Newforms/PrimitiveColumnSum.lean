import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.ColumnCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.LaurentCoefficients

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction (LocalMatrixIntegral restrictToDetValuation)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral (norm_matrix_le_iff_entries)
open Fin (last)
namespace ColSum
open Ops
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}
variable [AdeleTopologyProperties k] {F : CuspEigenformOfRank k m} {L : Loc F v} (B : L.Base) {l : ℕ} {φ : G k (m + 1) → ℂ} {S : Finset (KO v (m + 1))}

theorem R_mul (x y) (φ : G k (m + 1) → ℂ) : R v (x * y) φ = R v x (R v y φ) := funext fun g => by simp [R, mul_assoc]
theorem neg_mem_integralGL {κ : GL (Fin (m + 1)) (kv v)} (h : κ ∈ KO v (m + 1)) : -κ ∈ KO v (m + 1) :=
  mem_integralGL_of_norm_le_one₂ ((norm_matrix_le_iff_entries _ _ zero_le_one).2 fun a b => (norm_neg _).trans_le (ent h a b)) (by simp [det_neg, (order_det_and_norm_det_of_mem_integralGL h).2])

variable (L l φ S) in
def hat (r : Fin (m + 1) → kv v) := ∑ b ∈ S, χ L l (r ⬝ᵥ c b.1.val) • R v (b.1 * L.g₀ l) φ

theorem T_sum (O : L.Ops) (hφ : F.V φ) {ι : Type} (s : Finset ι) (b : ι → ℂ) (Ψ : ι → _) (h : ∀ i, Ψ i ∈ TsF (kv v) (m + 1)) :
    L.T (∑ i ∈ s, b i • Ψ i) 0 φ = ∑ i ∈ s, b i • L.T (Ψ i) 0 φ := by
  induction s using Finset.induction_on with
  | empty => have z := (NewformZetaDegree.Y_lin L O ∅ b Ψ h).1; simpa using (O.lin _ z _ z φ φ 0 1 hφ hφ).2.1
  | insert i s hi ih => simp only [Finset.sum_insert hi, (O.lin _ (h i) _ (NewformZetaDegree.Y_lin L O s b Ψ h).1 φ φ 0 _ hφ hφ).2.1, ih]

variable (fx : Fix v l φ) (hS : ∀ κ : KO v (m + 1), ∃! b, b ∈ S ∧ ‖c κ.1.val - c b.1.val‖ ≤ ‖L.ϖ.val ^ l‖)
include B fx
theorem R_eq (κ b : KO v (m + 1)) (h : ‖c κ.1.val - c b.1.val‖ ≤ ‖L.ϖ.val ^ l‖) : R v (κ.1 * L.g₀ l) φ = R v (b.1 * L.g₀ l) φ := by
  obtain ⟨h1, h2⟩ := (cell B l b.2 κ.1.val).2 ⟨ent κ.2, h⟩
  have := (B.fix _ _).1 fx ((b.1 * L.g₀ l)⁻¹ * κ.1 * L.g₀ l) (mem_integralGL_of_norm_le_one₂ ((norm_matrix_le_iff_entries _ _ zero_le_one).2 h1) (by
    rw [_root_.mul_inv_rev, mul_assoc _ _ κ.1, Units.val_mul, Units.val_mul, det_units_conj']; exact (order_det_and_norm_det_of_mem_integralGL (b⁻¹ * κ).2).2)) h2
  funext g
  rw [R, R, ← this (g * finitePlaceEmbedding v (b.1 * _)), mul_assoc g, ← map_mul, mul_assoc _ κ.1, mul_inv_cancel_left]

include hS
theorem R_hat {κ} (hκ : κ ∈ KO v (m + 1)) {r r'} (hr : ‖r‖ ≤ 1) (h : ‖r ᵥ* κ.val - r'‖ ≤ ‖L.ϖ.val ^ l‖) : R v κ (hat L l φ S r') = hat L l φ S r := by
  refine (map_sum (RightTranslationMap₃ κ) _ _).trans (perm (fun a b => ‖c (κ * a.1).val - c b.1.val‖ ≤ ‖L.ϖ.val ^ l‖) (fun a _ => hS ⟨κ * a.1, mul_mem hκ a.2⟩)
    (fun b _ => (existsUnique_congr fun a => ?_).1 (hS ⟨κ⁻¹ * b.1, mul_mem (inv_mem hκ) b.2⟩)) fun a _ b _ e => ?_)
  · rw [← mv_eq hκ, mulVec_sub, ← c_mul, ← c_mul, ← Units.val_mul, norm_sub_rev, mul_inv_cancel_left, Units.val_mul]
  · rw [map_smul, ← R_eq B fx ⟨κ * a.1, mul_mem hκ a.2⟩ b e, χ_eq l (x := r ⬝ᵥ _) (y := r' ⬝ᵥ c a.1.val), mul_assoc κ, R_mul κ]
    · rfl
    rw [show r ⬝ᵥ c b.1.val - r' ⬝ᵥ c a.1.val = (r ᵥ* κ.val - r') ⬝ᵥ c a.1.val + r ⬝ᵥ (c b.1.val - c (κ * a.1).val) by
      rw [Units.val_mul, c_mul, sub_dotProduct, dotProduct_sub, dotProduct_mulVec]; ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((dot _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (c_le a.2)).trans h))
      ((dot _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hr).trans ((norm_sub_rev _ _).trans_le e))))

theorem norm_hat (hφ : F.V φ) (h0 : ∀ l' < l, ∀ ψ, F.V ψ → Fix v l' ψ → ψ = 0) : F.V (hat L l φ S (Pi.single (last m) 1)) ∧
    TranslatedInnerProduct (hat L l φ S (Pi.single (last m) 1)) (hat L l φ S (Pi.single (last m) 1)) 1 = (q v : ℂ) ^ (l * (m + 1)) * TranslatedInnerProduct φ φ 1 := by
  obtain ⟨U, -, hU⟩ := B.sub
  obtain ⟨I, hI⟩ := B.inner
  obtain ⟨P, p, u, o⟩ := res B l
  have V : ∀ r, F.V (hat L l φ S r) := fun r => (hU _).1 (U.sum_mem fun b _ => U.smul_mem _ ((hU _).2 (V_R B hφ _)))
  have tk := @GindikinKarpelevichZonalFunction.transposeInverse_mem_integralGL₂ k _ _ v (m + 1) adelicAnalysis_aux_three_holds
  have tv : ∀ (κ : GL (Fin (m + 1)) (kv v)) r, r ᵥ* (transposeInverse₃ κ).val = κ⁻¹.val *ᵥ r := fun κ r => vecMul_transpose _ _
  have n1 : ∀ a b : KO v (m + 1), ‖c a.1.val - c b.1.val‖ ≤ 1 := fun a b => by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (c_le a.2) (by rw [norm_neg]; exact c_le b.2))
  have e1 : ∑ r ∈ P, I (hat L l φ S r) (hat L l φ S r) = ∑ b ∈ S, (q v : ℂ) ^ (l * (m + 1)) * TranslatedInnerProduct φ φ 1 := by
    simp only [hat, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [Finset.mul_sum, ← mul_assoc]
    simp only [mul_comm (conj _), χ_conj, ← dotProduct_sub]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, o _ (n1 _ _)]
    rw [Finset.sum_eq_single b (fun a ha n => by rw [ite_eq_right fun h => n ((hS a).unique ⟨ha, by simp⟩ ⟨hb, h⟩), zero_mul]) (absurd hb ·),
      ite_eq_left (by simp), hI _ _ (V_R B hφ _) (V_R B hφ _), (B.herm _ _ hφ hφ).2]
  have z : ∀ r ∈ P, I (hat L l φ S r) (hat L l φ S r) ≠ 0 → ∃ b ∈ S, ‖c b.1.val - r‖ ≤ ‖L.ϖ.val ^ l‖ := fun r hr n => by
    obtain ⟨κ, hκ, s, hs, s1, e⟩ := col r
    obtain ⟨b, hb, -⟩ := hS ⟨κ, hκ⟩
    refine ⟨b, hb.1, ?_⟩
    obtain h | h := (p r hr).eq_or_lt
    · rw [e, s1 h, one_smul, norm_sub_rev]; exact hb.2
    obtain _ | l := l
    · rw [pow_zero, norm_one, sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (c_le b.2) (by rw [norm_neg]; exact h.le))
    refine absurd ?_ n
    rw [← R_hat B fx hS (tk _ hκ) h.le (r' := s • Pi.single (last m) 1) (by rw [tv, e, mulVec_smul, c_inv, sub_self, norm_zero]; positivity),
      h0 l l.lt_succ_self _ (V _) ((B.fix _ _).2 fun y hy hy' => congrFun (R_hat B fx hS hy (by simp [norm_smul, Pi.norm_single, hs, h.le]) ?_))]
    · exact (I _).map_zero
    rw [smul_vecMul, ← smul_sub, norm_smul, pow_succ', norm_mul]
    refine mul_le_mul (small B (hs.trans_lt h)) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_) (norm_nonneg _) (norm_nonneg _)
    simpa [Pi.single_apply] using hy' j
  refine ⟨V _, ?_⟩
  rw [← Finset.sum_filter_of_ne z, ← perm (S := S) (fun b r => ‖c b.1.val - r‖ ≤ ‖L.ϖ.val ^ l‖)
    (f := fun _ => TranslatedInnerProduct (hat L l φ S (Pi.single (last m) 1)) (hat L l φ S (Pi.single (last m) 1)) 1)
    (fun b hb => (existsUnique_congr fun r => ⟨fun h => ⟨Finset.mem_filter.2 ⟨h.1, b, hb, h.2⟩, h.2⟩, fun h => ⟨(Finset.mem_filter.1 h.1).1, h.2⟩⟩).1 (u _ (c_le b.2)))
    (fun r hr => let ⟨b, hb⟩ := (Finset.mem_filter.1 hr).2; ⟨b, hb, fun a ha => (hS a).unique ⟨ha.1, by simp⟩ ⟨hb.1, by
      rw [← sub_add_sub_cancel _ r]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 ((norm_sub_rev _ _).trans_le hb.2))⟩⟩)
    fun b _ r hr e => by
      rw [hI _ _ (V _) (V _), ← R_hat B fx hS (tk _ b.2) (p r (Finset.mem_filter.1 hr).1) (r' := Pi.single (last m) 1)
        (by rwa [tv, ← c_inv b.1, ← mulVec_sub, mv_eq (inv_mem b.2), norm_sub_rev]), (B.herm _ _ (V _) (V _)).2]] at e1
  obtain ⟨b, hb, -⟩ := hS 1
  rwa [Finset.sum_const, Finset.sum_const, nsmul_right_inj (Finset.card_ne_zero_of_mem hb.1)] at e1

theorem integral (O : L.Ops) (hφ : F.V φ) {s : ℂ} (hs : R v (-1) φ = s • φ) :
    L.T (fun x => if ‖x‖ ≤ 1 then psi (ev v (1 * L.δ.val * x (last m) (last m) / L.ϖ.val ^ l)) else 0) 0 (R v (L.g₀ l) φ) =
      (L.vol l * s) • hat L l φ S (Pi.single (last m) 1) := by
  have ts := fun Ψ h g => (O.moveY Ψ h φ hφ 1 one_ne_zero g).1
  refine .trans (congrArg (LocalMatrixIntegral L.μ (finitePlaceEmbedding v) · _) (funext fun x => ?_)) ((T_sum O (V_R B hφ _) S (fun b => χ L l (Pi.single (last m) 1 ⬝ᵥ c b.1.val)) _
    fun b => (ts _ (ts _ (O.ft l).1 (L.g₀ l)⁻¹).2 (-b.1 * L.g₀ l)).1).trans ?_)
  · refine ite_congr rfl (fun d => ?_) fun _ => rfl
    have d1 : ‖(of x).det‖ = 1 := by simpa using (((adelic_analysis_basis_statement k).nrm v _).2.1 0).1 d
    have e : ∀ b : KO v (m + 1), L.LevelIndicator₂ l (of.symm (of (of.symm ((-b.1 * L.g₀ l)⁻¹.val * of x)) * (L.g₀ l)⁻¹⁻¹.val)) =
        if ‖x‖ ≤ 1 ∧ ‖c (-of x) - c b.1.val‖ ≤ ‖L.ϖ.val ^ l‖ then 1 else 0 := fun b => by
      refine if_congr ?_ rfl rfl
      rw [norm_matrix_le_iff_entries _ _ zero_le_one, norm_matrix_le_iff_entries _ _ zero_le_one, c, neg_mulVec, ← norm_neg (_ - _), neg_sub', neg_neg, c, ← neg_mulVec]
      exact cell B l (neg_mem_integralGL b.2) (of x)
    simp only [Finset.sum_apply, Pi.smul_apply, e, single_dotProduct, one_mul]
    split_ifs with hx
    · obtain ⟨y, hy⟩ := (isUnit_iff_isUnit_det (of x)).2 (norm_ne_zero_iff.1 (d1 ▸ one_ne_zero)).isUnit
      obtain ⟨b, hb, u⟩ := hS ⟨-y, neg_mem_integralGL (mem_integralGL_of_norm_le_one₂ (by rwa [hy]) (by rwa [hy]))⟩
      simp only [Units.val_neg, hy] at hb u
      rw [Finset.sum_eq_single b (fun a ha n => by rw [ite_eq_right fun h => n (u a ⟨ha, h.2⟩), smul_zero]) (absurd hb.1 ·), ite_eq_left ⟨hx, hb.2⟩,
        ← χ_eq l ((norm_le_pi_norm (c (-of x) - c b.1.val) _).trans hb.2)]
      simp [χ, c_apply]
    · simp [hx]
  · rw [hat, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have n : ‖(-b.1 * L.g₀ l).val.det‖ * ‖(L.g₀ l)⁻¹.val.det‖ = 1 := by
      rw [← norm_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel_right]; exact (order_det_and_norm_det_of_mem_integralGL (neg_mem_integralGL b.2)).2
    have o : 0 - od (-b.1 * L.g₀ l).val.det - od (L.g₀ l)⁻¹.val.det = 0 := by
      rw [norm_eq_zpow_neg_order₂ (det_val_ne_zero _), norm_eq_zpow_neg_order₂ (det_val_ne_zero _), ← zpow_add₀ (one_pos.trans B.q1).ne', zpow_eq_one_iff_right₀ (one_pos.trans B.q1).le B.q1.ne'] at n
      omega
    have t : L.T (L.LevelIndicator₂ l) 0 φ = L.vol l • φ := (inv_smul_eq_iff₀ (vol_ne_zero₂ l)).1 ((O.proj l φ).2 fx)
    rw [smul_comm, (O.move (fun x => L.LevelIndicator₂ l (of.symm (of x * (L.g₀ l)⁻¹⁻¹.val))) _ _ _).1, (O.move _ _ _ _).2, o, ← R_mul, inv_mul_cancel, show R v 1 φ = φ from funext fun g => by simp [R], t]
    congr 1
    funext g
    have := congrFun hs (g * finitePlaceEmbedding v (b.1 * L.g₀ l))
    simp only [R, mul_assoc g, ← map_mul, mul_neg_one, ← neg_mul] at this
    simp only [Pi.smul_apply, R, smul_smul, ← mul_pow, n, one_pow, one_smul, this]

end ColSum
open ColSum

theorem s_sum (hb : St_base) (ho : St_ops) (hl : St_least) (hg : St_gauss) : St_sum := fun k _ _ _ m F v L φ w z S N rt hS => by
  have B := hb k m F v L
  have O := ho k m F v L
  by_cases h0 : φ = 0
  · subst h0; funext g; simp [R]
  obtain ⟨-, r, r0, e⟩ := hg k m F v L φ N h0
  obtain ⟨a0, hl⟩ := hl k m F v L
  obtain ⟨U, sU, hU⟩ := B.sub
  obtain ⟨I, hI⟩ := B.inner
  obtain ⟨ρ, ρ0, hρ⟩ := B.pos φ N.1 h0
  obtain ⟨V, V0, hV⟩ := (O.ft L.a.toNat).2.2.2
  have hS' := fun κ : KO v (m + 1) => (existsUnique_congr fun b => and_congr_right' (by
    simp only [pi_norm_le_iff_of_nonneg (norm_nonneg _), Pi.sub_apply, c_apply] : _ ↔ ‖c κ.1.val - c b.1.val‖ ≤ ‖L.ϖ.val ^ L.a.toNat‖)).1 (hS κ)
  obtain ⟨hH, nH⟩ := norm_hat B N.2 hS' N.1 fun l h ψ hψ f => by_contra fun n => by
    have := (hl U sU ((Submodule.ne_bot_iff _).2 ⟨ψ, (hU _).2 hψ, n⟩) l).1 ⟨ψ, (hU _).2 hψ, n, f⟩; omega
  have hs := rt.1
  rw [show blockScalarDiagonal (m + 1) (-1) = (-1 : GL (Fin (m + 1)) (kv v)) from Units.ext (by simp [blockScalarDiagonal, ← diagonal_neg, Fin.is_le])] at hs
  rw [Loc.gauss, integral B N.2 hS' O N.1 hs, hV] at e
  have nn : ∀ (b : ℂ) ψ, F.V ψ → I (b • ψ) (b • ψ) = (‖b‖ : ℂ) ^ 2 * TranslatedInnerProduct ψ ψ 1 := fun b ψ h => by
    rw [← mul_conj', ← hI _ _ h h]; simp; ring
  have s1 := (B.herm _ _ N.1 N.1).2 (-1)
  rw [← hI _ _ (Ops.V_R B N.1 _) (Ops.V_R B N.1 _), hs, nn _ _ N.1, hρ, mul_eq_right₀ (ofReal_ne_zero.2 ρ0.ne')] at s1
  have n := nn ((V : ℂ) * (w * L.C / ‖L.C‖)) _ hH
  rw [e, nn _ _ N.1, nH, hρ, ← mul_assoc, mul_left_inj' (ofReal_ne_zero.2 ρ0.ne'), norm_mul (V : ℂ), ofReal_mul, mul_pow, s1, mul_one, norm_mul,
    Complex.norm_of_nonneg r0.le, Complex.norm_of_nonneg V0.le] at n
  have n' : r * ‖L.C‖ = V * √(q v) ^ (L.a.toNat * (m + 1)) := (sq_eq_sq₀ (by positivity) (by positivity)).1 (by
    rw [mul_pow V, ← pow_mul, pow_mul', Real.sq_sqrt (one_pos.trans B.q1).le]; exact_mod_cast n)
  have C0 : (‖L.C‖ : ℂ) ≠ 0 := by simpa using L.ne
  have := L.ne
  have V1 := ofReal_ne_zero.2 V0.ne'
  have := congrArg ((‖L.C‖ / (V * L.C) : ℂ) • ·) e
  simp only [smul_smul, hat, single_dotProduct, one_mul, c_apply, χ] at this
  convert this using 2
  · field_simp
  · field_simp; exact_mod_cast (by rw [mul_comm, ← n', mul_comm])

end GeneralLinearForms.Newforms
