import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.AffineAction.SizeBounds
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.Matrices.TransvectionProducts

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v

open Setup Arena Tower.Sight
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith} {Ar : Arena A S}
  {V : S.reg.tower.Sight} (hT : MonomialMatrixTauStatement) (Lk : Ar.Lk V) (hV : ∀ j, S.H₀ j ≤ V.s.et j)
theorem complexBoundedOn_sub_of_eq {G : Type} [Fintype G] {t t' b : Matrix G G ℂ} {h : ℝ} (e : t = t') : CBdOn h (t - t') b := fun v _ => by
  rw [e, sub_self]
  simp only [zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero]
  positivity
namespace Co
include hT
theorem τ_mul {F : Type} [CommRing F] (j) (h k : Aff R (S.C j) F) : S.τ j (h * k) = S.τ j k * S.τ j h := (hT.1 R _ _ _).mul h k
theorem τ_one (F : Type) [CommRing F] (j) : S.τ j (1 : Aff R (S.C j) F) = 1 := (hT.1 R _ _ _).one F
theorem τ_cast (j) (h : Aff R (S.C j) ℤ) : S.τ j (Aff.map (Int.castRingHom ℂ) h) = intCastMatrix₂ ℂ (S.τ j h) := (hT.1 R _ _ _).map _ h
def τu {F : Type} [CommRing F] (j) (h : (Aff R (S.C j) F)ˣ) : (Matrix (S.σ j) (S.σ j) F)ˣ :=
  ⟨S.τ j h.1, S.τ j h⁻¹.1, by rw [← τ_mul hT, Units.inv_mul, τ_one hT], by rw [← τ_mul hT, Units.mul_inv, τ_one hT]⟩
theorem sz_one {c j} (h : (Aff R (S.C j) ℤ)ˣ) (a : S.IsBoundedAffineMap c j (Aff.map (Int.castRingHom ℂ) h.1)) : (S.τ j h.1).det ≠ 0 ∧
    ∀ d e, |((S.τ j h.1 d e : ℤ) : ℝ)| ≤ Real.exp ((card R + c : ℕ) * S.H₀ j) := by
  refine ⟨((Matrix.isUnit_iff_isUnit_det _).1 (τu hT j h).isUnit).ne_zero, fun d e => ?_⟩
  have := tau_bd hT a d e
  rw [τ_cast hT] at this
  simpa [intCastMatrix₂] using this
theorem fam (k : ∀ j, V.P j → S.G j) {h} (hh : h ∈ S.BoundedTranslationShearSubgroup) (y) (hy : Lk.φ.In y) :
    Lk.φ.In (fun p => Ar.Pl.m (fun j => k j (p j)) h (y p)) ∧
    sub Lk k (cx h) (Lk.φ.fam y) = Lk.φ.fam fun p => Ar.Pl.m (fun j => k j (p j)) h (y p) := by
  obtain ⟨c, a⟩ := polynomiallyBounded_iff.1 (polynomiallyBounded_of_elementary hh)
  obtain ⟨b, d⟩ := Lk.act_fam k (fun j => τu hT j (h j)) y ⟨_, a.mono fun j e => by
    rintro (_ | _)
    exacts [sz_one hT (h j)⁻¹ e.2, sz_one hT (h j) e.1]⟩ hy
  refine ⟨b, Eq.trans ?_ d⟩
  exact congrArg (Lk.act · _) (funext fun j => funext fun p => congrArg _ (τ_cast hT j _))
theorem τ_sh (j) {r r' : R} (e : r ≠ r') (z : ℂ) : ∃ c : (Fin 1 → ℤ) → ℂ, S.τ j (Aff.sh e z).1 =
    ∑ a ∈ Finset.Icc (fun _ => -(S.T j : ℤ)) (fun _ => (S.T j : ℤ)), c a • intCastMatrix₂ ℂ (S.τ j (Aff.sh e (a 0)).1) := by
  obtain ⟨c, hc⟩ := lagrange_pow (S.T j) z
  obtain ⟨X, -, -, -, -, hX⟩ := (hT.1 R (S.C j) (Fin (S.J j)) (S.T j)).jet 1 (fun _ => single r r' 1)
    (fun _ _ => single_mul_single_of_ne _ _ _ _ e.symm _) fun _ a b => by
      simp only [single, of_apply]; split_ifs <;> simp
  have k : ∀ w : ℂ, S.τ j ⟨1 + single r r' w, 0⟩ =
      ∑ d : Mon (Fin 1) (S.T j), (w ^ d.1 0 / ((d.1 0).factorial : ℂ)) • intCastMatrix₂ ℂ (X d.1) := fun w => by
    have := hX fun _ => w
    simp only [Fin.sum_univ_one, Fin.prod_univ_one] at this
    have e' : single r r' w = w • intCastMatrix₂ ℂ (single r r' (1 : ℤ)) := by
      ext a b
      simp [intCastMatrix₂, single]
    rw [e']
    exact this
  refine ⟨c, (k z).trans ?_⟩
  simp only [← τ_cast hT, map_sh, k, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_smul, hc _ ((Finsupp.le_degree 0 d.1).trans d.2), Finset.sum_div]
  simp only [mul_div_assoc]
include hV
theorem tame (k : ∀ j, V.P j → S.G j) {h} (hh : PolC h) : Tame (S := V) fun j p => kr ℂ (k j p) (S.τ j (h j).1) := by
  obtain ⟨c, a⟩ := polynomiallyBounded_iff.1 hh
  obtain ⟨C, b⟩ := S.small
  refine ⟨|C| + (card R + c : ℕ), by positivity, (a.and b).mono fun j e p => ?_⟩
  have p₀ := zero_le_one.trans (S.H₀_ge j)
  have g : (card (S.G j × S.σ j) : ℝ) ≤ Real.exp (|C| * V.s.et j) := by
    have h₁ := (Real.log_le_iff_le_exp (by positivity)).1 (e.2.2.trans
      (mul_le_mul (le_abs_self C) (hV j) p₀ (abs_nonneg C)))
    have : Nonempty (B (S.L j)) := (integralBasis (S.L j)).index_nonempty
    have h₂ : card (S.G j × S.σ j) ≤ card ((S.G j × S.σ j) × B (S.L j)) := by
      rw [card_prod (S.G j × S.σ j)]; exact Nat.le_mul_of_pos_right _ card_pos
    have h₃ : (card (S.G j × S.σ j) : ℝ) ≤ card ((S.G j × S.σ j) × B (S.L j)) := by exact_mod_cast h₂
    linarith [Nat.cast_nonneg (α := ℝ) (card (S.G j × S.σ j))]
  have bd : ∀ (k : S.G j) h, S.IsBoundedAffineMap c j h → CBdOn ((|C| + (card R + c : ℕ)) * V.s.et j) (kr ℂ k (S.τ j h)) 0 := fun k h a => by
    rw [add_mul]
    exact complexBoundedOn_of_entry_le g fun x y => (norm_kronecker_entry_le _ _ _ _).trans ((tau_bd hT a _ _).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hV j) (by positivity))))
  refine ⟨bd _ _ e.1.1, _, ?_, bd (k j p)⁻¹ _ e.1.2⟩
  rw [← permKronecker_mul_mul, ← τ_mul hT, mul_inv_cancel, Units.mul_inv, τ_one hT]
  exact @permKronecker_one_one _ _ _ _ _ _ (_)
theorem mul (k k' : ∀ j, V.P j → S.G j) {h h'} (a : PolC h) (b : PolC h') (y) :
    sub Lk (k * k') (h * h') y = sub Lk k' h' (sub Lk k h y) :=
  Lk.act_mul _ _ _ (tame hT hV k' b) (tame hT hV k a) (.of_forall fun j p => by
    rw [← permKronecker_mul_mul, ← τ_mul hT]; rfl) y
theorem one (y) : sub Lk 1 1 y = y := by
  have := mul hT Lk hV 1 1 polynomiallyBounded_one polynomiallyBounded_one y
  rw [mul_one, mul_one] at this
  exact ((Lk.act_iso _ (tame hT hV 1 polynomiallyBounded_one)).1.injective this).symm
theorem sh {y} (hy : Lk.φ.In y) {r r' : R} (e : r ≠ r') (hf : ∀ p, ShFix Ar.Pl (y p) r r') (z : ℂ) :
    sub Lk 1 (fun _ => Aff.sh e z) (Lk.φ.fam y) = Lk.φ.fam y := by
  choose c hc using fun j => τ_sh (S := S) hT j e z
  have n : ∀ j (a : ℤ), |a| ≤ (S.P₀ j ^ 2 : ℕ) → |(a : ℝ)| ≤ (S.P₀ j : ℝ) ^ 2 := fun j a h => by exact_mod_cast h
  refine Lk.span 1 (fun _ _ => 1) (fun j a => S.τ j (Aff.sh e (a 0)).1) S.T (fun j => S.P₀ j ^ 2) (fun j _ => c j) _ y hy
    (fun j a b => ⟨(mul_one _).symm, ?_, ?_⟩) ?_ ⟨_, .of_forall fun j a => sz_one (c := 2) hT _ ?_⟩
    (fun p a ha => hf p e (fun j => a j 0) ⟨2, .of_forall fun j _ => ?_⟩)
    (tame hT hV 1 (polynomiallyBounded_const _ _ fun _ => ⟨rfl, rfl⟩)) ⟨0, le_rfl, fun ε hε => .of_forall fun j p => ⟨0, by simp; positivity, ?_⟩⟩
  · rw [← τ_mul hT, ← Units.val_mul, ← sh_add, add_comm (b 0)]; rfl
  · rw [Pi.zero_apply, sh_zero]; exact τ_one hT _ _
  · refine squeeze_zero' (.of_forall fun j => by positivity) (S.T_lt.mono fun j l => ?_)
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (S.P₀_top.mono_left S.le))
    have := S.one_le_P j
    rw [Function.comp, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  · rw [map_sh]
    exact isBoundedAffineMap_shear e (by simpa using n j _ (a.2 0))
  · simpa [Int.norm_eq_abs] using n j _ (ha j 0)
  · have : kr ℂ (1 : S.G j) (S.τ j (Aff.sh e z).1) = _ := (congrArg _ (hc j)).trans (permKronecker_sum_smul _ _ _ _)
    exact complexBoundedOn_sub_of_eq this
end Co

theorem addRow_add {C F : Type} [CommRing F] (r : R) (ψ ψ' : R → F) :
    addRow (C := C) r (ψ + ψ') = addRow r ψ * addRow r ψ' := Units.ext (Aff.ext (by
  change 1 + vecMulVec _ _ = (1 + vecMulVec _ _) * (1 + vecMulVec _ _)
  have : vecMulVec (Pi.single r (1 : F)) (Function.update ψ r 0) * vecMulVec (Pi.single r 1) (Function.update ψ' r 0) = 0 := by
    ext i k; simp [Matrix.mul_apply, vecMulVec_apply, Pi.single_apply]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, this]
  ext i k
  by_cases e : k = r <;> simp [vecMulVec_apply, e]
  ring) (by
  change 0 = (1 + vecMulVec _ _) * (0 : Matrix R C F) + 0
  simp))
theorem addRow_one {C F : Type} [CommRing F] (r : R) {ψ : R → F} (h : ∀ k ≠ r, ψ k = 0) : addRow (C := C) r ψ = 1 :=
  Units.ext (Aff.ext (by
    change 1 + vecMulVec _ _ = (1 : Matrix R R F)
    rw [add_eq_left]
    ext i k
    by_cases e : k = r <;> simp [vecMulVec_apply, e, h]) rfl)
theorem addRow_single {C F : Type} [CommRing F] {r r' : R} (e : r ≠ r') (z : F) :
    addRow (C := C) r (Pi.single r' z) = Aff.sh e z :=
  Units.ext (Aff.ext (by
    change 1 + vecMulVec _ _ = 1 + single r r' z
    congr 1
    ext i k
    by_cases a : r = i <;> by_cases b : r' = k <;> by_cases c : k = r <;>
      simp_all [vecMulVec_apply, single, Pi.single_apply, Function.update_apply, @eq_comm _ i r, @eq_comm _ k r']) rfl)

theorem affine_action_at_places (hT : MonomialMatrixTauStatement) : SubStmt := fun {R Kd} _ _ _ {S A Ar V} Lk hV => by
  have pr : ∀ r (ψ : R → ℂ), PolC (S := S) fun _ => addRow r ψ := fun r ψ => polynomiallyBounded_const _ _ fun _ => ⟨rfl, rfl⟩
  have pg : ∀ a, PolC (S.gl a) := fun a => polynomiallyBounded_const _ _ fun _ => ⟨rfl, rfl⟩
  have two : ∀ {h h' y}, PolC h → PolC h' → sub Lk 1 h y = y → sub Lk 1 h' y = y → sub Lk 1 (h * h') y = y :=
    fun a b c d => by rw [← mul_one (1 : ∀ j, V.P j → S.G j), Co.mul hT Lk hV _ _ a b, c, d]
  refine ⟨fun k h => Co.tame hT hV k, ⟨fun h => polynomiallyBounded_of_elementary, pg, pr, fun h h' a b => ⟨a.mul b, a.inv⟩⟩, nilpotent_mem_elementary,
    fun k h a => Lk.act_iso _ (Co.tame hT hV k a), Co.one hT Lk hV, fun k k' h h' => Co.mul hT Lk hV k k',
    fun k h => Co.fam hT Lk k, fun y r ψ hy hf => ?_, fun y R₂ a hy hf hd ho => ?_⟩
  · have z : ∀ φ : R → ℂ, (∀ k ≠ r, φ k = 0) → sub Lk 1 (fun _ => addRow r φ) (Lk.φ.fam y) = Lk.φ.fam y := fun φ h => by
      simp only [addRow_one r h]; exact Co.one hT Lk hV _
    rw [← Finset.univ_sum_single ψ]
    refine Finset.sum_induction _ (fun φ => sub Lk 1 (fun _ => addRow r φ) (Lk.φ.fam y) = Lk.φ.fam y)
      (fun φ φ' a b => ?_) (z 0 fun _ _ => rfl) fun r' _ => ?_
    · simp only [addRow_add]; exact two (pr r φ) (pr r φ') a b
    · by_cases e : r = r'
      · exact z _ fun k n => Pi.single_eq_of_ne (e ▸ n) _
      by_cases n : ψ r' = 0
      · exact z _ (by simp [n])
      simp only [addRow_single e]
      exact Co.sh hT Lk hV hy e (fun p => hf p r' n) _
  · refine MumfordTateTateForms.sl_induction R₂ (fun m => ∀ a : (Matrix R R ℂ)ˣ, a.1 = m → sub Lk 1 (S.gl a) (Lk.φ.fam y) = Lk.φ.fam y)
      (fun b e => ?_) (fun m m' d d' h h' b e => ?_) (fun r hr r' hr' e c b eb => ?_) a.1 hd ho a rfl
    · rw [show S.gl b = 1 from funext fun j => Units.ext (Aff.ext e rfl)]
      exact Co.one hT Lk hV _
    · obtain ⟨x, rfl⟩ := (Matrix.isUnit_iff_isUnit_det m).2 (d ▸ isUnit_one)
      obtain ⟨x', rfl⟩ := (Matrix.isUnit_iff_isUnit_det m').2 (d' ▸ isUnit_one)
      rw [show b = x * x' from Units.ext e, show S.gl (x * x') = S.gl x * S.gl x' from funext fun j => map_mul _ _ _]
      exact two (pg x) (pg x') (h x rfl) (h' x' rfl)
    · rw [show S.gl b = fun _ => Aff.sh e c from funext fun j => Units.ext (Aff.ext eb rfl)]
      exact Co.sh hT Lk hV hy e (fun p => hf p r hr r' hr') _

end HeightLimitLattices
