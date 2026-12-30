import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.CuspedLatticeOperators
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.AffineAction.UpperBound
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.AffineAction.AtPlaces
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.Laws
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitInequality.Operators

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open MumfordTateTateForms Setup Arena HeightLimitLattices.Ca Tower.Sight
namespace Ca

section
variable {G : Type} [Fintype G] {h h' : ℝ} {t t' : Matrix G G ℂ}
theorem left_iff (d : DecidableEq G) : t' * t = 1 ↔ ∀ v, t' *ᵥ (t *ᵥ v) = v := by
  refine ⟨fun e v => by rw [mulVec_mulVec, e, one_mulVec], fun e => ?_⟩
  ext a b
  have := congrFun (e (Pi.single b 1)) a
  rwa [mulVec_mulVec, mulVec_single_one, Matrix.col_apply, Pi.single_apply, ← Matrix.one_apply] at this
def IsTwoSidedBounded (h : ℝ) (t : Matrix G G ℂ) : Prop := CBdOn h t 0 ∧ ∃ t', (∀ v, t' *ᵥ (t *ᵥ v) = v) ∧ CBdOn h t' 0
theorem two_iff (d : DecidableEq G) : Two h t ↔ IsTwoSidedBounded h t := by simp only [Two, IsTwoSidedBounded, left_iff d]
theorem IsTwoSidedBounded.mono (a : IsTwoSidedBounded h t) (l : h ≤ h') : IsTwoSidedBounded h' t :=
  ⟨Ops.complexBoundedOn_mono a.1 l, a.2.imp fun _ b => ⟨b.1, Ops.complexBoundedOn_mono b.2 l⟩⟩
theorem bounded_iff_norm_mulVec_le : CBdOn h t 0 ↔ ∀ v, ‖WithLp.toLp 2 (t *ᵥ v)‖ ≤ Real.exp h * ‖WithLp.toLp 2 v‖ := by
  refine forall_congr' fun v => ?_
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, ← Real.exp_nat_mul]
  simp
theorem IsTwoSidedBounded.near (a : IsTwoSidedBounded h t) (b : CBdOn h' (t' - t) 0) (h0 : 0 ≤ h) (l : h + h' ≤ -1) : IsTwoSidedBounded (h + 1) t' := by
  classical
  obtain ⟨a, u, e, a'⟩ := a
  rw [bounded_iff_norm_mulVec_le] at a a' b
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have p := Real.exp_pos h
  have k : ∀ v, WithLp.toLp 2 (t' *ᵥ v) = WithLp.toLp 2 (t *ᵥ v) + WithLp.toLp 2 ((t' - t) *ᵥ v) := fun v => by
    rw [← WithLp.toLp_add, sub_mulVec, add_sub_cancel]
  have s : Real.exp h * Real.exp h' ≤ 1 / 2 := by
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.2 l).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos e2
  have lo : ∀ v, ‖WithLp.toLp 2 v‖ ≤ Real.exp (h + 1) * ‖WithLp.toLp 2 (t' *ᵥ v)‖ := fun v => by
    have x := a' (t *ᵥ v)
    have y := norm_sub_le (WithLp.toLp 2 (t' *ᵥ v)) (WithLp.toLp 2 ((t' - t) *ᵥ v))
    rw [← eq_sub_of_add_eq (k v).symm] at y
    rw [e] at x
    have z := mul_le_mul_of_nonneg_left (y.trans (add_le_add le_rfl (b v))) p.le
    have w := mul_le_mul_of_nonneg_right s (norm_nonneg (WithLp.toLp 2 v))
    have w' := mul_le_mul_of_nonneg_right e2 (mul_nonneg p.le (norm_nonneg (WithLp.toLp 2 (t' *ᵥ v))))
    rw [Real.exp_add]
    nlinarith
  have un : IsUnit t' := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero t'.mulVecLin).2 fun v z => by
    have := lo v
    rw [show t' *ᵥ v = 0 from z] at this
    simpa using this)
  obtain ⟨w, rfl⟩ := un
  refine ⟨bounded_iff_norm_mulVec_le.2 fun v => ?_, w⁻¹.1, (left_iff _).1 w.inv_mul, bounded_iff_norm_mulVec_le.2 fun v => ?_⟩
  · rw [k, Real.exp_add]
    refine (norm_add_le _ _).trans ((add_le_add (a v) (b v)).trans ?_)
    have : Real.exp h' ≤ Real.exp h := Real.exp_le_exp.2 (by linarith)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  · have := lo (w⁻¹.1 *ᵥ v)
    rwa [mulVec_mulVec, w.mul_inv, one_mulVec] at this
theorem IsTwoSidedBounded.inv (a : IsTwoSidedBounded h t) (e : ∀ v, t *ᵥ (t' *ᵥ v) = v) : IsTwoSidedBounded h t' := by
  obtain ⟨a, u, e', a'⟩ := a
  refine ⟨fun v z => ?_, t, e, a⟩
  rw [← e' (t' *ᵥ v), e]
  exact a' v z
theorem bounded_sub_comm (a : CBdOn h (t - t') 0) : CBdOn h (t' - t) 0 := fun v z => by
  rw [← neg_sub, neg_mulVec]
  simpa using a v z
end
theorem tame_iff {T : Tower} {V : T.Sight} {t : V.Mat} :
    Tame t ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in (T.U : Filter ℕ), ∀ p, IsTwoSidedBounded (C * V.s.et j) (t j p) := by
  simp only [Tame, IsTwoSidedBounded, left_iff]
theorem off_eq {T : Tower} {V : T.Sight} {t t' : V.Mat} (e : ∀ j p, t j p = t' j p) : Off t t' :=
  ⟨0, le_rfl, fun ε hε => .of_forall fun j p => ⟨0, by simp; positivity, complexBoundedOn_sub_of_eq (e j p)⟩⟩

variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith} {Ar : Arena A S}
theorem kron_apply {σ μ F : Type} [DecidableEq μ] [CommRing F] (t : Matrix σ σ F) (x y : σ × μ) :
    (t ⊗ₖ (1 : Matrix μ μ F)) x y = t x.1 y.1 ∨ (t ⊗ₖ (1 : Matrix μ μ F)) x y = 0 := by
  rw [kroneckerMap_apply, Matrix.one_apply]; split_ifs <;> simp
theorem kron_map {σ μ F F' : Type} [DecidableEq μ] [CommRing F] [CommRing F'] (f : F →+* F') (t : Matrix σ σ F) :
    (t ⊗ₖ (1 : Matrix μ μ F)).map f = t.map f ⊗ₖ (1 : Matrix μ μ F') := by
  ext x y; simp only [map_apply, kroneckerMap_apply, Matrix.one_apply]; split_ifs <;> simp
def mm (Ar : Arena A S) {F : Type} [CommRing F] (j) (k : S.G j) (h : Aff R (S.C j) F) :
    Matrix (S.G j × S.σ j × Ar.X.μ j) (S.G j × S.σ j × Ar.X.μ j) F := kr F k (S.τ j h ⊗ₖ (1 : Matrix (Ar.X.μ j) (Ar.X.μ j) F))
theorem shear_matrix_mul {F : Type} [CommRing F] (j) (k k' : S.G j) (h h' : Aff R (S.C j) F) :
    mm Ar j k h * mm Ar j k' h' = mm Ar j (k' * k) (h' * h) := by
  rw [mm, mm, mm, HeightLimitLattices.Ca.permKronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Co.τ_mul tauStatement_holds]
theorem shear_matrix_one {F : Type} [CommRing F] (j) (d : DecidableEq (S.G j × S.σ j × Ar.X.μ j)) :
    mm Ar j 1 (1 : Aff R (S.C j) F) = 1 := by
  rw [mm, Co.τ_one tauStatement_holds, one_kronecker_one]
  exact HeightLimitLattices.Ca.permKronecker_one
theorem shear_matrix_apply_eq_or_zero {F : Type} [CommRing F] (j) (k : S.G j) (h : Aff R (S.C j) F) (x y) :
    mm Ar j k h x y = S.τ j h x.2.1 y.2.1 ∨ mm Ar j k h x y = 0 :=
  (permKronecker_apply_eq_or_zero k _ x y).elim (fun e => (kron_apply _ x.2 y.2).imp e.trans e.trans) .inr
theorem matrix_construction_map {F F' : Type} [CommRing F] [CommRing F'] (f : F →+* F') (j) (k : S.G j) (h : Aff R (S.C j) F) :
    (mm Ar j k h).map f = mm Ar j k (Aff.map f h) := by
  rw [mm, permKronecker_map, kron_map]
  exact congrArg (fun t => kr F' k (t ⊗ₖ _)) ((tauStatement_holds.1 _ _ _ _).map _ _).symm
theorem exists_twoSided_bound_of_polynomial {h : S.AC} (hh : PolC h) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in (S.U : Filter ℕ), ∀ k,
    IsTwoSidedBounded (C * Ar.X.H₁ j) (mm Ar j k (h j).1) := by
  classical
  obtain ⟨c, a⟩ := polynomiallyBounded_iff.1 hh
  obtain ⟨C, b⟩ := Ar.X.small
  refine ⟨|C| + (card R + c : ℕ), by positivity, (a.and b).mono fun j e k => ?_⟩
  have p₀ : 0 ≤ Ar.X.H₁ j := (zero_le_one.trans (S.H₀_ge j)).trans (Ar.X.ge j)
  have g : (card (S.G j × S.σ j × Ar.X.μ j) : ℝ) ≤ Real.exp (|C| * Ar.X.H₁ j) := by
    have h₁ := (Real.log_le_iff_le_exp (by positivity)).1 (e.2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) p₀))
    have : Nonempty (B (Ar.X.L j)) := (integralBasis (Ar.X.L j)).index_nonempty
    have h₂ : card (S.G j × S.σ j × Ar.X.μ j) ≤ card ((S.G j × S.σ j × Ar.X.μ j) × B (Ar.X.L j)) := by
      rw [card_prod (S.G j × S.σ j × Ar.X.μ j)]; exact Nat.le_mul_of_pos_right _ card_pos
    have h₃ : (card (S.G j × S.σ j × Ar.X.μ j) : ℝ) ≤ card ((S.G j × S.σ j × Ar.X.μ j) × B (Ar.X.L j)) := by exact_mod_cast h₂
    linarith [Nat.cast_nonneg (α := ℝ) (card (S.G j × S.σ j × Ar.X.μ j))]
  have bd : ∀ (k : S.G j) h, S.IsBoundedAffineMap c j h → CBdOn ((|C| + (card R + c : ℕ)) * Ar.X.H₁ j) (mm Ar j k h) 0 := fun k h a => by
    rw [add_mul]
    refine complexBoundedOn_of_entry_le g fun x y => ?_
    rcases shear_matrix_apply_eq_or_zero (Ar := Ar) j k h x y with e | e <;> rw [e]
    · exact (tau_bd tauStatement_holds a _ _).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Ar.X.ge j) (by positivity)))
    · simpa using (Real.exp_pos _).le
  refine ⟨bd _ _ e.1.1, _, (left_iff inferInstance).1 ?_, bd k⁻¹ _ e.1.2⟩
  rw [shear_matrix_mul, mul_inv_cancel, Units.mul_inv, shear_matrix_one]

def th (Ar : Arena A S) (k : ∀ j, S.G j) (h : ∀ j, Aff R (S.C j) (Ar.X.L j)) : Ar.X.reg.tower.Mat := fun j => mm Ar j (k j) (h j)
theorem th_mul (k k' : ∀ j, S.G j) (h h') (j) : th Ar k h j * th Ar k' h' j = th Ar (k' * k) (h' * h) j :=
  shear_matrix_mul j (k j) (k' j) (h j) (h' j)
theorem th_inv (k : ∀ j, S.G j) (h h' : ∀ j, Aff R (S.C j) (Ar.X.L j)) (e : h' * h = 1) :
    Tower.Inv (th Ar k h) := .of_forall fun j => by
  refine @isUnit_permKronecker _ _ _ _ _ _ _ _ (_) _ _ (S.τ j (h' j) ⊗ₖ (1 : Matrix (Ar.X.μ j) (Ar.X.μ j) _)) ?_
  rw [← mul_kronecker_mul, Matrix.one_mul, ← Co.τ_mul tauStatement_holds, show h' j * h j = 1 from congrFun e j, Co.τ_one tauStatement_holds,
    one_kronecker_one]
theorem th_int (k : ∀ j, S.G j) (h : ∀ j, Aff R (S.C j) (Ar.X.L j)) {m : ℝ} (hm : 1 ≤ m)
    (ha : ∀ j r r', Ent _ m ((h j).a r r')) (hb : ∀ j r c, Ent _ m ((h j).b r c)) : Tower.Int (th Ar k h) := by
  have hT := tauStatement_holds
  have h1 : (1 : ℝ) ≤ (card R + 1) * m := one_le_mul_of_one_le_of_one_le (by simp) hm
  refine ⟨Real.log ((card R + 1) * m), .of_forall fun j x y => ?_⟩
  rcases shear_matrix_apply_eq_or_zero (Ar := Ar) j (k j) (h j) x y with e | e <;> rw [th, e]
  swap
  · exact ⟨isIntegral_zero, fun σ => by simpa using (Real.exp_pos _).le⟩
  refine ⟨?_, fun σ => ?_⟩
  · let h₀ : Aff R (S.C j) (𝓞 (Ar.X.L j)) := ⟨fun r r' => ⟨_, (ha j r r').1⟩, fun r c => ⟨_, (hb j r c).1⟩⟩
    have : S.τ j (h j) = (S.τ j h₀).map (algebraMap _ _) := (hT.1 _ _ _ _).map (algebraMap (𝓞 (Ar.X.L j)) (Ar.X.L j)) h₀
    rw [this]
    exact (S.τ j h₀ _ _).2
  · have b := (hT.1 R (S.C j) (Fin (S.J j)) (S.T j)).bd (Aff.map σ (h j)) m hm (fun r r' => (ha j r r').2 σ)
      (fun r c => (hb j r c).2 σ) x.2.1 y.2.1
    rw [(hT.1 _ _ _ _).map] at b
    refine le_trans b ?_
    rw [← Real.exp_log (x := _ ^ _) (by positivity), Real.log_pow, mul_comm]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg h1))
    have := one_le_logScale S j
    have h2 := (S.T_le j).trans ((Ar.X.ge j).trans (Ar.X.le j))
    have h3 : (0 : ℝ) ≤ S.T j := Nat.cast_nonneg _
    change _ ≤ Ar.X.H j
    unfold Setup.LevelLogScale at this
    nlinarith
theorem th_keeps (k : ∀ j, S.G j) (h : ∀ j, (Aff R (S.C j) (Ar.X.L j))ˣ) {m : ℝ}
    (d : ℕ) (d0 : d ≠ 0) (hm : (d : ℝ) ≤ m) (ha : ∀ j r r', Ent _ m ((h j).1.a r r' * d))
    (hb : ∀ j r c, Ent _ m ((h j).1.b r c)) :
    Iso (Ar.W.op (th Ar k fun j => (h j).1)) ∧ ∀ x ∈ Ar.W.K, Ar.W.op (th Ar k fun j => (h j).1) x ∈ Ar.W.K := by
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero d0
  have i := th_inv k (fun j => (h j).1) (fun j => (h j)⁻¹.1) (funext fun j => (h j).inv_mul)
  refine ⟨.of (Ar.W.op_iso _ i).1 (Ar.W.op_iso _ i).2, Ar.W.op_mem _ _ (th Ar 1 fun j => Aff.lin (diagonal fun _ => (d : Ar.X.L j))) i
    (th_inv _ _ (fun j => Aff.lin (diagonal fun _ => (d : Ar.X.L j)⁻¹)) (funext fun j => ?_)) (th_int _ _ (d1.trans hm) ?_ ?_)
    (th_int _ _ (d1.trans hm) ?_ ?_) (.of_forall fun j => th_mul _ _ _ _ j)⟩
  · have : (d : Ar.X.L j) ≠ 0 := by exact_mod_cast d0
    rw [Pi.mul_apply, ← map_mul, diagonal_mul_diagonal]
    simp [this]
  · intro j r r'
    change Ent _ m (((h j).1.a * diagonal fun _ => (d : Ar.X.L j) : Matrix R R (Ar.X.L j)) r r')
    rw [mul_diagonal]; exact ha j r r'
  · intro j r c
    change Ent _ m (((h j).1.a * (0 : Matrix R (S.C j) (Ar.X.L j)) + (h j).1.b : Matrix R (S.C j) (Ar.X.L j)) r c)
    rw [Matrix.mul_zero, zero_add]; exact hb j r c
  · intro j r r'
    change Ent _ m ((diagonal fun _ => (d : Ar.X.L j)) r r')
    rw [diagonal_apply]
    split_ifs
    · simpa using ent_int (Ar.X.L j) (m := m) d (by simpa using hm)
    · simpa using ent_int (Ar.X.L j) (m := m) 0 (by simp; linarith)
  · intro j r c
    exact (show Ent (Ar.X.L j) m 0 by simpa using ent_int (Ar.X.L j) (m := m) 0 (by simp; linarith))

variable {V : Ar.Sight} {Lk : Ar.Lk V}
theorem th_red (Ls : SubLaws Lk) (k : ∀ j, S.G j) (h : ∀ j, (Aff R (S.C j) (Ar.X.L j))ˣ) (hc : S.AC)
    (p : PolC hc) (e : ∀ j q, Aff.map (V.σ j q) (h j).1 = (hc j).1) (x) :
    Lk.red (Ar.W.op (th Ar k fun j => (h j).1) x) = sub Lk (fun j _ => k j) hc (Lk.red x) :=
  (Lk.off_red _ _ (Ls.tame _ _ p) (th_inv k _ (fun j => (h j)⁻¹.1) (funext fun j => (h j).inv_mul))
    (off_eq fun j q => ((matrix_construction_map _ j _ _).trans (congrArg _ (e j q))).symm) x).symm
theorem sub_swap (Ls : SubLaws Lk) {k₁ k₂ k₃ k₄ : ∀ j, V.P j → S.G j} {h₁ h₂ h₃ h₄ : S.AC} (p₁ : PolC h₁) (p₂ : PolC h₂)
    (p₃ : PolC h₃) (p₄ : PolC h₄) (ek : k₁ * k₂ = k₃ * k₄) (eh : h₁ * h₂ = h₃ * h₄) (y) :
    sub Lk k₂ h₂ (sub Lk k₁ h₁ y) = sub Lk k₄ h₄ (sub Lk k₃ h₃ y) := by
  rw [← Ls.mul _ _ _ _ p₁ p₂, ek, eh, Ls.mul _ _ _ _ p₃ p₄]
theorem shm {y : Ar.Pl.Y} (hy : y ∈ Ar.Pl.K) {r r' : R} (e : r ≠ r') (hf : ShFix Ar.Pl y r r') {θ : V.Mat} (t : Tame θ)
    (c : ∀ j, V.P j → ℕ → Matrix (Ar.X.μ j) (Ar.X.μ j) ℂ) (hθ : ∀ j p, θ j p = ∑ a ∈ Finset.range (S.T j + 1),
      kr ℂ 1 (intCastMatrix₂ ℂ (S.τ j (Aff.sh e (a : ℤ)).1) ⊗ₖ c j p a)) :
    Lk.act θ (Lk.φ.fam fun _ => y) = Lk.φ.fam fun _ => y := by
  have hT := tauStatement_holds
  have n : ∀ j (a : ℤ), |a| ≤ (S.P₀ j ^ 2 : ℕ) → |(a : ℝ)| ≤ (S.P₀ j : ℝ) ^ 2 := fun j a h => by exact_mod_cast h
  refine Lk.span 1 (fun _ _ => 1) (fun j a => S.τ j (Aff.sh e (a 0)).1) S.T (fun j => S.P₀ j ^ 2)
    (fun j p a => if 0 ≤ a 0 then c j p (a 0).toNat else 0) _ _ (Lk.φ.const _ hy)
    (fun j a b => ⟨(mul_one _).symm, ?_, ?_⟩) ?_ ⟨_, .of_forall fun j a => Co.sz_one (c := 2) hT _ ?_⟩
    (fun p a ha => hf e (fun j => a j 0) ⟨2, .of_forall fun j _ => ?_⟩) t (off_eq fun j p => (hθ j p).trans ?_)
  · rw [← Co.τ_mul hT, ← Units.val_mul, ← sh_add, add_comm (b 0)]; rfl
  · rw [Pi.zero_apply, sh_zero]; exact Co.τ_one hT _ _
  · refine squeeze_zero' (.of_forall fun j => by positivity) (S.T_lt.mono fun j l => ?_)
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (S.P₀_top.mono_left S.le))
    have := S.one_le_P j
    rw [Function.comp, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  · rw [map_sh]
    exact isBoundedAffineMap_shear e (by simpa using n j _ (a.2 0))
  · simpa [Int.norm_eq_abs] using n j _ (ha j 0)
  · refine Finset.sum_of_injOn (fun (a : ℕ) (_ : Fin 1) => (a : ℤ)) (fun a _ b _ h => Int.natCast_inj.1 (congrFun h 0))
      (fun a ha => Finset.mem_Icc.2 ⟨fun _ => by simp, fun _ => by have := Finset.mem_range.1 ha; simp; omega⟩)
      (fun a ha n => ?_) fun a _ => by simp
    rw [if_neg fun l => n ⟨(a 0).toNat, by
      have := (Finset.mem_Icc.1 ha).2 0
      simp at this ⊢; omega, funext fun i => by rw [Subsingleton.elim i 0]; exact Int.toNat_of_nonneg l⟩]
    simp [kr]

end Ca
end PeriodBoundGradedLattices
