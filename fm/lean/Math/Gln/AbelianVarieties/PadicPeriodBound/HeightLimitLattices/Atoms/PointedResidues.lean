import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.Statement
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.NearUniformCarries
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Basic

open Filter Topology Matrix Fintype NumberField
open scoped NNReal BigOperators
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
namespace At
open Setup
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}

theorem fst_most (Rg : Reg) : Tendsto Sigma.fst Rg.most Rg.U := fun s hs => by
  refine mem_map.2 (mem_generate_of_mem (tendsto_const_nhds.congr' ?_))
  filter_upwards [hs] with j hj
  simp [hj]
theorem one_le_logScale₂ (j) : 1 ≤ S.LevelLogScale j := by
  have : (3 : ℝ) ≤ S.P₀ j := by exact_mod_cast S.P₀_ge j
  rw [Setup.LevelLogScale, Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]
theorem logScale_tendsto_atTop : Tendsto S.LevelLogScale S.U atTop :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp S.P₀_top)).mono_left S.le
theorem N_le : ∃ c : ℕ, ∀ j, S.N j ≤ S.P₀ j ^ c :=
  S.N_le.imp fun _ h j => Nat.le_of_dvd (pow_pos (by have := S.P₀_ge j; omega) _) (h j).2
abbrev pr (i : S.reg.PrimePointIndex) : ℕ := i.2.1.1.1
abbrev β (S : Setup R Kd) (j : ℕ) : ℕ := S.N j * S.P₀ j
instance (i : S.reg.PrimePointIndex) : Fact (i.2.1.1.1).Prime := ⟨i.2.1.1.2⟩
theorem pr_in (i : S.reg.PrimePointIndex) : S.P₀ i.1 < pr i ∧ pr i ≤ 2 * S.P₀ i.1 := S.MemDyadicInterval _ _ i.2.1.2
abbrev SmB (Y : ∀ i : S.reg.PrimePointIndex, Setoid (S.Hat i.1)) : Prop := HasFewClasses S.reg.most (fun i => S.LevelLogScale i.1) Y
theorem fewClasses_of_determined {Y : ∀ i : S.reg.PrimePointIndex, Setoid (S.Hat i.1)} (c : ℕ) (h : ∀ i, Det (S.P₀ i.1 ^ c) ⊤ (Y i)) : SmB Y :=
  ⟨c, .of_forall fun i => ⟨_, by rw [Nat.cast_pow, Real.log_pow]; rfl, h i⟩⟩
theorem fewClasses_ker_residue (w : ∀ i : S.reg.PrimePointIndex, S.Hat i.1 → ZMod (pr i)) : SmB fun i => Setoid.ker (w i) :=
  fewClasses_of_determined 2 fun i => (det_top _).mono (by
    have := pr_in i
    have := S.P₀_ge i.1
    rw [ZMod.card]; nlinarith)
theorem det_β : ∃ c : ℕ, ∀ j (f : S.Hat j → ZMod (β S j)), Det (S.P₀ j ^ c) ⊤ (Setoid.ker f) :=
  let ⟨c, h⟩ := N_le (S := S)
  ⟨c + 1, fun j _ => (det_top _).mono (by rw [ZMod.card, pow_succ]; exact Nat.mul_le_mul_right _ (h j))⟩
theorem to_nine (c : ℝ) : Tendsto (fun i : S.reg.PrimePointIndex => c / S.LevelLogScale i.1) S.reg.most (𝓝 0) :=
  (logScale_tendsto_atTop.const_div_atTop c).comp (fst_most S.reg)
theorem tendsto_log_card_zmod_div : Tendsto (fun i : S.reg.PrimePointIndex => Real.log (card (ZMod (pr i))) / S.LevelLogScale i.1) S.reg.most (𝓝 1) := by
  have t := (to_nine (S := S) (Real.log 2)).const_add 1
  rw [add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun i => ?_) fun i => ?_
  all_goals
    obtain ⟨a, b⟩ := pr_in i
    have l := one_le_logScale₂ (S := S) i.1
    have p : (0 : ℝ) < S.P₀ i.1 := by exact_mod_cast (by have := S.P₀_ge i.1; omega)
    simp only [ZMod.card]
  · rw [one_le_div (by linarith)]
    exact Real.log_le_log p (by exact_mod_cast a.le)
  · rw [one_add_div (by linarith)]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    rw [Setup.LevelLogScale, ← Real.log_mul p.ne' two_ne_zero]
    exact Real.log_le_log (by exact_mod_cast (by omega)) (by exact_mod_cast (by omega))
theorem to_N : ∃ c, Tendsto (fun i : S.reg.PrimePointIndex => Real.log (card (ZMod (S.N i.1))) / S.LevelLogScale i.1) S.reg.most (𝓝 c) := by
  obtain ⟨c, h⟩ := N_le (S := S)
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := c)).ultrafilter_le_nhds
    (S.U.map fun j => Real.log (card (ZMod (S.N j))) / S.LevelLogScale j) (le_principal_iff.2 (mem_map.2 (univ_mem' fun j => by
      have l := one_le_logScale₂ (S := S) j
      refine ⟨div_nonneg (Real.log_natCast_nonneg _) (by linarith), ?_⟩
      rw [div_le_iff₀ (by linarith), Setup.LevelLogScale, ← Real.log_pow, ZMod.card]
      exact Real.log_le_log (by exact_mod_cast NeZero.pos _) (by exact_mod_cast h j))))
  exact ⟨x, Tendsto.comp (g := fun j => Real.log (card (ZMod (S.N j))) / S.LevelLogScale j) hx (fst_most S.reg)⟩
theorem ev_small (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i : S.reg.PrimePointIndex in S.reg.most, n * ((pr i : ℝ) / β S i.1) ≤ ε ∧ n ≤ S.J i.1 := by
  have t : Tendsto (fun j => (n : ℝ) / S.P₀ j) S.U (𝓝 0) :=
    ((tendsto_natCast_atTop_atTop.comp S.P₀_top).mono_left S.le).const_div_atTop _
  filter_upwards [(fst_most S.reg).eventually (t.eventually_le_const hε),
    (fst_most S.reg).eventually ((S.J_top.mono_left S.le).eventually_ge_atTop n)] with i a b
  refine ⟨le_trans ?_ a, b⟩
  rw [div_eq_mul_one_div (n : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  obtain ⟨c, h⟩ := S.N_le
  have h1 := (h i.1).1
  have h2 := (pr_in i).2
  have h3 := S.P₀_ge i.1
  rw [div_le_div_iff₀ (by exact_mod_cast NeZero.pos _) (by exact_mod_cast (by omega)), one_mul]
  exact_mod_cast Nat.mul_le_mul_right _ (by nlinarith)
theorem ofNat_inj {n J : ℕ} [NeZero J] (h : n ≤ J) : Function.Injective fun a : Fin n => Fin.ofNat J a := fun a b e => by
  have := congrArg Fin.val e
  simp only [Fin.val_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact Fin.ext this

instance (j) : Nonempty (S.Ω j) := ⟨0, fun c => ⟨0, by have := (S.M_ge j c.1).1; have := S.P₀_ge j; nlinarith⟩⟩
def stp {j : ℕ} (ε : ℤˣ) (a : Fin (S.J j)) (d : S.Ω j × (Fin (S.J j) → Fin (S.N j)) → ℤ) : Equiv.Perm (S.Hat j) where
  toFun ω := (ω.1, ω.2.1, fun b => ε.1 * ω.2.2 (b + a) + d (ω.1, ω.2.1))
  invFun ω := (ω.1, ω.2.1, fun b => ε.1 * (ω.2.2 (b - a) - d (ω.1, ω.2.1)))
  left_inv ω := Prod.ext rfl (Prod.ext rfl (funext fun b => by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp))
  right_inv ω := Prod.ext rfl (Prod.ext rfl (funext fun b => by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp))

variable {Z : Zero A S.reg} {B : Bar Z}
def kv (B : Bar Z) (w : ∀ i : S.reg.PrimePointIndex, S.Hat i.1 → ZMod (pr i)) : B.Y := ptB B fun i => Setoid.ker (w i)
def bar (B : Bar Z) (x : Z.X) : B.Y := B.φ.fam fun _ => x
theorem pt_nine (h : BarLaws B) {Y Y'} (s : SmB Y) (e : ∀ i, Det 9 (Y i) (Y' i) ∧ Det 9 (Y' i) (Y i)) : ptB B Y = ptB B Y' :=
  h.sys.det Y Y' (fun _ => 9) s (to_nine _) (.of_forall e)
theorem residuePoint_eq_of_carry (h : BarLaws B) (X : ∀ i : S.reg.PrimePointIndex, S.Hat i.1 → ℤ) (hX : ∀ i ω, |X i ω| ≤ 3 * β S i.1)
    {w w' : ∀ i : S.reg.PrimePointIndex, S.Hat i.1 → ZMod (pr i)}
    (e : ∀ i ω, w i ω - (X i ω : ZMod (β S i.1)).val = w' i ω - X i ω) : kv B w = kv B w' := by
  refine pt_nine h (fewClasses_ker_residue _) fun i => ⟨det_par (fun x k => x - β S i.1 * k) fun ω => ?_,
    det_par (fun x k => x + β S i.1 * k) fun ω => ?_⟩
  all_goals
    obtain ⟨k, a, b⟩ := carry _ (hX i ω)
    have b' := congrArg (Int.cast : ℤ → ZMod (pr i)) b
    rw [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_natCast] at b'
    exact ⟨k, a, by first | linear_combination b' - e i ω | linear_combination e i ω + b' | linear_combination -b' - e i ω⟩
theorem act_residuePoint (h : BarLaws B) (g : ∀ j, S.Pm j → Equiv.Perm (S.Hat j)) (w) :
    B.act (fun j P => (S.ν j).π (g j P).symm) 1 (kv B w) = kv B fun i ω => w i (g i.1 i.2.1 ω) :=
  h.ren (fun j P => (g j P).symm) _ (fewClasses_ker_residue _)
theorem unB_one : Reg.UnB (1 : S.reg.OperatorFamilyAtPrimes) := .of_forall fun _ _ => isUnit_one
theorem act_split (g) {t} (ht : Reg.UnB t) (y) : B.act g t y = B.act g 1 (B.act 1 t y) ∧ B.act g t y = B.act 1 t (B.act g 1 y) :=
  ⟨by rw [← B.act_mul _ _ _ _ unB_one ht, mul_one, one_mul], by rw [← B.act_mul _ _ _ _ ht unB_one, mul_one, one_mul]⟩
theorem unit_cast {σ : Type} [Fintype σ] [DecidableEq σ] (F : Type) [CommRing F] {t : Matrix σ σ ℤ} (h : IsUnit t) :
    IsUnit (intCastMatrix₂ F t) := h.map (Int.castRingHom F).mapMatrix
theorem cast_one {σ : Type} [Fintype σ] [DecidableEq σ] (F : Type) [CommRing F] : intCastMatrix₂ F (1 : Matrix σ σ ℤ) = 1 :=
  map_one (Int.castRingHom F).mapMatrix
theorem cast_mul {σ : Type} [Fintype σ] [DecidableEq σ] (F : Type) [CommRing F] (s t : Matrix σ σ ℤ) :
    intCastMatrix₂ F (s * t) = intCastMatrix₂ F s * intCastMatrix₂ F t := map_mul (Int.castRingHom F).mapMatrix s t
theorem bar_mv (g) {t : ∀ j, Matrix (S.σ j) (S.σ j) ℤ} (u : ∀ j, IsUnit (t j)) {x} (hx : x ∈ Z.K)
    (hx' : Z.mv g (fun j => intCastMatrix₂ ℚ (t j)) x ∈ Z.K) :
    bar B (Z.mv g (fun j => intCastMatrix₂ ℚ (t j)) x) = B.act (fun j _ => g j) (fun j _ => intCastMatrix₂ _ (t j)) (bar B x) :=
  (B.act_fam (fun j _ => g j) (fun j _ => t j) (.of_forall fun j _ => unit_cast _ (u j)) x hx _ hx' fun _ => rfl).symm
theorem sz_one : Reg.IsInvertibleOfBoundedSize (R := S.reg) (P := fun _ => Unit) fun _ _ => 1 := ⟨0, .of_forall fun j _ => ⟨by simp, fun a b => by
  simp only [Matrix.one_apply]; split_ifs <;> simp⟩⟩
theorem rename_mem₂ (g : ℕ → GG Name) {y} (hy : y ∈ bar B '' Z.K) : B.act (fun j _ => g j) 1 y ∈ bar B '' Z.K := by
  obtain ⟨x, hx, rfl⟩ := hy
  have m := (Z.mv_mem g (fun _ => 1) sz_one x).2 hx
  refine ⟨_, m, (bar_mv g (fun _ => isUnit_one) hx m).trans ?_⟩
  simp only [cast_one]
  rfl
theorem row_add {j} {F : Type} [CommRing F] (u u' : S.V j → F) (ω : S.Hat j) (r) :
    row (fun v => u v + u' v) ω r = row u ω r + row u' ω r := by simp only [Setup.row, add_mul, Finset.sum_add_distrib]
theorem row_cast {j} {F : Type} [CommRing F] (u : S.V j → ℤ) (ω : S.Hat j) (r) :
    row (fun v => (u v : F)) ω r = (row u ω r : ℤ) := by simp [Setup.row]

end At
end HeightLimitLattices
