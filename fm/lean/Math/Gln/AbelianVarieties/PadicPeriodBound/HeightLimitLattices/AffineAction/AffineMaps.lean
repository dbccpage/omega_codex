import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.PeriodBound.JetsAtTorsionPoints
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Basic

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone MumfordTateTateForms Setup Arena
universe u v
namespace Ca

theorem translationMatrix_mul {G : Type} [Group G] [Fintype G] (F : Type) [CommRing F] (k k' : G) : rightTranslationMatrix₂ F (k * k') = rightTranslationMatrix₂ F k * rightTranslationMatrix₂ F k' := by
  classical
  ext a b
  simp only [rightTranslationMatrix₂, Matrix.mul_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc]
theorem permKronecker_mul {G σ F : Type} [Group G] [Fintype G] [Fintype σ] [CommRing F] (k k' : G) (t t' : Matrix σ σ F) :
    kr F k t * kr F k' t' = kr F (k' * k) (t * t') := by
  rw [kr, kr, kr, _root_.mul_inv_rev, translationMatrix_mul, Matrix.mul_kronecker_mul]
theorem permKronecker_one {G σ F : Type} [Group G] [DecidableEq σ] [CommRing F] [DecidableEq (G × σ)] :
    kr F (1 : G) (1 : Matrix σ σ F) = 1 := by
  ext ⟨a, s⟩ ⟨b, t⟩
  by_cases h : a = b <;> by_cases h' : s = t <;> simp [kr, rightTranslationMatrix₂, Matrix.one_apply, h, h']
theorem isUnit_permKronecker {G σ F : Type} [Group G] [Fintype G] [Fintype σ] [DecidableEq σ] [CommRing F] [DecidableEq (G × σ)]
    (k : G) (t t' : Matrix σ σ F) (e : t * t' = 1) : IsUnit (kr F k t) :=
  IsUnit.of_mul_eq_one (kr F k⁻¹ t') (by rw [permKronecker_mul, e, inv_mul_cancel, permKronecker_one])
theorem permKronecker_map {G σ F F' : Type} [Group G] [CommRing F] [CommRing F'] (f : F →+* F') (k : G) (t : Matrix σ σ F) :
    (kr F k t).map f = kr F' k (t.map f) := by
  ext ⟨a, s⟩ ⟨b, t⟩
  by_cases h : a * k⁻¹ = b <;> simp [kr, rightTranslationMatrix₂, h]
theorem permKronecker_apply_eq_or_zero {G σ F : Type} [Group G] [CommRing F] (k : G) (t : Matrix σ σ F) (x y) :
    kr F k t x y = t x.2 y.2 ∨ kr F k t x y = 0 := by
  by_cases h : x.1 * k⁻¹ = y.1 <;> simp [kr, rightTranslationMatrix₂, h]

variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}

theorem one_le_logScale (S : Setup R Kd) (j) : 1 ≤ S.LevelLogScale j := by
  have h : (3 : ℝ) ≤ S.P₀ j := by exact_mod_cast S.P₀_ge j
  rw [Setup.LevelLogScale, Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

def th (k : ∀ j, S.G j) (h : ∀ j, Aff R (S.C j) (S.L j)) : S.reg.tower.Mat := fun j => kr _ (k j) (S.τ j (h j))

theorem th_mul (hT : MonomialMatrixTauStatement) (k k' : ∀ j, S.G j) (h h') (j) : th k h j * th k' h' j = th (k' * k) (h' * h) j := by
  refine (permKronecker_mul _ _ _ _).trans ?_
  exact congrArg _ ((hT.1 _ _ _ _).mul _ _).symm

theorem th_inv (hT : MonomialMatrixTauStatement) (k : ∀ j, S.G j) (h h' : ∀ j, Aff R (S.C j) (S.L j)) (e : h' * h = 1) :
    Tower.Inv (th k h) := .of_forall fun j => by
  refine @isUnit_permKronecker _ _ _ _ _ _ _ _ (_) _ _ (S.τ j (h' j)) ?_
  refine ((hT.1 _ _ _ _).mul _ _).symm.trans ?_
  rw [show h' j * h j = 1 from congrFun e j]
  exact (hT.1 _ _ _ _).one _

def Ent (L : Type) [Field L] (m : ℝ) (x : L) : Prop := IsIntegral ℤ x ∧ ∀ σ : L →+* ℂ, ‖σ x‖ ≤ m

theorem th_int (hT : MonomialMatrixTauStatement) (k : ∀ j, S.G j) (h : ∀ j, Aff R (S.C j) (S.L j)) {m : ℝ} (hm : 1 ≤ m)
    (ha : ∀ j r r', Ent _ m ((h j).a r r')) (hb : ∀ j r c, Ent _ m ((h j).b r c)) : Tower.Int (th k h) := by
  have h1 : (1 : ℝ) ≤ (card R + 1) * m := one_le_mul_of_one_le_of_one_le (by simp) hm
  refine ⟨Real.log ((card R + 1) * m), .of_forall fun j x y => ?_⟩
  rcases permKronecker_apply_eq_or_zero (k j) (S.τ j (h j)) x y with e | e <;> rw [th, e]
  swap
  · exact ⟨isIntegral_zero, fun σ => by simpa using (Real.exp_pos _).le⟩
  refine ⟨?_, fun σ => ?_⟩
  · let h₀ : Aff R (S.C j) (𝓞 (S.L j)) := ⟨fun r r' => ⟨_, (ha j r r').1⟩, fun r c => ⟨_, (hb j r c).1⟩⟩
    have : S.τ j (h j) = (S.τ j h₀).map (algebraMap _ _) := (hT.1 _ _ _ _).map (algebraMap (𝓞 (S.L j)) (S.L j)) h₀
    rw [this]
    exact (S.τ j h₀ _ _).2
  · have b := (hT.1 R (S.C j) (Fin (S.J j)) (S.T j)).bd (Aff.map σ (h j)) m hm (fun r r' => (ha j r r').2 σ)
      (fun r c => (hb j r c).2 σ) x.2 y.2
    rw [(hT.1 _ _ _ _).map] at b
    refine le_trans b ?_
    rw [← Real.exp_log (x := _ ^ _) (by positivity), Real.log_pow, mul_comm]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg h1))
    have := one_le_logScale S j
    have h2 := (S.T_le j).trans (S.H₀_le j)
    have h3 : (0 : ℝ) ≤ S.T j := Nat.cast_nonneg _
    change _ ≤ S.H j
    unfold Setup.LevelLogScale at this
    nlinarith

theorem ent_int (L : Type) [Field L] {m : ℝ} (z : ℤ) (h : |(z : ℝ)| ≤ m) : Ent L m (z : L) :=
  ⟨isIntegral_algebraMap (R := ℤ) (x := z), fun σ => by rw [map_intCast, Complex.norm_intCast]; exact h⟩

theorem th_keeps (hT : MonomialMatrixTauStatement) (W : LimitConeOverField A S.reg.tower) (k : ∀ j, S.G j) (h : ∀ j, (Aff R (S.C j) (S.L j))ˣ) {m : ℝ}
    (d : ℕ) (d0 : d ≠ 0) (hm : (d : ℝ) ≤ m) (ha : ∀ j r r', Ent _ m ((h j).1.a r r' * d))
    (hb : ∀ j r c, Ent _ m ((h j).1.b r c)) :
    Iso (W.op (th k fun j => (h j).1)) ∧ ∀ x ∈ W.K, W.op (th k fun j => (h j).1) x ∈ W.K := by
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero d0
  have i := th_inv hT k (fun j => (h j).1) (fun j => (h j)⁻¹.1) (funext fun j => (h j).inv_mul)
  refine ⟨.of (W.op_iso _ i).1 (W.op_iso _ i).2, W.op_mem _ _ (th 1 fun j => Aff.lin (diagonal fun _ => (d : S.L j))) i
    (th_inv hT _ _ (fun j => Aff.lin (diagonal fun _ => (d : S.L j)⁻¹)) (funext fun j => ?_)) (th_int hT _ _ (d1.trans hm) ?_ ?_)
    (th_int hT _ _ (d1.trans hm) ?_ ?_) (.of_forall fun j => th_mul hT _ _ _ _ j)⟩
  · have : (d : S.L j) ≠ 0 := by exact_mod_cast d0
    rw [Pi.mul_apply, ← map_mul, diagonal_mul_diagonal]
    simp [this]
  · intro j r r'
    change Ent _ m (((h j).1.a * diagonal fun _ => (d : S.L j) : Matrix R R (S.L j)) r r')
    rw [mul_diagonal]; exact ha j r r'
  · intro j r c
    change Ent _ m (((h j).1.a * (0 : Matrix R (S.C j) (S.L j)) + (h j).1.b : Matrix R (S.C j) (S.L j)) r c)
    rw [Matrix.mul_zero, zero_add]; exact hb j r c
  · intro j r r'
    change Ent _ m ((diagonal fun _ => (d : S.L j)) r r')
    rw [diagonal_apply]
    split_ifs
    · simpa using ent_int (S.L j) (m := m) d (by simpa using hm)
    · simpa using ent_int (S.L j) (m := m) 0 (by simp; linarith)
  · intro j r c
    exact (show Ent (S.L j) m 0 by simpa using ent_int (S.L j) (m := m) 0 (by simp; linarith))

variable {Ar : Arena A S} {V : S.reg.tower.Sight} {Lk : Ar.Lk V}

theorem th_red (hT : MonomialMatrixTauStatement) (Ls : SubLaws Lk) (k : ∀ j, S.G j) (h : ∀ j, (Aff R (S.C j) (S.L j))ˣ) (hc : S.AC)
    (p : PolC hc) (e : ∀ j q, Aff.map (V.σ j q) (h j).1 = (hc j).1) (x) :
    Lk.red (Ar.W.op (th k fun j => (h j).1) x) = sub Lk (fun j _ => k j) hc (Lk.red x) := by
  refine (Lk.off_red _ _ (Ls.tame _ _ p) (th_inv hT k _ (fun j => (h j)⁻¹.1) (funext fun j => (h j).inv_mul))
    ⟨0, le_rfl, fun ε hε => .of_forall fun j q => ⟨0, by simp; positivity, fun v _ => ?_⟩⟩ x).symm
  have : (th k (fun j => (h j).1) j).map (V.σ j q) = kr ℂ (k j) (S.τ j (hc j).1) := by
    rw [← e j q]
    exact (permKronecker_map _ _ _).trans (congrArg _ ((hT.1 _ _ _ _).map _ _).symm)
  beta_reduce
  rw [this]
  simp only [sub_self, zero_mulVec, Pi.zero_apply, norm_zero]
  simp
  positivity

theorem sub_swap (Ls : SubLaws Lk) {k₁ k₂ k₃ k₄ : ∀ j, V.P j → S.G j} {h₁ h₂ h₃ h₄ : S.AC} (p₁ : PolC h₁) (p₂ : PolC h₂)
    (p₃ : PolC h₃) (p₄ : PolC h₄) (ek : k₁ * k₂ = k₃ * k₄) (eh : h₁ * h₂ = h₃ * h₄) (y) :
    sub Lk k₂ h₂ (sub Lk k₁ h₁ y) = sub Lk k₄ h₄ (sub Lk k₃ h₃ y) := by
  rw [← Ls.mul _ _ _ _ p₁ p₂, ek, eh, Ls.mul _ _ _ _ p₃ p₄]

theorem pol_of_le {ι : ℕ → Type} (x : ∀ j, ι j → ℤ) (c : ℕ) (h : ∀ j a, |x j a| ≤ c * S.N j) : S.Pol x := by
  obtain ⟨e, he⟩ := S.N_le
  refine ⟨c + e, .of_forall fun j a => ?_⟩
  have p := S.P₀_ge j
  have h1 : S.N j ≤ S.P₀ j ^ e := Nat.le_of_dvd (by positivity) (he j).2
  have h2 : c ≤ S.P₀ j ^ c := (Nat.lt_pow_self (by omega)).le
  have h3 : c * S.N j ≤ S.P₀ j ^ (c + e) := by rw [pow_add]; exact Nat.mul_le_mul h2 h1
  rw [Int.norm_eq_abs]
  exact_mod_cast (h j a).trans (by exact_mod_cast h3)

theorem tr_mem (b : ∀ j, Matrix R (S.C j) ℤ) (c : ℕ) (h : ∀ j r x, |b j r x| ≤ c * S.N j) :
    (fun j => Aff.tr (b j)) ∈ S.BoundedTranslationShearSubgroup :=
  Subgroup.subset_closure (.inl ⟨b, pol_of_le _ c fun j a => h j a.1 a.2, rfl⟩)

theorem translation_mem_of_abs_le (x : ℕ → R → ℤ) (k a) (h : ∀ j r, |x j r| ≤ S.N j) : trc (S := S) x k a ∈ S.BoundedTranslationShearSubgroup :=
  tr_mem _ 1 fun j r c => by
    classical
    rw [vecMulVec_apply, Pi.single_apply]
    split_ifs
    · simpa using h j r
    · simp

theorem single_le (r : R) (z : ℕ → ℤ) (h : ∀ j, |z j| ≤ S.N j) (j r') : |(Pi.single r (z j) : R → ℤ) r'| ≤ S.N j := by
  rw [Pi.single_apply]
  split_ifs
  · exact h j
  · simp
theorem one_le_N (j) : |(1 : ℤ)| ≤ S.N j := by
  have := Nat.pos_of_ne_zero (NeZero.ne (S.N j))
  rw [abs_one]; omega

end Ca
end HeightLimitLattices
