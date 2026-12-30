import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
section
open Equiv
noncomputable section
namespace SchurFunctorLifts
def spec {n : ℕ} (a : Fin n → ℤ) : IntLaurentPolynomialRing n →+* IntLaurentPolynomialRing 1 := AddMonoidAlgebra.mapDomainRingHom ℤ
  ({ toFun := fun w _ => ∑ i, w i * a i
     map_zero' := by ext; simp
     map_add' := fun v w => by ext; simp [add_mul, Finset.sum_add_distrib] } : W n →+ W 1)
def A1 : Prop := ForAllBasedRingData fun n R _ _ D => ∀ (g : Gal D n) (φ : R →+* IntLaurentPolynomialRing 1) (a : Fin n → ℤ),
  (∀ ρ, HasNonnegCoeffs (φ (D.b ρ)) ∧ φ (D.b ρ) ≠ 0) → φ D.π = ∑ i, laurentMonomial₃ (fun _ => a i) → φ (D.θ D.π) = ∑ i, laurentMonomial₃ (fun _ => -a i) →
  ∃ s : Perm (Fin n), ∀ x, φ x = spec (a ∘ s) (g.k x)
end SchurFunctorLifts
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeTowerSuccessor
variable {n : ℕ}

theorem element_eq_of_coords_eq_from (t : LevelTower₂ n) (c : ∀ l, (t.L l).B) : ∀ (k l : ℕ) (M M' : ℕ → ℤ),
    (∀ q, l ≤ q → M q = M' q) → t.sg c k l M = t.sg c k l M'
  | 0, _, _, _, _ => rfl
  | k + 1, l, M, M', h => by
    show (t.S l).rep (t.sg c k (l + 1) M) (M l) = (t.S l).rep (t.sg c k (l + 1) M') (M' l)
    rw [element_eq_of_coords_eq_from t c k (l + 1) M M' fun q hq => h q (by omega), h l le_rfl]

theorem s_succ (t : LevelTower₂ n) (k : ℕ) (M M' : ℕ → ℤ) (j : ℤ) (h0 : M' 0 = j)
    (h : ∀ q, 1 ≤ q → M' q = M q) : t.s (k + 1) 0 M' = (t.S 0).rep (t.s k 1 M) j := by
  show (t.S 0).rep (t.sg _ k 1 M') (M' 0) = (t.S 0).rep (t.sg _ k 1 M) j
  rw [element_eq_of_coords_eq_from t _ k 1 M' M h, h0]

end LatticeTowerSuccessor

theorem edge0 (h : DpL) (_h' : Lat) : EdgeAtBaseLevel := by
  intro n t m kit up hm base
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have ok : (t.S 0).Ok := (up 0 hm).1
  show ∀ᶠ M in D (k + 1) 0, 1 ≤ (t.L 0).T (t.s (k + 1) 0 M) (t.s (k + 1) 0 (M + dl 0))
  refine (h.2.2.2.2.1 k 0 _).2 (Filter.Eventually.of_forall fun M => ?_)
  have hbt : (t.L 0).bt (t.S 0).y (er (t.S 0).x) ≠ 0 := fun h0 =>
    ok.yx (le_antisymm (Int.toNat_eq_zero.1 h0) (((t.L 0).βn (t.S 0).y).1 _))
  have hb := kit.2.1 n (t.L 0) (t.S 0).x (t.S 0).y ok.xI ok.one_le_T_unit hbt
  have e1 := ok.repl (t.s k 1 M)
  have e2 := (tendsto_atTop_add_const_right atTop (1 : ℤ) tendsto_id).eventually e1
  filter_upwards [e1, e2] with j h1 h2
  have a1 : t.s (k + 1) 0 (Function.update M 0 j) = (t.S 0).rep (t.s k 1 M) j :=
    LatticeTowerSuccessor.s_succ t k M _ j (by simp) fun q hq => by
      rw [Function.update_of_ne (by omega)]
  have a2 : t.s (k + 1) 0 (Function.update M 0 j + dl 0) = (t.S 0).rep (t.s k 1 M) (j + 1) :=
    LatticeTowerSuccessor.s_succ t k M _ (j + 1) (by simp [dl]) fun q hq => by
      have : q ≠ 0 := by omega
      simp [dl, Function.update_of_ne this, Pi.single_eq_of_ne this]
  rw [a1, a2]
  have h3 : (t.L 0).h (t.S 0).x ((t.S 0).rep (t.s k 1 M) (j + 1)) = j + 1 := h2.1
  have hw : (t.L 0).h (t.S 0).x ((t.S 0).rep (t.s k 1 M) (j + 1)) =
      (t.L 0).h (t.S 0).x ((t.S 0).rep (t.s k 1 M) j) + 1 := by rw [h1.1, h3]
  have hT := hb.2.2.2.2.1 _ _ hw
  rw [h1.2.2 _ h3, if_pos rfl, base.2.1] at hT
  have : (t.L 0).T ((t.S 0).rep (t.s k 1 M) j) ((t.S 0).rep (t.s k 1 M) (j + 1)) = 1 := by
    exact_mod_cast hT
  omega

end SchurFunctorLifts.LL
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeIndexMembership
variable {n : ℕ}

theorem I_eq (t : LevelTower₂ n) (m : ℕ) (h : t.Up m) :
    ∀ l ≤ m, (t.L l).I = (t.L 0).I \ (range l).image t.x := by
  intro l
  induction l with
  | zero => intro _; simp
  | succ l ih =>
    intro hl
    have ok := (h l (by omega)).1
    have e1 : (t.L (l + 1)).I = (t.L l).I.erase (t.S l).x := ok.I'
    rw [e1, ih (by omega), range_add_one, image_insert, sdiff_insert]
    rfl

theorem x_mem (t : LevelTower₂ n) (m : ℕ) (h : t.Up m) : ∀ l < m, t.x l ∈ (t.L l).I :=
  fun l hl => (h l hl).1.xI

theorem x_ne (t : LevelTower₂ n) (m : ℕ) (h : t.Up m) {a b : ℕ} (hab : a < b) (hb : b < m) : t.x a ≠ t.x b := by
  intro e
  have h1 := x_mem t m h b hb
  rw [I_eq t m h b hb.le, Finset.mem_sdiff] at h1
  exact h1.2 (mem_image.2 ⟨a, mem_range.2 hab, e⟩)

end LatticeIndexMembership

theorem xI : TowerVariableSets := by
  intro n t m _ h
  refine ⟨LatticeIndexMembership.I_eq t m h, LatticeIndexMembership.x_mem t m h, ?_⟩
  intro a ha b hb e
  have ha' : a < m := by simpa using ha
  have hb' : b < m := by simpa using hb
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd e (LatticeIndexMembership.x_ne t m h hab hb')
  · exact hab
  · exact absurd e.symm (LatticeIndexMembership.x_ne t m h hab ha')

end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL

theorem pull : Pull := by
  intro n Λ L L' S hyp a' c C hC hpos hle J hJ
  by_contra hcon
  have hav : IsAveragedAdjacency Λ S := by
    obtain ⟨_, _, _, _, h⟩ := hyp
    exact h
  have hz : ∀ j ∈ J, S.X a' j c = 0 := by
    intro j hj
    refine ENNReal.tsum_eq_zero.2 fun w => ?_
    by_cases hw : L.h S.x w = j
    · rw [if_pos hw]
      by_cases h1 : L.Tb (S.rep a' j) w = 0
      · rw [h1, zero_mul]
      · by_cases h2 : S.classMultiplicity₂ w c = 0
        · rw [h2]
          simp
        · exact absurd ⟨j, hj, w, hw, pos_iff_ne_zero.2 h1, Nat.pos_of_ne_zero h2⟩ hcon
    · rw [if_neg hw]
  have h0 : Λ.L (fun j => S.X a' j c) = 0 :=
    Λ.lim1 _ ⟨C, hC, hle⟩ (Filter.mem_of_superset hJ hz)
  rw [hav a' c, h0] at hpos
  exact lt_irrefl _ hpos

end SchurFunctorLifts.LL

end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LevelFatouInequality
variable {n : ℕ} {L : Lev n} {L' : Lv0 n} (S : PreLevelTowerStep L.toLv0 L')

def ClassSumAtLevel (a : L'.B) (j : ℤ) (c : L'.B) : ℝ≥0∞ :=
  ∑' w, if L.h S.x w = j then L.Tb (S.rep a j) w * S.classMultiplicity₂ w c else 0

theorem bt_ne_zero_of_basis_coeff_ne_zero (M : Lv0 n) (a : M.B) (d : W n) (h : (M.β (M.𝓑.b a)).coeff d ≠ 0) : M.bt a d ≠ 0 := by
  have := (M.βn a).1 d
  unfold Lv0.bt
  omega

theorem tsum_clc_mul_bt (hD : Der) (hS : S.Ok) (w : L.B) (d : W n) (hd : d S.x = 0) :
    ∑' c, (S.classMultiplicity₂ w c : ℝ≥0∞) * L'.bt c d = L.bt w (d + L.h S.x w • er S.x) := by
  have h6 := (hD n L.toLv0 L' S hS).2.2.2.2.2.1 w d hd
  have h7 : L.bt w (d + L.h S.x w • er S.x) =
      ∑ c ∈ (L'.𝓑.b.repr (S.cl w)).support, S.classMultiplicity₂ w c * L'.bt c d := by
    exact_mod_cast h6
  rw [h7, tsum_eq_sum (s := (L'.𝓑.b.repr (S.cl w)).support)]
  · push_cast; rfl
  · intro c hc
    have : S.classMultiplicity₂ w c = 0 := by simp [PreLevelTowerStep.classMultiplicity₂, Finsupp.notMem_support_iff.mp hc]
    simp [this]

theorem mTb_split (h0 : LevelHeightBasicFacts) (h1 : LevelSaturationBase) (hS : S.Ok) (b b' : L.B) (j : ℤ)
    (hb : L.h S.x b = j) (hb' : L.h S.x b' = j + 1)
    (hN : ∀ w, L.h S.x w = j + 1 → L.N S.y b w = if w = b' then 1 else 0)
    (D : W n) (hDx : D S.x = j) :
    L.mTb b D = (∑' w, if L.h S.x w = j then L.Tb b w * L.bt w D else 0) + L.bt b' D := by
  obtain ⟨-, -, -, h4, h5, -⟩ := h1 n L S.x S.y hS.xI hS.one_le_T_unit (bt_ne_zero_of_basis_coeff_ne_zero _ _ _ hS.yx)
  have hh := (h0 n L.toLv0 S.x).2.1
  have key : ∀ w, L.Tb b w * L.bt w D = (if L.h S.x w = j then L.Tb b w * L.bt w D else 0) +
      (if w = b' then (L.bt b' D : ℝ≥0∞) else 0) := by
    intro w
    by_cases hw : w = b'
    · subst hw
      have hne : L.h S.x w ≠ j := by omega
      rw [if_neg hne, if_pos rfl, h5 b w (by omega), hN w hb', if_pos rfl]
      simp
    · rw [if_neg hw, add_zero]
      by_cases hj : L.h S.x w = j
      · rw [if_pos hj]
      · rw [if_neg hj]
        by_cases hz : L.bt w D = 0
        · simp [hz]
        · have hle := (hh w).2 D hz
          have hlt : j + 1 ≤ L.h S.x w := by omega
          rcases eq_or_lt_of_le hlt with e | e
          · rw [h5 b w (by omega), hN w e.symm, if_neg hw]
            simp
          · rw [h4 b w (by omega)]
            simp
  unfold Lev.mTb
  rw [tsum_congr key, ENNReal.tsum_add, tsum_ite_eq]

theorem tsum_X (hD : Der) (hS : S.Ok) (a : L'.B) (j : ℤ) (d : W n) (hd : d S.x = 0) :
    ∑' c, ClassSumAtLevel S a j c * L'.bt c d =
      ∑' w, if L.h S.x w = j then L.Tb (S.rep a j) w * L.bt w (d + j • er S.x) else 0 := by
  unfold ClassSumAtLevel
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun w => ?_
  by_cases hw : L.h S.x w = j
  · simp only [if_pos hw]
    simp_rw [mul_assoc]
    rw [ENNReal.tsum_mul_left, tsum_clc_mul_bt S hD hS w d hd, hw]
  · simp [hw]

theorem eb_add_smul_eq_eb_add_bt (hS : S.Ok) (a : L'.B) (b : L.B) (j : ℤ) (hb : L.h S.x b = j)
    (hc : S.cl b = L'.𝓑.b a) (d : W n) (hd : d S.x = 0) :
    L.eb b (d + j • er S.x) = L'.eb a d + L.bt b (d + (j - 1) • er S.x) := by
  have ht : ∀ d' : W n, d' S.x = 0 → L'.bt a d' = L.bt b (d' + j • er S.x) := by
    intro d' h'
    unfold Lv0.bt
    rw [← hc, hS.top b d' h', hb]
  have e1 : L.bt b (d + j • er S.x - er S.x) +
      ∑ i ∈ L.I.erase S.x, L.bt b (d + j • er S.x - er i) =
      ∑ i ∈ L.I, L.bt b (d + j • er S.x - er i) :=
    Finset.add_sum_erase L.I (fun i => L.bt b (d + j • er S.x - er i)) hS.xI
  have e2 : ∑ i ∈ L.I.erase S.x, L.bt b (d + j • er S.x - er i) =
      ∑ i ∈ L'.I, L'.bt a (d - er i) := by
    rw [hS.I']
    refine Finset.sum_congr rfl fun i hi => ?_
    have hix : S.x ≠ i := fun e => (Finset.mem_erase.mp hi).1 e.symm
    have h0 : (d - er i) S.x = 0 := by
      simp [hd, er, hix]
    rw [ht _ h0]
    congr 1
    abel
  have e3 : d + j • er S.x - er S.x = d + (j - 1) • er S.x := by
    rw [sub_smul, one_smul]
    abel
  unfold Lv0.eb
  rw [← e1, e2, e3, add_comm]

theorem core (h0 : LevelHeightBasicFacts) (h1 : LevelSaturationBase) (hD : Der) (hS : S.Ok) (a : L'.B) (j : ℤ)
    (g1 : L.h S.x (S.rep a j) = j) (g2 : S.cl (S.rep a j) = L'.𝓑.b a)
    (g3 : ∀ w, L.h S.x w = j + 1 → L.N S.y (S.rep a j) w = if w = S.rep a (j + 1) then 1 else 0)
    (g4 : L.h S.x (S.rep a (j + 1)) = j + 1) (d : W n) (hd : d S.x = 0) :
    (∑' c, ClassSumAtLevel S a j c * L'.bt c d) + L.bt (S.rep a (j + 1)) (d + j • er S.x) +
        L.df (S.rep a j) (d + j • er S.x) =
      L'.eb a d + L.bt (S.rep a j) (d + (j - 1) • er S.x) := by
  have hDx : (d + j • er S.x) S.x = j := by simp [hd, er]
  have hm := mTb_split S h0 h1 hS _ _ j g1 g4 g3 _ hDx
  rw [tsum_X S hD hS a j d hd, ← hm]
  unfold Lev.df
  rw [add_tsub_cancel_of_le (show L.mTb _ _ ≤ _ from L.hb _ _), eb_add_smul_eq_eb_add_bt S hS a _ j g1 g2 d hd]
  push_cast
  rfl

theorem ev_good (hS : S.Ok) (a : L'.B) : ∀ᶠ j in atTop, L.h S.x (S.rep a j) = j ∧
    S.cl (S.rep a j) = L'.𝓑.b a ∧
    (∀ w, L.h S.x w = j + 1 → L.N S.y (S.rep a j) w = if w = S.rep a (j + 1) then 1 else 0) ∧
    L.h S.x (S.rep a (j + 1)) = j + 1 := by
  have h1 := hS.repl a
  have h2 := (tendsto_atTop_add_const_right atTop (1 : ℤ) tendsto_id).eventually h1
  filter_upwards [h1, h2] with j p q
  exact ⟨p.1, p.2.1, p.2.2, q.1⟩

theorem part_a (Λ : Lim) (hD : Der) (hS : S.Ok) (a c : L'.B) :
    (L'.T a c : ℝ≥0∞) ≤ Λ.L fun j => ClassSumAtLevel S a j c := by
  have e : ∀ᶠ j in atTop, (fun _ : ℤ => (L'.T a c : ℝ≥0∞)) j ≤ ClassSumAtLevel S a j c := by
    filter_upwards [(hD n _ _ S hS).1 a c, hS.repl c] with j e1 e3
    have hc1 : S.classMultiplicity₂ (S.rep c j) c = 1 := by simp [PreLevelTowerStep.classMultiplicity₂, e3.2.1]
    calc (L'.T a c : ℝ≥0∞) = L.T (S.rep a j) (S.rep c j) := by rw [e1]
      _ ≤ L.Tb (S.rep a j) (S.rep c j) := L.ha _ _
      _ = (if L.h S.x (S.rep c j) = j then L.Tb (S.rep a j) (S.rep c j) * S.classMultiplicity₂ (S.rep c j) c else 0) := by
        rw [if_pos e3.1, hc1]
        simp
      _ ≤ ClassSumAtLevel S a j c := ENNReal.le_tsum (f := fun w => if L.h S.x w = j then L.Tb (S.rep a j) w * S.classMultiplicity₂ w c else 0) (S.rep c j)
  calc (L'.T a c : ℝ≥0∞) = Λ.L fun _ => (L'.T a c : ℝ≥0∞) := (Λ.const _).symm
    _ ≤ _ := Λ.mono _ _ e

theorem L_sum (Λ : Lim) {ι : Type} (F : Finset ι) (f : ι → ℤ → ℝ≥0∞) :
    Λ.L (fun j => ∑ c ∈ F, f c j) = ∑ c ∈ F, Λ.L (f c) := by
  induction F using Finset.induction_on with
  | empty => simpa using Λ.const 0
  | insert c F hc ih =>
    rw [Finset.sum_insert hc, ← ih, ← Λ.add]
    congr 1
    funext j
    simp [Finset.sum_insert hc]

theorem fatou (Λ : Lim) {ι : Type} (f : ι → ℤ → ℝ≥0∞) (k : ι → ℝ≥0∞) (hk : ∀ c, k c ≠ ∞) :
    ∑' c, Λ.L (f c) * k c ≤ Λ.L (fun j => ∑' c, f c j * k c) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have e : ∑ c ∈ F, Λ.L (f c) * k c = Λ.L (fun j => ∑ c ∈ F, k c * f c j) := by
    rw [L_sum Λ F (fun c j => k c * f c j)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Λ.smul _ _ (hk c), mul_comm]
  rw [e]
  refine Λ.mono _ _ (Eventually.of_forall fun j => ?_)
  simp_rw [mul_comm (k _)]
  exact ENNReal.sum_le_tsum F

theorem part_b (Λ : Lim) (h0 : LevelHeightBasicFacts) (h1 : LevelSaturationBase) (hD : Der) (hS : S.Ok) (a : L'.B) (d : W n) :
    ∑' c, (Λ.L fun j => ClassSumAtLevel S a j c) * L'.bt c d ≤ L'.eb a d := by
  by_cases hd : d S.x = 0
  · refine (fatou Λ (fun c j => ClassSumAtLevel S a j c) (fun c => (L'.bt c d : ℝ≥0∞)) fun c => ENNReal.natCast_ne_top _).trans ?_
    have ht := Λ.telescopingLe (fun j => ∑' c, ClassSumAtLevel S a j c * L'.bt c d) (fun _ => (L'.eb a d : ℝ≥0∞))
      (fun j => (L.bt (S.rep a j) (d + (j - 1) • er S.x) : ℝ≥0∞))
      (Eventually.of_forall fun j => ENNReal.natCast_ne_top _) (by
        filter_upwards [ev_good S hS a] with j g
        have := core S h0 h1 hD hS a j g.1 g.2.1 g.2.2.1 g.2.2.2 d hd
        rw [← this, add_sub_cancel_right]
        exact le_self_add)
    rwa [Λ.const] at ht
  · have hz : ∀ c, L'.bt c d = 0 := by
      intro c
      by_contra hc
      have hne : (L'.β (L'.𝓑.b c)).coeff d ≠ 0 := by
        intro e
        exact hc (by simp [Lv0.bt, e])
      exact hd (L'.βI c d hne S.x (by simp [hS.I']))
    simp [hz]

end LevelFatouInequality
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL

theorem nextLevelIdentity_holds : NextLevelIdentity := by
  intro n Λ L L' S h0 h1 hD hS
  exact ⟨fun a c => LevelFatouInequality.part_a S Λ hD hS a c, fun a d => LevelFatouInequality.part_b S Λ h0 h1 hD hS a d⟩

theorem star : Star := by
  rintro n Λ L L' S ⟨h0, h1, hD, hS, -⟩ a
  filter_upwards [LevelFatouInequality.ev_good S hS a] with j g d hd
  exact LevelFatouInequality.core S h0 h1 hD hS a j g.1 g.2.1 g.2.2.1 g.2.2.2 d hd

end SchurFunctorLifts.LL
end
end
section
open Filter Topology Finset
open scoped ENNReal
noncomputable section
namespace SchurFunctorLifts.LL.DensityOneMeans

def U : Ultrafilter ℕ := hyperfilter ℕ
theorem U_le : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
def ul (f : ℕ → ℝ≥0∞) : ℝ≥0∞ := (U.map f).lim
theorem tendsto_ultrafilterLimit (f : ℕ → ℝ≥0∞) : Tendsto f U (𝓝 (ul f)) := (U.map f).le_nhds_lim
theorem ultralimit_eq_of_tendsto {f : ℕ → ℝ≥0∞} {a : ℝ≥0∞} (h : Tendsto f U (𝓝 a)) : ul f = a :=
  tendsto_nhds_unique (tendsto_ultrafilterLimit f) h
theorem ultrafilterLimit_mono {f g : ℕ → ℝ≥0∞} (h : ∀ᶠ K in (U : Filter ℕ), f K ≤ g K) : ul f ≤ ul g :=
  le_of_tendsto_of_tendsto (tendsto_ultrafilterLimit f) (tendsto_ultrafilterLimit g) h

def e (K : ℕ) : ℝ≥0∞ := 2 * (K : ℝ≥0∞)⁻¹
theorem e_t : Tendsto e atTop (𝓝 0) := by
  have := ENNReal.Tendsto.const_mul (a := 2) ENNReal.tendsto_inv_nat_nhds_zero (Or.inr (by simp))
  show Tendsto (fun K : ℕ => 2 * (K : ℝ≥0∞)⁻¹) atTop (𝓝 0)
  simpa using this
theorem e_U : Tendsto e U (𝓝 0) := e_t.mono_left U_le

def cK (K : ℕ) : ℝ≥0∞ := 2 * ((K : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) + 1)⁻¹)
def w (K j : ℕ) : ℝ≥0∞ := ((K - j : ℕ) : ℝ≥0∞) * cK K

theorem inv1 (K : ℕ) : ((K : ℝ≥0∞) + 1)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 le_add_self
theorem inv2 (K : ℕ) : ((K : ℝ≥0∞) + 1)⁻¹ ≤ (K : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
theorem cK_le_e (K : ℕ) : cK K ≤ e K := by
  unfold cK e
  gcongr
  calc (K : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) + 1)⁻¹ ≤ (K : ℝ≥0∞)⁻¹ * 1 := by gcongr; exact inv1 K
    _ = _ := mul_one _
theorem auxConstant_mul_succ_le (K : ℕ) : cK K * ((K : ℝ≥0∞) + 1) ≤ e K := by
  have h : ((K : ℝ≥0∞) + 1)⁻¹ * ((K : ℝ≥0∞) + 1) = 1 :=
    ENNReal.inv_mul_cancel (by simp) (by simp)
  unfold cK e
  calc 2 * ((K : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) + 1)⁻¹) * ((K : ℝ≥0∞) + 1)
      = 2 * ((K : ℝ≥0∞)⁻¹ * (((K : ℝ≥0∞) + 1)⁻¹ * ((K : ℝ≥0∞) + 1))) := by
        simp only [mul_assoc]
    _ = _ := by rw [h, mul_one]
    _ ≤ _ := le_rfl
theorem w_le (K j : ℕ) : w K j ≤ e K := by
  have h1 : ((K - j : ℕ) : ℝ≥0∞) ≤ K := by exact_mod_cast Nat.sub_le K j
  unfold w cK e
  calc ((K - j : ℕ) : ℝ≥0∞) * (2 * ((K : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) + 1)⁻¹))
      ≤ (K : ℝ≥0∞) * (2 * ((K : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) + 1)⁻¹)) := by gcongr
    _ = 2 * (((K : ℝ≥0∞) * (K : ℝ≥0∞)⁻¹) * ((K : ℝ≥0∞) + 1)⁻¹) := by ring
    _ ≤ 2 * (1 * (K : ℝ≥0∞)⁻¹) :=
        mul_le_mul' le_rfl (mul_le_mul' (ENNReal.mul_inv_le_one _) (inv2 K))
    _ = _ := by rw [one_mul]
theorem w_anti (K : ℕ) : Antitone (w K) := by
  intro j j' h
  unfold w
  gcongr
theorem w_top (K : ℕ) : w K K = 0 := by simp [w]
theorem w_succ {K j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ K) : w K (j - 1) = w K j + cK K := by
  have : K - (j - 1) = (K - j) + 1 := by omega
  unfold w
  rw [this]; push_cast; rw [add_mul, one_mul]
theorem nat_sum (K : ℕ) : 2 * ∑ j ∈ range K, (K - j) = K * (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [mul_add, ih]; ring
theorem sum_w {K : ℕ} (hK : 1 ≤ K) : ∑ j ∈ range K, w K j = 1 := by
  have h0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have h1 : (K : ℝ≥0∞) * (K : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel h0 (by simp)
  have h2 : ((K : ℝ≥0∞) + 1) * ((K : ℝ≥0∞) + 1)⁻¹ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
  have h3 : (2 : ℝ≥0∞) * ((∑ j ∈ range K, (K - j) : ℕ) : ℝ≥0∞) = K * ((K : ℝ≥0∞) + 1) := by
    exact_mod_cast nat_sum K
  unfold w
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  unfold cK
  calc ((∑ j ∈ range K, (K - j) : ℕ) : ℝ≥0∞) * (2 * ((K : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) + 1)⁻¹))
      = (2 * ((∑ j ∈ range K, (K - j) : ℕ) : ℝ≥0∞)) * ((K : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) + 1)⁻¹) := by ring
    _ = ((K : ℝ≥0∞) * (K : ℝ≥0∞)⁻¹) * (((K : ℝ≥0∞) + 1) * ((K : ℝ≥0∞) + 1)⁻¹) := by rw [h3]; ring
    _ = 1 := by rw [h1, h2, one_mul]

theorem abel (v : ℕ → ℝ≥0∞) (hv : Antitone v) (z z' S : ℕ → ℝ≥0∞) (J : ℕ)
    (h : ∀ j, J ≤ j → z j + S (j + 1) ≤ z' j + S j) (m : ℕ) (hm : J ≤ m) :
    ∑ j ∈ Ico J m, v j * z j + v m * S m ≤ ∑ j ∈ Ico J m, v j * z' j + v J * S J := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm]
    calc ∑ j ∈ Ico J m, v j * z j + v m * z m + v (m + 1) * S (m + 1)
        ≤ ∑ j ∈ Ico J m, v j * z j + v m * z m + v m * S (m + 1) := by
          gcongr; exact hv (Nat.le_succ m)
      _ = ∑ j ∈ Ico J m, v j * z j + v m * (z m + S (m + 1)) := by rw [mul_add, add_assoc]
      _ ≤ ∑ j ∈ Ico J m, v j * z j + v m * (z' m + S m) :=
          add_le_add le_rfl (mul_le_mul' le_rfl (h m hm))
      _ = (∑ j ∈ Ico J m, v j * z j + v m * S m) + v m * z' m := by rw [mul_add]; ring
      _ ≤ (∑ j ∈ Ico J m, v j * z' j + v J * S J) + v m * z' m := by gcongr
      _ = _ := by ring

def A (z : ℕ → ℝ≥0∞) (J K : ℕ) : ℝ≥0∞ := ∑ j ∈ Ico J K, w K j * z j
def M (z : ℕ → ℝ≥0∞) (J : ℕ) : ℝ≥0∞ := ul (A z J)
def InfimumOfMeans (z : ℕ → ℝ≥0∞) : ℝ≥0∞ := ⨅ J, M z J

theorem M_anti (z : ℕ → ℝ≥0∞) {J J' : ℕ} (h : J ≤ J') : M z J' ≤ M z J :=
  ultrafilterLimit_mono (Eventually.of_forall fun _ => Finset.sum_le_sum_of_subset (Ico_subset_Ico_left h))
theorem Ln_le_of_M_le {z z' : ℕ → ℝ≥0∞} (J0 : ℕ) (h : ∀ J, J0 ≤ J → M z J ≤ M z' J) : InfimumOfMeans z ≤ InfimumOfMeans z' :=
  le_iInf fun J => (iInf_le _ (max J J0)).trans ((h _ (le_max_right _ _)).trans (M_anti _ (le_max_left _ _)))
theorem M_add (z z' : ℕ → ℝ≥0∞) (J : ℕ) : M (z + z') J = M z J + M z' J := by
  have : A (z + z') J = fun K => A z J K + A z' J K := by
    funext K; simp only [A, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  unfold M; rw [this]
  exact ultralimit_eq_of_tendsto ((tendsto_ultrafilterLimit _).add (tendsto_ultrafilterLimit _))
theorem Ln_map_add (z z' : ℕ → ℝ≥0∞) : InfimumOfMeans (z + z') = InfimumOfMeans z + InfimumOfMeans z' := by
  unfold InfimumOfMeans
  rw [ENNReal.iInf_add_iInf]
  · simp only [M_add]
  · intro i j
    exact ⟨max i j, add_le_add (M_anti _ (le_max_left _ _)) (M_anti _ (le_max_right _ _))⟩
theorem M_smul {c : ℝ≥0∞} (hc : c ≠ ∞) (z : ℕ → ℝ≥0∞) (J : ℕ) :
    M (fun j => c * z j) J = c * M z J := by
  have : A (fun j => c * z j) J = fun K => c * A z J K := by
    funext K
    simp only [A, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold M; rw [this]
  exact ultralimit_eq_of_tendsto (ENNReal.Tendsto.const_mul (tendsto_ultrafilterLimit _) (Or.inr hc))
theorem T_lim (J : ℕ) : Tendsto (fun K => ∑ j ∈ Ico J K, w K j) U (𝓝 1) := by
  set m := ul (fun K => ∑ j ∈ Ico J K, w K j) with hm
  have ht : Tendsto (fun K => ∑ j ∈ Ico J K, w K j) U (𝓝 m) := tendsto_ultrafilterLimit _
  have hK : ∀ᶠ K in (U : Filter ℕ), J + 1 ≤ K := U_le (eventually_ge_atTop (J + 1))
  have h1 : m ≤ 1 := by
    refine le_of_tendsto ht (hK.mono fun K h => ?_)
    rw [← sum_w (by omega : 1 ≤ K)]
    exact Finset.sum_le_sum_of_subset (fun j hj => by simp at hj ⊢; omega)
  have h2 : (1 : ℝ≥0∞) ≤ m := by
    have ht2 : Tendsto (fun K => ∑ j ∈ Ico J K, w K j + (J : ℝ≥0∞) * e K) U (𝓝 (m + (J : ℝ≥0∞) * 0)) :=
      ht.add (ENNReal.Tendsto.const_mul e_U (Or.inr (by simp)))
    have := ge_of_tendsto ht2 (b := 1) (hK.mono fun K h => ?_)
    · simpa using this
    · rw [← sum_w (by omega : 1 ≤ K), ← Finset.sum_range_add_sum_Ico _ (by omega : J ≤ K), add_comm]
      gcongr
      calc ∑ j ∈ range J, w K j ≤ ∑ _j ∈ range J, e K := Finset.sum_le_sum fun j _ => w_le K j
        _ = _ := by simp
  rwa [le_antisymm h1 h2] at ht
theorem Ln_const_eq (c : ℝ≥0∞) : InfimumOfMeans (fun _ => c) = c := by
  have : ∀ J, M (fun _ => c) J = c := by
    intro J
    have h : A (fun _ => c) J = fun K => (∑ j ∈ Ico J K, w K j) * c := by
      funext K; simp only [A, Finset.sum_mul]
    unfold M; rw [h]
    have := ENNReal.Tendsto.mul_const (b := c) (T_lim J) (Or.inl one_ne_zero)
    rw [one_mul] at this
    exact ultralimit_eq_of_tendsto this
  simp only [InfimumOfMeans, this, iInf_const]
theorem Ln_const_mul (c : ℝ≥0∞) (z : ℕ → ℝ≥0∞) (hc : c ≠ ∞) : InfimumOfMeans (fun j => c * z j) = c * InfimumOfMeans z := by
  by_cases h0 : c = 0
  · subst h0
    simpa using Ln_const_eq 0
  · simp only [InfimumOfMeans, M_smul hc]
    exact (ENNReal.mul_iInf_of_ne h0 hc).symm
theorem Ln_le_of_telescoping (z z' S : ℕ → ℝ≥0∞) (h1 : ∀ᶠ j in atTop, S j ≠ ∞)
    (h2 : ∀ᶠ j in atTop, z j + S (j + 1) ≤ z' j + S j) : InfimumOfMeans z ≤ InfimumOfMeans z' := by
  obtain ⟨J0, h⟩ := eventually_atTop.1 (h1.and h2)
  refine Ln_le_of_M_le J0 fun J hJ => ?_
  have key : ∀ K, A z J K ≤ A z' J K + e K * S J := by
    intro K
    by_cases hK : J ≤ K
    · have := abel (w K) (w_anti K) z z' S J (fun j hj => (h j (hJ.trans hj)).2) K hK
      calc A z J K ≤ ∑ j ∈ Ico J K, w K j * z j + w K K * S K := le_self_add
        _ ≤ ∑ j ∈ Ico J K, w K j * z' j + w K J * S J := this
        _ ≤ _ := by unfold A; gcongr; exact w_le K J
    · simp [A, Finset.Ico_eq_empty_of_le (not_le.1 hK).le]
  have ht : Tendsto (fun K => A z' J K + e K * S J) U (𝓝 (M z' J + 0 * S J)) :=
    (tendsto_ultrafilterLimit _).add (ENNReal.Tendsto.mul_const e_U (Or.inr (h J hJ).1))
  have : M z J ≤ M z' J + 0 * S J := le_of_tendsto_of_tendsto (tendsto_ultrafilterLimit (A z J)) ht (Eventually.of_forall key)
  simpa using this
theorem Ln_le_Ln_of_eventually_le {z z' : ℕ → ℝ≥0∞} (h : ∀ᶠ j in atTop, z j ≤ z' j) : InfimumOfMeans z ≤ InfimumOfMeans z' :=
  Ln_le_of_telescoping z z' (fun _ => 0) (Eventually.of_forall fun _ => by simp) (by simpa using h)
end SchurFunctorLifts.LL.DensityOneMeans
end
end
section
open Filter Topology Finset
open scoped ENNReal
noncomputable section
namespace SchurFunctorLifts.LL.DensityOneMeans

theorem A_shift (z : ℕ → ℝ≥0∞) {J K : ℕ} (h : J + 1 ≤ K) :
    A (fun j => z (j + 1)) J K = A z (J + 1) K + cK K * ∑ j ∈ Ico (J + 1) (K + 1), z j := by
  have h1 : ∑ j ∈ Ico J K, w K j * z (j + 1) = ∑ j ∈ Ico (J + 1) (K + 1), w K (j - 1) * z j := by
    rw [← Finset.sum_Ico_add' (fun j => w K (j - 1) * z j) J K 1]
    simp
  have h2 : ∑ j ∈ Ico (J + 1) (K + 1), w K (j - 1) * z j
      = ∑ j ∈ Ico (J + 1) (K + 1), (w K j * z j + cK K * z j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_Ico.1 hj
    rw [w_succ (by omega) (by omega), add_mul]
  unfold A
  rw [h1, h2, Finset.sum_add_distrib, Finset.sum_Ico_succ_top h, w_top, zero_mul, add_zero,
    Finset.mul_sum]

theorem M_shift (z S : ℕ → ℝ≥0∞) (E : ℝ≥0∞) (hE : E ≠ ∞) (J : ℕ) (hS : S (J + 1) ≠ ∞)
    (h : ∀ j, J + 1 ≤ j → z j + S (j + 1) ≤ E + S j) :
    M (fun j => z (j + 1)) J = M z (J + 1) := by
  have hb : ∀ K, J + 1 ≤ K → cK K * ∑ j ∈ Ico (J + 1) (K + 1), z j ≤ e K * E + e K * S (J + 1) := by
    intro K hK
    have h1 := abel (fun _ => 1) (fun _ _ _ => le_rfl) z (fun _ => E) S (J + 1) h (K + 1) (by omega)
    simp only [one_mul, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    have h2 : ∑ j ∈ Ico (J + 1) (K + 1), z j ≤ ((K : ℝ≥0∞) + 1) * E + S (J + 1) := by
      refine le_self_add.trans (h1.trans ?_)
      gcongr
      have : K + 1 - (J + 1) ≤ K + 1 := Nat.sub_le _ _
      exact_mod_cast this
    calc cK K * ∑ j ∈ Ico (J + 1) (K + 1), z j ≤ cK K * (((K : ℝ≥0∞) + 1) * E + S (J + 1)) := by gcongr
      _ = (cK K * ((K : ℝ≥0∞) + 1)) * E + cK K * S (J + 1) := by ring
      _ ≤ _ := by
        gcongr
        · exact auxConstant_mul_succ_le K
        · exact cK_le_e K
  have hK : ∀ᶠ K in (U : Filter ℕ), J + 1 ≤ K := U_le (eventually_ge_atTop (J + 1))
  have h0 : Tendsto (fun K => e K * E + e K * S (J + 1)) U (𝓝 (0 * E + 0 * S (J + 1))) :=
    (ENNReal.Tendsto.mul_const e_U (Or.inr hE)).add (ENNReal.Tendsto.mul_const e_U (Or.inr hS))
  simp only [zero_mul, add_zero] at h0
  have h3 : Tendsto (fun K => cK K * ∑ j ∈ Ico (J + 1) (K + 1), z j) U (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => zero_le) (hK.mono hb)
  have h4 : Tendsto (A (fun j => z (j + 1)) J) U (𝓝 (M z (J + 1) + 0)) := by
    refine ((tendsto_ultrafilterLimit (A z (J + 1))).add h3).congr' (hK.mono fun K hk => ?_)
    exact (A_shift z hk).symm
  rw [add_zero] at h4
  exact ultralimit_eq_of_tendsto h4

theorem Ln_comp_succ_eq_of_telescoping_bound (z S : ℕ → ℝ≥0∞) (E : ℝ≥0∞) (hE : E ≠ ∞) (h1 : ∀ᶠ j in atTop, S j ≠ ∞)
    (h2 : ∀ᶠ j in atTop, z j + S (j + 1) ≤ E + S j) : InfimumOfMeans (fun j => z (j + 1)) = InfimumOfMeans z := by
  obtain ⟨J0, h⟩ := eventually_atTop.1 (h1.and h2)
  have key : ∀ J, J0 ≤ J → M (fun j => z (j + 1)) J = M z (J + 1) := fun J hJ =>
    M_shift z S E hE J (h _ (by omega)).1 fun j hj => (h j (by omega)).2
  apply le_antisymm
  · refine le_iInf fun J => (iInf_le _ (max J J0)).trans ?_
    rw [key _ (le_max_right _ _)]
    exact M_anti _ ((le_max_left _ _).trans (Nat.le_succ _))
  · refine le_iInf fun J => (iInf_le _ (max J J0 + 1)).trans ?_
    rw [← key _ (le_max_right _ _)]
    exact M_anti _ (le_max_left _ _)

def DensityOneFilter : Filter ℕ where
  sets := {B | InfimumOfMeans (Bᶜ.indicator 1) = 0}
  univ_sets := by
    have := Ln_const_eq 0
    simpa [Set.indicator_empty] using this
  sets_of_superset := by
    intro B C hB hBC
    refine le_antisymm ?_ (zero_le)
    have h := Ln_le_Ln_of_eventually_le (z := Cᶜ.indicator 1) (z' := Bᶜ.indicator 1) (Eventually.of_forall fun j =>
      Set.indicator_le_indicator_of_subset (Set.compl_subset_compl.2 hBC) (fun _ => zero_le) j)
    exact h.trans (le_of_eq hB)
  inter_sets := by
    intro B C hB hC
    refine le_antisymm ?_ (zero_le)
    have h := Ln_le_Ln_of_eventually_le (z := (B ∩ C)ᶜ.indicator 1) (z' := Bᶜ.indicator 1 + Cᶜ.indicator 1)
      (Eventually.of_forall fun j => by
        by_cases h1 : j ∈ B <;> by_cases h2 : j ∈ C <;> simp [Set.indicator, h1, h2])
    rw [Ln_map_add, show InfimumOfMeans (Bᶜ.indicator 1) = 0 from hB, show InfimumOfMeans (Cᶜ.indicator 1) = 0 from hC, add_zero] at h
    exact h
theorem mem_Dn {B : Set ℕ} : B ∈ DensityOneFilter ↔ InfimumOfMeans (Bᶜ.indicator 1) = 0 := Iff.rfl
instance Dn_ne : DensityOneFilter.NeBot := ⟨fun h => by
  have h1 : (∅ : Set ℕ) ∈ DensityOneFilter := h ▸ Filter.mem_bot
  have h2 := mem_Dn.1 h1
  have h3 : ((∅ : Set ℕ)ᶜ).indicator (1 : ℕ → ℝ≥0∞) = fun _ => 1 := by
    funext j; simp
  rw [h3, Ln_const_eq] at h2
  exact one_ne_zero h2⟩
theorem Dn_le : DensityOneFilter ≤ atTop := by
  intro s hs
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 hs
  have h : Set.Ici a ∈ DensityOneFilter := by
    refine mem_Dn.2 (le_antisymm ?_ (zero_le))
    have := Ln_le_Ln_of_eventually_le (z := (Set.Ici a)ᶜ.indicator 1) (z' := fun _ => 0) ((eventually_ge_atTop a).mono fun j hj => by
      simp [Set.indicator, hj])
    rwa [Ln_const_eq] at this
  exact Filter.mem_of_superset h fun j hj => ha j hj
theorem Ln_eq_zero_of_bounded_of_eventually_eq_zero (z : ℕ → ℝ≥0∞) (C : ℝ≥0∞) (hC : C ≠ ∞) (hb : ∀ᶠ j in atTop, z j ≤ C)
    (hD : ∀ᶠ j in DensityOneFilter, z j = 0) : InfimumOfMeans z = 0 := by
  have hA := mem_Dn.1 hD
  refine le_antisymm ?_ (zero_le)
  have h := Ln_le_Ln_of_eventually_le (z := z) (z' := fun j => C * ({j | z j = 0}ᶜ.indicator 1 j)) (hb.mono fun j hj => by
    by_cases h1 : z j = 0
    · simp [h1]
    · simpa [Set.indicator, h1] using hj)
  rwa [Ln_const_mul _ _ hC, hA, mul_zero] at h
theorem eventually_lt_add_of_Ln_eq_lower_bound (z : ℕ → ℝ≥0∞) (t : ℝ≥0∞) (ht : t ≠ ∞) (hb : ∀ᶠ j in atTop, t ≤ z j) (hL : InfimumOfMeans z = t)
    (ε : ℝ≥0∞) (hε : 0 < ε) : ∀ᶠ j in DensityOneFilter, z j < t + ε := by
  set δ := min ε 1 with hδ
  have hδ0 : δ ≠ 0 := (lt_min hε one_pos).ne'
  have hδt : δ ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have hle : δ ≤ ε := min_le_left _ _
  have h1 : InfimumOfMeans (fun j => t + δ * ({j | z j < t + δ}ᶜ.indicator 1 j)) ≤ InfimumOfMeans z :=
    Ln_le_Ln_of_eventually_le (hb.mono fun j hj => by
      by_cases h : z j < t + δ
      · simpa [Set.indicator, h] using hj
      · simpa [Set.indicator, h] using not_lt.1 h)
  have h2 : (fun j => t + δ * ({j | z j < t + δ}ᶜ.indicator 1 j)) =
      (fun _ => t) + fun j => δ * ({j | z j < t + δ}ᶜ.indicator 1 j) := rfl
  rw [h2, Ln_map_add, Ln_const_eq, Ln_const_mul _ _ hδt, hL] at h1
  have h3 : δ * InfimumOfMeans ({j | z j < t + δ}ᶜ.indicator 1) = 0 := by
    have h4 : t + δ * InfimumOfMeans ({j | z j < t + δ}ᶜ.indicator 1) ≤ t + 0 := by simpa using h1
    exact le_antisymm ((ENNReal.add_le_add_iff_left ht).1 h4) (zero_le)
  have h5 : {j | z j < t + δ} ∈ DensityOneFilter := mem_Dn.2 ((mul_eq_zero.1 h3).resolve_left hδ0)
  exact Filter.mem_of_superset h5 fun j hj => lt_of_lt_of_le hj (add_le_add le_rfl hle)
end SchurFunctorLifts.LL.DensityOneMeans
end
end
section
open Filter
open scoped ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
open DensityOneMeans in
theorem limEx : LimEx := by
  have hc : Tendsto (fun k : ℕ => (k : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact ⟨{
    L := fun z => InfimumOfMeans (fun k : ℕ => z k)
    D := Filter.map (fun k : ℕ => (k : ℤ)) DensityOneFilter
    Dne := inferInstance
    Dle := (Filter.map_mono Dn_le).trans hc
    mono := fun z z' h => Ln_le_Ln_of_eventually_le (hc.eventually h)
    add := fun z z' => Ln_map_add _ _
    const := fun c => Ln_const_eq c
    smul := fun c z h => Ln_const_mul c _ h
    telescopingLe := fun z z' S h1 h2 => Ln_le_of_telescoping _ _ (fun k : ℕ => S k) (hc.eventually h1)
      ((hc.eventually h2).mono fun k hk => by push_cast; exact hk)
    shift := by
      rintro z ⟨E, S, hE, h1, h2⟩
      have := Ln_comp_succ_eq_of_telescoping_bound (fun k : ℕ => z k) (fun k : ℕ => S k) E hE (hc.eventually h1)
        ((hc.eventually h2).mono fun k hk => by push_cast; exact hk)
      simpa only [Nat.cast_add, Nat.cast_one] using this
    lim1 := fun z ⟨C, hC, hb⟩ hD => Ln_eq_zero_of_bounded_of_eventually_eq_zero _ C hC (hc.eventually hb) (eventually_map.1 hD)
    lim2 := fun z t ht hb hL ε hε => eventually_map.2 (eventually_lt_add_of_Ln_eq_lower_bound _ t ht (hc.eventually hb) hL ε hε) }⟩
end SchurFunctorLifts.LL
end
end
section
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace AutomorphicBasedRingConstruction
variable {Y 𝒜 : Type} [CommRing 𝒜]
def cnt (S : Multiset Y) : Y →₀ ℤ := (S.map fun A => Finsupp.single A (1 : ℤ)).sum
theorem cnt_apply [DecidableEq Y] (S : Multiset Y) (A : Y) : cnt S A = S.count A := by
  induction S using Multiset.induction_on with
  | empty => simp [cnt]
  | cons a s ih =>
    unfold cnt at *
    rw [Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply, ih, Multiset.count_cons, Finsupp.single_apply]
    by_cases h : a = A
    · simp [h, add_comm]
    · simp [h, Ne.symm h]
theorem lc_cnt (β : Y → 𝒜) (S : Multiset Y) : Finsupp.linearCombination ℤ β (cnt S) = (S.map β).sum := by
  simp [cnt, map_multiset_sum]
theorem ex_cnt (f : Y →₀ ℤ) (h : ∀ A, 0 ≤ f A) : ∃ S, cnt S = f := by
  refine ⟨Finsupp.toMultiset (f.mapRange Int.toNat rfl), ?_⟩
  ext A
  simp [cnt_apply, Finsupp.count_toMultiset, h A]
theorem lc_inj (β : Y → 𝒜) (h : ∀ S T : Multiset Y, (S.map β).sum = (T.map β).sum → S = T) :
    Function.Injective (Finsupp.linearCombination ℤ β) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  obtain ⟨S, hS⟩ := ex_cnt (f.mapRange (max · 0) (by simp)) (by simp)
  obtain ⟨T, hT⟩ := ex_cnt (f.mapRange (fun x => max (-x) 0) (by simp)) (by simp)
  have e : f = cnt S - cnt T := by
    ext A
    simp only [hS, hT, Finsupp.sub_apply, Finsupp.mapRange_apply]
    omega
  rw [e, map_sub, lc_cnt, lc_cnt, sub_eq_zero] at hf
  rw [e, h S T hf, sub_self]
theorem cnt_sum {M : Type} [AddCommMonoid M] (S : Multiset Y) (g : Y → M) :
    ((cnt S).sum fun e m => m.toNat • g e) = (S.map g).sum := by
  rw [Finset.sum_multiset_map_count, Finsupp.sum]
  have hs : (cnt S).support = S.toFinset := by
    ext A; simp [Finsupp.mem_support_iff, cnt_apply]
  rw [hs]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [cnt_apply]; simp
theorem liftM (p : Y → Prop) (S : Multiset Y) (h : ∀ y ∈ S, p y) :
    ∃ S' : Multiset (Subtype p), S'.map Subtype.val = S :=
  ⟨S.pmap Subtype.mk h, by simp [Multiset.map_pmap, Multiset.pmap_eq_map]⟩
theorem sum_map_mul_sum_map_eq_sum_bind (β : Y → 𝒜) (P : Y → Y → Multiset Y) (hP : ∀ x y, β x * β y = ((P x y).map β).sum)
    (S T : Multiset Y) : (S.map β).sum * (T.map β).sum = ((S.bind fun x => T.bind (P x)).map β).sum := by
  rw [Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_right]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  rw [Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_left]
  congr 1
  exact Multiset.map_congr rfl fun y _ => hP x y
theorem exW (β : Y → 𝒜) (P : Y → Y → Multiset Y) (hP : ∀ x y, β x * β y = ((P x y).map β).sum) (o : Y)
    (ho : β o = 1) (y z : Y) (a c : ℕ) : ∃ S : Multiset Y, (S.map β).sum = β y ^ a * β z ^ c := by
  have Q : ∀ (x : Y) (n : ℕ), ∃ S : Multiset Y, (S.map β).sum = β x ^ n := by
    intro x n
    induction n with
    | zero => exact ⟨{o}, by simp [ho]⟩
    | succ n ih =>
      obtain ⟨S, hS⟩ := ih
      exact ⟨S.bind fun u => ({x} : Multiset Y).bind (P u), by rw [← sum_map_mul_sum_map_eq_sum_bind β P hP, hS, pow_succ]; simp⟩
  obtain ⟨S, hS⟩ := Q y a
  obtain ⟨T, hT⟩ := Q z c
  exact ⟨S.bind fun x => T.bind (P x), by rw [← sum_map_mul_sum_map_eq_sum_bind β P hP S T, hS, hT]⟩
theorem build (β : Y → 𝒜) (P : Y → Y → Multiset Y) (θ : 𝒜 →+* 𝒜) (d : Y → Y) (o p : Y)
    (hi : ∀ S T : Multiset Y, (S.map β).sum = (T.map β).sum → S = T)
    (hP : ∀ x y, β x * β y = ((P x y).map β).sum) (ho : β o = 1) (hθ : ∀ x, θ (β x) = β (d x))
    (hdd : ∀ x, d (d x) = x) (htr : ∀ x y, (P x y).count o = if y = d x then 1 else 0) :
    ∃ (R B : Type) (_ : CommRing R) (D : Dat R B) (cl : B → Y) (p0 : B), Function.Injective cl ∧
      D.π = D.b p0 ∧ cl p0 = p ∧ cl D.o = o ∧ (∀ a, cl (D.d a) = d (cl a)) ∧
      ∀ a c, ∃ S : Multiset B, S.map cl = P (cl a) (cl c) ∧ D.b.repr (D.b a * D.b c) = cnt S := by
  let Bp : Y → Prop := fun y => ∃ (a c : ℕ) (S : Multiset Y), y ∈ S ∧ (S.map β).sum = β p ^ a * β (d p) ^ c
  have oB : Bp o := ⟨0, 0, {o}, by simp, by simp [ho]⟩
  have pB : Bp p := ⟨1, 0, {p}, by simp, by simp⟩
  have PB : ∀ x y z, Bp x → Bp y → z ∈ P x y → Bp z := by
    rintro x y z ⟨a, c, S, hx, hS⟩ ⟨a', c', T, hy, hT⟩ hz
    refine ⟨a + a', c + c', S.bind fun x => T.bind (P x), Multiset.mem_bind.2 ⟨x, hx, Multiset.mem_bind.2 ⟨y, hy, hz⟩⟩, ?_⟩
    rw [← sum_map_mul_sum_map_eq_sum_bind β P hP, hS, hT]; ring
  have dB : ∀ x, Bp x → Bp (d x) := by
    rintro x ⟨a, c, S, hx, hS⟩
    refine ⟨c, a, S.map d, Multiset.mem_map_of_mem d hx, ?_⟩
    have := congrArg θ hS
    rw [map_mul, map_pow, map_pow, hθ, hθ, hdd, map_multiset_sum, Multiset.map_map] at this
    rw [Multiset.map_map, mul_comm, ← this]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun y _ => (hθ y).symm)
  let B := Subtype Bp
  let β' : B → 𝒜 := fun x => β x.1
  have hi' : ∀ S T : Multiset B, (S.map β').sum = (T.map β').sum → S = T := fun S T h =>
    Multiset.map_injective Subtype.val_injective (hi _ _ (by simpa [Multiset.map_map] using h))
  set L := Finsupp.linearCombination ℤ β' with hL
  have Li : Function.Injective L := lc_inj β' hi'
  have Ls : ∀ A, L (Finsupp.single A 1) = β' A := fun A => by simp [hL]
  have cl : ∀ φ : 𝒜 →+ 𝒜, (∀ D, φ (β' D) ∈ LinearMap.range L) → ∀ x ∈ LinearMap.range L, φ x ∈ LinearMap.range L := by
    rintro φ h _ ⟨f, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g a b => rw [map_add, map_add]; exact add_mem a b
    | single A n => rw [hL, Finsupp.linearCombination_single, map_zsmul]; exact Submodule.smul_mem _ _ (h A)
  have bm : ∀ A, β' A ∈ LinearMap.range L := fun A => ⟨_, Ls A⟩
  have hm : ∀ A C : B, ∃ S : Multiset B, S.map Subtype.val = P A.1 C.1 ∧ β' A * β' C = (S.map β').sum := by
    intro A C
    obtain ⟨S, hS⟩ := liftM Bp (P A.1 C.1) fun z hz => PB _ _ z A.2 C.2 hz
    refine ⟨S, hS, ?_⟩
    rw [hP, ← hS, Multiset.map_map]; rfl
  let R : Subring 𝒜 :=
    { carrier := LinearMap.range L
      mul_mem' := fun {x y} hx hy => cl (AddMonoidHom.mulRight y) (fun A => cl (AddMonoidHom.mulLeft (β' A)) (fun C => by
        obtain ⟨S, -, hS⟩ := hm A C
        exact ⟨cnt S, (lc_cnt β' S).trans hS.symm⟩) y hy) x hx
      one_mem' := ho ▸ bm ⟨o, oB⟩
      add_mem' := fun a b => add_mem a b
      zero_mem' := zero_mem _
      neg_mem' := fun a => neg_mem a }
  let e : (B →₀ ℤ) ≃ₗ[ℤ] R := LinearEquiv.ofBijective
    (AddMonoidHom.toIntLinearMap (L.toAddMonoidHom.codRestrict R fun f => ⟨f, rfl⟩))
    ⟨fun f g h => Li (congrArg Subtype.val h), fun ⟨x, f, hf⟩ => ⟨f, Subtype.ext hf⟩⟩
  let b : Module.Basis B ℤ R := ⟨e.symm⟩
  have hb : ∀ A, (b A : 𝒜) = β' A := fun A => Ls A
  have hr : ∀ (x : R) f, L f = x → b.repr x = f := fun x f h => e.symm_apply_eq.2 (Subtype.ext h.symm)
  let θ' : R →+* R := θ.restrict R R fun x hx => cl θ.toAddMonoidHom (fun D => by
    show θ (β D.1) ∈ _
    rw [hθ]; exact bm ⟨d D.1, dB _ D.2⟩) x hx
  have hprod : ∀ A C : B, ∃ S : Multiset B, S.map Subtype.val = P A.1 C.1 ∧ b.repr (b A * b C) = cnt S := by
    intro A C
    obtain ⟨S, h1, h2⟩ := hm A C
    refine ⟨S, h1, hr _ _ ?_⟩
    rw [lc_cnt, ← h2]; show _ = (b A : 𝒜) * b C; rw [hb, hb]
  let o' : B := ⟨o, oB⟩
  let p0 : B := ⟨p, pB⟩
  let d' : B → B := fun x => ⟨d x.1, dB _ x.2⟩
  have hpos : ∀ A C E : B, 0 ≤ b.repr (b A * b C) E := fun A C E => by
    obtain ⟨S, -, h⟩ := hprod A C
    rw [h, cnt_apply]; positivity
  let D : Dat R B :=
    { b := b, o := o', bo := Subtype.ext ((hb o').trans ho), pos := hpos, d := d', θ := θ'
      θb := fun A => Subtype.ext (by show θ (b A : 𝒜) = (b (d' A) : 𝒜); rw [hb, hb]; exact hθ _)
      dd := fun A => Subtype.ext (hdd _)
      tr := fun A C => by
        obtain ⟨S, h1, h2⟩ := hprod A C
        have h3 : (S.map Subtype.val).count o'.1 = S.count o' := by
          convert Multiset.count_map_eq_count' _ S Subtype.val_injective o'
        rw [h2, cnt_apply, ← h3, h1, htr]
        by_cases h : C = d' A
        · rw [if_pos h, if_pos (congrArg Subtype.val h)]; norm_num
        · rw [if_neg h, if_neg fun e => h (Subtype.ext e)]; norm_num
      π := b p0
      πp := fun C => by rw [Module.Basis.repr_self, Finsupp.single_apply]; split_ifs <;> norm_num
      gen := fun A => by
        obtain ⟨i, j, S, hA, hS⟩ := A.2
        obtain ⟨S', hS'⟩ := liftM Bp S fun z hz => ⟨i, j, S, hz, hS⟩
        refine ⟨i, j, ?_⟩
        rw [hr _ (cnt S') ?_, cnt_apply]
        · have : A ∈ S' := by
            obtain ⟨A', h', e'⟩ := Multiset.mem_map.1 (hS' ▸ hA : A.1 ∈ S'.map Subtype.val)
            exact Subtype.ext e' ▸ h'
          have h3 : 0 < S'.count A := by convert Multiset.count_pos.2 this
          exact_mod_cast h3
        · rw [lc_cnt]
          show _ = ((b p0 : 𝒜)) ^ i * θ ((b p0 : 𝒜)) ^ j
          rw [hb]
          show _ = β p ^ i * θ (β p) ^ j
          rw [hθ, ← hS, ← hS', Multiset.map_map]; rfl }
  exact ⟨R, B, inferInstance, D, Subtype.val, p0, Subtype.val_injective, rfl, rfl, rfl, fun _ => rfl, hprod⟩
end AutomorphicBasedRingConstruction
end SchurFunctorLifts
end
end
section
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace GradedWordRing
open AutomorphicBasedRingConstruction
variable {Y 𝒜 K : Type} [CommRing 𝒜] [Fintype K]
theorem buildM (β : Y → 𝒜) (P : Y → Y → Multiset Y) (θ : 𝒜 →+* 𝒜) (d : Y → Y) (o : Y) (p : K → Y)
    (hi : ∀ S T : Multiset Y, (S.map β).sum = (T.map β).sum → S = T)
    (hP : ∀ x y, β x * β y = ((P x y).map β).sum) (ho : β o = 1) (hθ : ∀ x, θ (β x) = β (d x))
    (hdd : ∀ x, d (d x) = x) (htr : ∀ x y, (P x y).count o = if y = d x then 1 else 0) :
    ∃ (R B : Type) (_ : CommRing R) (D : Dat R B) (cl : B → Y) (p0 : K → B), Function.Injective cl ∧
      D.π = ∑ i, D.b (p0 i) ∧ (∀ i, cl (p0 i) = p i) ∧ cl D.o = o ∧ (∀ a, cl (D.d a) = d (cl a)) ∧
      ∀ a c, ∃ S : Multiset B, S.map cl = P (cl a) (cl c) ∧ D.b.repr (D.b a * D.b c) = cnt S := by
  let pp : 𝒜 := ∑ i, β (p i)
  have hpp : θ (θ pp) = pp := by
    simp only [pp, map_sum, hθ, hdd]
  let M : Multiset Y := Finset.univ.val.map p
  have hM : (M.map β).sum = pp := by
    simp only [M, Multiset.map_map, Function.comp_def]; rfl
  let Bp : Y → Prop := fun y => ∃ (a c : ℕ) (S : Multiset Y), y ∈ S ∧ (S.map β).sum = pp ^ a * θ pp ^ c
  have oB : Bp o := ⟨0, 0, {o}, by simp, by simp [ho]⟩
  have pB : ∀ i, Bp (p i) := fun i =>
    ⟨1, 0, M, Multiset.mem_map_of_mem p (Finset.mem_univ_val i), by rw [hM]; simp⟩
  have PB : ∀ x y z, Bp x → Bp y → z ∈ P x y → Bp z := by
    rintro x y z ⟨a, c, S, hx, hS⟩ ⟨a', c', T, hy, hT⟩ hz
    refine ⟨a + a', c + c', S.bind fun x => T.bind (P x), Multiset.mem_bind.2 ⟨x, hx, Multiset.mem_bind.2 ⟨y, hy, hz⟩⟩, ?_⟩
    rw [← sum_map_mul_sum_map_eq_sum_bind β P hP, hS, hT]; ring
  have dB : ∀ x, Bp x → Bp (d x) := by
    rintro x ⟨a, c, S, hx, hS⟩
    refine ⟨c, a, S.map d, Multiset.mem_map_of_mem d hx, ?_⟩
    have := congrArg θ hS
    rw [map_mul, map_pow, map_pow, hpp, map_multiset_sum, Multiset.map_map] at this
    rw [Multiset.map_map, mul_comm, ← this]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun y _ => (hθ y).symm)
  let B := Subtype Bp
  let β' : B → 𝒜 := fun x => β x.1
  have hi' : ∀ S T : Multiset B, (S.map β').sum = (T.map β').sum → S = T := fun S T h =>
    Multiset.map_injective Subtype.val_injective (hi _ _ (by simpa [Multiset.map_map] using h))
  set L := Finsupp.linearCombination ℤ β' with hL
  have Li : Function.Injective L := lc_inj β' hi'
  have Ls : ∀ A, L (Finsupp.single A 1) = β' A := fun A => by simp [hL]
  have cl : ∀ φ : 𝒜 →+ 𝒜, (∀ D, φ (β' D) ∈ LinearMap.range L) → ∀ x ∈ LinearMap.range L, φ x ∈ LinearMap.range L := by
    rintro φ h _ ⟨f, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g a b => rw [map_add, map_add]; exact add_mem a b
    | single A n => rw [hL, Finsupp.linearCombination_single, map_zsmul]; exact Submodule.smul_mem _ _ (h A)
  have bm : ∀ A, β' A ∈ LinearMap.range L := fun A => ⟨_, Ls A⟩
  have hm : ∀ A C : B, ∃ S : Multiset B, S.map Subtype.val = P A.1 C.1 ∧ β' A * β' C = (S.map β').sum := by
    intro A C
    obtain ⟨S, hS⟩ := liftM Bp (P A.1 C.1) fun z hz => PB _ _ z A.2 C.2 hz
    refine ⟨S, hS, ?_⟩
    rw [hP, ← hS, Multiset.map_map]; rfl
  let R : Subring 𝒜 :=
    { carrier := LinearMap.range L
      mul_mem' := fun {x y} hx hy => cl (AddMonoidHom.mulRight y) (fun A => cl (AddMonoidHom.mulLeft (β' A)) (fun C => by
        obtain ⟨S, -, hS⟩ := hm A C
        exact ⟨cnt S, (lc_cnt β' S).trans hS.symm⟩) y hy) x hx
      one_mem' := ho ▸ bm ⟨o, oB⟩
      add_mem' := fun a b => add_mem a b
      zero_mem' := zero_mem _
      neg_mem' := fun a => neg_mem a }
  let e : (B →₀ ℤ) ≃ₗ[ℤ] R := LinearEquiv.ofBijective
    (AddMonoidHom.toIntLinearMap (L.toAddMonoidHom.codRestrict R fun f => ⟨f, rfl⟩))
    ⟨fun f g h => Li (congrArg Subtype.val h), fun ⟨x, f, hf⟩ => ⟨f, Subtype.ext hf⟩⟩
  let b : Module.Basis B ℤ R := ⟨e.symm⟩
  have hb : ∀ A, (b A : 𝒜) = β' A := fun A => Ls A
  have hr : ∀ (x : R) f, L f = x → b.repr x = f := fun x f h => e.symm_apply_eq.2 (Subtype.ext h.symm)
  let θ' : R →+* R := θ.restrict R R fun x hx => cl θ.toAddMonoidHom (fun D => by
    show θ (β D.1) ∈ _
    rw [hθ]; exact bm ⟨d D.1, dB _ D.2⟩) x hx
  have hprod : ∀ A C : B, ∃ S : Multiset B, S.map Subtype.val = P A.1 C.1 ∧ b.repr (b A * b C) = cnt S := by
    intro A C
    obtain ⟨S, h1, h2⟩ := hm A C
    refine ⟨S, h1, hr _ _ ?_⟩
    rw [lc_cnt, ← h2]; show _ = (b A : 𝒜) * b C; rw [hb, hb]
  let o' : B := ⟨o, oB⟩
  let p0 : K → B := fun i => ⟨p i, pB i⟩
  let d' : B → B := fun x => ⟨d x.1, dB _ x.2⟩
  have hpos : ∀ A C E : B, 0 ≤ b.repr (b A * b C) E := fun A C E => by
    obtain ⟨S, -, h⟩ := hprod A C
    rw [h, cnt_apply]; positivity
  have hπc : ((∑ i, b (p0 i) : R) : 𝒜) = pp := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => hb (p0 i)
  let D : Dat R B :=
    { b := b, o := o', bo := Subtype.ext ((hb o').trans ho), pos := hpos, d := d', θ := θ'
      θb := fun A => Subtype.ext (by show θ (b A : 𝒜) = (b (d' A) : 𝒜); rw [hb, hb]; exact hθ _)
      dd := fun A => Subtype.ext (hdd _)
      tr := fun A C => by
        obtain ⟨S, h1, h2⟩ := hprod A C
        have h3 : (S.map Subtype.val).count o'.1 = S.count o' := by
          convert Multiset.count_map_eq_count' _ S Subtype.val_injective o'
        rw [h2, cnt_apply, ← h3, h1, htr]
        by_cases h : C = d' A
        · rw [if_pos h, if_pos (congrArg Subtype.val h)]; norm_num
        · rw [if_neg h, if_neg fun e => h (Subtype.ext e)]; norm_num
      π := ∑ i, b (p0 i)
      πp := fun C => by
        rw [map_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_nonneg fun i _ => ?_
        rw [Module.Basis.repr_self, Finsupp.single_apply]; split_ifs <;> norm_num
      gen := fun A => by
        obtain ⟨i, j, S, hA, hS⟩ := A.2
        obtain ⟨S', hS'⟩ := liftM Bp S fun z hz => ⟨i, j, S, hz, hS⟩
        refine ⟨i, j, ?_⟩
        rw [hr _ (cnt S') ?_, cnt_apply]
        · have : A ∈ S' := by
            obtain ⟨A', h', e'⟩ := Multiset.mem_map.1 (hS' ▸ hA : A.1 ∈ S'.map Subtype.val)
            exact Subtype.ext e' ▸ h'
          have h3 : 0 < S'.count A := by convert Multiset.count_pos.2 this
          exact_mod_cast h3
        · rw [lc_cnt]
          show _ = ((∑ i, b (p0 i) : R) : 𝒜) ^ i * θ ((∑ i, b (p0 i) : R) : 𝒜) ^ j
          rw [hπc, ← hS, ← hS', Multiset.map_map]; rfl }
  exact ⟨R, B, inferInstance, D, Subtype.val, p0, Subtype.val_injective, rfl, fun _ => rfl, rfl, fun _ => rfl, hprod⟩
end GradedWordRing
end SchurFunctorLifts
end
end
