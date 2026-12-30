import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.IntegerGrading
import Gln.Functoriality.SmallRank.Lattices.LatticeTheorem.DescentStep
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.SeparatingLinearForm
import Gln.Functoriality.SmallRank.Lattices.LatticeTheorem.LevelInduction
import Gln.Functoriality.SmallRank.Statements.SatoTate.GaloisData
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LevelFatouLimit
variable {n : ℕ} {L L' : Lev n} (S : PreLevelTowerStep L.toLv0 L'.toLv0)

def Y (g : L.B → ℝ≥0∞) (j : ℤ) (c : L'.B) : ℝ≥0∞ :=
  ∑' w, if L.h S.x w = j then g w * S.classMultiplicity₂ w c else 0

def LevelPartProduct (g : L.B → ℝ≥0∞) (j : ℤ) (e : L.B) : ℝ≥0∞ :=
  ∑' c, if L.h S.x c = j then g c * (L.N S.y c e : ℝ≥0∞) else 0

theorem tsum_nat {B : Type} (s : Finset B) (f : B → ℕ) (hf : ∀ e, e ∉ s → f e = 0) :
    ∑' e, (f e : ℝ≥0∞) = ((∑ e ∈ s, f e : ℕ) : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := s) (fun e he => by rw [hf e he]; simp)]
  push_cast; rfl

theorem N_comm (a c e : L.B) : L.N a c e = L.N c a e := by
  unfold Lv0.N; rw [mul_comm]

variable {S}

theorem classCoeff_cast (hk : S.Ok) (a : L.B) (c : L'.B) : (S.classMultiplicity₂ a c : ℤ) = L'.𝓑.b.repr (S.cl a) c :=
  Int.toNat_of_nonneg (hk.clp a c)

theorem cl_sum (hD : Der) (hk : S.Ok) (c : L.B) (c' : L'.B) :
    (∑' e, if L.h S.x e = L.h S.x c + 1 then (L.N S.y c e : ℝ≥0∞) * S.classMultiplicity₂ e c' else 0) = S.classMultiplicity₂ c c' := by
  have h4 := (hD n L.toLv0 L'.toLv0 S hk).2.2.2.1 c
  have h5 : (S.classMultiplicity₂ c c' : ℤ) = ∑ e ∈ (L.𝓑.b.repr (L.𝓑.b S.y * L.𝓑.b c)).support,
      ((if L.h S.x e = L.h S.x c + 1 then L.N S.y c e * S.classMultiplicity₂ e c' else 0 : ℕ) : ℤ) := by
    rw [classCoeff_cast hk]
    conv_lhs => rw [h4]
    rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with he
    · rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul, LevelAdjacencyFiniteness.N_cast, classCoeff_cast hk]
    · simp
  have h6 : S.classMultiplicity₂ c c' = ∑ e ∈ (L.𝓑.b.repr (L.𝓑.b S.y * L.𝓑.b c)).support,
      (if L.h S.x e = L.h S.x c + 1 then L.N S.y c e * S.classMultiplicity₂ e c' else 0 : ℕ) := by
    exact_mod_cast h5
  rw [h6, ← tsum_nat]
  · refine tsum_congr fun e => ?_
    split_ifs <;> simp
  · intro e he
    have : L.N S.y c e = 0 := by
      unfold Lv0.N
      rw [Finsupp.notMem_support_iff.1 he]; rfl
    simp [this]

theorem top_sum (hD : Der) (hk : S.Ok) (a : L.B) (d : W n) (hd : d S.x = 0) :
    (L.bt a (d + L.h S.x a • er S.x) : ℝ≥0∞) = ∑' c, (S.classMultiplicity₂ a c : ℝ≥0∞) * L'.bt c d := by
  have h6 := (hD n L.toLv0 L'.toLv0 S hk).2.2.2.2.2.1 a d hd
  have h7 : L.bt a (d + L.h S.x a • er S.x) = ∑ c ∈ (L'.𝓑.b.repr (S.cl a)).support, S.classMultiplicity₂ a c * L'.bt c d := by
    exact_mod_cast h6
  rw [h7]
  have := tsum_nat (L'.𝓑.b.repr (S.cl a)).support (fun c => S.classMultiplicity₂ a c * L'.bt c d) (fun c hc => by
    have : S.classMultiplicity₂ a c = 0 := by
      unfold PreLevelTowerStep.classMultiplicity₂
      rw [Finsupp.notMem_support_iff.1 hc]; rfl
    simp [this])
  rw [← this]
  exact tsum_congr fun c => by push_cast; rfl

theorem Y_W (hD : Der) (hk : S.Ok) (g : L.B → ℝ≥0∞) (j : ℤ) (c' : L'.B) :
    Y S (LevelPartProduct S g j) (j + 1) c' = Y S g j c' := by
  unfold Y LevelPartProduct
  have h1 : ∀ e, (if L.h S.x e = j + 1 then
      (∑' c, if L.h S.x c = j then g c * (L.N S.y c e : ℝ≥0∞) else 0) * S.classMultiplicity₂ e c' else 0) =
      ∑' c, if L.h S.x e = j + 1 then
        (if L.h S.x c = j then g c * (L.N S.y c e : ℝ≥0∞) else 0) * S.classMultiplicity₂ e c' else 0 := by
    intro e
    split_ifs with he
    · rw [ENNReal.tsum_mul_right]
    · simp
  simp_rw [h1]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun c => ?_
  by_cases hc : L.h S.x c = j
  · subst hc
    simp only [if_true]
    rw [← cl_sum hD hk c c', ← ENNReal.tsum_mul_left]
    refine tsum_congr fun e => ?_
    split_ifs
    · rw [mul_assoc]
    · simp
  · simp [hc]

theorem Y_add (g g' : L.B → ℝ≥0∞) (j : ℤ) (c : L'.B) :
    Y S (fun w => g w + g' w) j c = Y S g j c + Y S g' j c := by
  unfold Y
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun w => ?_
  split_ifs
  · rw [add_mul]
  · simp

theorem Y_mono {g g' : L.B → ℝ≥0∞} {j : ℤ} (h : ∀ w, L.h S.x w = j → g w ≤ g' w) (c : L'.B) :
    Y S g j c ≤ Y S g' j c := by
  unfold Y
  refine ENNReal.tsum_le_tsum fun w => ?_
  split_ifs with hw
  · gcongr; exact h w hw
  · exact le_rfl

theorem tsum_classSum_mul_weightMult (hD : Der) (hk : S.Ok) (g : L.B → ℝ≥0∞) (j : ℤ) (d : W n) (hd : d S.x = 0) :
    ∑' c, Y S g j c * L'.bt c d = ∑' w, if L.h S.x w = j then g w * L.bt w (d + j • er S.x) else 0 := by
  unfold Y
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun w => ?_
  by_cases hw : L.h S.x w = j
  · subst hw
    simp only [if_true]
    rw [top_sum hD hk w d hd, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun c => by rw [mul_assoc]
  · simp [hw]

structure ConsecutiveElementProperties (S : PreLevelTowerStep L.toLv0 L'.toLv0) (A Ap : L.B) (j : ℤ) : Prop where
  hA : L.h S.x A = j
  hAp : L.h S.x Ap = j + 1
  hN : ∀ w, L.h S.x w = j + 1 → L.N S.y A w = if w = Ap then 1 else 0

section
variable (h0 : LevelHeightBasicFacts) (h1 : LevelSaturationBase) (hk : S.Ok) {A Ap : L.B} {j : ℤ} (P : ConsecutiveElementProperties S A Ap j)
include h0 h1 hk P

theorem hy1 : L.h S.x S.y = 1 := hk.hy

theorem tb : (∀ a w, L.h S.x a + 1 < L.h S.x w → L.Tb a w = 0) ∧
    (∀ a w, L.h S.x w = L.h S.x a + 1 → L.Tb a w = L.N S.y a w) := by
  have hb : L.bt S.y (er S.x) ≠ 0 := (LevelAdjacencyFiniteness.weightMult_ne_zero_iff L.toLv0 _ _).2 hk.yx
  have := h1 n L S.x S.y hk.xI hk.one_le_T_unit hb
  exact ⟨this.2.2.2.1, this.2.2.2.2.1⟩

theorem N_lvl {a c e : L.B} (hN : L.N a c e ≠ 0) : L.h S.x e ≤ L.h S.x a + L.h S.x c :=
  (h0 n L.toLv0 S.x).1 a c e (Nat.pos_of_ne_zero hN)

theorem E1 (e : L.B) (he : L.h S.x e = j + 1) :
    (∑' c, L.Tb A c * (L.N c S.y e : ℝ≥0∞)) = (L.N Ap S.y e : ℝ≥0∞) + LevelPartProduct S (L.Tb A) j e := by
  obtain ⟨t1, t2⟩ := tb h0 h1 hk P
  have hp : ∀ c, L.Tb A c * (L.N c S.y e : ℝ≥0∞) = (if c = Ap then (L.N Ap S.y e : ℝ≥0∞) else 0) +
      (if L.h S.x c = j then L.Tb A c * (L.N S.y c e : ℝ≥0∞) else 0) := by
    intro c
    by_cases hc : L.h S.x c = j
    · have : c ≠ Ap := fun h => by have := P.hAp; rw [← h, hc] at this; omega
      rw [if_neg this, if_pos hc, zero_add, N_comm]
    · by_cases hcA : c = Ap
      · subst hcA
        rw [if_pos rfl, if_neg hc, add_zero, t2 A c (by rw [P.hA, P.hAp]), P.hN c P.hAp]
        simp
      · rw [if_neg hcA, if_neg hc, zero_add]
        rcases lt_trichotomy (L.h S.x c) (j + 1) with hl | hl | hl
        · have : L.N c S.y e = 0 := by
            by_contra hne
            have := N_lvl h0 h1 hk P hne
            rw [hy1 h0 h1 hk P, he] at this
            omega
          simp [this]
        · rw [t2 A c (by rw [P.hA, hl]), P.hN c hl, if_neg hcA]; simp
        · rw [t1 A c (by rw [P.hA]; omega)]; simp
  unfold LevelPartProduct
  rw [tsum_congr hp, ENNReal.tsum_add, tsum_ite_eq]

theorem E2 (e : L.B) (he : L.h S.x e = j + 1) :
    (∑' w, (L.N A S.y w : ℝ≥0∞) * L.Tb w e) = L.Tb Ap e + LevelPartProduct S (fun w => (L.N A S.y w : ℝ≥0∞)) j e := by
  obtain ⟨t1, t2⟩ := tb h0 h1 hk P
  have hp : ∀ w, (L.N A S.y w : ℝ≥0∞) * L.Tb w e = (if w = Ap then L.Tb Ap e else 0) +
      (if L.h S.x w = j then (L.N A S.y w : ℝ≥0∞) * (L.N S.y w e : ℝ≥0∞) else 0) := by
    intro w
    by_cases hw : L.h S.x w = j
    · have : w ≠ Ap := fun h => by have := P.hAp; rw [← h, hw] at this; omega
      rw [if_neg this, if_pos hw, zero_add, t2 w e (by rw [he, hw])]
    · by_cases hwA : w = Ap
      · subst hwA
        rw [if_pos rfl, if_neg hw, add_zero, N_comm, P.hN w P.hAp]
        simp
      · rw [if_neg hwA, if_neg hw, zero_add]
        rcases lt_trichotomy (L.h S.x w) (j + 1) with hl | hl | hl
        · rw [t1 w e (by rw [he]; omega)]; simp
        · rw [N_comm, P.hN w hl, if_neg hwA]; simp
        · have : L.N A S.y w = 0 := by
            by_contra hne
            have := N_lvl h0 h1 hk P hne
            rw [hy1 h0 h1 hk P, P.hA] at this
            omega
          simp [this]
  unfold LevelPartProduct
  rw [tsum_congr hp, ENNReal.tsum_add, tsum_ite_eq]

theorem Z_ge (hD : Der) (c : L'.B) :
    Y S (fun w => (L.N Ap S.y w : ℝ≥0∞)) (j + 1) c + Y S (L.Tb A) j c ≤
      Y S (L.Tb Ap) (j + 1) c + Y S (fun w => (L.N A S.y w : ℝ≥0∞)) j c := by
  have e1 := Y_W hD hk (L.Tb A) j c
  have e2 := Y_W hD hk (fun w => (L.N A S.y w : ℝ≥0∞)) j c
  rw [← e1, ← e2, ← Y_add, ← Y_add]
  refine Y_mono (fun e he => ?_) c
  rw [← E1 h0 h1 hk P e he, ← E2 h0 h1 hk P e he]
  exact L.hc A S.y e
end
end LevelFatouLimit
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LevelFatouLimit
variable {n : ℕ} {L L' : Lev n} {S : PreLevelTowerStep L.toLv0 L'.toLv0}

theorem coeff_mul' (f g : IntLaurentPolynomialRing n) (D : W n) :
    (g * f).coeff D = ∑ w ∈ f.coeff.support, f.coeff w * g.coeff (D - w) := by
  conv_lhs => rw [eq_sum_smul_laurentMonomial f]
  rw [Finsupp.sum, Finset.mul_sum]
  have : ∀ s : Finset (W n), (∑ w ∈ s, g * (f.coeff w • laurentMonomial₃ w)).coeff D =
      ∑ w ∈ s, (g * (f.coeff w • laurentMonomial₃ w)).coeff D := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  rw [this]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm g, coeff_laurentMonomial_mul]

theorem coeff_tsum (h0 : LevelHeightBasicFacts) (x : Fin n) (a c : L.B) (D : W n) :
    ∑' e, (L.N a c e : ℝ≥0∞) * L.bt e D = (((L.β (L.𝓑.b a) * L.β (L.𝓑.b c)).coeff D).toNat : ℝ≥0∞) := by
  have h3 := (h0 n L.toLv0 x).2.2.1 a c D
  have h4 : ((L.β (L.𝓑.b a) * L.β (L.𝓑.b c)).coeff D).toNat =
      ∑ e ∈ (L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c)).support, L.N a c e * L.bt e D := by
    rw [← h3]
    have : (∑ e ∈ (L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c)).support, (L.N a c e : ℤ) * L.bt e D) =
      ((∑ e ∈ (L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c)).support, L.N a c e * L.bt e D : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.toNat_natCast]
  rw [h4, ← tsum_nat]
  · exact tsum_congr fun e => by push_cast; rfl
  · intro e he
    have : L.N a c e = 0 := by
      unfold Lv0.N
      rw [Finsupp.notMem_support_iff.1 he]; rfl
    simp [this]

def mY (S : PreLevelTowerStep L.toLv0 L'.toLv0) (i : Fin n) : ℕ := L.bt S.y (er i)

theorem coeff_y (h1 : LevelSaturationBase) (hk : S.Ok) (A : L.B) (D : W n) :
    ((L.β (L.𝓑.b A) * L.β (L.𝓑.b S.y)).coeff D).toNat =
      L.bt A (D - er S.x) + ∑ i ∈ L.I.erase S.x, mY S i * L.bt A (D - er i) := by
  have hb : L.bt S.y (er S.x) ≠ 0 := (LevelAdjacencyFiniteness.weightMult_ne_zero_iff L.toLv0 _ _).2 hk.yx
  obtain ⟨-, hy1, hy2, -⟩ := h1 n L S.x S.y hk.xI hk.one_le_T_unit hb
  have hsub : (L.β (L.𝓑.b S.y)).coeff.support ⊆ L.I.image er := by
    intro w hw
    have hw' : L.bt S.y w ≠ 0 := (LevelAdjacencyFiniteness.weightMult_ne_zero_iff L.toLv0 _ _).2 (Finsupp.mem_support_iff.1 hw)
    have := hy2 w
    by_cases hex : ∃ i ∈ L.I, w = er i
    · obtain ⟨i, hi, rfl⟩ := hex
      exact Finset.mem_image_of_mem _ hi
    · rw [if_neg hex] at this; omega
  have hz : (L.β (L.𝓑.b A) * L.β (L.𝓑.b S.y)).coeff D =
      ∑ i ∈ L.I, (mY S i : ℤ) * (L.bt A (D - er i) : ℤ) := by
    rw [coeff_mul', Finset.sum_subset hsub (fun w _ hw => by
      rw [Finsupp.notMem_support_iff.1 hw, zero_mul]),
      Finset.sum_image (fun a _ b _ h => basisWeight_injective h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LevelAdjacencyFiniteness.weightMult_cast, mY, LevelAdjacencyFiniteness.weightMult_cast]
  rw [hz, ← Finset.add_sum_erase _ _ hk.xI]
  have : (mY S S.x) = 1 := hy1
  rw [this]
  have e : (1 : ℕ) * L.bt A (D - er S.x) + ∑ i ∈ L.I.erase S.x, mY S i * L.bt A (D - er i) =
    L.bt A (D - er S.x) + ∑ i ∈ L.I.erase S.x, mY S i * L.bt A (D - er i) := by rw [one_mul]
  rw [← e]
  have : ((1 : ℕ) : ℤ) * (L.bt A (D - er S.x) : ℤ) + ∑ i ∈ L.I.erase S.x, (mY S i : ℤ) * (L.bt A (D - er i) : ℤ) =
    ((1 * L.bt A (D - er S.x) + ∑ i ∈ L.I.erase S.x, mY S i * L.bt A (D - er i) : ℕ) : ℤ) := by push_cast; rfl
  rw [this, Int.toNat_natCast]

theorem D_x {d : W n} {x : Fin n} (hd : d x = 0) (j : ℤ) : (d + j • er x) x = j := by
  simp [er, hd]

section
variable (h0 : LevelHeightBasicFacts) (h1 : LevelSaturationBase) (hk : S.Ok) (hD : Der) {A Ap : L.B} {j : ℤ} (P : ConsecutiveElementProperties S A Ap j)
include h0 h1 hk hD P

theorem F (d : W n) (hd : d S.x = 0) :
    (∑' c, Y S (fun w => (L.N A S.y w : ℝ≥0∞)) j c * L'.bt c d) + L.bt Ap (d + j • er S.x) =
      (L.bt A (d + j • er S.x - er S.x) : ℝ≥0∞) +
        ((∑ i ∈ L.I.erase S.x, mY S i * L.bt A (d + j • er S.x - er i) : ℕ) : ℝ≥0∞) := by
  have hc := coeff_tsum (L := L) h0 S.x A S.y (d + j • er S.x)
  rw [coeff_y h1 hk] at hc
  push_cast at hc
  have hcast : ((L.bt A (d + j • er S.x - er S.x) : ℝ≥0∞) +
        ((∑ i ∈ L.I.erase S.x, mY S i * L.bt A (d + j • er S.x - er i) : ℕ) : ℝ≥0∞)) =
      (L.bt A (d + j • er S.x - er S.x) : ℝ≥0∞) + ∑ i ∈ L.I.erase S.x, (mY S i : ℝ≥0∞) * (L.bt A (d + j • er S.x - er i) : ℝ≥0∞) := by
    push_cast; rfl
  rw [hcast, ← hc, tsum_classSum_mul_weightMult hD hk _ _ _ hd]
  have hp : ∀ e, (L.N A S.y e : ℝ≥0∞) * L.bt e (d + j • er S.x) =
      (if L.h S.x e = j then (L.N A S.y e : ℝ≥0∞) * L.bt e (d + j • er S.x) else 0) +
      (if e = Ap then (L.bt Ap (d + j • er S.x) : ℝ≥0∞) else 0) := by
    intro e
    by_cases he : L.h S.x e = j
    · have : e ≠ Ap := fun h => by have := P.hAp; rw [← h, he] at this; omega
      rw [if_pos he, if_neg this, add_zero]
    · by_cases heA : e = Ap
      · subst heA
        rw [if_neg he, if_pos rfl, zero_add, N_comm, P.hN e P.hAp]
        simp
      · rw [if_neg he, if_neg heA, add_zero]
        rcases lt_trichotomy (L.h S.x e) (j + 1) with hl | hl | hl
        · have : L.bt e (d + j • er S.x) = 0 := by
            by_contra hne
            have := (h0 n L.toLv0 S.x).2.1 e |>.2 _ hne
            rw [D_x hd] at this
            omega
          rw [this, Nat.cast_zero, mul_zero]
        · rw [N_comm, P.hN e hl, if_neg heA]; simp
        · have : L.N A S.y e = 0 := by
            by_contra hne
            have := N_lvl h0 h1 hk P hne
            rw [hy1 h0 h1 hk P, P.hA] at this
            omega
          simp [this]
  rw [tsum_congr hp, ENNReal.tsum_add, tsum_ite_eq]

theorem Y_nat (c : L'.B) : ∃ m : ℕ, Y S (fun w => (L.N A S.y w : ℝ≥0∞)) j c = m := by
  refine ⟨∑ w ∈ (L.𝓑.b.repr (L.𝓑.b A * L.𝓑.b S.y)).support,
    (if L.h S.x w = j then L.N A S.y w * S.classMultiplicity₂ w c else 0), ?_⟩
  rw [← tsum_nat (L.𝓑.b.repr (L.𝓑.b A * L.𝓑.b S.y)).support
    (fun w => if L.h S.x w = j then L.N A S.y w * S.classMultiplicity₂ w c else 0)]
  · unfold Y
    refine tsum_congr fun w => ?_
    split_ifs <;> simp
  · intro e he
    have : L.N A S.y e = 0 := by
      unfold Lv0.N
      rw [Finsupp.notMem_support_iff.1 he]; rfl
    simp [this]
end

theorem top_eq (hk : S.Ok) {A : L.B} {j : ℤ} {a : L'.B} (hA : L.h S.x A = j) (hcl : S.cl A = L'.𝓑.b a)
    (d : W n) (hd : d S.x = 0) : L.bt A (d + j • er S.x) = L'.bt a d := by
  have := hk.top A d hd
  rw [hcl, hA] at this
  unfold Lv0.bt
  rw [this]

theorem U_eq (hk : S.Ok) {A : L.B} {j : ℤ} {a : L'.B} (hA : L.h S.x A = j) (hcl : S.cl A = L'.𝓑.b a)
    (d : W n) (hd : d S.x = 0) : ∑ i ∈ L.I.erase S.x, mY S i * L.bt A (d + j • er S.x - er i) =
      ∑ i ∈ L.I.erase S.x, mY S i * L'.bt a (d - er i) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hix : i ≠ S.x := Finset.ne_of_mem_erase hi
  have h1 : (d - er i) S.x = 0 := by simp [er, hd, hix.symm]
  have h2 : d + j • er S.x - er i = (d - er i) + j • er S.x := by abel
  rw [h2, top_eq hk hA hcl _ h1]

theorem arith {Sx0 Sx1 Sp0 Sp1 df0 df1 Dd E f0 f1 f2 U : ℝ≥0∞} (hE : E ≠ ∞) (h0 : f0 ≠ ∞) (h1 : f1 ≠ ∞)
    (h2 : f2 ≠ ∞) (hU : U ≠ ∞) (s0 : Sx0 + f1 + df0 = E + f0) (s1 : Sx1 + f2 + df1 = E + f1)
    (p0 : Sp0 + f1 = f0 + U) (p1 : Sp1 + f2 = f1 + U) (sm : Sp1 + Sx0 + Dd = Sx1 + Sp0) :
    Sx0 ≠ ∞ ∧ Sx1 ≠ ∞ ∧ Sp0 ≠ ∞ ∧ Sp1 ≠ ∞ ∧ Dd ≠ ∞ ∧ df1 ≠ ∞ ∧ df0 = df1 + Dd := by
  have a0 : Sx0 + f1 + df0 ≠ ∞ := by rw [s0]; exact ENNReal.add_ne_top.2 ⟨hE, h0⟩
  have a1 : Sx1 + f2 + df1 ≠ ∞ := by rw [s1]; exact ENNReal.add_ne_top.2 ⟨hE, h1⟩
  have a2 : Sp0 + f1 ≠ ∞ := by rw [p0]; exact ENNReal.add_ne_top.2 ⟨h0, hU⟩
  have a3 : Sp1 + f2 ≠ ∞ := by rw [p1]; exact ENNReal.add_ne_top.2 ⟨h1, hU⟩
  simp only [ENNReal.add_ne_top] at a0 a1 a2 a3
  have hSx1 := a1.1.1
  have hSp0 := a2.1
  have a4 : Sp1 + Sx0 + Dd ≠ ∞ := by rw [sm]; exact ENNReal.add_ne_top.2 ⟨hSx1, hSp0⟩
  simp only [ENNReal.add_ne_top] at a4
  refine ⟨a0.1.1, hSx1, hSp0, a3.1, a4.2, a1.2, ?_⟩
  lift Sx0 to NNReal using a0.1.1
  lift Sx1 to NNReal using hSx1
  lift Sp0 to NNReal using hSp0
  lift Sp1 to NNReal using a3.1
  lift df0 to NNReal using a0.2
  lift df1 to NNReal using a1.2
  lift Dd to NNReal using a4.2
  lift E to NNReal using hE
  lift f0 to NNReal using h0
  lift f1 to NNReal using h1
  lift f2 to NNReal using h2
  lift U to NNReal using hU
  norm_cast at s0 s1 p0 p1 sm ⊢
  have t0 := congrArg ((↑) : NNReal → ℝ) s0
  have t1 := congrArg ((↑) : NNReal → ℝ) s1
  have t2 := congrArg ((↑) : NNReal → ℝ) p0
  have t3 := congrArg ((↑) : NNReal → ℝ) p1
  have t4 := congrArg ((↑) : NNReal → ℝ) sm
  push_cast at t0 t1 t2 t3 t4
  apply NNReal.coe_injective
  push_cast
  linarith
end LevelFatouLimit
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LevelFatouLimit
variable {n : ℕ} {L L' : Lev n} {S : PreLevelTowerStep L.toLv0 L'.toLv0}

theorem step (h0 : LevelHeightBasicFacts) (h1 : LevelSaturationBase) (hk : S.Ok) (hD : Der) {A Ap App : L.B} {j : ℤ} {a : L'.B}
    (P0 : ConsecutiveElementProperties S A Ap j) (P1 : ConsecutiveElementProperties S Ap App (j + 1)) (c0 : S.cl A = L'.𝓑.b a) (c1 : S.cl Ap = L'.𝓑.b a)
    (d : W n) (hd : d S.x = 0)
    (s0 : (∑' c, Y S (L.Tb A) j c * L'.bt c d) + L.bt Ap (d + j • er S.x) + L.df A (d + j • er S.x) =
      L'.eb a d + L.bt A (d + (j - 1) • er S.x))
    (s1 : (∑' c, Y S (L.Tb Ap) (j + 1) c * L'.bt c d) + L.bt App (d + (j + 1) • er S.x) +
      L.df Ap (d + (j + 1) • er S.x) = L'.eb a d + L.bt Ap (d + (j + 1 - 1) • er S.x)) :
    L.df Ap (d + (j + 1) • er S.x) ≤ L.df A (d + j • er S.x) ∧ ∀ c, 1 ≤ L'.bt c d → ∃ (k : ℤ) (δ : ℝ), 0 ≤ δ ∧
      δ ≤ (L.df A (d + j • er S.x)).toReal - (L.df Ap (d + (j + 1) • er S.x)).toReal ∧
      (Y S (L.Tb Ap) (j + 1) c).toReal - (Y S (L.Tb A) j c).toReal = k + δ := by
  have ej : j + 1 - 1 = j := by ring
  rw [ej] at s1
  have e0 : d + j • er S.x - er S.x = d + (j - 1) • er S.x := by rw [sub_smul, one_smul]; abel
  have e1 : d + (j + 1) • er S.x - er S.x = d + j • er S.x := by rw [add_smul, one_smul]; abel
  have p0 := F h0 h1 hk hD P0 d hd
  have p1 := F h0 h1 hk hD P1 d hd
  rw [e0, U_eq hk P0.hA c0 d hd] at p0
  rw [e1, U_eq hk P1.hA c1 d hd] at p1
  set X0 := Y S (L.Tb A) j with hX0
  set X1 := Y S (L.Tb Ap) (j + 1) with hX1
  set Pa := Y S (fun w => (L.N A S.y w : ℝ≥0∞)) j with hPa
  set Pb := Y S (fun w => (L.N Ap S.y w : ℝ≥0∞)) (j + 1) with hPb
  let δ : L'.B → ℝ≥0∞ := fun c => (X1 c + Pa c) - (Pb c + X0 c)
  have hδ : ∀ c, (Pb c + X0 c) + δ c = X1 c + Pa c := fun c =>
    add_tsub_cancel_of_le (Z_ge h0 h1 hk P0 hD c)
  have sm : (∑' c, Pb c * L'.bt c d) + (∑' c, X0 c * L'.bt c d) + (∑' c, δ c * L'.bt c d) =
      (∑' c, X1 c * L'.bt c d) + ∑' c, Pa c * L'.bt c d := by
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine tsum_congr fun c => ?_
    rw [← add_mul, ← add_mul, ← add_mul, hδ]
  obtain ⟨fX0, fX1, fP0, fP1, fD, fd1, hdf⟩ := arith (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
    (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _) s0 s1 p0 p1 sm
  refine ⟨by rw [hdf]; exact le_self_add, fun c hc => ?_⟩
  have hcc : (1 : ℝ≥0∞) ≤ L'.bt c d := by exact_mod_cast hc
  have le : ∀ f : L'.B → ℝ≥0∞, f c ≤ ∑' c, f c * L'.bt c d := fun f =>
    calc f c = f c * 1 := (mul_one _).symm
      _ ≤ f c * L'.bt c d := by gcongr
      _ ≤ _ := ENNReal.le_tsum (f := fun c => f c * (L'.bt c d : ℝ≥0∞)) c
  have fx0 : X0 c ≠ ∞ := ne_top_of_le_ne_top fX0 (le X0)
  have fx1 : X1 c ≠ ∞ := ne_top_of_le_ne_top fX1 (le X1)
  have fdc : δ c ≠ ∞ := ne_top_of_le_ne_top fD (le δ)
  obtain ⟨m0, hm0⟩ : ∃ m : ℕ, Pa c = m := Y_nat h0 h1 hk hD P0 c
  obtain ⟨m1, hm1⟩ : ∃ m : ℕ, Pb c = m := Y_nat h0 h1 hk hD P1 c
  refine ⟨(m1 : ℤ) - m0, (δ c).toReal, ENNReal.toReal_nonneg, ?_, ?_⟩
  · rw [hdf, ENNReal.toReal_add fd1 fD]
    have := ENNReal.toReal_mono fD (le δ)
    linarith
  · have := congrArg ENNReal.toReal (hδ c)
    rw [hm0, hm1, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, fx0⟩) fdc,
      ENNReal.toReal_add (ENNReal.natCast_ne_top _) fx0, ENNReal.toReal_add fx1 (ENNReal.natCast_ne_top _),
      ENNReal.toReal_natCast, ENNReal.toReal_natCast] at this
    push_cast
    linarith

theorem fatou (Λ : Lim) {B' : Type} (X : ℤ → B' → ℝ≥0∞) (b : B' → ℕ) :
    ∑' c, Λ.L (fun j => X j c) * b c ≤ Λ.L fun j => ∑' c, X j c * b c := by
  have hs : ∀ s : Finset B', ∑ c ∈ s, Λ.L (fun j => X j c) * b c = Λ.L fun j => ∑ c ∈ s, X j c * b c := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using (Λ.const 0).symm
    | cons c s hc ih =>
      simp only [Finset.sum_cons]
      rw [ih]
      have h1 := Λ.add (fun j => X j c * b c) (fun j => ∑ c ∈ s, X j c * b c)
      have h2 := Λ.smul (b c) (fun j => X j c) (ENNReal.natCast_ne_top _)
      simp only [mul_comm (b c : ℝ≥0∞)] at h2
      rw [← h2]
      exact h1.symm
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [hs]
  exact Λ.mono _ _ (Eventually.of_forall fun j =>
    ENNReal.sum_le_tsum (f := fun c => X j c * (b c : ℝ≥0∞)) s)

theorem lim_abs (Λ : Lim) {B' : Type} (X : ℤ → B' → ℝ≥0∞) (b : B' → ℕ) (z : ℤ → ℝ≥0∞) (G : ℤ → ℕ) (E : ℕ)
    (hanti : ∀ᶠ j in atTop, z (j + 1) ≤ z j)
    (star : ∀ᶠ j in atTop, (∑' c, X j c * b c) + (G (j + 1) : ℝ≥0∞) + z j = E + G j)
    (ε : ℝ≥0∞) (hε : 0 < ε) : ∀ᶠ j in atTop, z j ≤ ((E : ℝ≥0∞) - ∑' c, Λ.L (fun j => X j c) * b c) + ε := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hanti.and star)
  let u : ℕ → ℝ≥0∞ := fun i => z (J + i)
  have hu : Antitone u := antitone_nat_of_succ_le fun i => by
    have := (hJ (J + i) (by omega)).1
    simp only [u]
    have e : J + ((i + 1 : ℕ) : ℤ) = J + i + 1 := by push_cast; ring
    rw [e]; exact this
  have hz : ∀ j, J ≤ j → z j = u (j - J).toNat := fun j hj => by
    simp only [u]
    congr 1
    omega
  let t := ⨅ i, u i
  have hfin : u 0 ≠ ∞ := by
    have h := (hJ J le_rfl).2
    have : (∑' c, X J c * b c) + (G (J + 1) : ℝ≥0∞) + z J ≠ ∞ := by
      rw [h]; exact ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.natCast_ne_top _⟩
    simpa [u] using (ENNReal.add_ne_top.1 this).2
  have ht : t ≠ ∞ := ne_top_of_le_ne_top hfin (iInf_le u 0)
  obtain ⟨i, hi⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right ht hε.ne')
  have hT : ∀ᶠ j in atTop, t ≤ z j := by
    filter_upwards [eventually_ge_atTop J] with j hj
    rw [hz j hj]; exact iInf_le u _
  have h1 : Λ.L (fun _ => t) ≤ Λ.L z := Λ.mono _ _ hT
  rw [Λ.const] at h1
  have h2 : Λ.L ((fun j => ∑' c, X j c * b c) + z) ≤ Λ.L fun _ => (E : ℝ≥0∞) :=
    Λ.telescopingLe _ _ (fun j => (G j : ℝ≥0∞)) (Eventually.of_forall fun _ => ENNReal.natCast_ne_top _)
      (star.mono fun j h => by
        simp only [Pi.add_apply]
        rw [add_right_comm, h])
  rw [Λ.const, Λ.add] at h2
  have h3 := fatou Λ X b
  have h4 : (∑' c, Λ.L (fun j => X j c) * b c) + t ≤ E := (add_le_add h3 h1).trans h2
  have hM : (∑' c, Λ.L (fun j => X j c) * b c) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top E) (le_self_add.trans h4)
  have h5 : t ≤ (E : ℝ≥0∞) - ∑' c, Λ.L (fun j => X j c) * b c := ENNReal.le_sub_of_add_le_left hM h4
  filter_upwards [eventually_ge_atTop (J + i)] with j hj
  rw [hz j (by omega)]
  calc u (j - J).toNat ≤ u i := hu (by omega)
    _ ≤ t + ε := hi.le
    _ ≤ _ := by gcongr
end LevelFatouLimit
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL

theorem l3 : L3 := by
  intro n Λ L L' S hyp hS a
  obtain ⟨h0, h1, hD, hk, hAv⟩ := id hyp
  have st := hS n Λ L L' S hyp a
  obtain ⟨J1, r⟩ := eventually_atTop.1 (hk.repl a)
  obtain ⟨J2, s⟩ := eventually_atTop.1 st
  have key : ∀ᶠ j in atTop, ∀ d, d S.x = 0 → L.df (S.rep a (j + 1)) (d + (j + 1) • er S.x) ≤ L.df (S.rep a j) (d + j • er S.x) ∧
      ∀ c, 1 ≤ L'.bt c d → ∃ (k : ℤ) (δ : ℝ), 0 ≤ δ ∧
        δ ≤ (L.df (S.rep a j) (d + j • er S.x)).toReal - (L.df (S.rep a (j + 1)) (d + (j + 1) • er S.x)).toReal ∧
        (S.X a (j + 1) c).toReal - (S.X a j c).toReal = k + δ := by
    filter_upwards [eventually_ge_atTop (max J1 J2)] with j hj d hd
    have hj1 : J1 ≤ j := le_trans (le_max_left _ _) hj
    have hj2 : J2 ≤ j := le_trans (le_max_right _ _) hj
    have r0 := r j hj1
    have r1 := r (j + 1) (by omega)
    have r2 := r (j + 1 + 1) (by omega)
    exact LevelFatouLimit.step h0 h1 hk hD (A := S.rep a j) (Ap := S.rep a (j + 1)) (App := S.rep a (j + 1 + 1))
      ⟨r0.1, r1.1, r0.2.2⟩ ⟨r1.1, r2.1, r1.2.2⟩ r0.2.1 r1.2.1 d hd (s j hj2 d hd) (s (j + 1) (by omega) d hd)
  refine ⟨key, fun d hd ε hε => ?_⟩
  have hl := LevelFatouLimit.lim_abs Λ (fun j c => S.X a j c) (fun c => L'.bt c d)
    (fun j => L.df (S.rep a j) (d + j • er S.x)) (fun j => L.bt (S.rep a j) (d + (j - 1) • er S.x)) (L'.eb a d)
    (key.mono fun j h => (h d hd).1)
    (by
      filter_upwards [st] with j h
      have := h d hd
      simp only [add_sub_cancel_right]
      exact this) ε hε
  refine hl.mono fun j h => h.trans (le_of_eq ?_)
  unfold Lev.df Lev.mTb
  simp_rw [hAv a]
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LevelClassSumInequality
variable {n : ℕ}

theorem toNat_mul' {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a * b).toNat = a.toNat * b.toNat := by
  have h : (((a * b).toNat : ℕ) : ℤ) = ((a.toNat * b.toNat : ℕ) : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg (mul_nonneg ha hb), Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
  exact_mod_cast h

theorem tsum_toNat {α : Type} (s : Finset α) (f : α → ℤ) (hf : ∀ i, 0 ≤ f i) (hs : ∀ i, i ∉ s → f i = 0) :
    ∑' i, ((f i).toNat : ℝ≥0∞) = ((∑ i ∈ s, f i).toNat : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := s) (fun i hi => by simp [hs i hi])]
  have h1 : (((∑ i ∈ s, f i).toNat : ℕ) : ℤ) = ((∑ i ∈ s, (f i).toNat : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => hf i)]
    push_cast
    exact Finset.sum_congr rfl fun i _ => (Int.toNat_of_nonneg (hf i)).symm
  have h2 : (∑ i ∈ s, f i).toNat = ∑ i ∈ s, (f i).toNat := by exact_mod_cast h1
  rw [h2]; push_cast; rfl

theorem tsum_split {α : Type} (f : α → ℝ≥0∞) (P : α → Prop) [DecidablePred P] (w0 : α) (h0 : ¬ P w0) :
    (∑' w, if P w then f w else 0) + f w0 ≤ ∑' w, f w := by
  have h1 : f w0 = ∑' w, if w = w0 then f w else 0 := by
    rw [tsum_eq_single w0 (fun w hw => by simp [hw])]; simp
  rw [h1, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases hw : w = w0
  · subst hw; simp [h0]
  · simp only [hw, if_false, add_zero]
    split_ifs <;> simp

theorem lim_zero (Λ : Lim) : Λ.L (fun _ => 0) = 0 := Λ.const 0

theorem lim_sum (Λ : Lim) {ι : Type} (F : Finset ι) (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞) (z : ι → ℤ → ℝ≥0∞) :
    Λ.L (fun j => ∑ i ∈ F, c i * z i j) = ∑ i ∈ F, c i * Λ.L (z i) := by
  induction F using Finset.induction_on with
  | empty => simpa using lim_zero Λ
  | insert i F hi ih =>
    simp only [Finset.sum_insert hi]
    have h : (fun j => c i * z i j + ∑ i ∈ F, c i * z i j) =
        (fun j => c i * z i j) + (fun j => ∑ i ∈ F, c i * z i j) := rfl
    rw [h, Λ.add, Λ.smul _ _ (hc i), ih]

theorem lim_tsum_le (Λ : Lim) {ι : Type} (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞) (z : ι → ℤ → ℝ≥0∞) :
    ∑' i, Λ.L (z i) * c i ≤ Λ.L (fun j => ∑' i, z i j * c i) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have h1 : ∑ i ∈ F, Λ.L (z i) * c i = Λ.L (fun j => ∑ i ∈ F, c i * z i j) := by
    rw [lim_sum Λ F c hc z]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h1]
  refine Λ.mono _ _ (Eventually.of_forall fun j => ?_)
  simp only [mul_comm (c _)]
  exact ENNReal.sum_le_tsum F

theorem shift_iter (Λ : Lim) (z : ℤ → ℝ≥0∞) (E : ℝ≥0∞) (S : ℤ → ℝ≥0∞) (hE : E ≠ ∞) (hS : ∀ᶠ j in atTop, S j ≠ ∞)
    (hz : ∀ᶠ j in atTop, z j + S (j + 1) ≤ E + S j) (k : ℕ) :
    Λ.L (fun j => z (j + k)) = Λ.L z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : Tendsto (fun j : ℤ => j + (k : ℤ)) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    have h := Λ.shift (fun j => z (j + k)) ⟨E, fun j => S (j + k), hE, ht.eventually hS, by
      filter_upwards [ht.eventually hz] with j hj
      have e : j + 1 + (k : ℤ) = j + k + 1 := by ring
      simpa only [e] using hj⟩
    rw [← ih, ← h]
    congr 1; ext j; congr 1; push_cast; ring

end LevelClassSumInequality
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LevelClassSumInequality
variable {n : ℕ}

section
variable {L L' : Lv0 n} (S : PreLevelTowerStep L L')

theorem repr_mul (r q : L'.R) (e : L'.B) :
    L'.𝓑.b.repr (r * q) e =
      ∑ c ∈ (L'.𝓑.b.repr r).support, L'.𝓑.b.repr r c * L'.𝓑.b.repr (L'.𝓑.b c * q) e := by
  conv_lhs => rw [← L'.𝓑.b.linearCombination_repr r]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply,
    smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem tsum_classCoeff_mul_structureConstant (ok : S.Ok) (w : L.B) (a' e : L'.B) :
    ∑' c, (S.classMultiplicity₂ w c : ℝ≥0∞) * L'.N c a' e = ((L'.𝓑.b.repr (S.cl w * L'.𝓑.b a') e).toNat : ℝ≥0∞) := by
  rw [repr_mul, ← tsum_toNat _ (fun c => L'.𝓑.b.repr (S.cl w) c * L'.𝓑.b.repr (L'.𝓑.b c * L'.𝓑.b a') e)
    (fun c => mul_nonneg (ok.clp w c) (L'.𝓑.pos c a' e))
    (fun c hc => by simp [Finsupp.notMem_support_iff.1 hc])]
  refine tsum_congr fun c => ?_
  rw [toNat_mul' (ok.clp w c) (L'.𝓑.pos c a' e)]
  push_cast; rfl

theorem core (ok : S.Ok) (P : L.B → Prop) [DecidablePred P] (f : L.B →₀ ℤ) (hf : ∀ u, 0 ≤ f u) (e : L'.B) :
    ∑' u, (if P u then ((f u).toNat : ℝ≥0∞) * S.classMultiplicity₂ u e else 0) =
      ((L'.𝓑.b.repr (f.sum fun u m => if P u then m • S.cl u else 0) e).toNat : ℝ≥0∞) := by
  have h : L'.𝓑.b.repr (f.sum fun u m => if P u then m • S.cl u else 0) e =
      ∑ u ∈ f.support, if P u then f u * L'.𝓑.b.repr (S.cl u) e else 0 := by
    simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs
    · simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    · simp
  rw [h, ← tsum_toNat f.support (fun u => if P u then f u * L'.𝓑.b.repr (S.cl u) e else 0)
    (fun u => by split_ifs; exacts [mul_nonneg (hf u) (ok.clp u e), le_rfl])
    (fun u hu => by simp [Finsupp.notMem_support_iff.1 hu])]
  refine tsum_congr fun u => ?_
  split_ifs
  · rw [toNat_mul' (hf u) (ok.clp u e)]
    push_cast; rfl
  · simp
end

section
variable {L : Lev n} {L' : Lv0 n} (S : PreLevelTowerStep L.toLv0 L')

def LevelClassSum (a : L'.B) (j : ℤ) (c : L'.B) : ℝ≥0∞ :=
  ∑' w, if L.h S.x w = j then L.Tb (S.rep a j) w * S.classMultiplicity₂ w c else 0

theorem tsum_Xx_mul (a : L'.B) (j : ℤ) (g : L'.B → ℝ≥0∞) :
    ∑' c, LevelClassSum S a j c * g c =
      ∑' w, if L.h S.x w = j then L.Tb (S.rep a j) w * ∑' c, (S.classMultiplicity₂ w c : ℝ≥0∞) * g c else 0 := by
  simp only [LevelClassSum, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun w => ?_
  split_ifs
  · rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun c => mul_assoc _ _ _
  · simp

theorem tsum_classCoeff_mul_weightMult (hD : ∀ a d, d S.x = 0 → (L.bt a (d + L.h S.x a • er S.x) : ℤ) =
      ∑ c ∈ (L'.𝓑.b.repr (S.cl a)).support, (S.classMultiplicity₂ a c : ℤ) * L'.bt c d) (a : L.B) (d : W n) (hd : d S.x = 0) :
    ∑' c, (S.classMultiplicity₂ a c : ℝ≥0∞) * L'.bt c d = L.bt a (d + L.h S.x a • er S.x) := by
  have h : L.bt a (d + L.h S.x a • er S.x) = ∑ c ∈ (L'.𝓑.b.repr (S.cl a)).support, S.classMultiplicity₂ a c * L'.bt c d := by
    exact_mod_cast hD a d hd
  rw [h, tsum_eq_sum (s := (L'.𝓑.b.repr (S.cl a)).support)
    (fun c hc => by simp [PreLevelTowerStep.classMultiplicity₂, Finsupp.notMem_support_iff.1 hc])]
  push_cast; rfl

theorem eb_rep_eq_eb_add_bt (ok : S.Ok) (a : L'.B) (j : ℤ) (d : W n) (hd : d S.x = 0)
    (h1 : L.h S.x (S.rep a j) = j) (h2 : S.cl (S.rep a j) = L'.𝓑.b a) :
    L.eb (S.rep a j) (d + j • er S.x) = L'.eb a d + L.bt (S.rep a j) (d + (j - 1) • er S.x) := by
  have h := Finset.add_sum_erase L.I (fun i => L.bt (S.rep a j) (d + j • er S.x - er i)) ok.xI
  show ∑ i ∈ L.I, L.bt (S.rep a j) (d + j • er S.x - er i) = ∑ i ∈ L'.I, L'.bt a (d - er i) + _
  rw [← h, add_comm, ok.I']
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hix : i ≠ S.x := Finset.ne_of_mem_erase hi
    have hz0 : (d - er i) S.x = 0 := by simp [hd, er, hix.symm]
    have ht := ok.top (S.rep a j) (d - er i) hz0
    rw [h2, h1] at ht
    have e : d + j • er S.x - er i = d - er i + j • er S.x := by abel
    simp only [Lv0.bt]
    rw [ht, e]
  · have e : d + j • er S.x - er S.x = d + (j - 1) • er S.x := by
      rw [sub_smul, one_smul]; abel
    simp only [e]

theorem step_b (hD : ∀ a d, d S.x = 0 → (L.bt a (d + L.h S.x a • er S.x) : ℤ) =
      ∑ c ∈ (L'.𝓑.b.repr (S.cl a)).support, (S.classMultiplicity₂ a c : ℤ) * L'.bt c d) (ok : S.Ok)
    (hT : ∀ a w, L.h S.x w = L.h S.x a + 1 → L.Tb a w = L.N S.y a w) (a : L'.B) (j : ℤ) (d : W n) (hd : d S.x = 0)
    (h1 : L.h S.x (S.rep a j) = j) (h2 : S.cl (S.rep a j) = L'.𝓑.b a)
    (h3 : ∀ w, L.h S.x w = j + 1 → L.N S.y (S.rep a j) w = if w = S.rep a (j + 1) then 1 else 0)
    (h4 : L.h S.x (S.rep a (j + 1)) = j + 1) :
    (∑' c, LevelClassSum S a j c * L'.bt c d) + L.bt (S.rep a (j + 1)) (d + j • er S.x) ≤
      L'.eb a d + L.bt (S.rep a j) (d + (j - 1) • er S.x) := by
  have hb := L.hb (S.rep a j) (d + j • er S.x)
  have ht : L.Tb (S.rep a j) (S.rep a (j + 1)) = 1 := by
    rw [hT _ _ (by rw [h4, h1]), h3 _ h4]; simp
  have hs := tsum_split (fun w => L.Tb (S.rep a j) w * L.bt w (d + j • er S.x)) (fun w => L.h S.x w = j)
    (S.rep a (j + 1)) (by simp [h4])
  have hz : ∑' c, LevelClassSum S a j c * L'.bt c d =
      ∑' w, if L.h S.x w = j then L.Tb (S.rep a j) w * L.bt w (d + j • er S.x) else 0 := by
    rw [tsum_Xx_mul]
    refine tsum_congr fun w => ?_
    split_ifs with hw
    · rw [tsum_classCoeff_mul_weightMult S hD w d hd, hw]
    · rfl
  rw [hz]
  simp only [ht, one_mul] at hs
  refine hs.trans (hb.trans (le_of_eq ?_))
  rw [eb_rep_eq_eb_add_bt S ok a j d hd h1 h2]
  push_cast; rfl
end

end LevelClassSumInequality
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LevelClassSumInequality
variable {n : ℕ} {L : Lev n} {L' : Lv0 n} (S : PreLevelTowerStep L.toLv0 L')

theorem hc_sum (a0 b : L.B) (m : ℤ) (e : L'.B) :
    ∑' w, L.Tb a0 w * (∑' u, if L.h S.x u = m then (L.N w b u : ℝ≥0∞) * S.classMultiplicity₂ u e else 0) ≤
      ∑' v, (L.N a0 b v : ℝ≥0∞) * ∑' u, if L.h S.x u = m then L.Tb v u * S.classMultiplicity₂ u e else 0 := by
  have l : ∀ w, L.Tb a0 w * (∑' u, if L.h S.x u = m then (L.N w b u : ℝ≥0∞) * S.classMultiplicity₂ u e else 0) =
      ∑' u, if L.h S.x u = m then L.Tb a0 w * L.N w b u * S.classMultiplicity₂ u e else 0 := fun w => by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    split_ifs
    exacts [(mul_assoc _ _ _).symm, mul_zero _]
  have r : ∀ v, (L.N a0 b v : ℝ≥0∞) * (∑' u, if L.h S.x u = m then L.Tb v u * S.classMultiplicity₂ u e else 0) =
      ∑' u, if L.h S.x u = m then (L.N a0 b v : ℝ≥0∞) * L.Tb v u * S.classMultiplicity₂ u e else 0 := fun w => by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    split_ifs
    exacts [(mul_assoc _ _ _).symm, mul_zero _]
  rw [tsum_congr l, tsum_congr r, ENNReal.tsum_comm]
  conv_rhs => rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun u => ?_
  split_ifs
  · rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
    exact mul_le_mul_left (L.hc a0 b u) _
  · simp

theorem G_zero (hT0 : ∀ a w, L.h S.x a + 1 < L.h S.x w → L.Tb a w = 0) (v : L.B) (m : ℤ)
    (h : L.h S.x v + 1 < m) (e : L'.B) :
    (∑' u, if L.h S.x u = m then L.Tb v u * S.classMultiplicity₂ u e else 0) = 0 :=
  ENNReal.tsum_eq_zero.2 fun u => by
    split_ifs with hu
    · rw [hT0 v u (by omega)]; simp
    · rfl

theorem G_next (ok : S.Ok) (hT : ∀ a w, L.h S.x w = L.h S.x a + 1 → L.Tb a w = L.N S.y a w) (v : L.B) (m : ℤ)
    (hm : L.h S.x v + 1 = m) (e : L'.B) :
    (∑' u, if L.h S.x u = m then L.Tb v u * S.classMultiplicity₂ u e else 0) = S.classMultiplicity₂ v e := by
  have hc := ok.clmul S.y v
  rw [ok.classStepElementEqOne, one_mul, ok.hy] at hc
  have h := core S ok (fun u => L.h S.x u = 1 + L.h S.x v) (L.𝓑.b.repr (L.𝓑.b S.y * L.𝓑.b v)) (L.𝓑.pos _ _) e
  rw [← hc] at h
  refine Eq.trans (tsum_congr fun u => ?_) h
  have hu' : (L.h S.x u = 1 + L.h S.x v) ↔ (L.h S.x u = m) := by omega
  simp only [hu']
  split_ifs with hu
  · rw [hT v u (by omega)]; rfl
  · rfl

theorem sum_split₂ (ok : S.Ok) (hT0 : ∀ a w, L.h S.x a + 1 < L.h S.x w → L.Tb a w = 0)
    (hT : ∀ a w, L.h S.x w = L.h S.x a + 1 → L.Tb a w = L.N S.y a w) (a0 b : L.B) (m : ℤ) (e : L'.B)
    (hN : ∀ v, 0 < L.N a0 b v → L.h S.x v ≤ m) :
    ∑' v, (L.N a0 b v : ℝ≥0∞) * (∑' u, if L.h S.x u = m then L.Tb v u * S.classMultiplicity₂ u e else 0) ≤
      (∑' v, if L.h S.x v = m then
          (L.N a0 b v : ℝ≥0∞) * (∑' u, if L.h S.x u = m then L.Tb v u * S.classMultiplicity₂ u e else 0) else 0) +
        ∑' v, if L.h S.x v = m - 1 then (L.N a0 b v : ℝ≥0∞) * S.classMultiplicity₂ v e else 0 := by
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun v => ?_
  by_cases h0 : L.N a0 b v = 0
  · simp [h0]
  have hle := hN v (Nat.pos_of_ne_zero h0)
  by_cases h1 : L.h S.x v = m
  · rw [if_pos h1]; exact le_self_add
  by_cases h2 : L.h S.x v = m - 1
  · rw [if_neg h1, if_pos h2, G_next S ok hT v m (by omega) e, zero_add]
  · rw [G_zero S hT0 v m (by omega) e]; simp

theorem top_le (a0 b : L.B) (m : ℤ) (f : L'.B →₀ ℤ) (hf : ∀ c, 0 ≤ f c) (Gf : L.B → ℝ≥0∞)
    (hp : ∀ w, L.h S.x w = m → (L.N a0 b w : ℤ) = f.sum fun c mm => if S.rep c m = w then mm else 0) :
    (∑' v, if L.h S.x v = m then (L.N a0 b v : ℝ≥0∞) * Gf v else 0) ≤
      ∑ c ∈ f.support, ((f c).toNat : ℝ≥0∞) * Gf (S.rep c m) := by
  have hN : ∀ w, L.h S.x w = m →
      (L.N a0 b w : ℝ≥0∞) = ∑ c ∈ f.support, if S.rep c m = w then ((f c).toNat : ℝ≥0∞) else 0 := fun w hw => by
    have h1 : ((L.N a0 b w : ℕ) : ℤ) = ((∑ c ∈ f.support, if S.rep c m = w then (f c).toNat else 0 : ℕ) : ℤ) := by
      rw [hp w hw, Finsupp.sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs
      · exact (Int.toNat_of_nonneg (hf c)).symm
      · rfl
    have h2 : L.N a0 b w = ∑ c ∈ f.support, if S.rep c m = w then (f c).toNat else 0 := by exact_mod_cast h1
    rw [h2, Nat.cast_sum]
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
  calc (∑' v, if L.h S.x v = m then (L.N a0 b v : ℝ≥0∞) * Gf v else 0)
      ≤ ∑' v, ∑ c ∈ f.support, if S.rep c m = v then ((f c).toNat : ℝ≥0∞) * Gf v else 0 :=
        ENNReal.tsum_le_tsum fun v => by
          split_ifs with hv
          · rw [hN v hv, Finset.sum_mul]
            exact le_of_eq (Finset.sum_congr rfl fun c _ => by split_ifs <;> simp)
          · exact zero_le
    _ = ∑ c ∈ f.support, ∑' v, if S.rep c m = v then ((f c).toNat : ℝ≥0∞) * Gf v else 0 :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ = _ := Finset.sum_congr rfl fun c _ => by
        rw [tsum_eq_single (S.rep c m) (fun v hv => by simp [Ne.symm hv])]; simp

def ProductLevelPart (a : L'.B) (b : L.B) (e : L'.B) (k j : ℤ) : ℝ≥0∞ :=
  ∑' u, if L.h S.x u = j + k - 1 then (L.N (S.rep a j) b u : ℝ≥0∞) * S.classMultiplicity₂ u e else 0

theorem Ee_ne_top (ok : S.Ok) (a : L'.B) (b : L.B) (e : L'.B) (k j : ℤ) : ProductLevelPart S a b e k j ≠ ∞ := by
  have h := core S ok (fun u => L.h S.x u = j + k - 1) (L.𝓑.b.repr (L.𝓑.b (S.rep a j) * L.𝓑.b b)) (L.𝓑.pos _ _) e
  rw [show ProductLevelPart S a b e k j = _ from h]
  exact ENNReal.natCast_ne_top _

theorem step_c (ok : S.Ok) (hT0 : ∀ a w, L.h S.x a + 1 < L.h S.x w → L.Tb a w = 0)
    (hT : ∀ a w, L.h S.x w = L.h S.x a + 1 → L.Tb a w = L.N S.y a w)
    (hN0 : ∀ a c e, 0 < L.N a c e → L.h S.x e ≤ L.h S.x a + L.h S.x c)
    (a a' e : L'.B) (b : L.B) (k j : ℤ) (hbl : L.h S.x b = k) (hcl : S.cl b = L'.𝓑.b a')
    (h1 : L.h S.x (S.rep a j) = j)
    (h3 : ∀ w, L.h S.x w = j + 1 → L.N S.y (S.rep a j) w = if w = S.rep a (j + 1) then 1 else 0)
    (h4 : L.h S.x (S.rep a (j + 1)) = j + 1)
    (hp : ∀ w, L.h S.x w = j + k → (L.N (S.rep a j) b w : ℤ) =
      (L'.𝓑.b.repr (L'.𝓑.b a * L'.𝓑.b a')).sum fun c mm => if S.rep c (j + k) = w then mm else 0) :
    (∑' c, LevelClassSum S a j c * L'.N c a' e) + ProductLevelPart S a b e k (j + 1) ≤
      (∑ c ∈ (L'.𝓑.b.repr (L'.𝓑.b a * L'.𝓑.b a')).support,
        ((L'.𝓑.b.repr (L'.𝓑.b a * L'.𝓑.b a') c).toNat : ℝ≥0∞) * LevelClassSum S c (j + k) e) + ProductLevelPart S a b e k j := by
  have hF : ∀ w, L.h S.x w = j → ∑' c, (S.classMultiplicity₂ w c : ℝ≥0∞) * L'.N c a' e =
      ∑' u, if L.h S.x u = j + k then (L.N w b u : ℝ≥0∞) * S.classMultiplicity₂ u e else 0 := fun w hw => by
    rw [tsum_classCoeff_mul_structureConstant S ok]
    have hc := ok.clmul w b
    rw [hcl, hbl, hw] at hc
    rw [hc, ← core S ok (fun u => L.h S.x u = j + k) (L.𝓑.b.repr (L.𝓑.b w * L.𝓑.b b)) (L.𝓑.pos _ _) e]
    rfl
  have hz : ∑' c, LevelClassSum S a j c * L'.N c a' e = ∑' w, if L.h S.x w = j then L.Tb (S.rep a j) w *
      (∑' u, if L.h S.x u = j + k then (L.N w b u : ℝ≥0∞) * S.classMultiplicity₂ u e else 0) else 0 := by
    rw [tsum_Xx_mul]
    refine tsum_congr fun w => ?_
    split_ifs with hw
    · rw [hF w hw]
    · rfl
  have ht : L.Tb (S.rep a j) (S.rep a (j + 1)) = 1 := by
    rw [hT _ _ (by rw [h4, h1]), h3 _ h4]; simp
  have hs := tsum_split (fun w => L.Tb (S.rep a j) w *
      (∑' u, if L.h S.x u = j + k then (L.N w b u : ℝ≥0∞) * S.classMultiplicity₂ u e else 0)) (fun w => L.h S.x w = j)
    (S.rep a (j + 1)) (by simp [h4])
  simp only [ht, one_mul] at hs
  have hE1 : ProductLevelPart S a b e k (j + 1) =
      ∑' u, if L.h S.x u = j + k then (L.N (S.rep a (j + 1)) b u : ℝ≥0∞) * S.classMultiplicity₂ u e else 0 := by
    have e1 : j + 1 + k - 1 = j + k := by ring
    simp only [ProductLevelPart, e1]
  rw [hz, hE1]
  refine hs.trans ((hc_sum S (S.rep a j) b (j + k) e).trans ((sum_split₂ S ok hT0 hT (S.rep a j) b (j + k) e
    (fun v hv => by have := hN0 _ _ _ hv; rwa [h1, hbl] at this)).trans ?_))
  exact add_le_add (top_le S (S.rep a j) b (j + k) _ (fun c => L'.𝓑.pos a a' c) _ hp) le_rfl

end LevelClassSumInequality
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LevelClassSumInequality
variable {n : ℕ} {L : Lev n} {L' : Lv0 n} (S : PreLevelTowerStep L.toLv0 L')

theorem X_shift (Λ : Lim) (hD : ∀ a d, d S.x = 0 → (L.bt a (d + L.h S.x a • er S.x) : ℤ) =
      ∑ c ∈ (L'.𝓑.b.repr (S.cl a)).support, (S.classMultiplicity₂ a c : ℤ) * L'.bt c d) (ok : S.Ok)
    (hT : ∀ a w, L.h S.x w = L.h S.x a + 1 → L.Tb a w = L.N S.y a w) (c e : L'.B) (k : ℕ) :
    Λ.L (fun j => LevelClassSum S c (j + k) e) = Λ.L (fun j => LevelClassSum S c j e) := by
  obtain ⟨d, hne⟩ := exists_coeff_ne (L'.βn e).2
  have hd1 : 1 ≤ L'.bt e d := by
    have := (L'.βn e).1 d
    simp only [Lv0.bt]; omega
  have hd : d S.x = 0 := L'.βI e d hne S.x (by rw [ok.I']; simp)
  refine shift_iter Λ (fun j => LevelClassSum S c j e) (L'.eb c d : ℝ≥0∞)
    (fun j => (L.bt (S.rep c j) (d + (j - 1) • er S.x) : ℝ≥0∞)) (ENNReal.natCast_ne_top _)
    (Eventually.of_forall fun j => ENNReal.natCast_ne_top _) ?_ k
  have ht : Tendsto (fun j : ℤ => j + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [ok.repl c, ht.eventually (ok.repl c)] with j h123 h4
  obtain ⟨h1, h2, h3⟩ := h123
  have hb := step_b S hD ok hT c j d hd h1 h2 h3 h4.1
  have hle : LevelClassSum S c j e ≤ ∑' c', LevelClassSum S c j c' * L'.bt c' d :=
    calc LevelClassSum S c j e ≤ LevelClassSum S c j e * L'.bt e d := le_mul_of_one_le_right zero_le (by exact_mod_cast hd1)
      _ ≤ _ := ENNReal.le_tsum (f := fun c' => LevelClassSum S c j c' * (L'.bt c' d : ℝ≥0∞)) e
  have e1 : d + (j + 1 - 1) • er S.x = d + j • er S.x := by simp
  simp only [e1]
  exact (add_le_add hle le_rfl).trans hb

end LevelClassSumInequality

open LevelClassSumInequality in
theorem l2c : L2c := by
  intro n Λ L L' S B0 B1 D ok Tb' a a' e
  have hyx : L.bt S.y (er S.x) ≠ 0 := by
    have h1 := ok.yx
    have h2 := (L.βn S.y).1 (er S.x)
    simp only [Lv0.bt]; omega
  obtain ⟨-, -, -, hT0, hT, -⟩ := B1 n L S.x S.y ok.xI ok.one_le_T_unit hyx
  have hD := (D n L.toLv0 L' S ok).2.2.2.2.2.1
  have hN0 := (B0 n L.toLv0 S.x).1
  obtain ⟨k0, ⟨hk1, hk2, -⟩, hk⟩ := ((ok.repl a').and (eventually_ge_atTop 0)).exists
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have ht : Tendsto (fun j : ℤ => j + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have htele := Λ.telescopingLe (fun j => ∑' c, LevelClassSum S a j c * L'.N c a' e)
    (fun j => ∑ c ∈ (L'.𝓑.b.repr (L'.𝓑.b a * L'.𝓑.b a')).support,
      ((L'.𝓑.b.repr (L'.𝓑.b a * L'.𝓑.b a') c).toNat : ℝ≥0∞) * LevelClassSum S c (j + k) e)
    (ProductLevelPart S a (S.rep a' k) e k) (Eventually.of_forall fun j => Ee_ne_top S ok _ _ _ _ _) (by
      filter_upwards [ok.repl a, ht.eventually (ok.repl a), ok.prod a (S.rep a' k)] with j h123 h4 hp
      obtain ⟨h1, -, h3⟩ := h123
      rw [hk1, hk2] at hp
      exact step_c S ok hT0 hT hN0 a a' e _ _ j hk1 hk2 h1 h3 h4.1 hp)
  calc ∑' c, Tb' a c * L'.N c a' e
      ≤ Λ.L (fun j => ∑' c, LevelClassSum S a j c * L'.N c a' e) :=
        lim_tsum_le Λ (fun c => (L'.N c a' e : ℝ≥0∞)) (fun _ => ENNReal.natCast_ne_top _) (fun c j => LevelClassSum S a j c)
    _ ≤ _ := htele
    _ = ∑ c ∈ (L'.𝓑.b.repr (L'.𝓑.b a * L'.𝓑.b a')).support, ((L'.𝓑.b.repr (L'.𝓑.b a * L'.𝓑.b a') c).toNat : ℝ≥0∞) *
          Λ.L (fun j => LevelClassSum S c (j + k) e) :=
        lim_sum Λ _ (fun c => ((L'.𝓑.b.repr (L'.𝓑.b a * L'.𝓑.b a') c).toNat : ℝ≥0∞))
          (fun _ => ENNReal.natCast_ne_top _) (fun c j => LevelClassSum S c (j + k) e)
    _ = ∑ c ∈ (L'.𝓑.b.repr (L'.𝓑.b a * L'.𝓑.b a')).support, (L'.N a a' c : ℝ≥0∞) * Tb' c e :=
        Finset.sum_congr rfl fun c _ => by rw [X_shift S Λ hD ok hT c e k]; rfl
    _ ≤ _ := ENNReal.sum_le_tsum _

end SchurFunctorLifts.LL
end
end
section
namespace SchurFunctorLifts.LL
theorem stepLemmas_holds : StepLemmas := ⟨level_height_basic_facts, bas1 level_height_basic_facts, covO, der level_height_basic_facts, star, l3, stepL4, stepGood, pull⟩
theorem lat' : Lat := lat dpL
theorem yLat' : GrownLatticeAdjacent := yLat dpL lat'
theorem l6' : L6 := l6 dpL lat' (l6a dpL lat' yLat') yLat'
theorem ind' : Ind := ind (indStep dpL lat') (edge0 dpL lat') (edge_at_intermediate_level dpL lat') l6' dpL
end SchurFunctorLifts.LL
theorem SchurFunctorLifts.lt : SchurFunctorLifts.LatticeTheorem :=
  SchurFunctorLifts.LL.ltOf SchurFunctorLifts.LL.stepLemmas_holds SchurFunctorLifts.LL.dpL SchurFunctorLifts.LL.xI SchurFunctorLifts.LL.lat' SchurFunctorLifts.LL.yLat' SchurFunctorLifts.LL.limEx
    (SchurFunctorLifts.LL.stepEx SchurFunctorLifts.LL.level_height_basic_facts (SchurFunctorLifts.LL.gr SchurFunctorLifts.LL.level_height_basic_facts) SchurFunctorLifts.LL.chn) SchurFunctorLifts.LL.nextLevelIdentity_holds SchurFunctorLifts.LL.l2c
    (SchurFunctorLifts.LL.baseLevelAdjacencyFormula_of_towerVariableSets SchurFunctorLifts.LL.dpL SchurFunctorLifts.LL.lat' SchurFunctorLifts.LL.xI) SchurFunctorLifts.LL.ind'
end
