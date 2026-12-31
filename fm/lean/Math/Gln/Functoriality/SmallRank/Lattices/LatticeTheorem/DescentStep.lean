import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeDescentStep
variable {n : ℕ}

theorem X_le {L L' : Lev n} (S : PreLevelTowerStep L.toLv0 L'.toLv0)
    (hd : ∀ a c d, d S.x = 0 → S.classMultiplicity₂ a c * L'.bt c d ≤ L.bt a (d + L.h S.x a • er S.x))
    (a' : L'.B) (j : ℤ) (c : L'.B) (V : W n) (hV : V S.x = 0) (hc : 1 ≤ L'.bt c V) :
    S.X a' j c ≤ L.eb (S.rep a' j) (V + j • er S.x) := by
  refine le_trans ?_ (L.hb (S.rep a' j) _)
  unfold PreLevelTowerStep.X
  refine ENNReal.tsum_le_tsum fun w => ?_
  split_ifs with hw
  · have h1 := hd w c V hV
    rw [hw] at h1
    have h2 : S.classMultiplicity₂ w c ≤ L.bt w (V + j • er S.x) :=
      le_trans (Nat.le_mul_of_pos_right _ hc) h1
    gcongr
  · exact zero_le

theorem down {Λ : Lim} {L L' : Lev n} {S : PreLevelTowerStep L.toLv0 L'.toLv0} (hy : Hyp Λ L L' S) (hs : Star) (h3 : L3)
    (hg : StepGood) (hp : Pull) (a' : L'.B) (ga : L'.Gd a') (Lm : L'.B → Prop) (G : Prop) (c : L'.B)
    (hc : 0 < L'.Tb a' c) (hLc : Lm c) (hpb : ∀ c, 0 < L'.T a' c → Lm c → G) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hb : ∀ᶠ j in atTop, S.X a' j c ≤ C) (P : ℤ → Prop) (hP : ∀ᶠ j in atTop, P j) :
    ∃ j, P j ∧ L.Gd (S.rep a' j) ∧ (∃ w, 0 < L.Tb (S.rep a' j) w ∧ L.h S.x w = j ∧ ∃ c, 0 < S.classMultiplicity₂ w c ∧ Lm c) ∧
      ∀ w, 0 < L.T (S.rep a' j) w → L.h S.x w = j → (∃ c, 0 < S.classMultiplicity₂ w c ∧ Lm c) → G := by
  have h1 := hg n Λ L L' S hy hs h3 a' ga
  have h2 : ∀ᶠ j in Λ.D, P j := Λ.Dle hP
  obtain ⟨j, ⟨⟨hG, hE⟩, hPj⟩, w, hw, hT, hcl⟩ := hp n Λ L L' S hy a' c C hC hc hb _ (h1.and h2)
  refine ⟨j, hPj, hG, ⟨w, hT, hw, c, hcl, hLc⟩, fun w' hT' hw' ⟨c', hc', hL'⟩ => ?_⟩
  obtain ⟨c'', hcl', hTe⟩ := hE w' hw' hT'
  have hcc : c' = c'' := by
    by_contra hne
    unfold PreLevelTowerStep.classMultiplicity₂ at hc'
    rw [hcl', Module.Basis.repr_self, Finsupp.single_apply, if_neg (fun h => hne h.symm)] at hc'
    simp at hc'
  subst hcc
  exact hpb c' (by rw [hTe]; exact hT') hL'

namespace T
variable (t : LevelTower₂ n)

theorem latticePoint_congr_of_le (c : ∀ l, (t.L l).B) (k : ℕ) : ∀ (l : ℕ) (M M' : ℕ → ℤ), (∀ q, l ≤ q → M q = M' q) →
    t.sg c k l M = t.sg c k l M' := by
  induction k with
  | zero => intro l M M' _; rfl
  | succ k ih =>
    intro l M M' h
    show (t.S l).rep (t.sg c k (l + 1) M) (M l) = (t.S l).rep (t.sg c k (l + 1) M') (M' l)
    rw [ih (l + 1) M M' (fun q hq => h q (by omega)), h l le_rfl]

theorem s_congr (k l : ℕ) (M M' : ℕ → ℤ) (h : ∀ q, l ≤ q → M q = M' q) : t.s k l M = t.s k l M' :=
  latticePoint_congr_of_le t _ k l M M' h

theorem s_rep {m l : ℕ} (hl : l < m) (M : ℕ → ℤ) :
    t.s (m - l) l M = (t.S l).rep (t.s (m - (l + 1)) (l + 1) M) (M l) := by
  have hm : m - l = (m - (l + 1)) + 1 := by omega
  rw [hm]; rfl

theorem wt_congr (k l : ℕ) (M M' : ℕ → ℤ) (h : ∀ q, l ≤ q → M q = M' q) : t.wt k l M = t.wt k l M' := by
  unfold LevelTower₂.wt
  exact Finset.sum_congr rfl fun q hq => by rw [h q (Finset.mem_Ico.1 hq).1]

theorem wt_succ (k l : ℕ) (M : ℕ → ℤ) : t.wt (k + 1) l M = M l • er (t.x l) + t.wt k (l + 1) M := by
  unfold LevelTower₂.wt
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : l < l + (k + 1))]
  have : l + (k + 1) = l + 1 + k := by omega
  rw [this]

theorem wt_add_kroneckerDelta (k l : ℕ) (M : ℕ → ℤ) : t.wt (k + 1) l (M + dl l) = t.wt (k + 1) l M + er (t.x l) := by
  rw [wt_succ, wt_succ, wt_congr t k (l + 1) (M + dl l) M (fun q hq => by
    have : q ≠ l := by omega
    simp [dl, this])]
  have : (M + dl l) l = M l + 1 := by simp [dl]
  rw [this, add_smul, one_smul]
  abel

theorem I_sub {m : ℕ} (hU : t.Up m) (l d : ℕ) (h : l + d ≤ m) : (t.L (l + d)).I ⊆ (t.L l).I := by
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih =>
    have h1 := (hU (l + d) (by omega)).1.I'
    have h2 : (t.L (l + (d + 1))).I = (t.L (l + d + 1)).I := rfl
    rw [h2]
    exact ((by rw [h1]; exact Finset.erase_subset _ _ : (t.L (l + d + 1)).I ⊆ (t.L (l + d)).I)).trans (ih (by omega))

theorem x_ne {m : ℕ} (hU : t.Up m) {l q : ℕ} (hl : l < q) (hq : q < m) : t.x q ≠ t.x l := by
  intro h
  have h1 : t.x q ∈ (t.L q).I := (hU q hq).1.xI
  obtain ⟨d, rfl⟩ : ∃ d, q = l + 1 + d := ⟨q - (l + 1), by omega⟩
  have h2 := I_sub t hU (l + 1) d (by omega) h1
  rw [h, (hU l (by omega)).1.I'] at h2
  exact (Finset.notMem_erase _ _) h2

theorem wt_x {m : ℕ} (hU : t.Up m) (k l : ℕ) (hk : l + 1 + k ≤ m) (M : ℕ → ℤ) : t.wt k (l + 1) M (t.x l) = 0 := by
  unfold LevelTower₂.wt
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hq' := Finset.mem_Ico.1 hq
  have : t.x l ≠ t.x q := (x_ne t hU (by omega) (by omega)).symm
  simp [er, this]

end T
end LatticeDescentStep
end SchurFunctorLifts.LL
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeCoordinateUpdate
variable {n : ℕ}

theorem sg_update_of_lt (t : LevelTower₂ n) (c : ∀ l, (t.L l).B) (q : ℕ) (j : ℤ) :
    ∀ (k l : ℕ) (M : ℕ → ℤ), q < l → t.sg c k l (Function.update M q j) = t.sg c k l M
  | 0, _, _, _ => rfl
  | k + 1, l, M, hq => by
    show (t.S l).rep (t.sg c k (l + 1) (Function.update M q j)) (Function.update M q j l) =
      (t.S l).rep (t.sg c k (l + 1) M) (M l)
    rw [sg_update_of_lt t c q j k (l + 1) M (by omega), Function.update_of_ne (by omega)]

theorem aux (h5 : ∀ k l (p : (ℕ → ℤ) → Prop), (∀ᶠ M in D (k + 1) l, p M) ↔
      ∀ᶠ M in D k (l + 1), ∀ᶠ j in atTop, p (Function.update M l j))
    (hD : Der) (t : LevelTower₂ n) (m : ℕ) (hU : t.Up (m + 1)) :
    ∀ k l, l + k = m →
      ∀ᶠ M in D k l, 1 ≤ (t.L l).T (t.s k l M) (t.sg (fun l => (t.S l).y) k l M) := by
  intro k
  induction k with
  | zero =>
    intro l hl
    have hO : (t.S l).Ok := (hU l (by omega)).1
    exact Eventually.of_forall fun _ => hO.one_le_T_unit
  | succ k ih =>
    intro l hl
    have hO : (t.S l).Ok := (hU l (by omega)).1
    have hT := (hD n _ _ (t.S l) hO).1
    rw [h5]
    filter_upwards [ih (l + 1) (by omega)] with M hM
    filter_upwards [hT (t.s k (l + 1) M) (t.sg (fun l => (t.S l).y) k (l + 1) M)] with j hj
    have e1 : t.s (k + 1) l (Function.update M l j) = (t.S l).rep (t.s k (l + 1) M) j := by
      show (t.S l).rep (t.sg _ k (l + 1) (Function.update M l j)) (Function.update M l j l) = _
      rw [sg_update_of_lt t _ l j k (l + 1) M (by omega), Function.update_self]
      rfl
    have e2 : t.sg (fun l => (t.S l).y) (k + 1) l (Function.update M l j) =
        (t.S l).rep (t.sg (fun l => (t.S l).y) k (l + 1) M) j := by
      show (t.S l).rep (t.sg _ k (l + 1) (Function.update M l j)) (Function.update M l j l) = _
      rw [sg_update_of_lt t _ l j k (l + 1) M (by omega), Function.update_self]
    rw [e1, e2]
    exact hj ▸ hM

end LatticeCoordinateUpdate

theorem yLat (h : DpL) (_h' : Lat) : GrownLatticeAdjacent := by
  intro n t m K hU l hl
  obtain ⟨_, _, _, hD, _⟩ := K
  obtain ⟨_, _, _, _, h5, _⟩ := h
  exact LatticeCoordinateUpdate.aux h5 hD t m hU (m - l) l (by omega)

end SchurFunctorLifts.LL
end
end
section
open Filter Finset
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeRayGluing

theorem D_iff (k l : ℕ) (p : (ℕ → ℤ) → Prop) :
    (∀ᶠ M in D k l, p M) ↔ ∀ M0, ∀ᶠ M in dp k l M0, p M := by
  unfold D; exact eventually_iSup

theorem dp_zero (l : ℕ) (M : ℕ → ℤ) (p : (ℕ → ℤ) → Prop) :
    (∀ᶠ x in dp 0 l M, p x) ↔ p M := by
  simp only [dp, eventually_pure]

theorem dp_succ (k l : ℕ) (M : ℕ → ℤ) (p : (ℕ → ℤ) → Prop) :
    (∀ᶠ x in dp (k + 1) l M, p x) ↔
      ∀ᶠ M' in dp k (l + 1) M, ∀ᶠ j in (atTop : Filter ℤ), p (Function.update M' l j) := by
  simp only [dp, eventually_bind, eventually_map]

theorem D_zero (l : ℕ) (p : (ℕ → ℤ) → Prop) : (∀ᶠ M in D 0 l, p M) ↔ ∀ M, p M := by
  rw [D_iff]; simp only [dp_zero]

theorem D_succ (k l : ℕ) (p : (ℕ → ℤ) → Prop) :
    (∀ᶠ M in D (k + 1) l, p M) ↔
      ∀ᶠ M in D k (l + 1), ∀ᶠ j in (atTop : Filter ℤ), p (Function.update M l j) := by
  rw [D_iff, D_iff]; simp only [dp_succ]

theorem dp_ne (k : ℕ) : ∀ (l : ℕ) (M : ℕ → ℤ), (dp k l M).NeBot := by
  induction k with
  | zero => intro l M; simp only [dp]; exact pure_neBot
  | succ k ih =>
    intro l M
    refine ⟨fun h => ?_⟩
    have h0 : ∀ᶠ _x in dp (k + 1) l M, False := by rw [h]; exact eventually_bot
    rw [dp_succ] at h0
    haveI := ih (l + 1) M
    obtain ⟨M', h'⟩ := h0.exists
    obtain ⟨j, hj⟩ := h'.exists
    exact hj

theorem D_ne (k l : ℕ) : (D k l).NeBot :=
  (dp_ne k l 0).mono (le_iSup (fun M => dp k l M) 0)

theorem shift (k : ℕ) : ∀ (l : ℕ) (p : (ℕ → ℤ) → Prop), (∀ᶠ M in D k l, p M) →
    ∀ w : ℕ → ℤ, (∀ q, w q ≠ 0 → q ∈ Ico l (l + k)) → ∀ᶠ M in D k l, p (M + w) := by
  induction k with
  | zero =>
    intro l p h w hw
    have hw0 : w = 0 := by
      funext q
      by_contra hq
      have := hw q hq
      simp at this
    subst hw0
    simpa using h
  | succ k ih =>
    intro l p h w hw
    rw [D_succ] at h ⊢
    have hs : ∀ q, Function.update w l 0 q ≠ 0 → q ∈ Ico (l + 1) (l + 1 + k) := by
      intro q hq
      have hql : q ≠ l := by
        rintro rfl
        simp at hq
      rw [Function.update_of_ne hql] at hq
      have := hw q hq
      simp only [mem_Ico] at this ⊢
      omega
    filter_upwards [ih (l + 1) _ h (Function.update w l 0) hs] with M hM
    have ht : Tendsto (fun j : ℤ => j + w l) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    filter_upwards [ht.eventually hM] with j hj
    convert hj using 2
    funext q
    by_cases hq : q = l
    · subst hq; simp
    · simp [Function.update_of_ne hq]

theorem split (k : ℕ) : ∀ (k' l : ℕ) (p : (ℕ → ℤ) → Prop),
    (∀ᶠ M in D (k + k') l, p M) ↔ ∀ᶠ M in D k' (l + k), ∀ᶠ M' in dp k l M, p M' := by
  induction k with
  | zero => intro k' l p; simp only [Nat.zero_add, Nat.add_zero, dp_zero]
  | succ k ih =>
    intro k' l p
    have e1 : k + 1 + k' = (k + k') + 1 := by omega
    have e2 : l + (k + 1) = l + 1 + k := by omega
    rw [e1, e2, D_succ]
    exact (ih k' (l + 1) _).trans (by simp only [dp_succ])

theorem fix (k : ℕ) : ∀ (l : ℕ) (M : ℕ → ℤ),
    ∀ᶠ M' in dp k l M, ∀ q, q ∉ Ico l (l + k) → M' q = M q := by
  induction k with
  | zero => intro l M; rw [dp_zero]; intro _ _; rfl
  | succ k ih =>
    intro l M
    rw [dp_succ]
    filter_upwards [ih (l + 1) M] with M' h
    refine Eventually.of_forall fun j q hq => ?_
    have hql : q ≠ l := by
      rintro rfl
      simp at hq
    rw [Function.update_of_ne hql]
    apply h
    simp only [mem_Ico] at hq ⊢
    omega

theorem ray (k l : ℕ) (p : (ℕ → ℤ) → Prop) (h : ∀ᶠ M in D (k + 1) l, p M) :
    ∀ᶠ M in D (k + 1) l, ∀ i : ℕ, p (M + (i : ℤ) • dl l) := by
  rw [D_succ] at h ⊢
  filter_upwards [h] with M hM
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hM
  filter_upwards [eventually_ge_atTop J] with j hj i
  have h1 := hJ (j + i) (by omega)
  convert h1 using 2
  funext q
  by_cases hq : q = l
  · subst hq; simp [dl]
  · simp [dl, Function.update_of_ne hq, Pi.single_apply, hq]

theorem glue (k : ℕ) : ∀ (l : ℕ) (p : (ℕ → ℤ) → Prop), (∀ᶠ M in D k l, p M) → ∀ a : ℕ → ℤ,
    ∀ᶠ M in D k l, ∀ M', (∀ q ∈ Ico l (l + k), M' q = M q) →
      (∀ q, q ∉ Ico l (l + k) → M' q = a q) → p M' := by
  induction k with
  | zero =>
    intro l p h a
    rw [D_zero] at h ⊢
    intro M M' _ _
    exact h M'
  | succ k ih =>
    intro l p h a
    rw [D_succ] at h ⊢
    filter_upwards [ih (l + 1) _ h a] with M hM
    have hM1 := hM (fun q => if q ∈ Ico (l + 1) (l + 1 + k) then M q else a q)
      (fun q hq => if_pos hq) (fun q hq => if_neg hq)
    filter_upwards [hM1] with j hj M' h1 h2
    convert hj using 1
    funext q
    by_cases hq : q = l
    · subst hq
      rw [Function.update_self, h1 q (by simp [mem_Ico]), Function.update_self]
    · rw [Function.update_of_ne hq]
      by_cases hq2 : q ∈ Ico (l + 1) (l + 1 + k)
      · rw [if_pos hq2]
        have h3 := h1 q (by simp only [mem_Ico] at hq2 ⊢; omega)
        rwa [Function.update_of_ne hq] at h3
      · rw [if_neg hq2]
        refine h2 q ?_
        simp only [mem_Ico] at hq2 ⊢
        omega

end LatticeRayGluing
end SchurFunctorLifts.LL
end
end
section
open Filter Finset
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.LL

theorem dpL : DpL := by
  refine ⟨LatticeRayGluing.D_ne, ?_, fun k l p h w hw => LatticeRayGluing.shift k l p h w hw,
    fun k k' l p => LatticeRayGluing.split k k' l p, fun k l p => LatticeRayGluing.D_succ k l p,
    fun k l M _ _ => LatticeRayGluing.fix k l M, fun k l p h a => LatticeRayGluing.glue k l p h a,
    fun k l p h => LatticeRayGluing.ray k l p h⟩
  intro k l p h r hr
  refine LatticeRayGluing.shift k l p h (dl r) fun q hq => ?_
  by_cases hqr : q = r
  · subst hqr; exact hr
  · simp [dl, Pi.single_apply, hqr] at hq

end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeFinalPoint
variable {n : ℕ}

theorem weightMult_ne_zero_of_coeff_ne_zero (L : Lv0 n) (a : L.B) (d : W n) (h : (L.β (L.𝓑.b a)).coeff d ≠ 0) : L.bt a d ≠ 0 := by
  have h0 : 0 ≤ (L.β (L.𝓑.b a)).coeff d := (L.βn a).1 d
  unfold Lv0.bt
  omega

theorem coeff_ne_zero_of_one_le_weightMult (L : Lv0 n) (a : L.B) (d : W n) (h : 1 ≤ L.bt a d) : (L.β (L.𝓑.b a)).coeff d ≠ 0 := by
  unfold Lv0.bt at h
  omega

theorem iter (u f : ℤ → ℝ) (j0 : ℤ)
    (h : ∀ j, j0 ≤ j → ∃ (k : ℤ) (δ : ℝ), 0 ≤ δ ∧ δ ≤ f j - f (j + 1) ∧ u (j + 1) - u j = k + δ)
    (j : ℤ) (hj : j0 ≤ j) (m : ℕ) :
    ∃ (k : ℤ) (δ : ℝ), 0 ≤ δ ∧ δ ≤ f j - f (j + m) ∧ u (j + m) - u j = k + δ := by
  induction m with
  | zero => exact ⟨0, 0, le_rfl, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨k, δ, h1, h2, h3⟩ := ih
    obtain ⟨k', δ', h1', h2', h3'⟩ := h (j + m) (by omega)
    have e : j + ((m + 1 : ℕ) : ℤ) = j + m + 1 := by push_cast; ring
    rw [e]
    refine ⟨k + k', δ + δ', by linarith, by linarith, ?_⟩
    push_cast
    linarith

theorem no_drop (t a b : ℝ) (k : ℤ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1 / 3) (hk : b - a = k + δ)
    (hb : t ≤ b) (hab : b < a) (ha : a < t + 1 / 3) : False := by
  have h2 : (k : ℝ) < 0 := by linarith
  have h3 : k < 0 := by exact_mod_cast h2
  have h4 : k ≤ -1 := by omega
  have h5 : (k : ℝ) ≤ -1 := by exact_mod_cast h4
  linarith

theorem third_real : (1 / 3 : ℝ≥0∞).toReal = 1 / 3 := by
  simp

theorem third_ne : (1 / 3 : ℝ≥0∞) ≠ ∞ := by
  simp

theorem lt_third {x : ℝ≥0∞} (h : x < 1 / 3) : x.toReal < 1 / 3 := by
  have h1 := (ENNReal.toReal_lt_toReal (ne_top_of_lt h) third_ne).2 h
  rwa [third_real] at h1

theorem lt_add_third {x t : ℝ≥0∞} (ht : t ≠ ∞) (h : x < t + 1 / 3) : x.toReal < t.toReal + 1 / 3 := by
  have h1 := (ENNReal.toReal_lt_toReal (ne_top_of_lt h) (ENNReal.add_ne_top.2 ⟨ht, third_ne⟩)).2 h
  rwa [ENNReal.toReal_add ht third_ne, third_real] at h1

variable {Λ : Lim} {L L' : Lev n} {S : PreLevelTowerStep L.toLv0 L'.toLv0}

theorem fin_adj (h0 : LevelHeightBasicFacts) (a : L'.B) (x : Fin n) : {c | L'.T a c ≠ 0}.Finite := by
  refine (h0 n L'.toLv0 x).2.2.2.1 a fun d => ?_
  have h1 : L'.mT a d ≤ L'.eb a d := by
    refine le_trans ?_ (L'.hb a d)
    refine ENNReal.tsum_le_tsum fun c => ?_
    gcongr
    exact L'.ha a c
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) h1

theorem classCoeff_eq_one_of_cl_eq {w : L.B} {c : L'.B} (h : S.cl w = L'.𝓑.b c) : S.classMultiplicity₂ w c = 1 := by
  simp [PreLevelTowerStep.classMultiplicity₂, h]

theorem X_ge (a' c : L'.B) (j : ℤ) (w : L.B) (hw : L.h S.x w = j) :
    L.Tb (S.rep a' j) w * S.classMultiplicity₂ w c ≤ S.X a' j c := by
  let f : L.B → ℝ≥0∞ := fun v => if L.h S.x v = j then L.Tb (S.rep a' j) v * S.classMultiplicity₂ v c else 0
  have h := ENNReal.le_tsum (f := f) w
  have e : f w = L.Tb (S.rep a' j) w * S.classMultiplicity₂ w c := if_pos hw
  rw [e] at h
  exact h

theorem add_two_terms_le_X (a' c : L'.B) (j : ℤ) (w v : L.B) (hw : L.h S.x w = j) (hv : L.h S.x v = j) (hne : w ≠ v) :
    L.Tb (S.rep a' j) w * S.classMultiplicity₂ w c + L.Tb (S.rep a' j) v * S.classMultiplicity₂ v c ≤ S.X a' j c := by
  let f : L.B → ℝ≥0∞ := fun v => if L.h S.x v = j then L.Tb (S.rep a' j) v * S.classMultiplicity₂ v c else 0
  have h := ENNReal.sum_le_tsum (f := f) ({w, v} : Finset L.B)
  rw [Finset.sum_pair hne] at h
  have e : f w = L.Tb (S.rep a' j) w * S.classMultiplicity₂ w c := if_pos hw
  have e' : f v = L.Tb (S.rep a' j) v * S.classMultiplicity₂ v c := if_pos hv
  rw [e, e'] at h
  exact h

theorem X_fin (hH : Hyp Λ L L' S) (hs : Star) (a' : L'.B) :
    ∀ᶠ j in atTop, ∀ c d, d S.x = 0 → 1 ≤ L'.bt c d → S.X a' j c ≠ ∞ := by
  filter_upwards [hs n Λ L L' S hH a'] with j hj c d hd hb
  have h1 := hj d hd
  have hr : (L'.eb a' d : ℝ≥0∞) + (L.bt (S.rep a' j) (d + (j - 1) • er S.x) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.natCast_ne_top _⟩
  rw [← h1] at hr
  have h2 : (∑' c, S.X a' j c * L'.bt c d) ≠ ∞ :=
    ne_top_of_le_ne_top hr (le_trans le_self_add le_self_add)
  have h3 : S.X a' j c * L'.bt c d ≤ ∑' c, S.X a' j c * L'.bt c d :=
    ENNReal.le_tsum (f := fun c => S.X a' j c * (L'.bt c d : ℝ≥0∞)) c
  have h4 : S.X a' j c ≤ S.X a' j c * L'.bt c d :=
    le_mul_of_one_le_right' (by exact_mod_cast hb)
  exact ne_top_of_le_ne_top h2 (h4.trans h3)

theorem df_small (hH : Hyp Λ L L' S) (hs : Star) (hl : L3) (a' : L'.B) (d : W n) (hd : d S.x = 0)
    (h3 : L'.df a' d < 1 / 3) : ∀ᶠ j in atTop, L.df (S.rep a' j) (d + j • er S.x) < 1 / 3 := by
  obtain ⟨q, hq1, hq2⟩ := exists_between h3
  have h := (hl n Λ L L' S hH hs a').2 d hd (q - L'.df a' d) (tsub_pos_of_lt hq1)
  filter_upwards [h] with j hj
  rw [add_tsub_cancel_of_le hq1.le] at hj
  exact lt_of_le_of_lt hj hq2

theorem d_zero (hok : S.Ok) {c : L'.B} {d : W n} (hb : 1 ≤ L'.bt c d) : d S.x = 0 := by
  refine L'.βI c d (coeff_ne_zero_of_one_le_weightMult L'.toLv0 c d hb) S.x ?_
  rw [hok.I']
  simp

theorem X_low (hD : Der) (hok : S.Ok) (a' c : L'.B) :
    ∀ᶠ j in atTop, (L'.T a' c : ℝ≥0∞) ≤ S.X a' j c := by
  filter_upwards [(hD n L.toLv0 L'.toLv0 S hok).1 a' c, hok.repl c] with j h1 h2
  have h3 := X_ge (S := S) a' c j (S.rep c j) h2.1
  rw [classCoeff_eq_one_of_cl_eq h2.2.1, Nat.cast_one, mul_one] at h3
  rw [h1]
  exact (L.ha _ _).trans h3

end LatticeFinalPoint
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeFinalPoint
variable {n : ℕ} {Λ : Lim} {L L' : Lev n} {S : PreLevelTowerStep L.toLv0 L'.toLv0}

theorem X_exact (hH : Hyp Λ L L' S) (hs : Star) (hl : L3) (a' : L'.B) (hG : L'.Gd a') (c : L'.B)
    (hc : 0 < L'.T a' c) : ∀ᶠ j in Λ.D, S.X a' j c = L'.T a' c := by
  have := Λ.Dne
  obtain ⟨_, _, hD, hok, hAv⟩ := id hH
  obtain ⟨d, hb, h3⟩ := hG.2 c hc
  have hd := d_zero hok hb
  have hLim : Λ.L (fun j => S.X a' j c) = (L'.T a' c : ℝ≥0∞) := by
    rw [← hAv a' c]
    exact hG.1 c hc
  have hlow := X_low hD hok a' c
  have ht : (L'.T a' c : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hmain := ((hl n Λ L L' S hH hs a').1.and (df_small hH hs hl a' d hd h3)).and
    ((X_fin hH hs a').and hlow)
  obtain ⟨j0, hj0⟩ := eventually_atTop.1 hmain
  have hit := iter (fun j => (S.X a' j c).toReal)
    (fun j => (L.df (S.rep a' j) (d + j • er S.x)).toReal) j0
    (fun j hj => ((hj0 j hj).1.1 d hd).2 c hb)
  have hlt := Λ.lim2 (fun j => S.X a' j c) _ ht hlow hLim (1 / 3) (by simp)
  have hge : ∀ᶠ j in Λ.D, j0 ≤ j := Λ.Dle (eventually_ge_atTop j0)
  filter_upwards [hlt, hge] with j1 ha hj1
  have ha' : S.X a' j1 c < (L'.T a' c : ℝ≥0∞) + 1 / 3 := ha
  by_contra hne
  have hgt : (L'.T a' c : ℝ≥0∞) < S.X a' j1 c := lt_of_le_of_ne (hj0 j1 hj1).2.2 (Ne.symm hne)
  have hε := Λ.lim2 (fun j => S.X a' j c) _ ht hlow hLim (S.X a' j1 c - L'.T a' c) (tsub_pos_of_lt hgt)
  rw [add_tsub_cancel_of_le hgt.le] at hε
  have hge1 : ∀ᶠ j in Λ.D, j1 ≤ j := Λ.Dle (eventually_ge_atTop j1)
  obtain ⟨j2, hb2, hj2⟩ := (hε.and hge1).exists
  have hb2' : S.X a' j2 c < S.X a' j1 c := hb2
  have hj02 : j0 ≤ j2 := hj1.trans hj2
  obtain ⟨k, δ, e0, e1, e2⟩ := hit j1 hj1 (j2 - j1).toNat
  have hm : j1 + (((j2 - j1).toNat : ℕ) : ℤ) = j2 := by omega
  rw [hm] at e1 e2
  have f1 := lt_third (hj0 j1 hj1).1.2
  have f2 : 0 ≤ (L.df (S.rep a' j2) (d + j2 • er S.x)).toReal := ENNReal.toReal_nonneg
  have hf1 := (hj0 j1 hj1).2.1 c d hd hb
  have hf2 := (hj0 j2 hj02).2.1 c d hd hb
  refine no_drop (L'.T a' c : ℝ≥0∞).toReal _ _ k δ e0 ?_ e2 ?_ ?_ (lt_add_third ht ha')
  · linarith
  · exact ENNReal.toReal_mono hf2 (hj0 j2 hj02).2.2
  · exact (ENNReal.toReal_lt_toReal hf2 hf1).2 hb2'

def DescentStepCondition (S : PreLevelTowerStep L.toLv0 L'.toLv0) (a' c : L'.B) (j : ℤ) : Prop :=
  S.X a' j c = L'.T a' c ∧ L'.T a' c = L.T (S.rep a' j) (S.rep c j) ∧ L.h S.x (S.rep c j) = j ∧
    S.cl (S.rep c j) = L'.𝓑.b c ∧ ∃ d, 1 ≤ L.bt (S.rep c j) d ∧ L.df (S.rep a' j) d < 1 / 3

theorem adj_ev (hH : Hyp Λ L L' S) (hs : Star) (hl : L3) (a' : L'.B) (hG : L'.Gd a') (c : L'.B)
    (hc : 0 < L'.T a' c) : ∀ᶠ j in Λ.D, DescentStepCondition S a' c j := by
  obtain ⟨_, _, hD, hok, _⟩ := id hH
  obtain ⟨d, hb, h3⟩ := hG.2 c hc
  have hd := d_zero hok hb
  have hA : ∀ᶠ j in atTop, L'.T a' c = L.T (S.rep a' j) (S.rep c j) ∧
      (L.h S.x (S.rep c j) = j ∧ S.cl (S.rep c j) = L'.𝓑.b c ∧
        ∀ w, L.h S.x w = j + 1 → L.N S.y (S.rep c j) w = if w = S.rep c (j + 1) then 1 else 0) ∧
      L.df (S.rep a' j) (d + j • er S.x) < 1 / 3 :=
    ((hD n L.toLv0 L'.toLv0 S hok).1 a' c).and ((hok.repl c).and (df_small hH hs hl a' d hd h3))
  have hA' : ∀ᶠ j in Λ.D, _ := Λ.Dle hA
  filter_upwards [X_exact hH hs hl a' hG c hc, hA'] with j hX hj
  obtain ⟨h1, ⟨h2, h4, _⟩, h5⟩ := hj
  refine ⟨hX, h1, h2, h4, d + j • er S.x, ?_, h5⟩
  have h6 := (hD n L.toLv0 L'.toLv0 S hok).2.2.2.2.1 (S.rep c j) c d hd
  rw [classCoeff_eq_one_of_cl_eq h4, one_mul, h2] at h6
  exact hb.trans h6

theorem key_pt (hD : Der) (hok : S.Ok) (a' : L'.B) (j : ℤ)
    (hha : L.h S.x (S.rep a' j) = j) (hcl : S.cl (S.rep a' j) = L'.𝓑.b a')
    (hP : ∀ c, 0 < L'.T a' c → DescentStepCondition S a' c j) (w : L.B) (hw : L.h S.x w = j)
    (hT : 0 < L.T (S.rep a' j) w) : ∃ c, 0 < L'.T a' c ∧ w = S.rep c j ∧
      L.Tb (S.rep a' j) w = L.T (S.rep a' j) w ∧ S.cl w = L'.𝓑.b c ∧ L'.T a' c = L.T (S.rep a' j) w := by
  have hsum := (hD n L.toLv0 L'.toLv0 S hok).2.1 (S.rep a' j) w hT (hw.trans hha.symm) a'
  rw [classCoeff_eq_one_of_cl_eq hcl, mul_one] at hsum
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt (lt_of_lt_of_le hT hsum))
  have hc1 : 0 < S.classMultiplicity₂ w c := Nat.pos_of_ne_zero (left_ne_zero_of_mul hc)
  have hc2 : 0 < L'.T a' c := Nat.pos_of_ne_zero (right_ne_zero_of_mul hc)
  obtain ⟨hX, hTT, hhc, hcl', -⟩ := hP c hc2
  have hlo : (L'.T a' c : ℝ≥0∞) ≤ L.Tb (S.rep a' j) (S.rep c j) := by
    rw [hTT]
    exact L.ha _ _
  have hle : L.Tb (S.rep a' j) (S.rep c j) ≤ S.X a' j c := by
    have h := X_ge (S := S) a' c j (S.rep c j) hhc
    rwa [classCoeff_eq_one_of_cl_eq hcl', Nat.cast_one, mul_one] at h
  have hweq : w = S.rep c j := by
    by_contra hne
    have h2 := add_two_terms_le_X (S := S) a' c j (S.rep c j) w hhc hw (Ne.symm hne)
    rw [classCoeff_eq_one_of_cl_eq hcl', Nat.cast_one, mul_one, hX] at h2
    have h3 : (1 : ℝ≥0∞) ≤ L.Tb (S.rep a' j) w * S.classMultiplicity₂ w c := by
      have h5 : (1 : ℝ≥0∞) ≤ (L.T (S.rep a' j) w : ℝ≥0∞) := by exact_mod_cast hT
      have h6 : (1 : ℝ≥0∞) ≤ (S.classMultiplicity₂ w c : ℝ≥0∞) := by exact_mod_cast hc1
      calc (1 : ℝ≥0∞) = 1 * 1 := by simp
        _ ≤ L.Tb (S.rep a' j) w * S.classMultiplicity₂ w c := mul_le_mul' (h5.trans (L.ha _ _)) h6
    have h4 : (L'.T a' c : ℝ≥0∞) + 1 ≤ L'.T a' c := le_trans (add_le_add hlo h3) h2
    exact absurd h4 (not_le.2 (ENNReal.lt_add_right (ENNReal.natCast_ne_top _) one_ne_zero))
  subst hweq
  have hTb : L.Tb (S.rep a' j) (S.rep c j) = L'.T a' c := le_antisymm (hle.trans_eq hX) hlo
  exact ⟨c, hc2, rfl, by rw [hTb, hTT], hcl', hTT⟩

theorem up_pt (h0 : LevelHeightBasicFacts) (h1 : LevelSaturationBase) (hok : S.Ok) (a' : L'.B) (j : ℤ)
    (hha : L.h S.x (S.rep a' j) = j)
    (hN : ∀ w, L.h S.x w = j + 1 → L.N S.y (S.rep a' j) w = if w = S.rep a' (j + 1) then 1 else 0)
    (w : L.B) (hw : L.h S.x w ≠ j) (hT : 0 < L.T (S.rep a' j) w) :
    L.h S.x w = j + 1 ∧ L.Tb (S.rep a' j) w = L.T (S.rep a' j) w := by
  have hle := (h0 n L.toLv0 S.x).2.2.2.2.1 (S.rep a' j) w hT
  rw [hha] at hle
  obtain ⟨-, -, -, b4, b5, -⟩ := h1 n L S.x S.y hok.xI hok.one_le_T_unit (weightMult_ne_zero_of_coeff_ne_zero L.toLv0 _ _ hok.yx)
  have hTT : (1 : ℝ≥0∞) ≤ (L.T (S.rep a' j) w : ℝ≥0∞) := by exact_mod_cast hT
  have hTb := hTT.trans (L.ha (S.rep a' j) w)
  have hlev : L.h S.x w = j + 1 := by
    by_contra hne
    have h2 : L.h S.x (S.rep a' j) + 1 < L.h S.x w := by omega
    rw [b4 _ _ h2] at hTb
    simp at hTb
  refine ⟨hlev, ?_⟩
  have h3 := b5 (S.rep a' j) w (by omega)
  rw [hN w hlev] at h3
  have hL := L.ha (S.rep a' j) w
  split_ifs at h3 with h4
  · rw [h3] at hL ⊢
    have h5 : L.T (S.rep a' j) w ≤ 1 := by exact_mod_cast hL
    have h6 : L.T (S.rep a' j) w = 1 := by omega
    simp [h6]
  · rw [h3] at hTb
    simp at hTb

theorem final_pt (h0 : LevelHeightBasicFacts) (h1 : LevelSaturationBase) (hD : Der) (hok : S.Ok) (a' : L'.B) (j : ℤ)
    (hha : L.h S.x (S.rep a' j) = j) (hcl : S.cl (S.rep a' j) = L'.𝓑.b a')
    (hN : ∀ w, L.h S.x w = j + 1 → L.N S.y (S.rep a' j) w = if w = S.rep a' (j + 1) then 1 else 0)
    (hP : ∀ c, 0 < L'.T a' c → DescentStepCondition S a' c j) :
    L.Gd (S.rep a' j) ∧ ∀ w, L.h S.x w = j → 0 < L.T (S.rep a' j) w →
      ∃ c, S.cl w = L'.𝓑.b c ∧ L'.T a' c = L.T (S.rep a' j) w := by
  refine ⟨⟨fun w hT => ?_, fun w hT => ?_⟩, fun w hw hT => ?_⟩
  · by_cases hw : L.h S.x w = j
    · obtain ⟨c, -, -, h, -⟩ := key_pt hD hok a' j hha hcl hP w hw hT
      exact h
    · exact (up_pt h0 h1 hok a' j hha hN w hw hT).2
  · by_cases hw : L.h S.x w = j
    · obtain ⟨c, hc, rfl, -⟩ := key_pt hD hok a' j hha hcl hP w hw hT
      exact (hP c hc).2.2.2.2
    · have hlev := (up_pt h0 h1 hok a' j hha hN w hw hT).1
      obtain ⟨-, -, -, -, -, b6⟩ := h1 n L S.x S.y hok.xI hok.one_le_T_unit (weightMult_ne_zero_of_coeff_ne_zero L.toLv0 _ _ hok.yx)
      obtain ⟨d, hd1, hd2⟩ := ((h0 n L.toLv0 S.x).2.1 w).1
      refine ⟨d, Nat.one_le_iff_ne_zero.2 hd1, ?_⟩
      rw [b6 (S.rep a' j) d (by omega)]
      simp
  · obtain ⟨c, -, -, -, h, h'⟩ := key_pt hD hok a' j hha hcl hP w hw hT
    exact ⟨c, h, h'⟩

end LatticeFinalPoint

theorem stepGood : StepGood := by
  intro n Λ L L' S hH hs hl a' hG
  obtain ⟨h0, h1, hD, hok, _⟩ := id hH
  have hall : ∀ᶠ j in Λ.D, ∀ c ∈ {c | L'.T a' c ≠ 0}, LatticeFinalPoint.DescentStepCondition S a' c j :=
    (eventually_all_finite (LatticeFinalPoint.fin_adj h0 a' S.x)).2 fun c hc =>
      LatticeFinalPoint.adj_ev hH hs hl a' hG c (Nat.pos_of_ne_zero hc)
  have hrep : ∀ᶠ j in Λ.D, _ := Λ.Dle (hok.repl a')
  filter_upwards [hall, hrep] with j hj hr
  exact LatticeFinalPoint.final_pt h0 h1 hD hok a' j hr.1 hr.2.1 hr.2.2 fun c hc => hj c (Nat.pos_iff_ne_zero.1 hc)

end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeGoodIndex
variable {n : ℕ}

lemma anti_const (s : ℤ → ℕ) (h : ∀ᶠ j in atTop, s (j + 1) ≤ s j) :
    ∀ᶠ j in atTop, s (j + 1) = s j := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h
  have hne : {m | ∃ j, J ≤ j ∧ s j = m}.Nonempty := ⟨s J, J, le_rfl, rfl⟩
  obtain ⟨j0, hj0, he⟩ := Nat.sInf_mem hne
  have hmin : ∀ j, J ≤ j → s j0 ≤ s j := fun j hj => he ▸ Nat.sInf_le ⟨j, hj, rfl⟩
  have hanti : ∀ k : ℕ, s (j0 + k) ≤ s j0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hJ (j0 + k) (by omega)
      have e : j0 + ((k + 1 : ℕ) : ℤ) = j0 + k + 1 := by push_cast; ring
      rw [e]; omega
  refine eventually_atTop.2 ⟨j0, fun j hj => ?_⟩
  have h1 := hJ j (hj0.trans hj)
  have h2 := hmin (j + 1) (by omega)
  have h3 := hanti (j - j0).toNat
  have e : j0 + ((j - j0).toNat : ℤ) = j := by omega
  rw [e] at h3
  omega

lemma ar1 (A f : ℝ≥0∞) (E s1 s0 : ℕ) (h : A + s1 + f = E + s0) (hE : (E : ℝ≥0∞) ≤ A) : s1 ≤ s0 := by
  have h1 : (E : ℝ≥0∞) + s1 ≤ E + s0 := by
    rw [← h]
    calc (E : ℝ≥0∞) + s1 ≤ A + s1 := by gcongr
      _ ≤ _ := le_self_add
  have h2 := (ENNReal.add_le_add_iff_left (ENNReal.natCast_ne_top E)).1 h1
  exact_mod_cast h2

lemma ar2 (A f : ℝ≥0∞) (E s : ℕ) (h : A + s + f = E + s) (hE : (E : ℝ≥0∞) ≤ A) : A = E ∧ f = 0 := by
  have h1 : (s : ℝ≥0∞) + (A + f) = s + E := by rw [add_comm (s : ℝ≥0∞) E, ← h]; ring
  have h2 : A + f = E := (ENNReal.add_right_inj (ENNReal.natCast_ne_top s)).1 h1
  have h3 : A = E := le_antisymm (h2 ▸ le_self_add) hE
  refine ⟨h3, ?_⟩
  rw [h3] at h2
  have h4 : (E : ℝ≥0∞) + f = E + 0 := by simpa using h2
  exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top E)).1 h4

lemma tsum_eq_of_le {ι : Type} (f g : ι → ℝ≥0∞) (h : ∀ i, f i ≤ g i) (he : ∑' i, g i = ∑' i, f i)
    (hf : ∑' i, f i ≠ ∞) (i : ι) : g i = f i := by
  by_contra hne
  have := ENNReal.tsum_lt_tsum hf h (lt_of_le_of_ne (h i) (Ne.symm hne))
  exact absurd he (ne_of_gt this)

lemma coeff_ne_zero_of_weightMult_ne_zero (L : Lv0 n) (a : L.B) (d : W n) (h : L.bt a d ≠ 0) :
    (L.β (L.𝓑.b a)).coeff d ≠ 0 := by
  intro h0; apply h; simp [Lv0.bt, h0]

lemma bt_ne_zero_of_coeff_ne_zero (L : Lv0 n) (a : L.B) (d : W n) (h : (L.β (L.𝓑.b a)).coeff d ≠ 0) : L.bt a d ≠ 0 := by
  have := (L.βn a).1 d
  simp only [Lv0.bt]
  omega

lemma level_auxValue_ne_top (L : Lev n) (a : L.B) (d : W n) : L.mT a d ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
    (le_trans (ENNReal.tsum_le_tsum fun c => by gcongr; exact L.ha a c) (L.hb a d))

lemma mTb_eq (L : Lev n) (a : L.B) (d : W n) (h : L.df a d = 0) : L.mTb a d = L.eb a d :=
  le_antisymm (L.hb a d) (tsub_eq_zero_iff_le.1 h)

variable {L L' : Lev n} (S : PreLevelTowerStep L.toLv0 L'.toLv0)

lemma classCoeff_eq_one_of_class_eq_basis {w : L.B} {c : L'.B} (h : S.cl w = L'.𝓑.b c) : S.classMultiplicity₂ w c = 1 := by
  simp [PreLevelTowerStep.classMultiplicity₂, h]

lemma term_le (a : L'.B) (j : ℤ) (c : L'.B) (w : L.B) (hw : L.h S.x w = j) :
    L.Tb (S.rep a j) w * S.classMultiplicity₂ w c ≤ S.X a j c := by
  have := ENNReal.le_tsum (f := fun w => if L.h S.x w = j then L.Tb (S.rep a j) w * (S.classMultiplicity₂ w c : ℝ≥0∞) else 0) w
  simpa [PreLevelTowerStep.X, hw] using this

lemma two_le (a : L'.B) (j : ℤ) (c : L'.B) (w w' : L.B) (hw : L.h S.x w = j) (hw' : L.h S.x w' = j)
    (hne : w ≠ w') :
    L.Tb (S.rep a j) w * S.classMultiplicity₂ w c + L.Tb (S.rep a j) w' * S.classMultiplicity₂ w' c ≤ S.X a j c := by
  have := ENNReal.sum_le_tsum (f := fun w => if L.h S.x w = j then L.Tb (S.rep a j) w * (S.classMultiplicity₂ w c : ℝ≥0∞) else 0)
    ({w, w'} : Finset L.B)
  rw [Finset.sum_pair hne] at this
  simpa [PreLevelTowerStep.X, hw, hw'] using this

lemma uniq (a : L'.B) (j : ℤ) (c : L'.B) (u : L.B) (hX : S.X a j c = L'.T a c)
    (e1 : L'.T a c = L.T (S.rep a j) (S.rep c j)) (e2 : L.h S.x (S.rep c j) = j)
    (e3 : S.cl (S.rep c j) = L'.𝓑.b c) (hu : L.h S.x u = j) (hc : S.classMultiplicity₂ u c ≠ 0) :
    u = S.rep c j ∨ L.Tb (S.rep a j) u = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 := two_le S a j c (S.rep c j) u e2 hu (Ne.symm h1)
  rw [classCoeff_eq_one_of_class_eq_basis S e3, hX] at h3
  have h4 : (L'.T a c : ℝ≥0∞) ≤ L.Tb (S.rep a j) (S.rep c j) := by
    rw [e1]; exact L.ha _ _
  have h5 : L.Tb (S.rep a j) u ≤ L.Tb (S.rep a j) u * S.classMultiplicity₂ u c := by
    calc L.Tb (S.rep a j) u = L.Tb (S.rep a j) u * 1 := (mul_one _).symm
      _ ≤ _ := by
        gcongr
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hc
  have h6 : (L'.T a c : ℝ≥0∞) + L.Tb (S.rep a j) u ≤ L'.T a c + 0 := by
    rw [add_zero]
    refine le_trans ?_ h3
    simp only [Nat.cast_one, mul_one]
    gcongr
  have h7 := (ENNReal.add_le_add_iff_left (ENNReal.natCast_ne_top _)).1 h6
  exact h2 (le_antisymm h7 zero_le)

def IsGoodIndexForWeight (a' : L'.B) (d : W n) (j : ℤ) : Prop :=
  L.df (S.rep a' j) (d + j • er S.x) = 0 ∧ ∀ c, 1 ≤ L'.bt c d → S.X a' j c = L'.T a' c

lemma good (a' : L'.B)
    (hSt : ∀ᶠ j in atTop, ∀ d, d S.x = 0 →
      (∑' c, S.X a' j c * L'.bt c d) + L.bt (S.rep a' (j + 1)) (d + j • er S.x) + L.df (S.rep a' j) (d + j • er S.x) =
        L'.eb a' d + L.bt (S.rep a' j) (d + (j - 1) • er S.x))
    (hX : ∀ᶠ j in atTop, ∀ c, (L'.T a' c : ℝ≥0∞) ≤ S.X a' j c)
    (d : W n) (hd0 : d S.x = 0) (hd : L'.mT a' d = L'.eb a' d) :
    ∀ᶠ j in atTop, IsGoodIndexForWeight S a' d j := by
  have hge : ∀ j, (∀ c, (L'.T a' c : ℝ≥0∞) ≤ S.X a' j c) →
      ((L'.eb a' d : ℕ) : ℝ≥0∞) ≤ ∑' c, S.X a' j c * L'.bt c d := by
    intro j h
    rw [← hd]
    exact ENNReal.tsum_le_tsum fun c => by gcongr; exact h c
  let s : ℤ → ℕ := fun j => L.bt (S.rep a' j) (d + (j - 1) • er S.x)
  have hs : ∀ j, s (j + 1) = L.bt (S.rep a' (j + 1)) (d + j • er S.x) := by
    intro j; simp [s]
  have he : ∀ j, (∀ d, d S.x = 0 →
      (∑' c, S.X a' j c * L'.bt c d) + L.bt (S.rep a' (j + 1)) (d + j • er S.x) + L.df (S.rep a' j) (d + j • er S.x) =
        L'.eb a' d + L.bt (S.rep a' j) (d + (j - 1) • er S.x)) →
      (∑' c, S.X a' j c * L'.bt c d) + (s (j + 1) : ℝ≥0∞) + L.df (S.rep a' j) (d + j • er S.x) =
        L'.eb a' d + (s j : ℝ≥0∞) := by
    intro j h
    rw [hs j]
    exact h d hd0
  have h1 : ∀ᶠ j in atTop, s (j + 1) ≤ s j := by
    filter_upwards [hSt, hX] with j h h'
    exact ar1 _ _ _ _ _ (he j h) (hge j h')
  filter_upwards [anti_const s h1, hSt, hX] with j hc h h'
  have e := he j h
  rw [hc] at e
  obtain ⟨hA, hf⟩ := ar2 _ _ _ _ e (hge j h')
  refine ⟨hf, fun c hc1 => ?_⟩
  have hT := tsum_eq_of_le (fun c => (L'.T a' c : ℝ≥0∞) * L'.bt c d) (fun c => S.X a' j c * L'.bt c d)
    (fun c => by gcongr; exact h' c) (by rw [hA]; exact hd.symm)
    (by have := level_auxValue_ne_top L' a' d; simpa [Lv0.mT] using this) c
  have hb0 : ((L'.bt c d : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : L'.bt c d ≠ 0 := by omega
    exact_mod_cast this
  exact (ENNReal.mul_left_inj hb0 (ENNReal.natCast_ne_top _)).1 hT

end LatticeGoodIndex
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
open LatticeGoodIndex

theorem stepL4 : StepL4 := by
  intro n Λ L L' S hyp hStar hL3 a' hCov
  obtain ⟨hB0, hB1, hDer, hOk, hAv⟩ := id hyp
  have hB := hB0 n L.toLv0 S.x
  obtain ⟨D1, D2, D3, D4, D5, D6, D7⟩ := hDer n L.toLv0 L'.toLv0 S hOk
  have hS := hStar n Λ L L' S hyp a'
  have hF : {c | L'.T a' c ≠ 0}.Finite := (hB0 n L'.toLv0 S.x).2.2.2.1 a' (level_auxValue_ne_top L' a')
  have hP : ∀ c, ∀ᶠ j in atTop, L'.T a' c = L.T (S.rep a' j) (S.rep c j) ∧ L.h S.x (S.rep c j) = j ∧
      S.cl (S.rep c j) = L'.𝓑.b c := by
    intro c
    filter_upwards [D1 a' c, hOk.repl c] with j h1 h2
    exact ⟨h1, h2.1, h2.2.1⟩
  have hPF := (eventually_all_finite hF).2 (fun c _ => hP c)
  have hX : ∀ᶠ j in atTop, ∀ c, (L'.T a' c : ℝ≥0∞) ≤ S.X a' j c := by
    filter_upwards [hPF] with j h c
    by_cases h0 : L'.T a' c = 0
    · simp [h0]
    · obtain ⟨e1, e2, e3⟩ := h c h0
      have h1 := term_le S a' j c (S.rep c j) e2
      rw [classCoeff_eq_one_of_class_eq_basis S e3] at h1
      simp only [Nat.cast_one, mul_one] at h1
      rw [e1]
      exact le_trans (L.ha _ _) h1
  have hCov' : ∀ c, 0 < L'.T a' c → ∃ d, 1 ≤ L'.bt c d ∧ L'.mT a' d = L'.eb a' d := hCov
  choose! dd hd1 hd2 using hCov'
  have hx0 : ∀ c d, 1 ≤ L'.bt c d → d S.x = 0 := by
    intro c d h
    have h1 := coeff_ne_zero_of_weightMult_ne_zero L'.toLv0 c d (by omega)
    refine L'.βI c d h1 S.x ?_
    rw [hOk.I']
    simp
  have hG := (eventually_all_finite hF).2 (fun c (hc : L'.T a' c ≠ 0) =>
    good S a' hS hX (dd c) (hx0 c _ (hd1 c (Nat.pos_of_ne_zero hc))) (hd2 c (Nat.pos_of_ne_zero hc)))
  have hyx : L.bt S.y (er S.x) ≠ 0 := bt_ne_zero_of_coeff_ne_zero L.toLv0 _ _ hOk.yx
  obtain ⟨-, -, -, b4, b5, b6⟩ := hB1 n L S.x S.y hOk.xI hOk.one_le_T_unit hyx
  filter_upwards [hPF, hG, hOk.repl a'] with j hP hG hR
  obtain ⟨hRh, hRc, hRN⟩ := hR
  have hpos : ∀ c, L'.T a' c ≠ 0 → 0 < L'.T a' c := fun c h => Nat.pos_of_ne_zero h
  have tbLe : ∀ c, L'.T a' c ≠ 0 → ∀ u, L.h S.x u = j → L.bt u (dd c + j • er S.x) ≠ 0 →
      L.Tb (S.rep a' j) u ≤ L.T (S.rep a' j) u := by
    intro c hc u hu hbt
    have h6 := D6 u (dd c) (hx0 c _ (hd1 c (hpos c hc)))
    rw [hu] at h6
    have h7 : (∑ c' ∈ (L'.𝓑.b.repr (S.cl u)).support, (S.classMultiplicity₂ u c' : ℤ) * L'.bt c' (dd c)) ≠ 0 := by
      rw [← h6]; exact_mod_cast hbt
    obtain ⟨c', -, h8⟩ := Finset.exists_ne_zero_of_sum_ne_zero h7
    have h9 : S.classMultiplicity₂ u c' ≠ 0 := by
      intro h; apply h8; simp [h]
    have h10 : L'.bt c' (dd c) ≠ 0 := by
      intro h; apply h8; simp [h]
    have hXc := (hG c hc).2 c' (Nat.one_le_iff_ne_zero.2 h10)
    by_cases h0 : L'.T a' c' = 0
    · have h11 := term_le S a' j c' u hu
      rw [hXc, h0] at h11
      have h12 : L.Tb (S.rep a' j) u = 0 := by
        have h13 : L.Tb (S.rep a' j) u * S.classMultiplicity₂ u c' = 0 := by simpa using h11
        rcases mul_eq_zero.1 h13 with h | h
        · exact h
        · exact absurd (by exact_mod_cast h) h9
      rw [h12]; exact zero_le
    · obtain ⟨e1, e2, e3⟩ := hP c' h0
      rcases uniq S a' j c' u hXc e1 e2 e3 hu h9 with rfl | h
      · have h11 := term_le S a' j c' _ hu
        rw [classCoeff_eq_one_of_class_eq_basis S e3, hXc, e1] at h11
        simpa using h11
      · rw [h]; exact zero_le
  have adj0 : ∀ w, L.h S.x w = j → 0 < L.T (S.rep a' j) w → ∃ c, L'.T a' c ≠ 0 ∧ w = S.rep c j := by
    intro w hw hT
    have h2 := D2 (S.rep a' j) w hT (by rw [hw, hRh]) a'
    rw [classCoeff_eq_one_of_class_eq_basis S hRc, mul_one] at h2
    have h3 : (∑ c' ∈ (L'.𝓑.b.repr (S.cl w)).support, S.classMultiplicity₂ w c' * L'.T a' c') ≠ 0 := by omega
    obtain ⟨c, -, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
    have h5 : S.classMultiplicity₂ w c ≠ 0 := by
      intro h; apply h4; simp [h]
    have h6 : L'.T a' c ≠ 0 := by
      intro h; apply h4; simp [h]
    obtain ⟨e1, e2, e3⟩ := hP c h6
    refine ⟨c, h6, ?_⟩
    rcases uniq S a' j c w ((hG c h6).2 c (hd1 c (hpos c h6))) e1 e2 e3 hw h5 with h | h
    · exact h
    · have h7 := L.ha (S.rep a' j) w
      rw [h] at h7
      have h8 : L.T (S.rep a' j) w = 0 := by simpa using h7
      omega
  have tb1 : ∀ w, L.h S.x w = j + 1 → L.Tb (S.rep a' j) w = if w = S.rep a' (j + 1) then 1 else 0 := by
    intro w hw
    rw [b5 _ _ (by rw [hw, hRh]), hRN w hw]
    split_ifs <;> simp
  have adj1 : ∀ w, L.h S.x w = j + 1 → 0 < L.T (S.rep a' j) w →
      w = S.rep a' (j + 1) ∧ L.Tb (S.rep a' j) w = L.T (S.rep a' j) w := by
    intro w hw hT
    have h1 := L.ha (S.rep a' j) w
    rw [tb1 w hw] at h1 ⊢
    by_cases h : w = S.rep a' (j + 1)
    · simp only [h, if_true] at h1 ⊢
      refine ⟨trivial, ?_⟩
      have h2 : L.T (S.rep a' j) (S.rep a' (j + 1)) ≤ 1 := by exact_mod_cast h1
      have h3 : L.T (S.rep a' j) (S.rep a' (j + 1)) = 1 := by
        rw [← h]
        rw [← h] at h2
        omega
      rw [h3]; simp
    · simp only [h, if_false] at h1
      have h8 : L.T (S.rep a' j) w = 0 := by simpa using h1
      omega
  have lev : ∀ w, 0 < L.T (S.rep a' j) w → L.h S.x w = j ∨ L.h S.x w = j + 1 := by
    intro w hT
    have h1 := hB.2.2.2.2.1 _ _ hT
    rw [hRh] at h1
    by_contra hc
    push Not at hc
    have h2 := b4 (S.rep a' j) w (by rw [hRh]; omega)
    have h7 := L.ha (S.rep a' j) w
    rw [h2] at h7
    have h8 : L.T (S.rep a' j) w = 0 := by simpa using h7
    omega
  have sat : ∀ d, L.df (S.rep a' j) d = 0 → j ≤ d S.x →
      (∀ u, L.h S.x u = j → L.bt u d ≠ 0 → L.Tb (S.rep a' j) u ≤ L.T (S.rep a' j) u) →
      1 ≤ L.T (S.rep a' j) (S.rep a' (j + 1)) → L.mT (S.rep a' j) d = L.eb (S.rep a' j) d := by
    intro d hdf hj hle h1
    have h2 := mTb_eq L _ d hdf
    rw [← h2]
    refine le_antisymm (ENNReal.tsum_le_tsum fun c => by gcongr; exact L.ha _ _)
      (ENNReal.tsum_le_tsum fun u => ?_)
    by_cases h0 : L.bt u d = 0
    · simp [h0]
    · gcongr
      have h3 := hB.2.1 u |>.2 d h0
      by_cases e0 : L.h S.x u = j
      · exact hle u e0 h0
      · by_cases e1 : L.h S.x u = j + 1
        · rw [tb1 u e1]
          split_ifs with h
          · rw [h]; exact_mod_cast h1
          · exact zero_le
        · rw [b4 _ _ (by rw [hRh]; omega)]
          exact zero_le
  have key : ∀ w, 0 < L.T (S.rep a' j) w → L.Tb (S.rep a' j) w = L.T (S.rep a' j) w ∧
      ∃ d, 1 ≤ L.bt w d ∧ L.df (S.rep a' j) d = 0 ∧
        (1 ≤ L.T (S.rep a' j) (S.rep a' (j + 1)) → L.mT (S.rep a' j) d = L.eb (S.rep a' j) d) := by
    intro w hT
    rcases lev w hT with hw | hw
    · obtain ⟨c, hc, rfl⟩ := adj0 w hw hT
      obtain ⟨e1, e2, e3⟩ := hP c hc
      have hd0 := hx0 c _ (hd1 c (hpos c hc))
      have hle : L.Tb (S.rep a' j) (S.rep c j) ≤ L.T (S.rep a' j) (S.rep c j) := by
        have h11 := term_le S a' j c _ e2
        rw [classCoeff_eq_one_of_class_eq_basis S e3, (hG c hc).2 c (hd1 c (hpos c hc)), e1] at h11
        simpa using h11
      refine ⟨le_antisymm hle (L.ha _ _), dd c + j • er S.x, ?_, (hG c hc).1, fun h1 => ?_⟩
      · have h5 := D5 (S.rep c j) c (dd c) hd0
        rw [classCoeff_eq_one_of_class_eq_basis S e3, one_mul, e2] at h5
        exact le_trans (hd1 c (hpos c hc)) h5
      · exact sat _ (hG c hc).1 (by simp [hd0, er]) (tbLe c hc) h1
    · obtain ⟨-, h2⟩ := adj1 w hw hT
      obtain ⟨⟨d, hbt, hdx⟩, -⟩ := hB.2.1 w
      have hdf : L.df (S.rep a' j) d = 0 := b6 _ _ (by rw [hdx, hw, hRh])
      refine ⟨h2, d, Nat.one_le_iff_ne_zero.2 hbt, hdf, fun h1 => ?_⟩
      refine sat d hdf (by rw [hdx, hw]; omega) (fun u hu hb => ?_) h1
      have := hB.2.1 u |>.2 d hb
      rw [hdx, hw, hu] at this
      omega
  refine ⟨?_, ?_, ?_⟩
  · show (∀ c, 0 < L.T (S.rep a' j) c → L.Tb (S.rep a' j) c = L.T (S.rep a' j) c) ∧ _
    refine ⟨fun c h => (key c h).1, fun c h => ?_⟩
    obtain ⟨d, h1, h2, -⟩ := (key c h).2
    refine ⟨d, h1, ?_⟩
    rw [Lev.df] at h2 ⊢
    rw [h2]
    simp
  · intro w hw hT
    obtain ⟨c, hc, rfl⟩ := adj0 w hw hT
    obtain ⟨e1, e2, e3⟩ := hP c hc
    exact ⟨c, rfl, e3, e1⟩
  · intro h1 c h
    obtain ⟨d, h2, -, h3⟩ := (key c h).2
    exact ⟨d, h2, h3 h1⟩

end SchurFunctorLifts.LL
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeDescentStep
namespace T
variable {n : ℕ} (t : LevelTower₂ n)

def Lam (m : ℕ) (M0 : ℕ → ℤ) : (k l : ℕ) → (ℕ → ℤ) → (t.L l).B → Prop
  | 0, l, _, w => w = t.s (m - l) l (M0 + dl l)
  | k + 1, l, M, w => (t.L l).h (t.x l) w = M l ∧ ∃ c, 0 < (t.S l).classMultiplicity₂ w c ∧ Lam m M0 k (l + 1) M c

theorem Lam_succ (m : ℕ) (M0 : ℕ → ℤ) (k l : ℕ) (M : ℕ → ℤ) (w : (t.L l).B) : Lam t m M0 (k + 1) l M w ↔
    (t.L l).h (t.x l) w = M l ∧ ∃ c, 0 < (t.S l).classMultiplicity₂ w c ∧ Lam t m M0 k (l + 1) M c := Iff.rfl

theorem Lam_congr (m : ℕ) (M0 : ℕ → ℤ) (k : ℕ) : ∀ (l : ℕ) (M M' : ℕ → ℤ) (w : (t.L l).B),
    (∀ q, l ≤ q → M q = M' q) → Lam t m M0 k l M w → Lam t m M0 k l M' w := by
  induction k with
  | zero => intro l M M' w _ h; exact h
  | succ k ih =>
    intro l M M' w h hL
    obtain ⟨h1, c, hc, h2⟩ := (Lam_succ t m M0 k l M w).1 hL
    exact (Lam_succ t m M0 k l M' w).2
      ⟨by rw [h1, h l le_rfl], c, hc, ih (l + 1) M M' c (fun q hq => h q (by omega)) h2⟩

def CommonLatticeWeight (m l0 l : ℕ) (M : ℕ → ℤ) : W n := t.wt (m - l) l M + er (t.x l0)

theorem Wg_eq_succ_add_smul {m l : ℕ} (l0 : ℕ) (hl : l < m) (M : ℕ → ℤ) :
    CommonLatticeWeight t m l0 l M = CommonLatticeWeight t m l0 (l + 1) M + M l • er (t.x l) := by
  have hm : m - l = (m - (l + 1)) + 1 := by omega
  unfold CommonLatticeWeight
  rw [hm, wt_succ]
  abel

theorem Wg_succ_apply_x_eq_zero {m l0 l : ℕ} (hU : t.Up m) (hl : l < l0) (hl0 : l0 < m) (M : ℕ → ℤ) :
    CommonLatticeWeight t m l0 (l + 1) M (t.x l) = 0 := by
  unfold CommonLatticeWeight
  have h1 : t.x l ≠ t.x l0 := (x_ne t hU hl hl0).symm
  rw [Pi.add_apply, wt_x t hU (m - (l + 1)) l (by omega) M]
  simp [er, h1]

theorem one_le_weightMult_commonLatticeWeight {m l0 : ℕ} (hder : Der) (hU : t.Up m) (hl0 : l0 < m) (M0 : ℕ → ℤ)
    (hb : 1 ≤ (t.L l0).bt (t.s (m - l0) l0 (M0 + dl l0)) (t.wt (m - l0) l0 (M0 + dl l0))) (k : ℕ) :
    ∀ (l : ℕ), l + k = l0 → ∀ (M : ℕ → ℤ) (w : (t.L l).B), (∀ q, l0 ≤ q → M q = M0 q) →
      Lam t m M0 k l M w → 1 ≤ (t.L l).bt w (CommonLatticeWeight t m l0 l M) := by
  induction k with
  | zero =>
    intro l hl M w hM hL
    obtain rfl : l = l0 := by omega
    have hw : w = t.s (m - l) l (M0 + dl l) := hL
    have hm : m - l = (m - (l + 1)) + 1 := by omega
    have h1 : CommonLatticeWeight t m l l M = t.wt (m - l) l (M0 + dl l) := by
      unfold CommonLatticeWeight
      rw [hm, wt_add_kroneckerDelta, wt_congr t _ l M M0 hM]
    rw [hw, h1]
    exact hb
  | succ k ih =>
    intro l hl M w hM hL
    obtain ⟨hh, c, hc, h2⟩ := (Lam_succ t m M0 k l M w).1 hL
    have hlm : l < m := by omega
    have h1 := ih (l + 1) (by omega) M c hM h2
    have h3 := (hder n _ _ (t.S l) (hU l hlm).1).2.2.2.2.1 w c (CommonLatticeWeight t m l0 (l + 1) M)
      (Wg_succ_apply_x_eq_zero t hU (by omega) hl0 M)
    have hh' : (t.L l).h (t.S l).x w = M l := hh
    rw [hh'] at h3
    rw [Wg_eq_succ_add_smul t l0 hlm]
    exact le_trans (Nat.succ_le_of_lt (Nat.mul_pos hc h1)) h3

def Q (m : ℕ) (M0 : ℕ → ℤ) (G : Prop) (k l : ℕ) (M : ℕ → ℤ) : Prop :=
  (t.L l).Gd (t.s (m - l) l M) ∧ (∃ w, 0 < (t.L l).Tb (t.s (m - l) l M) w ∧ Lam t m M0 k l M w) ∧
    ∀ w, 0 < (t.L l).T (t.s (m - l) l M) w → Lam t m M0 k l M w → G

theorem descend {m l0 : ℕ} (hD : DpL) (hK : StepLemmas) (hU : t.Up m) (hl0 : l0 < m) (G : (ℕ → ℤ) → Prop)
    (hb : ∀ᶠ M0 in D (m - l0) l0, 1 ≤ (t.L l0).bt (t.s (m - l0) l0 (M0 + dl l0)) (t.wt (m - l0) l0 (M0 + dl l0)))
    (h6 : ∀ l < l0, ∀ᶠ M in D (m - (l + 1)) (l + 1), ∃ C : ℕ, ∀ᶠ j in atTop,
      (t.L l).eb (t.s (m - l) l (Function.update M l j)) (t.wt (m - l) l (Function.update M l j) + er (t.x l0)) ≤ C)
    (hst : ∀ᶠ M0 in D (m - l0) l0, Q t m M0 (G M0) 0 l0 M0) (k : ℕ) :
    ∀ l, l + k = l0 → ∀ p : (ℕ → ℤ) → Prop, (∀ᶠ M in D (m - l) l, p M) →
      ∀ᶠ M0 in D (m - l0) l0, ∃ M, (∀ q, l0 ≤ q → M q = M0 q) ∧ Q t m M0 (G M0) k l M ∧ p M := by
  obtain ⟨b0, b1, -, der, star, l3, -, sgd, pull⟩ := hK
  induction k with
  | zero =>
    intro l hl p hp
    obtain rfl : l = l0 := by omega
    filter_upwards [hst, hp] with M0 a b
    exact ⟨M0, fun _ _ => rfl, a, b⟩
  | succ k ih =>
    intro l hl p hp
    have hll : l < l0 := by omega
    have hlm : l < m := by omega
    have hm : m - l = (m - (l + 1)) + 1 := by omega
    have h1 : ∀ᶠ M in D (m - (l + 1)) (l + 1), ∀ᶠ j in atTop, p (Function.update M l j) := by
      rw [hm] at hp
      exact (hD.2.2.2.2.1 (m - (l + 1)) l p).1 hp
    filter_upwards [ih (l + 1) (by omega) _ (h1.and (h6 l hll)), hb] with M0 h hb0
    obtain ⟨M, hag, ⟨gd, ⟨c, hc, hLc⟩, hpb⟩, hpj, C, hC⟩ := h
    have hok := hU l hlm
    have hy : Hyp t.Λ (t.L l) (t.L (l + 1)) (t.S l) := ⟨b0, b1, der, hok.1, hok.2⟩
    have hup : ∀ (j : ℤ) q, l + 1 ≤ q → Function.update M l j q = M q := fun j q hq =>
      Function.update_of_ne (by omega) _ _
    have hs : ∀ j, t.s (m - l) l (Function.update M l j) = (t.S l).rep (t.s (m - (l + 1)) (l + 1) M) j := fun j => by
      rw [s_rep t hlm, s_congr t _ (l + 1) _ M (hup j), Function.update_self]
    have hW : ∀ j, CommonLatticeWeight t m l0 l (Function.update M l j) = CommonLatticeWeight t m l0 (l + 1) M + j • er (t.S l).x := fun j => by
      rw [Wg_eq_succ_add_smul t l0 hlm, Function.update_self]
      unfold CommonLatticeWeight
      rw [wt_congr t _ (l + 1) _ M (hup j)]
      rfl
    have hV := one_le_weightMult_commonLatticeWeight t der hU hl0 M0 hb0 k (l + 1) (by omega) M c hag hLc
    have hbd : ∀ᶠ j in atTop, (t.S l).X (t.s (m - (l + 1)) (l + 1) M) j c ≤ (C : ℝ≥0∞) := by
      filter_upwards [hC] with j hj
      refine (X_le (t.S l) (der n _ _ (t.S l) hok.1).2.2.2.2.1 _ j c _ (Wg_succ_apply_x_eq_zero t hU hll hl0 M) hV).trans ?_
      rw [← hW j, ← hs j]
      have hj' : (t.L l).eb (t.s (m - l) l (Function.update M l j)) (CommonLatticeWeight t m l0 l (Function.update M l j)) ≤ C := hj
      exact_mod_cast hj'
    obtain ⟨j, hpj', hgd, ⟨w, hT, hw, c', hc', hL'⟩, hpb'⟩ :=
      down hy star l3 sgd pull _ gd (Lam t m M0 k (l + 1) M) (G M0) c hc hLc hpb C (ENNReal.natCast_ne_top C) hbd _ hpj
    refine ⟨Function.update M l j, fun q hq => ?_, ⟨?_, ⟨w, ?_, ?_⟩, ?_⟩, hpj'⟩
    · rw [hup j q (by omega)]; exact hag q hq
    · rw [hs]; exact hgd
    · rw [hs]; exact hT
    · refine (Lam_succ t m M0 k l _ w).2 ⟨?_, c', hc', Lam_congr t m M0 k (l + 1) M _ c' (fun q hq => (hup j q hq).symm) hL'⟩
      rw [Function.update_self]; exact hw
    · intro w' hT' hL''
      rw [hs] at hT'
      obtain ⟨h1', c2, h2', h3'⟩ := (Lam_succ t m M0 k l _ w').1 hL''
      rw [Function.update_self] at h1'
      exact hpb' w' hT' h1' ⟨c2, h2', Lam_congr t m M0 k (l + 1) _ M c2 (hup j) h3'⟩

end T
end LatticeDescentStep

open LatticeDescentStep LatticeDescentStep.T in
theorem edge_at_intermediate_level (h : DpL) (h' : Lat) : EdgeAtIntermediateLevel := by
  intro n t m l0 hK hU hB _ hl0 hH hL6 hP
  obtain ⟨b0, b1, -, der, star, l3, l4, -, -⟩ := id hK
  have hk : m - l0 = (m - (l0 + 1)) + 1 := by omega
  have ho : ∀ q, 1 ≤ (t.L q).bt (t.L q).𝓑.o 0 := fun q => by rw [BasedRingUnitWeight.multiplicity_unit_eq_ite]; simp
  have hb : ∀ᶠ M0 in D (m - l0) l0, 1 ≤ (t.L l0).bt (t.s (m - l0) l0 (M0 + dl l0)) (t.wt (m - l0) l0 (M0 + dl l0)) := by
    have h1 := h' n t m hK hU (fun l => (t.L l).𝓑.o) (m - l0) l0 (by omega)
    have h2 := h.2.1 (m - l0) l0 _ h1 l0 (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    filter_upwards [h2] with M hM
    have h3 := hM.2.1 0 (fun _ _ => rfl)
    rw [add_zero] at h3
    show 1 ≤ (t.L l0).bt (t.sg _ (m - l0) l0 (M + dl l0)) _
    rw [h3]
    exact ho _
  let G : (ℕ → ℤ) → Prop := fun M0 => 0 < (t.L l0).T (t.s (m - l0) l0 M0) (t.s (m - l0) l0 (M0 + dl l0))
  have hst : ∀ᶠ M0 in D (m - l0) l0, Q t m M0 (G M0) 0 l0 M0 := by
    have key : ∀ᶠ M in D (m - (l0 + 1)) (l0 + 1), ∀ᶠ j in atTop,
        Q t m (Function.update M l0 j) (G (Function.update M l0 j)) 0 l0 (Function.update M l0 j) := by
      filter_upwards [hP] with M hPM
      have hok := hU l0 hl0
      have hy : Hyp t.Λ (t.L l0) (t.L (l0 + 1)) (t.S l0) := ⟨b0, b1, der, hok.1, hok.2⟩
      have h4 := l4 n t.Λ (t.L l0) (t.L (l0 + 1)) (t.S l0) hy star l3 _ hPM.2
      have h5 := hok.1.repl (t.s (m - (l0 + 1)) (l0 + 1) M)
      have h5' := (tendsto_atTop_add_const_right atTop (1 : ℤ) tendsto_id).eventually h5
      have hne : (t.L l0).bt (t.S l0).y (er (t.S l0).x) ≠ 0 := by
        have h1 := ((t.L l0).βn (t.S l0).y).1 (er (t.S l0).x)
        have h2 := hok.1.yx
        unfold Lv0.bt
        omega
      have hB1 := b1 n (t.L l0) (t.S l0).x (t.S l0).y hok.1.xI hok.1.one_le_T_unit hne
      filter_upwards [h4, h5, h5'] with j g4 g5 g6
      have g7 : (t.L l0).h (t.S l0).x ((t.S l0).rep (t.s (m - (l0 + 1)) (l0 + 1) M) (j + 1)) = j + 1 := g6.1
      have hTb := hB1.2.2.2.2.1 ((t.S l0).rep (t.s (m - (l0 + 1)) (l0 + 1) M) j)
        ((t.S l0).rep (t.s (m - (l0 + 1)) (l0 + 1) M) (j + 1)) (by rw [g5.1, g7])
      have hN := g5.2.2 _ g7
      rw [if_pos rfl] at hN
      have hs : t.s (m - l0) l0 (Function.update M l0 j) = (t.S l0).rep (t.s (m - (l0 + 1)) (l0 + 1) M) j := by
        rw [s_rep t hl0, s_congr t _ (l0 + 1) _ M (fun q hq => Function.update_of_ne (by omega) _ _),
          Function.update_self]
      have hs' : t.s (m - l0) l0 (Function.update M l0 j + dl l0) =
          (t.S l0).rep (t.s (m - (l0 + 1)) (l0 + 1) M) (j + 1) := by
        rw [s_rep t hl0, s_congr t _ (l0 + 1) _ M (fun q hq => by
          have hq' : q ≠ l0 := by omega
          simp [dl, hq'])]
        simp [dl]
      refine ⟨by rw [hs]; exact g4.1, ⟨t.s (m - l0) l0 (Function.update M l0 j + dl l0), ?_, rfl⟩, fun w hT hw => ?_⟩
      · rw [hs, hs', hTb, hN]; simp
      · have hw' : w = t.s (m - l0) l0 (Function.update M l0 j + dl l0) := hw
        rw [hw'] at hT
        exact hT
    have h1 := (h.2.2.2.2.1 (m - (l0 + 1)) l0 (fun M0 => Q t m M0 (G M0) 0 l0 M0)).2 key
    rw [← hk] at h1
    exact h1
  have hfin := descend t h hK hU hl0 G hb (fun l hl => hL6 n t m l0 hK hU hl0 hH l hl) hst l0 0 (by omega)
    (fun _ => True) (Eventually.of_forall fun _ => trivial)
  unfold LevelTower₂.Edge
  filter_upwards [hfin] with M0 hM0
  obtain ⟨M, -, ⟨-, ⟨w, hT, hL⟩, hpb⟩, -⟩ := hM0
  have hT' : 0 < (t.L 0).T (t.s (m - 0) 0 M) w := by
    rw [hB.2.1] at hT
    exact_mod_cast hT
  exact hpb w hT' hL
end SchurFunctorLifts.LL
end
end
