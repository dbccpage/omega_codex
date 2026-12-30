import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TurnFixesTiedData
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal
open scoped Classical

section
variable {R : Type} [CommRing R] {k : ℕ}

theorem omul_comm_of_tied_triangular (t : Fin (k + k + 1) → R) (ζ : R) (N y : Mat (k + k + 1) R)
    (hN : ∀ i m, N i m = if i.1 = k + 1 + m.1
      then ζ * ∏ j : Fin (k + k + 1) with ¬ (m.1 ≤ j.1 ∧ j.1 < i.1), t j else 0)
    (tri : ∀ i m, m < i → y i m = 0)
    (cut : ∀ i m : Fin (k + k + 1 + 1), (i.1 ≤ k ↔ k < m.1) → y i m = 0)
    (tie : ∀ i m i' m' : Fin (k + k + 1 + 1), i'.1 = i.1 + (k + 1) → m'.1 = m.1 + (k + 1) → y i m = y i' m') :
    triangularAlgebraMul t N y = triangularAlgebraMul t y N := by
  ext i m
  simp only [orderMul_apply]
  have L0 : i.1 ≤ k → ∀ l, N i l = 0 := fun h l => by rw [hN, if_neg (by omega)]
  have R0 : k < m.1 → ∀ l, N l m = 0 := fun h l => by
    have := l.2
    rw [hN, if_neg (by omega)]
  by_cases hi : i.1 ≤ k
  · rw [Finset.sum_eq_zero (fun l _ => by rw [L0 hi, mul_zero, zero_mul])]
    symm
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l.1 ≤ k
    · rw [hN, if_neg (by omega), mul_zero]
    · rw [cut i l (by omega), mul_zero, zero_mul]
  have hi' := i.2
  rw [Finset.sum_eq_single (⟨i.1 - (k + 1), by omega⟩ : Fin (k + k + 1 + 1))
    (fun l _ hl => by
      rw [hN, if_neg (fun h => hl (Fin.ext (by simp only; omega))), mul_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  by_cases hm : k < m.1
  · rw [cut _ m (by simp only; omega), mul_zero]
    exact (Finset.sum_eq_zero fun l _ => by rw [R0 hm, mul_zero]).symm
  rw [Finset.sum_eq_single (⟨m.1 + (k + 1), by omega⟩ : Fin (k + k + 1 + 1))
    (fun l _ hl => by
      rw [hN, if_neg (fun h => hl (Fin.ext (by simp only; omega))), mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [tie ⟨i.1 - (k + 1), by omega⟩ m i ⟨m.1 + (k + 1), by omega⟩ (by simp only; omega) (by simp only)]
  by_cases hlm : (⟨m.1 + (k + 1), by omega⟩ : Fin (k + k + 1 + 1)) < i
  · rw [tri _ _ hlm, mul_zero, mul_zero, zero_mul]
  rw [hN, hN, if_pos (by simp only; omega), if_pos (by simp only; omega)]
  simp only [cst, Finset.prod_filter]
  have key : ∀ (a b c : R) (P Q P' Q' : R), P * Q = P' * Q' → P * (a * Q) * b = P' * b * (a * Q') := by
    intro a b c P Q P' Q' h; linear_combination a * b * h
  refine key _ _ 0 _ _ _ _ ?_
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Fin.lt_def] at hlm
  split_ifs <;> first | ring1 | omega

end

section
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {R R' : Type} [CommRing R] [CommRing R']

theorem map_turnMat {n : ℕ} (f : R →+* R') (ζ : R) (t : Fin n → R) (v : WildPrime D.K) :
    (turnMat D ζ t v).map f = turnMat D (f ζ) (f ∘ t) v := by
  simp only [turnMat]
  split_ifs <;>
    (ext i m; simp [Matrix.one_apply, apply_ite f, map_prod, Matrix.transpose_apply])

theorem turnMat_zero {n : ℕ} (t : Fin n → R) (v : WildPrime D.K) : turnMat D 0 t v = 1 := by
  simp only [turnMat]
  split_ifs <;>
    (ext i m; simp [Matrix.transpose_apply])

theorem turnMat_of_notMem {n : ℕ} (ζ : R) (t : Fin n → R) {v : WildPrime D.K} (h : v ∉ DistinguishedWildPrimes D) :
    turnMat D ζ t v = 1 := by
  simp [turnMat, h]

theorem isUni_turnMat {n : ℕ} (ζ : R) (t : Fin n → R) (v : WildPrime D.K) :
    IsUni (!up v.1) (turnMat D ζ t v) := by
  refine ⟨fun i m h => ?_, fun i => ?_⟩
  · have hne : i ≠ m := by
      rintro rfl
      cases h' : up v.1 <;> simp [Out, h'] at h
    simp only [turnMat]
    split_ifs with h1 h2
    · simp only [Out, h2, Bool.not_true, Bool.false_eq_true, if_false, Fin.lt_def] at h
      simp only [Matrix.add_apply, Matrix.one_apply_ne hne, Matrix.of_apply, zero_add]
      rw [if_neg (by omega)]
    · simp only [Out, Bool.eq_false_iff.2 h2, Bool.not_false, if_true, Fin.lt_def] at h
      simp only [Matrix.add_apply, Matrix.one_apply_ne hne, Matrix.transpose_apply, Matrix.of_apply, zero_add]
      rw [if_neg (by omega)]
    · simp [Matrix.one_apply_ne hne]
  · simp only [turnMat]
    split_ifs <;>
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.zero_apply, Matrix.transpose_apply, Matrix.of_apply, add_zero]
    all_goals rw [if_neg (by omega), add_zero]

structure TiedMat {k : ℕ} (u : Bool) (y : Mat (k + k + 1) R) : Prop where
  tri : ∀ i m, Out u i m → y i m = 0
  cut : ∀ i m : Fin (k + k + 1 + 1), (i.1 ≤ k ↔ k < m.1) → y i m = 0
  tie : ∀ i m i' m' : Fin (k + k + 1 + 1), i'.1 = i.1 + (k + 1) → m'.1 = m.1 + (k + 1) → y i m = y i' m'

theorem omul_turnMat_comm {k : ℕ} (ζ : R) (t : Fin (k + k + 1) → R) {v : WildPrime D.K} {y : Mat (k + k + 1) R}
    (hy : TiedMat (up v.1) y) : triangularAlgebraMul t (turnMat D ζ t v) y = triangularAlgebraMul t y (turnMat D ζ t v) := by
  simp only [turnMat]
  rw [add_orderMul, orderMul_add, one_orderMul, orderMul_one]
  congr 1
  have hk : (k + k + 1) / 2 + 1 = k + 1 := by omega
  split_ifs with h1 h2
  · refine omul_comm_of_tied_triangular t ζ _ y (fun i m => ?_) (fun i m h => hy.tri i m (by simp [Out, h2, h]))
      hy.cut hy.tie
    simp only [Matrix.of_apply, hk]
  · refine Matrix.transpose_injective ?_
    rw [orderMul_transpose, orderMul_transpose, Matrix.transpose_transpose]
    refine (omul_comm_of_tied_triangular t ζ _ _ (fun i m => ?_) (fun i m h => ?_) (fun i m h => ?_)
      (fun i m i' m' h h' => ?_)).symm
    · simp only [Matrix.of_apply, hk]
    · exact hy.tri m i (by simp [Out, Bool.eq_false_iff.2 h2, h])
    · exact hy.cut m i (by omega)
    · exact hy.tie m i m' i' h' h
  · simp

theorem gmul_turnMat_comm {k : ℕ} (ζ : R) (t : Fin (k + k + 1) → R) {v : WildPrime D.K} {g : El (k + k + 1) R}
    (hg : TiedMat (up v.1) g.y) :
    groupLaw₂ t g ⟨turnMat D ζ t v, 0⟩ = groupLaw₂ t ⟨turnMat D ζ t v, 0⟩ g := by
  let f : MvPolynomial R ℤ →+* R := MvPolynomial.counit R
  let s : R → MvPolynomial R ℤ := fun r => if r = 0 then 0 else MvPolynomial.X r
  have hs : ∀ r, f (s r) = r := fun r => by
    by_cases h : r = 0 <;> simp [f, s, h]
  have hX : ∀ r, f (MvPolynomial.X r) = r := fun r => by simp [f]
  let t' : Fin (k + k + 1) → MvPolynomial R ℤ := fun j => MvPolynomial.X (t j)
  let g' : El (k + k + 1) (MvPolynomial R ℤ) := ⟨g.y.map s, fun j => MvPolynomial.X (g.e j)⟩
  let M' : El (k + k + 1) (MvPolynomial R ℤ) := ⟨turnMat D (MvPolynomial.X ζ) t' v, 0⟩
  have hg' : TiedMat (up v.1) g'.y :=
    ⟨fun i m h => by simp [g', s, hg.tri i m h], fun i m h => by simp [g', s, hg.cut i m h],
      fun i m i' m' h h' => by simp [g', hg.tie i m i' m' h h']⟩
  have e : groupLaw₂ t' g' M' = groupLaw₂ t' M' g' :=
    El.ext_a t' (fun j => MvPolynomial.X_ne_zero _) (omul_turnMat_comm _ _ hg').symm
      (fun j => by rw [a_groupMul, a_groupMul, mul_comm])
  have hg0 : g'.map f = g := El.ext (by ext i m; simp [g', hs]) (funext fun j => by simp [g', hX])
  have ht : f ∘ t' = t := funext fun j => hX _
  have hM : M'.map f = ⟨turnMat D ζ t v, 0⟩ :=
    El.ext (by simp [M', map_turnMat, ht, hX]) (funext fun j => by simp [M'])
  have := congrArg (El.map f) e
  rwa [map_groupMul, map_groupMul, hg0, hM, ht] at this

end

theorem uconj_eq_self {n : ℕ} {R : Type} [CommRing R] {t : Fin n → R} {u : Bool} {k : Mat n R}
    (hk : IsUni u k) {g : El n R} (h : groupLaw₂ t g ⟨k, 0⟩ = groupLaw₂ t ⟨k, 0⟩ g) : unipotentConj t k g = g := by
  rw [unipotentConj, groupMul_assoc, h, ← groupMul_assoc, (hk.uinv t).2.1, one_groupMul]

theorem eq_uconj_self {n : ℕ} {R : Type} [CommRing R] {t : Fin n → R} {u : Bool} {k : Mat n R}
    (hk : IsUni u k) {g : El n R}
    (h : groupLaw₂ t (unipotentConj t k g) ⟨k, 0⟩ = groupLaw₂ t ⟨k, 0⟩ (unipotentConj t k g)) : unipotentConj t k g = g := by
  have h1 : groupLaw₂ t ⟨k, 0⟩ (unipotentConj t k g) = groupLaw₂ t g ⟨k, 0⟩ := by
    rw [unipotentConj, ← groupMul_assoc, ← groupMul_assoc, (hk.uinv t).2.2, one_groupMul]
  have h2 := congrArg (fun a => groupLaw₂ t a ⟨uinv t k, 0⟩) (h.trans h1)
  simpa only [groupMul_assoc, (hk.uinv t).2.2, groupMul_one] using h2

section
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [PComplete p O] {D : Setting p} {k : ℕ}
  {R : Type} [CommRing R] [Algebra O R]

def Holds (𝔠 : Cond D.K) (P : Loc D.K (k + k + 1) R) : Prop := ∀ r, 𝔠.Eqn O P r → r = 0

theorem sh_val {n m : ℕ} (c : ℕ) (i : Fin (m + 1)) (h : c + i.1 < n + 1) :
    (sh c i : Fin (n + 1)).1 = c + i.1 := by
  simp [sh, Fin.val_ofNat, Nat.mod_eq_of_lt h]

theorem Holds.tiedMat {𝔠 : Cond D.K} {P : Loc D.K (k + k + 1) R} (H : Holds (O := O) 𝔠 P) {v : WildPrime D.K}
    (hv : v ∈ 𝔠.tie) (g) : TiedMat (up v.1) (P.c v g).y := by
  refine ⟨fun i m h => H _ (.tri v g i m h),
    fun i m h => H _ (.half v g i m hv ⟨(k + k + 1) / 2, rfl, by omega⟩),
    fun i m i' m' h h' => ?_⟩
  have := i'.2
  have := m'.2
  let a : Fin ((k + k + 1) / 2 + 1) := ⟨i.1, by omega⟩
  let c : Fin ((k + k + 1) / 2 + 1) := ⟨m.1, by omega⟩
  have ha : a.1 = i.1 := rfl
  have hc : c.1 = m.1 := rfl
  have e1 : sh 0 a = i := Fin.ext (by rw [sh_val _ _ (by omega)]; omega)
  have e2 : sh 0 c = m := Fin.ext (by rw [sh_val _ _ (by omega)]; omega)
  have e3 : sh ((k + k + 1) / 2 + 1) a = i' := Fin.ext (by rw [sh_val _ _ (by omega)]; omega)
  have e4 : sh ((k + k + 1) / 2 + 1) c = m' := Fin.ext (by rw [sh_val _ _ (by omega)]; omega)
  simpa only [e1, e2, e3, e4, sub_eq_zero] using H _ (.tie v g a c hv)

theorem Holds.swap_eq {𝔠 : Cond D.K} {P : Loc D.K (k + k + 1) R} (H : Holds (O := O) 𝔠 P)
    (hv : 𝔠.tie = DistinguishedWildPrimes D) : P.toPar.swap D = P.toPar := by
  refine Par.ext rfl ?_
  funext v g i
  simp only [Par.swap]
  split_ifs with h
  · have hd : ∀ x, P.δ v g x = (P.c v g).y x x := fun x => (sub_eq_zero.1 (H _ (.chr v g x))).symm
    have T := H.tiedMat (hv ▸ h) g
    rw [hd, hd]
    have := i.2
    by_cases hi : i.1 ≤ k
    · exact (T.tie i i _ _ (by rw [sh_val _ _ (by omega)]; omega) (by rw [sh_val _ _ (by omega)]; omega)).symm
    · have hval : (sh ((k + k + 1) / 2 + 1) i : Fin (k + k + 1 + 1)).1 = i.1 - (k + 1) := by
        simp only [sh, Fin.val_ofNat]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      exact T.tie _ _ i i (by rw [hval]; omega) (by rw [hval]; omega)
  · rfl

def exchangeLocalData {n : ℕ} {R : Type} [CommRing R] (ζ : R) (P : Loc D.K n R) : Loc D.K n R :=
  ⟨P.toPar.swap D, P.t, fun v g => unipotentConj P.t (turnMat D ζ P.t v) (P.c v g)⟩

theorem exchangeLocalData_map {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (ζ : R) (P : Loc D.K n R) :
    (exchangeLocalData ζ P).map f = exchangeLocalData (f ζ) (P.map f) := by
  refine Loc.ext rfl rfl rfl ?_
  funext v g
  simp [exchangeLocalData, map_uconj, map_turnMat]
  rfl

theorem exchangeLocalData_eq_self {𝔠 : Cond D.K} {P : Loc D.K (k + k + 1) R} (H : Holds (O := O) 𝔠 P)
    (hv : 𝔠.tie = DistinguishedWildPrimes D) (ζ : R) : exchangeLocalData ζ P = P := by
  refine Loc.ext rfl (congrArg Par.δ (H.swap_eq hv)) rfl ?_
  funext v g
  simp only [exchangeLocalData]
  by_cases h : v ∈ DistinguishedWildPrimes D
  · exact uconj_eq_self (isUni_turnMat ζ P.t v) (gmul_turnMat_comm ζ P.t (H.tiedMat (hv ▸ h) g))
  · rw [turnMat_of_notMem ζ P.t h, one_unipotentConj]

theorem eq_exchangeLocalData_self {𝔠 : Cond D.K} {P : Loc D.K (k + k + 1) R} {ζ : R} (H : Holds (O := O) 𝔠 (exchangeLocalData ζ P))
    (hv : 𝔠.tie = DistinguishedWildPrimes D) : exchangeLocalData ζ P = P := by
  have hs := H.swap_eq hv
  refine Loc.ext rfl ?_ rfl ?_
  · funext v g i
    have e : ∀ x, (exchangeLocalData ζ P).δ v g (if v ∈ DistinguishedWildPrimes D then sh ((k + k + 1) / 2 + 1) x else x) = (exchangeLocalData ζ P).δ v g x :=
      fun x => congrFun (congrFun (congrFun (congrArg Par.δ hs) v) g) x
    rw [← e i]
    simp only [exchangeLocalData, Par.swap]
    split_ifs with h
    · congr 1
      have := i.2
      apply Fin.ext
      simp only [sh, Fin.val_ofNat]
      rw [Nat.add_mod_mod, ← add_assoc, show (k + k + 1) / 2 + 1 + ((k + k + 1) / 2 + 1) = k + k + 1 + 1 by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt this]
    · rfl
  · funext v g
    by_cases h : v ∈ DistinguishedWildPrimes D
    · exact eq_uconj_self (isUni_turnMat ζ P.t v) (gmul_turnMat_comm ζ P.t (H.tiedMat (hv ▸ h) g))
    · simp only [exchangeLocalData]
      rw [turnMat_of_notMem ζ P.t h, one_unipotentConj]

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {k : ℕ}
  {R : Type} [CommRing R] [Algebra O R]

theorem holds_of_le {n : ℕ} {𝔠 : Cond D.K} {P : Loc D.K n R} {J : Ideal R} (h : 𝔠.ideal O P ≤ J) :
    𝔠.ideal O (P.map (Ideal.Quotient.mkₐ O J)) = ⊥ := by
  rw [← Cond.map_ideal 𝔠 P (Ideal.Quotient.mkₐ O J)]
  rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
  intro r hr
  simpa [Ideal.Quotient.eq_zero_iff_mem] using h hr

theorem holds_map {𝔠 : Cond D.K} {P : Loc D.K (k + k + 1) R} {J : Ideal R} (h : 𝔠.ideal O P ≤ J) :
    Holds (O := O) 𝔠 (P.map (Ideal.Quotient.mkₐ O J)) := fun r hr => by
  have : r ∈ 𝔠.ideal O (P.map (Ideal.Quotient.mkₐ O J)) := Ideal.subset_span hr
  rwa [holds_of_le h, Ideal.mem_bot] at this

theorem ideal_exchangeLocalData {𝔠 : Cond D.K} (hv : 𝔠.tie = DistinguishedWildPrimes D) (ζ : R) (P : Loc D.K (k + k + 1) R) :
    𝔠.ideal O (exchangeLocalData ζ P) = 𝔠.ideal O P := by
  have key : ∀ (J : Ideal R) (A B : Loc D.K (k + k + 1) R), 𝔠.ideal O A ≤ J →
      A.map (Ideal.Quotient.mkₐ O J) = B.map (Ideal.Quotient.mkₐ O J) → 𝔠.ideal O B ≤ J := by
    intro J A B hA e r hr
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mkₐ O J) hr
    rw [Cond.map_ideal, ← e, holds_of_le hA, Ideal.mem_bot] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  refine le_antisymm (key _ P _ le_rfl ?_) (key _ (exchangeLocalData ζ P) _ le_rfl ?_)
  · have := exchangeLocalData_eq_self (holds_map (le_refl (𝔠.ideal O P))) hv (Ideal.Quotient.mkₐ O (𝔠.ideal O P) ζ)
    exact this.symm.trans (exchangeLocalData_map (Ideal.Quotient.mkₐ O (𝔠.ideal O P)).toRingHom ζ P).symm
  · have e := exchangeLocalData_map (Ideal.Quotient.mkₐ O (𝔠.ideal O (exchangeLocalData ζ P))).toRingHom ζ P
    have H := holds_map (le_refl (𝔠.ideal O (exchangeLocalData ζ P)))
    exact e.trans (eq_exchangeLocalData_self (ζ := Ideal.Quotient.mkₐ O (𝔠.ideal O (exchangeLocalData ζ P)) ζ) (e ▸ H) hv)

end

theorem co_map {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {E : ImagQuad p} {F : Fld E} {n : ℕ}
    {B : Type} [CommRing B] (f : 𝒰 O F n →+* B) (a : SCo F n) :
    ((uS O F n).map f).co a = f (Ser.X O a) := by
  rw [uS, Rep.sol_map_of, Rep.sol_co_of]

theorem comap_sat {R : Type} [CommRing R] {F : Type} [FunLike F R R] [RingHomClass F R R] (f : F)
    (hf : Function.Bijective f) (I q : Ideal R) :
    (ArtinAllFields.EF.sat I q).comap f = ArtinAllFields.EF.sat (I.comap f) (q.comap f) := by
  have e : (ArtinAllFields.EF.sat (I.comap f) (q.comap f)).map f = ArtinAllFields.EF.sat I q := by
    rw [ArtinAllFields.EF.sat, Ideal.map_span, ArtinAllFields.EF.sat]
    congr 1
    ext r
    constructor
    · rintro ⟨r, ⟨u, hu, hr⟩, rfl⟩
      exact ⟨f u, hu, by rw [← map_mul]; exact hr⟩
    · rintro ⟨u, hu, hr⟩
      obtain ⟨u, rfl⟩ := hf.2 u
      obtain ⟨r, rfl⟩ := hf.2 r
      exact ⟨r, ⟨u, hu, by rw [Ideal.mem_comap, map_mul]; exact hr⟩, rfl⟩
  rw [← e, Ideal.comap_map_of_bijective f hf]

section
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {k b : ℕ}
  {S : D.K.Lev} {𝔶 : Ideal (𝒰 O D.K (k + k + 1))}

theorem sol_ext {n : ℕ} {R : Type} {P Q : Sol D.K n R} (h : P.toLoc = Q.toLoc) (hx : P.x = Q.x) (hη : P.η = Q.η)
    (hj : P.j = Q.j) : P = Q := by
  cases P; cases Q; simp_all

theorem turn_map_eq {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {ζ : R} (P : Sol D.K n R) (q : R →+* R')
    (hq : q ζ = 0) (h : exchangeLocalData (q ζ) (P.toLoc.map q) = P.toLoc.map q) : (P.turn D ζ).map q = P.map q := by
  refine sol_ext ((exchangeLocalData_map q ζ P.toLoc).trans h) rfl rfl ?_
  funext v
  simp only [Sol.map_j, Sol.turn, map_groupMul]
  rw [show El.map q ⟨turnMat D ζ P.t v, 0⟩ = 1 from
    El.ext (by simp [map_turnMat, hq, turnMat_zero]) (funext fun _ => by simp), groupMul_one]

theorem turn_sub_mem {f : 𝒰 O D.K (k + k + 1) →ₐ[O] 𝒰 O D.K (k + k + 1)} {ζ : 𝒰 O D.K (k + k + 1)}
    (hf : (uS O D.K (k + k + 1)).map f = (uS O D.K (k + k + 1)).turn D ζ) {𝔠 : Cond D.K} (hv : 𝔠.tie = DistinguishedWildPrimes D)
    {J : Ideal (𝒰 O D.K (k + k + 1))} (hJ : 𝔠.ideal O (uS O D.K (k + k + 1)).toLoc ≤ J) (hζ : ζ ∈ J) (r) :
    f r - r ∈ J := by
  refine Ser.sub_mem f (AlgHom.id O _) (fun a => ?_) r
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  let q : 𝒰 O D.K (k + k + 1) →+* 𝒰 O D.K (k + k + 1) ⧸ J := Ideal.Quotient.mk J
  have e := turn_map_eq (uS O D.K (k + k + 1)) q (Ideal.Quotient.eq_zero_iff_mem.2 hζ)
    (exchangeLocalData_eq_self (holds_map hJ) hv (q ζ))
  have h1 : ((uS O D.K (k + k + 1)).map f).map q = (uS O D.K (k + k + 1)).map (q.comp f.toRingHom) := rfl
  exact (co_map (q.comp f.toRingHom) a).symm.trans
    ((congrArg (fun P => Sol.co P a) (h1.symm.trans ((congrArg (Sol.map q) hf).trans e))).trans (co_map q a))

theorem tied_std (h : b + 2 * D.b ≤ k) : (tied D b).Std (k + k + 1) b :=
  ⟨fun _ _ _ => rfl, fun _ hv => ⟨hv, ⟨k, by omega⟩, id, Or.inl (by omega)⟩⟩

theorem tied_nice (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ k) :
    Nice ((tied D b).all O (k + k + 1) S) ((tied D b).locus 𝔶 S) 𝔶 :=
  U.nice (U.at_of_std (tied_std h))

theorem ideal_le_tied (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ k) :
    (tied D b).ideal O (uS O D.K (k + k + 1)).toLoc ≤ (tied D b).locus 𝔶 S :=
  le_sup_right.trans (tied_nice U h).ge

theorem p_mem_base {n : ℕ} {𝔷 : Ideal (𝒰 O D.K n)} (U : IsUnobstructed₃ 𝔷 S) : (p : 𝒰 O D.K n) ∈ 𝔷 := by
  refine U.ge (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ?_)))
  rw [← map_natCast (algebraMap O (𝒰 O D.K n)) p]
  refine Cond.Eqn.modp (p : O) trivial ?_
  exact (IsLocalRing.mem_maximalIdeal _).1 IsScal.p_mem

theorem blk_le_tied (U : IsUnobstructed₃ 𝔶 S) (h : (tied D b).Std (k + k + 1) b) :
    (blk D b).locus 𝔶 S ≤ (tied D b).locus 𝔶 S := by
  refine locus_mono (Ideal.span_mono ?_) le_rfl U U
    (Cond.Std.valid (b := b) ⟨fun _ _ _ => rfl, fun _ m => absurd m (Set.notMem_empty _)⟩) (U.at_of_std h)
  intro r hr
  cases hr with
  | w => exact .w
  | tri v g i m h => exact .tri v g i m h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i m h h' => exact .wt v g i m h h'
  | zero j h => exact .zero j h
  | cut v g i m h => exact .cut v g i m h
  | half v g i m h => exact absurd h (Set.notMem_empty v)
  | tie v g i m h => exact absurd h (Set.notMem_empty v)
  | modp a h => exact h.elim

theorem blk_le_tied' (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ k) : (blk D (k + 1 + b)).locus 𝔶 S ≤ (tied D b).locus 𝔶 S := by
  have e := (tied_eq (𝔶 := 𝔶) (S := S) (b := b) (j := 0) ⟨k, by omega⟩ (by omega)).1
  rw [show (k + k + 1) / 2 = k by omega] at e
  exact (blk_le_tied U ⟨fun _ _ _ => rfl, fun _ hv => ⟨hv, ⟨k, by omega⟩, id, Or.inr (by omega)⟩⟩).trans e.le

theorem mem_of_forall_pow {R : Type} [CommRing R] {L 𝔷 : Ideal R} (hL : ArtinSoluble.CA.IsCNL (R ⧸ L)) (hy : 𝔷 ≠ ⊤)
    (l : L ≤ 𝔷) {a x : R} (ha : a ∈ 𝔷) (hx : ∀ e : ℕ, x ∈ L ⊔ Ideal.span {a ^ (e + 1)}) : x ∈ L := by
  have := hL
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing (𝔷.map (Ideal.Quotient.mk L)) ?_, Ideal.mem_iInf]
  · rintro (_ | e)
    · simp
    · obtain ⟨y, hy', z, hz, rfl⟩ := Submodule.mem_sup.1 (hx e)
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hz
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hy', zero_add, map_mul, map_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ ha) _)
  · intro h'
    refine hy (eq_top_iff.2 fun r _ => ?_)
    have hr : r ∈ (𝔷.map (Ideal.Quotient.mk L)).comap (Ideal.Quotient.mk L) := by rw [h']; trivial
    rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker, Ideal.mk_ker,
      sup_eq_left.2 l] at hr

end

end ArtinAllFieldsProofs.TurnFixesTiedData
