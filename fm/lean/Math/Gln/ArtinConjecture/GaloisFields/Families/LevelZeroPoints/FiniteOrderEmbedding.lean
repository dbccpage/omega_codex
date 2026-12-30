import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.IwasawaAlgebraLimits
import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.UltrafilterLimitOfSummands
set_option autoImplicit false
open Filter Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.h0lvl0n
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

section pad
variable {L : Type} [NormedField L]

theorem E_mul {r m k : ℕ} (X : Matrix (Fin m) (Fin k) L) (a : Fin r) (b : Fin k) :
    (E (L := L) r m * X) a b = if h : a.val < m then X ⟨a, h⟩ b else 0 := by
  simp only [Matrix.mul_apply, E, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨a, h⟩ : Fin m)]
    · simp
    · intro x _ hx; exact if_neg fun e => hx (Fin.ext e.symm)
    · simp
  · exact Finset.sum_eq_zero fun x _ => if_neg fun e => h (by rw [e]; exact x.2)

theorem mul_E {r m k : ℕ} (X : Matrix (Fin m) (Fin k) L) (a : Fin m) (b : Fin r) :
    (X * E (L := L) k r) a b = if h : b.val < k then X a ⟨b, h⟩ else 0 := by
  simp only [Matrix.mul_apply, E, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨b, h⟩ : Fin k)]
    · simp
    · intro x _ hx; exact if_neg fun e => hx (Fin.ext e)
    · simp
  · exact Finset.sum_eq_zero fun x _ => if_neg fun e => h (by rw [← e]; exact x.2)

end pad

theorem ev_const (R : ℕ) (f : ℕ → ℕ) (h : ∀ n, f n ≤ R) : ∃ v, ∀ᶠ n in NatHyperfilter₂, f n = v := by
  by_contra hc
  push Not at hc
  have h1 : ∀ᶠ n in NatHyperfilter₂, ∀ v : Fin (R + 1), f n ≠ v :=
    eventually_all.2 fun v => hc v
  obtain ⟨n, hn⟩ := h1.exists
  exact hn ⟨f n, Nat.lt_succ_of_le (h n)⟩ rfl

section point
variable {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} {y : bT D c →+* Ql B.p}
  (hy : ∀ s : ∀ n, LevelWeightDiamondAlgebra D c n, Tendsto (fun n => f0 (sn0 n (s n))) NatHyperfilter₂ (𝓝 (y fun n => algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (s n))))
include hy

theorem ind_eval (A : Set ℕ) :
    ((∀ᶠ n in NatHyperfilter₂, n ∈ A) → y (ind A) = 1) ∧ ((∀ᶠ n in NatHyperfilter₂, n ∉ A) → y (ind A) = 0) := by
  have e : (ind A) = (show bT D c from fun n => algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (if n ∈ A then 1 else 0)) := by
    funext n
    by_cases h : n ∈ A <;> simp [ind, h]
  rw [e]
  refine ⟨fun h => tendsto_nhds_unique (hy _) (tendsto_const_nhds.congr' (h.mono fun n hn => ?_)),
    fun h => tendsto_nhds_unique (hy _) (tendsto_const_nhds.congr' (h.mono fun n hn => ?_))⟩
  · simp [hn]
  · simp [hn]

theorem eventually_eq_rankAtPoint (rk : ℕ → ℕ) (R : ℕ) (h : ∀ n, rk n ≤ R) : ∀ᶠ n in NatHyperfilter₂, rk n = rankAtPoint y rk := by
  obtain ⟨v, hv⟩ := ev_const R rk h
  have hex : ∃ r, y (ind {n | rk n = r}) = 1 := ⟨v, (ind_eval hy _).1 hv⟩
  have : rankAtPoint y rk = v := by
    rw [rankAtPoint, dif_pos hex]
    by_contra hne
    have h0 := (ind_eval hy {n | rk n = Nat.find hex}).2 (hv.mono fun n hn hn' => hne (hn'.symm.trans hn))
    exact zero_ne_one (h0.symm.trans (Nat.find_spec hex))
  rw [this]; exact hv

theorem tendsto_matY {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    Tendsto (fun n => E (L := Ql B.p) (rankAtPoint y rk') (rk' n) * (M n).map (f0.comp (sn0 n)) * E (L := Ql B.p) (rk n) (rankAtPoint y rk)) NatHyperfilter₂
      (𝓝 (matrixFamilyAtPoint y M)) := by
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  let s : ∀ n, LevelWeightDiamondAlgebra D c n := fun n => if h : a.val < rk' n ∧ b.val < rk n then M n ⟨a, h.1⟩ ⟨b, h.2⟩ else 0
  have e : matrixFamilyAtPoint y M a b = y (fun n => algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (s n)) := by
    simp only [matrixFamilyAtPoint]
    congr 1
    funext n
    simp only [s]
    split_ifs <;> simp
  rw [e]
  refine (hy s).congr fun n => ?_
  rw [mul_E]
  simp only [s]
  by_cases h1 : a.val < rk' n <;> by_cases h2 : b.val < rk n <;> simp [h1, h2, E_mul]

end point

theorem entries_small_of_congruent {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} {ρ : ℝ} {n : ℕ} (hρ : ∀ x ∈ aI D c n, ‖f0 x‖ ≤ ρ ^ n) {m k : ℕ}
    {X Y : Matrix (Fin m) (Fin k) (LevelWeightDiamondAlgebra D c 0)} (h : Cong (aI D c n) X Y) : HasEntriesBoundedBy₃ (ρ ^ n) (X.map f0 - Y.map f0) := fun a b => by
  rw [Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply, ← map_sub]
  exact hρ _ (h a b)

theorem AH_pow_map_of_CH {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (hb : ∀ x, ‖f0 x‖ ≤ 1) {ρ : ℝ} {n : ℕ}
    (hρ : ∀ x ∈ aI D c n, ‖f0 x‖ ≤ ρ ^ n) {rk rk' : ℕ → ℕ}
    {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) (LevelWeightDiamondAlgebra D c 0)}
    {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) (LevelWeightDiamondAlgebra D c 0)}
    {f g : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) (LevelWeightDiamondAlgebra D c 0)} (h : CongruentUpToHomotopy (aI D c n) d d' f g) :
    ApproxHomotopic (ρ ^ n) (fun i => (d i).map f0) (fun i => (d' i).map f0) (fun i => (f i).map f0) (fun i => (g i).map f0) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨fun i => (K i).map f0, fun i a b => hb _, fun i => ?_⟩
  have := entries_small_of_congruent hρ (hK i)
  simpa only [Matrix.map_sub _ (map_sub f0), Matrix.map_add _ (map_add f0), homotopyTerm_map, Matrix.map_mul] using this

set_option maxHeartbeats 800000 in
theorem main (h52 : LevelZeroDirectSummand) (W0 : BasicWeightData D) (hok : D.SatisfiesStandingConditions) (C : Cx D c (RamifiedHeckeFunction D c W0)) (hC : C.Spec2 W0)
    (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (y : bT D c →+* Ql B.p) (hμ : IsOfFinOrder χ.μ) (hδ : χ.δ = 1)
    (hf : EvS χ 0 f0) (hyo : LiesOverCharacter χ y) (i : ℕ) :
    ∃ ι, IsLevelZeroEmbedding y f0 C.rk C.d C.opT i ι ∧
      (∀ (h : RamifiedHeckeFunction D c W0), ∀ x ∈ C.CyclesAtPoint y i, ι (C.hY y h i *ᵥ x) - (C.opH 0 h i).map f0 *ᵥ ι x ∈ B0 f0 C.rk C.d i) ∧
      ∀ g, GalK D g → ∀ x ∈ C.CyclesAtPoint y i, ι (C.galoisMatrixAtPoint y g i *ᵥ x) - (C.opG 0 g i).map f0 *ᵥ ι x ∈ B0 f0 C.rk C.d i := by
  obtain ⟨hK, ρ, hρ0, hρ1, hρ⟩ := f0_bounds χ hμ hf
  have hb : ∀ x, ‖f0 x‖ ≤ 1 := fun x => (hK x).2
  have hy := tend_y χ hμ hδ hf hyo
  have lev := fun n => level h52 W0 hok.2 hok.1 C hC n (aI D c n) (Ideal.mem_sup_left (Ideal.subset_span rfl))
    ⟨n, le_sup_right⟩
  choose I P hI hP hPI hT hH hG using lev
  let S : Dat (Ql B.p) :=
    { R := C.rk 0
      d0 := fun j => (C.d 0 j).map f0
      rk := C.rk
      d := fun n j => ((C.d n j).map (sn0 n)).map f0
      r := fun j => rankAtPoint y (fun n => C.rk n j)
      dY := fun j => matrixFamilyAtPoint y (fun n => C.d n j)
      ρ := ρ
      h0 := hρ0
      h1 := hρ1
      hr := fun j => eventually_eq_rankAtPoint hy _ _ fun n => ArtinGaloisProofs.ComplexRankBound.rk_le h52 W0 hok.2 hok.1 C hC n j
      hdY := fun j => by
        simpa only [Matrix.map_map, RingHom.coe_comp] using tendsto_matY hy (fun n => C.d n j)
      I := fun n j => (I n j).map f0
      P := fun n j => (P n j).map f0
      nI := fun n j a b => hb _
      nP := fun n j a b => hb _
      nd := fun n j a b => hb _
      cI := fun n j => by simpa only [Matrix.map_mul] using entries_small_of_congruent (hρ n) (hI n j)
      approxChainMap := fun n j => by simpa only [Matrix.map_mul] using entries_small_of_congruent (hρ n) (hP n j)
      hPI := fun n => by
        have h := AH_pow_map_of_CH hb (hρ n) (hPI n)
        simp only [Matrix.map_mul, Pi.one_apply, Matrix.map_one _ (map_zero f0) (map_one f0)] at h
        exact h }
  have hin : ∀ n a b, S.LimitSummandMap n i a b ∈ (CharacterValueRing c χ : Set (Ql B.p)) := by
    intro n a b
    simp only [Dat.LimitSummandMap]
    rw [mul_E]
    split
    · exact hK _
    · exact zero_mem _
  choose Il _ hIl' using fun a b => exists_tendsto_ultrafilter_of_isCompact (isCompact_characterValueRing χ hμ) (fun n => S.LimitSummandMap n i a b) (fun n => hin n a b)
  have hIl : Tendsto (fun n => S.LimitSummandMap n i) NatHyperfilter₂ (𝓝 (Matrix.of Il)) :=
    tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => hIl' a b
  have hz : ∀ x : Fin (S.r i) → Ql B.p, x ∈ CyclesAtPoint₂ y C.rk C.d i → S.dY i *ᵥ x = 0 := fun x hx => hx
  have hB0 : bd S.d0 i = B0 f0 C.rk C.d i := by cases i <;> rfl
  have hBy : bd S.dY i = BoundariesAtPoint₂ y C.rk C.d i := by cases i <;> rfl
  refine ⟨(Matrix.of Il).mulVecLin, ⟨fun x hx => S.cyc hIl x (hz x hx), fun x hx => ?_, fun x hx h => ?_, ?_⟩, ?_, ?_⟩
  · rw [← hB0]; exact S.bdry hIl x (hBy ▸ hx)
  · rw [← hBy]; exact S.inj hIl x (hz x hx) (hB0 ▸ h)
  · intro t t0 ht x hx
    obtain ⟨b, hb1, hb2⟩ := S.op hIl (fun n k => ((C.opT n (t.at n) k).map (sn0 n)).map f0)
      (fun n k => (C.opT 0 (t0 n) k).map f0) (fun n k a b => hb _)
      (Xl := matrixFamilyAtPoint y fun n => C.opT n (t.at n) i)
      (by simpa only [Matrix.map_map, RingHom.coe_comp] using tendsto_matY hy (fun n => C.opT n (t.at n) i))
      (fun n => by
        have h := AH_pow_map_of_CH hb (hρ n) (hT n _ _ (ht n))
        simp only [Matrix.map_mul] at h
        exact h) x (hz x hx)
    exact ⟨b, fun n => hB0 ▸ hb1 n, hb2⟩
  · intro h x hx
    rw [← hB0]
    exact S.op_const hIl (fun n k => ((C.opH n h k).map (sn0 n)).map f0) (fun k => (C.opH 0 h k).map f0)
      (fun k a b => hb _) (Xl := C.hY y h i)
      (by have e := tendsto_matY hy (fun n => C.opH n h i); simp only [Matrix.map_map, RingHom.coe_comp] at e ⊢; exact e)
      (fun n => by
        have e := AH_pow_map_of_CH hb (hρ n) (hH n h)
        simp only [Matrix.map_mul] at e
        exact e) x (hz x hx)
  · intro g hg x hx
    rw [← hB0]
    exact S.op_const hIl (fun n k => ((C.opG n g k).map (sn0 n)).map f0) (fun k => (C.opG 0 g k).map f0)
      (fun k a b => hb _) (Xl := C.galoisMatrixAtPoint y g i)
      (by have e := tendsto_matY hy (fun n => C.opG n g i); simp only [Matrix.map_map, RingHom.coe_comp] at e ⊢; exact e)
      (fun n => by
        have e := AH_pow_map_of_CH hb (hρ n) (hG n g hg)
        simp only [Matrix.map_mul] at e
        exact e) x (hz x hx)

end ArtinGaloisProofs.h0lvl0n
