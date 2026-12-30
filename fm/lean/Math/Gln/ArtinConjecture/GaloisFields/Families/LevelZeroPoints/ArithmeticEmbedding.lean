import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.ArithmeticCharacterValues
set_option autoImplicit false
open Filter Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArithmeticCharacterValues
open ArtinGalois.Fam ArtinGaloisProofs.ComplexRankBound ArtinGaloisProofs.GroupRingAugmentation₂ ArtinGaloisProofs.h0lvl0n
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem exists_f0 (χ : Arith D) (hδ : χ.δ = 1) {fS : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hS : EvSr χ fS) :
    ∃ f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p, EvS χ 0 f0 := by
  let F : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0) →+* Ql B.p := MonoidAlgebra.liftNCRingHom (fS.comp (inW D c))
    (1 : DiamondGroupModPow D 0 →* Ql B.p) fun _ _ => Commute.one_right _
  refine ⟨(show LevelWeightDiamondAlgebra D c 0 →+* Ql B.p from F), ?_, fun d => ?_⟩
  · have e : (show LevelWeightDiamondAlgebra D c 0 →+* Ql B.p from F).comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0)) = fS.comp (inW D c) := by
      ext a
      show F (algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0)) a) = _
      simp [F, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC_single]
    exact e.symm ▸ extW_comp_inW₂ χ hδ hS
  · show F (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0) d) = _
    simp [F, hδ, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC_single]

set_option maxHeartbeats 400000 in
theorem lim_eval (χ : Arith D) (hδ : χ.δ = 1) {fS : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hS : EvSr χ fS)
    (x : ℕ → WeightDiamondIwasawaAlgebra D c) (y : WeightDiamondIwasawaAlgebra D c) (h : IsIwasawaUltralimit B.p x y) : Tendsto (fun n => fS (x n)) NatHyperfilter₂ (𝓝 (fS y)) := by
  obtain ⟨U1, hU1⟩ := hS.2.2 1
  have ha : ∀ a : c.O, ‖(a : Ql B.p)‖ ≤ 1 := fun a => ((Oof_mem c).1 a.2).2
  have ev : ∀ (a : c.O) (g : WeightGroup D × Dg D),
      fS (algebraMap c.O _ a * ArtinSoluble.Iwasawa.of c.O g) = (a : Ql B.p) * χ.μ g.1 := fun a g =>
    (map_mul fS _ _).trans (congrArg₂ (· * ·) (hS.1 a) ((hS.2.1 g).trans (by simp [hδ])))
  have hn : ∀ a g, ‖fS (algebraMap c.O _ a * ArtinSoluble.Iwasawa.of c.O g)‖ ≤ 1 := fun a g => by
    rw [ev, norm_mul, mu_norm χ g.1, mul_one]; exact ha a
  have hq : ((B.p : ℝ)⁻¹) ^ 1 ≤ 1 := by rw [pow_one]; exact inv_prime_lt_one₇.le
  have h1 : ∀ z : WeightDiamondIwasawaAlgebra D c, ‖fS z‖ ≤ 1 := fun z =>
    (gen_le fS (Oof B c.Ep).subtype U1 _ 1 hU1 hq hq hn
      (fun a g => le_trans (norm_sub_le_max_of_ultrametric₄ _ _) (max_le (hn a g) (ha a))) z).1
  exact lim_gen fS h1 hS.2.2 x y h

set_option maxHeartbeats 400000 in
theorem tend_y (χ : Arith D) (hδ : χ.δ = 1) {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (hf : EvS χ 0 f0)
    {y : bT D c →+* Ql B.p} (hy : LiesOverCharacter χ y) (s : ∀ n, LevelWeightDiamondAlgebra D c n) :
    Tendsto (fun n => f0 (sn0 n (s n))) NatHyperfilter₂ (𝓝 (y fun n => algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (s n))) := by
  obtain ⟨fS, hS, hl⟩ := hy
  obtain ⟨x, hx⟩ := exists_lim (B := B) (c := c) (G := WeightGroup D × Dg D) fun n => liftLevelToIwasawa D c (s n)
  have h := hl (show bS D c from s) x hx
  refine Tendsto.congr (fun n => apply_liftS_eq_apply_sn0 χ hδ hS hf n (s n)) ?_
  have e : (y fun n => algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (s n)) = fS x := h
  rw [e]
  exact lim_eval χ hδ hS _ x hx

set_option maxHeartbeats 800000 in
theorem main (h52 : LevelZeroDirectSummand) (W0 : BasicWeightData D) (hok : D.SatisfiesStandingConditions) (C : Cx D c (RamifiedHeckeFunction D c W0)) (hC : C.Spec2 W0)
    (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (y : bT D c →+* Ql B.p) (hδ : χ.δ = 1)
    (hf : EvS χ 0 f0) (hyo : LiesOverCharacter χ y) (i : ℕ) :
    ∃ ι, IsLevelZeroEmbedding y f0 C.rk C.d C.opT i ι := by
  obtain ⟨hK, ρ, hρ0, hρ1, hρ⟩ := f0_bounds χ hf
  have hb : ∀ x, ‖f0 x‖ ≤ 1 := fun x => (hK x).2
  have hy := tend_y χ hδ hf hyo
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
  choose Il _ hIl' using fun a b => exists_tendsto_ultrafilter_of_isCompact (isCompact_arithmeticValueRing χ) (fun n => S.LimitSummandMap n i a b) (fun n => hin n a b)
  have hIl : Tendsto (fun n => S.LimitSummandMap n i) NatHyperfilter₂ (𝓝 (Matrix.of Il)) :=
    tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => hIl' a b
  have hz : ∀ x : Fin (S.r i) → Ql B.p, x ∈ CyclesAtPoint₂ y C.rk C.d i → S.dY i *ᵥ x = 0 := fun x hx => hx
  have hB0 : bd S.d0 i = B0 f0 C.rk C.d i := by cases i <;> rfl
  have hBy : bd S.dY i = BoundariesAtPoint₂ y C.rk C.d i := by cases i <;> rfl
  refine ⟨(Matrix.of Il).mulVecLin, fun x hx => S.cyc hIl x (hz x hx), fun x hx => ?_, fun x hx h => ?_, ?_⟩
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

end ArtinGaloisProofs.ArithmeticCharacterValues
