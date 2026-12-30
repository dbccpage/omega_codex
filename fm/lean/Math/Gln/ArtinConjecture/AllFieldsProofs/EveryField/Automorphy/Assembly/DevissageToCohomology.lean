import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.CohomologyStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.NegativeDegreeVanishing
open ArtinAllFields.Ch ArtinAllFields.Cx
open ArtinAllFieldsProofs.EfAuto ArtinAllFieldsProofs.EfAuto.CohomologyComparison

theorem chain_eq_zero_of_neg_degree {R Γ I A : Type} [CommRing R] [AddCommGroup A] [Module R A] (Φ : Sys R Γ I A) {n : ℤ} (hn : n < 0)
    {x : Φ.Ch} (hx : x ∈ DifferentialGrading.X (M := Φ.Ch) n) : x = 0 := by
  have hx' : x ∈ AddSubgroup.closure {x : Φ.Ch | ∃ s, ∃ a ∈ Φ.sub s, (s.length : ℤ) = n + 1 ∧ Φ.of s a = x} := hx
  clear hx
  induction hx' using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨s, a, -, hl, rfl⟩ := hy
    have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs
    rw [Sys.of]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Sys.Rel.zero (Φ := Φ) [] a (Or.inl rfl)))
  | zero => rfl
  | add y z _ _ hy hz => rw [hy, hz, add_zero]
  | neg y _ hy => rw [hy, neg_zero]

theorem killsNeg {R Γ I A : Type} [CommRing R] [AddCommGroup A] [Module R A] (Φ : Sys R Γ I A)
    (F : Module.End R Φ.Ch) {n : ℤ} (hn : n < 0) : KillsChainHomology Φ F n :=
  fun x hx _ => ⟨0, by rw [chain_eq_zero_of_neg_degree Φ hn hx]; simp⟩

theorem endComm {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {ι : Type}
    (f : ι → Module.End k V) (c : Module.End k V) (hc : ∀ j, f j * c = c * f j) (T : FreeAlgebra k ι) :
    FreeAlgebra.lift k f T * c = c * FreeAlgebra.lift k f T := by
  induction T using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commutes r c
  | grade1 j => rw [FreeAlgebra.lift_ι_apply]; exact hc j
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]

theorem liftIncl {R ι A : Type} [CommRing R] [Ring A] [Algebra R A] {P : ι → Prop} (f : ι → A)
    (T : FreeAlgebra R {i // P i}) :
    FreeAlgebra.lift R f (FreeAlgebra.lift R (fun j : {i // P i} => FreeAlgebra.ι R j.1) T) =
      FreeAlgebra.lift R (fun j : {i // P i} => f j.1) T := by
  rw [← AlgHom.comp_apply]
  congr 1
  ext j
  simp

section good
variable {p : ℕ} [Fact p.Prime] {D : ArtinAllFields.EF.Setting p}

abbrev Gd (𝔫 : ArtinAllFields.EF.Sh.Num D.K) (S : D.K.Lev) (Sj : Finset (AdelicSymplecticBasics.Pl 𝔫.fld)) : Type :=
  {i : FixedTameHeckeIndex S // (ArtinAllFields.EF.Sh.FieldType₂.under 𝔫.fld i.1.1 : AdelicSymplecticBasics.Pl 𝔫.fld) ∉ Sj ∧ 1 ≤ i.2 ∧ i.2 ≤ D.N}

abbrev gv {𝔫 : ArtinAllFields.EF.Sh.Num D.K} {S : D.K.Lev} {Sj : Finset (AdelicSymplecticBasics.Pl 𝔫.fld)} (j : Gd 𝔫 S Sj) :
    AdelicSymplecticBasics.Pl 𝔫.fld :=
  ArtinAllFields.EF.Sh.FieldType₂.under 𝔫.fld j.1.1.1

abbrev gk {𝔫 : ArtinAllFields.EF.Sh.Num D.K} {S : D.K.Lev} {Sj : Finset (AdelicSymplecticBasics.Pl 𝔫.fld)} (j : Gd 𝔫 S Sj) : ℕ := j.1.2

theorem heckeIndex_sub_one_lt {𝔫 : ArtinAllFields.EF.Sh.Num D.K} {S : D.K.Lev} {Sj : Finset (AdelicSymplecticBasics.Pl 𝔫.fld)} (j : Gd 𝔫 S Sj) :
    gk j - 1 < D.N := by
  have h1 := j.2.2.1
  have h2 := j.2.2.2
  simp only [gk]
  omega

theorem psi_ι {𝔫 : ArtinAllFields.EF.Sh.Num D.K} {S : D.K.Lev} {Sj : Finset (AdelicSymplecticBasics.Pl 𝔫.fld)} (j : Gd 𝔫 S Sj) :
    psi (N := D.N) Sj (gv (𝔫 := 𝔫) (S := S) (Sj := Sj)) (gk (𝔫 := 𝔫) (S := S) (Sj := Sj)) (FreeAlgebra.ι ℂ j) =
      ((-1 : ℂ) ^ gk j * (Ideal.absNorm (gv j).asIdeal : ℂ) ^ (gk j).choose 2) •
        MvPolynomial.X (⟨gv j, j.2.1⟩, ⟨gk j - 1, heckeIndex_sub_one_lt j⟩) := by
  simp only [psi, FreeAlgebra.lift_ι_apply]
  rw [dif_pos (show gv j ∉ Sj ∧ 1 ≤ gk j ∧ gk j ≤ D.N from j.2)]

theorem scal_ne {𝔫 : ArtinAllFields.EF.Sh.Num D.K} {S : D.K.Lev} {Sj : Finset (AdelicSymplecticBasics.Pl 𝔫.fld)} (j : Gd 𝔫 S Sj) :
    ((-1 : ℂ) ^ gk j * (Ideal.absNorm (gv j).asIdeal : ℂ) ^ (gk j).choose 2) ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ ?_)
  exact Nat.cast_ne_zero.2 fun h0 => (gv j).ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
end good

open ArtinAllFields.EF in
set_option maxHeartbeats 1000000 in
theorem _root_.ArtinAllFieldsProofs.EfAuto.br.Step34J_holds : ArtinAllFieldsProofs.EfAuto.CohomologyComparison.Step34J := by
  intro hS3 hYZ hBar hDual hCoh hCoef hField hFix hFrob hSph p _ D 𝔫 V S hDeepLevelStatement 𝒱' δ x hLift hIn hδ hΨ ι K _ _ r hι hKK hRep hxr Sj hAbove hNotIso
  obtain rfl : 𝔫.fld = K := hField p D 𝔫 K hKK
  intro T J W hT hCO hAlg
  have hFix1 := hFix p D 𝔫 S hDeepLevelStatement
  have hvT : ∀ j : Gd 𝔫 S Sj, gv j ∉ T := fun j hj => hFix1.1 j.1 ((hT _).1 hj)
  obtain ⟨hVal, hs, hl, hHS⟩ := hCoef p D.N (UnderlyingNumberField 𝔫) 𝔫.X T J W (Gd 𝔫 S Sj) (gv (𝔫 := 𝔫) (S := S) (Sj := Sj)) (gk (𝔫 := 𝔫) (S := S) (Sj := Sj)) hT hCO hvT
  have hsurj : ∀ t : AutomorphicCohomology.TS Sj D.N, ∃ T' : FreeAlgebra ℂ (Gd 𝔫 S Sj), psi (N := D.N) Sj (gv (𝔫 := 𝔫) (S := S) (Sj := Sj)) (gk (𝔫 := 𝔫) (S := S) (Sj := Sj)) T' = t := by
    have hX : ∀ z : {w // w ∉ Sj} × Fin D.N, MvPolynomial.X z ∈ (psi (N := D.N) Sj (gv (𝔫 := 𝔫) (S := S) (Sj := Sj)) (gk (𝔫 := 𝔫) (S := S) (Sj := Sj))).range := by
      rintro ⟨⟨w, hw⟩, i⟩
      obtain ⟨P, hPw, hPS⟩ := hFix1.2 w (hAbove w hw)
      let j : Gd 𝔫 S Sj := ⟨(⟨P, hPS⟩, i.1 + 1), by
        refine ⟨?_, by omega, by have := i.2; omega⟩
        show (ArtinAllFields.EF.Sh.FieldType₂.under 𝔫.fld P : AdelicSymplecticBasics.Pl 𝔫.fld) ∉ Sj
        rw [hPw]; exact hw⟩
      refine (AlgHom.mem_range _).2 ⟨((-1 : ℂ) ^ gk j * (Ideal.absNorm (gv j).asIdeal : ℂ) ^ (gk j).choose 2)⁻¹ • FreeAlgebra.ι ℂ j, ?_⟩
      rw [map_smul (psi (N := D.N) Sj (gv (𝔫 := 𝔫) (S := S) (Sj := Sj)) (gk (𝔫 := 𝔫) (S := S) (Sj := Sj))), psi_ι j, smul_smul, inv_mul_cancel₀ (scal_ne j), one_smul]
      congr 1
      exact Prod.ext (Subtype.ext hPw) (Fin.ext (by simp [j, gk]))
    intro t
    have h1 : Algebra.adjoin ℂ (Set.range MvPolynomial.X) ≤ (psi (N := D.N) Sj (gv (𝔫 := 𝔫) (S := S) (Sj := Sj)) (gk (𝔫 := 𝔫) (S := S) (Sj := Sj))).range :=
      Algebra.adjoin_le (by rintro _ ⟨z, rfl⟩; exact hX z)
    rw [MvPolynomial.adjoin_range_X] at h1
    exact (AlgHom.mem_range _).1 (h1 Algebra.mem_top)
  let θ' : AutomorphicCohomology.TS Sj D.N →ₐ[ℂ] ℂ := MvPolynomial.aeval fun z => cGal ι 𝔫.fld r z.1.1 (z.2.1 + 1)
  have hNI : ¬ ArtinGalois.RCt.IsIsobaricSystem D.N 1 Sj (AutomorphicCohomology.heckeEigensystemOfHom θ') := by
    rintro ⟨B, h1, h2, h3, h4⟩
    refine hNotIso ⟨B, h1, h2, h3, fun w hw => ⟨(h4 w hw).1, fun j hj => ?_⟩⟩
    rw [← (h4 w hw).2 j hj]
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
    rw [AutomorphicCohomology.heckeEigensystemOfHom, dif_pos (show w ∉ Sj ∧ 1 ≤ j ∧ j ≤ D.N from ⟨hw, hj1, hj2⟩)]
    simp only [θ', MvPolynomial.aeval_X]
    rw [Nat.sub_add_cancel hj1]
  let θG : FreeAlgebra ℂ (Gd 𝔫 S Sj) →ₐ[ℂ] ℂ := FreeAlgebra.lift ℂ fun j => ι (θx S x j.1)
  have hθ : θG = θ'.comp (psi (N := D.N) Sj (gv (𝔫 := 𝔫) (S := S) (Sj := Sj)) (gk (𝔫 := 𝔫) (S := S) (Sj := Sj))) := by
    ext j
    simp only [Function.comp_apply, AlgHom.comp_apply, θG, FreeAlgebra.lift_ι_apply]
    rw [psi_ι j, map_smul θ', MvPolynomial.aeval_X, hFrob p D 𝔫 S x ι r hLift hIn hι hRep hxr j.1, smul_eq_mul]
    have h1 := j.2.2.1
    simp only [gk] at h1 ⊢
    rw [Nat.sub_add_cancel h1]
    rfl
  have hAbs : AbsentSys (𝔫.X.sys (compactIndMaximalTame p (UnderlyingNumberField 𝔫) D.N T J W) ∅) (hk (N := D.N) (W := W) (gv (𝔫 := 𝔫) (S := S) (Sj := Sj)) (gk (𝔫 := 𝔫) (S := S) (Sj := Sj))) θG := by
    refine hS3 p D.N (UnderlyingNumberField 𝔫) ℂ W 𝔫.X (compactIndMaximalTame p (UnderlyingNumberField 𝔫) D.N T J W) (Gd 𝔫 S Sj) (hk (gv (𝔫 := 𝔫) (S := S) (Sj := Sj)) (gk (𝔫 := 𝔫) (S := S) (Sj := Sj))) θG hVal hHS ?_
    intro σ hσ n
    rcases lt_or_ge n 0 with hn | hn
    · exact ⟨1, by rw [map_one]; exact one_ne_zero, killsNeg _ _ hn⟩
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    obtain ⟨mL, d, W', hAlgR, hmL, hB⟩ := hCoh p D.N 𝔫.fld 𝔫.X T J W ι hT hCO hAlg σ hσ
    have hmSj : ∀ w ∉ Sj, mL w = 0 := fun w hw => hmL w (hAbove w hw)
    obtain ⟨a, ha⟩ := hSph 𝔫.fld D.N mL Sj hmSj
    obtain ⟨t₀, ht₀, hkill⟩ := (ArtinGalois.RCt.parDAll_holds 𝔫.fld D.N (Nat.succ_pos _)).1 σ Sj mL a (Fin d) W' θ' m
      hmSj ha hAlgR hNI
    obtain ⟨T', hT'⟩ := hsurj t₀
    refine ⟨T', ?_, ?_⟩
    · rw [hθ, AlgHom.comp_apply, hT']
      exact fun h0 => ht₀ ((RingHom.mem_ker).2 h0)
    have hTSj : ∀ w ∈ T, w ∈ Sj := fun w hw => by
      by_contra hn
      exact hAbove w hn ((hT w).1 hw)
    have hCoK := hB Sj (Gd 𝔫 S Sj) (gv (𝔫 := 𝔫) (S := S) (Sj := Sj)) (gk (𝔫 := 𝔫) (S := S) (Sj := Sj)) (fun j => j.2.1) hvT hTSj hs hl a ha m T'
      (fun y => by rw [hT']; exact hkill y)
    have b0 : ArtinAllFields.Ch.SubspaceFlagVertex (UnderlyingNumberField 𝔫) D.N := Classical.arbitrary _
    have hcomm : ∀ g, hEnd (compactIndMaximalTame p (UnderlyingNumberField 𝔫) D.N T J W) (hk (gv (𝔫 := 𝔫) (S := S) (Sj := Sj)) (gk (𝔫 := 𝔫) (S := S) (Sj := Sj))) hl T' ∘ₗ
        parabolicSubmoduleRep 𝔫.X (compactIndMaximalTame p (UnderlyingNumberField 𝔫) D.N T J W) σ hs g =
        parabolicSubmoduleRep 𝔫.X (compactIndMaximalTame p (UnderlyingNumberField 𝔫) D.N T J W) σ hs g ∘ₗ hEnd (compactIndMaximalTame p (UnderlyingNumberField 𝔫) D.N T J W) (hk (gv (𝔫 := 𝔫) (S := S) (Sj := Sj)) (gk (𝔫 := 𝔫) (S := S) (Sj := Sj))) hl T' := by
      intro g
      refine endComm _ _ (fun j => ?_) T'
      refine LinearMap.ext fun f => Subtype.ext ?_
      have e1 := (hl j).choose_spec (parabolicSubmoduleRep 𝔫.X (compactIndMaximalTame p (UnderlyingNumberField 𝔫) D.N T J W) σ hs g f)
      have e2 := (hl j).choose_spec f
      have e3 := (hHS j).eqv (g : GeneralLinearOver (UnderlyingNumberField 𝔫) D.N) [b0] (List.cons_ne_nil _ _) f f.2
      refine e1.trans (e3.trans ?_)
      rw [← e2]
      rfl
    have hKillsInhomogeneousHomology := hDual ℂ (AutomorphicCohomology.standardParabolic (UnderlyingNumberField 𝔫) D.N σ) (compactIndMaximalTame p (UnderlyingNumberField 𝔫) D.N T J W)
      (parabolicSubmoduleRep 𝔫.X (compactIndMaximalTame p (UnderlyingNumberField 𝔫) D.N T J W) σ hs) (hEnd (compactIndMaximalTame p (UnderlyingNumberField 𝔫) D.N T J W) (hk (gv (𝔫 := 𝔫) (S := S) (Sj := Sj)) (gk (𝔫 := 𝔫) (S := S) (Sj := Sj))) hl T') hcomm m hCoK
    exact hYZ p D.N (UnderlyingNumberField 𝔫) ℂ W 𝔫.X (compactIndMaximalTame p (UnderlyingNumberField 𝔫) D.N T J W) (Gd 𝔫 S Sj) (hk (gv (𝔫 := 𝔫) (S := S) (Sj := Sj)) (gk (𝔫 := 𝔫) (S := S) (Sj := Sj))) hVal hHS σ hσ m T'
      (hBar p D.N (UnderlyingNumberField 𝔫) ℂ W 𝔫.X (compactIndMaximalTame p (UnderlyingNumberField 𝔫) D.N T J W) (Gd 𝔫 S Sj) (hk (gv (𝔫 := 𝔫) (S := S) (Sj := Sj)) (gk (𝔫 := 𝔫) (S := S) (Sj := Sj))) hs hl hVal hHS σ hσ m T' hKillsInhomogeneousHomology)
  intro n
  obtain ⟨T', hθT, hK⟩ := hAbs n
  refine ⟨FreeAlgebra.lift ℂ (fun j : Gd 𝔫 S Sj => FreeAlgebra.ι ℂ j.1) T', ?_, ?_⟩
  · rw [liftIncl]; exact hθT
  · intro z hz hdz
    rw [liftIncl]
    exact hK z hz hdz

end ArtinAllFieldsProofs.EfAuto.NegativeDegreeVanishing
