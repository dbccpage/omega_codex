import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.IwasawaCosets
set_option autoImplicit false
open scoped NumberField Matrix Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.t5_step
open AutomorphicCohomology AutomorphicCohomology.ParabolicLevelStatements AutomorphicCohomology.UnipotentRadicalStructureProof
def LeviEmbeddingExists : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E], ∀ (a b : ℕ) (σ : Finset ℕ), ∃ ι : RefinedParabolic E a b σ →* parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a,
  ∀ q, (ι q).1 = rationalToAdelicGL₅ E (a + b) q.1
def LeviCohomologyIso : Prop := CohIso → ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E], ∀ (S : Finset (Pl E)) (m : Pl E → ℕ) (a b : ℕ) (σ : Finset ℕ)
  (A : (principalLevel₂ (E := E) (a + b) m).Act (TS S (a + b))) (a₁ : (Level.triv ℂ (ParabolicPrincipalLevel₂ E a b m)).Act (TS S (a + b)))
  (ι : RefinedParabolic E a b σ →* parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (δ : Type) [Fintype δ] [DecidableEq δ] (W : GLq E (a + b) →* Matrix δ δ ℂ),
  (∀ v ∉ S, m v = 0) → (∀ q, (ι q).1 = rationalToAdelicGL₅ E (a + b) q.1) → HeckeSupportedAwayFrom S m a b A a₁ → ∀ (t : TS S (a + b)) (n : ℕ),
  (∀ x : coefficientCohomology a₁ (matRep (W.comp (RefinedParabolic E a b σ).subtype)) ι n, t • x = 0) →
  ∀ x : coefficientCohomology A (matRep (W.comp (RefinedParabolic E a b σ).subtype)) ((rationalToAdelicGL₅ E (a + b)).comp (RefinedParabolic E a b σ).subtype) n, t • x = 0
def LeviSatakeCompatible : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E], ∀ (S : Finset (Pl E)) (m : Pl E → ℕ) (a b : ℕ) φ
  (A : (principalLevel₂ (E := E) (a + b) m).Act (TS S (a + b)))
  (B : (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).Act (MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ))
  (p : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a →* GLa E a × GLa E b), (∀ v ∉ S, m v = 0) → IsLeviProjection a b p → IsSat (S := S) (a := a) (b := b) φ → IsSph A →
  (∀ v i, B.op (MvPolynomial.X (v, .inl i)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa E b))
    (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin a)) (UnitaryTraceFormula.tk v.1 a (i.val + 1))) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal) →
  (∀ v i, B.op (MvPolynomial.X (v, .inr i)) - MonoidAlgebra.mapDomain (MonoidHom.inr (GLa E a) _)
    (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin b)) (UnitaryTraceFormula.tk v.1 b (i.val + 1))) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal) →
  ∃ a₁ : (Level.triv ℂ (ParabolicPrincipalLevel₂ E a b m)).Act (TS S (a + b)), HeckeSupportedAwayFrom S m a b A a₁ ∧ ∀ s,
    B.op (φ s) - MonoidAlgebra.mapDomain p (a₁.op s) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal
def LeviProjectionLevelImage : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E], ∀ (a b : ℕ) (m : Pl E → ℕ) (p : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a →* GLa E a × GLa E b), IsLeviProjection a b p →
  (ParabolicPrincipalLevel₂ E a b m).map p = (principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K
def LeviStratumFinite : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E], ∀ (a b : ℕ) (σ : Finset ℕ) (m : Pl E → ℕ) (δ : Type) [Fintype δ] [DecidableEq δ]
  (W : GLq E (a + b) →* Matrix δ δ ℂ) (ι : RefinedParabolic E a b σ →* parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (p : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a →* GLa E a × GLa E b),
  {v : Pl E | m v ≠ 0}.Finite → IsAlgebraicWeightRep W → (∀ q, (ι q).1 = rationalToAdelicGL₅ E (a + b) q.1) → IsLeviProjection a b p →
  ∃ (κ : Type) (_ : Fintype κ) (_ : LinearOrder κ) (π : RefinedParabolic E a b σ →* GLq E a × standardParabolic E b σ) (sec : GLq E a × standardParabolic E b σ →* RefinedParabolic E a b σ)
    (ad : GLq E a × standardParabolic E b σ →* Matrix κ κ ℝ) (u : π.ker → κ → ℝ) (U : (κ → ℝ) → Matrix δ δ ℂ)
    (W' : GLq E a × GLq E b →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ),
    AbPar ι ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ).subtype)) π sec p (ParabolicPrincipalLevel₂ E a b m) (W.comp (RefinedParabolic E a b σ).subtype) ad u U ∧
    (∀ x, W'.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ).subtype) x =
      Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad x⁻¹).transpose)) (W.comp (RefinedParabolic E a b σ).subtype (sec x))) ∧
    IsAlgebraicWeightRep (W'.comp (MonoidHom.inl _ _)) ∧ IsAlgebraicWeightRep (W'.comp (MonoidHom.inr _ _))
def LocSatG : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E], ∀ (v : Pl E) (m : Pl E → ℕ) (a b : ℕ) (k : Fin (a + b)), m v = 0 →
  ∃ y : MonoidAlgebra ℂ (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a), (∀ h, y.coeff h ≠ 0 → ∀ w, w ≠ v → localComponentGL w h.1 = 1) ∧
    MonoidAlgebra.mapDomain (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a).subtype y -
      ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin (a + b))) (UnitaryTraceFormula.tk v (a + b) (k.val + 1)) ∈ (principalLevel₂ (E := E) (a + b) m).ideal ∧
    ∀ p : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a →* GLa E a × GLa E b, ParabolicLevelStatements.IsLeviProjection a b p →
      MonoidAlgebra.mapDomain p y - ∑ q ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) with q.1 + q.2 = k.val + 1,
        (SymplecticTransfer.qv v : ℂ) ^ (q.1 * (b - q.2)) •
          ((if 1 ≤ q.1 ∧ q.1 ≤ a then MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa E b))
              (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin a)) (UnitaryTraceFormula.tk v a q.1)) else 1) *
            if 1 ≤ q.2 ∧ q.2 ≤ b then MonoidAlgebra.mapDomain (MonoidHom.inr (GLa E a) _)
              (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin b)) (UnitaryTraceFormula.tk v b q.2)) else 1) ∈
        (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal
def LeviAdjointLevel : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E], (∀ (a b : ℕ) (m : Pl E → ℕ) (g : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a), {v : Pl E | m v ≠ 0}.Finite →
    ∃ N N' : ℕ, N ≠ 0 ∧ N' ≠ 0 ∧ ∀ Y : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ E),
      ((∀ i j w, ‖AutomorphicRepresentationsGL.ev w (Y i j)‖ ≤ ‖AutomorphicRepresentationsGL.ev w (N : AutomorphicRepresentationsGL.FiniteAdeles₄ E)‖) → g⁻¹ * ⟨nG Y, nG_mem_parJ₂ Y⟩ * g ∈ ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m) ∧
      (g⁻¹ * ⟨nG Y, nG_mem_parJ₂ Y⟩ * g ∈ ParabolicLevelStatements.ParabolicPrincipalLevel₂ E a b m → ∀ i j w, ‖AutomorphicRepresentationsGL.ev w ((N' : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * Y i j)‖ ≤ 1)) ∧
  (∀ (C : ℕ) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ E), C ≠ 0 → ∃ q : E, ∀ w, ‖AutomorphicRepresentationsGL.ev w (y - algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) q)‖ ≤ ‖AutomorphicRepresentationsGL.ev w (C : AutomorphicRepresentationsGL.FiniteAdeles₄ E)‖) ∧
  ∀ x : E, (∀ w, ‖AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)‖ ≤ 1) ↔ x ∈ (algebraMap (𝓞 E) E).range
def LeviG : Prop := CohIso → PolRes → ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E], ∀ (S : Finset (Pl E)) (m : Pl E → ℕ) (a b : ℕ) (σ : Finset ℕ) φ
  (A : (principalLevel₂ (E := E) (a + b) m).Act (TS S (a + b)))
  (B : (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).Act (MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ))
  (δ : Type) [Fintype δ] [DecidableEq δ] (W : GLq E (a + b) →* Matrix δ δ ℂ), (∀ v ∉ S, m v = 0) → IsSat (S := S) (a := a) (b := b) φ → IsSph A → IsAlgebraicWeightRep W →
  (∀ v i, B.op (MvPolynomial.X (v, .inl i)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa E b))
    (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin a)) (UnitaryTraceFormula.tk v.1 a (i.val + 1))) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal) →
  (∀ v i, B.op (MvPolynomial.X (v, .inr i)) - MonoidAlgebra.mapDomain (MonoidHom.inr (GLa E a) _)
    (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin b)) (UnitaryTraceFormula.tk v.1 b (i.val + 1))) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal) →
  ∃ (δ' : Type) (_ : Fintype δ') (_ : DecidableEq δ') (W' : GLq E a × GLq E b →* Matrix δ' δ' ℂ),
    IsAlgebraicWeightRep (W'.comp (MonoidHom.inl _ _)) ∧ IsAlgebraicWeightRep (W'.comp (MonoidHom.inr _ _)) ∧ ∀ t n,
    (∀ k ≤ n, ∀ x : coefficientCohomology B (matRep (W'.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ).subtype)))
      ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ).subtype)) k, φ t • x = 0) →
    ∀ x : coefficientCohomology A (matRep (W.comp (standardParabolic E (a + b) (insert a (σ.image (a + ·)))).subtype))
      ((rationalToAdelicGL₅ E (a + b)).comp (standardParabolic E (a + b) (insert a (σ.image (a + ·)))).subtype) n, t ^ (n + 1) • x = 0
section iota
open AutomorphicCohomology.RationalParabolicEmbedding
theorem lvIota : LeviEmbeddingExists := by
  intro E _ a b σ
  refine ⟨MonoidHom.codRestrict ((ArithmeticGroupCohomology.rationalToAdelicGL₅ E (a + b)).comp (ParabolicLevelStatements.RefinedParabolic E a b σ).subtype) (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) ?_, fun q => rfl⟩
  intro q
  have h := coe_mem_maximalParabolic q
  refine ⟨?_, ?_⟩
  · exact blockTriangular_blockIndicator_map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) h.1
  · have h2 : ((q.1⁻¹ : GL (Fin (a + b)) E)).val.BlockTriangular (blockIndicator a b) := h.2
    rw [← map_inv]
    exact blockTriangular_blockIndicator_map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) h2
end iota
section km
open AutomorphicCohomology.RationalParabolicEmbedding AutomorphicCohomology.BlockCongruences AutomorphicCohomology.LeviImageOfLevel
theorem leviLevelImage_holds₂ : LeviProjectionLevelImage := by
  intro E _ a b m p hp
  ext ⟨x, y⟩
  simp only [Subgroup.mem_map, Subgroup.mem_prod]
  constructor
  · rintro ⟨g, hg, he⟩
    have hg' : g.1 ∈ (principalLevel₂ (E := E) (a + b) m).K := hg
    rw [memJ] at hg'
    have hx : x = (p g).1 := by rw [he]
    have hy : y = (p g).2 := by rw [he]
    have hxi : x⁻¹ = (p g⁻¹).1 := by rw [map_inv, hx]; rfl
    have hyi : y⁻¹ = (p g⁻¹).2 := by rw [map_inv, hy]; rfl
    refine ⟨(memJ m x).2 fun w => ⟨?_, ?_⟩, (memJ m y).2 fun w => ⟨?_, ?_⟩⟩
    · have e : (localComponentGL w x).val = topLeftBlock₂ (localComponentGL w g.1).val := by
        refine Matrix.ext fun i j => ?_; rw [hx]; exact congrArg (AutomorphicRepresentationsGL.ev w) ((hp g).1 i j)
      rw [e]; exact cong_topLeftBlock (hg' w).1
    · have e : (localComponentGL w x⁻¹).val = topLeftBlock₂ (localComponentGL w g.1⁻¹).val := by
        refine Matrix.ext fun i j => ?_; rw [hxi]; exact congrArg (AutomorphicRepresentationsGL.ev w) ((hp g⁻¹).1 i j)
      rw [e]; exact cong_topLeftBlock (hg' w).2
    · have e : (localComponentGL w y).val = bottomRightBlock₂ (localComponentGL w g.1).val := by
        refine Matrix.ext fun i j => ?_; rw [hy]; exact congrArg (AutomorphicRepresentationsGL.ev w) ((hp g).2 i j)
      rw [e]; exact cong_bottomRightBlock (hg' w).1
    · have e : (localComponentGL w y⁻¹).val = bottomRightBlock₂ (localComponentGL w g.1⁻¹).val := by
        refine Matrix.ext fun i j => ?_; rw [hyi]; exact congrArg (AutomorphicRepresentationsGL.ev w) ((hp g⁻¹).2 i j)
      rw [e]; exact cong_bottomRightBlock (hg' w).2
  · rintro ⟨hx, hy⟩
    rw [memJ] at hx hy
    refine ⟨⟨blockDiagonalGL a b (x, y), blk_mem x y⟩, ?_, ?_⟩
    · show blockDiagonalGL a b (x, y) ∈ (principalLevel₂ (E := E) (a + b) m).K
      rw [memJ]
      intro w
      have e : (blockDiagonalGL a b (x, y))⁻¹ = blockDiagonalGL a b (x⁻¹, y⁻¹) := by rw [← map_inv]; rfl
      rw [e, cmp_blk, cmp_blk]
      exact ⟨cong_blk (hx w).1 (hy w).1, cong_blk (hx w).2 (hy w).2⟩
    · refine Prod.ext (Units.ext ?_) (Units.ext ?_)
      · refine Matrix.ext fun i j => ?_; rw [(hp _).1 i j]; exact blk_cc x y i j
      · refine Matrix.ext fun i j => ?_; rw [(hp _).2 i j]; exact blk_nn x y i j
end km
theorem lvCoh : LeviCohomologyIso := by
  intro hC E _ S m a b σ A a₁ ι δ _ _ W hm hι hO t n hk x
  refine DoubleCosetComparison.kill (P := parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (J := ArithmeticGroupCohomology.prodGL fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (a + b) (m w)) hC
    (C := AdelicIwasawaDecomposition.SupportedMaximalCompact S) (fun s => ?_) (fun c hc u hu => AdelicIwasawaDecomposition.conj_Cs S m hc hu)
    (fun g => AdelicIwasawaDecomposition.dec S m hm a g) hι t n hk x
  obtain ⟨y, h1, h2, h3⟩ := hO s
  exact ⟨y, h1, h2, fun h hh c hc => AdelicIwasawaDecomposition.comm_Cs hc (h3 h hh)⟩
section loc
open scoped Classical
open AutomorphicComparison (GLv)
open UnitaryTraceFormula UnitaryTraceFormula.HeckeDoubleCosetSums UnitaryTraceFormula.UltrametricIntegralMatrices AutomorphicCohomology.ParabolicCosetFibres AutomorphicCohomology.CosetSumFormula AutomorphicCohomology.LeviCosetHeckeOperator
theorem locSat : LocSatG := by
  intro E _ v m a b k hm
  have hk : k.val + 1 ≤ a + b := k.2
  choose Ac Bc uc κc hκ hcc using fun c : GLv (Fin (a + b)) v ⧸ Kw v (a + b) => iwasawa_block_decomposition (w := v) (a := a) (b := b) c.out
  set e : GLv (Fin (a + b)) v ⧸ Kw v (a + b) → parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a :=
    fun c => ⟨localToAdelicGL v (gB (Ac c) (Bc c) (uc c)), locGL_gB_mem_parJ _ _ _⟩ with he
  refine ⟨∑ c ∈ SphericalCosetFinset v (a + b) (k.val + 1), MonoidAlgebra.single (e c) (1 : ℂ), ?_, ?_, ?_⟩
  · intro h hh w hw
    exact suppSum _ e (fun h => localComponentGL w h.1 = 1) (fun c _ => cmp_loc_ne hw _) h hh
  · rw [mapSum, dbl_eq, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun c _ => single_sub_single_mem_triv_ideal _ ?_
    have e1 : (localToAdelicGL v c.out)⁻¹ * (parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a).subtype (e c) = localToAdelicGL v (κc c)⁻¹ := by
      show _ * localToAdelicGL v (gB (Ac c) (Bc c) (uc c)) = _
      rw [← map_inv, ← map_mul, hcc c]
      congr 1
      group
    rw [e1]
    exact locGL_mem_levP_of_mem_Kw hm (inv_mem (hκ c))
  · intro p hp
    have h1 : ∀ c, p (e c) = (localToAdelicGL v (Ac c), localToAdelicGL v (Bc c)) := fun c => leviProjection_locGL_gB p hp _ _ _ (uc c) rfl
    rw [mapSum]
    have h2 : (∑ c ∈ SphericalCosetFinset v (a + b) (k.val + 1), MonoidAlgebra.single (p (e c)) (1 : ℂ)) -
        ∑ c ∈ SphericalCosetFinset v (a + b) (k.val + 1), LeviCosetPair v a b (pj (Ac c) (Bc c)) ∈
        (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal := by
      rw [← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun c _ => single_sub_single_mem_triv_ideal _ ?_
      obtain ⟨κ₁, a₁, b₁⟩ := out_mk (U := Kw v a) (Ac c)
      obtain ⟨κ₂, a₂, b₂⟩ := out_mk (U := Kw v b) (Bc c)
      have e2 : (localToAdelicGL v (pj (Ac c) (Bc c)).1.out, localToAdelicGL v (pj (Ac c) (Bc c)).2.out)⁻¹ * p (e c) =
          (localToAdelicGL v κ₁⁻¹, localToAdelicGL v κ₂⁻¹) := by
        have c1 : (pj (Ac c) (Bc c)).1.out = Ac c * κ₁ := b₁
        have c2 : (pj (Ac c) (Bc c)).2.out = Bc c * κ₂ := b₂
        rw [h1, c1, c2]
        exact Prod.ext (by simp [map_mul]) (by simp [map_mul])
      rw [e2]
      exact Subgroup.mem_prod.2 ⟨locGL_mem_levP_of_mem_Kw hm (inv_mem a₁), locGL_mem_levP_of_mem_Kw hm (inv_mem a₂)⟩
    rw [sum_formula hk (LeviCosetPair v a b) Ac Bc uc κc hκ hcc] at h2
    refine trans3 h2 ?_
    rw [← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun q hq => ?_
    obtain ⟨hq1, -⟩ := Finset.mem_filter.1 hq
    obtain ⟨qa, qb⟩ := Finset.mem_product.1 hq1
    rw [← smul_sub]
    exact smulI _ _ (levi_coset_sum_mem_level_ideal hm (Nat.lt_succ_iff.1 (Finset.mem_range.1 qa)) (Nat.lt_succ_iff.1 (Finset.mem_range.1 qb)))
end loc
theorem leviAdjointLevel_holds : LeviAdjointLevel := fun _ _ =>
  ⟨fun a b m g hfin => UnipotentLevelBoundsProof.part1 a b m g hfin, fun C y hC => StrongApproximationBound.approx C y hC, fun x => StrongApproximationBound.integ x⟩
end ArtinGaloisProofs.t5_step
