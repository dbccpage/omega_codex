import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.LocalHypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
section gen
variable {A B : Type} [CommRing A] [StarRing A] [CommRing B] [StarRing B]
  {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
def UG (S : Matrix ι ι A) : Subgroup (GL ι A) where
  carrier := {g | g.val * S * g.valᴴ = S}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    have ha : a.val * S * a.valᴴ = S := ha
    have hb : b.val * S * b.valᴴ = S := hb
    show (a * b).val * S * (a * b).valᴴ = S
    rw [Units.val_mul, conjTranspose_mul]
    calc _ = a.val * (b.val * S * b.valᴴ) * a.valᴴ := by simp only [Matrix.mul_assoc]
      _ = S := by rw [hb, ha]
  inv_mem' := fun {a} ha => by
    have ha : a.val * S * a.valᴴ = S := ha
    show (a⁻¹).val * S * (a⁻¹).valᴴ = S
    conv_lhs => rw [← ha]
    calc _ = ((a⁻¹).val * a.val) * S * ((a⁻¹).val * a.val)ᴴ := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = S := by rw [Units.inv_mul]; simp
abbrev mat {S : Matrix ι ι A} (g : UG S) : Matrix ι ι A := g.1.val
def mkU {S : Matrix ι ι A} (hS : S * S = 1) (g : Matrix ι ι A) (h : g * S * gᴴ = S) : UG S :=
  have e : g * (S * gᴴ * S) = 1 := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, hS]
  ⟨⟨g, S * gᴴ * S, e, mul_eq_one_comm.1 e⟩, h⟩
abbrev EvenUnitaryIndex (n : ℕ) := Fin n ⊕ Fin n
abbrev OddUnitaryIndex (n : ℕ) := EvenUnitaryIndex n ⊕ Unit
def EvenFormMatrix (n : ℕ) (A : Type) [CommRing A] : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) A := fromBlocks 0 1 1 0
def OddFormMatrix (n : ℕ) (A : Type) [CommRing A] : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A := fromBlocks (EvenFormMatrix n A) 0 0 1
theorem evenFormMatrix_mul_self : EvenFormMatrix n A * EvenFormMatrix n A = 1 := by simp [EvenFormMatrix, fromBlocks_multiply]
theorem oddFormMatrix_mul_self : OddFormMatrix n A * OddFormMatrix n A = 1 := by simp [OddFormMatrix, fromBlocks_multiply, evenFormMatrix_mul_self]
theorem evenFormMatrix_conjTranspose : (EvenFormMatrix n A)ᴴ = EvenFormMatrix n A := by simp [EvenFormMatrix, fromBlocks_conjTranspose]
theorem oddFormMatrix_conjTranspose : (OddFormMatrix n A)ᴴ = OddFormMatrix n A := by simp [OddFormMatrix, fromBlocks_conjTranspose, evenFormMatrix_conjTranspose]
abbrev EvenUnitaryGroup (n : ℕ) (A : Type) [CommRing A] [StarRing A] := UG (EvenFormMatrix n A)
abbrev GG (n : ℕ) (A : Type) [CommRing A] [StarRing A] := UG (OddFormMatrix n A)
def emb : EvenUnitaryGroup n A →* GG n A := MonoidHom.mk' (fun h => mkU oddFormMatrix_mul_self (fromBlocks (mat h) 0 0 1) (by
    have : mat h * EvenFormMatrix n A * (mat h)ᴴ = EvenFormMatrix n A := h.2
    simp [OddFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, this]))
  fun a b => Subtype.ext (Units.ext (by simp [mkU, mat, fromBlocks_multiply]))
def mH : GL (Fin n) A →* EvenUnitaryGroup n A := MonoidHom.mk' (fun a => mkU evenFormMatrix_mul_self (fromBlocks a.val 0 0 (a⁻¹).valᴴ) (by
    simp only [EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_conjTranspose]
    simp [← conjTranspose_mul]))
  fun a b => Subtype.ext (Units.ext (by simp [mkU, fromBlocks_multiply]))
abbrev mG (a : GL (Fin n) A) : GG n A := emb (mH a)
abbrev Skew (n : ℕ) (A : Type) [CommRing A] [StarRing A] := skewAdjoint (Matrix (Fin n) (Fin n) A)
def nH (b : Skew n A) : EvenUnitaryGroup n A := mkU evenFormMatrix_mul_self (fromBlocks 1 b.1 0 1) (by
  have h : b.1ᴴ = -b.1 := b.2
  simp [EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, h])
def wH (n : ℕ) (A : Type) [CommRing A] [StarRing A] : EvenUnitaryGroup n A := mkU evenFormMatrix_mul_self (EvenFormMatrix n A) (by simp [evenFormMatrix_conjTranspose, evenFormMatrix_mul_self])
def w0 (n : ℕ) (A : Type) [CommRing A] [StarRing A] : EvenUnitaryGroup n A := mH (Jn n A) * wH n A
def uG (x : Fin n → A) (b : Matrix (Fin n) (Fin n) A) (h : b + bᴴ = -vecMulVec (star x) x) : GG n A :=
  mkU oddFormMatrix_mul_self (fromBlocks (fromBlocks 1 b 0 1) (fromRows (replicateCol Unit (-star x)) 0)
    (fromCols 0 (replicateRow Unit x)) 1) (by
    have e1 : (replicateCol Unit (-star x))ᴴ = -replicateRow Unit x := by ext; simp
    have e2 : (replicateRow Unit x)ᴴ = -replicateCol Unit (-star x) := by ext; simp
    have e3 : replicateCol Unit (-star x) * replicateRow Unit x = b + bᴴ := by
      rw [h]; ext; simp [mul_apply, vecMulVec_apply]
    simp only [OddFormMatrix, EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, e1, e2, fromRows_mul_fromCols, fromCols_mul_fromBlocks,
      fromBlocks_mul_fromRows, fromCols_mul_fromRows, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.one_mul, add_zero, zero_add, conjTranspose_zero, conjTranspose_one, Matrix.mul_neg, e3]
    congr 1
    · congr 1
      · abel
      · simp
    · ext (i | i) j <;> simp
    · ext i (j | j) <;> simp
    · simp)
def uX [Invertible (2 : A)] (x : Fin n → A) : GG n A := uG x (-(⅟(2 : A) • vecMulVec (star x) x)) (by
  have e : star (⅟(2 : A)) = ⅟2 := by
    have := congrArg star (invOf_mul_self (2 : A))
    rw [star_mul', star_one, star_ofNat] at this
    exact (invOf_eq_left_inv this).symm
  ext i j
  simp only [Matrix.add_apply, conjTranspose_apply, Matrix.neg_apply, vecMulVec_apply, Pi.star_apply,
    Matrix.smul_apply, smul_eq_mul, star_neg, star_mul', star_star, e]
  have := invOf_two_add_invOf_two (R := A)
  linear_combination (-(star (x i) * x j)) * this)
def anisotropicDiagonalElement (ε : unitary A) : GG n A := mkU oddFormMatrix_mul_self (fromBlocks 1 0 0 (diagonal fun _ => ε.1)) (by
  simp [OddFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, diagonal_conjTranspose, ε.2.2])
def unitaryGroupMap {S : Matrix ι ι A} {S' : Matrix ι ι B} (f : A →+* B) (hf : ∀ x, f (star x) = star (f x))
    (hS : S.map f = S') : UG S →* UG S' :=
  ((GeneralLinearGroup.map f).comp (UG S).subtype).codRestrict _ fun g => by
    have h : mat g * S * (mat g)ᴴ = S := g.2
    show (mat g).map f * S' * ((mat g).map f)ᴴ = S'
    rw [← conjTranspose_map f hf, ← hS, ← Matrix.map_mul, ← Matrix.map_mul, h]
theorem evenFormMatrix_map (f : A →+* B) : (EvenFormMatrix n A).map f = EvenFormMatrix n B := by simp [EvenFormMatrix, fromBlocks_map]
theorem oddFormMatrix_map (f : A →+* B) : (OddFormMatrix n A).map f = OddFormMatrix n B := by simp [OddFormMatrix, fromBlocks_map, evenFormMatrix_map]
def mapH (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) : EvenUnitaryGroup n A →* EvenUnitaryGroup n B := unitaryGroupMap f hf (evenFormMatrix_map f)
def oddUnitaryMap (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) : GG n A →* GG n B := unitaryGroupMap f hf (oddFormMatrix_map f)
def unitaryUnipotentRadical (S : Matrix ι ι A) (wt : ι → ℤ) : Subgroup (UG S) := (unipotentRadicalGL wt A).subgroupOf _
def wG (wt : EvenUnitaryIndex n → ℤ) : OddUnitaryIndex n → ℤ := Sum.elim wt 0
abbrev EvenUnitaryBorelRadical (n : ℕ) (A : Type) [CommRing A] [StarRing A] := unitaryUnipotentRadical (EvenFormMatrix n A) (wtB n)
abbrev OddUnitaryBorelRadical (n : ℕ) (A : Type) [CommRing A] [StarRing A] := unitaryUnipotentRadical (OddFormMatrix n A) (wG (wtB n))
abbrev UQ (n j : ℕ) (A : Type) [CommRing A] [StarRing A] := unitaryUnipotentRadical (OddFormMatrix n A) (wG (maximalParabolicWeight n j))
abbrev SiegelUnipotentRadical (n : ℕ) (A : Type) [CommRing A] [StarRing A] := unitaryUnipotentRadical (EvenFormMatrix n A) (maximalParabolicWeight n n)
def whittakerArgument (g : GG n A) : A :=
  supA (mat g).toBlocks₁₁.toBlocks₁₁ + ∑ i, eA n A i * mat g (.inl (.inl i)) (.inr ())
def stU (a : GL (Fin n) A) : GL (Fin n) A := GeneralLinearGroup.map (starRingEnd A) (starGL a)
def dualWhittakerFunction₂ (W : GL (Fin n) A → ℂ) : GL (Fin n) A → ℂ := fun a => W (dSign n A * stU a)
def dualWhittakerSpace (P : Submodule ℂ (GL (Fin n) A → ℂ)) : Submodule ℂ (GL (Fin n) A → ℂ) :=
  P.map (LinearMap.funLeft ℂ ℂ fun a => dSign n A * stU a)
def ixE (n : ℕ) : OddUnitaryIndex n ≃ Fin (2 * n + 1) where
  toFun := Sum.elim (Sum.elim (fun i => ⟨i, by omega⟩) fun i => ⟨2 * n - i, by omega⟩) fun _ => ⟨n, by omega⟩
  invFun a := if h : (a : ℕ) < n then .inl (.inl ⟨a, h⟩) else if h' : (a : ℕ) = n then .inr () else
    .inl (.inr ⟨2 * n - a, by omega⟩)
  left_inv := by
    rintro ((i | i) | i)
    · simp
    · have := i.2
      have a : ¬ 2 * n - i < n := by omega
      have b : ¬ 2 * n - i = n := by omega
      have c : 2 * n - (2 * n - i) = i := by omega
      simp [a, b, c]
    · simp
  right_inv a := by
    have := a.2
    dsimp only; split_ifs <;> ext <;> simp <;> omega
end gen
section quot
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (N K : Subgroup G)
def doubleCosetVolume (t : G) : ENNReal := normalizedHaar N {x | x.1 ∈ K} {x | t⁻¹ * x.1 * t ∈ K}
def doubleCosetIntegral (f : G → ℂ) : ℂ := ∑' d : DoubleCoset.Quotient (N : Set G) K,
  ((doubleCosetVolume N K d.out).toReal : ℂ)⁻¹ * ∫ k : K, f (d.out * k.1) ∂normalizedHaar K Set.univ
def doubleCosetNormIntegral (f : G → ℂ) : ENNReal := ∑' d : DoubleCoset.Quotient (N : Set G) K,
  (doubleCosetVolume N K d.out)⁻¹ * ∫⁻ k : K, ‖f (d.out * k.1)‖ₑ ∂normalizedHaar K Set.univ
end quot
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
def cA : AutomorphyLiftingStatement.AdConj E := Classical.choice (AutomorphyLiftingStatement.adConjExists E)
instance : StarRing (AutomorphicRepresentationsGL.FiniteAdeles₄ E) where
  star := (cA E).c
  star_involutive := (cA E).invol
  star_mul x y := (map_mul _ x y).trans (mul_comm _ _)
  star_add := map_add _
def Unr : Prop := ∀ u : Pl E, AutomorphyLiftingStatement.conjPlace E u = u → ∃ b : 𝓞 E, u.valuation E (star (b : E) - b) = 1
open Classical in
def V : Type := {O : Finset (Pl E) // ∃ w, O = {w, AutomorphyLiftingStatement.conjPlace E w}}
variable {E}
abbrev cP (w : Pl E) : Pl E := AutomorphyLiftingStatement.conjPlace E w
open Classical in
def orb (w : Pl E) : V E := ⟨{w, cP w}, w, rfl⟩
abbrev Ov (v : V E) : Type := {w : Pl E // w ∈ v.1}
def cO {v : V E} (w : Ov v) : Ov v := ⟨cP w.1, by
  classical
  obtain ⟨u, hu⟩ := v.2
  have := w.2
  simp only [hu, Finset.mem_insert, Finset.mem_singleton] at this ⊢
  rcases this with h | h <;> simp [h, AutomorphyLiftingStatement.cPl_cPl]⟩
def chosenPlaceAbove₂ (v : V E) : Ov v := ⟨v.2.choose, by
  classical
  have h := v.2.choose_spec
  generalize v.2.choose = u at h
  rw [h]; convert Finset.mem_insert_self _ _⟩
def Split (v : V E) : Prop := ∀ w : Ov v, cP w.1 ≠ w.1
def cL {w u : Pl E} (h : cP w = u) : Fv E w →+* Fv E u := DefiniteUnitaryGroup.cw (cA E) h
def SemilocalCompletion (v : V E) : Type := (w : Ov v) → Fv E w.1
instance (v : V E) : NormedCommRing (SemilocalCompletion v) := inferInstanceAs (NormedCommRing ((w : Ov v) → Fv E w.1))
def evO {v : V E} (w : Ov v) : SemilocalCompletion v →+* Fv E w.1 := Pi.evalRingHom (fun w : Ov v => Fv E w.1) w
def cV (v : V E) : SemilocalCompletion v →+* SemilocalCompletion v := RingHom.pi (f := fun w : Ov v => Fv E w.1) fun w =>
  (cL (AutomorphyLiftingStatement.cPl_cPl w.1)).comp (evO (cO w))
theorem cL_cL {w u t : Pl E} (h : cP w = u) (h' : cP u = t) (e : w = t) (x) : cL h' (cL h x) = e ▸ x := by
  subst e; exact DefiniteUnitaryGroup.localConj_localConj₂ _ h h' x
instance (v : V E) : StarRing (SemilocalCompletion v) where
  star := cV v
  star_involutive x := funext fun w => by
    have e : cO (cO w) = w := Subtype.ext (AutomorphyLiftingStatement.cPl_cPl w.1)
    have : ∀ (u : Ov v) (_ : u = w) (h : cP u.1 = (cO w).1), cL (AutomorphyLiftingStatement.cPl_cPl w.1) (cL h (x u)) = x w := by
      rintro u rfl h; exact DefiniteUnitaryGroup.localConj_localConj₂ _ h _ _
    exact this _ e (AutomorphyLiftingStatement.cPl_cPl _)
  star_mul x y := (map_mul _ x y).trans (mul_comm _ _)
  star_add := map_add _
def prf (v : V E) : AutomorphicRepresentationsGL.FiniteAdeles₄ E →+* SemilocalCompletion v := RingHom.pi (f := fun w : Ov v => Fv E w.1) fun w => AutomorphicRepresentationsGL.ev w.1
theorem finiteAdeleProjection_star (v : V E) (x) : prf v (star x) = star (prf v x) :=
  funext fun w => DefiniteUnitaryGroup.c_apply (cA E) (AutomorphyLiftingStatement.cPl_cPl w.1) x
def prA (v : V E) : AdeleRingProduct E →+* SemilocalCompletion v := (prf v).comp (RingHom.snd _ _)
theorem adeleProjection_star (v : V E) (x) : prA v (star x) = star (prA v x) := finiteAdeleProjection_star v x.2
theorem eC_map_star (w : AutomorphicRepresentationsGL.CP E) (x : AdeleRingProduct E) : eC w (star x) = star (eC w x) := rfl
theorem φK_star (x : E) : φK E (star x) = star (φK E x) := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ((cA E).ext x).symm
  · exact absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))
  · exact IsCMField.complexEmbedding_complexConj E _ x
instance (v : V E) : Invertible (2 : SemilocalCompletion v) := by
  rw [← map_ofNat ((prA v).comp (φK E)) 2]; exact (invertibleOfNonzero two_ne_zero).map _
instance : Invertible (2 : AdeleRingProduct E) := by
  rw [← map_ofNat (φK E) 2]; exact (invertibleOfNonzero two_ne_zero).map _
end UnitaryLift
