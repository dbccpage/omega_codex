import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham
namespace UnitaryAsFixedPoints
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
abbrev I2 := UnitaryLift.EvenUnitaryIndex 2
abbrev FiniteAdelicGL₉ (E : Type) [Field E] [NumberField E] := GL I2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
theorem cmp_val {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl E) (A : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    (ArithmeticGroupCohomology.localComponentGL w A).val = A.val.map (AutomorphicRepresentationsGL.ev w) := rfl
theorem cmp_loc {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl E) (x : GL ι (Fv E w)) :
    ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {ι : Type} [Fintype ι] [DecidableEq ι] {w w' : Pl E} (h : w' ≠ w) (x : GL ι (Fv E w)) :
    ArithmeticGroupCohomology.localComponentGL w' (ArithmeticGroupCohomology.localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem gl_ext {g g' : FiniteAdelicGL₉ E} (h : ∀ w, ArithmeticGroupCohomology.localComponentGL w g = ArithmeticGroupCohomology.localComponentGL w g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w =>
    congrArg (fun x : GL I2 (Fv E w) => x.val a b) (h w))
section T
variable {A : Type} [CommRing A] [StarRing A]
def tw (X : GL I2 A) : GL I2 A where
  val := (UnitaryLift.EvenFormMatrix 2 A) * (X⁻¹).valᴴ * (UnitaryLift.EvenFormMatrix 2 A)
  inv := (UnitaryLift.EvenFormMatrix 2 A) * X.valᴴ * (UnitaryLift.EvenFormMatrix 2 A)
  val_inv := by
    have e : (X⁻¹).valᴴ * X.valᴴ = 1 := by rw [← conjTranspose_mul]; simp
    calc _ = (UnitaryLift.EvenFormMatrix 2 A) * ((X⁻¹).valᴴ * ((UnitaryLift.EvenFormMatrix 2 A) * (UnitaryLift.EvenFormMatrix 2 A)) * X.valᴴ) * (UnitaryLift.EvenFormMatrix 2 A) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one, e, Matrix.mul_one, UnitaryLift.evenFormMatrix_mul_self]
  inv_val := by
    have e : X.valᴴ * (X⁻¹).valᴴ = 1 := by rw [← conjTranspose_mul]; simp
    calc _ = (UnitaryLift.EvenFormMatrix 2 A) * (X.valᴴ * ((UnitaryLift.EvenFormMatrix 2 A) * (UnitaryLift.EvenFormMatrix 2 A)) * (X⁻¹).valᴴ) * (UnitaryLift.EvenFormMatrix 2 A) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one, e, Matrix.mul_one, UnitaryLift.evenFormMatrix_mul_self]
theorem tw_val (X : GL I2 A) : (tw X).val = (UnitaryLift.EvenFormMatrix 2 A) * (X⁻¹).valᴴ * (UnitaryLift.EvenFormMatrix 2 A) := rfl
theorem tw_mul (X Y : GL I2 A) : tw (X * Y) = tw X * tw Y := by
  refine Units.ext ?_
  rw [Units.val_mul, tw_val, tw_val, tw_val, _root_.mul_inv_rev, Units.val_mul, conjTranspose_mul]
  calc _ = (UnitaryLift.EvenFormMatrix 2 A) * (X⁻¹).valᴴ * 1 * (Y⁻¹).valᴴ * (UnitaryLift.EvenFormMatrix 2 A) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [← UnitaryLift.evenFormMatrix_mul_self (n := 2) (A := A)]; simp only [Matrix.mul_assoc]
theorem tw_tw (X : GL I2 A) : tw (tw X) = X := by
  refine Units.ext ?_
  have e : ((tw X)⁻¹).val = UnitaryLift.EvenFormMatrix 2 A * X.valᴴ * UnitaryLift.EvenFormMatrix 2 A := rfl
  rw [tw_val, e]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, UnitaryLift.evenFormMatrix_conjTranspose]
  calc _ = (UnitaryLift.EvenFormMatrix 2 A * UnitaryLift.EvenFormMatrix 2 A) * X.val * (UnitaryLift.EvenFormMatrix 2 A * UnitaryLift.EvenFormMatrix 2 A) := by simp only [Matrix.mul_assoc]
    _ = X.val := by rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]
theorem mem_iff (X : GL I2 A) : X ∈ UnitaryLift.UG (UnitaryLift.EvenFormMatrix 2 A) ↔ tw X = X := by
  have hi : X.val * (X⁻¹).val = 1 := by simp
  have hj : (X⁻¹).valᴴ * X.valᴴ = 1 := by rw [← conjTranspose_mul, hi, conjTranspose_one]
  have hk : X.valᴴ * (X⁻¹).valᴴ = 1 := mul_eq_one_comm.1 hj
  constructor
  · intro (h : X.val * (UnitaryLift.EvenFormMatrix 2 A) * X.valᴴ = (UnitaryLift.EvenFormMatrix 2 A))
    refine Units.ext ?_
    rw [tw_val]
    calc _ = (X.val * (UnitaryLift.EvenFormMatrix 2 A) * X.valᴴ) * (X⁻¹).valᴴ * (UnitaryLift.EvenFormMatrix 2 A) := by rw [h]
      _ = X.val * (UnitaryLift.EvenFormMatrix 2 A) * (X.valᴴ * (X⁻¹).valᴴ) * (UnitaryLift.EvenFormMatrix 2 A) := by simp only [Matrix.mul_assoc]
      _ = X.val := by rw [hk, Matrix.mul_one, Matrix.mul_assoc, UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one]
  · intro h
    have h' : (UnitaryLift.EvenFormMatrix 2 A) * (X⁻¹).valᴴ * (UnitaryLift.EvenFormMatrix 2 A) = X.val := congrArg Units.val h
    show X.val * (UnitaryLift.EvenFormMatrix 2 A) * X.valᴴ = (UnitaryLift.EvenFormMatrix 2 A)
    calc _ = ((UnitaryLift.EvenFormMatrix 2 A) * (X⁻¹).valᴴ * (UnitaryLift.EvenFormMatrix 2 A)) * (UnitaryLift.EvenFormMatrix 2 A) * X.valᴴ := by rw [h']
      _ = (UnitaryLift.EvenFormMatrix 2 A) * ((X⁻¹).valᴴ * ((UnitaryLift.EvenFormMatrix 2 A) * (UnitaryLift.EvenFormMatrix 2 A)) * X.valᴴ) := by simp only [Matrix.mul_assoc]
      _ = (UnitaryLift.EvenFormMatrix 2 A) := by rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one, hj, Matrix.mul_one]
end T
theorem cmp_tw (p : Pl E) (X : FiniteAdelicGL₉ E) : (ArithmeticGroupCohomology.localComponentGL p (tw X)).val =
    UnitaryLift.EvenFormMatrix 2 (Fv E p) * (((ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) X)⁻¹).val.map (UnitaryLift.cL (AutomorphyLiftingStatement.cPl_cPl p)))ᵀ * UnitaryLift.EvenFormMatrix 2 (Fv E p) := by
  have e : ((X⁻¹).valᴴ).map (AutomorphicRepresentationsGL.ev p) = (((ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) X)⁻¹).val.map (UnitaryLift.cL (AutomorphyLiftingStatement.cPl_cPl p)))ᵀ := by
    rw [← map_inv]
    refine Matrix.ext fun i j => ?_
    exact DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) (AutomorphyLiftingStatement.cPl_cPl p) ((X⁻¹).val j i)
  have hS : (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).map (AutomorphicRepresentationsGL.ev p) = UnitaryLift.EvenFormMatrix 2 (Fv E p) := by
    simp [UnitaryLift.EvenFormMatrix, Matrix.fromBlocks_map, Matrix.map_one]
  rw [cmp_val, tw_val, Matrix.map_mul, Matrix.map_mul, hS, e]
theorem cmp_tw_congr (p : Pl E) {X Y : FiniteAdelicGL₉ E} (h : ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) X = ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) Y) :
    ArithmeticGroupCohomology.localComponentGL p (tw X) = ArithmeticGroupCohomology.localComponentGL p (tw Y) :=
  Units.ext (by rw [cmp_tw, cmp_tw, h])
theorem cmp_tw_one (p : Pl E) {X : FiniteAdelicGL₉ E} (h : ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP p) X = 1) : ArithmeticGroupCohomology.localComponentGL p (tw X) = 1 := by
  refine Units.ext ?_
  rw [cmp_tw, h]
  simp [UnitaryLift.EvenFormMatrix, fromBlocks_multiply]
theorem comm_loc (w : Pl E) (hw : UnitaryLift.cP w ≠ w) (a b : GL I2 (Fv E w)) :
    ArithmeticGroupCohomology.localToAdelicGL w a * tw (ArithmeticGroupCohomology.localToAdelicGL w b) = tw (ArithmeticGroupCohomology.localToAdelicGL w b) * ArithmeticGroupCohomology.localToAdelicGL w a := gl_ext fun p => by
  rw [map_mul, map_mul]
  by_cases h : p = w
  · subst h
    rw [cmp_tw_one p (cmp_loc_ne hw b)]
    simp
  · rw [cmp_loc_ne h a]
    simp
def emb (w : Pl E) (x : GL I2 (Fv E w)) : FiniteAdelicGL₉ E := ArithmeticGroupCohomology.localToAdelicGL w x * tw (ArithmeticGroupCohomology.localToAdelicGL w x)
theorem emb_fix (w : Pl E) (hw : UnitaryLift.cP w ≠ w) (x : GL I2 (Fv E w)) : tw (emb w x) = emb w x := by
  rw [emb, tw_mul, tw_tw, comm_loc w hw x x]
theorem emb_mul (w : Pl E) (hw : UnitaryLift.cP w ≠ w) (x y : GL I2 (Fv E w)) : emb w (x * y) = emb w x * emb w y := by
  simp only [emb, map_mul, tw_mul]
  calc _ = ArithmeticGroupCohomology.localToAdelicGL w x * (ArithmeticGroupCohomology.localToAdelicGL w y * tw (ArithmeticGroupCohomology.localToAdelicGL w x)) * tw (ArithmeticGroupCohomology.localToAdelicGL w y) := by simp only [mul_assoc]
    _ = _ := by rw [comm_loc w hw y x]; simp only [mul_assoc]
theorem cmp_emb_self (w : Pl E) (hw : UnitaryLift.cP w ≠ w) (x : GL I2 (Fv E w)) : ArithmeticGroupCohomology.localComponentGL w (emb w x) = x := by
  rw [emb, map_mul, cmp_loc, cmp_tw_one w (cmp_loc_ne hw x), mul_one]
theorem cmp_emb_ne (w u : Pl E) (h1 : u ≠ w) (h2 : u ≠ UnitaryLift.cP w) (x : GL I2 (Fv E w)) :
    ArithmeticGroupCohomology.localComponentGL u (emb w x) = 1 := by
  have h3 : UnitaryLift.cP u ≠ w := fun e => h2 (by rw [← e]; exact (AutomorphyLiftingStatement.cPl_cPl u).symm)
  rw [emb, map_mul, cmp_loc_ne h1, cmp_tw_one u (cmp_loc_ne h3 x), mul_one]
def jU (w : Pl E) (hw : UnitaryLift.cP w ≠ w) : GL (Fin 4) (Fv E w) →* ArithmeticGroupCohomology.UUa E :=
  MonoidHom.mk' (fun g => ⟨emb w (ArithmeticGroupCohomology.reindexGLFour.symm g), (mem_iff _).2 (emb_fix w hw _)⟩) fun a b =>
    Subtype.ext (by
      show emb w (ArithmeticGroupCohomology.reindexGLFour.symm (a * b)) = emb w (ArithmeticGroupCohomology.reindexGLFour.symm a) * emb w (ArithmeticGroupCohomology.reindexGLFour.symm b)
      rw [map_mul, emb_mul w hw])
theorem isLocUU_localUnitaryEmbedding (w : Pl E) (hw : UnitaryLift.cP w ≠ w) : ArithmeticGroupCohomology.IsUnitaryLocalEmbedding w (jU w hw) where
  self g := by
    show ArithmeticGroupCohomology.reindexGLFour (ArithmeticGroupCohomology.localComponentGL w (emb w (ArithmeticGroupCohomology.reindexGLFour.symm g))) = g
    rw [cmp_emb_self w hw, MulEquiv.apply_symm_apply]
  other g u h1 h2 := by
    show ArithmeticGroupCohomology.reindexGLFour (ArithmeticGroupCohomology.localComponentGL u (emb w (ArithmeticGroupCohomology.reindexGLFour.symm g))) = 1
    rw [cmp_emb_ne w u h1 h2, map_one]
theorem eq_of (w : Pl E) (x y : ArithmeticGroupCohomology.UUa E) (h : ArithmeticGroupCohomology.unitaryComponent w x = ArithmeticGroupCohomology.unitaryComponent w y)
    (ho : ∀ u, u ≠ w → u ≠ UnitaryLift.cP w → ArithmeticGroupCohomology.unitaryComponent u x = ArithmeticGroupCohomology.unitaryComponent u y) : x = y := by
  have hc : ∀ q, q = w → ArithmeticGroupCohomology.localComponentGL q x.1 = ArithmeticGroupCohomology.localComponentGL q y.1 := by
    rintro _ rfl
    exact ArithmeticGroupCohomology.reindexGLFour.injective h
  have ex : tw x.1 = x.1 := (mem_iff x.1).1 x.2
  have ey : tw y.1 = y.1 := (mem_iff y.1).1 y.2
  refine Subtype.ext (gl_ext fun p => ?_)
  by_cases h1 : p = w
  · exact hc p h1
  by_cases h2 : p = UnitaryLift.cP w
  · calc ArithmeticGroupCohomology.localComponentGL p x.1 = ArithmeticGroupCohomology.localComponentGL p (tw x.1) := by rw [ex]
      _ = ArithmeticGroupCohomology.localComponentGL p (tw y.1) := cmp_tw_congr p (hc _ (by rw [h2]; exact AutomorphyLiftingStatement.cPl_cPl w))
      _ = ArithmeticGroupCohomology.localComponentGL p y.1 := by rw [ey]
  · exact ArithmeticGroupCohomology.reindexGLFour.injective (ho p h1 h2)
end UnitaryAsFixedPoints
theorem localUnitaryEmbedding_holds : ArithmeticGroupCohomology.UnitaryLocalEmbeddingExists := by
  intro E _ _ _ w hw
  refine ⟨UnitaryAsFixedPoints.jU w hw, UnitaryAsFixedPoints.isLocUU_localUnitaryEmbedding w hw, fun j hj => MonoidHom.ext fun g => ?_⟩
  have hl := UnitaryAsFixedPoints.isLocUU_localUnitaryEmbedding w hw
  exact UnitaryAsFixedPoints.eq_of w _ _ ((hj.self g).trans (hl.self g).symm) fun u h1 h2 =>
    (hj.other g u h1 h2).trans (hl.other g u h1 h2).symm
end LocallySymmetricDeRham
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.LocallySupportedAdeles
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def ez (w : Pl E) : Fv E w →+ AutomorphicRepresentationsGL.FiniteAdeles₄ E where
  toFun t := AutomorphicRepresentationsGL.upd w 0 t
  map_zero' := AutomorphicRepresentationsGL.ext_ev fun p => by
    by_cases h : p = w
    · subst h; simp [AutomorphicRepresentationsGL.ev_update_self]
    · simp [AutomorphicRepresentationsGL.ev_update_ne h]
  map_add' a b := AutomorphicRepresentationsGL.ext_ev fun p => by
    by_cases h : p = w
    · subst h; simp [AutomorphicRepresentationsGL.ev_update_self]
    · simp [AutomorphicRepresentationsGL.ev_update_ne h]
theorem ev_singleAdele (w : Pl E) (t : Fv E w) : AutomorphicRepresentationsGL.ev w (ez w t) = t := AutomorphicRepresentationsGL.ev_update_self _ _ _
theorem ev_singleAdele_of_ne {w p : Pl E} (h : p ≠ w) (t : Fv E w) : AutomorphicRepresentationsGL.ev p (ez w t) = 0 :=
  (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (map_zero _)
theorem mul_singleAdele₂ (x : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (w : Pl E) (t : Fv E w) : x * ez w t = ez w (AutomorphicRepresentationsGL.ev w x * t) :=
  AutomorphicRepresentationsGL.ext_ev fun p => by
    by_cases h : p = w
    · subst h; rw [map_mul, ev_singleAdele, ev_singleAdele]
    · rw [map_mul, ev_singleAdele_of_ne h, ev_singleAdele_of_ne h, mul_zero]
theorem val_star (x : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (p : Pl E) :
    Valued.v (AutomorphicRepresentationsGL.ev (UnitaryLift.cP p) (star x)) = Valued.v (AutomorphicRepresentationsGL.ev p x) := (UnitaryLift.cA E).val x p
theorem val_star' (x : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (w : Pl E) :
    Valued.v (AutomorphicRepresentationsGL.ev w (star x)) = Valued.v (AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) x) := by
  have h : ∀ q, q = w → Valued.v (AutomorphicRepresentationsGL.ev q (star x)) = Valued.v (AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) x) →
      Valued.v (AutomorphicRepresentationsGL.ev w (star x)) = Valued.v (AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) x) := by
    rintro _ rfl h; exact h
  exact h _ (AutomorphyLiftingStatement.cPl_cPl w) (val_star x (UnitaryLift.cP w))
theorem ev_eq_zero {w : Pl E} {x : Fv E w} : Valued.v x = 0 ↔ x = 0 := map_eq_zero _
variable (E) in
abbrev FiniteAdelicVectors : Type := UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ E
def T : FiniteAdelicVectors E →+ FiniteAdelicVectors E where
  toFun x := UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) *ᵥ star x
  map_zero' := by simp
  map_add' x y := by rw [star_add, mulVec_add]
theorem T_apply (x : FiniteAdelicVectors E) (i : UnitaryLift.EvenUnitaryIndex 2) : T x i = star (x i.swap) := by
  show (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) *ᵥ star x) i = _
  rcases i with i | i <;> simp [UnitaryLift.EvenFormMatrix, mulVec, dotProduct, Fintype.sum_sum_type, one_apply]
theorem T_T (x : FiniteAdelicVectors E) : T (T x) = x := by
  funext i; rw [T_apply, T_apply, Sum.swap_swap, star_star]
theorem T_smul (b : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (x : FiniteAdelicVectors E) : T (b • x) = star b • T x := by
  funext i; simp [T_apply]
def LocalVectorEmbedding (w : Pl E) : (Fin 4 → Fv E w) →+ FiniteAdelicVectors E where
  toFun a i := ez w (a (ArithmeticGroupCohomology.ix4 i))
  map_zero' := by funext i; simp
  map_add' a b := by funext i; simp
theorem localVectorEmbedding_apply (w : Pl E) (a : Fin 4 → Fv E w) (i : UnitaryLift.EvenUnitaryIndex 2) : LocalVectorEmbedding w a i = ez w (a (ArithmeticGroupCohomology.ix4 i)) := rfl
theorem ev_localVectorEmbedding (w : Pl E) (a) (i) : AutomorphicRepresentationsGL.ev w (LocalVectorEmbedding w a i) = a (ArithmeticGroupCohomology.ix4 i) := ev_singleAdele _ _
theorem ev_localVectorEmbedding_of_ne {w p : Pl E} (h : p ≠ w) (a) (i) : AutomorphicRepresentationsGL.ev p (LocalVectorEmbedding w a i) = 0 := ev_singleAdele_of_ne h _
theorem ev_involution_localVectorEmbedding_of_ne {w p : Pl E} (h : UnitaryLift.cP p ≠ w) (a) (i) : AutomorphicRepresentationsGL.ev p (T (LocalVectorEmbedding w a) i) = 0 := by
  rw [T_apply, ← ev_eq_zero, val_star', ev_localVectorEmbedding_of_ne h, map_zero]
def cm (w : Pl E) (M : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : Matrix (Fin 4) (Fin 4) (Fv E w) :=
  fun p q => AutomorphicRepresentationsGL.ev w (M (ArithmeticGroupCohomology.ix4.symm p) (ArithmeticGroupCohomology.ix4.symm q))
theorem mulVec_localVectorEmbedding (w : Pl E) (M : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (a) :
    M *ᵥ LocalVectorEmbedding w a = LocalVectorEmbedding w (cm w M *ᵥ a) := by
  funext i
  show ∑ k, M i k * ez w (a (ArithmeticGroupCohomology.ix4 k)) = ez w (∑ q, cm w M (ArithmeticGroupCohomology.ix4 i) q * a q)
  rw [map_sum]
  simp_rw [mul_singleAdele₂]
  exact Fintype.sum_equiv ArithmeticGroupCohomology.ix4 _ _ fun k => by simp [cm]
theorem smul_localVectorEmbedding (w : Pl E) (b : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a) : b • LocalVectorEmbedding w a = LocalVectorEmbedding w (AutomorphicRepresentationsGL.ev w b • a) := by
  funext i
  show b * ez w _ = ez w (AutomorphicRepresentationsGL.ev w b * _)
  rw [mul_singleAdele₂]
theorem cm_gl (w : Pl E) (g : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : cm w g.val = (ArithmeticGroupCohomology.reindexGLFour (ArithmeticGroupCohomology.localComponentGL w g)).val := rfl
theorem cm_inv (w : Pl E) (g : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    cm w ((g⁻¹).val)ᵀ = (((ArithmeticGroupCohomology.reindexGLFour (ArithmeticGroupCohomology.localComponentGL w g))⁻¹).val)ᵀ := by
  rw [← map_inv, ← map_inv]; rfl
theorem mul_hyperbolicForm_of_similitude (g : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (ν : AutomorphicRepresentationsGL.FiniteAdeles₄ E)
    (h : g.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.val = ν • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    g.val * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) = ν • (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (g⁻¹).valᴴ) := by
  have hj : (g⁻¹).valᴴ * g.valᴴ = 1 := by rw [← conjTranspose_mul]; simp
  have h1 : UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.val = ν • ((g⁻¹).valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
    calc _ = ((g⁻¹).valᴴ * g.valᴴ) * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.val := by rw [hj, Matrix.one_mul]
      _ = (g⁻¹).valᴴ * (g.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.val) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_smul]
  calc _ = (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) * g.val * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
        rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul]
    _ = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.val) * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
        simp only [Matrix.mul_assoc]
    _ = ν • (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (g⁻¹).valᴴ * (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) := by
        rw [h1]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = _ := by rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one]
theorem star_mulVec_t (A : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (x : FiniteAdelicVectors E) :
    Aᴴ *ᵥ star x = star (Aᵀ *ᵥ x) := by
  funext i
  simp [mulVec, dotProduct]
theorem mulVec_T (g : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (ν : AutomorphicRepresentationsGL.FiniteAdeles₄ E)
    (h : g.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.val = ν • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (x : FiniteAdelicVectors E) :
    g.val *ᵥ T x = ν • T (((g⁻¹).val)ᵀ *ᵥ x) := by
  show g.val *ᵥ (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) *ᵥ star x) = ν • (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) *ᵥ star (((g⁻¹).val)ᵀ *ᵥ x))
  rw [mulVec_mulVec, mul_hyperbolicForm_of_similitude g ν h, ← star_mulVec_t, mulVec_mulVec, smul_mulVec]
theorem conjTranspose_mul_form_mul_of_mul_form_mul_conjTranspose₂ (g : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (h : g.val * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.valᴴ = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    g.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.val = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
  have hi : (g⁻¹).val * g.val = 1 := by simp
  have h1 : UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.valᴴ = (g⁻¹).val * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
    calc _ = ((g⁻¹).val * g.val) * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.valᴴ := by rw [hi, Matrix.one_mul]
      _ = (g⁻¹).val * (g.val * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.valᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h]
  have h2 : g.valᴴ = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (g⁻¹).val * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
    calc _ = (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) * g.valᴴ := by rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul]
      _ = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.valᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_assoc]
  calc _ = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (g⁻¹).val * (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) * g.val := by
        rw [h2]; simp only [Matrix.mul_assoc]
    _ = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * ((g⁻¹).val * g.val) := by
        rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [hi, Matrix.mul_one]
theorem dec_AX {w : Pl E} (hw : UnitaryLift.cP w ≠ w) (x : FiniteAdelicVectors E) : ∃ a b, ∀ i,
    AutomorphicRepresentationsGL.ev w ((x - LocalVectorEmbedding w a - T (LocalVectorEmbedding w b)) i) = 0 ∧ AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) ((x - LocalVectorEmbedding w a - T (LocalVectorEmbedding w b)) i) = 0 := by
  refine ⟨fun q => AutomorphicRepresentationsGL.ev w (x (ArithmeticGroupCohomology.ix4.symm q)), fun q => AutomorphicRepresentationsGL.ev w (T x (ArithmeticGroupCohomology.ix4.symm q)), fun i => ⟨?_, ?_⟩⟩
  · have h : UnitaryLift.cP w ≠ w := hw
    simp only [Pi.sub_apply, map_sub, ev_localVectorEmbedding, ev_involution_localVectorEmbedding_of_ne h, Equiv.symm_apply_apply, sub_self]
  · set b : Fin 4 → Fv E w := fun q => AutomorphicRepresentationsGL.ev w (T x (ArithmeticGroupCohomology.ix4.symm q))
    have e : x - T (LocalVectorEmbedding w b) = T (T x - LocalVectorEmbedding w b) := by rw [map_sub, T_T]
    have h0 : AutomorphicRepresentationsGL.ev (UnitaryLift.cP w) ((x - T (LocalVectorEmbedding w b)) i) = 0 := by
      rw [e, T_apply, ← ev_eq_zero, val_star, Pi.sub_apply, map_sub, ev_localVectorEmbedding, ev_eq_zero]
      simp [b]
    have h1 : (x - LocalVectorEmbedding w (fun q => AutomorphicRepresentationsGL.ev w (x (ArithmeticGroupCohomology.ix4.symm q))) - T (LocalVectorEmbedding w b)) i =
        (x - T (LocalVectorEmbedding w b)) i - LocalVectorEmbedding w (fun q => AutomorphicRepresentationsGL.ev w (x (ArithmeticGroupCohomology.ix4.symm q))) i := by
      simp only [Pi.sub_apply]; ring
    rw [h1, map_sub, h0, ev_localVectorEmbedding_of_ne hw, sub_zero]
end ModularityOverCMFields.LocallySupportedAdeles
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.LocallySupportedAdeles
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def cf (v : Pl E) : 𝓞 E →+* Fv E v := (AutomorphicRepresentationsGL.ev v).comp ((algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).comp (algebraMap (𝓞 E) E))
def ga : 𝓞 E →+* AutomorphicRepresentationsGL.FiniteAdeles₄ E := (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).comp (algebraMap (𝓞 E) E)
theorem ev_integerToAdele (v : Pl E) (b : 𝓞 E) : AutomorphicRepresentationsGL.ev v (ga b) = cf v b := rfl
theorem valuation_integerToLocal (v : Pl E) (b : 𝓞 E) : Valued.v (cf v b) = v.valuation E (algebraMap (𝓞 E) E b) :=
  IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
theorem valuation_integerToLocal_le_one (v : Pl E) (b : 𝓞 E) : Valued.v (cf v b) ≤ 1 := by
  rw [valuation_integerToLocal]; exact v.valuation_le_one b
theorem valuation_integerToLocal_lt_one {v : Pl E} {b : 𝓞 E} (h : b ∈ v.asIdeal) : Valued.v (cf v b) < 1 := by
  rw [valuation_integerToLocal]; exact (v.valuation_lt_one_iff_mem b).2 h
theorem valuation_integerToLocal_eq_one {v : Pl E} {b : 𝓞 E} (h : b ∉ v.asIdeal) : Valued.v (cf v b) = 1 :=
  le_antisymm (valuation_integerToLocal_le_one v b) (not_lt.1 fun h' => h ((v.valuation_lt_one_iff_mem b).1 (by rwa [valuation_integerToLocal] at h')))
theorem cop_false {R : Type} [CommRing R] (J : Ideal R) (hJ : J ≠ ⊤) {a b : ℕ} (hc : a.Coprime b)
    (ha : (a : R) ∈ J) (hb : (b : R) ∈ J) : False := by
  obtain ⟨x, y, h⟩ := Nat.isCoprime_iff_coprime.2 hc
  have h' : (x : R) * a + (y : R) * b = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → R) h
  exact hJ ((Ideal.eq_top_iff_one J).2 (h' ▸ J.add_mem (J.mul_mem_left _ ha) (J.mul_mem_left _ hb)))
theorem nat_not_mem {w : Pl E} {l m : ℕ} (hc : l.Coprime m) (hl : (l : 𝓞 E) ∈ w.asIdeal) : (m : 𝓞 E) ∉ w.asIdeal :=
  fun h => cop_false w.asIdeal w.isPrime.ne_top hc hl h
theorem mem_Ohat_iff_valuation_le_one {x : AutomorphicRepresentationsGL.FiniteAdeles₄ E} : x ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E ↔ ∀ v, Valued.v (AutomorphicRepresentationsGL.ev v x) ≤ 1 :=
  forall_congr' fun _ => Valued.toNormedField.norm_le_one_iff
theorem int_scale (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : ∃ n : ℕ, 0 < n ∧ (n : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * a ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := by
  classical
  have hfin : {v : Pl E | ¬ ‖AutomorphicRepresentationsGL.ev v a‖ ≤ 1}.Finite := by
    have := a.2
    rw [Filter.eventually_cofinite] at this
    refine this.subset fun v hv h => hv ?_
    exact (SymplecticTransfer.mem_int_iff _).1 h
  choose d hd0 hd using fun v : Pl E => SymplecticTransfer.exists_small v ‖AutomorphicRepresentationsGL.ev v a‖
  set D : 𝓞 E := ∏ v ∈ hfin.toFinset, d v with hD
  have D0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => hd0 v
  have nrm : ∀ (v : Pl E) (b : 𝓞 E), ‖cf v b‖ ≤ 1 := fun v b => Valued.toNormedField.norm_le_one_iff.2 (valuation_integerToLocal_le_one v b)
  have hDw : ∀ w : Pl E, ‖cf w D * AutomorphicRepresentationsGL.ev w a‖ ≤ 1 := fun w => by
    by_cases hw : w ∈ hfin.toFinset
    · rw [hD, ← Finset.mul_prod_erase _ _ hw, map_mul, norm_mul, norm_mul]
      calc _ = ‖cf w (∏ v ∈ hfin.toFinset.erase w, d v)‖ * (‖cf w (d w)‖ * ‖AutomorphicRepresentationsGL.ev w a‖) := by ring
        _ ≤ 1 * 1 := mul_le_mul (nrm _ _) (hd w) (by positivity) zero_le_one
        _ = 1 := one_mul 1
    · have h : ‖AutomorphicRepresentationsGL.ev w a‖ ≤ 1 := by simpa using hw
      rw [norm_mul]; exact mul_le_one₀ (nrm _ _) (norm_nonneg _) h
  obtain ⟨e, he⟩ : D ∣ (Ideal.absNorm (Ideal.span {D}) : 𝓞 E) := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)
  have hA : 0 < Ideal.absNorm (Ideal.span {D}) := Nat.pos_of_ne_zero fun h => by
    rw [Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot] at h; exact D0 h
  refine ⟨_, hA, fun v => ?_⟩
  have : AutomorphicRepresentationsGL.ev v ((Ideal.absNorm (Ideal.span {D}) : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * a) = cf v e * (cf v D * AutomorphicRepresentationsGL.ev v a) := by
    rw [map_mul, map_natCast, ← map_natCast (cf v), he, map_mul]; ring
  rw [this, norm_mul]
  exact mul_le_one₀ (nrm _ _) (norm_nonneg _) (hDw v)
theorem cover {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] (K : Set A)
    (hK : IsCompact K) (H : AddSubgroup A) (hH : IsOpen (H : Set A)) (h : ∀ y ∈ K, ∃ n : ℕ, 0 < n ∧ n • y ∈ H) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ K, N • x ∈ H := by
  classical
  choose! n hn0 hn using h
  have hop : ∀ y, IsOpen ((fun x => x - y) ⁻¹' (H : Set A)) := fun y =>
    hH.preimage (continuous_id.sub continuous_const)
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover (fun y => (fun x => x - y) ⁻¹' (H : Set A))
    (fun y _ => (hop y).mem_nhds (by simp [H.zero_mem]))
  refine ⟨∏ y ∈ t, n y, Finset.prod_pos fun y hy => hn0 y (ht y hy), fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov hx)
  obtain ⟨q, hq⟩ : n y ∣ ∏ y ∈ t, n y := Finset.dvd_prod_of_mem _ hy
  have e : x = (x - y) + y := by abel
  rw [e, smul_add]
  refine H.add_mem (H.nsmul_mem hxy _) ?_
  rw [hq, mul_comm, mul_smul]
  exact H.nsmul_mem (hn y (ht y hy)) _
variable (E) in
def IntegralAdelicLattice₃ : AddSubgroup (FiniteAdelicVectors E) := AddSubgroup.pi Set.univ fun _ => (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).toAddSubgroup
theorem mem_integralAdelicLattice₂ {x : FiniteAdelicVectors E} : x ∈ IntegralAdelicLattice₃ E ↔ ∀ i, x i ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E :=
  ⟨fun h i => h i (Set.mem_univ _), fun h i _ => h i⟩
theorem isOpen_integralAdelicLattice₃ : IsOpen (IntegralAdelicLattice₃ E : Set (FiniteAdelicVectors E)) := by
  have : (IntegralAdelicLattice₃ E : Set (FiniteAdelicVectors E)) = Set.pi Set.univ fun _ => (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
    ext x; simp [mem_integralAdelicLattice₂, Set.mem_pi]
  rw [this]
  exact isOpen_set_pi Set.finite_univ fun _ _ => AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄
theorem isCompact_integralAdelicLattice₃ : IsCompact (IntegralAdelicLattice₃ E : Set (FiniteAdelicVectors E)) := by
  have : (IntegralAdelicLattice₃ E : Set (FiniteAdelicVectors E)) = Set.pi Set.univ fun _ => (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
    ext x; simp [mem_integralAdelicLattice₂, Set.mem_pi]
  rw [this]
  exact isCompact_univ_pi fun _ => AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄
theorem vec_scale (y : FiniteAdelicVectors E) : ∃ n : ℕ, 0 < n ∧ n • y ∈ IntegralAdelicLattice₃ E := by
  choose n h0 h using fun i => int_scale (y i)
  refine ⟨∏ i, n i, Finset.prod_pos fun i _ => h0 i, mem_integralAdelicLattice₂.2 fun i => ?_⟩
  obtain ⟨q, hq⟩ : n i ∣ ∏ i, n i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rw [Pi.smul_apply, hq, nsmul_eq_mul]
  push_cast
  rw [mul_comm (n i : AutomorphicRepresentationsGL.FiniteAdeles₄ E), mul_assoc]
  exact (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).mul_mem (natCast_mem (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) q) (h i)
theorem lat_bounds (L : AddSubgroup (FiniteAdelicVectors E)) (ho : IsOpen (L : Set (FiniteAdelicVectors E))) (hc : IsCompact (L : Set (FiniteAdelicVectors E)))
    (tors : ∀ y : FiniteAdelicVectors E, ∃ n : ℕ, 0 < n ∧ n • y ∈ L) : ∃ N C : ℕ, 0 < N ∧ 0 < C ∧
    (∀ x ∈ IntegralAdelicLattice₃ E, N • x ∈ L) ∧ ∀ x ∈ L, C • x ∈ IntegralAdelicLattice₃ E := by
  obtain ⟨N, hN, h1⟩ := cover _ isCompact_integralAdelicLattice₃ L ho fun y _ => tors y
  obtain ⟨C, hC, h2⟩ := cover _ hc (IntegralAdelicLattice₃ E) isOpen_integralAdelicLattice₃ fun y _ => vec_scale y
  exact ⟨N, C, hN, hC, h1, h2⟩
structure IsStandardLatticeAt₂ (L : AddSubgroup (FiniteAdelicVectors E)) (w : Pl E) : Prop where
  int : ∀ x ∈ L, ∀ i, Valued.v (AutomorphicRepresentationsGL.ev w (x i)) ≤ 1
  sup : ∀ x : FiniteAdelicVectors E, (∀ i, Valued.v (AutomorphicRepresentationsGL.ev w (x i)) ≤ 1) → (∀ p, p ≠ w → ∀ i, AutomorphicRepresentationsGL.ev p (x i) = 0) → x ∈ L
theorem isStandardLatticeAt_of_coprime₂ {L : AddSubgroup (FiniteAdelicVectors E)} {N C l : ℕ} (hN : ∀ x ∈ IntegralAdelicLattice₃ E, N • x ∈ L) (hC : ∀ x ∈ L, C • x ∈ IntegralAdelicLattice₃ E)
    (hcop : l.Coprime (N * C)) {w : Pl E} (hl : (l : 𝓞 E) ∈ w.asIdeal) : IsStandardLatticeAt₂ L w := by
  have c1 : Valued.v ((C : ℕ) : Fv E w) = 1 := by
    rw [← map_natCast (cf w)]; exact valuation_integerToLocal_eq_one (nat_not_mem (hcop.coprime_mul_left_right) hl)
  have c2 : Valued.v ((N : ℕ) : Fv E w) = 1 := by
    rw [← map_natCast (cf w)]; exact valuation_integerToLocal_eq_one (nat_not_mem (hcop.coprime_mul_right_right) hl)
  have n0 : ((N : ℕ) : Fv E w) ≠ 0 := fun h => by rw [h, map_zero] at c2; exact zero_ne_one c2
  refine ⟨fun x hx i => ?_, fun x h1 h2 => ?_⟩
  · have h := mem_Ohat_iff_valuation_le_one.1 (mem_integralAdelicLattice₂.1 (hC x hx) i) w
    rw [Pi.smul_apply, nsmul_eq_mul, map_mul, map_natCast, map_mul, c1, one_mul] at h
    exact h
  · set x' : FiniteAdelicVectors E := fun i => ez w (((N : ℕ) : Fv E w)⁻¹ * AutomorphicRepresentationsGL.ev w (x i))
    have e : N • x' = x := by
      funext i
      refine AutomorphicRepresentationsGL.ext_ev fun p => ?_
      rw [Pi.smul_apply, nsmul_eq_mul, map_mul, map_natCast]
      by_cases hp : p = w
      · subst hp
        simp only [x']
        rw [ev_singleAdele, mul_inv_cancel_left₀ n0]
      · simp only [x']
        rw [ev_singleAdele_of_ne hp, h2 p hp, mul_zero]
    rw [← e]
    refine hN _ (mem_integralAdelicLattice₂.2 fun i => mem_Ohat_iff_valuation_le_one.2 fun p => ?_)
    by_cases hp : p = w
    · subst hp
      simp only [x']
      rw [ev_singleAdele, map_mul, map_inv₀, c2, inv_one, one_mul]
      exact h1 i
    · simp only [x']
      rw [ev_singleAdele_of_ne hp, map_zero]
      exact zero_le_one
end ModularityOverCMFields.LocallySupportedAdeles
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.LocallySupportedAdeles
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem off_AX {L : AddSubgroup (FiniteAdelicVectors E)} (hmod : ∀ (b : 𝓞 E) (x : FiniteAdelicVectors E), x ∈ L → ga b • x ∈ L) {N C l : ℕ}
    (hN : ∀ x ∈ IntegralAdelicLattice₃ E, N • x ∈ L) (hC : ∀ x ∈ L, C • x ∈ IntegralAdelicLattice₃ E) (hl : l.Prime) (hcop : l.Coprime (N * C))
    {w₀ w₁ : Pl E} (h₀ : (l : 𝓞 E) ∈ w₀.asIdeal) (h₁ : (l : 𝓞 E) ∈ w₁.asIdeal) (ε : 𝓞 E)
    (e₀ : ε ∉ w₀.asIdeal) (e₁ : ε ∉ w₁.asIdeal)
    (hε : ∀ v : Pl E, (l : 𝓞 E) ∈ v.asIdeal → v ≠ w₀ → v ≠ w₁ → Valued.v (cf v ε) ≤ Valued.v (cf v (l : 𝓞 E)))
    (y : FiniteAdelicVectors E) (hy : ∀ i, AutomorphicRepresentationsGL.ev w₀ (y i) = 0 ∧ AutomorphicRepresentationsGL.ev w₁ (y i) = 0) (hn : ∃ n : ℕ, 0 < n ∧ n • y ∈ L) :
    ∃ b : 𝓞 E, b ∉ w₀.asIdeal ∧ b ∉ w₁.asIdeal ∧ ga b • y ∈ L := by
  obtain ⟨n, n0, hny⟩ := hn
  obtain ⟨r, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0.ne' l hl.ne_one
  have cop1 : l.Coprime n' := (Nat.Prime.coprime_iff_not_dvd hl).2 hn'
  have notin : ∀ w : Pl E, (l : 𝓞 E) ∈ w.asIdeal → ε ∉ w.asIdeal → (n' : 𝓞 E) * ε ^ r ∉ w.asIdeal :=
    fun w hw he h => (w.isPrime.mem_or_mem h).elim (nat_not_mem cop1 hw) fun h' => he (w.isPrime.mem_of_pow_mem _ h')
  refine ⟨n' * ε ^ r, notin _ h₀ e₀, notin _ h₁ e₁, ?_⟩
  obtain ⟨A, B, hAB⟩ := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left r hcop)
  have hAB' : (A : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (l : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ^ r + (B : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * ((N : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * C) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → AutomorphicRepresentationsGL.FiniteAdeles₄ E) hAB
  have hi : ∀ i, ((l ^ r * n') • y) i = ((l : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ^ r * n') * y i := fun i => by
    rw [Pi.smul_apply, nsmul_eq_mul]; push_cast; rfl
  set W : FiniteAdelicVectors E := fun i => ((C : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * n') * (ga ε ^ r * y i) with hWd
  have hW : W ∈ IntegralAdelicLattice₃ E := mem_integralAdelicLattice₂.2 fun i => mem_Ohat_iff_valuation_le_one.2 fun v => by
    have h1 := mem_Ohat_iff_valuation_le_one.1 (mem_integralAdelicLattice₂.1 (hC _ hny) i) v
    rw [Pi.smul_apply, hi i, nsmul_eq_mul] at h1
    simp only [map_mul, map_natCast, map_pow] at h1
    simp only [hWd, map_mul, map_natCast, map_pow, ev_integerToAdele]
    by_cases hv : (l : 𝓞 E) ∈ v.asIdeal
    · by_cases hv0 : v = w₀
      · subst hv0; rw [(hy i).1]; simp
      by_cases hv1 : v = w₁
      · subst hv1; rw [(hy i).2]; simp
      have h2 := hε v hv hv0 hv1
      rw [map_natCast] at h2
      calc _ ≤ Valued.v ((C : ℕ) : Fv E v) * Valued.v ((n' : ℕ) : Fv E v) *
            (Valued.v ((l : ℕ) : Fv E v) ^ r * Valued.v (AutomorphicRepresentationsGL.ev v (y i))) := by gcongr
        _ ≤ 1 := le_of_eq_of_le (by ac_rfl) h1
    · have h3 : Valued.v ((l : ℕ) : Fv E v) = 1 := by
        rw [← map_natCast (cf v)]; exact valuation_integerToLocal_eq_one hv
      rw [h3, one_pow, one_mul] at h1
      have h4 : Valued.v (cf v ε) ^ r ≤ 1 := pow_le_one' (valuation_integerToLocal_le_one v ε) r
      calc _ ≤ Valued.v ((C : ℕ) : Fv E v) * Valued.v ((n' : ℕ) : Fv E v) *
            (1 * Valued.v (AutomorphicRepresentationsGL.ev v (y i))) := by gcongr
        _ ≤ 1 := le_of_eq_of_le (by rw [one_mul]; ac_rfl) h1
  have e : ga ((n' : 𝓞 E) * ε ^ r) • y = A • (ga (ε ^ r) • ((l ^ r * n') • y)) + B • (N • W) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, hi]
    simp only [smul_eq_mul, zsmul_eq_mul, nsmul_eq_mul, map_mul, map_pow, map_natCast, hWd]
    linear_combination (-((n' : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * ga ε ^ r * y i)) * hAB'
  rw [e]
  exact L.add_mem (L.zsmul_mem (hmod _ _ hny) _) (L.zsmul_mem (hN _ hW) _)
section primes
variable {I : Type} [Fintype I] [DecidableEq I] {l : ℕ} {u : I → Pl E}
theorem absNorm_eq_of_card_quotient₂ {w : Pl E} (h : Nat.card (𝓞 E ⧸ w.asIdeal) = l) : Ideal.absNorm w.asIdeal = l := h
theorem isCoprime_asIdeal_of_ne₂ {v w : Pl E} (h : v ≠ w) : IsCoprime v.asIdeal w.asIdeal :=
  Ideal.isCoprime_iff_sup_eq.2 (v.isMaximal.coprime_of_ne w.isMaximal fun e => h (IsDedekindDomain.HeightOneSpectrum.ext e))
theorem prod_dvd (hu : Function.Injective u) {J : Ideal (𝓞 E)} (h : ∀ j, J ≤ (u j).asIdeal) :
    (∏ j, (u j).asIdeal) ∣ J :=
  Finset.prod_dvd_of_coprime (fun _ _ _ _ hij => isCoprime_asIdeal_of_ne₂ (hu.ne hij)) fun j _ => Ideal.dvd_iff_le.2 (h j)
theorem span_eq (hcard : Fintype.card I = Module.finrank ℤ (𝓞 E)) (hl : l.Prime) (hu : Function.Injective u)
    (h1 : ∀ j, (l : 𝓞 E) ∈ (u j).asIdeal) (h2 : ∀ j, Nat.card (𝓞 E ⧸ (u j).asIdeal) = l) :
    Ideal.span {(l : 𝓞 E)} = ∏ j, (u j).asIdeal := by
  obtain ⟨K, hK⟩ := prod_dvd hu (J := Ideal.span {(l : 𝓞 E)}) fun j => (Ideal.span_singleton_le_iff_mem _).2 (h1 j)
  have hn := congrArg Ideal.absNorm hK
  rw [Ideal.absNorm_span_natCast, map_mul, map_prod] at hn
  simp only [absNorm_eq_of_card_quotient₂ (h2 _), Finset.prod_const, Finset.card_univ, hcard] at hn
  have hp : 0 < l ^ Module.finrank ℤ (𝓞 E) := pow_pos hl.pos _
  have : Ideal.absNorm K = 1 := by
    exact Nat.eq_of_mul_eq_mul_left hp (by rw [mul_one]; exact hn.symm)
  rw [hK, Ideal.absNorm_eq_one_iff.1 this, Ideal.mul_top]
theorem mem_l (hcard : Fintype.card I = Module.finrank ℤ (𝓞 E)) (hl : l.Prime) (hu : Function.Injective u)
    (h1 : ∀ j, (l : 𝓞 E) ∈ (u j).asIdeal) (h2 : ∀ j, Nat.card (𝓞 E ⧸ (u j).asIdeal) = l) {x : 𝓞 E}
    (hx : ∀ j, x ∈ (u j).asIdeal) : ∃ b, x = l * b := by
  have := Ideal.le_of_dvd (prod_dvd hu (J := Ideal.span {x}) fun j => (Ideal.span_singleton_le_iff_mem _).2 (hx j))
  rw [← span_eq hcard hl hu h1 h2] at this
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (this (Ideal.mem_span_singleton_self x))
  exact ⟨b, hb⟩
theorem exists_eq_place_of_mem_asIdeal (hcard : Fintype.card I = Module.finrank ℤ (𝓞 E)) (hl : l.Prime) (hu : Function.Injective u)
    (h1 : ∀ j, (l : 𝓞 E) ∈ (u j).asIdeal) (h2 : ∀ j, Nat.card (𝓞 E ⧸ (u j).asIdeal) = l) (w : Pl E)
    (hw : (l : 𝓞 E) ∈ w.asIdeal) : ∃ j, w = u j := by
  have hle : ∏ j, (u j).asIdeal ≤ w.asIdeal := by
    rw [← span_eq hcard hl hu h1 h2]; exact (Ideal.span_singleton_le_iff_mem _).2 hw
  obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_le w.isPrime).1 hle
  exact ⟨j, IsDedekindDomain.HeightOneSpectrum.ext ((u j).isMaximal.eq_of_le w.isPrime.ne_top hj).symm⟩
theorem exists_chinese_remainder_delta (hu : Function.Injective u) : ∃ e : I → 𝓞 E, ∀ j j', e j' - (if j = j' then 1 else 0) ∈ (u j).asIdeal := by
  have key : ∀ j' : I, ∃ y : 𝓞 E, ∀ j, y - (if j = j' then 1 else 0) ∈ (u j).asIdeal := fun j' => by
    obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := Finset.univ) (fun j => (u j).asIdeal) (fun _ => 1)
      (fun j _ => (u j).prime) (fun i _ j _ hij e => hu.ne hij (IsDedekindDomain.HeightOneSpectrum.ext e))
      (fun j => if j.1 = j' then 1 else 0)
    exact ⟨y, fun j => by simpa using hy j (Finset.mem_univ j)⟩
  choose e he using key
  exact ⟨e, fun j j' => he j' j⟩
theorem int_rep {w : Pl E} (hl : l.Prime) (h : Nat.card (𝓞 E ⧸ w.asIdeal) = l) (x : 𝓞 E) :
    ∃ n : ℤ, x - n ∈ w.asIdeal := by
  have : Fact l.Prime := ⟨hl⟩
  have h1 : (1 : 𝓞 E ⧸ w.asIdeal) ≠ 0 := by
    have := Ideal.Quotient.nontrivial_iff.2 w.isPrime.ne_top
    exact one_ne_zero
  have := mem_zmultiples_of_prime_card h h1 (g' := Ideal.Quotient.mk w.asIdeal x)
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 this
  refine ⟨n, Ideal.Quotient.eq.1 ?_⟩
  rw [← hn]; simp
end primes
end ModularityOverCMFields.LocallySupportedAdeles
end
end
