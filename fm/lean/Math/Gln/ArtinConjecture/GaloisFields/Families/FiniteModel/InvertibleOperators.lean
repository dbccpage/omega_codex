import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.IntegralModel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelConjugation
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section conj
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem pow_conj (e : V ≃ₗ[K] W) (T : Module.End K V) (S : Module.End K W) (h : ∀ z, e (T z) = S (e z))
    (a : K) (k : ℕ) (z : V) : e (((T - a • 1) ^ k) z) = ((S - a • 1) ^ k) (e z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    congr 1
    simp [h]

theorem maxGen_map (e : V ≃ₗ[K] W) (T : Module.End K V) (S : Module.End K W) (h : ∀ z, e (T z) = S (e z)) (a : K) :
    (T.maxGenEigenspace a).map e.toLinearMap = S.maxGenEigenspace a := by
  ext y
  simp only [Submodule.mem_map, Module.End.mem_maxGenEigenspace]
  constructor
  · rintro ⟨x, ⟨k, hk⟩, rfl⟩
    exact ⟨k, by rw [LinearEquiv.coe_coe, ← pow_conj e T S h, hk, map_zero]⟩
  · rintro ⟨k, hk⟩
    refine ⟨e.symm y, ⟨k, ?_⟩, by simp⟩
    apply e.injective
    rw [pow_conj e T S h, LinearEquiv.apply_symm_apply, hk, map_zero]

theorem unitPart_map {B : Base} [Module (Ql B.p) V] [Module (Ql B.p) W] (e : V ≃ₗ[Ql B.p] W) (T : Module.End (Ql B.p) V)
    (S : Module.End (Ql B.p) W) (h : ∀ z, e (T z) = S (e z)) :
    (unitPart (B := B) T).map e.toLinearMap = unitPart (B := B) S := by
  unfold unitPart
  rw [Submodule.map_iSup]
  exact iSup_congr fun a => maxGen_map e T S h a.1

theorem nilPart_map {B : Base} [Module (Ql B.p) V] [Module (Ql B.p) W] (e : V ≃ₗ[Ql B.p] W) (T : Module.End (Ql B.p) V)
    (S : Module.End (Ql B.p) W) (h : ∀ z, e (T z) = S (e z)) :
    (nilPart (B := B) T).map e.toLinearMap = nilPart (B := B) S := by
  unfold nilPart
  rw [Submodule.map_iSup]
  exact iSup_congr fun a => maxGen_map e T S h a.1

theorem map_iInf_equiv {ι : Type} (e : V ≃ₗ[K] W) (P : ι → Submodule K V) :
    (⨅ j, P j).map e.toLinearMap = ⨅ j, (P j).map e.toLinearMap := by
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.comap_iInf]
  exact iInf_congr fun j => (Submodule.map_equiv_eq_comap_symm e (P j)).symm

theorem map_inf_equiv (e : V ≃ₗ[K] W) (P Q : Submodule K V) :
    (P ⊓ Q).map e.toLinearMap = P.map e.toLinearMap ⊓ Q.map e.toLinearMap :=
  Submodule.map_inf _ e.injective

end conj

section p3
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}
  {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K}

abbrev InvertibleOperatorIndex₂ (D : Datum B) (n : ℕ) : Type := {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}
abbrev NilpotentOperatorIndex₂ (D : Datum B) (n : ℕ) : Type :=
  ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1))

def Uop (o : LevelOperatorChoice W0 f cc πU) (i : ℕ) : InvertibleOperatorIndex₂ D n → Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc i)
  | Sum.inl w => cohomologyEndomorphism i (cochainMapOfHom D (o.U w))
  | Sum.inr w => cohomologyEndomorphism i (cochainMapOfHom D (o.P w (B.b + 1)))

def Nop (o : LevelOperatorChoice W0 f cc πU) (i : ℕ) : NilpotentOperatorIndex₂ D n → Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc i)
  | Sum.inl (w, j) => ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          (((j.val * (j.val - 1) / 2 : ℕ) : ℤ) - ((j.val * B.b : ℕ) : ℤ))) • cohomologyEndomorphism i (cochainMapOfHom D (o.P w j.val)) -
        ((-1 : Ql B.p) ^ j.val * (Nat.choose (B.b + 1) j.val : Ql B.p)) • 1
  | Sum.inr (w, j) => ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          ((j.val * (j.val + 1) / 2 : ℕ) : ℤ)) • cohomologyEndomorphism i (cochainMapOfHom D (o.M w j.val)) -
        (Nat.choose B.b j.val : Ql B.p) • cohomologyEndomorphism i (cochainMapOfHom D (o.P w (B.b + 1)))

theorem p3_eq (o : LevelOperatorChoice W0 f cc πU) (i : ℕ) :
    P3 o i = (⨅ j, unitPart (B := B) (Uop o i j)) ⊓ ⨅ k, nilPart (B := B) (Nop o i k) := by
  unfold P3
  simp only [iInf_sum, iInf_prod]
  rfl

theorem p3_of_conj {V : Type} [AddCommGroup V] [Module (Ql B.p) V] (o : LevelOperatorChoice W0 f cc πU) (i : ℕ)
    (e : V ≃ₗ[Ql B.p] TwistedPadicCohomology W0 f cc i) (uV : InvertibleOperatorIndex₂ D n → Module.End (Ql B.p) V) (nV : NilpotentOperatorIndex₂ D n → Module.End (Ql B.p) V)
    (hu : ∀ j z, e (uV j z) = Uop o i j (e z)) (hn : ∀ k z, e (nV k z) = Nop o i k (e z)) :
    ((⨅ j, unitPart (B := B) (uV j)) ⊓ ⨅ k, nilPart (B := B) (nV k)).map e.toLinearMap = P3 o i := by
  rw [p3_eq, map_inf_equiv, map_iInf_equiv, map_iInf_equiv]
  congr 1
  · exact iInf_congr fun j => unitPart_map e _ _ (hu j)
  · exact iInf_congr fun k => nilPart_map e _ _ (hn k)
end p3
end ArtinGaloisProofs.FiniteModelConjugation
