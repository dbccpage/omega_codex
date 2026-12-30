import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.F8A_core

def DualNumberSynonym (K : Type) [Field K] : Type := TrivSqZeroExt K K

instance (K : Type) [Field K] : CommRing (DualNumberSynonym K) := inferInstanceAs (CommRing (TrivSqZeroExt K K))

variable {K : Type} [Field K]

def DualNumberSynonym.toT (p : DualNumberSynonym K) : TrivSqZeroExt K K := p
def DualNumberSynonym.ofT (p : TrivSqZeroExt K K) : DualNumberSynonym K := p

lemma DualNumberSynonym.toTrivSqZeroExt_mul (p q : DualNumberSynonym K) : (p * q).toT = p.toT * q.toT := rfl
lemma DualNumberSynonym.toTrivSqZeroExt_add (p q : DualNumberSynonym K) : (p + q).toT = p.toT + q.toT := rfl
lemma DualNumberSynonym.toTrivSqZeroExt_one : (1 : DualNumberSynonym K).toT = 1 := rfl
lemma DualNumberSynonym.toTrivSqZeroExt_zero : (0 : DualNumberSynonym K).toT = 0 := rfl

def DualNumberSynonym.fst : DualNumberSynonym K →+* K where
  toFun p := p.toT.fst
  map_one' := rfl
  map_mul' _ _ := by rw [DualNumberSynonym.toTrivSqZeroExt_mul, TrivSqZeroExt.fst_mul]
  map_zero' := rfl
  map_add' p q := rfl

def DualNumberSynonym.snd : DualNumberSynonym K →+ K where
  toFun p := p.toT.snd
  map_zero' := rfl
  map_add' p q := rfl

def DualNumberSynonym.mk (x e : K) : DualNumberSynonym K := DualNumberSynonym.ofT (x, e)

@[simp] lemma DualNumberSynonym.fst_mk (x e : K) : DualNumberSynonym.fst (DualNumberSynonym.mk x e) = x := rfl
@[simp] lemma DualNumberSynonym.snd_mk (x e : K) : DualNumberSynonym.snd (DualNumberSynonym.mk x e) = e := rfl
@[simp] lemma DualNumberSynonym.fst_one : DualNumberSynonym.fst (1 : DualNumberSynonym K) = 1 := rfl
@[simp] lemma DualNumberSynonym.snd_one : DualNumberSynonym.snd (1 : DualNumberSynonym K) = 0 := rfl

lemma DualNumberSynonym.snd_mul (p q : DualNumberSynonym K) : DualNumberSynonym.snd (p * q) = DualNumberSynonym.fst p * DualNumberSynonym.snd q + DualNumberSynonym.fst q * DualNumberSynonym.snd p := by
  show (p * q).toT.snd = p.toT.fst * q.toT.snd + q.toT.fst * p.toT.snd
  rw [DualNumberSynonym.toTrivSqZeroExt_mul, TrivSqZeroExt.snd_mul]
  simp [smul_eq_mul, MulOpposite.smul_eq_mul_unop]
  ring

lemma DualNumberSynonym.ext' {p q : DualNumberSynonym K} (h1 : DualNumberSynonym.fst p = DualNumberSynonym.fst q) (h2 : DualNumberSynonym.snd p = DualNumberSynonym.snd q) : p = q :=
  TrivSqZeroExt.ext h1 h2

lemma DualNumberSynonym.fst_surj : Function.Surjective (DualNumberSynonym.fst : DualNumberSynonym K →+* K) := fun x => ⟨DualNumberSynonym.mk x 0, rfl⟩

lemma DualNumberSynonym.ker_nil : IsNilpotent (RingHom.ker (DualNumberSynonym.fst : DualNumberSynonym K →+* K)) := by
  refine ⟨2, ?_⟩
  rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff]
  refine Ideal.mul_le.mpr fun a ha b hb => ?_
  rw [RingHom.mem_ker] at ha hb
  rw [Ideal.mem_bot]
  refine DualNumberSynonym.ext' ?_ ?_
  · rw [map_mul, ha, zero_mul]; rfl
  · rw [DualNumberSynonym.snd_mul, ha, hb]; simp

def DualNumberSynonym.hom {A : Type} [CommRing A] (y : A →+* K) (e : A →+ K)
    (he : ∀ a b, e (a * b) = y a * e b + y b * e a) : A →+* DualNumberSynonym K where
  toFun a := DualNumberSynonym.mk (y a) (e a)
  map_one' := by
    have h1 := he 1 1
    simp only [mul_one, map_one, one_mul] at h1
    have : e 1 = 0 := by simpa using h1
    refine DualNumberSynonym.ext' ?_ ?_
    · simp
    · simp [this]
  map_mul' a b := by
    refine DualNumberSynonym.ext' ?_ ?_
    · rw [map_mul DualNumberSynonym.fst]; simp
    · rw [DualNumberSynonym.snd_mul]; simp [he]
  map_zero' := by refine DualNumberSynonym.ext' ?_ ?_ <;> simp
  map_add' a b := by refine DualNumberSynonym.ext' ?_ ?_ <;> simp

@[simp] lemma DualNumberSynonym.hom_apply {A : Type} [CommRing A] (y : A →+* K) (e : A →+ K) he (a : A) :
    DualNumberSynonym.hom y e he a = DualNumberSynonym.mk (y a) (e a) := rfl

lemma DualNumberSynonym.isUnit_of_fst (p : DualNumberSynonym K) (h : DualNumberSynonym.fst p ≠ 0) : IsUnit p := by
  have h1 : p * DualNumberSynonym.mk (DualNumberSynonym.fst p)⁻¹ (-(DualNumberSynonym.snd p) / DualNumberSynonym.fst p ^ 2) = 1 := by
    refine DualNumberSynonym.ext' ?_ ?_
    · rw [map_mul]; simp [h]
    · rw [DualNumberSynonym.snd_mul]; simp; field_simp; ring
  exact ⟨⟨p, _, h1, by rw [mul_comm, h1]⟩, rfl⟩

section Der
variable {B A : Type} [CommRing B] [CommRing A] [Algebra B A]

instance kerPrime (y : A →+* K) : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y

lemma units_of_ker (y : A →+* K) : ∀ s ∈ (RingHom.ker y).primeCompl, IsUnit (y s) := by
  intro s hs
  exact (isUnit_iff_ne_zero).mpr fun h => hs (RingHom.mem_ker.mpr h)

def yQ (y : A →+* K) : Localization.AtPrime (RingHom.ker y) →+* K :=
  IsLocalization.lift (M := (RingHom.ker y).primeCompl) (fun s => units_of_ker y s s.2)

lemma yQ_algebraMap (y : A →+* K) (a : A) :
    yQ y (algebraMap A (Localization.AtPrime (RingHom.ker y)) a) = y a :=
  IsLocalization.lift_eq (M := (RingHom.ker y).primeCompl) _ _

lemma hom_units (y : A →+* K) (e : A →+ K) (he : ∀ a b, e (a * b) = y a * e b + y b * e a) :
    ∀ s ∈ (RingHom.ker y).primeCompl, IsUnit (DualNumberSynonym.hom y e he s) := by
  intro s hs
  refine DualNumberSynonym.isUnit_of_fst _ ?_
  simpa using fun h => hs (RingHom.mem_ker.mpr h)

def localizedDualNumberHom (y : A →+* K) (e : A →+ K) (he : ∀ a b, e (a * b) = y a * e b + y b * e a) :
    Localization.AtPrime (RingHom.ker y) →+* DualNumberSynonym K :=
  IsLocalization.lift (M := (RingHom.ker y).primeCompl) (fun s => hom_units y e he s s.2)

lemma localizedDualNumberHom_algebraMap (y : A →+* K) (e : A →+ K) he (a : A) :
    localizedDualNumberHom y e he (algebraMap A (Localization.AtPrime (RingHom.ker y)) a) = DualNumberSynonym.hom y e he a :=
  IsLocalization.lift_eq (M := (RingHom.ker y).primeCompl) _ _

theorem der_unique (y : A →+* K) [Algebra.FormallyUnramified B (Localization.AtPrime (RingHom.ker y))]
    (e₁ e₂ : A →+ K) (h₁ : ∀ a b, e₁ (a * b) = y a * e₁ b + y b * e₁ a)
    (h₂ : ∀ a b, e₂ (a * b) = y a * e₂ b + y b * e₂ a)
    (hB : ∀ b, e₁ (algebraMap B A b) = e₂ (algebraMap B A b)) : e₁ = e₂ := by
  letI : Algebra B (DualNumberSynonym K) := ((DualNumberSynonym.hom y e₁ h₁).comp (algebraMap B A)).toAlgebra
  have hc : ∀ (e : A →+ K) (he : ∀ a b, e (a * b) = y a * e b + y b * e a),
      (∀ b, e (algebraMap B A b) = e₁ (algebraMap B A b)) →
      ∀ b, localizedDualNumberHom y e he (algebraMap B (Localization.AtPrime (RingHom.ker y)) b) = algebraMap B (DualNumberSynonym K) b := by
    intro e he hb b
    rw [IsScalarTower.algebraMap_apply B A (Localization.AtPrime (RingHom.ker y)), localizedDualNumberHom_algebraMap]
    refine DualNumberSynonym.ext' ?_ ?_
    · rfl
    · show DualNumberSynonym.snd (DualNumberSynonym.hom y e he _) = DualNumberSynonym.snd (DualNumberSynonym.hom y e₁ h₁ _)
      simp [hb]
  let L₁ : Localization.AtPrime (RingHom.ker y) →ₐ[B] DualNumberSynonym K :=
    { localizedDualNumberHom y e₁ h₁ with commutes' := hc e₁ h₁ (fun _ => rfl) }
  let L₂ : Localization.AtPrime (RingHom.ker y) →ₐ[B] DualNumberSynonym K :=
    { localizedDualNumberHom y e₂ h₂ with commutes' := hc e₂ h₂ (fun b => (hB b).symm) }
  have hf : ∀ (e : A →+ K) (he : ∀ a b, e (a * b) = y a * e b + y b * e a),
      DualNumberSynonym.fst.comp (localizedDualNumberHom y e he) = yQ y := by
    intro e he
    refine IsLocalization.ringHom_ext (RingHom.ker y).primeCompl ?_
    ext a
    simp [localizedDualNumberHom_algebraMap, yQ_algebraMap]
  have hL : L₁ = L₂ := by
    refine Algebra.FormallyUnramified.ext' DualNumberSynonym.fst DualNumberSynonym.ker_nil L₁ L₂ fun x => ?_
    show (DualNumberSynonym.fst.comp (localizedDualNumberHom y e₁ h₁)) x = (DualNumberSynonym.fst.comp (localizedDualNumberHom y e₂ h₂)) x
    rw [hf, hf]
  ext a
  have := congrArg (fun L : Localization.AtPrime (RingHom.ker y) →ₐ[B] DualNumberSynonym K =>
    DualNumberSynonym.snd (L (algebraMap A (Localization.AtPrime (RingHom.ker y)) a))) hL
  simpa [L₁, L₂, localizedDualNumberHom_algebraMap] using this

theorem der_exists (y : A →+* K) [Algebra.FormallySmooth B (Localization.AtPrime (RingHom.ker y))]
    (φ : B →+* DualNumberSynonym K) (hφ : ∀ b, DualNumberSynonym.fst (φ b) = y (algebraMap B A b)) :
    ∃ e : A →+ K, (∀ a b, e (a * b) = y a * e b + y b * e a) ∧ ∀ b, e (algebraMap B A b) = DualNumberSynonym.snd (φ b) := by
  letI : Algebra B (DualNumberSynonym K) := φ.toAlgebra
  letI : Algebra B K := (y.comp (algebraMap B A)).toAlgebra
  have hcf : ∀ b, yQ y (algebraMap B (Localization.AtPrime (RingHom.ker y)) b) = algebraMap B K b := by
    intro b
    show yQ y (algebraMap B (Localization.AtPrime (RingHom.ker y)) b) = y (algebraMap B A b)
    rw [IsScalarTower.algebraMap_apply B A (Localization.AtPrime (RingHom.ker y)), yQ_algebraMap]
  let f : Localization.AtPrime (RingHom.ker y) →ₐ[B] K := { yQ y with commutes' := hcf }
  let g : DualNumberSynonym K →ₐ[B] K := { DualNumberSynonym.fst with commutes' := fun b => hφ b }
  let L := Algebra.FormallySmooth.liftOfSurjective f g DualNumberSynonym.fst_surj DualNumberSynonym.ker_nil
  have hfst : ∀ x, DualNumberSynonym.fst (L x) = yQ y x := fun x => Algebra.FormallySmooth.liftOfSurjective_apply f g _ _ x
  refine ⟨DualNumberSynonym.snd.comp ((L : Localization.AtPrime (RingHom.ker y) →+* DualNumberSynonym K).toAddMonoidHom.comp
    (algebraMap A (Localization.AtPrime (RingHom.ker y))).toAddMonoidHom), ?_, ?_⟩
  · intro a b
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
      map_mul, DualNumberSynonym.snd_mul]
    have hfst' : ∀ x, DualNumberSynonym.fst ((L : Localization.AtPrime (RingHom.ker y) →+* DualNumberSynonym K) x) = yQ y x := hfst
    rw [hfst', hfst', yQ_algebraMap, yQ_algebraMap]
  · intro b
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
    rw [← IsScalarTower.algebraMap_apply B A (Localization.AtPrime (RingHom.ker y))]
    rw [RingHom.coe_coe, L.commutes]
    rfl

end Der

end ArtinGaloisProofs.F8A_core
