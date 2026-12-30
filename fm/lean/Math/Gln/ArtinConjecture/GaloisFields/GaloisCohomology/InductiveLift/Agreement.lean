import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.Obstructions.NewtonMethod
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section push
variable {n : ℕ} {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

theorem generalLinearGroup_map_val (f : A →+* B) (X : GL (Fin n) A) :
    (Matrix.GeneralLinearGroup.map f X).val = X.val.map f := rfl

theorem generalLinearGroup_map_inv_val (f : A →+* B) (X : GL (Fin n) A) :
    ((Matrix.GeneralLinearGroup.map f X)⁻¹).val = (X⁻¹).val.map f := by
  rw [← map_inv]; rfl

theorem map_invTranspose (f : A →+* B) (X : GL (Fin n) A) :
    Matrix.GeneralLinearGroup.map f (inverseTranspose₆ X) = inverseTranspose₆ (Matrix.GeneralLinearGroup.map f X) := by
  ext i j
  simp only [inverseTranspose₆, generalLinearGroup_map_val, generalLinearGroup_map_inv_val, Matrix.map_apply, Matrix.transpose_apply]

theorem map_th (f : A →+* B) (u : ℤˣ) (X : GL (Fin n) A) :
    Matrix.GeneralLinearGroup.map f (th u X) = th u (Matrix.GeneralLinearGroup.map f X) := by
  unfold th; split_ifs
  · rfl
  · exact map_invTranspose f X

theorem push_push (f : A →+* B) (f' : B →+* C) (ρ : Rep n A) :
    push f' (push f ρ) = push (f'.comp f) ρ := by
  funext g; ext i j; rfl

theorem map_jac_le (f : A →+* B) (hf : Function.Surjective f) :
    (Ring.jacobson A).map f ≤ Ring.jacobson B := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, ← Ideal.jacobson_bot, Ideal.mem_jacobson_bot]
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot] at hx
  intro y
  obtain ⟨y', rfl⟩ := hf y
  simpa using (hx y').map f

theorem ghom_map_ringHom {Γ : Type} [Group Γ] (η : Γ → ℤˣ) (H : Subgroup Γ) (f : A →+* B)
    {ρ : Γ → GL (Fin n) A} (h : IsTwistedGroupHom η H ρ) :
    IsTwistedGroupHom η H (fun g => Matrix.GeneralLinearGroup.map f (ρ g)) := by
  intro a ha b hb
  simp only [h a ha b hb, map_mul, map_th]

theorem map_pow_le (f : A →+* B) {𝔞 : Ideal A} {𝔞' : Ideal B} (h : 𝔞.map f ≤ 𝔞') (N : ℕ) {x : A}
    (hx : x ∈ 𝔞 ^ N) : f x ∈ 𝔞' ^ N := by
  have : (𝔞 ^ N).map f ≤ 𝔞' ^ N := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono h N
  exact this (Ideal.mem_map_of_mem f hx)

theorem push_cont {H : Subgroup G} (f : A →+* B) {𝔞 : Ideal A} {𝔞' : Ideal B} (h𝔞 : 𝔞.map f ≤ 𝔞')
    {ρ : Rep n A} (hc : Cont H 𝔞 ρ) : Cont H 𝔞' (push f ρ) := by
  intro N
  obtain ⟨U, hU, hg⟩ := hc N
  refine ⟨U, hU, fun g hgU hgH i j => ?_⟩
  have h2 := map_pow_le f h𝔞 N (hg g hgU hgH i j)
  convert h2 using 1
  simp only [push, generalLinearGroup_map_val, Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply, map_sub]
  split_ifs <;> simp

theorem map_signMatrix (f : A →+* B) (u : ℤˣ) : (sg n A u).map f = sg n B u := by
  ext i j; simp only [sg, Matrix.map_apply, Matrix.diagonal_apply]; split_ifs <;> simp

theorem map_componentB (f : A →+* B) : (eb n A).map f = eb n B := by
  ext i j; simp only [eb, Matrix.map_apply, Matrix.diagonal_apply]; split_ifs <;> simp

theorem cong_map (f : A →+* B) {J : Ideal A} {J' : Ideal B} (hJ : J.map f ≤ J')
    {X Y : Matrix (Fin n) (Fin n) A} (h : Cong J X Y) : Cong J' (X.map f) (Y.map f) := by
  intro i j
  simp only [Matrix.map_apply, ← map_sub]
  exact hJ (Ideal.mem_map_of_mem f (h i j))

theorem push_isLift {δ s : Qb} {F : Fld} (f : A →+* B) (hf : Function.Surjective f) {ρ : Rep n A}
    (h : IsLift δ s F ρ) : IsLift δ s F (push f ρ) where
  hom := ghom_map_ringHom _ _ f h.hom
  cont := push_cont f (map_jac_le f hf) h.cont
  red := fun g hg => by
    have := cong_map f (map_jac_le f hf) (h.red g hg)
    rwa [map_signMatrix] at this

theorem push_unrOff {δ : Qb} {F : Fld} {S : Ideal Zb → Prop} (f : A →+* B) {ρ : Rep n A}
    (h : UnrOff δ F S ρ) : UnrOff δ F S (push f ρ) := by
  intro P hP hS g hg
  refine ⟨?_, (h P hP hS g hg).2⟩
  simp only [push, (h P hP hS g hg).1, map_one]

theorem isProj_map (f : A →+* B) (hf : Function.Surjective f) {X : GL (Fin n) A}
    {e : Matrix (Fin n) (Fin n) A} (h : IsProj X e) :
    IsProj (Matrix.GeneralLinearGroup.map f X) (e.map f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, h.1]
  · rw [generalLinearGroup_map_val]; exact h.2.1.map (RingHom.mapMatrix f)
  · have := cong_map f (map_jac_le f hf) h.2.2
    rwa [map_componentB] at this

theorem auxiliaryPrimeCondition_map (f : A →+* B) (hf : Function.Surjective f) {φ τ : GL (Fin n) A} {d : A}
    (h : IsTameProjectorForm φ τ d) :
    IsTameProjectorForm (Matrix.GeneralLinearGroup.map f φ) (Matrix.GeneralLinearGroup.map f τ) (f d) := by
  obtain ⟨e, he, hτ⟩ := h
  refine ⟨e.map f, isProj_map f hf he, ?_⟩
  rw [generalLinearGroup_map_val, hτ]
  ext i j
  simp [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]

theorem push_std {D : Type} [CommRing D] {δ : Qb} {F₀ F : Fld} {V : Finset (Ideal Zb)}
    {ρl : Ideal Zb → Rep n D} {f0 : D →+* A} (f : A →+* B) {ρ : Rep n A}
    (h : Std δ F₀ F V ρl f0 ρ) : Std δ F₀ F V ρl (f.comp f0) (push f ρ) := by
  intro P hP g hg
  obtain ⟨X, hX⟩ := h P hP g hg
  refine ⟨Matrix.GeneralLinearGroup.map f X, fun h' hh' => ?_⟩
  have := congrArg (Matrix.GeneralLinearGroup.map f) (hX h' hh')
  simp only [map_mul, map_inv] at this
  rw [← push_push]
  exact this

theorem agree_iff {H : Subgroup G} {R : Type} [CommRing R] {J J' 𝔠 : Ideal R} (hJ : J ≤ 𝔠)
    (hJ' : J' ≤ 𝔠) (ρ : Rep n (R ⧸ J)) (ρ' : Rep n (R ⧸ J')) :
    Agree H J J' 𝔠 ρ ρ' ↔ ∀ g ∈ H, push (Ideal.Quotient.factor hJ) ρ g =
      push (Ideal.Quotient.factor hJ') ρ' g := by
  constructor
  · intro h g hg
    ext i j
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((ρ g).val i j)
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective ((ρ' g).val i j)
    have := h g hg i j a a' ha ha'
    simp only [push, generalLinearGroup_map_val, Matrix.map_apply, ← ha, ← ha', Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq.2 this
  · intro h g hg i j a a' ha ha'
    have := congrArg (fun X : GL (Fin n) (R ⧸ 𝔠) => X.val i j) (h g hg)
    simp only [push, generalLinearGroup_map_val, Matrix.map_apply, ← ha, ← ha', Ideal.Quotient.factor_mk] at this
    exact Ideal.Quotient.eq.1 this

end push
end ArtinGaloisProofs.LiftingIterationStep
