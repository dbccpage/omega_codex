import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisImplications
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.h0lvl0n
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section gen
variable {A : Type} [CommRing A] {rk rk' rk'' : ℕ → ℕ}
  {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A} {dd : ∀ i, d (i + 1) * d i = 0}
  {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) A} {dd' : ∀ i, d' (i + 1) * d' i = 0}
  {d'' : ∀ i, Matrix (Fin (rk'' (i + 1))) (Fin (rk'' i)) A} {dd'' : ∀ i, d'' (i + 1) * d'' i = 0}

def pr (d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) A) (K : ∀ i, Matrix (Fin (rk' i)) (Fin (rk (i + 1))) A) :
    ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) A
  | 0 => 0
  | j + 1 => d' j * K j

def HomotopicMatrixFamilies (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A) (d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) A)
    (f g : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) A) : Prop :=
  ∃ K : ∀ i, Matrix (Fin (rk' i)) (Fin (rk (i + 1))) A, ∀ i, f i - g i = pr d' K i + K i * d i

def tmX {i j : ℕ} (φ : (toCC rk d dd).X i ⟶ (toCC rk' d' dd').X j) : Matrix (Fin (rk' j)) (Fin (rk i)) A :=
  LinearMap.toMatrix' (R := A) (φ.hom : (Fin (rk i) → A) →ₗ[A] (Fin (rk' j) → A))

theorem tmX_comp {i j k : ℕ} (φ : (toCC rk d dd).X i ⟶ (toCC rk' d' dd').X j)
    (ψ : (toCC rk' d' dd').X j ⟶ (toCC rk'' d'' dd'').X k) : tmX (φ ≫ ψ) = tmX ψ * tmX φ :=
  LinearMap.toMatrix'_comp (R := A) _ _

theorem tmX_add {i j : ℕ} (φ ψ : (toCC rk d dd).X i ⟶ (toCC rk' d' dd').X j) : tmX (φ + ψ) = tmX φ + tmX ψ :=
  map_add (LinearMap.toMatrix' (R := A) (m := Fin (rk' j)) (n := Fin (rk i))) _ _

theorem tmX_zero {i j : ℕ} : tmX (0 : (toCC rk d dd).X i ⟶ (toCC rk' d' dd').X j) = 0 :=
  map_zero (LinearMap.toMatrix' (R := A) (m := Fin (rk' j)) (n := Fin (rk i)))

theorem tmX_d (i : ℕ) : tmX ((toCC rk d dd).d i (i + 1)) = d i := by
  have e : (toCC rk d dd).d i (i + 1) = ModuleCat.ofHom (d i).mulVecLin := by
    simp [toCC, CochainComplex.of_d]
    try rfl
  exact (congrArg tmX e).trans (LinearMap.toMatrix'_toLin' (d i))

def mat (f : toCC rk d dd ⟶ toCC rk' d' dd') (i : ℕ) : Matrix (Fin (rk' i)) (Fin (rk i)) A := tmX (f.f i)

theorem mat_comm (f : toCC rk d dd ⟶ toCC rk' d' dd') (i : ℕ) : d' i * mat f i = mat f (i + 1) * d i := by
  have h := congrArg tmX (f.comm i (i + 1))
  rw [tmX_comp, tmX_comp, tmX_d, tmX_d] at h
  exact h

theorem mat_comp (f : toCC rk d dd ⟶ toCC rk' d' dd') (g : toCC rk' d' dd' ⟶ toCC rk'' d'' dd'') (i : ℕ) :
    mat (f ≫ g) i = mat g i * mat f i := tmX_comp (f.f i) (g.f i)

theorem mat_id (i : ℕ) : mat (𝟙 (toCC rk d dd)) i = 1 := LinearMap.toMatrix'_id

theorem mat_hom (t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A) (ht : IsChain d t) (i : ℕ) :
    mat (toCCHom rk d dd t ht) i = t i := by
  have e : (toCCHom rk d dd t ht).f i = ModuleCat.ofHom (t i).mulVecLin := by
    simp [toCCHom]
    try rfl
  exact (congrArg tmX e).trans (LinearMap.toMatrix'_toLin' (t i))

theorem mat_htpy {f g : toCC rk d dd ⟶ toCC rk' d' dd'} (h : Homotopy f g) : HomotopicMatrixFamilies d d' (mat f) (mat g) := by
  refine ⟨fun i => tmX (h.hom (i + 1) i), fun i => ?_⟩
  have e : mat f i = tmX (dNext i h.hom + prevD i h.hom) + mat g i :=
    (congrArg tmX (h.comm i)).trans (tmX_add _ _)
  rw [sub_eq_iff_eq_add, e, tmX_add]
  cases i with
  | zero =>
    rw [dNext_eq h.hom (show (ComplexShape.up ℕ).Rel 0 1 from rfl)]
    have e2 : prevD 0 h.hom = 0 := by simp [prevD]
    rw [e2, tmX_zero, tmX_comp, tmX_d]
    simp only [pr, zero_add, add_zero]
  | succ j =>
    rw [dNext_eq h.hom (show (ComplexShape.up ℕ).Rel (j + 1) (j + 1 + 1) from rfl),
      prevD_eq h.hom (show (ComplexShape.up ℕ).Rel j (j + 1) from rfl), tmX_comp, tmX_comp, tmX_d, tmX_d]
    simp only [pr]
    rw [add_comm (tmX (h.hom (j + 1 + 1) (j + 1)) * d (j + 1))]

end gen

section lift
variable {B : Base} {D : Datum B} {c : Coef B}

def Cong {S : Type} [CommRing S] (𝔞 : Ideal S) {m k : ℕ} (M N : Matrix (Fin m) (Fin k) S) : Prop :=
  ∀ a b, M a b - N a b ∈ 𝔞

theorem cong_of_map {S : Type} [CommRing S] {𝔞 : Ideal S} {m k : ℕ} {M N : Matrix (Fin m) (Fin k) S}
    (h : M.map (Ideal.Quotient.mk 𝔞) = N.map (Ideal.Quotient.mk 𝔞)) : Cong 𝔞 M N :=
  fun a b => Ideal.Quotient.eq.1 (congrFun (congrFun h a) b)

def lift' {S : Type} [CommRing S] (𝔞 : Ideal S) {m k : ℕ} (M : Matrix (Fin m) (Fin k) (S ⧸ 𝔞)) :
    Matrix (Fin m) (Fin k) S := M.map (Function.surjInv Ideal.Quotient.mk_surjective)

theorem map_lift {S : Type} [CommRing S] (𝔞 : Ideal S) {m k : ℕ} (M : Matrix (Fin m) (Fin k) (S ⧸ 𝔞)) :
    (lift' 𝔞 M).map (Ideal.Quotient.mk 𝔞) = M := by
  ext a b
  exact Function.surjInv_eq Ideal.Quotient.mk_surjective (M a b)

theorem homotopyTerm_map {S T : Type} [CommRing S] [CommRing T] (q : S →+* T) {rk rk' : ℕ → ℕ}
    (d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) S) (K : ∀ i, Matrix (Fin (rk' i)) (Fin (rk (i + 1))) S)
    (i : ℕ) : (pr d' K i).map q = pr (fun j => (d' j).map q) (fun j => (K j).map q) i := by
  cases i with
  | zero => simp [pr]
  | succ j => simp [pr, Matrix.map_mul]

def CongruentUpToHomotopy {S : Type} [CommRing S] (𝔞 : Ideal S) {rk rk' : ℕ → ℕ} (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) S)
    (d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) S) (f g : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) S) : Prop :=
  ∃ K : ∀ i, Matrix (Fin (rk' i)) (Fin (rk (i + 1))) S, ∀ i, Cong 𝔞 (f i - g i) (pr d' K i + K i * d i)

theorem CH_of_quotient_homotopy {S : Type} [CommRing S] {𝔞 : Ideal S} {rk rk' : ℕ → ℕ}
    {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) S} {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) S}
    {f g : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) S}
    (h : HomotopicMatrixFamilies (fun i => (d i).map (Ideal.Quotient.mk 𝔞)) (fun i => (d' i).map (Ideal.Quotient.mk 𝔞))
      (fun i => (f i).map (Ideal.Quotient.mk 𝔞)) (fun i => (g i).map (Ideal.Quotient.mk 𝔞))) : CongruentUpToHomotopy 𝔞 d d' f g := by
  obtain ⟨K, hK⟩ := h
  refine ⟨fun i => lift' 𝔞 (K i), fun i => cong_of_map ?_⟩
  simp only [Matrix.map_sub _ (map_sub (Ideal.Quotient.mk 𝔞)), Matrix.map_add _ (map_add (Ideal.Quotient.mk 𝔞)), homotopyTerm_map,
    Matrix.map_mul, map_lift]
  exact hK i

section red
variable {S : Type} [CommRing S] {𝔞 : Ideal S} {rk rk' : ℕ → ℕ}
  {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) S}
  {dd : ∀ i, (d (i + 1)).map (Ideal.Quotient.mk 𝔞) * (d i).map (Ideal.Quotient.mk 𝔞) = 0}
  {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) S}
  {dd' : ∀ i, (d' (i + 1)).map (Ideal.Quotient.mk 𝔞) * (d' i).map (Ideal.Quotient.mk 𝔞) = 0}

theorem cong_comm (f : toCC rk (fun i => (d i).map (Ideal.Quotient.mk 𝔞)) dd ⟶
      toCC rk' (fun i => (d' i).map (Ideal.Quotient.mk 𝔞)) dd') (i : ℕ) :
    Cong 𝔞 (d' i * lift' 𝔞 (mat f i)) (lift' 𝔞 (mat f (i + 1)) * d i) := by
  refine cong_of_map ?_
  rw [Matrix.map_mul, Matrix.map_mul, map_lift, map_lift]
  exact mat_comm f i

theorem homotopyCongr_one_of_homotopy_id (f : toCC rk (fun i => (d i).map (Ideal.Quotient.mk 𝔞)) dd ⟶
      toCC rk' (fun i => (d' i).map (Ideal.Quotient.mk 𝔞)) dd')
    (g : toCC rk' (fun i => (d' i).map (Ideal.Quotient.mk 𝔞)) dd' ⟶
      toCC rk (fun i => (d i).map (Ideal.Quotient.mk 𝔞)) dd) (h : Homotopy (f ≫ g) (𝟙 _)) :
    CongruentUpToHomotopy 𝔞 d d (fun i => lift' 𝔞 (mat g i) * lift' 𝔞 (mat f i)) 1 := by
  refine CH_of_quotient_homotopy ?_
  simp only [Matrix.map_mul, map_lift, Pi.one_apply, Matrix.map_one _ (map_zero _) (map_one _)]
  have e := mat_htpy h
  simp only [funext (mat_comp f g), funext (mat_id (rk := rk))] at e
  exact e

theorem homotopyCongr_of_homotopy_comm (t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) S) (t' : ∀ i, Matrix (Fin (rk' i)) (Fin (rk' i)) S)
    (ht : IsChain (fun i => (d i).map (Ideal.Quotient.mk 𝔞)) fun i => (t i).map (Ideal.Quotient.mk 𝔞))
    (ht' : IsChain (fun i => (d' i).map (Ideal.Quotient.mk 𝔞)) fun i => (t' i).map (Ideal.Quotient.mk 𝔞))
    (f : toCC rk (fun i => (d i).map (Ideal.Quotient.mk 𝔞)) dd ⟶
      toCC rk' (fun i => (d' i).map (Ideal.Quotient.mk 𝔞)) dd')
    (h : Homotopy (toCCHom _ _ dd _ ht ≫ f) (f ≫ toCCHom _ _ dd' _ ht')) :
    CongruentUpToHomotopy 𝔞 d d' (fun i => lift' 𝔞 (mat f i) * t i) (fun i => t' i * lift' 𝔞 (mat f i)) := by
  refine CH_of_quotient_homotopy ?_
  simp only [Matrix.map_mul, map_lift]
  have e := mat_htpy h
  simp only [funext (mat_comp _ _), mat_hom] at e
  exact e

end red

set_option maxHeartbeats 800000 in
theorem level (h52 : LevelZeroDirectSummand) (W0 : BasicWeightData D) (hN : D.Neat) (hS : D.LevelSupportedAwayFromP) (C : Cx D c (RamifiedHeckeFunction D c W0)) (hC : C.Spec2 W0)
    (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) (hp : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞) (hk : ∃ k, (RingHom.ker (levelAlgebraAugmentation D c 0)) ^ k ≤ 𝔞) :
    ∃ (I : ∀ i, Matrix (Fin (C.rk 0 i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c 0))
      (P : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk 0 i)) (LevelWeightDiamondAlgebra D c 0)),
      (∀ i, Cong 𝔞 (C.d 0 i * I i) (I (i + 1) * (C.d n i).map (sn0 n))) ∧
      (∀ i, Cong 𝔞 ((C.d n i).map (sn0 n) * P i) (P (i + 1) * C.d 0 i)) ∧
      CongruentUpToHomotopy 𝔞 (fun i => (C.d n i).map (sn0 n)) (fun i => (C.d n i).map (sn0 n)) (fun i => P i * I i) 1 ∧
      (∀ t t0, HeckeMapsToLevelZero n t t0 → CongruentUpToHomotopy 𝔞 (fun i => (C.d n i).map (sn0 n)) (C.d 0)
        (fun i => I i * (C.opT n t i).map (sn0 n)) (fun i => C.opT 0 t0 i * I i)) ∧
      (∀ h, CongruentUpToHomotopy 𝔞 (fun i => (C.d n i).map (sn0 n)) (C.d 0)
        (fun i => I i * (C.opH n h i).map (sn0 n)) (fun i => C.opH 0 h i * I i)) ∧
      ∀ g, GalK D g → CongruentUpToHomotopy 𝔞 (fun i => (C.d n i).map (sn0 n)) (C.d 0)
        (fun i => I i * (C.opG n g i).map (sn0 n)) (fun i => C.opG 0 g i * I i) := by
  obtain ⟨ι, π, ⟨h1⟩, hT, hH, hG⟩ := h52 B D c W0 hN hS C hC n 𝔞 hp hk
  have ddn : ∀ i, ((C.d n (i + 1)).map (sn0 n)).map (Ideal.Quotient.mk 𝔞) *
      ((C.d n i).map (sn0 n)).map (Ideal.Quotient.mk 𝔞) = 0 := fun i => by
    rw [← Matrix.map_mul, ← Matrix.map_mul, C.dd]; simp
  have dd0 : ∀ i, (C.d 0 (i + 1)).map (Ideal.Quotient.mk 𝔞) * (C.d 0 i).map (Ideal.Quotient.mk 𝔞) = 0 := fun i => by
    rw [← Matrix.map_mul, C.dd]; simp
  let f : toCC (C.rk n) (fun i => ((C.d n i).map (sn0 n)).map (Ideal.Quotient.mk 𝔞)) ddn ⟶
      toCC (C.rk 0) (fun i => (C.d 0 i).map (Ideal.Quotient.mk 𝔞)) dd0 := ι
  let g : toCC (C.rk 0) (fun i => (C.d 0 i).map (Ideal.Quotient.mk 𝔞)) dd0 ⟶
      toCC (C.rk n) (fun i => ((C.d n i).map (sn0 n)).map (Ideal.Quotient.mk 𝔞)) ddn := π
  refine ⟨fun i => lift' 𝔞 (mat f i), fun i => lift' 𝔞 (mat g i), cong_comm f, cong_comm g, homotopyCongr_one_of_homotopy_id f g h1,
    fun t t0 ht => ?_, fun h => ?_, fun a ha => ?_⟩
  · obtain ⟨⟨k⟩, -⟩ := hT t t0 ht
    exact homotopyCongr_of_homotopy_comm (fun i => (C.opT n t i).map (sn0 n)) (C.opT 0 t0) _ _ f k
  · obtain ⟨⟨k⟩, -⟩ := hH h
    exact homotopyCongr_of_homotopy_comm (fun i => (C.opH n h i).map (sn0 n)) (C.opH 0 h) _ _ f k
  · obtain ⟨⟨k⟩, -⟩ := hG a ha
    exact homotopyCongr_of_homotopy_comm (fun i => (C.opG n a i).map (sn0 n)) (C.opG 0 a) _ _ f k

end lift
end ArtinGaloisProofs.h0lvl0n
