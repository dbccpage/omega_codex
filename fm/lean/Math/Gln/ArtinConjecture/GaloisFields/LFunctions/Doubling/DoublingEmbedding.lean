import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.IntegrableGlobalUnfolding
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.UnitaryGroupBlocks
open Matrix ArtinGalois.UnitaryWeilRepresentation ArtinGalois.TEis ArtinGalois.TEisG ArtinGalois.TEisA ArtinGalois.UGrp

variable {Kp : Type} [Field Kp] [NumberField Kp] {N : ℕ}

theorem blk_mul {R : Type} [CommRing R] (a b c d : GL (Fin N) R) :
    ArtinGalois.TDblG3.blk (a * c) (b * d) = ArtinGalois.TDblG3.blk a b * ArtinGalois.TDblG3.blk c d := by
  apply Units.ext
  simp [ArtinGalois.TDblG3.blk, fromBlocks_multiply]

theorem dag_starRingAut_eq_conjTranspose {R : Type} [CommRing R] {a : R} {m n : Type} (x : Matrix m n (Q R a)) :
    dag (starRingAut : Q R a ≃+* Q R a) x = xᴴ := by
  refine Matrix.ext fun i j => ?_
  simp [dag, conjTranspose_apply]

theorem map_qmap_dag_starRingAut {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : R) {m n : Type} (x : Matrix m n (Q R a)) :
    (dag (starRingAut : Q R a ≃+* Q R a) x).map (quadraticRingMap f a) = dag (starRingAut : Q S (f a) ≃+* Q S (f a)) (x.map (quadraticRingMap f a)) := by
  refine Matrix.ext fun i j => ?_
  simp only [dag, Matrix.map_apply, transpose_apply, starRingAut_apply]
  exact quadraticRingMap_star f a _

theorem map_J {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (ArtinGalois.UnitaryWeilRepresentation.J N : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R).map f = ArtinGalois.UnitaryWeilRepresentation.J N := by
  simp only [ArtinGalois.UnitaryWeilRepresentation.J, fromBlocks_map, Matrix.map_zero _ (map_zero f), Matrix.map_one _ (map_zero f) (map_one f),
    Matrix.map_neg _ (map_neg f)]

theorem coe_rationalGL_eq_map (d : Kp) (g : GL (Fin N ⊕ Fin N) (QuadraticExtensionField d)) :
    (rationalToAdelicGL₈ d N g).1 = g.1.map (quadraticRingMap (algebraMap Kp (ArtinGalois.UGrp.A Kp)) d) := rfl

theorem rationalGL_mem_unitaryGroup {d : Kp} {g : GL (Fin N ⊕ Fin N) (QuadraticExtensionField d)} (hg : g ∈ DoubledUnitaryGroup (cK d) N) :
    rationalToAdelicGL₈ d N g ∈ DoubledUnitaryGroup (cA d) N := by
  have h : dag (cK d) g.1 * ArtinGalois.UnitaryWeilRepresentation.J N * g.1 = ArtinGalois.UnitaryWeilRepresentation.J N := hg
  show dag (cA d) (rationalToAdelicGL₈ d N g).1 * ArtinGalois.UnitaryWeilRepresentation.J N * (rationalToAdelicGL₈ d N g).1 = ArtinGalois.UnitaryWeilRepresentation.J N
  have key : dag (cA d) (g.1.map (quadraticRingMap (algebraMap Kp (ArtinGalois.UGrp.A Kp)) d)) =
      (dag (cK d) g.1).map (quadraticRingMap (algebraMap Kp (ArtinGalois.UGrp.A Kp)) d) := (map_qmap_dag_starRingAut _ _ _).symm
  rw [coe_rationalGL_eq_map, key, ← map_J (N := N) (quadraticRingMap (algebraMap Kp (ArtinGalois.UGrp.A Kp)) d), ← Matrix.map_mul,
    ← Matrix.map_mul, h]

theorem smul_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m n : Type} (w : R) (X : Matrix m n R) :
    (w • X).map f = f w • X.map f := by
  refine Matrix.ext fun i j => ?_
  simp

abbrev DoublingAdelicHermitianMatrix (D : Datum Kp (Fin N)) : Matrix (Fin N) (Fin N) (QuadraticAdeleRing D.d) := D.H.map (quadraticRingMap (algebraMap Kp (ArtinGalois.UGrp.A Kp)) D.d)

theorem Meq_A (D : Datum Kp (Fin N)) (M : GL (Fin N ⊕ Fin N) (QuadraticExtensionField D.d)) (ω : QuadraticExtensionField D.d)
    (hM : dag (cK D.d) M.1 * ArtinGalois.UnitaryWeilRepresentation.J N * M.1 = ω • fromBlocks D.H 0 0 (-D.H)) :
    ((rationalToAdelicGL₈ D.d N M).1)ᴴ * ArtinGalois.UnitaryWeilRepresentation.J N * (rationalToAdelicGL₈ D.d N M).1 =
      quadraticRingMap (algebraMap Kp (ArtinGalois.UGrp.A Kp)) D.d ω • fromBlocks (DoublingAdelicHermitianMatrix D) 0 0 (-DoublingAdelicHermitianMatrix D) := by
  have h1 := congrArg (fun x => x.map (quadraticRingMap (algebraMap Kp (ArtinGalois.UGrp.A Kp)) D.d)) hM
  have hn : (-D.H).map (quadraticRingMap (algebraMap Kp (ArtinGalois.UGrp.A Kp)) D.d) = -DoublingAdelicHermitianMatrix D := Matrix.ext fun i j => by simp
  simp only [Matrix.map_mul, map_J, smul_map, fromBlocks_map, Matrix.map_zero _ (map_zero _), hn] at h1
  have key : (dag (cK D.d) M.1).map (quadraticRingMap (algebraMap Kp (ArtinGalois.UGrp.A Kp)) D.d) = ((rationalToAdelicGL₈ D.d N M).1)ᴴ := by
    rw [coe_rationalGL_eq_map]; unfold cK; rw [map_qmap_dag_starRingAut, dag_starRingAut_eq_conjTranspose]
  rw [key] at h1
  exact h1

theorem hermitian_conjTranspose_mul_HA_mul_eq (D : Datum Kp (Fin N)) (g : UnitaryAdelicPoints₂ D) : (g.1.1)ᴴ * DoublingAdelicHermitianMatrix D * g.1.1 = DoublingAdelicHermitianMatrix D := by
  have h : star (g.1.1) * DoublingAdelicHermitianMatrix D * g.1.1 = DoublingAdelicHermitianMatrix D := g.2
  rwa [Matrix.star_eq_conjTranspose] at h

theorem conj_mem {R : Type} [CommRing R] {a : R} (T : GL (Fin N ⊕ Fin N) (Q R a)) (w : Q R a)
    (Hm : Matrix (Fin N) (Fin N) (Q R a)) (hM' : (T.1)ᴴ * ArtinGalois.UnitaryWeilRepresentation.J N * T.1 = w • fromBlocks Hm 0 0 (-Hm))
    (g₁ g₂ : GL (Fin N) (Q R a)) (h₁ : (g₁.1)ᴴ * Hm * g₁.1 = Hm) (h₂ : (g₂.1)ᴴ * Hm * g₂.1 = Hm) :
    T * ArtinGalois.TDblG3.blk g₁ g₂ * T⁻¹ ∈ DoubledUnitaryGroup (starRingAut : Q R a ≃+* Q R a) N := by
  show dag starRingAut (T * ArtinGalois.TDblG3.blk g₁ g₂ * T⁻¹).1 * ArtinGalois.UnitaryWeilRepresentation.J N * (T * ArtinGalois.TDblG3.blk g₁ g₂ * T⁻¹).1 = ArtinGalois.UnitaryWeilRepresentation.J N
  rw [dag_starRingAut_eq_conjTranspose]
  set Tm := T.1 with hT
  set Ti := (T⁻¹).1 with hTi
  set X := (ArtinGalois.TDblG3.blk g₁ g₂).1 with hXd
  have hv : (T * ArtinGalois.TDblG3.blk g₁ g₂ * T⁻¹).1 = Tm * X * Ti := rfl
  have hX : Xᴴ * fromBlocks Hm 0 0 (-Hm) * X = fromBlocks Hm 0 0 (-Hm) := by
    simp only [hXd, ArtinGalois.TDblG3.blk, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, h₁, h₂, neg_zero]
  have hTT : Tm * Ti = 1 := by rw [hT, hTi, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e1 : (Tm * X * Ti)ᴴ * ArtinGalois.UnitaryWeilRepresentation.J N * (Tm * X * Ti) = Tiᴴ * (Xᴴ * (Tmᴴ * ArtinGalois.UnitaryWeilRepresentation.J N * Tm) * X) * Ti := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have e2 : Tiᴴ * (Tmᴴ * ArtinGalois.UnitaryWeilRepresentation.J N * Tm) * Ti = (Tm * Ti)ᴴ * ArtinGalois.UnitaryWeilRepresentation.J N * (Tm * Ti) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [hv, e1, hM', Matrix.mul_smul, Matrix.smul_mul, hX, ← hM', e2, hTT]
  simp

theorem iota_mem (D : Datum Kp (Fin N)) (M : GL (Fin N ⊕ Fin N) (QuadraticExtensionField D.d)) (ω : QuadraticExtensionField D.d)
    (hM : dag (cK D.d) M.1 * ArtinGalois.UnitaryWeilRepresentation.J N * M.1 = ω • fromBlocks D.H 0 0 (-D.H)) (g₁ g₂ : UnitaryAdelicPoints₂ D) :
    ArtinGalois.TDblG3.iota D M g₁.1 g₂.1 ∈ DoubledUnitaryGroup (cA D.d) N :=
  conj_mem _ _ _ (Meq_A D M ω hM) _ _ (hermitian_conjTranspose_mul_HA_mul_eq D g₁) (hermitian_conjTranspose_mul_HA_mul_eq D g₂)

theorem hermitian_conjTranspose_mul_H_mul_eq (D : Datum Kp (Fin N)) (g : UnitaryRationalPoints₃ D) : (g.1.1)ᴴ * D.H * g.1.1 = D.H := by
  have h : star (g.1.1) * D.H * g.1.1 = D.H := g.2
  rwa [Matrix.star_eq_conjTranspose] at h

theorem conj_block_mem_unitaryGroup (D : Datum Kp (Fin N)) (M : GL (Fin N ⊕ Fin N) (QuadraticExtensionField D.d)) (ω : QuadraticExtensionField D.d)
    (hM : dag (cK D.d) M.1 * ArtinGalois.UnitaryWeilRepresentation.J N * M.1 = ω • fromBlocks D.H 0 0 (-D.H)) (γ : UnitaryRationalPoints₃ D) :
    M * ArtinGalois.TDblG3.blk γ.1 1 * M⁻¹ ∈ DoubledUnitaryGroup (cK D.d) N := by
  have hM' : (M.1)ᴴ * ArtinGalois.UnitaryWeilRepresentation.J N * M.1 = ω • fromBlocks D.H 0 0 (-D.H) := by
    rw [← dag_starRingAut_eq_conjTranspose]; exact hM
  exact conj_mem M ω D.H hM' γ.1 1 (hermitian_conjTranspose_mul_H_mul_eq D γ) (by simp)

end ArtinGaloisProofs.UnitaryGroupBlocks
