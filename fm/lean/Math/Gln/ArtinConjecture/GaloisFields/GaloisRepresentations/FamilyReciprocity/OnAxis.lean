import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FamilyReciprocity.GroundField
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FamilyReciprocity.ReverseCharacteristicPolynomial
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ReciprocityGaloisIdentification
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0 Off)
open ArtinSoluble.Main

theorem gal_sup {k l : DworkFamily.St.Fld} {γ : GQ} : γ ∈ DworkFamily.St.Gal (k ⊔ l) ↔ γ ∈ DworkFamily.St.Gal k ∧ γ ∈ DworkFamily.St.Gal l := by
  show γ ∈ (k ⊔ l).fixingSubgroup ↔ _
  rw [IntermediateField.fixingSubgroup_sup]; rfl

theorem act_zero {p : ℕ} [Fact p.Prime] (S : Setting p) (g : 𝔾 p) : S.act g 0 = S.rot g := by
  simp [Setting.act]

variable {B : Base} {Δ : Data B} {Bz : Z.Base B.p}

def Ψ (x : Pt (toReciprocityData Δ)) (M : (ground x).Model Bz) : Iwasawa M.Y.O M.S.W →+* x.A.AxisIwasawaAlgebra x.c :=
  (Iwasawa.push x.c.O M.toAxisHom).toRingHom.comp (Iwasawa.mapCoeff M.S.W M.eO.toRingHom)

theorem ind_entry (x : Pt (toReciprocityData Δ)) (M : (ground x).Model Bz) (g : M.S.GK) (i j : ZMod B.p) :
    ((M.Y.ind g).map (Ψ x M)) i j = if i = M.S.act g j then
      algebraMap x.c.O (x.A.AxisIwasawaAlgebra x.c) (M.eO (M.Y.ψ j g)) * Iwasawa.of x.c.O (M.toAxisHom (M.S.ξ j g)) else 0 := by
  change Ψ x M (if i = M.S.act g j then ((Units.map (algebraMap M.Y.O (Iwasawa M.Y.O M.S.W)).toMonoidHom (M.Y.ψ j g) *
    Iwasawa.univChar M.Y.O M.S.W (M.S.ξ j g) : (Iwasawa M.Y.O M.S.W)ˣ) : Iwasawa M.Y.O M.S.W) else 0) = _
  split_ifs
  · simp [Ψ]
  · simp

theorem axis_charpoly (x : Pt (toReciprocityData Δ)) (M : (ground x).Model Bz) (g : M.S.GK) :
    ((M.Y.ind g).map (Ψ x M)).charpolyRev = (x.A.InducedAxisMatrix x.c (toAbsoluteGalois B.p g)).charpolyRev := by
  choose T hT using fun a => toAbsGaloisRat_surjective (p := B.p) (x.A.t a)
  have hTK : ∀ a, T a ∈ M.S.K := fun a => (M.fits.K _).2 (by rw [hT]; exact x.A.cos.1 a)
  have hTF : ∀ a, T a ∈ M.S.F := fun a => M.S.K_le_F (hTK a)
  have hTk : ∀ a, T a ∈ M.S.kF := fun a => M.S.K_le_kF (hTK a)
  have gK : (g : 𝔾 B.p) ∈ M.S.K := g.2
  have gF : (g : 𝔾 B.p) ∈ M.S.F := M.S.K_le_F gK
  have gk : (g : 𝔾 B.p) ∈ M.S.kF := M.S.K_le_kF gK
  have actinv : ∀ {h : 𝔾 B.p}, h ∈ M.S.F → ∀ i, M.S.act h⁻¹ i = 0 ↔ i = M.S.act h 0 := by
    intro h hh i
    constructor
    · intro e
      have := M.S.act_mul hh (inv_mem hh) i
      rw [mul_inv_cancel, Setting.act_one] at this
      rw [this, e]
    · rintro rfl
      have := M.S.act_mul (inv_mem hh) hh 0
      rw [inv_mul_cancel, Setting.act_one] at this
      exact this.symm
  let σ : Fin B.p → ZMod B.p := fun a => M.S.act (T a) 0
  have hcond : ∀ a b, toAbsoluteGalois B.p ((T a)⁻¹ * g * T b) ∈ DworkFamily.St.Gal (x.D.kF ⊔ x.A.M) ↔ σ a = M.S.act g (σ b) := by
    intro a b
    have hHK : (T a)⁻¹ * g * T b ∈ M.S.K := mul_mem (mul_mem (inv_mem (hTK a)) gK) (hTK b)
    have hF := M.S.K_le_F hHK
    have hkF : toAbsoluteGalois B.p ((T a)⁻¹ * g * T b) ∈ DworkFamily.St.Gal x.D.kF := by
      show _ ∈ DworkFamily.St.Gal (B.E ⊔ x.D.F)
      rw [gal_sup]
      exact ⟨(M.fits.E _).1 (M.S.K_le_E hHK), (M.fits.F _).1 hF⟩
    rw [gal_sup, x.A.hM, ← M.fits.rot _ hF]
    simp only [hkF, (M.fits.F _).1 hF, true_and]
    rw [← act_zero, M.S.act_mul (mul_mem (inv_mem (hTF a)) gF) (hTF b), M.S.act_mul (inv_mem (hTF a)) gF,
      actinv (hTF a), eq_comm]
  have hσinj : Function.Injective σ := by
    intro a b hab
    apply x.A.cos.2.1 a b
    have hK : (T a)⁻¹ * T b ∈ M.S.K := mul_mem (inv_mem (hTK a)) (hTK b)
    have hF := M.S.K_le_F hK
    rw [← hT, ← hT, ← map_inv, ← map_mul, gal_sup, x.A.hM, ← M.fits.rot _ hF]
    refine ⟨(M.fits.K _).1 hK, (M.fits.F _).1 hF, ?_⟩
    rw [← act_zero, M.S.act_mul (inv_mem (hTF a)) (hTF b), actinv (hTF a)]
    exact hab.symm
  have hσ : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).2 ⟨hσinj, by simp⟩
  let e := Equiv.ofBijective σ hσ
  have he : ∀ a, e a = M.S.act (T a) 0 := fun _ => rfl
  have ψ1 : M.Y.ψ 0 1 = 1 := by
    have := M.Y.ψ_mul 0 1 (one_mem _) 1 (one_mem _)
    simpa using this
  have ψinv : ∀ a, M.Y.ψ (M.S.act (T a) 0) (T a)⁻¹ = (M.Y.ψ 0 (T a))⁻¹ := by
    intro a
    have := M.Y.ψ_mul 0 _ (inv_mem (hTk a)) _ (hTk a)
    rw [inv_mul_cancel, ψ1] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  have ξinv : ∀ a, M.S.ξ (M.S.act (T a) 0) (T a)⁻¹ = (M.S.ξ 0 (T a))⁻¹ := by
    intro a
    have := M.S.ξ_mul (inv_mem (hTK a)) (hTK a) 0
    rw [inv_mul_cancel, Setting.ξ_one] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  have ψH : ∀ a b, σ a = M.S.act g (σ b) →
      M.Y.ψ 0 ((T a)⁻¹ * g * T b) = (M.Y.ψ 0 (T a))⁻¹ * M.Y.ψ (σ b) g * M.Y.ψ 0 (T b) := by
    intro a b h
    rw [mul_assoc, M.Y.ψ_mul 0 _ (inv_mem (hTk a)) _ (mul_mem gk (hTk b)), M.Y.ψ_mul 0 _ gk _ (hTk b),
      M.S.act_mul gF (hTF b), ← h, ψinv, mul_assoc]
  have ξH : ∀ a b, σ a = M.S.act g (σ b) →
      M.S.ξ 0 ((T a)⁻¹ * g * T b) = (M.S.ξ 0 (T a))⁻¹ * M.S.ξ (σ b) g * M.S.ξ 0 (T b) := by
    intro a b h
    rw [mul_assoc, M.S.ξ_mul (inv_mem (hTK a)) (mul_mem gK (hTK b)), M.S.ξ_mul gK (hTK b),
      M.S.act_mul gF (hTF b), ← h, ξinv, mul_assoc]
  let d : Fin B.p → x.A.AxisIwasawaAlgebra x.c := fun a =>
    algebraMap x.c.O _ (M.eO (M.Y.ψ 0 (T a) : M.Y.O)) * Iwasawa.of x.c.O (M.toAxisHom (M.S.ξ 0 (T a)))
  let dinv : Fin B.p → x.A.AxisIwasawaAlgebra x.c := fun a =>
    algebraMap x.c.O _ (M.eO ((M.Y.ψ 0 (T a))⁻¹ : M.Y.Oˣ)) * Iwasawa.of x.c.O (M.toAxisHom (M.S.ξ 0 (T a))⁻¹)
  have hd : ∀ a, dinv a * d a = 1 := by
    intro a
    have h1 : M.eO ((M.Y.ψ 0 (T a))⁻¹ : M.Y.Oˣ) * M.eO (M.Y.ψ 0 (T a) : M.Y.O) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    have h2 : Iwasawa.of x.c.O (M.toAxisHom (M.S.ξ 0 (T a))⁻¹) * Iwasawa.of x.c.O (M.toAxisHom (M.S.ξ 0 (T a))) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
    calc dinv a * d a = algebraMap x.c.O (x.A.AxisIwasawaAlgebra x.c) (M.eO ((M.Y.ψ 0 (T a))⁻¹ : M.Y.Oˣ) * M.eO (M.Y.ψ 0 (T a) : M.Y.O)) *
        (Iwasawa.of x.c.O (M.toAxisHom (M.S.ξ 0 (T a))⁻¹) * Iwasawa.of x.c.O (M.toAxisHom (M.S.ξ 0 (T a)))) := by
          simp only [dinv, d, map_mul]; ring
      _ = 1 := by rw [h1, h2, map_one, one_mul]
  have key : x.A.InducedAxisMatrix x.c (toAbsoluteGalois B.p g) =
      Matrix.diagonal dinv * ((M.Y.ind g).map (Ψ x M)).submatrix e e * Matrix.diagonal d := by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply, ind_entry]
    have hH : (x.A.t a)⁻¹ * toAbsoluteGalois B.p g * x.A.t b = toAbsoluteGalois B.p ((T a)⁻¹ * g * T b) := by
      rw [map_mul, map_mul, map_inv, hT, hT]
    simp only [ArtinGalois.Fam.F0.InducedAxisMatrix]
    rw [hH, he, he]
    by_cases hc : σ a = M.S.act g (σ b)
    · rw [if_pos ((hcond a b).2 hc), if_pos hc]
      have hHK : (T a)⁻¹ * g * T b ∈ M.S.K := mul_mem (mul_mem (inv_mem (hTK a)) gK) (hTK b)
      have hrot : M.S.rot ((T a)⁻¹ * g * T b) = 0 := by
        rw [← act_zero, M.S.act_mul (mul_mem (inv_mem (hTF a)) gF) (hTF b), M.S.act_mul (inv_mem (hTF a)) gF,
          actinv (hTF a)]
        exact hc.symm
      have hxi : x.A.xi (toAbsoluteGalois B.p ((T a)⁻¹ * g * T b)) = M.toAxisHom (M.S.ξ 0 ((T a)⁻¹ * g * T b)) := by
        apply Multiplicative.toAdd.injective
        funext i
        obtain ⟨i', rfl⟩ : ∃ i', Fin.cast M.fits.d i' = i := ⟨Fin.cast M.fits.d.symm i, by simp⟩
        rw [M.toWax_apply]
        exact (M.fits.ξ _ hHK hrot i').symm
      rw [← M.ψ _ (M.S.K_le_kF hHK) hrot, hxi, ψH a b hc, ξH a b hc]
      simp only [dinv, d, Units.val_mul, map_mul]
      ring
    · rw [if_neg (fun h => hc ((hcond a b).1 h)), if_neg hc]
      simp
  rw [key, charpolyRev_diag dinv d hd, charpolyRev_submatrix]

theorem onAxis (x : Pt (toReciprocityData Δ)) (M : (ground x).Model Bz) (hs : Same x.S M.S) (ρ : Det M.S.GK (ZMod B.p) M.Y.𝕋)
    (hA : FamilyAxisAndDeterminant M.Y ρ) : OnAxis x.l x.a (tr hs (φM x M) ρ) := by
  intro g
  rw [tr_poly, Polynomial.map_map]
  have hα : (x.a.α.comp x.l.eT.toRingHom).comp (φM x M : M.Y.𝕋 →+* x.X.T) = (Ψ x M).comp M.Y.axis := by
    ext t
    simp only [φM, Ψ, RingHom.comp_apply]
    show x.a.α (x.l.eT (x.l.eT.symm (M.e t))) = _
    rw [RingEquiv.apply_symm_apply]
    exact (M.axis t).symm
  rw [hα, ← Polynomial.map_map]
  have := congrArg (fun d => d.poly (hs.eG g)) hA.axis
  simp only [Det.map_poly, Det.of_poly] at this
  rw [this, ← charpolyRev_map, axis_charpoly]
  rfl

end ArtinGaloisProofs.ReciprocityGaloisIdentification
