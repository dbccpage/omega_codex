import Gln.ArtinConjecture.GaloisFields.Families.LinkSpecialisation.ResidueDegrees
import Gln.ArtinConjecture.GaloisFields.Families.LinkSpecialisation.PowerPolynomial

set_option autoImplicit false
set_option linter.style.haveILetI false

open scoped Classical NumberField Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.IntegralLiftHeckePoint
open ArtinGaloisProofs.TameLinkPieces (F2Props Rigid)

def HatCore : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁,
  ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ → ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) →
  (∀ m, (Q m).Ok p m d9.F) → Rigid d9 S r₀ d11 Q →
  PropB8_2 d10 → ∀ Gm : Germ S.E d11.gs, Imp d9 S r₀ Q Gm → ∀ ρ, IsLink S x₀ x₁ r₀ r₁ Q ρ →
  ∀ (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F)], d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L →
  ∀ (T1 Sr : Type) [CommRing T1] [IsDomain T1] [IsLocalRing T1] [CommRing Sr] (sT : Sr →+* T1) (sO : Sr →+* Gm.O)
    (u : Sr →+* MvPowerSeries d11.gs (OE S.E)) (o : Sr →+* S.E) (t : T1 →+* Gm.O) (H1 : Ideal Zb → T1[X]),
  F2Props d8 d9 S.E Gm K0 T1 Sr sT sO u o t H1 →
  ∃ (Bh : Type) (_ : CommRing Bh) (ι : S.B.R →+* Bh) (h : T1 →+* Bh) (g : Sr →+* S.B.R), Function.Injective ι ∧
    h.comp sT = ι.comp g ∧ (∀ s : Sr, algebraMap S.E (AutomorphyLiftingStatement.Ql p) (o s) = toPadicAlgClosure S.E (x₁ (g s))) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ f₁ f₂ : ℕ,
      DworkFamily.St.qN d9.K P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ^ f₁ → DworkFamily.St.qN (d9.K ⊔ d6.Mt) P = DworkFamily.St.qN d9.K P ^ f₂ →
      ∀ φ, DworkFamily.St.IsFrob (d9.K ⊔ d6.Mt) P φ → ((H1 P).map h).Monic ∧
        PwP ((H1 P).map h).natDegree f₂ (PwP ((H1 P).map h).natDegree f₁ ((H1 P).map h)) =
          ((ρ fun _ => φ⁻¹).val.map ι).charpoly

theorem integralExtensionHeckeMap_of_core (hC : HatCore) : IntegralExtensionHeckeMap := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q hQ hOk hRig hB82 Gm hImp ρ hLink K0 _ hK0 hSol
    T1 Sr _ _ _ _ sT sO u o t H1 hF2
  obtain ⟨Bh, _, ι, h, g, hinj, hcomp, ho, hid⟩ := hC p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q hQ hOk
    hRig hB82 Gm hImp ρ hLink K0 hK0 hSol T1 Sr sT sO u o t H1 hF2
  letI : Algebra S.B.R Bh := ι.toAlgebra
  haveI : Nontrivial Bh := hinj.nontrivial
  have hint : ∀ x : T1, IsIntegral S.B.R (h x) := by
    intro x
    letI : Algebra Sr T1 := sT.toAlgebra
    haveI : Module.Finite Sr T1 := hF2.1
    obtain ⟨q, hqm, hq⟩ := Algebra.IsIntegral.isIntegral (R := Sr) x
    refine ⟨q.map g, hqm.map g, ?_⟩
    rw [Polynomial.eval₂_map]
    have e : (algebraMap S.B.R Bh).comp g = h.comp (algebraMap Sr T1) := hcomp.symm
    rw [e]
    have := congrArg h hq
    rwa [map_zero, Polynomial.hom_eval₂] at this
  let B' := integralClosure S.B.R Bh
  let j : T1 →+* B' := h.codRestrict B' hint
  let ι' : S.B.R →+* B' := algebraMap S.B.R B'
  let val : B' →+* Bh := B'.val.toRingHom
  have hvinj : Function.Injective val := Subtype.val_injective
  refine ⟨B', inferInstance, ι', j, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    apply hinj
    exact congrArg Subtype.val hab
  · intro z
    exact integralClosure.isIntegral z
  · intro s
    refine ⟨g s, ?_, ho s⟩
    apply Subtype.ext
    exact RingHom.congr_fun hcomp s
  · intro P hP hp f₁ f₂ h1 h2 φ hφ
    obtain ⟨hmon, heq⟩ := hid P hP hp f₁ f₂ h1 h2 φ hφ
    have hHB : ((H1 P).map j).map val = (H1 P).map h := by rw [Polynomial.map_map]; rfl
    have hmonB : ((H1 P).map j).Monic := Polynomial.monic_of_injective hvinj (by rw [hHB]; exact hmon)
    have hdeg : ((H1 P).map j).natDegree = ((H1 P).map h).natDegree := by
      rw [← hHB, natDegree_map_eq_of_injective hvinj]
    obtain ⟨d, M, hM⟩ := exists_matrix_charpoly ((H1 P).map j) hmonB
    have hd : d = ((H1 P).map j).natDegree := by
      rw [← hM, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    refine ⟨(M ^ f₁).charpoly, ⟨d, M, hM, rfl⟩, ⟨d, M ^ f₁, rfl, ?_⟩⟩
    apply Polynomial.map_injective val hvinj
    rw [charpoly_pow_eq_powerPolynomial, charpoly_pow_eq_powerPolynomial, hM, powerPolynomial_map, powerPolynomial_map, hHB, hd, hdeg, heq,
      ← Matrix.charpoly_map, Matrix.map_map]
    rfl

theorem pointX1_of_core (hC : HatCore) : ArtinGalois.BNodes34.PointX1 :=
  pointX1_of_split resDeg_holds linkSpecialisationAtFirstPoint_holds (integralExtensionHeckeMap_of_core hC)

end ArtinGaloisProofs.IntegralLiftHeckePoint
