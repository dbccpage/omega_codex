import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.TwistHodgeTateWeights
import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.TracesOfPowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.RegularFunctions
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLiftsIrreducible
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open scoped Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace LocalGlobalTorsion.T

theorem fontaineLaffailleUntwist_holds : FontaineLaffailleUntwist := by
  obtain ⟨C, hC⟩ := TameTaylorWilesSystems.fLirr 2 3
  refine ⟨C, ?_⟩
  intro l _ E k T P ρb ρb' ρ ψ ψ₁ hl hS hat hD hψ₁ hψ hb hρ hρb ⟨s₀, hs₀, b₀, d₀⟩ ⟨Cc, f, σ', sf, fin, L, pf, rd, pts⟩
  obtain ⟨fk, fE, fT, l4⟩ := hS
  let ν : G → (Ol l)ˣ := fun g => Units.map (coefficientRingInclusion₂ E).toMonoidHom (ψ g)
  have e1 : ψ₁ = WeilDeligneTheory.r1 ν := by
    funext g
    apply Units.ext
    ext i j
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    refine (hψ g).trans ?_
    simp only [TensorProductLifting.dg, Matrix.diagonal_apply_eq]
    rfl
  subst e1
  have ch := WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 hψ₁
  have hψh : IsHom (loc k P) ψ := fun x hx y hy => by
    apply Units.ext
    apply Subtype.ext
    exact congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (ch.1 x hx y hy)
  have ha : IsHom (loc k P) fun g => (ψ g)⁻¹ := fun x hx y hy => by
    simp only [hψh x hx y hy, mul_inv]
  have hc : ContinuousOn (fun g => ((((ψ g)⁻¹ : (OE E)ˣ) : OE E) : Ql l)) (loc k P) := (WeilDeligneTheory.A.isWeilCharacter_inv ch).2
  have lσ := CrystallineUntwisting.lift_tw Cc (fun g => (ψ g)⁻¹) ha hc (ρb := ρb) L (fun g _ => by
    rw [hρb g, smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul])
  have box₁ : TameTaylorWilesSystems.Box 2 3 k P (twistAux₂ ν s₀) := CrystallineUntwisting.box_tw hat hb b₀.1 d₀ fun g _ => rfl
  have ls₁ : twistAux₂ ν s₀ ∈ Lifts (loc k P) ρb' := ⟨box₁.1.1.2.2.2, fun g hg => by
    apply Units.ext
    ext i j
    have e : (ρb' g).val i j = rs E (ψ g) * (ρb g).val i j := by rw [hρb g]; rfl
    rw [e, ← hs₀.2 g hg]
    exact map_mul (residue (Ol l)) (ν g : Ol l) ((s₀ g).val i j)⟩
  obtain ⟨R, ρu, U⟩ := LocalLiftingRing.univ_exists l 2 E k P ρb' fE fk hat.2.1 (IsLift.over L)
  have good := goodLoc l k P Fact.out fk hat.2.1
  obtain ⟨y, hy⟩ := LocalLiftingRing.A.alg.pt_ex fE good U ls₁
  obtain ⟨-, μ, -, hμ⟩ := hC l E k P ρb' R ρu _ hl hat hD fE U rfl ⟨y, _, hy, box₁⟩
  refine ⟨Cc, f, _, sf, fin, lσ, fun g hg => ?_, rd, fun y s hp => ?_⟩
  · apply Units.ext
    ext i j
    have t' : f ((σ' g).val i j) = algebraMap _ T.R (ψ g : OE E) * (ρ g).val i j :=
      congrArg (fun M : GL (Fin 2) T.R => M.val i j) (pf g hg)
    show f (algebraMap _ _ (((ψ g)⁻¹ : (OE E)ˣ) : OE E) * (σ' g).val i j) = (ρ g).val i j
    rw [map_mul, AlgHom.commutes, t', ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · have hp' : IsPt (loc k P) σ' (y : Cc.R →+* Ql l) (twistAux₂ ν s) := fun g hg => by
      apply Units.ext
      ext i j
      have t' : y (algebraMap _ _ (((ψ g)⁻¹ : (OE E)ˣ) : OE E) * (σ' g).val i j) = (((s g).val i j : Ol l) : Ql l) :=
        congrArg (fun M : GL (Fin 2) (Ql l) => M.val i j) (hp g hg)
      rw [map_mul, AlgHom.commutes] at t'
      have u : ((ψ g : OE E) : Ql l) * algebraMap (OE E) (Ql l) (((ψ g)⁻¹ : (OE E)ˣ) : OE E) = 1 :=
        congrArg Subtype.val (Units.mul_inv (ψ g))
      show y ((σ' g).val i j) = ((ψ g : OE E) : Ql l) * (((s g).val i j : Ol l) : Ql l)
      rw [← t', ← mul_assoc, u, one_mul]
    have box' := pts y _ hp'
    have ls' := LocalLiftingRing.A.alg.pt_lift fE L hp'
    exact CrystallineUntwisting.untwist_crystalline_character hat hb b₀.1 d₀ (s₁ := twistAux₂ ν s₀) (s' := twistAux₂ ν s) (fun g _ => rfl) (fun g _ => rfl)
      (hμ _ ls₁ box₁) box'.1 (hμ _ ls' box')
end LocalGlobalTorsion.T
