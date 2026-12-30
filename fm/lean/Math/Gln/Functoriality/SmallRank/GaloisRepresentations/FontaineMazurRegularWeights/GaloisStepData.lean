import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Hypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.GaloisStepData

open NumberField Filter
open scoped Classical Pointwise

noncomputable section
namespace DworkFamily.X.AttachedPairOverSubgroup
open AutomorphicRepresentationsGL hiding WBC
open LocalLiftingRing (HodgeTateWeightFamily)
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open DworkFamily (RamSpl)

structure GaloisDescentHypotheses (l n : ℕ) [Fact l.Prime] (L Lp : Fld) [NumberField L] [NumberField (Lp ⊔ L : Fld)]
    (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (μ : HodgeTateWeightFamily l) (π' : Cusp (Lp ⊔ L : Fld) (Fin n)) : Prop where
  odd : Odd n
  one : 1 < n
  fd : Fd L
  tr : TR Lp
  gal : GalOver (kp L) Lp
  ram : RamSpl L Lp
  rep : IsRep (Gal L) r
  pol : Pol (kp L) L (eps l) (gen r)
  irr : Irr (Gal (Lp ⊔ L)) (gen r)
  unr : AutomorphyLifting.UnrAe L r
  au : IsAutomorphicOfWeight l n (Lp ⊔ L) ι r μ π'

structure GaloisDescentBrauerData (l n : ℕ) [Fact l.Prime] (L Lp : Fld) [NumberField L] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (μ : HodgeTateWeightFamily l) where
  pos : 0 < n
  Γ : Type
  [gr : Group Γ]
  [fin : Finite Γ]
  q : Gal L →* Γ
  sur : Function.Surjective q
  ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)
  I : Type
  [ft : Fintype I]
  m : I → ℤ
  H : I → Subgroup Γ
  χ : ∀ i, H i →* ℂˣ
  nil : ∀ i, Group.IsNilpotent (H i)
  bra : ∀ g, ∑ i, (m i : ℂ) * SymmetricPowerDeduction.indChar (H i) (χ i) g = 1
  E : I → Fld
  [nf : ∀ i, NumberField (E i)]
  le : ∀ i, L ≤ E i
  sub : ∀ i (g : Gal L), (g : G) ∈ Gal (E i) ↔ q g ∈ H i
  fd : ∀ i, Fd (E i)
  f : ∀ i, Cusp (E i) (Fin n)
  au : ∀ i, IsAutomorphicOfWeight l n (E i) ι r μ (f i)
  c : ∀ i, Gal (E i) →* ℂˣ
  cc : ∀ i (g : Gal (E i)) (g' : Gal L) (x : H i), (g : G) = g' → q g' = x → c i g = χ i x
  η : ∀ i, Hecke (E i)
  art : ∀ i, AutomorphicRepresentationsGL.IsArt (c i) (η i)
  A : I → Isob L
  un : ∀ i, AutomorphicTensorProduct.Unit (A i)
  wai : ∀ i, IsWeakAutomorphicInduction (le i) {cf ((f i).tw (η i)) pos} (A i)
attribute [instance] GaloisDescentBrauerData.gr GaloisDescentBrauerData.fin GaloisDescentBrauerData.ft GaloisDescentBrauerData.nf

section
variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} {μ : HodgeTateWeightFamily l}
def GaloisDescentBrauerData.X (b : GaloisDescentBrauerData l n L Lp ι r μ) : Isob L := ∑ i, (b.m i).toNat • b.A i
def GaloisDescentBrauerData.Y (b : GaloisDescentBrauerData l n L Lp ι r μ) : Isob L := ∑ i, (-b.m i).toNat • b.A i
def GaloisDescentBrauerData.ip (b : GaloisDescentBrauerData l n L Lp ι r μ) (i j : b.I) : ℂ :=
  (Nat.card b.Γ : ℂ)⁻¹ * ∑ᶠ γ : b.Γ, SymmetricPowerDeduction.indChar (b.H i) (b.χ i) γ * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) γ⁻¹
end

def MackeyPoleCountRegular : Prop := ∀ (l n : ℕ) [Fact l.Prime] (L Lp : Fld) [NumberField L] [NumberField (Lp ⊔ L : Fld)]
  (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (μ : HodgeTateWeightFamily l) (π' : Cusp (Lp ⊔ L : Fld) (Fin n)),
  GaloisDescentHypotheses l n L Lp ι r μ π' → ∀ (b : GaloisDescentBrauerData l n L Lp ι r μ) (i j : b.I), (ipI (b.A i) (b.A j) : ℂ) = b.ip i j

def NilpotentDescentRegular : Prop := ∀ (l n : ℕ) [Fact l.Prime] (L Lp E : Fld) [NumberField L] [NumberField (Lp ⊔ L : Fld)]
  [NumberField E] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (μ : HodgeTateWeightFamily l) (π' : Cusp (Lp ⊔ L : Fld) (Fin n)),
  Odd n → 1 < n → Fd L → TR Lp → GalOver (kp L) Lp → RamSpl L Lp →
  IsRep (Gal L) r → Pol (kp L) L (eps l) (gen r) → Irr (Gal (Lp ⊔ L)) (gen r) → AutomorphyLifting.UnrAe L r →
  L ≤ E → E ≤ Lp ⊔ L → (∃ _ : ((Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E)).Normal,
    Group.IsNilpotent (Gal E ⧸ (Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E))) →
  IsAutomorphicOfWeight l n (Lp ⊔ L) ι r μ π' → ∃ π : Cusp E (Fin n), IsAutomorphicOfWeight l n E ι r μ π ∧ IsWeakBaseChangeOf π π'

theorem nilpotentDescentRegular_of_towerDescent (dt : AutomorphyTowerDescentRegular) : NilpotentDescentRegular := by
  intro l n _ L Lp E _ _ _ ι r μ π' ho h1 hL hp hg hR hrep polarization_condition hirr hu hLE hEL ⟨hn, hnil⟩ hA
  have hGE : Gal E ≤ Gal L := Gal_anti hLE
  have hk : Gal (kp E) ≤ Gal (kp L) := Gal_anti (inf_le_inf_right _ hLE)
  refine dt l n E (Lp ⊔ L) ι r μ π' ho h1 (BrauerDescentConjugateFields.fd_mid hL hp hg hLE hEL) (BrauerDescentConjugateFields.tower_of_isNilpotent hL hp hg hR hLE hEL hn hnil)
    ?_ ?_ hirr ?_ hA
  · exact ⟨fun a ha b hb => hrep.1 a (hGE ha) b (hGE hb), hrep.2.mono hGE⟩
  · exact fun s hs hsE g hg' => polarization_condition s (hk hs) (fun e => hsE (BrauerDescentConjugateFields.key hL hp hg hLE hEL hs e)) g (hGE hg')
  · obtain ⟨B, hB⟩ := hu
    exact ⟨B, fun P hP o g hg' => hB P hP o g ⟨hg'.1, hGE hg'.2⟩⟩
end DworkFamily.X.AttachedPairOverSubgroup
