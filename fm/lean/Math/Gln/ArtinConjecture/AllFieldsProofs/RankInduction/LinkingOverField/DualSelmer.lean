import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.GaloisRepresentation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.CocycleExtension.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.CoboundaryInflation.GaloisImage
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.CoboundaryInflation.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.InvariantDetection.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TwoBlockLinking
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ}
  {𝔶 : Ideal (𝒰 O D.K n)} [𝔶.IsPrime]

def prK (k : Type) [Field k] : EntryCentralTwistIndex n → k := Pi.single (Sum.inr (Sum.inr ())) 1

theorem detect_far (h : IsBase A 𝔶) (C : Cut n) (X : Finset D.K.Prime) (S₀ : A.Level) (h₀ : core O n D S₀.1 ≤ 𝔶) :
    ∀ᶠ S in far A, ∀ (hs : sols O n S ≤ 𝔶) (T : D.K.Lev), S ≤ T → T.primes = S.primes ∪ X →
    ∀ {σ : Type} [Fintype σ] (v : σ → Place p), IsReps D.K.G T.set v →
    let B₀ := 𝒰 O D.K n ⧸ 𝔶
    let ρ₁ : ArtinSoluble.MatRep D.K.G (IxH C) (Kap 𝔶) := rhoH C (xRep h hs)
    let ρ : ArtinSoluble.MatRep D.K.G (EntryCentralTwistIndex n) (Kap 𝔶) := adjointTwistRep (xRep h hs)
    let L := selmerLocalCondition (K := D.K.G) (A₀ := B₀) v ρ (pPlaces p) {w | w ∈ S₀.1 ∨ D.K.prime w ∈ X} {w | w ∉ S}
    ∀ y₁ ∈ ArtinSoluble.MatRep.cocycles B₀ (ArtinSoluble.MatRep.tate B₀ ρ₁) T.set,
      (∀ (x₁ : ∀ i, ArtinSoluble.MatRep.localOneCocycles B₀ ρ₁ (v i)), ∀ x ∈ L, (∀ i, (x i).1 = fun g => jH C ((x₁ i).1 g)) →
        ∑ i, ArtinSoluble.Tate.pair B₀ (x₁ i).1 (ArtinSoluble.Tate.loc (v i) y₁) = 0) →
      ∀ g : D.K.G, (g : 𝔾 p) ∈ D.Γ → (toMat 0 (xRep h hs g).y).charpoly.Separable →
        ∀ a : IxH C → Kap 𝔶, ρ₁.lin g a = a → y₁ g ⬝ᵥ a = 0 :=
  ArtinAllFieldsProofs.CrossModuleInvariants.main h C X S₀ h₀

theorem cob_on_gamma (h : IsBase A 𝔶) (C : Cut n) {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) :
    let B₀ := 𝒰 O D.K n ⧸ 𝔶
    let ρ₁ : ArtinSoluble.MatRep D.K.G (IxH C) (Kap 𝔶) := rhoH C (xRep h hs)
    ∀ y₁ : D.K.G → IxH C → Kap 𝔶, (∀ g g', y₁ (g * g') = y₁ g + (ArtinSoluble.MatRep.tate B₀ ρ₁).lin g (y₁ g')) →
      (∀ g : D.K.G, (g : 𝔾 p) ∈ D.Γ → (toMat 0 (xRep h hs g).y).charpoly.Separable →
        ∀ a : IxH C → Kap 𝔶, ρ₁.lin g a = a → y₁ g ⬝ᵥ a = 0) →
      ∃ m : IxH C → Kap 𝔶, ∀ g : D.K.G, (g : 𝔾 p) ∈ D.Γ → y₁ g = (ArtinSoluble.MatRep.tate B₀ ρ₁).lin g m - m := by
  intro B₀ ρ₁ y₁ hy hinv
  haveI := ArtinAllFieldsProofs.CoboundaryInflationAlgebra.charP_kap h
  obtain ⟨g₀, hg₀, hind⟩ := ArtinAllFieldsProofs.CoboundaryInflationAlgebra.exists_frob h hs
  have hlin : ∀ g : D.K.G, (g : 𝔾 p) ∈ D.Γ → ∀ v, (ArtinSoluble.MatRep.tate B₀ ρ₁).lin g v = Matrix.mulVec (Matrix.transpose (hMat C (xRep h hs g⁻¹))) v := by
    intro g hg v
    have hε : epsChar D.K.G B₀ (Kap 𝔶) g = 1 := by
      unfold epsChar
      split <;> simp [((Setting.mem_Γ D).1 hg).2]
    simp [ArtinSoluble.MatRep.tate, ArtinSoluble.MatRep.twist, ArtinSoluble.MatRep.dual, ArtinSoluble.MatRep.lin_apply, hε, ρ₁, rhoH]
  obtain ⟨m, hm⟩ := ArtinAllFieldsProofs.CoboundaryInflationAlgebra.cob_core C ((xRep h hs).comp (ArtinAllFieldsProofs.CoboundaryInflationAlgebra.gam D).subtype)
    (ArtinAllFieldsProofs.CoboundaryInflationAlgebra.span_gam h hs) ⟨g₀, hg₀⟩ hind (fun g => y₁ g.1)
    (fun g g' => by
      show y₁ (g.1 * g'.1) = _
      rw [hy, hlin g.1 g.2]; rfl)
    (fun g hg a ha => hinv g.1 g.2 hg a ha)
  exact ⟨m, fun g hg => (hm ⟨g, hg⟩).trans (by rw [hlin g hg]; rfl)⟩

theorem inflate_sigma (h : IsBase A 𝔶) (C : Cut n) {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) :
    let B₀ := 𝒰 O D.K n ⧸ 𝔶
    let ρ₁ : ArtinSoluble.MatRep D.K.G (IxH C) (Kap 𝔶) := rhoH C (xRep h hs)
    ∀ y : D.K.G → IxH C → Kap 𝔶, (∀ g g', y (g * g') = y g + (ArtinSoluble.MatRep.tate B₀ ρ₁).lin g (y g')) →
      (∀ g : D.K.G, (g : 𝔾 p) ∈ D.Γ → y g = 0) →
      ∃ s : D.K.G → Kap 𝔶, (∀ g g', s (g * g') = s g + ((epsChar D.K.G B₀ (Kap 𝔶) g : (Kap 𝔶)ˣ) : Kap 𝔶) * s g') ∧
        (∀ g : D.K.G, (g : 𝔾 p) ∈ D.Γ → s g = 0) ∧ ∀ g, y g = s g • jHTranspose C (prK (Kap 𝔶)) := by
  intro B₀ ρ₁ y hy h0
  have hlin : ∀ g v, (ArtinSoluble.MatRep.tate B₀ ρ₁).lin g v =
      ((epsChar D.K.G B₀ (Kap 𝔶) g : (Kap 𝔶)ˣ) : Kap 𝔶) • Matrix.mulVec (Matrix.transpose (hMat C (xRep h hs g⁻¹))) v := by
    intro g v
    simp [ArtinSoluble.MatRep.tate, ArtinSoluble.MatRep.twist, ArtinSoluble.MatRep.dual, ArtinSoluble.MatRep.lin_apply, ρ₁, rhoH, Units.smul_def, Matrix.smul_mulVec]
  have hinvar : ∀ g γ : D.K.G, (γ : 𝔾 p) ∈ D.Γ → Matrix.mulVec (Matrix.transpose (hMat C (xRep h hs γ⁻¹))) (y g) = y g := by
    intro g γ hγ
    have hconj : ((g⁻¹ * γ * g : D.K.G) : 𝔾 p) ∈ D.Γ := by
      simpa [ArtinAllFieldsProofs.CoboundaryInflationAlgebra.mem_gam] using (ArtinAllFieldsProofs.CoboundaryInflationAlgebra.gam_normal (D := D)).conj_mem γ hγ g⁻¹
    have e1 : y (g * (g⁻¹ * γ * g)) = y g := by rw [hy, h0 _ hconj, map_zero, add_zero]
    have e2 : y (γ * g) = (ArtinSoluble.MatRep.tate B₀ ρ₁).lin γ (y g) := by rw [hy, h0 _ hγ, zero_add]
    rw [show g * (g⁻¹ * γ * g) = γ * g by group, e2, hlin] at e1
    have hε : epsChar D.K.G B₀ (Kap 𝔶) γ = 1 := by
      unfold epsChar
      split <;> simp [((Setting.mem_Γ D).1 hγ).2]
    simpa [hε] using e1
  have hpr : jHTranspose C (prK (Kap 𝔶)) = Pi.single (Sum.inr (Sum.inr ())) 1 := by
    funext b
    rcases b with il | u | u <;> simp [jHTranspose, prK]
  have hval : ∀ g, y g = y g (Sum.inr (Sum.inr ())) • jHTranspose C (prK (Kap 𝔶)) := fun g => by
    rw [hpr]
    exact ArtinAllFieldsProofs.CoboundaryInflationAlgebra.inv_core C ((xRep h hs).comp (ArtinAllFieldsProofs.CoboundaryInflationAlgebra.gam D).subtype)
      (ArtinAllFieldsProofs.CoboundaryInflationAlgebra.span_gam h hs) (y g) fun γ => hinvar g γ.1 γ.2
  refine ⟨fun g => y g (Sum.inr (Sum.inr ())), fun g g' => ?_, fun g hg => by simp [h0 g hg], hval⟩
  have e := congrFun (hy g g') (Sum.inr (Sum.inr ()))
  rw [Pi.add_apply, hlin, hval g', hpr] at e
  show y (g * g') (Sum.inr (Sum.inr ())) = _
  rw [e]
  simp [Matrix.mulVec_smul, Matrix.mulVec_single, Matrix.mulVec_single_one, hMat, coordH, adL, basisH]

theorem extend_sigma (h : IsBase A 𝔶) (C : Cut n) (X : Finset D.K.Prime) (S₀ : A.Level) {S : D.K.Lev}
    (hs : sols O n S ≤ 𝔶) (hSA : D.IsLevel A.set S) (T : D.K.Lev) (hST : S ≤ T) (hTp : T.primes = S.primes ∪ X)
    {σ : Type} [Fintype σ] (v : σ → Place p) (hv : IsReps D.K.G T.set v) :
    let B₀ := 𝒰 O D.K n ⧸ 𝔶
    let ρ₁ : ArtinSoluble.MatRep D.K.G (IxH C) (Kap 𝔶) := rhoH C (xRep h hs)
    let ρ : ArtinSoluble.MatRep D.K.G (EntryCentralTwistIndex n) (Kap 𝔶) := adjointTwistRep (xRep h hs)
    let L := selmerLocalCondition (K := D.K.G) (A₀ := B₀) v ρ (pPlaces p) {w | w ∈ S₀.1 ∨ D.K.prime w ∈ X} {w | w ∉ S}
    ∀ s : D.K.G → Kap 𝔶, (∀ g g', s (g * g') = s g + ((epsChar D.K.G B₀ (Kap 𝔶) g : (Kap 𝔶)ˣ) : Kap 𝔶) * s g') →
      (∀ g : D.K.G, (g : 𝔾 p) ∈ D.Γ → s g = 0) →
      (fun g => s g • jHTranspose C (prK (Kap 𝔶))) ∈ ArtinSoluble.MatRep.cocycles B₀ (ArtinSoluble.MatRep.tate B₀ ρ₁) T.set →
      (fun g => s g • prK (Kap 𝔶)) ∈ ArtinSoluble.MatRep.cocycles B₀ (ArtinSoluble.MatRep.tate B₀ ρ) T.set ∧
        ∀ x ∈ L, ∑ i, ArtinSoluble.Tate.pair B₀ (x i).1 (ArtinSoluble.Tate.loc (v i) (fun g => s g • prK (Kap 𝔶))) = 0 := by
  intro B₀ ρ₁ ρ L s hs1 hs2 hmem
  have hmem' := ArtinSoluble.mem_contCocycles.1 hmem
  have hjt : jHTranspose C (prK (Kap 𝔶)) (Sum.inr (Sum.inr ())) = 1 := by
    simp [jHTranspose, prK]
  have hsv : ∀ g, s g = (s g • jHTranspose C (prK (Kap 𝔶))) (Sum.inr (Sum.inr ())) := fun g => by
    rw [Pi.smul_apply, hjt, smul_eq_mul, mul_one]
  have hfix : ∀ g : D.K.G, (ArtinSoluble.MatRep.tate B₀ ρ).lin g (prK (Kap 𝔶)) =
      ((epsChar D.K.G B₀ (Kap 𝔶) g : (Kap 𝔶)ˣ) : Kap 𝔶) • prK (Kap 𝔶) := by
    intro g
    rw [ArtinSoluble.MatRep.lin_apply, ArtinSoluble.MatRep.tate_apply, Matrix.smul_mulVec]
    congr 1
    have key : ∀ i, ρ g⁻¹ (Sum.inr (Sum.inr ())) i = prK (Kap 𝔶) i := by
      intro i
      rcases i with il | j | u <;> simp [ρ, adjointTwistRep, adMat, coord, adL, basisV, prK]
    funext i
    rw [← key i]
    simp [Matrix.mulVec, dotProduct, prK, Pi.single_apply]
  refine ⟨⟨fun g g' => ?_, ?_, fun g hg => ?_⟩, fun x hx => ?_⟩
  · show s (g * g') • prK (Kap 𝔶) = s g • prK (Kap 𝔶) + (ArtinSoluble.MatRep.tate B₀ ρ).lin g (s g' • prK (Kap 𝔶))
    rw [map_smul, hfix, hs1, add_smul, smul_smul, mul_comm (s g')]
  · have hcs : ArtinSoluble.IsCont B₀ s := (hmem'.cont.apply (Sum.inr (Sum.inr ()))).congr fun g => (hsv g).symm
    exact hcs.smul (ArtinSoluble.IsCont.const (prK (Kap 𝔶)))
  · show s g • prK (Kap 𝔶) = 0
    rw [hsv g, hmem'.unr g hg, Pi.zero_apply, zero_smul]
  · refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨hW, hZ, -⟩ := hx i
    suffices hc : ArtinSoluble.Tate.cup (x i).1 (ArtinSoluble.Tate.loc (v i) fun g => s g • prK (Kap 𝔶)) = fun _ _ => 0 by
      unfold ArtinSoluble.Tate.pair; rw [hc]; exact ArtinAllFieldsProofs.CupInvariantExtension.tate_cinv_zero _
    have htw : (∀ a, (x i).1 a (Sum.inr (Sum.inr ())) = 0) →
        ArtinSoluble.Tate.cup (x i).1 (ArtinSoluble.Tate.loc (v i) fun g => s g • prK (Kap 𝔶)) = fun _ _ => 0 := fun ht =>
      ArtinAllFieldsProofs.CupInvariantExtension.cup_single_eq_zero (x i).1 (fun a => s (ArtinSoluble.Tate.toK a)) _ ht
    have hcase : v i ∈ S ∨ D.K.prime (v i) ∈ X := by
      obtain ⟨g, hgK, hg⟩ := D.K.prime_eq_iff.1 (D.K.prime_place (D.K.prime (v i)))
      have hpT : (D.K.prime (v i)).place ∈ T := by
        have := T.isLevel.1.stable g hgK (v i) (hv.mem i)
        rwa [hg] at this
      have hmemU : D.K.prime (v i) ∈ S.primes ∪ X := hTp ▸ (T.mem_primes).2 hpT
      rcases Finset.mem_union.1 hmemU with hS' | hXm
      · left
        have h1 := S.isLevel.1.stable g⁻¹ (inv_mem hgK) _ ((S.mem_primes).1 hS')
        rwa [← hg, inv_smul_smul] at h1
      · exact Or.inr hXm
    rcases hcase with hvS | hvX
    · rcases hSA.mem (v i) hvS with hwild | hAw
      · refine htw fun g => ?_
        obtain ⟨m, hm⟩ := hW hwild
        rw [← hm]
        simp only [ArtinSoluble.cobd_apply, ArtinSoluble.MatRep.lin_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        simp [ρ, adjointTwistRep, adMat, coord, adL, basisV, ArtinSoluble.MatRep.loc]
      · refine ArtinAllFieldsProofs.CupInvariantExtension.cup_eq_zero_of_right _ _ fun a => ?_
        have h0 : s (ArtinSoluble.Tate.toK a) = 0 := hs2 _ (A.split _ hAw (Subgroup.mem_inf.1 a.2).1)
        show s (ArtinSoluble.Tate.toK a) • prK (Kap 𝔶) = 0
        rw [h0, zero_smul]
    · exact htw (hZ (Or.inr hvX))

theorem cobd_mem (h : IsBase A 𝔶) (C : Cut n) {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) (T : D.K.Lev) (hST : S ≤ T) :
    let B₀ := 𝒰 O D.K n ⧸ 𝔶
    let ρ₁ : ArtinSoluble.MatRep D.K.G (IxH C) (Kap 𝔶) := rhoH C (xRep h hs)
    ∀ m : IxH C → Kap 𝔶, ArtinSoluble.cobd (ArtinSoluble.MatRep.tate B₀ ρ₁).lin m ∈ ArtinSoluble.MatRep.cocycles B₀ (ArtinSoluble.MatRep.tate B₀ ρ₁) T.set := by
  intro B₀ ρ₁ m
  have : CA.IsCNL B₀ := ArtinAllFieldsProofs.DerivationTangentSolutions.isCNL_quotient_of_isPrime_of_sols_le 𝔶 inferInstance hs
  exact ((ArtinAllFieldsProofs.CupInvariantExtension.isRep_adjoint_hMod h C hs T hST).tate T.isLevel.pPlaces_subset).cobd m

theorem dualVanishing_of_nodes (h : IsBase A 𝔶) (C : Cut n) (X : Finset D.K.Prime) (S₀ : A.Level) (h₀ : core O n D S₀.1 ≤ 𝔶) :
    ∀ᶠ S in far A, ∀ (hs : sols O n S ≤ 𝔶) (T : D.K.Lev), S ≤ T → T.primes = S.primes ∪ X →
    ∀ {σ : Type} [Fintype σ] (v : σ → Place p), IsReps D.K.G T.set v →
    let B₀ := 𝒰 O D.K n ⧸ 𝔶
    let ρ₁ : ArtinSoluble.MatRep D.K.G (IxH C) (Kap 𝔶) := rhoH C (xRep h hs)
    let ρ : ArtinSoluble.MatRep D.K.G (EntryCentralTwistIndex n) (Kap 𝔶) := adjointTwistRep (xRep h hs)
    let L := selmerLocalCondition (K := D.K.G) (A₀ := B₀) v ρ (pPlaces p) {w | w ∈ S₀.1 ∨ D.K.prime w ∈ X} {w | w ∉ S}
    ∀ y₁ ∈ ArtinSoluble.MatRep.cocycles B₀ (ArtinSoluble.MatRep.tate B₀ ρ₁) T.set,
      (∀ (x₁ : ∀ i, ArtinSoluble.MatRep.localOneCocycles B₀ ρ₁ (v i)), ∀ x ∈ L, (∀ i, (x i).1 = fun g => jH C ((x₁ i).1 g)) →
        ∑ i, ArtinSoluble.Tate.pair B₀ (x₁ i).1 (ArtinSoluble.Tate.loc (v i) y₁) = 0) →
      ∃ y ∈ ArtinSoluble.MatRep.cocycles B₀ (ArtinSoluble.MatRep.tate B₀ ρ) T.set,
        (∀ x ∈ L, ∑ i, ArtinSoluble.Tate.pair B₀ (x i).1 (ArtinSoluble.Tate.loc (v i) y) = 0) ∧
        (fun g => jHTranspose C (y g) - y₁ g) ∈ LinearMap.range (ArtinSoluble.cobd (ArtinSoluble.MatRep.tate B₀ ρ₁).lin) := by
  have hfar : ∀ᶠ S in far A, D.IsLevel A.set S :=
    Filter.eventually_map.2 (Filter.Eventually.of_forall fun S' : A.Level => S'.2)
  filter_upwards [detect_far h C X S₀ h₀, hfar] with S hdet hSA
  intro hs T hST hTp σ _ v hv B₀ ρ₁ ρ L y₁ hy₁ horth
  obtain ⟨m, hm⟩ := cob_on_gamma h C hs y₁ hy₁.mul (hdet hs T hST hTp v hv y₁ hy₁ horth)
  have hymem := sub_mem hy₁ (cobd_mem h C hs T hST m)
  have hyΓ : ∀ g : D.K.G, (g : 𝔾 p) ∈ D.Γ → (y₁ - ArtinSoluble.cobd (ArtinSoluble.MatRep.tate B₀ ρ₁).lin m) g = 0 := fun g hg => by
    rw [Pi.sub_apply, ArtinSoluble.cobd_apply, hm g hg, sub_self]
  obtain ⟨s, hs1, hs2, hs3⟩ := inflate_sigma h C hs _ hymem.mul hyΓ
  have hsmem : (fun g => s g • jHTranspose C (prK (Kap 𝔶))) ∈ ArtinSoluble.MatRep.cocycles B₀ (ArtinSoluble.MatRep.tate B₀ ρ₁) T.set := by
    have : (fun g => s g • jHTranspose C (prK (Kap 𝔶))) = y₁ - ArtinSoluble.cobd (ArtinSoluble.MatRep.tate B₀ ρ₁).lin m := funext fun g => (hs3 g).symm
    rw [this]; exact hymem
  obtain ⟨hY, hO⟩ := extend_sigma h C X S₀ hs hSA T hST hTp v hv s hs1 hs2 hsmem
  refine ⟨_, hY, hO, -m, ?_⟩
  funext g
  have h3 := hs3 g
  rw [Pi.sub_apply, ArtinSoluble.cobd_apply] at h3
  rw [map_neg, Pi.neg_apply, ArtinSoluble.cobd_apply, map_smul, ← h3]
  dsimp only [ρ₁, B₀]
  abel

end ArtinAllFieldsProofs.TwoBlockLinking
