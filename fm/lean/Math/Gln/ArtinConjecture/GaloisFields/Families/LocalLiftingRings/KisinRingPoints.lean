import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.FullSupport
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
set_option autoImplicit false
open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.LocalLiftingStep
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem isLift_congr {E : Cf l} {H : Subgroup G} {ρb ρb' : Rep n (kl l)} (h : ∀ g ∈ H, ρb g = ρb' g)
    {A : Type} [CommRing A] [Algebra (OE E) A] {𝔞 : Ideal A} {σ : Rep n A}
    (hl : IsLift E H ρb 𝔞 σ) : IsLift E H ρb' 𝔞 σ :=
  ⟨hl.hom, hl.cont, fun g hg i j => by
    obtain ⟨o, a, b⟩ := hl.red g hg i j
    exact ⟨o, a, by rw [b, h g hg]⟩⟩

theorem isUniv_congr {E : Cf l} {H : Subgroup G} {ρb ρb' : Rep n (kl l)} (h : ∀ g ∈ H, ρb g = ρb' g)
    {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} (u : IsUniv E H ρb R ρ) : IsUniv E H ρb' R ρ :=
  ⟨isLift_congr h u.1, fun A σ hs => u.2 A σ (isLift_congr (fun g hg => (h g hg).symm) hs)⟩

theorem bar_comp {E : Cf l} {A B : Type} [CommRing A] [Algebra (OE E) A] [CommRing B] [Algebra (OE E) B]
    (x : B →ₐ[OE E] Ql l) (f : A →ₐ[OE E] B) (c : Ql l ⊗[OE E] A) :
    bar (x.comp f) c = bar x (Algebra.TensorProduct.map (AlgHom.id (Ql l) (Ql l)) f c) := by
  induction c with
  | zero => simp
  | tmul a r => simp [bar]
  | add a b ha hb => simp [ha, hb]

theorem gIrr_points_of_isPrime {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) (R : CompleteNoetherianLocalAlgebra E)
    (𝔮 : Ideal (Ql l ⊗[OE E] R.R)) (h𝔮 : 𝔮.IsPrime) (y : PolarisedDeformation.Pt R) (hy : 𝔮 ≤ RingHom.ker (bar y)) :
    PolarisedDeformation.IsGeometricallyIrreducibleSet R {x | 𝔮 ≤ RingHom.ker (bar x)} := by
  refine ⟨⟨y, hy⟩, fun c d hcd => ?_⟩
  by_cases hm : c * d ∈ 𝔮
  · rcases h𝔮.mem_or_mem hm with hc | hc
    · exact Or.inl fun x hx => RingHom.mem_ker.1 (hx hc)
    · exact Or.inr fun x hx => RingHom.mem_ker.1 (hx hc)
  · obtain ⟨x, hx, hne⟩ := (LocalLiftingRing.A.alg.dens l E R fd).2 𝔮 h𝔮 _ hm
    exact absurd (by rw [map_mul]; exact hcd x hx) hne

theorem opt (E : Cf l) (fd : FiniteDimensional ℚ_[l] E) (H : Subgroup G) (hG : Good l H) (R : CompleteNoetherianLocalAlgebra E)
    (ρ : Rep n R.R) (u : IsUniv E H (fun _ => 1) R ρ) (r : Rep n (OE E)) (x : PolarisedDeformation.Pt R)
    (hx : IsPt H ρ (x : R.R →+* Ql l) (push (coefficientRingInclusion₂ E) r)) :
    ∃ y : R.R →ₐ[OE E] (LocalLiftingRing.A.alg.self E fd).R, (Algebra.ofId (OE E) (Ql l)).comp y = x ∧
      ∀ g ∈ H, push (y : R.R →+* (LocalLiftingRing.A.alg.self E fd).R) ρ g = r g := by
  have hLi := ((LocalLiftingRing.A.alg.ptInt l E R x fd).2.2 n H _ ρ u.1).2 _ hx
  obtain ⟨σE, hσE, hhom, hcont⟩ := LocalLiftingRing.Alg.lift_self LocalLiftingRing.A.alg fd hLi.1
    (fun g hg i j => ((r g).val i j).2.1)
  have heq : ∀ g ∈ H, σE g = r g := fun g hg => by
    ext i j
    have := congrArg (fun M : GL (Fin n) (Ol l) => ((M.val i j : Ol l) : Ql l)) (hσE g hg)
    exact this
  have hlift : IsLift E H (fun _ => 1) (maximalIdeal (LocalLiftingRing.A.alg.self E fd).R) σE :=
    (LocalLiftingRing.isLift_iff (R := LocalLiftingRing.A.alg.self E fd) (π := rs E) (fun o => rfl)
      (fun o => coefficientResidue_eq_zero_iff.trans (LocalLiftingRing.A.alg.self_mem fd o).symm)).2 ⟨hhom, hcont, fun g hg => by
        show Matrix.GeneralLinearGroup.map (rs E) (σE g) = 1
        rw [heq g hg]
        exact hLi.2 g hg⟩
  obtain ⟨y, hy, -⟩ := u.2 (LocalLiftingRing.A.alg.self E fd) σE hlift
  have hpt : IsPt H ρ (((Algebra.ofId (OE E) (Ql l)).comp y : R.R →ₐ[OE E] Ql l) : R.R →+* Ql l)
      (push (coefficientRingInclusion₂ E) r) := fun g hg => by
    ext i j
    have e := congrArg (fun M : GL (Fin n) (LocalLiftingRing.A.alg.self E fd).R => M i j) ((hy g hg).trans (heq g hg))
    exact congrArg (fun o : OE E => (o : Ql l)) e
  have hU := (LocalLiftingRing.regIff LocalLiftingRing.A.alg l n E H (fun _ => 1) R ρ fd hG u).1 _ hLi
  exact ⟨y, hU.unique hpt hx, fun g hg => (hy g hg).trans (heq g hg)⟩

theorem loc_step (hK : ArtinGalois.Loc.KisinCrystallineLiftingRings) (E : Cf l) (fd : FiniteDimensional ℚ_[l] E) (k₀ : Fld) (P : Ideal Zb)
    (r₀ r₁ : Rep n (OE E)) (hAt : ArtinGalois.Loc.IsPadicPlace l k₀ P) (hL : Large E k₀ P)
    (hC : ArtinGalois.Loc.Connect k₀ P (push (coefficientRingInclusion₂ E) r₀) (push (coefficientRingInclusion₂ E) r₁)) :
    ∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (I : Ideal R.R) (Z : Set (PolarisedDeformation.Pt R))
      (y₀ y₁ : R.R →ₐ[OE E] (LocalLiftingRing.A.alg.self E fd).R),
      IsHom (loc k₀ P) ρ ∧ Cont (loc k₀ P) (maximalIdeal R.R) ρ ∧
      ArtinGalois.Loc.IsCrystallineArtinianQuotients E (R.R ⧸ I) k₀ P (push (Ideal.Quotient.mk I) ρ) ∧
      PolarisedDeformation.IsGeometricallyIrreducibleSet R Z ∧ Z ⊆ PolarisedDeformation.V R I ∧
      (Algebra.ofId (OE E) (Ql l)).comp y₀ ∈ Z ∧ (Algebra.ofId (OE E) (Ql l)).comp y₁ ∈ Z ∧
      (∀ g ∈ loc k₀ P, push (y₀ : R.R →+* (LocalLiftingRing.A.alg.self E fd).R) ρ g = r₀ g) ∧
      (∀ g ∈ loc k₀ P, push (y₁ : R.R →+* (LocalLiftingRing.A.alg.self E fd).R) ρ g = r₁ g) := by
  obtain ⟨hred, h, E', R', ρ', I', hCR', -, -, hOQ'⟩ := hC
  have hG : Good l (loc k₀ P) := LocalLiftingRing.goodLoc l k₀ P Fact.out hAt.1 hAt.2.1
  have hred0 : ∀ g ∈ loc k₀ P, (fun _ => (1 : GL (Fin n) (kl l))) g = red (push (coefficientRingInclusion₂ E) r₀) g :=
    fun g hg => (hred g hg).1.symm
  have hconn := ((LocalLiftingRing.bridge LocalLiftingRing.A.alg l n E' (loc k₀ P) _ _ R' ρ' hCR'.fd hG
    (isUniv_congr hred0 hCR'.univ)).2.2 _ I' hCR'.quot).1 hOQ'
  obtain ⟨⟨R, ρ, I, hCR⟩, hall⟩ := hK l n k₀ P h E hAt fd hL
  obtain ⟨-, hcrys⟩ := hall R ρ I hCR
  have hOQ := ((LocalLiftingRing.bridge LocalLiftingRing.A.alg l n E (loc k₀ P) _ _ R ρ fd hG
    (isUniv_congr hred0 hCR.univ)).2.2 _ I hCR.quot).2 hconn
  obtain ⟨x₁, x₂, hp₁, hp₂, 𝔭, h𝔭, h𝔭1, h𝔭2⟩ := hOQ
  let q := Ideal.Quotient.mkₐ (OE E) I
  let T := Algebra.TensorProduct.map (AlgHom.id (Ql l) (Ql l)) q
  let 𝔮 := 𝔭.comap T
  have hp : 𝔭.IsPrime := h𝔭.1.1
  have hq : 𝔮.IsPrime := Ideal.comap_isPrime T 𝔭
  have mem : ∀ x : (R.R ⧸ I) →ₐ[OE E] Ql l, 𝔭 ≤ RingHom.ker (bar x) →
      𝔮 ≤ RingHom.ker (bar (x.comp q)) := fun x hx c hc => by
    rw [RingHom.mem_ker, bar_comp]; exact hx hc
  obtain ⟨y₀, hy₀, hr₀⟩ := opt E fd _ hG R ρ hCR.univ r₀ (x₁.comp q) hp₁
  obtain ⟨y₁, hy₁, hr₁⟩ := opt E fd _ hG R ρ hCR.univ r₁ (x₂.comp q) hp₂
  refine ⟨R, ρ, I, {x | 𝔮 ≤ RingHom.ker (bar x)}, y₀, y₁, hCR.univ.1.hom, hCR.univ.1.cont, hcrys,
    gIrr_points_of_isPrime fd R 𝔮 hq _ (mem x₁ h𝔭1), ?_, ?_, ?_, hr₀, hr₁⟩
  · intro x hx r hr
    have h1 : (1 : Ql l) ⊗ₜ[OE E] r ∈ 𝔮 := by
      show T (1 ⊗ₜ r) ∈ 𝔭
      have : q r = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hr
      simp [T, this]
    have h2 := hx h1
    rwa [RingHom.mem_ker, PolarisedDeformation.ca1.bar_one] at h2
  · show 𝔮 ≤ _
    rw [hy₀]; exact mem x₁ h𝔭1
  · show 𝔮 ≤ _
    rw [hy₁]; exact mem x₂ h𝔭2

end ArtinGaloisProofs.LocalLiftingStep
