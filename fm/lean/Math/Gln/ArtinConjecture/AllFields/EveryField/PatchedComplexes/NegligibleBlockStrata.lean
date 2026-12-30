import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.NegligibleStrata
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.SingleStratumKey
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.ReductionToStratum
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx

theorem strata_blk {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) (B : Blk N M K) (le : B.V ⊆ wild p K)
    {J J₀ : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt B.V J) (h₀ : IsCompactOpenSubgroupAt B.V J₀) (s : ℕ) : ∃ n > 0, ∃ e : ℕ,
    ∀ (R : Type) [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] S (δ : Fin N → (Af K)ˣ →* Rˣ), IsChar p S δ → S.ncard ≤ s →
    ∀ W : Rep.{0} R J, (∀ w : W, p • w = 0) → (∀ g : J, g.1 ∈ J₀ → W.ρ g = 1) →
    ∀ A₀ A, X.IsSupp S A₀ → X.IsSupp S A → B.Inv X A₀ → B.Inv X A → ∀ r : R,
    (∀ I ∈ A \ A₀, IsFamily N I → ∃ u : Kˣ, IsSUnit (S \ B.V) (princ u) ∧
      (∏ i, (δ i (part {v ∈ S | i.1 ∈ I v ∧ ¬ B.Has v i} (princ u)) : R)) ^ n - 1 ∣ r) →
    ∀ z : (X.rel (coef S (cong p K N) (indSub (parRel X S δ B) ((compactInductionFunctor R B.V J).obj W))) A₀ A).Ch, Ch.DifferentialGrading.d z = 0 → ∃ z', Ch.DifferentialGrading.d z' = r ^ e • z := by
  obtain ⟨n, hn, e₁, H2⟩ := ArtinAllFieldsProofs.StrataBlockAnnihilation.kills_key X B le hJ h₀ s
  obtain ⟨m, H1⟩ := ArtinAllFieldsProofs.StrataBlockAnnihilation.reduce_blk X B le s
  refine ⟨n, hn, e₁ * m, ?_⟩
  intro R _ _ _ S δ hδ hs W hp ht A₀ A hA₀ hA i₀ i r hr z hz
  have k := H1 R S δ hδ hs ((compactInductionFunctor R B.V J).obj W) (isSmoothRep_ind _ _) A₀ A hA₀ hA i₀ i (r ^ e₁)
    (fun A₁ A' s₁ s' j₁ j' l₀ l₁ l₂ o => H2 R S δ hδ hs W hp ht A₁ A' s₁ s' j₁ j' l₁ o r
      (fun I hI hf => hr I ⟨l₂ hI.1, fun h => hI.2 (l₀ ⟨h, l₂ hI.1⟩)⟩ hf))
  rw [pow_mul]
  exact k z hz

variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]

namespace Num

variable {y : Datum N (StageRingProduct R) S} {x : StageRingProduct R →+* A} {𝒜 𝒜' : ℕ → Set (Pos D.K)} (le : 𝒜' ≤ 𝒜)
  (su : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m) ∧ D.X.IsSupp (D.lev S m) (𝒜' m))
include le su

variable (ok : y.Ok) (ae : FactorsThroughGerm x) (full : S.Full)
include ok ae full

theorem near_res {κ : Type} [CommRing κ] (f : A →+* κ) (hp : (p : κ) = 0) {B : Blk N M D.K} (hB : B.V ⊆ wild p _) (inv : ∀ m, B.Inv D.X (𝒜 m) ∧ B.Inv D.X (𝒜' m))
    {π : Tower M D.K R} (h : IsTest p B.V π) (ng : ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∀ I ∈ 𝒜 m \ 𝒜' m, IsFamily N I → D.Negligible (y.map (f.comp x)) B (D.fam N S m I)) :
    Near f (Y := (D.bcx x 𝒜 y B).obj π) (Y' := (D.bcx x 𝒜' y B).obj π) ((patchRes _ _ x _ le).app π) := by
  obtain ⟨⟨b, wi⟩, J, J₀, hJ, h₀, ind⟩ := h
  obtain ⟨n₀, hn₀, e, st⟩ := strata_blk D.X B hB hJ h₀ S.primes.card
  obtain ⟨r, ur, hr⟩ := ArtinAllFieldsProofs.ConeNullhomotopicModP.exists_prod D ok ae full f hp B hB hn₀
  intro n
  let K (i : StageIndex₂) : ArtinAllFields.OperatorCalculus.Cx (R i.1) :=
    (tot (ArtinAllFieldsProofs.ConeNullhomotopicModP.cn (chainsRestrict D.X (D.lev S i.2) (parRel D.X (D.lev S i.2) (D.stageCharacter₂ y i) B) (le i.2)))).obj (π i)
  let ρ := (patchRes D.X (D.lev S) x (fun i : StageIndex₂ => parRel D.X (D.lev S i.2) (D.stageCharacter₂ y i) B) le).app π
  let c : AsCone ρ ((ArtinAllFields.OperatorCalculus.tens x).cx.obj (ArtinAllFields.OperatorCalculus.pi K)) :=
    (AsCone.pi fun i => ArtinAllFieldsProofs.ConeNullhomotopicModP.asTot _ (π i)).map (ArtinAllFields.OperatorCalculus.tens x).F
  have rk : ArtinAllFields.OperatorCalculus.RankAt f (𝟙 ((ArtinAllFields.OperatorCalculus.tens x).cx.obj (ArtinAllFields.OperatorCalculus.pi K))) n 0 := by
    refine ArtinAllFieldsProofs.ConeNullhomotopicModP.rankAt_id_tens_pi_zero ae f hp K n ((r ^ e) ^ ((1 - (n - b)).toNat * (2 * b + 1)))
      (by simp only [map_pow]; exact (ur.pow _).pow _) ((ArtinAllFieldsProofs.ConeNullhomotopicModP.eventually_snd ng).mono fun i hi => ?_)
    have := ok.ring i.1
    have hc := D.isChar ok i
    have key := fun W p0 tr => st (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i) hc
      ((Set.ncard_image_le S.primes.finite_toSet).trans (Set.ncard_coe_finset _).le) W p0 tr (𝒜' i.2) (𝒜 i.2) (su i.2).2 (su i.2).1
      (inv i.2).2 (inv i.2).1 (r i) fun I hI hF => hr i I (hi I hI hF)
    exact ArtinAllFieldsProofs.ConeNullhomotopicModP.rankAt_stage D.X hc (hB.trans hc.lev.wild) (su i.2).1 (su i.2).2 (inv i.2).1 (inv i.2).2 (le i.2) hJ
      (r i ^ e) key (π i) b (wi i) (ind i) n
  have e1 : (c.iso.inv ≫ 𝟙 _) ≫ c.iso.hom = 𝟙 (CochainComplex.mappingCone ρ) := by simp
  have rk' := (rk.precomp c.iso.inv).postcomp c.iso.hom
  rw [e1] at rk'
  exact rk'

end ArtinAllFields.EF.Sh.Num
