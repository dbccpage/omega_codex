import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RatioDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.BasePoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.Normalisation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.Main
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
variable {𝔶 : Ideal (𝒰 O D.K n)} {𝔠 : Cond D.K} {𝔜 : Chain O A}

theorem smooth_plainToLadder : ∀ᶠ S in far A, ∀ 𝔭 : Ideal (𝒰 O D.K n), 𝔭.IsPrime → sols O n S ≤ 𝔭 → (p : 𝒰 O D.K n) ∉ 𝔭 →
    SmoothAt (plainToLadder O D n) (plainSolutionIdeal O 0 D.K.G S) (sols O n S) 𝔭 := ArtinAllFieldsProofs.LiftingAtP.head_holds

theorem Lifts.locus {𝔭 X} (l : Lifts 𝔶 𝔭) (h : IsPBase 0 A 𝔭 X) (h' : IsBase A 𝔶) : ∀ᶠ S in high A, ∀ 𝔠, IsPar 𝔠 n →
    𝔠.ideal O (uP O D Empty n).toLoc ≤ 𝔭 → ∃ 𝔮, Nice (𝔠.locus 𝔶 S) 𝔮 𝔶 ∧ Lifts 𝔮 (parallelLocus 0 𝔭 𝔠 S) := by
  filter_upwards [high_le (Lo.eventually_far_un h), high_le JetLifting.far_based, high_le h'.eventually_isUnobstructed] with S U b V 𝔠 c le
  exact ⟨_, JetLifting.nice_par U b V l c le⟩

theorem Lifts.family {𝔭 X} (l : Lifts 𝔶 𝔭) (h : IsPBase 0 A 𝔭 X) (h' : IsBase A 𝔶) : ∀ᶠ S in high A, ∀ (R : Type) [CommRing R] [IsCNL R] [Algebra O R]
    (s : 𝒰 O D.K n →ₐ[O] R) (P : PlainUniversalRing O D Empty n →ₐ[O] R), IsLocalHom s → IsLocalHom P → parallelLocus 0 𝔭 {} S ≤ RingHom.ker P → Cond.locus {} 𝔶 S ≤ RingHom.ker s →
    s.comp (plainToLadder O D n) = P.comp (toK O D Empty n) →
    ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra O C) (s' : 𝒰 O D.K n →ₐ[O] C) (P' : PlainUniversalRing O D Empty n →ₐ[O] C) (σ : C →ₐ[O] R),
      RingHom.ker P' = parallelLocus 0 𝔭 {} S ∧ Cond.locus {} 𝔶 S ≤ RingHom.ker s' ∧ s'.comp (plainToLadder O D n) = P'.comp (toK O D Empty n) ∧ σ.comp s' = s ∧ σ.comp P' = P := by
  filter_upwards [high_le (Lo.eventually_far_un h), high_le JetLifting.far_based, high_le h'.eventually_isUnobstructed] with S U b V
  exact JetLifting.family_par U b V l

theorem exists_above : ∀ᶠ S in far A, ∀ (E : Scal O) (R) (x : Tay E (PlainUniversalRingEmpty O D n) R), IsIntegrallyClosed E.Λ → IsLocalHom x.pt →
    (sheet 𝔜 S n).comap (plainToLadder O D n) ≤ x.ker → RegAt ((sheet 𝔜 S n).comap (plainToLadder O D n)) x.prime → ∃! h : Tay E (NormalisedHeckeRing 𝔜 S n) R, Above h.f x.f := by
  filter_upwards [(𝔜.base 0 n).eventually_isUnobstructed] with S U E R x _ _ l r
  have N := U.nice (𝔠 := {}) ⟨JetLifting.par_nil.1, le_sup_right.trans (JetLifting.flag_core.trans U.ge)⟩
  have q := N.prime.comap (plainToLadder O D n)
  have := (JetLifting.std_zero_G (n := n)).isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S)
  exact JetLifting.above_ser (plainDataHom O D n) (EF.Smo.isCompleteNoetherianLocal_quotient_of_le (plainSolutionIdeal_plainToLadder.trans (Ideal.comap_mono (le_sup_left.trans N.ge))) le_rfl q)
    (congrArg (fun f : 𝕋 O D.K n →ₐ[O] 𝒰 O D.K n => (sheet 𝔜 S n).comap f) JetLifting.plainToLadder_data) x l r

theorem Bases.Under.sheet_eq {B : Bases O A} (h : B.Under 𝔜) {a} (lt : a + n < 3 * D.N) :
    ∀ᶠ S in high A, (Cond.locus {} (𝔜.pt a n) S).comap (plainToLadder O D n) = (sheet 𝔜 S n).comap (plainToLadder O D n) := by
  filter_upwards [high_le ((JetLifting.akin (B.isBase 0 n) (JetLifting.pakin B lt) (Set.subset_univ _) (𝔜.base a n) (𝔜.base 0 n) (h a n) (h 0 n)).locus_eq
    (𝔜.base a n) (𝔜.base 0 n))] with S e
  rw [e {} (n + 1) ⟨fun v i l => (if_neg fun k => Nat.not_lt.2 l k.2.1).symm, fun _ m => m.elim⟩]

end ArtinAllFields.EF.LocalAtP
