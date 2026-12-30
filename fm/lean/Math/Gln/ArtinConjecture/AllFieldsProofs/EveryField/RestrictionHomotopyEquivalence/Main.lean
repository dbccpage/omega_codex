import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RestrictionHomotopyEquivalence.SupportStages
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped Classical
namespace ArtinAllFieldsProofs.RestrictionHomotopyEquivalence
open CategoryTheory ArtinAllFields ArtinAllFields.Cx ArtinAllFields.EF.Sh
open ArtinSoluble (NatHyperfilter)

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {y : Datum N (StageRingProduct R) S} {x : StageRingProduct R →+* A}
  {𝒜 𝒜' : ℕ → Set (Pos D.K)}

theorem mem_contributionIdeal (ok : y.Ok) (full : S.Full) (φ : S.Fam N) {a : S.H} (ha : a ∈ S.U) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ I : Pos D.K, D.fam N S i.2 I = φ →
      ((∏ k, (y.δ k (S.torusElementOfFamily φ a k) : StageRingProduct R)) - 1) i ∈ contributionIdeal (D.lev S i.2) (D.stageCharacter₂ y i) I := by
  obtain ⟨u, hu, lu⟩ := D.exists_units full (Set.empty_subset _) ha (fun _ hv => hv.elim)
  let V : Fin N → ℕ → Set (Pl D.K) := fun k m => (fun v : S.primes => D.pl v m) '' {v | k ∈ φ v}
  have sel : ∀ k, {v : S.primes | ∀ᶠ m in NatHyperfilter, D.pl v m ∈ V k m} = {v | k ∈ φ v} := fun k => Set.ext fun v => by
    refine ⟨fun hv => ?_, fun hv => Filter.Eventually.of_forall fun m => ⟨v, hv, rfl⟩⟩
    obtain ⟨m, ⟨w, hw, e⟩, inj⟩ := (hv.and (D.injOn S)).exists
    have : w = v := Subtype.ext (inj w.2 v.2 e)
    exact this ▸ hw
  have lims : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ k, D.stageCharacter₂ y i k (part (V k i.2) (princ (u i.2))) = (y.at_ i).δ k (S.torusElementOfFamily φ a k) := by
    refine Filter.eventually_all.2 fun k => (D.chrs_eq_delta_lim ok fun i => part (V k i.2) (princ (u i.2))).mono fun i e => ?_
    have e' := e k
    rw [D.lim_part S (V k) fun m => princ (u m), sel, lu] at e'
    exact e'
  filter_upwards [lims] with i hi I hI
  refine Ideal.subset_span ⟨u i.2, by simpa using hu i.2, ?_⟩
  rw [Pi.sub_apply, Finset.prod_apply, Pi.one_apply]
  refine congrArg (· - 1) (Finset.prod_congr rfl fun k _ => ?_)
  have : {v ∈ D.lev S i.2 | k.1 ∈ I v} = V k i.2 := by
    subst hI
    ext v
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hk⟩
      exact ⟨⟨w, hw⟩, by simpa [Num.fam] using hk, rfl⟩
    · rintro ⟨w, hk, rfl⟩
      exact ⟨⟨w, w.2, rfl⟩, by simpa [Num.fam] using hk⟩
  rw [this, hi k]
  rfl

theorem exists_kill (ok : y.Ok) (ae : FactorsThroughGerm x) (full : S.Full)
    (ng : ∀ᶠ m in NatHyperfilter, ∀ I ∈ 𝒜 m \ 𝒜' m, IsFamily N I →
      ∃ a ∈ S.U, IsUnit (x (∏ i, (y.δ i (S.torusElementOfFamily (D.fam N S m I) a i) : StageRingProduct R)) - 1)) :
    ∃ r : StageRingProduct R, IsUnit (x r) ∧ ∀ i : StageIndex₂, ∀ I ∈ 𝒜 i.2 \ 𝒜' i.2, IsFamily N I → r i ∈ contributionIdeal (D.lev S i.2) (D.stageCharacter₂ y i) I := by
  let good : Finset (S.Fam N) := Finset.univ.filter fun φ => ∃ a ∈ S.U, IsUnit (x (∏ i, (y.δ i (S.torusElementOfFamily φ a i) : StageRingProduct R)) - 1)
  choose a ha hu using fun φ : good => (Finset.mem_filter.1 φ.2).2
  let b : StageRingProduct R := ∏ φ : good, ((∏ k, (y.δ k (S.torusElementOfFamily φ.1 (a φ) k) : StageRingProduct R)) - 1)
  have hb : IsUnit (x b) := by
    simp only [b, map_prod]
    exact IsUnit.prod_univ_iff.2 fun φ => by simpa using hu φ
  have ev : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ I ∈ 𝒜 i.2 \ 𝒜' i.2, IsFamily N I → b i ∈ contributionIdeal (D.lev S i.2) (D.stageCharacter₂ y i) I := by
    have ng' : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ I ∈ 𝒜 i.2 \ 𝒜' i.2, IsFamily N I →
        ∃ a ∈ S.U, IsUnit (x (∏ k, (y.δ k (S.torusElementOfFamily (D.fam N S i.2 I) a k) : StageRingProduct R)) - 1) :=
      Pat.eventually_stageUltrafilter_iff.2 (Filter.Eventually.of_forall fun _ => ng)
    filter_upwards [ng', Filter.eventually_all.2 fun φ : good => mem_contributionIdeal D ok full φ.1 (ha φ)] with i h₁ h₂ I hI fI
    let φ : good := ⟨D.fam N S i.2 I, Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁ I hI fI⟩⟩
    refine Ideal.mem_of_dvd _ ?_ (h₂ φ I rfl)
    simp only [b, Finset.prod_apply]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ φ)
  let r : StageRingProduct R := fun i => if ∀ I ∈ 𝒜 i.2 \ 𝒜' i.2, IsFamily N I → b i ∈ contributionIdeal (D.lev S i.2) (D.stageCharacter₂ y i) I then b i else 0
  have e : x r = x b := sub_eq_zero.1 ((map_sub x r b).symm.trans (ae _ (ev.mono fun i h => sub_eq_zero.2 (if_pos h))))
  refine ⟨r, e ▸ hb, fun i I hI fI => ?_⟩
  by_cases h : ∀ I ∈ 𝒜 i.2 \ 𝒜' i.2, IsFamily N I → b i ∈ contributionIdeal (D.lev S i.2) (D.stageCharacter₂ y i) I
  · simp only [r, if_pos h]; exact h I hI fI
  · simp only [r, if_neg h]; exact zero_mem _

theorem isHomotopyEquivalence_restriction (le : 𝒜' ≤ 𝒜) (su : ∀ m, D.X.IsSupp (D.lev S m) (𝒜 m) ∧ D.X.IsSupp (D.lev S m) (𝒜' m))
    (ok : y.Ok) (ae : FactorsThroughGerm x) (full : S.Full)
    (ng : ∀ᶠ m in NatHyperfilter, ∀ I ∈ 𝒜 m \ 𝒜' m, IsFamily N I →
      ∃ a ∈ S.U, IsUnit (x (∏ i, (y.δ i (S.torusElementOfFamily (D.fam N S m I) a i) : StageRingProduct R)) - 1)) :
    IsHomotopyEquivalence ((patchingFunctor x).map fun i : StageIndex₂ =>
      (D.X.valid_sys (S := D.lev S i.2) (U := cong p D.K N) (π := D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) (A := 𝒜 i.2)).isDifferentialGraded₂.toHom
        (D.X.valid_sys (S := D.lev S i.2) (U := cong p D.K N) (π := D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) (A := 𝒜' i.2)).isDifferentialGraded₂
        (Ch.Sys.map _ _ id id)) := by
  obtain ⟨r, hr, mem⟩ := exists_kill D ok ae full ng
  obtain ⟨e, he⟩ := strata N S.primes.card F.d
  have card : ∀ m, (D.lev S m).ncard ≤ S.primes.card := fun m =>
    (Set.ncard_image_le S.primes.finite_toSet).trans (Set.ncard_coe_finset _).le
  have st : ∀ i : StageIndex₂, Isog ((r i) ^ e)
      ((D.X.valid_sys (S := D.lev S i.2) (U := cong p D.K N) (π := D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) (A := 𝒜 i.2)).isDifferentialGraded₂.toHom
        (D.X.valid_sys (S := D.lev S i.2) (U := cong p D.K N) (π := D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) (A := 𝒜' i.2)).isDifferentialGraded₂
        (Ch.Sys.map _ _ id id)) := fun i =>
    isog_res D.X (D.isChar ok i) (su i.2).2 (le i.2) _
      (he p D.K (R i.1) (R i.1) D.X _ _ (D.isChar ok i) (card i.2) D.deg_eq.le _ _ (su i.2).2 (su i.2).1 (r i) (mem i))
  exact (FactorsThroughGerm.map_isog (x := x) ae (u := r ^ e) (Filter.Eventually.of_forall st)).isHomotopyEquivalence_of_isog_of_isUnit (by rw [map_pow]; exact hr.pow e)

end ArtinAllFieldsProofs.RestrictionHomotopyEquivalence
