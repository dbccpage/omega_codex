import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RestrictionNullHomotopy.Units
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ConeNullhomotopicModP
open ArtinAllFields.EF _root_.ArtinAllFields ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx

variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {κ : Type} [CommRing κ]

theorem exists_fam {y : Datum N (StageRingProduct R) S} (ok : y.Ok) {x : StageRingProduct R →+* A} (ae : FactorsThroughGerm x) (full : S.Full) (f : A →+* κ) (hp : (p : κ) = 0)
    (B : Blk N M D.K) (hB : B.V ⊆ wild p _) {n : ℕ} (hn : 0 < n) (J : S.Fam N) {a : S.H} (ha : a ∈ S.U) (un : D.IsUnitAt B.V a)
    (nz : IsUnit (∏ k, ((y.map (f.comp x)).δ k (S.part {v | k ∈ J v ∧ ¬ B.Has (D.pl v 0) k} a) : κ) - 1)) :
    ∃ t : StageRingProduct R, IsUnit (f (x t)) ∧ ∀ i : StageIndex₂, ∀ I : Pos D.K, D.fam N S i.2 I = J → ∃ u : D.Kˣ, IsSUnit (D.lev S i.2 \ B.V) (princ u) ∧
      (∏ k, (D.stageCharacter₂ y i k (part {v ∈ D.lev S i.2 | k.1 ∈ I v ∧ ¬ B.Has v k} (princ u)) : R i.1)) ^ n - 1 ∣ t i := by
  obtain ⟨u, su, lu⟩ := D.exists_units full hB ha un
  let V (k : Fin N) (m : ℕ) : Set (Pl D.K) := (fun w : S.primes => D.pl w m) '' {w | k ∈ J w ∧ ¬ B.Has (D.pl w m) k}
  let χ : StageRingProduct R := fun i => ∏ k, (D.stageCharacter₂ y i k (part (V k i.2) (princ (u i.2))) : R i.1)
  have has (w : F.Prime) (m : ℕ) (k : Fin N) : B.Has (D.pl w m) k ↔ B.Has (D.pl w 0) k := by
    by_cases g : Gal.Wild w
    · rw [(D.stagePlace_wild w m).2.2 g]
    · exact ⟨fun h => absurd ((D.stagePlace_wild w m).1.1 (hB h.1)) g, fun h => absurd ((D.stagePlace_wild w 0).1.1 (hB h.1)) g⟩
  have set_eq (k : Fin N) : {w : S.primes | ∀ᶠ m in ArtinSoluble.NatHyperfilter, D.pl w m ∈ V k m} = {w : S.primes | k ∈ J w ∧ ¬ B.Has (D.pl w 0) k} := by
    ext w
    simp only [Set.mem_setOf_eq, V, Set.mem_image]
    refine ⟨fun h => ?_, fun h => Filter.Eventually.of_forall fun m => ⟨w, ⟨h.1, (has w m k).not.2 h.2⟩, rfl⟩⟩
    obtain ⟨m, ⟨w', ⟨h₁, h₂⟩, e⟩, inj⟩ := (h.and (D.injOn S)).exists
    obtain rfl : w' = w := Subtype.ext (inj w'.2 w.2 e)
    exact ⟨h₁, (has _ m k).not.1 h₂⟩
  let c (k : Fin N) : S.H := S.part {w | k ∈ J w ∧ ¬ B.Has (D.pl w 0) k} a
  have lim_c (k) : D.lim S (fun m => part (V k m) (princ (u m))) = c k := by rw [D.lim_part, lu, set_eq]
  have ev : x χ = x (∏ k, (y.δ k (c k) : StageRingProduct R)) := by
    refine sub_eq_zero.1 ((map_sub x _ _).symm.trans (ae _ ?_))
    filter_upwards [Filter.eventually_all.2 fun k => (D.chrs_eq_delta_lim ok fun i : StageIndex₂ => part (V k i.2) (princ (u i.2))).mono fun i h => h k] with i hi
    simp only [χ, Pi.sub_apply, Finset.prod_apply, sub_eq_zero]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hi k, lim_c]
    rfl
  refine ⟨χ ^ n - 1, ?_, fun i I hI => ⟨u i.2, su i.2, dvd_of_eq ?_⟩⟩
  · refine isUnit_pow_sub_one (f.comp x) hp (fun i => (ok.ring i.1).nil) χ
      (fun i => isNilpotent_prod_sub_one _ _ fun k _ => D.isNilpotent_chrs_sub_one ok i k _) ?_ hn
    rw [RingHom.comp_apply, ev, ← RingHom.comp_apply, map_prod]
    exact nz
  · have (k : Fin N) : {v ∈ D.lev S i.2 | k.1 ∈ I v ∧ ¬ B.Has v k} = V k i.2 := by
      ext v
      simp only [V, Set.mem_image, Set.mem_setOf_eq, Num.lev, ← hI, Num.fam, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, h₁, h₂⟩
        exact ⟨⟨w, hw⟩, ⟨h₁, h₂⟩, rfl⟩
      · rintro ⟨w, ⟨h₁, h₂⟩, rfl⟩
        exact ⟨⟨w, w.2, rfl⟩, h₁, h₂⟩
    simp only [this]
    rfl

theorem exists_prod {y : Datum N (StageRingProduct R) S} (ok : y.Ok) {x : StageRingProduct R →+* A} (ae : FactorsThroughGerm x) (full : S.Full) (f : A →+* κ) (hp : (p : κ) = 0)
    (B : Blk N M D.K) (hB : B.V ⊆ wild p _) {n : ℕ} (hn : 0 < n) :
    ∃ r : StageRingProduct R, IsUnit (f (x r)) ∧ ∀ i : StageIndex₂, ∀ I : Pos D.K, (∃ a ∈ S.U, D.IsUnitAt B.V a ∧
        IsUnit (∏ k, ((y.map (f.comp x)).δ k (S.part {v | k ∈ D.fam N S i.2 I v ∧ ¬ B.Has (D.pl v 0) k} a) : κ) - 1)) →
      ∃ u : D.Kˣ, IsSUnit (D.lev S i.2 \ B.V) (princ u) ∧
        (∏ k, (D.stageCharacter₂ y i k (part {v ∈ D.lev S i.2 | k.1 ∈ I v ∧ ¬ B.Has v k} (princ u)) : R i.1)) ^ n - 1 ∣ r i := by
  have : Finite (S.Fam N) := inferInstanceAs (Finite (S.primes → Finset (Fin N)))
  have := Fintype.ofFinite (S.Fam N)
  let P (J : S.Fam N) : Prop := ∃ a ∈ S.U, D.IsUnitAt B.V a ∧
    IsUnit (∏ k, ((y.map (f.comp x)).δ k (S.part {v | k ∈ J v ∧ ¬ B.Has (D.pl v 0) k} a) : κ) - 1)
  choose t ut ht using fun J : {J // P J} =>
    exists_fam D ok ae full f hp B hB hn J.1 J.2.choose_spec.1 J.2.choose_spec.2.1 J.2.choose_spec.2.2
  refine ⟨∏ J, t J, by simpa only [map_prod, IsUnit.prod_iff] using fun J _ => ut J, fun i I h => ?_⟩
  obtain ⟨u, s, d⟩ := ht ⟨_, h⟩ i I rfl
  refine ⟨u, s, d.trans ?_⟩
  rw [Finset.prod_apply]
  exact Finset.dvd_prod_of_mem (fun J => t J i) (Finset.mem_univ _)

end ArtinAllFieldsProofs.ConeNullhomotopicModP
