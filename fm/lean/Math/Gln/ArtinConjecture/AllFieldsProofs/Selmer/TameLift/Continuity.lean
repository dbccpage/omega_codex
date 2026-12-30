import Gln.ArtinConjecture.AllFieldsProofs.Selmer.TameLift.IdealLinearMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.TameLiftDecompositionGroup
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal ArtinAllFieldsProofs.SquareZeroLiftDefects ArtinAllFieldsProofs.CorrectedLiftSolution

section Cont
variable {R A : Type} [CommRing R] [CommRing A] {φ : R →+* A} {K : Ideal R} {l : R → A}
  {ι : Type} [Fintype ι] [DecidableEq ι]

def entriesMemIdealSubmodule (K : Ideal R) : Submodule R (Matrix ι ι R) where
  carrier := {M | EntriesMemIdeal₃ K M}
  add_mem' := fun hM hN => entriesMemIdeal_add hM hN
  zero_mem' := entriesMemIdeal_zero
  smul_mem' := fun a _ hM => entriesMemIdeal_smul a hM

theorem map_mem_of_mem_smul (h : Smo.Fn φ K l) (hJ : ∀ a ∈ Ring.jacobson R, φ a ∈ Ring.jacobson A) (j : ℕ)
    {z : Matrix ι ι R} (hz : z ∈ (Ring.jacobson R) ^ j • entriesMemIdealSubmodule (ι := ι) K) :
    EntriesMemIdeal₃ K z ∧ z.map l ∈ (Ring.jacobson A) ^ j • (⊤ : Submodule A (Matrix ι ι A)) := by
  have hmap : Ideal.map φ (Ring.jacobson R) ≤ Ring.jacobson A :=
    Ideal.map_le_iff_le_comap.2 fun a ha => hJ a ha
  refine Submodule.smul_induction_on (p := fun z => EntriesMemIdeal₃ K z ∧ z.map l ∈ (Ring.jacobson A) ^ j • (⊤ : Submodule A (Matrix ι ι A)))
    hz ?_ ?_
  · intro r hr M hM
    refine ⟨entriesMemIdeal_smul r hM, ?_⟩
    rw [map_smul' h r hM]
    have hφr : φ r ∈ (Ring.jacobson A) ^ j := by
      have h1 : φ r ∈ Ideal.map φ ((Ring.jacobson R) ^ j) := Ideal.mem_map_of_mem φ hr
      rw [Ideal.map_pow] at h1
      exact Ideal.pow_right_mono hmap j h1
    exact Submodule.smul_mem_smul hφr Submodule.mem_top
  · rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨entriesMemIdeal_add ha hb, ?_⟩
    rw [map_add' h ha hb]
    exact Submodule.add_mem _ ha' hb'

theorem cont_map [IsNoetherianRing R] {T : Type} [TopologicalSpace T] (h : Smo.Fn φ K l)
    (hJ : ∀ a ∈ Ring.jacobson R, φ a ∈ Ring.jacobson A) (e : T → Matrix ι ι R) (hK : ∀ s, EntriesMemIdeal₃ K (e s))
    (he : IsCont R e) : IsCont A (fun s => (e s).map l) := by
  obtain ⟨N, -, -, hN⟩ := he
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul (Ring.jacobson R) (entriesMemIdealSubmodule (ι := ι) K)
  refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun r s => ?_⟩
  filter_upwards [hN (r + c) s] with s' hs'
  have hz : e s' - e s ∈ (Ring.jacobson R) ^ (r + c) • (⊤ : Submodule R (Matrix ι ι R)) ⊓ entriesMemIdealSubmodule (ι := ι) K :=
    ⟨Submodule.smul_mono le_rfl le_top hs', entriesMemIdeal_sub (hK s') (hK s)⟩
  rw [hc (r + c) (by omega)] at hz
  have hz' : e s' - e s ∈ (Ring.jacobson R) ^ r • entriesMemIdealSubmodule (ι := ι) K := by
    have h2 := Submodule.smul_mono (le_refl ((Ring.jacobson R) ^ (r + c - c))) (inf_le_right (a := (Ring.jacobson R) ^ c • (⊤ : Submodule R (Matrix ι ι R)))) hz
    rwa [Nat.add_sub_cancel] at h2
  rw [← map_sub' h (hK s') (hK s)]
  exact (map_mem_of_mem_smul h hJ r hz').2

theorem isCont_comp {M T T' : Type} [AddCommGroup M] [Module R M] [TopologicalSpace T] [TopologicalSpace T']
    {a : T → M} (ha : IsCont R a) {q : T' → T} (hq : Continuous q) : IsCont R (fun s => a (q s)) := by
  obtain ⟨N, hN, hmem, hloc⟩ := ha
  exact ⟨N, hN, fun s => hmem (q s), fun r s => hq.continuousAt.eventually (hloc r (q s))⟩

theorem isCont_sub {M T : Type} [AddCommGroup M] [Module R M] [TopologicalSpace T]
    {a b : T → M} (ha : IsCont R a) (hb : IsCont R b) : IsCont R (fun s => a s - b s) := by
  obtain ⟨N, hN, hmem, hloc⟩ := ha
  obtain ⟨N', hN', hmem', hloc'⟩ := hb
  refine ⟨N ⊔ N', hN.sup hN', fun s => Submodule.sub_mem _ (Submodule.mem_sup_left (hmem s))
    (Submodule.mem_sup_right (hmem' s)), fun r s => ?_⟩
  filter_upwards [hloc r s, hloc' r s] with s' h1 h2
  have : a s' - b s' - (a s - b s) = (a s' - a s) - (b s' - b s) := by abel
  rw [this, Submodule.smul_sup]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
end Cont
end ArtinAllFieldsProofs.TameLiftDecompositionGroup
