import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.NumberLimit
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Integers
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Interpolation₂
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (𝔫 : Sh.Num F) {S : F.Lev} {A O : Type} [CommRing A] [IsCNL A] [IsDomain A]
  [IsDiscreteValuationRing A] [Algebra ℤ_[p] A] [CommRing O] [IsCNL O] [PComplete p O] [Ints p O] {z : Rep p n A} {Q : ℕ → F.Lev} {Z : ℕ → Rep p n A}

theorem exists_numbers (h : IsApprox S z Q Z) (rep : IsRep E F.G S.set z) (dp : S.IsDeep) (f : A →+* O) [IsLocalHom f] (α : Sh.Tame S → Fin (n + 1) → O)
    (inj : ∀ v, Function.Injective (α v)) (roots : ∀ v : Sh.Tame S, ((z.map f).rep F (frob v.1.1)).charpoly = ∏ i, (.X - .C (α v i))) :
    ∃ (δ : Fin (n + 1) → S.H →* Oˣ) (δ' : ∀ m, Fin (n + 1) → (Q m).H →* Oˣ), (∀ i a, (δ i a).1 - 1 ∈ maximalIdeal O) ∧
      (∀ w ∈ pPlaces p, ∀ g ∈ w.D ⊓ F.G, ∀ i, δ i (S.loc w g) = f (z.δ w g i)) ∧ (∀ (v : Sh.Tame S) i, δ i v.φ = α v i) ∧
      (∀ (v : Sh.Tame S) i (q : Polynomial O), (z.map f).rep F (Gal.tau v.1.1) = Polynomial.aeval ((z.map f).rep F (frob v.1.1)) q → δ i v.τ = q.eval (α v i)) ∧
      (∀ᶠ m in NatHyperfilter, Numbers (δ' m) ((Z m).map f) ∧ (∀ i a, (δ' m i a).1 - 1 ∈ maximalIdeal O) ∧ ∀ w ∈ tames (Q m), ∀ i k, i ≠ k →
        ∃ g : F.G, ↑g ∈ w.D ∧ (δ' m i ((Q m).loc w g)).1 ≠ padicIntHom p O (F.ε g) * δ' m k ((Q m).loc w g)) ∧
      ∀ j, ∀ᶠ m in NatHyperfilter, ∀ i, (Units.map (algebraMap O (Sh.TruncatedStageRing O j)).toMonoidHom).comp ((δ' m i).comp ((𝔫.lim (Q m)).comp (Pi.constMonoidHom ℕ _))) =
        𝔫.chr ((Units.map (algebraMap O (Sh.TruncatedStageRing O j)).toMonoidHom).comp (δ i)) m := by
  have := Ints.isDomain p O; have := Ints.isDiscreteValuationRing_integers₂ p O; have := Ints.charZero p O
  let := (padicIntHom p O).toAlgebra
  replace rep := rep.map f
  simp only [rep.rep_apply] at roots ⊢
  have mem (v : S.primes) := S.mem_primes.1 v.2
  have fm (v : F.Prime) : (frob v).1 ∈ v.place.D ⊓ F.G := ⟨Gal.frob_mem v, (frob v).2⟩
  choose χ l hφ hτ using fun v : Sh.Tame S => isLoc_tame rep v.2 (fun g m => deep_comm rep ((dp _ (mem v)).resolve_left v.2) m (fm _)) (inj v) (roots v)
  obtain ⟨δ, nb, e⟩ := exists_of_loc rep mem (by simpa only [Fld.prime_place] using Subtype.val_injective) (fun u m => ⟨⟨_, S.prime_mem_primes.2 m⟩, by simp⟩)
    (χ := fun v => if w : Wild v.1 then (z.map f).δ v.1.place else χ ⟨v, w⟩) fun v => by split_ifs with w; exacts [isLoc_wild rep w, l ⟨v, w⟩]
  replace e (v : Sh.Tame S) (g m i) : _ = χ v g i := (e v g m i).trans (by rw [dif_neg v.2])
  replace hφ (v : Sh.Tame S) (i) : δ i v.φ = α v i := (e v _ (fm _) i).trans (congrFun (hφ v) i)
  have sm := numbers_small rep nb
  obtain ⟨δ', k, cv⟩ := exists_stage_numbers 𝔫 rep (Th.fixedField 𝔫) (lims h f) nb dp (by simpa only [hφ] using inj)
  refine ⟨δ, δ', sm, nb.wild, hφ, fun v i q r => (e v _ ⟨Gal.tau_mem v.2, (Gal.tau _).2⟩ i).trans (hτ v _ q i r), k, fun j => eventually_all.2 fun i => ?_⟩
  obtain ⟨o, ho⟩ := Sh.FixedFieldPlaces.exists_order (Sh.Datum.Small.ok (y := ⟨δ, 0, 0⟩) ⟨sm, fun _ _ => not_isUnit_zero⟩ dp (PComplete.mem_maximalIdeal p O)) j
  simp only [MonoidHom.ext_iff]
  refine DeterminantLimit.los fun a => ?_
  filter_upwards [Sh.FixedFieldPlaces.chr_spec (Λ := Sh.TruncatedStageRing O j) 𝔫 S o a, cv_iff_eventually_sub_mem_pow.1 (cv i a) (j + 1)] with m s c
  exact .trans (Units.ext (by exact Ideal.Quotient.eq.2 c)) (s ((Units.map (algebraMap O (Sh.TruncatedStageRing O j)).toMonoidHom).comp (δ i)) (ho 0 i)).2.symm

end ArtinAllFields.EF.MC.Interpolation₂
