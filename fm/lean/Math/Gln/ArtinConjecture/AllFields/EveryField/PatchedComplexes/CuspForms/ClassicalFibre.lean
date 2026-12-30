import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.ClassicalFibre.WildLevel
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms
open Polynomial Topology Ch _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (𝔫 : Num F) {S : F.Lev}
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]

theorem mult_le {e : Eig N S O} (dp : S.IsDeep) (sm : e.Small) (η : e.η = 0) {T B : Finset (Pl 𝔫.K)} (hT : ↑T = wild p 𝔫.K) (le : T ⊆ B) {D : HidaTheory.Dat p N O ℂ (T : Set (Pl 𝔫.K))}
    (h : D.For 𝔫.X fun i => (e.δ i).comp (𝔫.toH S)) {A} (hA : A = ∅ ∨ A = .univ) {V : Set F.Prime} {Q : Pl 𝔫.K → O[X]}
    (hQ : ∀ P, FieldType₂.under 𝔫.fld P ∉ B → F.prime (.ofQ p P) ∈ V ∧ Q (FieldType₂.under 𝔫.fld P) = e.hecke (F.prime (.ofQ p P))) :
    ∃ c, N * T.card + c = N * S.primes.card ∧ ∀ k, 𝔫.mult (fun _ => A) V e ⊥ k ≤ ∑ j ∈ .range (c + 1), c.choose j * rank (𝔫.X.sys D.ps A) B Q (-(k + j)) := by
  obtain ⟨S₀, sub, dp₀, _⟩ : ∃ S₀ ≤ S, S₀.IsDeep ∧ IsEmpty (Tame S₀) := ⟨_, Gal.wildLev_le S, Gal.wildLev_deep, ⟨fun v => v.2 (Gal.mem_wildLev.1 v.1.2)⟩⟩
  obtain ⟨c, hc⟩ := Nat.le.dest (Nat.mul_le_mul_left N (Finset.card_le_card (Gal.primes_subset.2 sub)))
  obtain ⟨m, inj⟩ := (𝔫.injOn S₀).exists
  obtain ⟨_, -, hp⟩ := ClassicalFibre.base p O
  refine ⟨c, by rwa [← Set.ncard_coe_finset, hT, ← ClassicalFibre.lev_wild 𝔫 S₀ m, Num.lev, inj.ncard_image, Set.ncard_coe_finset], fun k => ?_⟩
  let e₀ : Eig N S₀ O := ⟨⟨fun i => (e.δ i).comp (S₀.mapH S le_rfl).toMonoidHom, 0, 0⟩, e.hecke⟩
  have sm₀ : e₀.Small := ⟨fun i _ => sm.δ i _, isEmptyElim⟩
  have δ (i a) : e.δ i (𝔫.toH S a) = e₀.δ i (𝔫.toH S₀ a) := congrArg (e.δ i) <| show _ = S₀.mapH S le_rfl _ by
    simp only [FixedFieldPlaces.wildPartLimit_apply, Num.map_lim_eq_lim_part, ClassicalFibre.lev_wild, part_part, Set.inter_self]
  refine (𝔫.mult_level dp₀ hp sm₀ (hA.imp (fun e => funext fun _ => e) fun e => funext fun _ => e) dp sm ⟨sub, isEmptyElim, fun v _ => congrFun η v⟩ δ (fun _ _ => rfl) hc).trans
    (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (ClassicalFibre.mult_wild 𝔫 dp₀ sm₀ hT (Finset.coe_subset.2 le) h δ hA (fun w n => ?_) _))
  obtain ⟨P, rfl⟩ := FieldType₂.under_surjective _ w
  exact ⟨_, ⟨(hQ P n).1, fun m => n (le (hT.ge (ClassicalFibre.wild_of_mem 𝔫 dp (𝔫.gen_const P) m)))⟩, 𝔫.gen_const P, (hQ P n).2.symm⟩

end ArtinAllFields.EF.Sh.PatchedCuspForms
