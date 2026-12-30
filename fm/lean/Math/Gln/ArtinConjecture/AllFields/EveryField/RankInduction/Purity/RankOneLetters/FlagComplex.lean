import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.Characters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Value.Fibre
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitMap
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
open CategoryTheory IsLocalRing Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [IsScal p W] [CommRing A] {S T : F.Lev} {𝔣 : Frame W 0 S}
open Sh (StageRingProduct TruncatedStageRing)
open scoped RankInduction₂.Fr

theorem rev_eq (P : Dat F 0 A) (v) : P.rev v 0 = 1 ∧ P.rev v 1 = -(1 - P.a v 0) ∧ ∀ k, P.rev v (k + 2) = 0 := by
  simp [Dat.rev, Dat.Q, poly, Polynomial.coeff_one, Polynomial.coeff_X, sub_eq_neg_add, Polynomial.revAt]

theorem a_mem (v) : (uT (OO W) F 0).a v 0 ∈ maximalIdeal _ := Ser.X_mem _

theorem residue_rev (v) : residue _ ((uT (OO W) F 0).rev v 1) = -1 := by
  rw [(rev_eq _ v).2.1, RingHom.map_neg, RingHom.map_sub, (residue_eq_zero_iff _).2 (a_mem v), RingHom.map_one, sub_zero]

section
variable (D : Sh.Num F) {R : ℕ → Type} [∀ j, CommRing (R j)] {x : StageRingProduct R →+* A}

theorem lim_nil [IsLocalRing A] (l : Pat.IsLim StageUltrafilter₃ x) (st : ∀ j, Sh.IsSt p (R j)) {a : StageRingProduct R} (h : ∀ᶠ i in StageUltrafilter₃, IsNilpotent (a i)) : x a ∈ maximalIdeal A :=
  (Sh.FixedFieldPlaces.mem_max l st _).2 ⟨fun i => if IsNilpotent (a i) then a i else 0, fun i => by dsimp only; split_ifs with k; exacts [k, .zero], l.congr (h.mono fun _ h => if_pos h)⟩

theorem exists_homotopyEquivalence_carries [∀ j, Algebra ℤ_[p] (R j)] {N} {y z : Sh.Datum N (StageRingProduct R) S} (one : N = 1) (ok : y.Ok) (ok' : z.Ok) (δ : ∀ k a, y.δ k (D.toH S a) = z.δ k (D.toH S a)) (η : y.η = z.η) (s : y.s = z.s)
    (nb : z.Numbered) (ae : Sh.FactorsThroughGerm x) : ∃ f : D.borelChartComplex ⊥ x y ⟶ D.patchedFlagComplex x ⊥ z,
      Sh.IsHomotopyEquivalence f ∧ Sh.Carries f (D.sop ⊥ x y) fun T => D.patchedOperatorEnd x ⊥ T z := by
  delta Sh.Num.sop Sh.Num.borelChartComplex
  have e : (D.sharp y).obj (D.ordWild y) = (D.sharp z).obj (D.ordWild z) := by
    rw [Sh.HomotopyMultiplicities.ordWild_congr D ok ok' δ]
    generalize D.ordWild z = V
    cases y; cases z; cases η; cases s; rfl
  generalize (D.sharp y).obj (D.ordWild y) = V at e
  subst e
  obtain ⟨f, k, c, i⟩ := D.compare_ord ok' ae (.inl rfl) nb
  exact ⟨f, i.isHomotopyEquivalence_of_isog_of_isUnit (by subst one; simp [Sh.Datum.disc, Sh.disc]), c⟩
end

variable [Algebra ℤ_[p] W]

variable (𝔣) in
theorem residue_x (a c : StageRingProduct (TruncatedStageRing 𝔣.Λ)) (h : ∀ᶠ i in StageUltrafilter₃, IsNilpotent (a i - c i)) : residue _ (𝔣.x a) = residue _ (𝔣.x c) := by
  rw [← sub_eq_zero, ← RingHom.map_sub, ← RingHom.map_sub, residue_eq_zero_iff]
  exact fun u => lim_nil (Sh.isLim_lim 𝔣.Λ) (Sh.isSt_st (MC.LValueAlgebra.p_Λ 𝔣)) (a := a - c) h (isUnit_of_map_unit 𝔣.ι _ u)

variable (𝔣) in
theorem nonempty_root (dp : S.IsDeep) : Nonempty (Root 𝔣) := by
  obtain ⟨δ, sm, w, t⟩ := NumberedRoots.exists_chr dp (B := 𝔣.Λ) (MC.LValueAlgebra.p_Λ 𝔣) (𝔣.y.δ 0) (𝔣.small.δ 0) (fun v s => cond s (𝔣.y.η v 0) (𝔣.y.s v 0 - 1)) fun v =>
    Bool.forall_bool.2 ⟨fun u => a_mem (W := W) ⟨v.1.1, v.2⟩ <| by
      have e : 𝔣.ι (Fr.const _ (𝔣.y.s v 0)) = (-1) ^ 1 * (uT (OO W) F 0).rev ⟨v.1.1, v.2⟩ 1 := 𝔣.s v 0
      have u := ((u.map (Fr.const _)).map 𝔣.ι).neg
      simp only [cond_false, RingHom.map_sub, RingHom.map_one, e, rev_eq] at u
      rwa [pow_one, neg_mul_neg, one_mul, neg_sub, sub_sub_cancel] at u, 𝔣.small.η v 0⟩
  exact ⟨δ, sm, w, fun v => (t v false).trans (add_sub_cancel _ _), fun v => t v true⟩

theorem exists_homotopyEquivalence_carries_ocx {n} (𝔣 : Frame W n S) (zero : n = 0) (𝔫 : Sh.Num F) (z : Sh.Datum (n + 1) 𝔣.Λ S) (ok : z.st.Ok) (nb : z.st.Numbered) (η : 𝔣.y.η = z.η) (s : 𝔣.y.s = z.s)
    (w : ∀ k a, z.δ k (S.part {v | Gal.Wild v.1} a) = 𝔣.y.δ k (S.part {v | Gal.Wild v.1} a)) (g : 𝕋 (OO W) F n →+* A) :
    ∃ f : 𝔣.cx (𝔣.ord 𝔫) g ⟶ 𝔫.patchedFlagComplex (g.comp 𝔣.x) ⊥ z.st, Sh.IsHomotopyEquivalence f ∧ Sh.Carries f (𝔣.op (𝔣.ord 𝔫) g) fun T => 𝔫.patchedOperatorEnd (g.comp 𝔣.x) ⊥ T z.st := by
  have h := exists_homotopyEquivalence_carries 𝔫 (congrArg (· + 1) zero) (𝔣.small.ok ok.deep (MC.LValueAlgebra.p_Λ 𝔣)) ok (fun k a => by simp only [← Sh.HomotopyMultiplicities.part_wild_lim_eq_wildPartLimit, Sh.Datum.st, Sh.Datum.map, MonoidHom.comp_apply, w])
    (by simp only [Sh.Datum.st, Sh.Datum.map, η]) (by simp only [Sh.Datum.st, Sh.Datum.map, s]) nb (MC.LValueAlgebra.ae' 𝔣 g)
  exact (MC.LValueAlgebra.same 𝔣 𝔫 g fun Y o => ∃ f : Y ⟶ 𝔫.patchedFlagComplex (g.comp 𝔣.x) ⊥ z.st, Sh.IsHomotopyEquivalence f ∧ Sh.Carries f o fun T => 𝔫.patchedOperatorEnd (g.comp 𝔣.x) ⊥ T z.st).mp h

seal Frame.cx Frame.op Sh.Num.patchedFlagComplex Sh.Num.patchedOperatorEnd

namespace Root
variable (ρ : Root 𝔣) (dp : S.IsDeep) (𝔫 : Sh.Num F)

theorem x_δ (a) : 𝔣.x (ρ.y.st.δ 0 a).1 = ρ.val a := MC.LValueAlgebra.x_const 𝔣 (ρ.δ a).1

theorem numbered (f : 𝔣.Λ →+* A) : (ρ.y.map f).Numbered :=
  ⟨fun v => funext (Fin.forall_fin_one.2 (by simp [Sh.Datum.map, y, Sh.esym, Finset.powersetCard_one, ρ.φ])), fun v i => by simp [Sh.Datum.map, Sh.Datum.poly, y, ρ.τ]⟩

include dp
theorem ok : ρ.y.st.Ok := Sh.Datum.Small.ok ⟨fun _ => ρ.small, 𝔣.small.η⟩ dp (MC.LValueAlgebra.p_Λ 𝔣)

theorem he (g : 𝕋 (OO W) F 0 →+* A) : ∃ f : 𝔣.cx (𝔣.ord 𝔫) g ⟶ 𝔫.patchedFlagComplex (g.comp 𝔣.x) ⊥ ρ.y.st,
    Sh.IsHomotopyEquivalence f ∧ Sh.Carries f (𝔣.op (𝔣.ord 𝔫) g) fun T => 𝔫.patchedOperatorEnd (g.comp 𝔣.x) ⊥ T ρ.y.st := by
  have := exists_homotopyEquivalence_carries_ocx 𝔣 rfl 𝔫 ρ.y (ρ.ok dp) (ρ.numbered _) rfl rfl (Fin.forall_fin_one.2 ρ.wild) g
  exact this

end ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters.Root
