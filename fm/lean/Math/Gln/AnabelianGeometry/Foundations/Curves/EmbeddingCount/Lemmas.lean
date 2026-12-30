import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.ConjugateInNormalExtension
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.RamificationInvariance
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.RamificationTower
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.DecompositionGroupFibers
import Gln.AnabelianGeometry.Foundations.FieldTheory.Embeddings.LiftingAutomorphismsCount

noncomputable section

open Classical

namespace PadicSections.G.PlacesOverTower

open PadicSections.B PadicSections.V PadicSections.G.RamificationComap PadicSections.G.ValuationComapFiberCard PadicSections.G.EmbeddingLiftCount

variable {k F E N : Type} [Field k] [Field F] [Field E] [Field N] [Algebra k F] [Algebra k E]
  [Algebra k N] [Algebra F E] [Algebra F N] [Algebra E N] [IsScalarTower k F E] [IsScalarTower k F N]
  [IsScalarTower k E N] [IsScalarTower F E N]

omit [Algebra k F] [Algebra k E] [Algebra k N] [IsScalarTower k F E] [IsScalarTower k F N]
  [IsScalarTower k E N] [Algebra F E] [Algebra E N] [IsScalarTower F E N] in
theorem over_comap (U : ValuationSubring N) (g : N ≃ₐ[F] N) :
    (U.comap (g : N ≃+* N).toRingHom).comap (algebraMap F N) = U.comap (algebraMap F N) := by
  ext x; simp

omit [Algebra k F] [Algebra k E] [Algebra k N] [IsScalarTower k F E] [IsScalarTower k F N]
  [IsScalarTower k E N] [Algebra F E] [Algebra E N] [IsScalarTower F E N] in
theorem trans_F [Normal F N] (U₀ U : ValuationSubring N)
    (h : U.comap (algebraMap F N) = U₀.comap (algebraMap F N)) :
    ∃ g : N ≃ₐ[F] N, U₀.comap (g : N ≃+* N).toRingHom = U := by
  obtain ⟨σ, hσ⟩ := PadicSections.G.ValuationConjugacyNormal.conj_normal (K := F) U U₀ (fun a => by
    show a ∈ U.comap (algebraMap F N) ↔ a ∈ U₀.comap (algebraMap F N)
    rw [h])
  exact ⟨σ, by ext x; simp [hσ]⟩

omit [Algebra k F] [Algebra k E] [Algebra k N] [IsScalarTower k F E] [IsScalarTower k F N]
  [IsScalarTower k E N] in
theorem over_tower (U : ValuationSubring N) (W : ValuationSubring E)
    (hU : U.comap (algebraMap E N) = W) :
    U.comap (algebraMap F N) = W.comap (algebraMap F E) := by
  rw [← hU, IsScalarTower.algebraMap_eq F E N]
  ext x; simp

theorem core [IsAlgClosed k] (hF : IsFunField k F) [FiniteDimensional F E] [FiniteDimensional F N]
    [Normal F N] (q : HPlace k F) (U₀ : ValuationSubring N) (h0 : U₀.comap (algebraMap F N) = q.1)
    (W : HPlace k E) (e : ℕ) (hW : LiesOverWithRamificationIndex W q e) :
    Field.finInsepDegree F E * Nat.card {τ : E →ₐ[F] N // U₀.comap τ.toRingHom = W.1} = e := by
  have hFE := PadicSections.G.sum_ramificationIdx_places_eq_finrank k F E hF inferInstance
  have hFN := PadicSections.G.sum_ramificationIdx_places_eq_finrank k F N hF inferInstance
  have hE := hFE.1
  have hN := hFN.1
  have : FiniteDimensional E N := Module.Finite.of_restrictScalars_finite F E N
  have : Normal E N := Normal.tower_top_of_normal F E N
  have hEN := PadicSections.G.sum_ramificationIdx_places_eq_finrank k E N hE inferInstance
  have hunifF := (PadicSections.V.CBaseT_base k F hF).2.1
  have hunifE := (PadicSections.V.CBaseT_base k E hE).2.1
  have hunifN := (PadicSections.V.CBaseT_base k N hN).2.1
  have hG : Nat.card (N ≃ₐ[F] N) = Field.finSepDegree F N := card_aut F N
  have hH : Nat.card (N ≃ₐ[E] N) = Field.finSepDegree E N := card_aut E N
  have hsF := Field.finSepDegree_mul_finInsepDegree F N
  have hsE := Field.finSepDegree_mul_finInsepDegree E N
  have hins := Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic F E N
  have hnF : 0 < Module.finrank F N := Module.finrank_pos
  have hnE : 0 < Module.finrank E N := Module.finrank_pos
  have hGpos : Nat.card (N ≃ₐ[F] N) ≠ 0 := by
    rw [hG]; intro h0'; rw [h0', zero_mul] at hsF; omega
  have : Finite (N ≃ₐ[F] N) := Nat.finite_of_card_ne_zero hGpos
  let X := {U : ValuationSubring N // U.comap (algebraMap F N) = q.1}
  let D := {g : N ≃ₐ[F] N // U₀.comap (g : N ≃+* N).toRingHom = U₀}
  have exists_place_above₆ : ∀ U : ValuationSubring N, U.comap (algebraMap F N) = q.1 →
      Nat.card {g : N ≃ₐ[F] N // U₀.comap (g : N ≃+* N).toRingHom = U} = Nat.card D := by
    intro U hU
    obtain ⟨g₁, hg₁⟩ := trans_F U₀ U (hU.trans h0.symm)
    rw [← hg₁]
    exact card_fiber U₀ g₁
  have I1 : Nat.card (N ≃ₐ[F] N) = Nat.card X * Nat.card D := by
    refine card_of_fibers (A := N ≃ₐ[F] N) (fun g : N ≃ₐ[F] N => (⟨U₀.comap (g : N ≃+* N).toRingHom, by rw [over_comap, h0]⟩ : X))
      (fun U => ?_) (Nat.card D) (fun U => ?_)
    · obtain ⟨g, hg⟩ := trans_F U₀ U.1 (U.2.trans h0.symm)
      exact ⟨g, Subtype.ext hg⟩
    · rw [← exists_place_above₆ U.1 U.2]
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight (fun g => by simp [Subtype.ext_iff])
  obtain ⟨S, e', hS, he', hsum⟩ := hFN.2 q
  let P₀ : HPlace k N := mkP q U₀ h0
  have hP₀ : P₀ ∈ S := (hS P₀).2 h0
  set e₀ := e' P₀ with he₀
  have hconst : ∀ V ∈ S, e' V = e₀ := by
    intro V hV
    have hVo : V.1.comap (algebraMap F N) = q.1 := (hS V).1 hV
    obtain ⟨g, hg⟩ := trans_F U₀ V.1 (hVo.trans h0.symm)
    have h1 := ram_comap g q P₀ V hg.symm e₀ (he' P₀ hP₀).2
    exact ram_uniq (hunifF q) (hunifN V) (he' V hV).2 h1
  have hXS : Nat.card X = S.card := by
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    exact
      { toFun := fun U => ⟨mkP q U.1 U.2, (hS _).2 U.2⟩
        invFun := fun V => ⟨V.1.1, (hS V.1).1 V.2⟩
        left_inv := fun U => rfl
        right_inv := fun V => rfl }
  have I2 : Nat.card X * e₀ = Module.finrank F N := by
    rw [← hsum, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hXS]
  obtain ⟨SW, e'', hSW, he'', hsumW⟩ := hEN.2 W
  have hSWS : ∀ V ∈ SW, V ∈ S := by
    intro V hV
    refine (hS V).2 ?_
    have := over_tower (F := F) V.1 W.1 ((hSW V).1 hV)
    show V.1.comap (algebraMap F N) = q.1
    rw [this]; exact hW.1
  have htow : ∀ V ∈ SW, e'' V * e = e₀ := by
    intro V hV
    have h1 : LiesOverWithRamificationIndex V q e₀ := by
      rw [← hconst V (hSWS V hV)]; exact (he' V (hSWS V hV)).2
    exact (PadicSections.G.RamificationTower.ram_tower hunifF hunifE hunifN h1 (he'' V hV).2 hW).symm
  let Y := {U : ValuationSubring N // U.comap (algebraMap E N) = W.1}
  have hYS : Nat.card Y = SW.card := by
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    exact
      { toFun := fun U => ⟨⟨U.1, fun c => by
            have h := W.2.1 c
            rw [← U.2, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at h
            exact h,
          fun htop => W.2.2 (by rw [← U.2, htop]; ext x; simp)⟩, (hSW _).2 U.2⟩
        invFun := fun V => ⟨V.1.1, (hSW V.1).1 V.2⟩
        left_inv := fun U => rfl
        right_inv := fun V => rfl }
  have I3 : Nat.card Y * e₀ = Module.finrank E N * e := by
    rw [← hsumW, Finset.sum_mul, hYS, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun V hV => (htow V hV).symm)
  let Cg := {g : N ≃ₐ[F] N // (U₀.comap (g : N ≃+* N).toRingHom).comap (algebraMap E N) = W.1}
  have I4 : Nat.card Cg = Nat.card Y * Nat.card D := by
    refine card_of_fibers (fun g => (⟨U₀.comap (g.1 : N ≃+* N).toRingHom, g.2⟩ : Y))
      (fun U => ?_) (Nat.card D) (fun U => ?_)
    · obtain ⟨g, hg⟩ := trans_F U₀ U.1 ((over_tower U.1 W.1 U.2).trans (hW.1.trans h0.symm))
      exact ⟨⟨g, by rw [hg]; exact U.2⟩, Subtype.ext hg⟩
    · rw [← exists_place_above₆ U.1 ((over_tower U.1 W.1 U.2).trans hW.1)]
      apply Nat.card_congr
      exact
        { toFun := fun a => ⟨a.1.1, congrArg Subtype.val a.2⟩
          invFun := fun g => ⟨⟨g.1, by rw [g.2]; exact U.2⟩, Subtype.ext g.2⟩
          left_inv := fun a => rfl
          right_inv := fun g => rfl }
  have hcomp : ∀ g : N ≃ₐ[F] N,
      U₀.comap ((g : N →ₐ[F] N).comp (IsScalarTower.toAlgHom F E N)).toRingHom =
        (U₀.comap (g : N ≃+* N).toRingHom).comap (algebraMap E N) := by
    intro g; ext x; simp
  let M := {τ : E →ₐ[F] N // U₀.comap τ.toRingHom = W.1}
  have I5 : Nat.card Cg = Nat.card M * Nat.card (N ≃ₐ[E] N) := by
    refine card_of_fibers (fun g => (⟨(g.1 : N →ₐ[F] N).comp (IsScalarTower.toAlgHom F E N),
        by rw [hcomp]; exact g.2⟩ : M)) (fun τ => ?_) _ (fun τ => ?_)
    · obtain ⟨g, hg⟩ := lift_emb τ.1
      exact ⟨⟨g, by rw [← hcomp, hg]; exact τ.2⟩, Subtype.ext hg⟩
    · rw [← card_lift τ.1]
      apply Nat.card_congr
      exact
        { toFun := fun a => ⟨a.1.1, congrArg Subtype.val a.2⟩
          invFun := fun g => ⟨⟨g.1, by rw [← hcomp, g.2]; exact τ.2⟩, Subtype.ext g.2⟩
          left_inv := fun a => rfl
          right_inv := fun g => rfl }
  have hsEpos : 0 < Field.finSepDegree E N := by
    rcases Nat.eq_zero_or_pos (Field.finSepDegree E N) with h | h
    · rw [h, zero_mul] at hsE; omega
    · exact h
  have hsFpos : 0 < Field.finSepDegree F N := Nat.pos_of_ne_zero (by rwa [← hG])
  have hiEpos : 0 < Field.finInsepDegree E N := by
    rcases Nat.eq_zero_or_pos (Field.finInsepDegree E N) with h | h
    · rw [h, mul_zero] at hsE; omega
    · exact h
  have key : (Field.finSepDegree E N * Field.finSepDegree F N * Field.finInsepDegree E N : ℤ) *
      (Field.finInsepDegree F E * Nat.card M) =
      (Field.finSepDegree E N * Field.finSepDegree F N * Field.finInsepDegree E N : ℤ) * e := by
    have a1 : (Nat.card (N ≃ₐ[F] N) : ℤ) = Nat.card X * Nat.card D := by exact_mod_cast I1
    have a2 : (Nat.card X : ℤ) * e₀ = Field.finSepDegree F N * Field.finInsepDegree F N := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hsF, I2]
    have a3 : (Nat.card Y : ℤ) * e₀ = Field.finSepDegree E N * Field.finInsepDegree E N * e := by
      rw [← Nat.cast_mul, I3, ← hsE]; push_cast; ring
    have a4 : (Nat.card M : ℤ) * Nat.card (N ≃ₐ[E] N) = Nat.card Y * Nat.card D := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ← I5, I4]
    have a5 : (Nat.card (N ≃ₐ[E] N) : ℤ) = Field.finSepDegree E N := by exact_mod_cast hH
    have a6 : (Nat.card (N ≃ₐ[F] N) : ℤ) = Field.finSepDegree F N := by exact_mod_cast hG
    have a7 : (Field.finInsepDegree F N : ℤ) = Field.finInsepDegree F E * Field.finInsepDegree E N := by
      exact_mod_cast hins.symm
    linear_combination (-((Nat.card M : ℤ) * Field.finSepDegree E N * Field.finSepDegree F N)) * a7 +
      (-((Nat.card M : ℤ) * Field.finSepDegree E N)) * a2 +
      (-((Nat.card M : ℤ) * Nat.card X * e₀)) * a5 + ((Nat.card X : ℤ) * e₀) * a4 +
      (-((Nat.card Y : ℤ) * e₀)) * a1 + (Nat.card (N ≃ₐ[F] N) : ℤ) * a3 +
      ((Field.finSepDegree E N : ℤ) * Field.finInsepDegree E N * e) * a6
  have hpos : (Field.finSepDegree E N * Field.finSepDegree F N * Field.finInsepDegree E N : ℤ) ≠ 0 := by
    positivity
  have := mul_left_cancel₀ hpos key
  exact_mod_cast this

end PadicSections.G.PlacesOverTower
