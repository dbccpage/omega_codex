import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SelmerDeterminant.Representations
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EisensteinLadder.DeterminantLimits
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EisensteinLadder ArtinSoluble Iwasawa IsLocalRing Fld.Lev
attribute [local simp] flaggedMatrixRep_apply
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  [IsLocalRing R] [IsArtinianRing R]
  {n : ℕ} {S T V : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {Ξ : S.BoundedMeasures 𝔰}

theorem exists_spec (hC : Th.Carries S n) (h : IsSelmer Th Ξ) {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
    (z : Pt O Γ R) (φ : S.Tor (n + 1) × V.LevelClassGroup →ₜ* Γ) (y : Pt O (S.Tor (n + 1) × V.LevelClassGroup) R) (e : y = z.pull φ)
    (hy : Th.IsPointOfSheet y.fst) (hs : y.fst.centre ≤ 𝔰) :
    letI := z.toAlgebra
    ∃ P : GPt F n R, P.Above y.fst ∧ Th.Matches y.fst P ∧ IsFlagged S (Iwasawa O Γ) P ∧
      ∃ r : MatRep F.G (Fin (n + 1)) R, r.IsRep (Iwasawa O Γ) S.set ∧ (∀ g, r g = P.mat g) ∧
        ∀ W : F.Lev, S ≤ W → ∀ l : W.LevelClassGroup →ₜ* V.LevelClassGroup, (∀ g, l (W.toCl g) = V.toCl g) →
          (r.twist ((y.snd.chr.comp l.toMonoidHom).comp W.toCl.toMonoidHom)).IsRep (Iwasawa O Γ) W.set := by
  let _ := z.toAlgebra
  let i := φ.comp (.inl (S.Tor (n + 1)) V.LevelClassGroup)
  let c := φ.comp (.inr (S.Tor (n + 1)) V.LevelClassGroup)
  obtain ⟨P, ab, mt, fl⟩ := exists_flagged_representation hC h.seed z i y.fst (by subst e; simp [Pt.fst, Pt.pull_pull, i]) hy hs
  have : CA.IsCNL (Iwasawa O Γ) := {}
  have r : (flaggedMatrixRep fl).IsRep (Iwasawa O Γ) S.set := isRep_flaggedMatrixRep (PComplete.mem_maximalIdeal p _) fl
  refine ⟨P, ab, mt, fl, flaggedMatrixRep fl, r, fun _ => rfl, fun W le l hl => isRep_twist r le _ ?_⟩
  refine (isCont_chr z (V := W) (c.comp l)).congr fun g => ?_
  subst e; simp [Pt.snd, Pt.pull_pull, c]

theorem euler (hC : Th.Carries S n) (h : IsSelmer Th Ξ) (le : S.DeepLE T) {w : Place p} (hw : w ∉ T) (hd : w.IsDeep F.G)
    {φ : F.G} (hφ : w.IsFrob F.G φ) (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R) (hy : Th.IsPointOfSheet y.fst) (hs : y.fst.centre ≤ 𝔰) :
    Associated (Ξ.val (T.add w) (y.pull (.prodMap (.id _) (Fld.Lev.lower (S := T) (T := T.add w) fun _ => Or.inl))))
      ((Th.hecke y.fst (F.prime w)).eval (y.snd.chr (T.toCl φ) : R) * Ξ.val T y) := by
  let l : (T.add w).LevelClassGroup →ₜ* T.LevelClassGroup := Fld.Lev.lower (S := T) (T := T.add w) fun _ => Or.inl
  let y' : Pt O (S.Tor (n + 1) × (T.add w).LevelClassGroup) R := y.pull (.prodMap (.id _) l)
  have le' : S.DeepLE (T.add w) := ⟨fun v m => Or.inl (le.le m), fun v m n => by
    obtain a | ⟨g, hg, rfl⟩ := m
    exacts [le.deep v a n, hd.smul hg]⟩
  have f : y'.fst = y.fst := by simp only [y', Pt.fst, Pt.pull_pull]; congr 1; exact ContinuousMonoidHom.ext fun t => by simp
  have s : y'.snd = y.snd.pull l := by simp only [y', Pt.snd, Pt.pull_pull]; congr 1
  have hl : ∀ g, l ((T.add w).toCl g) = T.toCl g := fun g => congrArg T.toCl (Subtype.ext (by simp))
  let _ := y.toAlgebra
  have : CA.IsCNL (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) := {}
  obtain ⟨P, ab, mt, fl, r, hr, re, tw⟩ := exists_spec hC h y (.id _) y (Pt.pull_id y).symm hy hs
  let ρ := r.twist ((y.snd.chr.comp (ContinuousMonoidHom.id T.LevelClassGroup).toMonoidHom).comp T.toCl.toMonoidHom)
  have hρ : ρ.IsRep (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) T.set := by
    exact tw T le.le (.id _) fun _ => rfl
  have co : y.ContOver (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) := by simpa [Pt.pull_id] using contOver_pull y (.id _)
  have co' : y'.ContOver (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup)) := contOver_pull y _
  have e := h.spec T le _ y P hy hs co fl ab ρ fun g => by simp [ρ, re]
  have e' := h.spec (T.add w) le' _ y' P (f ▸ hy) (f ▸ hs) co' fl (f ▸ ab) ρ fun g => by
    simp [ρ, re, s, Pt.chr_pull, hl]
  have hk := Selmer.span_Xi_insert F.odd F.le T.isLevel hρ hw hφ
  have wT : T.set ⊆ (T.add w).set := fun _ => Or.inl
  refine AdicCompletionLimits.associated_iff.2 (e'.trans ?_)
  rw [← (hρ.mono wT).span_selDet (.xi F.le (T.add w).isLevel)]
  refine hk.trans ?_
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton, hρ.span_selDet (.xi F.le T.isLevel), e]
  congr 2
  rw [mt w (fun m => hw (le.le m)) φ hφ, Amitsur.eval_charpolyRev]
  simp [ρ, re]

theorem unique (hC : Th.Carries S n) (h : IsSelmer Th Ξ) {𝔱 : Ideal (T.𝔸 O (n + 1))} {Ξ' : T.BoundedMeasures 𝔱} (h' : IsSelmer Th Ξ')
    (L : Th.Levels) (hC' : Th.Carries T n) (le : S ≤ T) (le' : T.DeepLE V) (y : Pt O (T.Tor (n + 1) × V.LevelClassGroup) R)
    (hy : Th.IsPointOfSheet y.fst) (ht : y.fst.centre ≤ 𝔱) (hu : T.Unr S y.fst) (y₀ : Pt O (S.Tor (n + 1) × V.LevelClassGroup) R)
    (e : y₀ = y.pull ((S.toTor T _ le_rfl).prodMap (.id _))) (h₀ : Th.IsPointOfSheet y₀.fst) (hs : y₀.fst.centre ≤ 𝔰) :
    Associated (Ξ'.val V y) (Ξ.val V y₀) := by
  have sv : S.DeepLE V := (h'.seed.deep.of_deepLE le').deepLE (le.trans le'.le)
  let _ := y.toAlgebra
  have : CA.IsCNL (Iwasawa O (T.Tor (n + 1) × V.LevelClassGroup)) := {}
  obtain ⟨Q, ab, mt, fl, r, hr, re, tw⟩ := exists_spec hC' h' y (.id _) y (Pt.pull_id y).symm hy ht
  obtain ⟨P, ab₀, mt₀, fl₀, r₀, hr₀, re₀, tw₀⟩ := exists_spec hC h y _ y₀ e h₀ hs
  have f : y₀.fst = y.fst.pull (S.toTor T _ le_rfl) := by
    subst e; simp only [Pt.fst, Pt.pull_pull]; congr 1
  have s : y₀.snd = y.snd := by
    subst e; simp only [Pt.snd, Pt.pull_pull]; congr 1; exact ContinuousMonoidHom.ext fun t => by simp
  have low := L h.seed.large h'.seed.large le y.fst hy.near hu _ f h₀.near
  have cp (g : F.G) : (r g).charpolyRev = (r₀ g).charpolyRev :=
    charpolyRev_eq hr (hr₀.mono le) (fun w hw φ hφ => by
      rw [re, re₀, ← mt w hw φ hφ, ← mt₀ w (fun m => hw (le m)) φ hφ, low.hecke hy w hw]) g
  let χ := (y.snd.chr.comp (ContinuousMonoidHom.id V.LevelClassGroup).toMonoidHom).comp V.toCl.toMonoidHom
  have hρ : (r.twist χ).IsRep (Iwasawa O (T.Tor (n + 1) × V.LevelClassGroup)) V.set := tw V le'.le (.id _) fun _ => rfl
  have hρ₀ : (r₀.twist χ).IsRep (Iwasawa O (T.Tor (n + 1) × V.LevelClassGroup)) V.set := by
    simpa only [χ, s] using tw₀ V sv.le (.id _) fun _ => rfl
  have co : y.ContOver (Iwasawa O (T.Tor (n + 1) × V.LevelClassGroup)) := by simpa [Pt.pull_id] using contOver_pull y (.id _)
  have co₀ : y₀.ContOver (Iwasawa O (T.Tor (n + 1) × V.LevelClassGroup)) := e ▸ contOver_pull y _
  refine AdicCompletionLimits.associated_iff.2 ((h'.spec V le' _ y Q hy ht co fl ab (r.twist χ) fun g => by simp [χ, re]).trans
    (Eq.trans ?_ (h.spec V sv _ y₀ P h₀ hs co₀ fl₀ ab₀ (r₀.twist χ) fun g => by simp [χ, re₀, s]).symm))
  simpa using Selmer.selIdeal_prodRev (Selmer.balanced_xi F.le V.isLevel) hρ (fun _ : Unit => hρ₀) fun g => by
    simp [Amitsur.charpolyRev_smul, cp]

end ArtinAllFields.EisensteinLadder.DeterminantLimits
