import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Constituents.SimpleModuleAnnihilation
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Constituents.NumberedFrameModel
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Letters
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open scoped Classical
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {𝔱 : ComplexChoices W D} {S : D.K.Lev}
  {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱) (ν : NumberedSplittingAlgebra (𝔱.fr n S))

namespace BranchLemmas
variable (dp : S.IsDeep) (hS : S.Large)

open ArtinSoluble.Iwasawa in
include dp hS in
theorem ok_none_of_isDeepModulus {T} (m : BlockStep₂.IsDeepModulus S T) (s U g) : 𝔷.Ok true S ((none, s), ⟨T, U, g, 0⟩) := by
  have le : 𝔷.X (none, s) ⊔ S ≤ T := sup_le (fun _ h => T.isLevel.2 h) m.le
  have : Ideal.span {(p : T.Λ)} ⊔ tors ℤ_[p] T.LevelClassGroup ≤ (Ideal.span {(p : ArtinSoluble.Iwasawa ℤ_[p] (BlockStep₂.ClassGroupModTorsion T))}).comap (push _ (BlockStep₂.ClassGroupModTorsion.mk T)) :=
    sup_le (by simp) <| augIdeal_le.2 fun g h => by simp [show BlockStep₂.ClassGroupModTorsion.mk T g = 1 from (QuotientGroup.eq_one_iff g).2 (Subgroup.le_topologicalClosure _ h)]
  exact ⟨le, fun _ => ⟨⊥, .head _, bot_le, ZetaOperatorFamily.reg_katz dp hS m.1 (fun h => m.zeta hS (Ideal.mem_span_singleton.1 (this h))) s⟩, fun _ => ZetaOperatorFamily.isLetter dp le⟩

theorem exists_model (e : C.k' = 0) {o : Bool} (ho : bif o then C.first = true else b + 2 * D.b ≤ C.k) :
    ∃ (N : ℕ) (P : BlockStep₂.Step _ _ n N), IsModel (C.c + b) C 𝔷 ν dp hS C.first o P ∧ P.y.δ = ν.orientedCharacters C ∧ ∀ (k : Type) [Field k] (f : OO ν.Λ →+* k),
      (∀ a ∈ S.U, ∏ i, f (Sh.lim _ (ν.y.st.δ i a)) = 1) →
      (∀ M (B : Sh.Blk (n + 1) M _), B.V = ∅ → BlockStep₂.Apart 𝔱.𝔫 (ν.y.st.map (f.comp (Sh.lim _))) B (bif C.first then .last n else 0)) →
      (b + 2 * D.b ≤ C.k → ∀ h : C.c + b + D.N ≤ n + 1, BlockStep₂.Apart 𝔱.𝔫 (ν.y.st.map (f.comp (Sh.lim _))) (block 𝔱 h) (bif C.first then .last n else 0)) →
      BlockStep₂.Apart 𝔱.𝔫 (P.at_ f) (BlockStep₂.up P.B) (.last n) := by
  have sum := C.sum
  have size : D.N = 2 * D.b + 1 := rfl
  have num : C.c = (bif C.first then 0 else C.k' + 1) ∧ C.edge = bif C.first then C.k else C.k' := ⟨rfl, rfl⟩
  unfold NumberedSplittingAlgebra.orientedCharacters
  generalize C.first = c at ho num ⊢
  cases c <;> cases o <;> simp only [cond, Bool.false_eq_true] at ho num
  · have h : C.c + b + D.N ≤ n + 1 := by omega
    obtain ⟨P, m, y, ap⟩ := model_first (C := C) 𝔷 ν dp hS (by omega) h (by omega)
    exact ⟨_, P, m, funext y, fun k _ f d _ a => ap k f d (a ho h)⟩
  · have h : C.c + b + D.N ≤ n := by omega
    exact ⟨_, _, model_last 𝔷 ν dp hS (by omega) h, rfl, fun k _ f _ _ a => a ho (h.trans n.le_succ)⟩
  · obtain ⟨N, P, m, y, V⟩ := model_ord (C := C) (b := C.c + b) 𝔷 ν dp hS (by omega)
    exact ⟨N, P, m, congrArg (·.δ) y, fun k _ f _ a _ => by have := a _ (BlockStep₂.up P.B) V; obtain ⟨z⟩ := P; obtain rfl : z = _ := y; exact this⟩

end BranchLemmas

theorem ZetaOperatorFamily.exists_step (dp : S.IsDeep) (hS : S.Large) (e : C.k' = 0) {o : Bool} (ho : bif o then C.first = true else b + 2 * D.b ≤ C.k) :
    ∃ (N : ℕ) (P : BlockStep₂.Step (𝔷.ctx dp hS) (𝔷.rings ν) n N), P.y.δ = ν.orientedCharacters C ∧ ∀ (O : Type) [CommRing O] [IsDomain O] (f : OO ν.Λ →+* O),
      let i : Fin (n + 1) := bif C.first then .last n else 0
      let z := ν.y.st.map (f.comp (Sh.lim _))
      (p : O) = 0 → z.disc ≠ 0 → (∀ a ∈ S.U, z.δ i a = 1) → (∀ a ∈ S.U, ∏ j, z.δ j a = 1) →
      (∀ M (B : Sh.Blk (n + 1) M _), B.V = ∅ → BlockStep₂.Apart 𝔱.𝔫 (z.map (algebraMap O (FractionRing O))) B i) →
      (b + 2 * D.b ≤ C.k → ∀ h : C.c + b + D.N ≤ n + 1, BlockStep₂.Apart 𝔱.𝔫 (z.map (algebraMap O (FractionRing O))) (block 𝔱 h) i) →
      P.Clear f ∧ ∀ M, (𝔷.zetaAlphabet true S).Occurs o (C.c + b) M → (∀ s x, ¬ ν.OnFace (C.c + b) (𝔷.zetaAlphabet true S) C (.of o) s M x) →
        ∀ (𝔅 : Type) [Ring 𝔅] [Algebra O 𝔅] (v : (𝔷.zetaAlphabet true S).L → 𝔅) (𝒮 : Submonoid 𝔅), kerOf (M.g.comp (𝔱.fr n S).ι) M.ρ ≤ kerOf (f.comp ν.oo) v →
          0 ∉ 𝒮 → (∀ c ≠ 0, algebraMap O 𝔅 c ∈ 𝒮) → ∃ (x : OO ν.Λ →+* M.k) (w : BlockStep₂.Name S → 𝔅), x.comp ν.oo = M.g.comp (𝔱.fr n S).ι ∧
            RingHom.ker x ≤ RingHom.ker f ∧ 𝔷.IsKatz (!C.first) v w ∧ ∀ s ∈ 𝒮, s ∉ Submodule.span O (BlockStep₂.evalWords f w '' P.dropping x) := by
  obtain ⟨N, P, model, δ, ap⟩ := BranchLemmas.exists_model 𝔷 ν dp hS e ho
  refine ⟨N, P, δ, fun O _ _ f ch disc glob det a a' => ?_⟩
  rw [BranchLemmas.map_disc, ← BranchLemmas.disc_iff ν δ] at disc
  refine ⟨⟨ch, (BranchLemmas.map_disc ..).trans_ne disc, fun u h => ?_, ap (FractionRing O) _ (fun u h => ?_) a a'⟩, fun M occ no 𝔅 _ _ v 𝒮 le z sc => ?_⟩
  · have := glob u h
    change Units.map _ (P.y.δ _ u) = 1
    rw [δ, NumberedSplittingAlgebra.orientedCharacters, Fin.rev_last]
    revert this; cases C.first
    exacts [inv_eq_one.2, id]
  · have := congrArg ((algebraMap O (FractionRing O)).toMonoidHom.comp (Units.coeHom O)) (det u h)
    rwa [_root_.map_prod, map_one] at this
  have H := BlockStep₂.FiniteCoverBranch.bridge P (ν.ok dp).2.1 (ν.ok dp).2.2 (M.on (M.g.comp (𝔱.fr n S).ι) M.ρ) occ.simple (fun a => M.full S (.inr a)) (fun l => BranchLemmas.tau ν C.first ((𝔷.zetaAlphabet true S).ops n l))
    (fun x ov d => (model _ M occ x ov ((BranchLemmas.disc_iff ν δ (x.comp (Sh.lim _))).1 d)).imp_right fun h s le k => (h s le k).elim fun s => no s x)
    (fun T m U g => ⟨_, BranchLemmas.ok_none_of_isDeepModulus 𝔷 dp hS m (!C.first) U g⟩)
    (fun x T m U g l c => (congrArg (P.op x ⊥) (BranchLemmas.tau_op 𝔷 ν C.first none ⟨T, U, g, 0⟩)).trans
      (BranchLemmas.op_mass 𝔷 ν dp hS P x m.le c (𝔷.op₀_katz dp hS m.1 U g n) (BlockStep₂.Dv.letter_int l).1)) (f := f) disc le z sc
  obtain ⟨x, w, ov, under, add, mass, H⟩ := H
  exact ⟨x, w, ov, under, ⟨add, fun T m U g => ⟨_, mass T m U g⟩⟩, H⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃
