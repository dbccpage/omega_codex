import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial
attribute [local simp] WidePullback.lift_π WidePullback.lift_base WidePullback.lift_π_assoc WidePullback.lift_base_assoc
noncomputable section
namespace EtaleCohomologyTheory
section
variable {C : Type*} [Category* C] [HasFiniteLimits C] {V U : C} (a : V ⟶ U)

def wpDrop (m : ℕ) : widePullback U (fun _ : Fin (m + 1) => V) (fun _ => a) ⟶
    widePullback U (fun _ : Fin m => V) (fun _ => a) :=
  WidePullback.lift (WidePullback.base _) (fun j => WidePullback.π _ j.castSucc) (by simp)

@[reassoc (attr := simp)] lemma wpDrop_π (m : ℕ) (j : Fin m) :
    wpDrop a m ≫ WidePullback.π _ j = WidePullback.π (fun _ : Fin (m + 1) => a) j.castSucc := by
  simp [wpDrop]

@[reassoc (attr := simp)] lemma wpDrop_base (m : ℕ) :
    wpDrop a m ≫ WidePullback.base _ = WidePullback.base (fun _ : Fin (m + 1) => a) := by
  simp [wpDrop]

theorem wp_isPullback (m : ℕ) : IsPullback (wpDrop a m) (WidePullback.π (fun _ : Fin (m + 1) => a) (Fin.last m))
    (WidePullback.base (fun _ : Fin m => a)) a := by
  have w : wpDrop a m ≫ WidePullback.base _ = WidePullback.π (fun _ : Fin (m + 1) => a) (Fin.last m) ≫ a := by
    simp
  let lift : ∀ s : PullbackCone (WidePullback.base (fun _ : Fin m => a)) a,
      s.pt ⟶ widePullback U (fun _ : Fin (m + 1) => V) (fun _ => a) := fun s =>
    WidePullback.lift (s.fst ≫ WidePullback.base _)
      (fun j => Fin.lastCases (motive := fun _ => s.pt ⟶ V) s.snd (fun k => s.fst ≫ WidePullback.π _ k) j) (by
        intro j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simp [s.condition]
        · simp)
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w lift (fun s => ?_) (fun s => ?_) (fun s m h1 h2 => ?_))
  · apply WidePullback.hom_ext
    · intro j; simp [lift]
    · simp [lift]
  · simp [lift]
  · apply WidePullback.hom_ext
    · intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [lift, h2]
      · rw [← wpDrop_π, ← Category.assoc, h1]; simp [lift]
    · rw [← wpDrop_base, ← Category.assoc, h1]; simp [lift]

instance wp_base_zero : IsIso (WidePullback.base (fun _ : Fin 0 => a)) :=
  ⟨⟨WidePullback.lift (𝟙 U) (fun j => j.elim0) (fun j => j.elim0),
    WidePullback.hom_ext _ _ _ (fun j => Fin.elim0 j) (by simp), by simp⟩⟩
end

variable {X : SmallScheme₂}

theorem widePullback_base_quasiCompact_isSeparated {V U : X.Etale} (a : V ⟶ U) [IsQuasiCompactSeparated V.left] [IsQuasiCompactSeparated U.left] (m : ℕ) :
    QuasiCompact (WidePullback.base (fun _ : Fin m => a)).left ∧
      IsSeparated (WidePullback.base (fun _ : Fin m => a)).left := by
  induction m with
  | zero =>
    have : IsIso (WidePullback.base (fun _ : Fin 0 => a)).left :=
      inferInstanceAs (IsIso ((Scheme.Etale.forget X ⋙ Over.forget X).map (WidePullback.base (fun _ : Fin 0 => a))))
    exact ⟨inferInstance, inferInstance⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    have hp := (wp_isPullback a m).map (Scheme.Etale.forget X ⋙ Over.forget X)
    have qa : QuasiCompact a.left := inferInstance
    have sa : IsSeparated a.left := by
      have : IsSeparated (a.left ≫ terminal.from U.left) := by rw [terminal.comp_from]; infer_instance
      exact IsSeparated.of_comp a.left (terminal.from U.left)
    have q1 : QuasiCompact (wpDrop a m).left := MorphismProperty.of_isPullback hp.flip qa
    have s1 : IsSeparated (wpDrop a m).left := MorphismProperty.of_isPullback hp.flip sa
    rw [← wpDrop_base]
    exact ⟨inferInstanceAs (QuasiCompact ((wpDrop a m).left ≫ _)),
      inferInstanceAs (IsSeparated ((wpDrop a m).left ≫ _))⟩

theorem cechNerve_isQuasiCompactSeparated {V U : X.Etale} (a : V ⟶ U) [IsQuasiCompactSeparated V.left] [IsQuasiCompactSeparated U.left] (n : ℕ) :
    IsQuasiCompactSeparated ((Arrow.mk a).cechNerve.obj (op ⦋n⦌)).left := by
  obtain ⟨h1, h2⟩ := widePullback_base_quasiCompact_isSeparated a (n + 1)
  have : CompactSpace (widePullback U (fun _ : Fin (n + 1) => V) (fun _ => a)).left :=
    QuasiCompact.compactSpace_of_compactSpace (WidePullback.base (fun _ : Fin (n + 1) => a)).left
  refine ⟨this, ⟨?_⟩⟩
  have e : terminal.from (widePullback U (fun _ : Fin (n + 1) => V) (fun _ => a)).left =
    (WidePullback.base (fun _ : Fin (n + 1) => a)).left ≫ terminal.from U.left := (terminal.comp_from _).symm
  show IsSeparated (terminal.from (widePullback U (fun _ : Fin (n + 1) => V) (fun _ => a)).left)
  rw [e]; infer_instance

end EtaleCohomologyTheory
