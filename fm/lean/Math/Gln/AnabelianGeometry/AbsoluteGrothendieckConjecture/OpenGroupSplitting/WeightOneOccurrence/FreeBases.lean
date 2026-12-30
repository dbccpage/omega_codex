import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Setting

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

variable {p : ℕ} [Fact p.Prime]

theorem free_of_top {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) (R : ℕ)
    (b : Fin R → (⊤ : Subgroup V)) (hb : IsFreeProPBasis p (⊤ : Subgroup V) R b) :
    IsFreeProPBasis p V R fun i => (b i : V) := by
  intro P _ _ hP a
  obtain ⟨f, ⟨hfl, hfb⟩, hfu⟩ := hb P hP a
  have hc : Continuous fun v : V => (⟨v, Subgroup.mem_top v⟩ : (⊤ : Subgroup V)) :=
    continuous_id.subtype_mk _
  refine ⟨f.comp (Subgroup.topEquiv (G := V)).symm.toMonoidHom, ⟨?_, fun i => ?_⟩, ?_⟩
  · exact hfl.comp_continuous hc
  · have : (Subgroup.topEquiv (G := V)).symm (b i : V) = b i := Subtype.ext rfl
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, this, hfb]
  · rintro g ⟨hgl, hgb⟩
    have hgf : g.comp (Subgroup.topEquiv (G := V)).toMonoidHom = f :=
      hfu _ ⟨hgl.comp_continuous continuous_subtype_val, fun i => hgb i⟩
    ext v
    have := congrArg (fun t : (⊤ : Subgroup V) →* P => t ⟨v, Subgroup.mem_top v⟩) hgf
    show g v = f ⟨v, Subgroup.mem_top v⟩
    simpa using this

theorem exists_nontrivial_coset_representatives {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (V W : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∃ (m : ℕ) (q : Fin m → F), (∀ k : Fin m, q k ∈ W ∧ q k ∉ V) ∧
      ∀ y ∈ W, y ∉ V → ∃! k : Fin m, y * (q k)⁻¹ ∈ V := by
  classical
  have hfin : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  set T : Set (F ⧸ V) := {c | ∃ y ∈ W, y ∉ V ∧ ((y⁻¹ : F) : F ⧸ V) = c} with hT
  let e : Fin (Nat.card T) ≃ T := (Finite.equivFin T).symm
  have hq : ∀ k, ∃ y ∈ W, y ∉ V ∧ ((y⁻¹ : F) : F ⧸ V) = (e k : F ⧸ V) := fun k => (e k).2
  choose q hqW hqV hqe using hq
  have key : ∀ y k, y * (q k)⁻¹ ∈ V ↔ ((y⁻¹ : F) : F ⧸ V) = (e k : F ⧸ V) := by
    intro y k
    rw [← hqe k, QuotientGroup.eq, inv_inv]
  refine ⟨Nat.card T, q, fun k => ⟨hqW k, hqV k⟩, fun y hyW hyV => ?_⟩
  obtain ⟨k, hk⟩ := e.surjective ⟨_, y, hyW, hyV, rfl⟩
  refine ⟨k, (key y k).2 (by rw [hk]), fun k' hk' => e.injective (Subtype.ext ?_)⟩
  rw [← (key y k').1 hk', hk]

theorem markedGroup_basicProperties_holds : AbsoluteGrothendieck.SenSplittingMarkedGroup.BasicProperties₂ p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c0 hc V W hVo hVW
  obtain ⟨-, -, hV⟩ := AbsoluteGrothendieck.SenOperatorOnFunctions.Top.senOnFunctions_setting_holds p H0 F ρ g n α β x hM hW c0 hc
  obtain ⟨-, R, b, -, hb, -⟩ := hV V hVo
  obtain ⟨m, q, hq1, hq2⟩ := exists_nontrivial_coset_representatives V W hVo
  exact ⟨R, m, fun i => (b i : V), q, hVW, free_of_top V R b hb, hq1, hq2⟩

end AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence
