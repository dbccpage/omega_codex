import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.NearUniformAgreement

open Fintype Finset
open scoped NNReal
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone Classical Nm

theorem Det.fst {Ω H : Type} [Nonempty H] {m : ℕ} {Y Y' : Setoid Ω} (h : Det m Y Y') :
    Det m (Setoid.comap (Prod.fst : Ω × H → Ω) Y) (Setoid.comap Prod.fst Y') := fun ω => by
  obtain ⟨s, hs, hx⟩ := h ω.1
  refine ⟨s.image fun x => (x, ω.2), card_image_le.trans hs, fun ω' e => ?_⟩
  obtain ⟨x, a, b⟩ := hx ω'.1 e
  exact ⟨_, mem_image_of_mem _ a, b⟩

theorem nameLaws {Ω : Type} [Fintype Ω] {w : ℕ} (ν : UniformizingLabelling Ω w) {F : Type} [Field F] (A : LeveledPartitionPartyModel F) : NameLaws ν A := by
  have plus : ∀ Y, (ν.par Y).Plus := fun Y => ⟨ν.I, LeveledPartitionParty.isOn_F (partitionVariable_on ν.e _)⟩
  have : Nonempty (Fin w.factorial) := ⟨(ν.e 0).2⟩
  refine ⟨plus, fun g Y => ?_, A.F_zero, fun Y a => ?_, fun Y Y' h => ?_, fun m Y Y' h h' => ?_, fun {ι} _ {Γ} _ _ Y ε hw hY => ?_⟩
  · rw [A.mv_F _ (plus Y), UniformizingLabelling.par, LeveledPartitionParty.move_F, UniformizingLabelling.par]
    congr 2
    have key : ∀ ω, (ν.e (rs ν.I ((ν.π g).1.symm ω))).1 = g.symm (ν.e (rs ν.I ω)).1 := fun ω => by
      have := congrArg Prod.fst (ν.hπ g ((ν.π g).1.symm ω))
      rw [Equiv.apply_symm_apply] at this
      rw [Equiv.eq_symm_apply, this]; rfl
    refine Setoid.ext fun ω ω' => ?_
    change Y (ν.e (rs ν.I ((ν.π g).1.symm ω))).1 (ν.e (rs ν.I ((ν.π g).1.symm ω'))).1 ↔ _
    rw [key, key]
    rfl
  · rw [A.length_step_of_plus (plus Y), (A.mean_F (plus Y)).2, normalTail]
  · have le : vr ν.e (Setoid.comap Prod.fst Y) ≤ vr ν.e (Setoid.comap Prod.fst Y') := fun _ _ x => h x
    unfold UniformizingLabelling.par
    rw [nrmF A (partitionVariable_on ν.e _), A.inner_eq_entropyInner_of_oneChain (LeveledPartitionParty.oneChain_F (partitionVariable_on ν.e _) le).1, (LeveledPartitionParty.oneChain_F (partitionVariable_on ν.e _) le).2]
  · refine (A.dist_F_le (partitionVariable_on ν.e _) (partitionVariable_on ν.e _)).trans ?_
    have i : ∀ Y Y', vr ν.e Y ⊓ vr ν.e Y' = vr ν.e (Y ⊓ Y') := fun _ _ => rfl
    have h₁ := (h.fst (H := Fin w.factorial)).H_le
    have h₂ := (h'.fst (H := Fin w.factorial)).H_le
    rw [inf_comm] at h₂
    rw [i, entropy_partitionVariable, entropy_partitionVariable, entropy_partitionVariable, two_mul]
    exact add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
  · obtain ⟨f, hf, hp⟩ := couple' ν hw hY
    obtain ⟨Ψ, a, b, c, d⟩ := flatV ν.e A (fun i ω => f ω i) hf
    refine ⟨Ψ, a, b, c, fun i => ⟨_, ⟨_, LeveledPartitionParty.isOn_F (partitionVariable_on ν.e _)⟩, Eq.trans (congrArg Ψ ?_) (d {i})⟩, fun J => ?_⟩
    · ext j; simp [Pi.single_apply, Set.indicator_apply]
    · have e0 : 0 ≤ ε := (FiniteEntropy₂.prob_nonneg₅ _).trans hp
      rw [d, dist_comm]
      refine (dist_near A ν.e (f := fun ω (i : J) => Y i ω.1) (f' := fun ω (i : J) => f ω i)
        ((probability_mono_of_imp fun ω h e => h (funext fun i => congrFun e i.1)).trans hp)).trans ?_
      have : card (∀ i : J, Γ i) ≤ card (∀ i, Γ i) := card_le_of_surjective (fun x i => x i) fun y =>
        ⟨fun i => if h : i ∈ J then y ⟨i, h⟩ else Classical.arbitrary _, funext fun i => dif_pos i.2⟩
      have p0 : (0 : ℝ) < card (∀ i : J, Γ i) := by exact_mod_cast Fintype.card_pos
      gcongr

theorem uniform_variable_laws : MonomialMatrixLimitStatement := by
  refine ⟨fun Ω _ _ w => ?_, fun Ω _ w ν F _ W => nameLaws ν W, fun C ε hε => ?_⟩
  · have : Nonempty (Fin w.factorial) := ⟨⟨0, w.factorial_pos⟩⟩
    obtain ⟨I, -, ⟨e⟩⟩ := exists_finset_word_equiv (Ω × Fin w.factorial) 0
    obtain ⟨π, hπ⟩ := exists_hom e
    exact ⟨⟨I, e, π.comp (MonoidHom.mk' (fun g => Equiv.prodCongr g (Equiv.refl _)) fun _ _ => rfl), fun g ω => hπ _ ω⟩⟩
  · obtain ⟨a, ha⟩ := dist_truncation_le_of_partition C hε
    exact ⟨a, fun F _ W x c hx h => ha F W _ ⟨c, x, hx, rfl⟩ h⟩

end HeightLimitLattices
