import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ClassMap
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix
noncomputable section
namespace ArtinGaloisProofs.DeRhamCochainLeftInverse
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

theorem beta_pos {B : Base} (D : Datum B) : 1 ≤ D.β := by
  unfold Datum.β
  have h1 : 0 < Fintype.card (InfinitePlace D.K) := Fintype.card_pos
  have h7 : 7 ≤ D.N := B.h7
  have h2 : 1 ≤ D.N * (D.N - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : 6 ≤ D.N - 1 := by omega
    nlinarith
  nlinarith

theorem adjoint_zV_eq_self {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ) :
    ad D κ (zV D j) = zV D j := by
  funext ι
  simp only [ad, zV]
  split_ifs <;> simp

theorem coch_succ_le_coch1_of_eq_bot {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (U : Subgroup (FiniteAdelicGL₁₁ D)) (φ : RamanujanSelberg.G D.K D.N → ℂ) (m : ℕ)
    (h0 : Coch D j ρi U φ m = ⊥) : Coch D j ρi U φ (m + 1) ≤ HorizontalCochains D j ρi U φ (m + 1) := by
  intro ω hω
  have hc : ∀ Y : Fin m → ComplexLieAlgebraCoordinates D, ω (Matrix.vecCons (zV D j) Y) = 0 := by
    intro Y
    have hmem : ω.curryLeft (zV D j) ∈ Coch D j ρi U φ m := by
      refine ⟨fun X hX => ?_, fun X ℓ => ?_, fun X u hu h x hh => ?_, fun κ hk h hh X x => ?_⟩
      · obtain ⟨k, hk⟩ := hX
        rw [AlternatingMap.curryLeft_apply_apply]
        exact hω.1 _ ⟨k.succ, by simpa using hk⟩
      · rw [AlternatingMap.curryLeft_apply_apply]; exact hω.2.1 _ ℓ
      · rw [AlternatingMap.curryLeft_apply_apply]; exact hω.2.2.1 _ u hu h x hh
      · rw [AlternatingMap.curryLeft_apply_apply, AlternatingMap.curryLeft_apply_apply,
          ← hω.2.2.2 κ hk h hh _ x]
        have e : (Matrix.vecCons (zV D j) fun m => ad D κ (X m)) =
            (fun m_1 => ad D κ (Matrix.vecCons (zV D j) X m_1)) := by
          funext k
          refine Fin.cases ?_ (fun k' => ?_) k
          · simp [adjoint_zV_eq_self]
          · simp
        rw [e]
    rw [h0] at hmem
    have := (Submodule.mem_bot ℂ).1 hmem
    have h2 := congrArg (fun F => F Y) this
    simpa [AlternatingMap.curryLeft_apply_apply] using h2
  refine Submodule.mem_inf.2 ⟨hω, fun X k c hX => ?_⟩
  have hp := ω.map_perm X (Equiv.swap 0 k)
  have hcons : X ∘ (Equiv.swap 0 k) = Matrix.vecCons (c • zV D j) (Fin.tail (X ∘ (Equiv.swap 0 k))) := by
    rw [← hX]
    exact (Fin.cons_self_tail _).symm.trans (by simp; rfl)
  have hz : ω (X ∘ (Equiv.swap 0 k)) = 0 := by
    rw [hcons, ← AlternatingMap.curryLeft_apply_apply, map_smul, AlternatingMap.smul_apply,
      AlternatingMap.curryLeft_apply_apply, hc, smul_zero]
  rw [hz] at hp
  have := congrArg (fun y => Equiv.Perm.sign (Equiv.swap 0 k) • y) hp
  simp only [smul_smul, Int.units_mul_self, one_smul, smul_zero] at this
  exact this.symm

end ArtinGaloisProofs.DeRhamCochainLeftInverse
