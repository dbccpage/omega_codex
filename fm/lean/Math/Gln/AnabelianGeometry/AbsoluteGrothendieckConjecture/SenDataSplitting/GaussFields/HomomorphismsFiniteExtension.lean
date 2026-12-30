import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.EtaUnique
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.Generators

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFieldEmbeddings

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g)

theorem fixes_genOver_of_fixes_generator {L : Subfield G.CC} {x : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x F)
    (σ : G.De) (h0 : σ.1 x = x) : ∀ a ∈ L, σ.1 a = a := by
  intro a ha
  have hle : L ≤ (σ.1 : G.CC →+* G.CC).eqLocusField (RingHom.id G.CC) := by
    rw [hL.2.2.2.2, Subfield.closure_le]
    rintro b (hb | hb)
    · exact σ.2.2 b hb
    · rw [Set.mem_singleton_iff.1 hb]; exact h0
  exact hle ha

theorem isAlgebraicOverSubfield_FF_of_genOver {L : Subfield G.CC} {x : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x F) :
    isAlgebraicOverSubfield G.FF x :=
  ⟨F, hL.1.ne_zero, fun n => (hL.2.1 n).1, hL.2.2.1⟩

theorem gHom_of_hom_finiteExtension {L : Subfield G.CC} {x : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x F) {h : ℕ} (P : G.De → Fin h → ℤ_[p]) (j : isometricAutFixing L → G.De)
    (hj : ∀ σ, (j σ).1 = σ.1) (hP : ∀ i, GaussFieldAbelConverse.Hom L fun σ => P (j σ) i) : G.IsContinuousHomOnOpenSubgroup P := by
  classical
  have hres : ∀ σ : G.De, σ.1 x = x → ∃ σ' : isometricAutFixing L, j σ' = σ := fun σ h0 =>
    ⟨⟨σ.1, σ.2.1, fixes_genOver_of_fixes_generator G hL σ h0⟩, Subtype.ext (hj _)⟩
  have hadd : ∀ σ τ : isometricAutFixing L, P (j (σ * τ)) = P (j σ) + P (j τ) := fun σ τ => funext fun i => by
    have := (hP i).1 σ τ
    simpa using this
  have hj1 : ∀ i, P (j 1) i = 0 := fun i => by
    have := (hP i).1 1 1
    simp only [mul_one] at this
    simpa using (congrArg (· - P (j 1) i) this).symm
  have hxT : finsetAlgebraicOver G.FF {x} := fun s hs => by
    rw [Finset.mem_singleton.1 hs]; exact isAlgebraicOverSubfield_FF_of_genOver G hL
  refine ⟨{x}, hxT, fun σ τ hσ hτ => ?_, fun k => ?_⟩
  · obtain ⟨σ', rfl⟩ := hres σ (hσ x (Finset.mem_singleton_self x))
    obtain ⟨τ', rfl⟩ := hres τ (hτ x (Finset.mem_singleton_self x))
    rw [← hadd]
    congr 1
    exact Subtype.ext (by rw [hj, Subgroup.coe_mul, hj, hj]; rfl)
  · choose T hT hTf using fun i => (hP i).2 k
    refine ⟨insert x (Finset.univ.biUnion T), fun s hs => ?_, fun σ hσ i => ?_⟩
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · exact isAlgebraicOverSubfield_FF_of_genOver G hL
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hs
        exact GaussFieldAbelConverse.KummerKrasner.isAlgebraicOverSubfield_FF0_of_FF (G.ext hL) (hT i s hi)
    obtain ⟨σ', rfl⟩ := hres σ (hσ x (Finset.mem_insert_self x _))
    have e : PadicInt.toZModPow k (P (j σ') i) = PadicInt.toZModPow k (P (j 1) i) :=
      hTf i σ' 1 fun s hs => by
        have := hσ s (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hs⟩))
        rw [hj] at this
        exact this
    rw [hj1, map_zero] at e
    exact (toZModPow_eq_zero_iff_pow_dvd k _).1 e

end AbsoluteGrothendieck.W71.GaussFieldEmbeddings
