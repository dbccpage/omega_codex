import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.RationalEmbedding
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnfolding
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding Matrix

theorem exists_orbit_representative (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) :
    ∃ R : Set (RamanujanSelberg.G k N), R ⊆ RationalGeneralLinear k N ∧
      (∀ γ ∈ RationalGeneralLinear k N, ∃! ρ, ρ ∈ R ∧ ∃ h ∈ (RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) ⊔ RationalScalarSubgroup N, γ = h * ρ) ∧
      ∃ e : g.RationalSymmetricSpaceModCenter N ≃ R, ∀ s, ∃ z : kˣ, z.val * IsCMField.complexConj k z.val = 1 ∧
        s.out.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * g.act 1 (e s).1 := by
  set H := (RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) ⊔ RationalScalarSubgroup N with hH
  let st : Setoid (RationalGeneralLinear k N) := QuotientGroup.rightRel (H.subgroupOf (RationalGeneralLinear k N))
  let R : Set (RamanujanSelberg.G k N) := Set.range (fun q : Quotient st => (q.out : RationalGeneralLinear k N).1)
  have hRGQ : R ⊆ RationalGeneralLinear k N := by rintro _ ⟨q, rfl⟩; exact q.out.2
  have hq : ∀ x y : RationalGeneralLinear k N, (Quotient.mk st x = Quotient.mk st y) ↔ y.1 * x.1⁻¹ ∈ H := by
    intro x y
    rw [Quotient.eq]
    show (QuotientGroup.rightRel (H.subgroupOf (RationalGeneralLinear k N))) x y ↔ _
    rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf]
    simp
  have hdec : ∀ γ ∈ RationalGeneralLinear k N, ∃! ρ, ρ ∈ R ∧ ∃ h ∈ H, γ = h * ρ := by
    intro γ hγ
    let x : RationalGeneralLinear k N := ⟨γ, hγ⟩
    have h1 := (hq _ _).1 (Quotient.out_eq (Quotient.mk st x))
    refine ⟨(Quotient.mk st x).out.1, ⟨⟨_, rfl⟩, γ * (Quotient.mk st x).out.1⁻¹, h1, by group⟩, ?_⟩
    rintro ρ' ⟨⟨q', rfl⟩, h', hh', hγ'⟩
    have h2 : Quotient.mk st q'.out = Quotient.mk st x := by
      refine (hq _ _).2 ?_
      show γ * (q'.out : RationalGeneralLinear k N).1⁻¹ ∈ H
      rw [hγ', mul_inv_cancel_right]; exact hh'
    rw [Quotient.out_eq] at h2
    subst h2; rfl
  have hd : ∀ z : kˣ, RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) = ιG k N (dk k N z) :=
    fun z => (rationalEmbedding_scalarGL z).symm
  let Fv : R → {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1} := fun ρ => ⟨⟨g.act 1 ρ.1, by
      obtain ⟨γ, hγ⟩ := mem_rationalPoints_iff.1 (hRGQ ρ.2); rw [← hγ, act_ι]; exact ⟨_, rfl⟩⟩, by
      show g.InAdelicSymmetricSpace (g.act 1 ρ.1)
      obtain ⟨γ, hγ⟩ := mem_rationalPoints_iff.1 (hRGQ ρ.2); rw [← hγ, act_ι, inS_rationalEmbedding_iff_mul_conjGL_eq_one]; exact Ak_mul_sgG_eq_one γ⟩
  let rQ : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1} → {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1} → Prop := fun s s' =>
    ∃ z : kˣ, s'.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s.1.1
  have hequiv : Equivalence rQ := by
    refine ⟨fun s => ⟨1, by rw [hd, map_one, map_one, one_mul]⟩, ?_, ?_⟩
    · rintro s s' ⟨z, hz⟩
      exact ⟨z⁻¹, by rw [hz, hd, hd, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, one_mul]⟩
    · rintro s s' s'' ⟨z, hz⟩ ⟨z', hz'⟩
      exact ⟨z' * z, by rw [hz', hz, hd, hd, hd, ← mul_assoc, ← map_mul, ← map_mul]⟩
  let F : R → g.RationalSymmetricSpaceModCenter N := fun ρ => Quot.mk rQ (Fv ρ)
  have hinj : Function.Injective F := by
    intro ρ ρ' h
    obtain ⟨z, hz⟩ := (hequiv.eqvGen_iff).1 (Quot.eqvGen_exact h)
    obtain ⟨γ, hγ⟩ := mem_rationalPoints_iff.1 (hRGQ ρ.2)
    obtain ⟨γ', hγ'⟩ := mem_rationalPoints_iff.1 (hRGQ ρ'.2)
    have hz' : g.act 1 ρ'.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * g.act 1 ρ.1 := hz
    rw [← hγ, ← hγ', act_ι, act_ι, hd, ← map_mul] at hz'
    obtain ⟨a, w, ha, hγγ⟩ := inj_core γ γ' z (ιG_inj hz')
    obtain ⟨ρ₀, -, huniq⟩ := hdec ρ'.1 (hRGQ ρ'.2)
    have e1 := huniq ρ'.1 ⟨ρ'.2, 1, H.one_mem, (one_mul _).symm⟩
    have e2 := huniq ρ.1 ⟨ρ.2, ιG k N (a * dk k N w), rationalEmbedding_mul_scalarGL_mem_sup_centre g a ha w, by rw [← hγ, ← hγ', ← map_mul, hγγ]⟩
    exact Subtype.ext (e2.trans e1.symm)
  have hsurj : Function.Surjective F := by
    intro s
    induction s using Quot.ind with
    | mk x =>
      obtain ⟨⟨x, hxGQ⟩, hxS⟩ := x
      obtain ⟨t, rfl⟩ := mem_rationalPoints_iff.1 hxGQ
      have htt : t * sgG k N t = 1 := (inS_rationalEmbedding_iff_mul_conjGL_eq_one g t).1 hxS
      obtain ⟨γ, hγt⟩ := h90 t htt
      obtain ⟨ρ, ⟨hρR, h, hh, hdecomp⟩, -⟩ := hdec (ιG k N γ) ⟨γ, rfl⟩
      obtain ⟨a, w, ha, rfl⟩ := exists_fixed_mul_scalarGL_of_mem_sup_centre g h hh
      obtain ⟨γ₀, rfl⟩ := mem_rationalPoints_iff.1 (hRGQ hρR)
      have hγ : γ = a * dk k N w * γ₀ := ιG_inj (by rw [hdecomp, ← map_mul])
      have hA := Ak_fixed_mul_dk_mul a γ₀ w ha
      rw [← hγ] at hA
      refine ⟨⟨ιG k N γ₀, hρR⟩, Quot.sound ⟨w⁻¹ * Units.map (sg k).toMonoidHom w, ?_⟩⟩
      show ιG k N t = RamanujanSelberg.blockScalarDiagonal N _ * g.act 1 (ιG k N γ₀)
      rw [act_ι, hd, ← map_mul, ← hA, hγt]; rfl
  let e : g.RationalSymmetricSpaceModCenter N ≃ R := (Equiv.ofBijective F ⟨hinj, hsurj⟩).symm
  refine ⟨R, hRGQ, hdec, e, fun s => ?_⟩
  have h1 : F (e s) = s := Equiv.ofBijective_apply_symm_apply F _ s
  have h2 : F (e s) = Quot.mk rQ s.out := h1.trans (Quot.out_eq s).symm
  obtain ⟨z, hz⟩ := (hequiv.eqvGen_iff).1 (Quot.eqvGen_exact h2)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : Subsingleton (RamanujanSelberg.G k 0) := ⟨fun a b => Units.ext (Matrix.ext fun i => Fin.elim0 i)⟩
    exact ⟨1, by simp, Subsingleton.elim _ _⟩
  refine ⟨z, ?_, hz⟩
  obtain ⟨t, ht⟩ := mem_rationalPoints_iff.1 s.out.1.2
  obtain ⟨γ, hγ⟩ := mem_rationalPoints_iff.1 (hRGQ (e s).2)
  have hz' : s.out.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * g.act 1 (e s).1 := hz
  rw [← ht, ← hγ, act_ι, hd, ← map_mul] at hz'
  have htt : t * sgG k N t = 1 := (inS_rationalEmbedding_iff_mul_conjGL_eq_one g t).1 (by rw [ht]; exact s.out.2)
  exact norm_one_of t (InvMulTwistCocycle γ) z (ιG_inj hz') htt (Ak_mul_sgG_eq_one γ) hN
end ArtinGaloisProofs.MeanTestUnfolding
