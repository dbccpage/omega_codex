import Gln.ArtinConjecture.AllFields.CharacterSpaces.InductionStep
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk.Basic
noncomputable section
namespace ArtinAllFields.Common
open IsLocalRing ArtinSoluble CA Iwasawa Function
variable {p : ℕ} [Fact p.Prime] {A B K G G₀ Γ : Type} [CommRing A] [CommRing B] [IsCNL A] [IsCNL B] [Field K] [CharP K p]
  [PerfectRing K p] [CommGroup G] [CommGroup G₀] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [PComplete p A]

omit [IsCNL B] in
include p in
theorem Smooth.of_iwasawa [IsMulTorsionFree Γ] {g : A →+* B} {π : B →+* Iwasawa A Γ} (su : Surjective π) (e : π.comp g = algebraMap A _) :
    Smooth g (RingHom.ker π) := by
  constructor
  · let f := RingHom.quotientKerEquivOfSurjective su
    convert (RingHom.flat_algebraMap_iff.2 (inferInstance : Module.Flat A (Iwasawa A Γ))).comp
      (.of_bijective (f := f.symm.toRingHom) f.symm.bijective)
    exact RingHom.ext fun a => f.eq_symm_apply.2 (RingHom.congr_fun e a)
  · have : RingHom.ker ((mapCoeff Γ (residue A)).comp π) = RingHom.ker π ⊔ (maximalIdeal A).map g := by
      rw [← RingHom.comap_ker, ker_mapCoeff _ (IsNoetherian.noetherian _), ker_residue, ← e, ← Ideal.map_map,
        Ideal.comap_map_of_surjective' π su, sup_comm]
    rw [← this]
    have : PComplete p (ResidueField A) :=
      .of_isNilpotent ⟨1, by rw [pow_one, ← map_natCast (residue A), residue_eq_zero_iff]; exact PComplete.mem_maximalIdeal p A⟩
    exact .of_ringEquiv (RingHom.quotientKerEquivOfSurjective (f := (mapCoeff Γ (residue A)).comp π)
      ((mapCoeff_surjective residue_surjective).comp su)).symm

theorem exists_split {δ : G →* B} {δ₀ : G₀ →* A} (h : IsPatch p δ) (h₀ : IsPatch p δ₀) (r : G →* G₀) (c : G →* Γ) (i : G₀ →* G) (s : Γ →* G)
    (ri : ∀ a, r (i a) = a) (ci : ∀ a, c (i a) = 1) (rs : ∀ a, r (s a) = 1) (cs : ∀ a, c (s a) = a) (g : A →+* B)
    (hg : ∀ a, g (δ₀ a) = δ (i a)) (res : B →+* K) (su : Surjective (res.comp g)) (h1 : ∀ a, r a = 1 → c a = 1 → res (δ a) = 1) :
    ∃ π : B →+* Iwasawa A Γ, Surjective π ∧ π.comp g = algebraMap A _ ∧
      RingHom.ker π = Ideal.span ((fun a => δ a - 1) '' {a | r a = 1 ∧ c a = 1}) := by
  set V := Ideal.span ((fun a => δ a - 1) '' {a | r a = 1 ∧ c a = 1})
  have : IsCNL (Iwasawa A Γ) := {}
  obtain ⟨χ, hχ⟩ : ∃ χ : Γ →* A, ∀ a, res (g (χ a)) = res (δ (s a)) := by
    obtain ⟨w, ⟨-, hw⟩, -⟩ := Stalk.lift (PEtale.wittVector p K) su (Int.castRingHom A) WittVector.constantCoeff (Subsingleton.elim _ _)
    exact ⟨w.toMonoidHom.comp ((WittVector.teichmuller p).comp (res.toMonoidHom.comp (δ.comp s))), fun a =>
      RingHom.congr_fun hw (WittVector.teichmuller p _)⟩
  have hm : ∀ {R : Type} [CommRing R] [IsLocalRing R] (f : R →+* K) {b : R}, f b = 0 → b ∈ maximalIdeal R := fun f _ h u => (u.map f).ne_zero h
  have hV : ∀ a, δ (i (r a)) * δ (s (c a)) - δ a ∈ V := fun a => by
    convert V.mul_mem_right (δ a) (Ideal.subset_span ⟨i (r a) * s (c a) / a, by simp [ri, ci, rs, cs], rfl⟩) using 1
    simp only [sub_mul, ← δ.map_mul, div_mul_cancel, one_mul]
  have V0 : V ≤ RingHom.ker res := Ideal.span_le.2 (by rintro _ ⟨a, ha, rfl⟩; simp [h1 a ha.1 ha.2])
  let ρ := (res.comp g).comp (aug A Γ).toRingHom
  have := Stalk.complete_ker ρ
  obtain ⟨π, ⟨π1, π2⟩, -⟩ := h.lift ρ (su.comp fun a => ⟨algebraMap A _ a, by simp⟩) ⟨1, by simp⟩
    ((algebraMap A (Iwasawa A Γ)).toMonoidHom.comp (δ₀.comp r * χ.comp c) * (of A).comp c) res fun a => by
      symm; simpa [ρ, hg, hχ, sub_eq_zero] using V0 (hV a)
  replace π1 : ∀ a, π (δ a) = algebraMap A _ (δ₀ (r a) * χ (c a)) * of A (c a) := π1
  replace π2 : ∀ b, ρ (π b) = res b := RingHom.congr_fun π2
  have πg : π.comp g = algebraMap A _ := h₀.ext (RingHom.ker ρ) (Ideal.le_radical (by simp))
    (fun a => by simp [hg, π1, ri, ci]) fun b => by rw [RingHom.sub_mem_ker_iff, RingHom.comp_apply π, π2]; simp [ρ]
  have inv : ∀ a, χ a⁻¹ * χ a = 1 := fun a => by rw [← χ.map_mul, inv_mul_cancel, χ.map_one]
  obtain ⟨σ, σ1, σ2⟩ : ∃ σ : Iwasawa A Γ →+* B, (∀ a, σ (algebraMap A _ a) = g a) ∧ ∀ a, σ (of A a) = g (χ a⁻¹) * δ (s a) :=
    ⟨eval g (maximalIdeal B) (g.toMonoidHom.comp (χ.comp invMonoidHom) * δ.comp s).toHomUnits
      (.of_sub_one_mem (p := p) (hm res (by simp)) fun a => hm res (by
        change res (g (χ a⁻¹) * δ (s a) - 1) = 0
        rw [res.map_sub, res.map_mul, ← hχ, ← res.map_mul, ← g.map_mul, inv]; simp)), eval_algebraMap _ _ _ _, eval_of _ _ _ _⟩
  have πσ : ∀ z, z = π (σ z) := RingHom.congr_fun <| ringHom_ext' (p := p) (F := .id _) (F' := π.comp σ) (RingHom.ker ρ) (by simp)
    (fun a => by simp [ρ]) (fun a => by simpa [σ1] using RingHom.congr_fun πg.symm a) fun a => by
      rw [RingHom.comp_apply, σ2, π.map_mul, π1, ← RingHom.comp_apply π g, πg, rs, cs, δ₀.map_one, one_mul, ← mul_assoc, ← RingHom.map_mul, inv]
      simp
  refine ⟨π, fun z => ⟨_, (πσ z).symm⟩, πg, le_antisymm (fun b (hb : π b = 0) => ?_)
    (Ideal.span_le.2 (by rintro _ ⟨a, ha, rfl⟩; simp [π1, ha.1, ha.2]))⟩
  have := isLocalRing_quot (ne_top_of_le_ne_top (RingHom.ker_ne_top res) V0)
  let res' := Ideal.Quotient.lift V res V0
  have := h.ext (maximalIdeal (B ⧸ V)) (Ideal.le_radical (hm res' (by simp))) (x := (Ideal.Quotient.mk V).comp (σ.comp π))
    (y := Ideal.Quotient.mk V) (fun a => Ideal.Quotient.eq.2 (by
      convert hV a using 2
      have := congrArg g (inv (c a))
      simp only [RingHom.comp_apply, π1, map_mul, σ1, σ2, hg, map_one] at this ⊢
      linear_combination δ (i (r a)) * δ (s (c a)) * this)) fun b => hm res' (by
        change res (σ (π b) - b) = 0
        rw [← π2, π.map_sub, ← πσ, sub_self, ρ.map_zero])
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← this]
  simp [hb]

end ArtinAllFields.Common
