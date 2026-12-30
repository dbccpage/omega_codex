import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.EvenSurjective

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.EvenDegree
open ArtinGalois.Data DworkFamily.St

theorem gmem {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff k g

theorem mem_gal_sup_iff_and {k k' : Fld} {g : AbsGaloisRat} : g ∈ Gal (k ⊔ k') ↔ g ∈ Gal k ∧ g ∈ Gal k' := by
  simp [Gal, IntermediateField.fixingSubgroup_sup]

theorem mem_gal_of_le_of_mem_gal {k k' : Fld} (h : k ≤ k') {g : AbsGaloisRat} (hg : g ∈ Gal k') : g ∈ Gal k :=
  gmem.mpr fun x hx => gmem.mp hg x (h hx)

theorem res_spec {l : ℕ} [Fact l.Prime] (j : Qb →+* Ql l) (γ : Γ l) (x : Qb) : j (res j γ x) = γ (j x) :=
  letI := j.toAlgebra
  AlgEquiv.restrictNormal_commutes (γ.restrictScalars ℚ) Qb x

theorem comap_open {l : ℕ} [Fact l.Prime] (j : Qb →+* Ql l) {F : Fld} [FiniteDimensional ℚ F] :
    IsOpen (((Gal F).comap (res j) : Subgroup (Γ l)) : Set (Γ l)) := by
  let b := Module.finBasis ℚ F
  let S : Set (Ql l) := Set.range fun i => j (b i : Qb)
  have : Finite S := Set.finite_range _
  let E : IntermediateField ℚ_[l] (Ql l) := IntermediateField.adjoin ℚ_[l] S
  have : FiniteDimensional ℚ_[l] E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine Subgroup.isOpen_mono (H₁ := E.fixingSubgroup) ?_ (IntermediateField.fixingSubgroup_isOpen E)
  intro γ hγ
  rw [Subgroup.mem_comap, gmem]
  have hb : ∀ i, res j γ (b i : Qb) = b i := by
    intro i
    apply j.injective
    rw [res_spec]
    exact (IntermediateField.mem_fixingSubgroup_iff E γ).mp hγ _
      (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  intro x hx
  have e := b.sum_repr ⟨x, hx⟩
  have e' : x = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : Qb) := by
    have := congrArg (fun y : F => (y : Qb)) e
    simp only at this
    refine this.symm.trans ?_
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul]
  rw [e', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_rat_smul, hb i]

theorem tower_props {p : ℕ} {T T' : Finset ℕ} {Fs F0 : Fld} {m : ℕ} {t : ℕ → Fld}
    (h : Tower p T T' Fs F0 m t) (hF : FiniteDimensional ℚ F0) :
    ∀ i ≤ m, F0 ≤ t i ∧ FiniteDimensional ℚ (t i) := by
  intro i
  induction i with
  | zero => intro _; rw [h.1]; exact ⟨le_rfl, hF⟩
  | succ n ih =>
    intro hn
    obtain ⟨h1, -⟩ := ih (Nat.le_of_succ_le hn)
    have hs := (h.2 n hn).1
    exact ⟨h1.trans hs.1, hs.2.1⟩

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  {d6 : I6 d5} {d7 : I7 d6}

theorem fix_sup_dihedralField_mono {F F' : Fld} (hle : F ≤ F') {g : AbsGaloisRat} (hg : g ∈ Gal F')
    (h : ∀ x ∈ Kf d7 F ⊔ d6.Mt, g x = x) : ∀ x ∈ Kf d7 F' ⊔ d6.Mt, g x = x := by
  apply gmem.mp
  have h' : g ∈ Gal (Kf d7 F ⊔ d6.Mt) := gmem.mpr h
  simp only [Kf, mem_gal_sup_iff_and] at h' ⊢
  tauto

theorem large_mono (d8 : I8 d7) {F F' : Fld} (hle : F ≤ F') [FiniteDimensional ℚ F']
    (hL : Large d8 F) : Large d8 F' := by
  obtain ⟨h1, h2, h3, h4⟩ := hL
  have gle : Gal (d2.k ⊔ F') ≤ Gal (d2.k ⊔ F) := fun g hg => mem_gal_of_le_of_mem_gal (sup_le_sup_left hle _) hg
  have dle : ∀ P : Ideal Zb, DecompositionGroupAt P ⊓ Gal (d2.k ⊔ F') ≤ DecompositionGroupAt P ⊓ Gal (d2.k ⊔ F) :=
    fun P => inf_le_inf_left _ gle
  refine ⟨fun P hP g hg => ?_, fun P hP g hg => ?_, fun P hP j' hj a => ?_, fun P hP z hz g hg => ?_⟩
  · have hg' := Subgroup.mem_inf.mp hg
    exact fix_sup_dihedralField_mono hle hg'.2 (h1 P hP g (Subgroup.mem_inf.mpr ⟨hg'.1, mem_gal_of_le_of_mem_gal hle hg'.2⟩))
  · have hg' := Subgroup.mem_inf.mp hg
    exact fix_sup_dihedralField_mono hle hg'.2 (h2 P hP g (Subgroup.mem_inf.mpr ⟨hg'.1, mem_gal_of_le_of_mem_gal hle hg'.2⟩))
  · obtain ⟨⟨⟨ho, hm, hc⟩, W, hW⟩, ht⟩ := h3 P hP j' hj a
    have hsub : localGaloisSubgroup j' (d2.k ⊔ F') P ≤ localGaloisSubgroup j' (d2.k ⊔ F) P := Subgroup.comap_mono (dle P)
    refine ⟨⟨⟨?_, fun x hx y hy => hm x (hsub hx) y (hsub hy),
      hc.mono (SetLike.coe_subset_coe.mpr hsub)⟩, W, fun g hg => hW g (hsub hg)⟩,
      fun g hg => ht g (dle P hg)⟩
    refine Subgroup.isOpen_mono (H₁ := localGaloisSubgroup j' (d2.k ⊔ F) P ⊓ (Gal (d2.k ⊔ F')).comap (res j')) ?_
      (ho.inter (comap_open j'))
    intro γ hγ
    obtain ⟨hγ1, hγ2⟩ := Subgroup.mem_inf.mp hγ
    exact Subgroup.mem_comap.mpr (Subgroup.mem_inf.mpr
      ⟨(Subgroup.mem_inf.mp (Subgroup.mem_comap.mp hγ1)).1, Subgroup.mem_comap.mp hγ2⟩)
  · exact h4 P hP z hz g (dle P hg)

end data

end ArtinGaloisProofs.EvenDegree
