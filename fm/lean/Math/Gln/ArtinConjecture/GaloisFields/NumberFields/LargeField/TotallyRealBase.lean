import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.RootsOfUnity
import Gln.ForMathlib.Compatibility.MemLp

set_option autoImplicit false
open scoped Classical Pointwise NumberField
open DworkFamily.St RegularReciprocity.PadicHodgeComparison IsDedekindDomain NumberField
open ArtinGalois.Data (LieOverSamePlace Over sqrtF TotReal Tower Step I1 I2 I3 I4 I5 I6 I7 I8)
noncomputable section
namespace ArtinGaloisProofs.LargeFieldExistence

theorem fd_le {A B : Fld} [FiniteDimensional ℚ B] (h : A ≤ B) : FiniteDimensional ℚ A :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion_injective h)

theorem places_Z (F0 : Fld) [FiniteDimensional ℚ F0] (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) :
    ∃ Z : Finset (Ideal Zb), (∀ P ∈ Z, P.IsMaximal ∧ ∃ l ∈ S, (l : Zb) ∈ P) ∧
      (∀ P ∈ Z, ∀ P' ∈ Z, LieOverSamePlace F0 P P' → P = P') ∧
      ∀ Q : Ideal Zb, Q.IsMaximal → (∃ l ∈ S, (l : Zb) ∈ Q) → ∃ P ∈ Z, LieOverSamePlace F0 P Q := by
  haveI : NumberField F0 := {}
  obtain ⟨Sv, hSv⟩ := ArtinSoluble.FrobeniusInertiaGalois₂.exists_places F0 S hS
  have hex : ∀ v : HeightOneSpectrum (𝓞 F0), ∃ Q : Ideal Zb, Q.IsMaximal ∧ Q.under (𝓞 F0) = v.asIdeal := by
    intro v
    haveI := v.isMaximal
    obtain ⟨Q, hQ, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) v.asIdeal (by
      intro x hx
      have h0 : ((x : F0) : Qb) = 0 := congrArg (fun y : Zb => (y : Qb)) ((RingHom.mem_ker).1 hx)
      have : x = 0 := by simpa using h0
      rw [this]; exact zero_mem _)
    exact ⟨Q, hQ, e⟩
  choose f hf using hex
  refine ⟨Sv.image f, ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨l, hl, hlv⟩ := (hSv v).1 hv
    refine ⟨(hf v).1, l, hl, ?_⟩
    have : (l : 𝓞 F0) ∈ (f v).under (𝓞 F0) := by rw [(hf v).2]; exact hlv
    rw [Ideal.under, Ideal.mem_comap, map_natCast] at this
    exact this
  · intro P hP P' hP' e
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hP'
    have : v = v' := HeightOneSpectrum.ext (by rw [← (hf v).2, ← (hf v').2]; exact e)
    rw [this]
  · rintro Q hQ ⟨l, hl, hlQ⟩
    haveI := hQ
    have hm : (Q.under (𝓞 F0)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
    let v : HeightOneSpectrum (𝓞 F0) := ⟨Q.under (𝓞 F0), hm.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField F0)⟩
    have hv : v ∈ Sv := (hSv v).2 ⟨l, hl, by
      show (l : 𝓞 F0) ∈ Q.under (𝓞 F0)
      rw [Ideal.under, Ideal.mem_comap, map_natCast]; exact hlQ⟩
    exact ⟨f v, Finset.mem_image_of_mem f hv, (hf v).2⟩

theorem totReal_sup {A B : Fld} (hA : TotReal A) (hB : TotReal B) : TotReal (A ⊔ B) := fun c hc x hx =>
  mem_gal.1 (mem_gal_sup_iff.2 ⟨mem_gal.2 (hA c hc), mem_gal.2 (hB c hc)⟩) x hx

theorem tower_top {p : ℕ} {T T' : Finset ℕ} {Fs F0 : Fld} {m : ℕ} {t : ℕ → Fld} (fd0 : FiniteDimensional ℚ F0)
    (h : Tower p T T' Fs F0 m t) : ∀ i ≤ m, F0 ≤ t i ∧ FiniteDimensional ℚ (t i) := by
  intro i
  induction i with
  | zero => intro _; rw [h.1]; exact ⟨le_rfl, fd0⟩
  | succ i ih =>
    intro hi
    have s := h.2 i (by omega)
    exact ⟨(ih (by omega)).1.trans s.1.1, s.1.2.1⟩

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}

theorem omega_one_of {g : AbsGaloisRat} (h : g (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ)) : d2.ω g = 1 := by
  simp [ArtinGalois.Data.I2.ω, ArtinGalois.Data.quad, h]

theorem sq_l1_mem : ArtinGalois.Data.sq (d2.l1 : ℚ) ∈ d2.k' :=
  (le_sup_right : sqrtF (d2.l1 : ℚ) ≤ d2.k ⊔ sqrtF (d2.l1 : ℚ)) (IntermediateField.mem_adjoin_simple_self ℚ _)

theorem k_le_k' : d2.k ≤ d2.k' := (le_sup_left : d2.k ≤ d2.k ⊔ sqrtF (d2.l1 : ℚ))

theorem c_one (d6 : I6 d5) : d6.c 1 = 0 := by
  have h := d6.cocyc 1 (one_mem _) 1 (one_mem _)
  have w : d2.ω 1 = 1 := omega_one_of rfl
  rw [mul_one, w, Int.cast_one, one_mul] at h
  simpa using h

theorem exists_finiteDimensional_ge_dihedralField (d6 : I6 d5) : ∃ A : Fld, FiniteDimensional ℚ A ∧ d6.Mt ≤ A := by
  obtain ⟨F1, fd1, h1⟩ := d6.cont
  refine ⟨F1 ⊔ d2.kp ⊔ sqrtF (d2.l1 : ℚ), inferInstance, le_of_gal fun g hg => ?_⟩
  obtain ⟨hg1, hg3⟩ := mem_gal_sup_iff.1 hg
  obtain ⟨hg1, hg2⟩ := mem_gal_sup_iff.1 hg1
  refine (d6.hMt g).2 ⟨hg2, ?_, omega_one_of (mem_gal.1 hg3 _ (IntermediateField.mem_adjoin_simple_self ℚ _))⟩
  have := h1 1 (one_mem _) g hg1
  rw [one_mul] at this
  rw [this, c_one]

theorem dihedralField_finiteDimensional (d6 : I6 d5) : FiniteDimensional ℚ d6.Mt := by
  obtain ⟨A, fA, h⟩ := exists_finiteDimensional_ge_dihedralField d6
  exact fd_le h

theorem M_le_dihedralField (d6 : I6 d5) : d6.M ≤ d6.Mt :=
  le_of_gal fun g hg => (d6.hM g).2 ⟨((d6.hMt g).1 hg).1, ((d6.hMt g).1 hg).2.1⟩

theorem inertia_mem_gal_fields {P : Ideal Zb} (hP : P.IsMaximal) {l : ℕ} (hl : l ∈ d5.T) (hlP : (l : Zb) ∈ P) {g : AbsGaloisRat}
    (hg : g ∈ Ine P) (hkp : g ∈ Gal d2.kp) :
    g ∈ Gal d1.L ∧ g ∈ Gal d2.k ∧ g ∈ Gal (cyc p) ∧ g ∈ Gal d6.Mt := by
  have hu : g ∈ Gal (d1.L ⊔ d2.k') := mem_gal.2 fun x hx => d5.unrT l hl P hP hlP g hg 1 x hx
  obtain ⟨hL, hk'⟩ := mem_gal_sup_iff.1 hu
  have lp : l.Prime := d5.prime l (Finset.mem_union_left _ hl)
  have lne : l ≠ p := fun e => d5.pT (e ▸ hl)
  have w : d2.ω g = 1 := omega_one_of (mem_gal.1 hk' _ sq_l1_mem)
  refine ⟨hL, gle k_le_k' hk', mem_gal_cyclotomic_of_mem_inertia₂ (Fact.out : p.Prime) lp lne hP hlP hg, (d6.hMt g).2 ⟨hkp, ?_, w⟩⟩
  obtain ⟨m, hm⟩ := d6.triv l (Or.inl hl) P ⟨hP, hlP⟩
  rw [hm g ⟨ArtinSoluble.FrobeniusInertiaGalois₂.Ine_le_Dec P hg, hkp⟩, w, Int.cast_one, one_mul, sub_self]

end data

section seven
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}

theorem field_le_largerField (d7 : I7 d6) : d2.kp ≤ d7.frakKPlus := d7.st2.1.1.trans le_sup_left

theorem finiteDimensional_kkp₂ (d7 : I7 d6) : FiniteDimensional ℚ d7.frakKPlus := by
  have := d7.st2.1.2.1; have := d7.st3.1.2.1
  show FiniteDimensional ℚ ((d7.s2 ⊔ d7.s3 : Fld)); infer_instance

theorem finiteDimensional_kk₂ (d7 : I7 d6) : FiniteDimensional ℚ d7.kk := by
  have := finiteDimensional_kkp₂ d7
  show FiniteDimensional ℚ ((d2.k ⊔ d7.frakKPlus : Fld)); infer_instance

theorem finiteDimensional_kM (d7 : I7 d6) : FiniteDimensional ℚ d7.frakKCompositumM := by
  have := finiteDimensional_kk₂ d7
  have : FiniteDimensional ℚ d6.M := by have := dihedralField_finiteDimensional d6; exact fd_le (M_le_dihedralField d6)
  show FiniteDimensional ℚ ((d7.kk ⊔ d6.M : Fld)); infer_instance

theorem totReal_F0 (d7 : I7 d6) : TotReal (d7.frakKPlus ⊔ d1.Q') :=
  totReal_sup (totReal_sup d7.st2.1.2.2.2.1 d7.st3.1.2.2.2.1) d1.real

end seven
end ArtinGaloisProofs.LargeFieldExistence
