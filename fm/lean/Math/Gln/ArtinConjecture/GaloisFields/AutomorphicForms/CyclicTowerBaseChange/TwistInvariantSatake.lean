import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.ToralExactness
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8T_tower
open ArtinGalois.Fam
open DworkFamily.St (Fld Gal AbsGaloisRat Qb Zb IsFrob)
open LocalCorrespondence (lf WD)

theorem roots_smul {n : ℕ} (M : LocalCorrespondence.Mat n) {c : ℂ} (hc : c ≠ 0) :
    (c • M).charpoly.roots = M.charpoly.roots.map (· * c) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.charpoly, Matrix.det_isEmpty]
  have e : (c • M).charpoly = M.charpoly.scaleRoots c := by
    refine Polynomial.funext fun z => ?_
    obtain ⟨y, rfl⟩ : ∃ y, z = c * y := ⟨z / c, by field_simp⟩
    rw [scaleRoots_eval_mul, Matrix.eval_charpoly, Matrix.eval_charpoly, Matrix.charpoly_natDegree_eq_dim,
      Matrix.scalar_apply, Matrix.scalar_apply, show Matrix.diagonal (fun _ => c * y) - c • M =
        c • (Matrix.diagonal (fun _ => y) - M) by rw [smul_sub, ← Matrix.diagonal_smul]; rfl, Matrix.det_smul]
  rw [e, Polynomial.roots_scaleRoots _ (isUnit_iff_ne_zero.2 hc)]
  simp only [mul_comm]

variable {A : Fld} [NumberField A]

theorem frob_img {w : RamanujanSelberg.Pl A} {P : Ideal Zb} (hP : Lies P w) {f : AbsGaloisRat} (hf : IsFrob A P f)
    {Φ : (lf w).W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    ∃ (i : Qb →+* (lf w).Kb) (g : Gal A), RegularReciprocity.St.Over w i ∧ RegularReciprocity.St.IsWeilGroupImage i Φ g.1 ∧
      ∀ x : Zb, (g.1 * f) • x - x ∈ P := by
  haveI : IsAlgClosure A Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) (L := A) (A := Qb)⟩
  let ε : ArtinGaloisProofs.AlgebraicClosurePlaces.FieldAlgebraicClosure A ≃ₐ[A] Qb := IsAlgClosure.equiv A _ _
  let E : 𝓞 (ArtinGaloisProofs.AlgebraicClosurePlaces.FieldAlgebraicClosure A) →+* Zb := RingOfIntegers.mapRingHom ε.toRingHom
  haveI := hP.1
  let P' := P.comap E
  have hu : P'.under (𝓞 A) = w.asIdeal := by
    rw [← hP.2]
    refine Ideal.ext fun a => ?_
    show E (algebraMap _ _ a) ∈ P ↔ algebraMap _ Zb a ∈ P
    rw [show E (algebraMap _ _ a) = algebraMap _ Zb a from RingOfIntegers.ext (ε.commutes (a : A))]
  obtain ⟨ι, hι, hix⟩ := ArtinGaloisProofs.AlgebraicClosurePlaces.exists_emb w P' inferInstance hu
  obtain ⟨g0, hg0⟩ := ArtinGaloisProofs.AlgebraicClosurePlaces.exists_res hι Φ.1.1
  let gA : Qb ≃ₐ[A] Qb := ε.symm.trans (g0.trans ε)
  let g : Gal A := ⟨gA.restrictScalars ℚ, fun a => gA.commutes ⟨a.1, a.2⟩⟩
  let fA : Qb ≃ₐ[A] Qb := AlgEquiv.ofRingEquiv (f := f.toRingEquiv) fun a => hf.1 ⟨a.1, a.2⟩
  let σ : ArtinGaloisProofs.AlgebraicClosurePlaces.AbsoluteGaloisGroupOfField A := ε.trans (fA.trans ε.symm)
  refine ⟨ι.comp ε.symm.toRingHom, g, fun a => ?_, fun x => ?_, fun x => ?_⟩
  · show ι (ε.symm (algebraMap A Qb a)) = _
    rw [AlgEquiv.commutes]
    exact hι a
  · show ι (ε.symm (ε (g0 (ε.symm x)))) = _
    rw [AlgEquiv.symm_apply_apply]
    exact hg0 _
  · have hσ : ∀ y : 𝓞 (ArtinGaloisProofs.AlgebraicClosurePlaces.FieldAlgebraicClosure A), σ • y - y ^ Ideal.absNorm w.asIdeal ∈ ArtinGaloisProofs.AlgebraicClosurePlaces.ix ι := by
      intro y
      rw [hix]
      show E _ ∈ P
      have hq : DworkFamily.St.qN A P = Ideal.absNorm w.asIdeal := by
        rw [DworkFamily.St.qN, hP.2]
        rfl
      have := hf.2 (E y)
      rw [hq] at this
      rw [map_sub, map_pow, show E (σ • y) = f • E y from RingOfIntegers.ext (ε.apply_symm_apply _)]
      exact this
    let y : 𝓞 (ArtinGaloisProofs.AlgebraicClosurePlaces.FieldAlgebraicClosure A) := RingOfIntegers.mapRingHom ε.symm.toRingHom x
    have hy : E y = x := RingOfIntegers.ext (ε.apply_symm_apply _)
    have h := ArtinGaloisProofs.AlgebraicClosurePlaces.deg_neg_one hι hΦ hg0 hσ y
    rw [hix] at h
    have h' : E ((g0 * σ) • y - y) ∈ P := h
    rw [map_sub, show E ((g0 * σ) • y) = (g.1 * f) • E y from RingOfIntegers.ext (by
      show ε (g0 (ε.symm (f (ε _)))) = ε (g0 (ε.symm (f _)))
      rfl), hy] at h'
    exact h'

theorem bad_places {C : Fld} [NumberField C] (A : Fld) [NumberField A] :
    ∃ bad : Set (RamanujanSelberg.Pl A), bad.Finite ∧ ∀ w ∉ bad, ∀ P, Lies P w → ∀ h : AbsGaloisRat, (∀ x : Zb, h • x - x ∈ P) → h ∈ Gal C := by
  let B := RingOfIntegers.basis C
  let z : Module.Free.ChooseBasisIndex ℤ (𝓞 C) → Zb := fun i => algebraMap (𝓞 C) Zb (B i)
  have hfin : ({x : Zb | ∃ i, ∃ h : AbsGaloisRat, x = h • z i - z i}).Finite := by
    have : ∀ i, (Set.range fun h : AbsGaloisRat => h • z i).Finite := fun i => by
      refine Set.Finite.of_finite_image ((minpoly ℚ (z i : Qb)).rootSet_finite Qb |>.subset ?_)
        RingOfIntegers.coe_injective.injOn
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
      rw [mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))]
      show aeval (h (z i : Qb)) _ = 0
      rw [aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval]
      simp
    refine ((Set.finite_iUnion fun i => (this i).image fun x => x - z i)).subset ?_
    rintro _ ⟨i, h, rfl⟩
    exact Set.mem_iUnion.2 ⟨i, _, ⟨h, rfl⟩, rfl⟩
  let c : Zb → ℤ := fun x => (minpoly ℤ x).coeff 0
  let M : ℤ := ∏ x ∈ hfin.toFinset.filter (· ≠ 0), c x
  have hint : ∀ x : Zb, IsIntegral ℤ x := fun x =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ Zb Qb) RingOfIntegers.coe_injective).1
      (RingOfIntegers.isIntegral_coe x)
  have hM : (M : 𝓞 A) ≠ 0 := by
    refine Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun x hx => ?_)
    intro h0
    obtain ⟨r, hr⟩ := X_dvd_iff.2 h0
    have hirr := minpoly.irreducible (hint x)
    have hu : IsUnit r := (hirr.isUnit_or_isUnit hr).resolve_left not_isUnit_X
    have he := minpoly.aeval ℤ x
    rw [hr, map_mul, aeval_X] at he
    exact (Finset.mem_filter.1 hx).2 ((mul_eq_zero.1 he).resolve_right (hu.map (aeval x)).ne_zero)
  refine ⟨{w | (M : 𝓞 A) ∈ w.asIdeal}, ?_, fun w hw P hP h hh => ?_⟩
  · exact ((Ideal.finite_factors (I := Ideal.span {(M : 𝓞 A)}) (by simpa using hM))).subset fun w hw =>
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw)
  have key : ∀ i, h • z i = z i := fun i => by
    by_contra hne
    refine hw ?_
    show (M : 𝓞 A) ∈ w.asIdeal
    rw [← hP.2, Ideal.mem_comap, map_intCast]
    have hx : h • z i - z i ∈ hfin.toFinset.filter (· ≠ 0) :=
      Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 ⟨i, h, rfl⟩, sub_ne_zero.2 hne⟩
    refine P.mem_of_dvd (Int.cast_dvd_cast _ _ (Finset.dvd_prod_of_mem c hx)) ?_
    have e := minpoly.aeval ℤ (h • z i - z i)
    rw [← X_mul_divX_add (minpoly ℤ (h • z i - z i)), map_add, map_mul, aeval_X, aeval_C] at e
    show ((c (h • z i - z i) : ℤ) : Zb) ∈ P
    rw [show ((c (h • z i - z i) : ℤ) : Zb) = algebraMap ℤ Zb (c (h • z i - z i)) from rfl, eq_neg_of_add_eq_zero_right e]
    exact P.neg_mem (P.mul_mem_right _ (hh _))
  let hA : C →ₐ[ℚ] Qb := (h : Qb →ₐ[ℚ] Qb).comp C.val
  have e : hA.toLinearMap = C.val.toLinearMap := (integralBasis C).ext fun i => by
    rw [integralBasis_apply]
    exact congrArg (fun x : Zb => (x : Qb)) (key i)
  exact fun a => congrArg (fun φ : C →ₗ[ℚ] Qb => φ a) e

theorem tw_test (hI : AutomorphicInputs) {C : Fld} [NumberField C] {η : Gal A →* ℂˣ} (hη : ∀ g : Gal A, η g = 1 ↔ g.1 ∈ Gal C) :
    ∃ bad : Set (RamanujanSelberg.Pl A), bad.Finite ∧ ∀ {n : ℕ}, 0 < n → ∀ ψ : RamanujanSelberg.G A n → ℂ, IsAlmostSphericalCuspForm ψ → Tw η ψ ψ → ∀ w ∉ bad,
      ∀ P (f : Gal A) a, Lies P w → IsFrob A P f → SatAt w ψ a → a.map (· * (η f⁻¹ : ℂ)) = a := by
  obtain ⟨bad, hfin, hbad⟩ := bad_places (C := C) A
  refine ⟨bad, hfin, fun {n} hn ψ hc ht w hw P f a hP hf ha => ?_⟩
  obtain ⟨ar, ε, r, hL⟩ := hI.llc.2.2.1
  have hop : IsOpen (η.ker : Set (Gal A)) := by
    have : (η.ker : Set (Gal A)) = Subtype.val ⁻¹' (Gal C : Set AbsGaloisRat) := Set.ext fun g => hη g
    rw [this]
    exact (IntermediateField.fixingSubgroup_isOpen C).preimage continuous_subtype_val
  obtain ⟨⟨V, hV⟩, -, hsat⟩ := (hI.smo A n ψ hn hc).1 ar ε r hL w
  obtain ⟨V', hV', -, hρ⟩ := ((hI.tw A n ψ hc).2.2.2.1 η ψ hop hc ht).2 ar ε r hL w V hV
  obtain ⟨Φ, hΦ⟩ := exists_frob hL.1 (lf w)
  obtain ⟨i, g, hi, hg, hgf⟩ := frob_img hP hf hΦ
  have h1 := ((hsat V a hV).1 ha).2 Φ hΦ
  have h2 := ((hsat V' a hV').1 ha).2 Φ hΦ
  rw [hρ i Φ g hi hg, roots_smul _ (η g).ne_zero, h1] at h2
  have e : η g = η f⁻¹ := by
    rw [map_inv, eq_inv_iff_mul_eq_one, ← map_mul, hη]
    exact hbad w hw P hP _ hgf
  rwa [e] at h2

end ArtinGaloisProofs.F8T_tower
end
