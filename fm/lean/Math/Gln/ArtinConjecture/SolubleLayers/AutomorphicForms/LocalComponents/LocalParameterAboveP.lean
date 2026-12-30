import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalComponents.SplitPlace
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.RelativeDegree
open NumberField IsDedekindDomain Matrix Function
open scoped Pointwise
noncomputable section
namespace ArtinSoluble.X.D9
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt localGaloisSubgroup pullbackToLocalGalois)
open ArtinGalois.Fam
namespace SplitPlaceParameter
variable {p n : ℕ} [Fact p.Prime]

theorem res_apply (j : Qb →+* Ql p) (γ z) : j (DworkFamily.St.res j γ z) = γ (j z) :=
  letI := j.toAlgebra; (γ.restrictScalars ℚ).restrictNormal_commutes Qb z

theorem res_comp (j : Qb →+* Ql p) (t : AbsGaloisRat) (γ) : DworkFamily.St.res (j.comp (t : Qb →+* Qb)) γ = t⁻¹ * DworkFamily.St.res j γ * t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact AlgEquiv.ext fun z => j.injective ((res_apply (j.comp (t : Qb →+* Qb)) γ z).trans (res_apply j γ (t z)).symm)

theorem conj_dec {P : Ideal AlgebraicIntegers₃} {t g : AbsGaloisRat} : t⁻¹ * g * t ∈ DecompositionGroupAt (t⁻¹ • P) ↔ g ∈ DecompositionGroupAt P := by simp [DworkFamily.St.DecompositionGroupAt, mul_smul]

theorem exists_img {E : Type} [Field E] (i : Qb →+* E) (w : E →+* E) : ∃ g : AbsGaloisRat, ∀ z, i (g z) = w (i z) := by
  have := (RingHom.charZero_iff i.injective).1 inferInstance
  let _ := i.toAlgebra
  exact ⟨w.toRatAlgHom.restrictNormal' Qb, w.toRatAlgHom.restrictNormal_commutes Qb⟩

theorem over_of_ind {j : Qb →+* Ql p} {P} (h : DworkFamily.St.Ind j P) : ArtinGalois.Data.Over p P := by
  have : P.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 (by simp [h 1]), fun {a b} => by
    rw [h, h, h]; contrapose!; intro k; simpa using one_le_mul_of_one_le_of_one_le k.1 k.2⟩
  have m : (p : AlgebraicIntegers₃) ∈ P := (h _).2 (by simpa using (norm_algebraMap' (Ql p) (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one)
  exact ⟨CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ) P (Ideal.IsPrime.isMaximal inferInstance
    ((Submodule.ne_bot_iff _).2 ⟨p, by simpa using m, NeZero.ne _⟩)), m⟩

theorem isWeilDeligne_above_p (I : AutomorphicInputs) {K L : Fld} [NumberField K] [NumberField L] (le : K ≤ L) (hn : 0 < n) {t : Fin n → AbsGaloisRat} (cos : ArtinGalois.Data.Cosets K L t)
    (deg : (Gal L).relIndex (Gal K) = n) {ι : Ql p ≃+* ℂ} {ψ : DworkFamily.St.Rep p 1} {ρ : DworkFamily.St.Rep p n}
    (spl : ∀ P, ArtinGalois.Data.Over p P → DecompositionGroupAt P ⊓ Gal K ≤ Gal L)
    (dia : ∀ g ∈ Gal K, (∀ a, (t a)⁻¹ * g * t a ∈ Gal L) → (ρ g).1 = dg _ fun a => (ψ ((t a)⁻¹ * g * t a)).1)
    {χ : RamanujanSelberg.G L 1 → ℂ} {φ : RamanujanSelberg.G K n → ℂ} (hχ : RamanujanSelberg.IsCuspForm χ) (hφ : RamanujanSelberg.IsCuspForm φ) (bel : ArtinGalois.Aut.Belongs ι ⟨1, one_pos, χ, hχ⟩ ψ)
    (ind : letI := (IntermediateField.inclusion le).toRingHom.toAlgebra; ArtinGalois.Aut.WeakInd (mkF one_pos χ hχ) ⟨1, fun _ => mkF hn φ hφ, fun _ => 0⟩)
    {ar ε r} (hr : LocalCorrespondence.IsLocalLanglandsData ar ε r) {v : RamanujanSelberg.Pl K} {V i} (par : ArtinGalois.Aut.HasFiniteLocalParameter r v φ V) (ov : RegularReciprocity.St.Over v i) (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    RegularReciprocity.St.IsWeilDeligneAtP True ι ρ i V 0 := by
  let _ := (IntermediateField.inclusion le).toRingHom.toAlgebra
  rintro j P ⟨hj, hi⟩
  have ja (a) : DworkFamily.St.Ind (j.comp (t a : Qb →+* Qb)) ((t a)⁻¹ • P) := fun z => Ideal.mem_inv_pointwise_smul_iff.trans (hj _)
  have mem (a) {g} (d : g ∈ DecompositionGroupAt P) : (t a)⁻¹ * g * t a ∈ Gal L ↔ g ∈ Gal K := by
    rw [← (Gal K).mul_mem_cancel_left (inv_mem (cos.1 a)), ← (Gal K).mul_mem_cancel_right (cos.1 a)]
    exact ⟨fun h => ArtinGaloisProofs.LocalInductionOfCharacter.gal_anti le h, fun h => spl _ (over_of_ind (ja a)) ⟨conj_dec.2 d, h⟩⟩
  obtain ⟨u, e, H⟩ := exists_places I.llc (v := v) (fun a => (i.comp (t a : Qb →+* Qb)).comp (algebraMap L Qb))
    (fun a b e => cos.2.1 a b fun z => (t a).symm_apply_eq.2 (i.injective (RingHom.congr_fun e z).symm))
    (fun a z => (congrArg i (cos.1 a z)).trans (ov z)) ((ArtinGaloisProofs.LocalInductionOfCharacter.finrank_rel le).trans deg) fun w a z => by
      obtain ⟨g, hg⟩ : ∃ g : AbsGaloisRat, ∀ z, i (g z) = w.1.1 (i z) := exists_img i w.1.1
      have d : g⁻¹ ∈ DecompositionGroupAt P := Ideal.ext fun z => by
        rw [Ideal.mem_inv_pointwise_smul_iff, hi, hi, spectralNorm_eq_of_equiv w.1.1 (i z), ← hg]; rfl
      have k : g ∈ Gal K := fun z => i.injective ((hg z).trans (by rw [ov z, AlgEquiv.commutes]))
      exact (hg _).symm.trans (congrArg i ((t a).symm_apply_eq.1 ((mem a (inv_mem_iff.1 d)).2 k z)))
  choose eo e1 df using H
  choose _ σ loc _ using fun a => ((I.smo L 1 χ one_pos ⟨hχ, bel.1⟩).1 ar ε r hr (u a).1).1
  choose U eU ex using fun a => exists_char I.llc (e a) (e1 a) (r _ 1 (σ a))
  obtain ⟨Vi, h1, h2⟩ := exists_ind e e1 _ U eU ex
  obtain ⟨N0, X, hX⟩ := exists_diag ((I.l3b K L le n hn χ hχ φ hφ (.right ℚ K L) ind v _ u e eo ar ε r hr _
    (fun a => ⟨σ a, loc a, 1, by simp⟩) Vi h1 U h2).2 V par)
  have one (a) : RegularReciprocity.St.IsWeilDeligneAtP True ι ψ ((e a).b.toRingHom.comp (i.comp (t a : Qb →+* Qb))) (r _ 1 (σ a)) 0 :=
    (bel.2.2.2 ar ε r hr (u a).1 (σ a) _ (loc a) (by exact df a)).2 (by
      have := (u a).2.symm ▸ hv
      rwa [HeightOneSpectrum.under_asIdeal, Ideal.under, Ideal.mem_comap, map_natCast] at this)
  choose R N wd tr full using fun a => one a _ _ ⟨ja a, fun z => Ideal.mem_inv_pointwise_smul_iff.trans ((hi _).trans (lt_iff (e a) (e1 a) _))⟩
  have eH (a) : localGaloisSubgroup (j.comp (t a : Qb →+* Qb)) L ((t a)⁻¹ • P) = localGaloisSubgroup j K P := Subgroup.ext fun γ => by
    simp only [DworkFamily.St.localGaloisSubgroup, Subgroup.mem_comap, Subgroup.mem_inf, res_comp, conj_dec]; exact and_congr_right (mem a)
  simp only [eH] at wd tr
  have key (γ) (m : γ ∈ localGaloisSubgroup j K P) (w) (h : RegularReciprocity.St.IsWeilGroupImage i w (DworkFamily.St.res j γ)) : (dg _ fun a => R a γ).map ι * X.1 = X.1 * V.ρ w := by
    rw [← hX, diagonal_rankOneBlocks_map _ (map_zero _)]
    refine congrArg (diagonal · * X.1) (funext fun a => ?_)
    obtain ⟨w', im⟩ := ex a w
    simpa [LocalCorrespondence.LF.nrm, LocalCorrespondence.WD.tr, Matrix.trace, eU a w' w im] using tr a γ m w' fun z => by simp [res_comp, h _, im _]
  refine ⟨_, _, isWeilDeligne_sum hn wd fun γ m => ?_, fun γ m w h => ?_, fun _ => ⟨1, X, by simp, by simp, by simp, ?_,
    fun γ m w h => by simpa [LocalCorrespondence.LF.nrm] using key γ m w h⟩⟩
  · simp only [DworkFamily.St.pullbackToLocalGalois, res_comp]; exact dia _ m.2 fun a => (mem a m.1).2 m.2
  · rw [AddMonoidHom.map_trace, X.eq_mul_inv_iff_mul_eq.2 (key γ m w h), trace_units_conj]; simp [LocalCorrespondence.LF.nrm, LocalCorrespondence.WD.tr]
  · have z (a) : (N a).map ι = 0 := by
      obtain ⟨_, Y, -, -, -, h, -⟩ := full a trivial
      rwa [N_eq, mul_zero, Y.mul_left_eq_zero] at h
    rw [diagonal_rankOneBlocks_map _ (map_zero _), N0]; simp only [z]; simp [dg]

end SplitPlaceParameter

open ArtinGaloisProofs.LocalInductionOfCharacter in
theorem inducedLocalGlobalCompatAboveP_holds : ArtinGalois.Fam.DescentLocalParameters.InducedLocalGlobalCompatAboveP := by
  rintro _ B D A η φ ⟨I, -, -, -, -, -, -, -, -, -, _, χ, hχ, hφ, bel, ind⟩ ar ε r hr v σ i loc ov hv
  refine SplitPlaceParameter.isWeilDeligne_above_p I le_sup_left B.fp.out.pos A.cos (relIndex_p A ⟨kF_le_K, A.onto 1 1 (.inl rfl)⟩) (fun P h g m => ?_) (fun g m h => ?_)
    hχ hφ bel ind hr ⟨σ, loc, 1, by simp⟩ ov hv
  · obtain ⟨a, b, -⟩ := (A.hMt g).1 (mem_gal_sup.1 (A.spl P h ⟨m.1, gal_anti D.hFK m.2⟩)).2
    exact mem_gal_sup.2 ⟨m.2, (A.hM g).2 ⟨a, b⟩⟩
  replace h := fun a => gal_anti (sup_le_sup_right (kF_le_K (D := D)) A.M) (h a)
  refine (indRep_val A η (gal_anti kF_le_K m)).trans (Matrix.ext fun a b => ?_)
  obtain rfl | ne := eq_or_ne a b; · simp [InducedCharacterMatrix, SplitPlaceParameter.dg, h, fE]
  have : (A.t a)⁻¹ * g * A.t b ∉ Gal (D.kF ⊔ A.M) := fun k => ne ((cosets_kF A).2.1 a b (by simpa [mul_assoc] using mul_mem (inv_mem (h a)) k))
  simp [InducedCharacterMatrix, SplitPlaceParameter.dg, this, ne]

end ArtinSoluble.X.D9
