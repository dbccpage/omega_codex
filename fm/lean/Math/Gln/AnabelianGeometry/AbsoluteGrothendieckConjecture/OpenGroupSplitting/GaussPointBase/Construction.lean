import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.StableFields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.FiniteExtensionExistence

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.Base

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.G
  AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e m : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

def restrictToActingGroup (P : gaussFieldModel p d) (Q : finiteExtOpenFixer act m) : imageFieldFixer P Q.K →* act.G :=
  (P.PadicComplexEmbeddingPart.res.comp (imageFieldFixer P Q.K).subtype).codRestrict act.G (fun σ => Q.fix_le σ.2)

theorem hom_restrictToActingGroup (P : gaussFieldModel p d) (Q : finiteExtOpenFixer act m) (σ : imageFieldFixer P Q.K) :
    act.hom (restrictToActingGroup P Q σ) = act (P.PadicComplexEmbeddingPart.res σ.1) :=
  (act.fn_mem (Q.fix_le σ.2)).symm

def imageFieldGaussBase (P : gaussFieldModel p d) (hHT : openActionHodgeTateData p d e act c up) (Q : finiteExtOpenFixer act m) (t N : ℕ)
    (hm : 0 < m) :
    W4Base p P.Cl.F.Cp (imageFieldFixer P Q.K) where
  norm_p := by
    rw [← map_natCast P.PadicComplexEmbeddingPart.io p, P.PadicComplexEmbeddingPart.io_norm]
    exact (rankOneBaseCp p).norm_p
  isom := fun σ x => P.Cl.isom σ.1 x
  G_compact := compactSpace_fixingPreimageSubgroup P Q.K Q.fix_open
  orbit_cont := fun x => (P.Cl.orbit_cont x).comp continuous_subtype_val
  ι := P.PadicComplexEmbeddingPart.io.comp (rankOneBaseCp p).ι
  ι_cont := (continuous_gaussPoint_io P).comp (rankOneBaseCp p).ι_cont
  C := embeddedPadicComplex P
  C_closed := embeddedPadicComplex_closed P
  C_stable := fun σ => smul_mem_embeddedPadicComplex P σ.1
  F' := gaussPointClosedField P
  F'_closed := Subfield.isClosed_topologicalClosure _
  C_le_F' := fun x hx => Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl hx))
  F'_stable := fun σ => F_stable P σ.1
  dense_alg := fun x ε hε => by
    obtain ⟨y, hy, hxy⟩ := P.Cl.dense_alg x ε hε
    exact ⟨y, isAlgebraic_subfield_mono (iH_le_F P) hy, hxy⟩
  galois := fun L hL hGal e => by
    obtain ⟨σ, hσF, hσe⟩ := galois_exists_smul_eq_algEquiv_gaussPointClosedField P L hL hGal e
    exact ⟨⟨σ, fix_of_F P Q.K σ hσF⟩, hσF, hσe⟩
  chi := ((inertiaCyclotomicChar p).comp P.PadicComplexEmbeddingPart.res).comp (imageFieldFixer P Q.K).subtype
  chi_cont := ((inertiaCyclotomicChar_cont (p := p)).comp P.PadicComplexEmbeddingPart.res_cont).comp continuous_subtype_val
  chi_cyc := fun n ζ hζ σ => smul_rootOfUnity_eq_pow_cyclotomicChar P n ζ hζ σ.1
  chi_eq_one_of_fixes := fun σ hσ => inertiaCyclotomicChar_res_eq_one_of_fixes P σ.1 hσ
  h := d + 1 + e
  act := act.hom.comp (restrictToActingGroup P Q)
  act_lat := fun σ a ha i => by
    rw [MonoidHom.comp_apply, hom_restrictToActingGroup]
    exact hHT.1 _ a ha i
  act_cont := fun a => ((hHT.2.1 a).comp (P.PadicComplexEmbeddingPart.res_cont.comp continuous_subtype_val)).congr
    (fun σ => by
      show act (P.PadicComplexEmbeddingPart.res σ.1) a = act.hom (restrictToActingGroup P Q σ) a
      rw [hom_restrictToActingGroup])
  act_eq_self_of_fixes := fun σ hσ a => by
    have h1 : P.PadicComplexEmbeddingPart.res σ.1 = 1 := AbsoluteGrothendieck.MultivariableSenOperator.Base.padicInertia_eq_one_of_smul_eq _ (res_smul_eq_of_fix_gaussPointClosedField P σ.1 hσ)
    have h2 : act (P.PadicComplexEmbeddingPart.res σ.1) = 1 := by rw [h1]; exact act.fn_one
    rw [MonoidHom.comp_apply, hom_restrictToActingGroup, h2] <;> rfl
  d := d
  e := e
  c := fun j => (P.PadicComplexEmbeddingPart.io : ℂ_[p] →+ P.Cl.F.Cp).comp (c j)
  c_cont := fun j => (continuous_gaussPoint_io P).comp (hHT.2.2.1 j)
  c_mem := fun j a => ⟨c j a, rfl⟩
  c_inj := fun a ha => hHT.2.2.2.2.1 a fun j => injective_gaussPoint_io P (by simpa using ha j)
  c_equiv := fun σ j a => by
    show P.PadicComplexEmbeddingPart.io (c j (act.hom (restrictToActingGroup P Q σ) a)) = P.PadicComplexEmbeddingPart.io ((rankOneBaseCp p).ι
      ((inertiaCyclotomicChar p (P.PadicComplexEmbeddingPart.res σ.1) : ℤ_[p]ˣ) : ℤ_[p])) * σ.1 • P.PadicComplexEmbeddingPart.io (c j a)
    rw [hom_restrictToActingGroup, hHT.2.2.2.2.2.1 _ (Q.fix_le σ.2), map_mul, P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant]
  up := fun l => (P.PadicComplexEmbeddingPart.io : ℂ_[p] →+ P.Cl.F.Cp).comp (up l)
  up_cont := fun l => (continuous_gaussPoint_io P).comp (hHT.2.2.2.1 l)
  up_mem := fun l a => ⟨up l a, rfl⟩
  up_equiv := fun σ l a => by
    show P.PadicComplexEmbeddingPart.io (up l (act.hom (restrictToActingGroup P Q σ) a)) = σ.1 • P.PadicComplexEmbeddingPart.io (up l a)
    rw [hom_restrictToActingGroup, hHT.2.2.2.2.2.2.1 _ (Q.fix_le σ.2), P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant]
  ta := gaussPointHomogeneousCoords P
  K' := imageField P Q.K
  K'_closed := K2_closed P Q.K
  K'_le_C := K2_le_C P Q.K
  K'_fix := fun σ x hx => smul_eq_of_mem_imageField P Q.K σ.1 σ.2 x hx
  K'_discrete := K2_disc P Q.K
  vr := P.PadicComplexEmbeddingPart.io (rootOfPPadicComplex p m) ^ t
  vr' := fun _ => (p : P.Cl.F.Cp) ^ N
  varrho_mem := pow_mem (io_mem_imageField P Q.K _ Q.pi_mem) t
  vr'_mem := fun _ => pow_mem (natCast_mem _ p) N
  baseElementNeZero := pow_ne_zero t (by
    intro h0
    have h1 := rootOfPPadicComplex_norm_pos (p := p) hm
    rw [← P.PadicComplexEmbeddingPart.io_norm, h0, norm_zero] at h1
    exact lt_irrefl _ h1)
  vr'_ne := fun _ => pow_ne_zero N (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  K'_res := exists_norm_aeval_lt_one_imageField P Q.K
  KPrimeExtensionsTotallyRamified := imageField_totally_ramified P Q.K
  C_alg := fun y hy => embeddedPadicComplex_alg P (isAlgebraic_subfield_mono (K2_le_C P Q.K) hy)
  C_dense := fun x hx ε hε => by
    obtain ⟨y, hy, hxy⟩ := exists_algebraic_near_embeddedPadicComplex P x hx ε hε
    exact ⟨y, isAlgebraic_subfield_mono (K_le_K2 P Q.K) hy, hxy⟩
  C_algClosed := fun Q0 hQ => IsAlgClosed.exists_root Q0 (by
    intro h0; rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt hQ)] at h0
    exact absurd h0 (by exact_mod_cast hQ.ne'))
  h_eq := rfl
  ht_indep := by
    intro lc lu hc hu hl
    choose l0 hl0 using fun j => (RingHom.mem_fieldRange).1 (hc j)
    choose m0 hm0 using fun l => (RingHom.mem_fieldRange).1 (hu l)
    have key : ∀ a, ∑ j, l0 j * c j a + ∑ l, m0 l * up l a = 0 := fun a => by
      apply injective_gaussPoint_io P
      rw [map_zero, map_add, map_sum, map_sum]
      simp only [map_mul, hl0, hm0]
      exact hl a
    obtain ⟨h1, h2⟩ := hHT.2.2.2.2.2.2.2 l0 m0 key
    exact ⟨funext fun j => by rw [← hl0 j, h1]; simp, funext fun l => by rw [← hm0 l, h2]; simp⟩
  galK := fun L hL _ e0 => galois_exists_imageFieldFixer_inducing_algEquiv P Q.K L hL e0
  m2 := 0
  y := gaussAffineCoord P
  y_ne := gaussAffineCoord_ne_zero P
  y_z := fun i => Subfield.subset_closure (Or.inr ⟨i.succ, by simp [gaussPointHomogeneousCoords, gaussAffineCoord]⟩)
  pointCoordAlgebraic := fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [gaussPointHomogeneousCoords, Fin.cons_zero]
      exact isAlgebraic_one
    · have hm' : gaussPointHomogeneousCoords P i.succ ∈ Subfield.closure ((imageField P Q.K : Set P.Cl.F.Cp) ∪
          Set.range fun i : Fin d => gaussAffineCoord P (Fin.castAdd 0 i)) :=
        Subfield.subset_closure (Or.inr ⟨i, by simp [gaussPointHomogeneousCoords, gaussAffineCoord]⟩)
      exact isAlgebraic_algebraMap (⟨_, hm'⟩ : Subfield.closure _)
  y_gauss := fun i => i.elim0
  y_indep := fun n hn _ => funext fun i => hn i (by
    show ‖P.Cl.iH (P.Ga.ta i)‖ = 1
    rw [P.Cl.iH_norm, norm_gauss_ta_eq_one])
  y_monomial := fun Q0 hQ => y_monoC P Q0
    (fun I => K2_le_C P Q.K (hQ I))
  y_monomialC := y_monoC P
  Ph0 := gaussCoordClosureField P Q.K
  Ph0_closed := Subfield.isClosed_topologicalClosure _
  Ph0_gen := Subfield.le_topologicalClosure _
  Ph0_dense := fun x hx ε hε => exists_approx_of_mem_topologicalClosure P hx ε hε
  H' := gaussCoordClosureField P Q.K
  Hgen := ∅
  HgenIsAlgebraic := fun x hx => absurd hx (Finset.notMem_empty x)
  H'_eq := by rw [Finset.coe_empty, Set.union_empty, Subfield.closure_eq]
  H'_reg := fun x hx hal => mem_imageField_of_fixed_of_isAlgebraic P Q.K x (fun σ hσ => smul_eq_of_mem_frameField P Q.K σ hσ x hx) hal
  H'_fix := fun σ x hx => smul_eq_of_mem_frameField P Q.K σ.1 σ.2 x hx
  H'_le_F' := frameField_le_gaussPointClosedField P Q.K
  F'_dense := fun x hx ε hε => exists_approx_of_mem_topologicalClosure P (F_le_alg P Q.K hx) ε hε
  F'_fin := ⟨{1}, fun x hx => by
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx; rw [hx]; exact one_mem _, fun x hx =>
    ⟨fun _ => x, fun _ _ ε hε => exists_approx_of_mem_topologicalClosure P (gaussPointClosedField_le_y P hx) ε hε, by simp⟩⟩
  pointCoordMem := gaussPoint_mem_frameField P Q.K
  auxiliary_zero_case := rfl
  tau_linearIndependent := fun a ha h0 => by
    have h1 := norm_sum_mul_gaussPoint_eq_iSup P a fun j => K2_le_C P Q.K (ha j)
    rw [h0, norm_zero] at h1
    funext j
    have h2 : ‖a j‖ ≤ ⨆ j, ‖a j‖ := le_ciSup (Set.finite_range fun j => ‖a j‖).bddAbove j
    rw [← h1] at h2
    exact norm_le_zero_iff.1 h2

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.Base
