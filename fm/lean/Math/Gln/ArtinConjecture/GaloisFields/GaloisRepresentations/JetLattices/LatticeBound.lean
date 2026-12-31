import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LatticeBound
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetLattices.TopologicallyNilpotentModule
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetLattices.FiniteSubalgebra
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetLattices.ConjugateRestriction
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.FiniteModule
import Gln.ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.IntegersNormal
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice

theorem ArtinGalois.JetResidueLattice.latticeBound_holds : ArtinGalois.JetResidueLattice.LatticeBound := by
  unfold ArtinGalois.JetResidueLattice.LatticeBound
  intro U V hF A _ _ _ hJ π hπ ρ hρ hred
  letI algO : Algebra (OE U.S.E) A := ((algebraMap U.S.E A).comp (toE U.S.E)).toAlgebra
  obtain ⟨ρY, -, r, -, hrep, -, P, hP⟩ := hρ
  letI algT : Algebra U.M.Y.𝕋 A := (π.toRingHom.comp (V.j.comp (V.g.comp U.M.e.toRingHom))).toAlgebra
  have hal : ∀ o, algebraMap (OE U.S.E) A o = algebraMap U.S.E A (toE U.S.E o) := fun _ => rfl
  have : IsNoetherianRing (OE U.S.E) := (ArtinGaloisProofs.PointRingIrreducibility.integers_isNoetherianRing_and_integrallyClosed U.S.E U.S.fd).1
  have hq : Finite (OE U.S.E ⧸ Ideal.span {((U.B.p : ℕ) : OE U.S.E)}) := by
    have := ArtinGaloisProofs.LiftingIterationStep.finite_integers_quotient_prime_pow U.S 1
    rwa [pow_one] at this
  obtain ⟨T0, hyp293, hT0⟩ := ArtinGaloisProofs.BoundedAbstractLattice.t0_ex U V hJ π hπ hal
  have hφ : ∀ t : U.M.Y.𝕋, algebraMap U.M.Y.𝕋 A t ∈ T0 := fun t => hT0 (U.M.e t)
  obtain ⟨K, hK⟩ := ArtinGaloisProofs.BoundedAbstractLattice.top_nil T0 hyp293 hφ _ hq
  have hc : ∀ i j, ArtinSoluble.IsCont U.M.Y.𝕋 (fun g => r g i j) := hrep.cont
  unfold ArtinSoluble.IsCont at hc
  choose N hNfg hPow_mulVec_mem_graded_sub hNcont using hc
  choose MN hMNfg hMN using fun b c => ArtinGaloisProofs.BoundedAbstractLattice.exists_fg_module_of_topologically_nilpotent T0 hyp293 _ K hK (N b c) (hNfg b c)
  have : NeZero U.B.p := ⟨(Fact.out : U.B.p.Prime).ne_zero⟩
  let e : Fin U.B.p ≃ ZMod U.B.p := Equiv.ofBijective (fun a : Fin U.B.p => ((a : ℕ) : ZMod U.B.p))
    ⟨fun a b h => Fin.ext (by
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt b.2] at this),
     fun i => ⟨⟨i.val, ZMod.val_lt i⟩, ZMod.natCast_zmod_val i⟩⟩
  let P' : Matrix (ZMod U.B.p) (ZMod U.B.p) A := P.val.submatrix e.symm e.symm
  let Q' : Matrix (ZMod U.B.p) (ZMod U.B.p) A := (P⁻¹).val.submatrix e.symm e.symm
  have hPQ : P' * Q' = 1 := by
    simp only [P', Q']
    rw [Matrix.submatrix_mul_equiv _ _ _ e.symm _, Units.mul_inv, Matrix.submatrix_one_equiv]
  have hQP : Q' * P' = 1 := by
    simp only [P', Q']
    rw [Matrix.submatrix_mul_equiv _ _ _ e.symm _, Units.inv_mul, Matrix.submatrix_one_equiv]
  let ρ' := ArtinGaloisProofs.BoundedAbstractLattice.conjRep r P' Q' hPQ hQP
  have hsub : ∀ R : Matrix (ZMod U.B.p) (ZMod U.B.p) A,
      (P' * R * Q').submatrix e e = P.val * R.submatrix e e * (P⁻¹).val := by
    intro R
    rw [← Matrix.submatrix_mul_equiv (P' * R) Q' e e e, ← Matrix.submatrix_mul_equiv P' R e e e]
    simp [P', Q', Matrix.submatrix_submatrix]
  have hρs : ∀ s (h : ArtinSoluble.ofSeq U.B.p s ∈ U.M.S.kF), (ρ s).val = (ρ' ⟨_, h⟩).submatrix e e := fun s h => by
    rw [hP s h, ArtinGaloisProofs.BoundedAbstractLattice.conjRep_apply, hsub]; rfl
  have hresD : ∀ s (h : ArtinSoluble.ofSeq U.B.p s ∈ U.M.S.kF) i j, ρ' ⟨_, h⟩ i j ∈ ArtinGaloisProofs.BoundedAbstractLattice.IntegralResidueSubalgebra (OE U.S.E) A := by
    intro s h i j
    have hs := ArtinGaloisProofs.BoundedAbstractLattice.conv U s h
    obtain ⟨n, hn⟩ := (hred s hs 0).exists
    obtain ⟨o, -, ho⟩ := hn (e.symm i) (e.symm j)
    refine ⟨o, ?_⟩
    have : ρ' ⟨_, h⟩ i j = (ρ s).val (e.symm i) (e.symm j) := by rw [hρs s h]; simp
    rw [this]; exact ho
  have hres : ∀ x : U.M.S.GkF, ∀ W ∈ nhds x, ∃ x' ∈ W, ∀ i j, ρ' x' i j ∈ ArtinGaloisProofs.BoundedAbstractLattice.IntegralResidueSubalgebra (OE U.S.E) A := by
    intro x W hW
    rw [nhds_subtype, Filter.mem_comap] at hW
    obtain ⟨u, hu, huW⟩ := hW
    have hk : (U.M.S.kF : Set (ArtinSoluble.𝔾 U.B.p)) ∈ nhds (x : ArtinSoluble.𝔾 U.B.p) := U.M.S.kF.isOpen.mem_nhds x.2
    obtain ⟨s, hs1, hs2⟩ := (ArtinSoluble.denseRange_ofSeq U.B.p).mem_nhds (Filter.inter_mem hu hk)
    exact ⟨⟨_, hs2⟩, huW hs1, hresD s hs2⟩
  let Mq : ZMod U.B.p × ZMod U.B.p × ZMod U.B.p × ZMod U.B.p → Submodule (OE U.S.E) A :=
    fun q => (MN q.2.1 q.2.2.1).map (LinearMap.mulLeft (OE U.S.E) (P' q.1 q.2.1 * Q' q.2.2.1 q.2.2.2))
  let M : Submodule (OE U.S.E) A := ⨆ q, Mq q
  have hMfg : M.FG := Submodule.fg_iSup _ fun q => (hMNfg _ _).map _
  have hterm : ∀ a b c d (y : A), y ∈ MN b c → P' a b * y * Q' c d ∈ M := by
    intro a b c d y hy
    refine Submodule.mem_iSup_of_mem (a, b, c, d) ?_
    exact ⟨y, hy, by simp only [LinearMap.mulLeft_apply]; ring⟩
  have hexp : ∀ x a d, ρ' x a d = ∑ b, ∑ c, P' a b * r x b c * Q' c d := by
    intro x a d
    rw [ArtinGaloisProofs.BoundedAbstractLattice.conjRep_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hNMN : ∀ b c y, y ∈ N b c → y ∈ MN b c := fun b c y hy => by
    obtain ⟨m, hm, e⟩ := hMN b c 0 y (by rw [mul_zero, pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact hy)
    rw [e, pow_zero, one_smul]; exact hm
  have hM : ∀ x i j, ρ' x i j ∈ M := fun x a d => by
    rw [hexp]
    exact Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun c _ => hterm a b c d _ (hNMN b c _ (hPow_mulVec_mem_graded_sub b c x))
  have hcont' : ∀ (n : ℕ) (x : U.M.S.GkF), ∀ᶠ x' in nhds x, ∀ i j,
      ∃ m ∈ M, ρ' x' i j - ρ' x i j = ((U.B.p : OE U.S.E)) ^ n • m := by
    intro n x
    have hev : ∀ᶠ x' in nhds x, ∀ b c,
        r x' b c - r x b c ∈ IsLocalRing.maximalIdeal U.M.Y.𝕋 ^ (K * n) • N b c := by
      rw [Filter.eventually_all]; intro b; rw [Filter.eventually_all]; intro c
      have := hNcont b c (K * n) x
      rwa [IsLocalRing.ringJacobson_eq_maximalIdeal] at this
    filter_upwards [hev] with x' hx' a d
    choose m hm hme using fun b c => hMN b c n _ (hx' b c)
    refine ⟨∑ b, ∑ c, P' a b * m b c * Q' c d,
      Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun c _ => hterm a b c d _ (hm b c), ?_⟩
    rw [hexp, hexp, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    calc P' a b * r x' b c * Q' c d - P' a b * r x b c * Q' c d = P' a b * (r x' b c - r x b c) * Q' c d := by ring
      _ = _ := by rw [hme b c, mul_smul_comm, smul_mul_assoc]
  have hbd := ArtinGaloisProofs.BoundedAbstractLattice.bd_fg _ M hMfg (fun a => ArtinGaloisProofs.BoundedAbstractLattice.res_scale U.S.E hal hJ.res a)
  obtain ⟨k, hk⟩ := ArtinGaloisProofs.BoundedAbstractLattice.nil_jet hJ
  have hnil : ∀ a ∈ IsLocalRing.maximalIdeal A, IsNilpotent a := fun a ha => ⟨k, hk a ha⟩
  obtain ⟨B, hBfg, hBR, hfB, hcB⟩ := ArtinGaloisProofs.BoundedAbstractLattice.exists_lattice_of_bounded_family hnil ((U.B.p : OE U.S.E)) (fun x i j => ρ' x i j) M hMfg
    hM hcont' hres hbd
  refine ⟨B, ArtinGaloisProofs.BoundedAbstractLattice.restrictRep B ρ' hfB, Module.Finite.iff_fg.2 hBfg, fun b hb => hBR hb, ?_, ?_, ?_⟩
  · intro s h
    rw [hρs s h]
    ext a b; rfl
  · intro i j n x
    filter_upwards [hcB n x] with x' hx'
    obtain ⟨b, hb, he⟩ := hx' i j
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨b, hb⟩, ?_⟩
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_sub,
      ArtinGaloisProofs.BoundedAbstractLattice.restrictRep_apply]
    rw [he, Algebra.smul_def, map_pow, map_natCast, mul_comm]
    simp
  · intro g hg
    ext i j
    show ρ' g i j = ((1 : Matrix (ZMod U.B.p) (ZMod U.B.p) B) i j : A)
    rw [ArtinGaloisProofs.BoundedAbstractLattice.conjRep_apply, hrep.unr g hg, Matrix.mul_one, hPQ, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> rfl
