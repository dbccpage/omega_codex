import Gln.Functoriality.Statements.Statements.CompletedLFunctions.AdjointLiftStatements
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.CuspidalityCriteria
import Gln.Functoriality.Statements.AutomorphicRepresentations.ParameterExponents
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedRestriction
import Gln.Functoriality.SmallRank.LFunctions.Asai.TensorProductMain
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
namespace WeakBaseChange₃
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts WBC
open CharactersWithLocalConditions (Fld)
open SymmetricPowerDeduction.Loc (tenP Unr sat)
open ArtinSatoTate (sa saI)
open AutomorphicTensorProduct (und fd tens)
open AdmissibleField.In (ResFin)
open TotallyRealAndCMFunctoriality (cuspidalLocalParameters isobaricLocalParameters)
open AutomorphicRepComparison (AutomorphicHypotheses AdmissibleModelClauses)
section
variable {F K : Fld} [NumberField F] [NumberField K]
theorem placeBelow_under (h : F ≤ K) (w : AutomorphicTensorProduct.Pl K) : letI := (incl h).toAlgebra; und h w = w.under (𝓞 F) :=
  (AutomorphicTensorProduct.placeBelow_eq_iff₃ h w _).2 rfl
theorem fd_deg (h : F ≤ K) (w : AutomorphicTensorProduct.Pl K) : letI := (incl h).toAlgebra; fd h w = w.asIdeal.inertiaDeg (𝓞 F) := by
  letI := (incl h).toAlgebra
  unfold fd
  rw [placeBelow_under]
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have e2 := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 F) (w.under (𝓞 F)).asIdeal w.asIdeal
  have q1 : 1 < Ideal.absNorm (w.under (𝓞 F)).asIdeal := by
    have a := (w.under (𝓞 F)).ne_bot
    have b := (w.under (𝓞 F)).isPrime.ne_top
    have c : Ideal.absNorm (w.under (𝓞 F)).asIdeal ≠ 0 := fun h => a (Ideal.absNorm_eq_zero_iff.1 h)
    have d : Ideal.absNorm (w.under (𝓞 F)).asIdeal ≠ 1 := fun h => b (Ideal.absNorm_eq_one_iff.1 h)
    omega
  rw [← e2]
  exact Nat.log_pow q1 _
theorem eventually_place_under (h : F ≤ K) (p : AutomorphicTensorProduct.Pl F → Prop) (hp : ∀ᶠ v in cofinite, p v) : ∀ᶠ w in cofinite, p (und h w) := by
  letI := (incl h).toAlgebra
  exact (AutomorphicRepComparison.SatakeInductionRestriction.up_ev (F := F) (K := K) p hp).mono fun w e => by rw [placeBelow_under]; exact e
theorem res_at (h : F ≤ K) (ρ : UC F) (S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K) (H : ResFin h (cuspidalLocalParameters ρ) (isobaricLocalParameters S)) (w : AutomorphicTensorProduct.Pl K)
    (u : Unr ((cuspidalLocalParameters ρ).fin (und h w))) :
    Unr ((isobaricLocalParameters S).fin w) ∧ sat ((isobaricLocalParameters S).fin w) = (sat ((cuspidalLocalParameters ρ).fin (und h w))).map (· ^ fd h w) := by
  letI := (incl h).toAlgebra
  have hi : RamanujanSelberg.Inc F K := fun x => rfl
  rw [fd_deg h w]
  rw [placeBelow_under h w] at u ⊢
  obtain ⟨ov, h2⟩ := RamanujanSelberg.unramifiedParameterRestriction_holds F K h hi w
  rw [H _ _ ov]
  exact h2 _ u
end
section
variable {k : Fld} [NumberField k]
theorem sa_sat (kit : AutomorphicHypotheses) (π : UC k) (v : AutomorphicTensorProduct.Pl k) (s : RamanujanSelberg.sph π v) : sa π v = sat ((cuspidalLocalParameters π).fin v) :=
  ((AutomorphicRepComparison.IsModerateCuspFunction.par_sph kit.sch π.1.2 v).2 s).symm
theorem unr_of (kit : AutomorphicHypotheses) (π : UC k) (v : AutomorphicTensorProduct.Pl k) (s : RamanujanSelberg.sph π v) : Unr ((cuspidalLocalParameters π).fin v) :=
  (AutomorphicRepComparison.IsModerateCuspFunction.par_sph kit.sch π.1.2 v).1.1 s
theorem sph_ev (π : UC k) : ∀ᶠ v in cofinite, RamanujanSelberg.sph π v := ((CyclicBaseChange.A.plK' k).2.2 π).1
theorem satake_isobaric_eq_satake_reciprocity (kit : AutomorphicHypotheses) (S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k) (uS : TotallyRealAndCMFunctoriality.Unitary S) (v : AutomorphicTensorProduct.Pl k) (hs : ∀ p ∈ S, RamanujanSelberg.sph p.1 v) :
    saI (S.map Prod.fst) v = sat ((isobaricLocalParameters S).fin v) := by
  have e : (isobaricLocalParameters S).fin v = S.bind fun p => (cuspidalLocalParameters p.1).fin v :=
    Multiset.bind_congr fun p hp => by simp [SymmetricPowerDeduction.Loc.shift, uS p hp]
  rw [e, saI, Multiset.bind_map]
  refine Eq.trans ?_ (Multiset.map_bind _ _ _).symm
  exact Multiset.bind_congr fun p hp => sa_sat kit p.1 v (hs p hp)
theorem eventually_forall_spherical (S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k) : ∀ᶠ v in cofinite, ∀ p ∈ S, RamanujanSelberg.sph p.1 v :=
  (CyclicBaseChange.A.TensorSquareMultisets.eventually_spherical_cofinite CyclicBaseChange.A.plK' (S.map Prod.fst)).mono fun v h p hp => h p.1 (Multiset.mem_map_of_mem _ hp)
theorem temperedAE_of_tempered₂ (kit : AutomorphicHypotheses) (π : UC k) (hT : CyclicBaseChange.A.Tm {π}) : TotallyRealAndCMFunctoriality.IsTemperedAlmostEverywhere π := by
  filter_upwards [sph_ev π, (CyclicBaseChange.A.TensorSquareMultisets.tempered_singleton_iff₂ π).1 hT] with v s t a ha
  have u := unr_of kit π v s
  have e := sa_sat kit π v s
  exact AutomorphicRepComparison.ParameterExponents.unr_zero (WeilDeligneTheory.ptV k v) _ u (fun z hz => t z (e ▸ hz)) a (by rw [AutomorphicRepresentationsGL.Lc.sup_unr u]; exact ha)
end
theorem wbc (kit : AutomorphicHypotheses) (kd : AdmissibleModelClauses) : WeakBaseChangeAdmissible := by
  intro F K _ _ h aF aK ρ
  obtain ⟨S, uS, hR, -⟩ := kd.c6 F K h aF aK ρ
  refine ⟨S.map Prod.fst, ?_⟩
  filter_upwards [eventually_forall_spherical S, eventually_place_under h _ (sph_ev ρ)] with w a b
  rw [satake_isobaric_eq_satake_reciprocity kit S uS w a, (res_at h ρ S hR w (unr_of kit ρ _ b)).2, sa_sat kit ρ _ b]
theorem weakTensorProductAdmissible_of_hypotheses (kit : AutomorphicHypotheses) (kd : AdmissibleModelClauses) : WeakTensorProductAdmissible := by
  intro k _ hk π π' hT
  obtain ⟨S, -, -, -, hS⟩ := kd.c2 k hk π π'
  obtain ⟨uS, hI⟩ := hS (.inl (temperedAE_of_tempered₂ kit π hT))
  refine ⟨S.map Prod.fst, ?_⟩
  filter_upwards [eventually_forall_spherical S, sph_ev π, sph_ev π'] with v a b c
  rw [satake_isobaric_eq_satake_reciprocity kit S uS v a, hI.1 v, (AutomorphicRepComparison.SatakeTensorSymmetric.tenAt _ (unr_of kit π v b) (unr_of kit π' v c)).2, sa_sat kit π v b, sa_sat kit π' v c]
  rfl
end WeakBaseChange₃
end CompletedLFunctionTheory
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CompletedLFunctionTheory
namespace WeakBaseChange₃
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
open ArtinSatoTate (sa saI pr)
open CyclicBaseChange.A
open CyclicBaseChange.A.TemperedFormProduct (tens_card tens_sum eventually_norm_satake_eq_one_of_mem)
open CyclicBaseChange.A.TensorSquareMultisets
theorem a1k (fs : FSa) (te : WeakTensorProductAdmissible) (ip : TemperedTraceOrthogonality) (du : Dua) (mb : DirichletMeanRules₂) (pk : PlK) : RankThreeTensorConstituent := fun k _ hk π Y X h3 hT hX hY => by
  obtain ⟨hp, h1, hU⟩ := pk k
  obtain ⟨D1, -, D3, D4, -⟩ := du k
  obtain ⟨π', -, s', -⟩ := D1 π
  have R := mb _ _ hp
  have tD : Tm {π'} := tempered_of_satake_inv pk π π' s' hT
  obtain ⟨Z, hZ⟩ := te k hk π π' hT
  have tZ : Tm Z := by
    filter_upwards [hZ, (tempered_singleton_iff₂ π).1 hT, (tempered_singleton_iff₂ π').1 tD] with v a b c
    rw [a]
    exact tens_unit b c
  have uπ := (tempered_singleton_iff₂ π).1 hT
  have G : ∀ᶠ v in cofinite, RamanujanSelberg.sph π v ∧ (∀ a ∈ sa π v, ‖a‖ = 1) ∧ saI X v = AutomorphicTensorProduct.tens (sa π v) (sa π v) ∧
      (sa Y v = (sa π v).map fun a => (sa π v).prod * a⁻¹) ∧ saI Z v = AutomorphicTensorProduct.tens (sa π v) ((sa π v).map (·⁻¹)) := by
    filter_upwards [(hU π).1, uπ, hX, hY, hZ] with v a b c d e
    exact ⟨a, b, c, d, by rw [e, (s' v).2 a]⟩
  have tX : Tm X := G.mono fun v g => by rw [g.2.2.1]; exact tens_unit g.2.1 g.2.1
  have tY : Tm {Y} := (tempered_singleton_iff₂ Y).2 (G.mono fun v g => by rw [g.2.2.2.1]; exact r_unit g.2.1)
  have G' : ∀ᶠ v in cofinite, tr X v = (sa π v).sum * (sa π v).sum ∧ tr Z v = (sa π v).sum * conj (sa π v).sum ∧
      p2 Z v = (tr X v - 2 * tr {Y} v) * conj (tr X v - 2 * tr {Y} v) := G.mono fun v g => by
    obtain ⟨g1, g2, g3, g4, zt⟩ := g
    have a : tr X v = (sa π v).sum * (sa π v).sum := by rw [tr, g3, tens_sum]
    have b : tr Z v = (sa π v).sum * conj (sa π v).sum := by rw [tr, zt, tens_sum, sum_inv _ g2]
    have c : p2 {π} v = tr X v - 2 * tr {Y} v := by
      rw [a, tr_one, g4, p2, isobaricSatake_singleton₅, sum_sq_eq_of_card_eq_three _ (by rw [((hU π).2 v g1).2.1, h3]) ((hU π).2 v g1).2.2]
      ring
    refine ⟨a, b, ?_⟩
    rw [← c, p2, zt, sq_tens, p2, isobaricSatake_singleton₅, Multiset.map_map]
    congr 1
    have : ((sa π v).map ((· ^ 2) ∘ (·⁻¹))) = ((sa π v).map (· ^ 2)).map (·⁻¹) := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun x _ => by simp
    rw [this, sum_inv]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    simp [g2 y hy]
  have hXZ : pr X X = pr Z Z := inner_multiplicity_congr_of_trace_eq ip mb pk tX tX tZ tZ (G'.mono fun v g => by
    rw [g.1, g.2.1]
    simp only [map_mul, Complex.conj_conj]
    ring)
  obtain ⟨χ, uχ, hχ⟩ := D4 (UC.one k) D3.2.2
  have hc : ∀ᶠ v in cofinite, cx χ v = 1 := hχ.mono fun v e => by
    rw [(D3.1 v).2] at e
    exact (Multiset.singleton_inj.1 e).symm
  have hε : ∀ ρ, ∃ ε : ℤ, ρ ∈ Z → HasPlaceMean (fun v => p2 {ρ} v * cx χ v) ε ∧ ε ≤ 1 := fun ρ => by
    by_cases h : ρ ∈ Z
    · obtain ⟨ε, m, a, b⟩ := fs k hk ρ χ ((tempered_singleton_iff₂ ρ).2 (eventually_norm_satake_eq_one_of_mem tZ h)) uχ
      refine ⟨ε, fun _ => ⟨m, ?_⟩⟩
      by_cases s : IsTwistedSelfDual ρ (cx χ)
      · rcases a s with rfl | rfl <;> simp
      · rw [b s]; simp
    · exact ⟨0, fun h' => (h h').elim⟩
  choose ε hε using hε
  have bd : ∀ ρ ∈ Z, Bdd (fun v => p2 {ρ} v * cx χ v) := fun ρ h => by
    obtain ⟨C, hC⟩ := bdd_f pk ρ (eventually_norm_satake_eq_one_of_mem tZ h) (· ^ 2) (fun x e => by simp [e])
    exact ⟨C, (hC.and hc).mono fun v e => by simpa [p2, isobaricSatake_singleton₅, e.2] using e.1⟩
  have MZ := R.2.2.2.2.2.2.1 (UC k) Z (fun ρ v => p2 {ρ} v * cx χ v) (fun ρ => (ε ρ : ℂ)) fun ρ h => ⟨bd ρ h, (hε ρ h).1⟩
  have MZ' : HasPlaceMean (fun v => (tr X v - 2 * tr {Y} v) * conj (tr X v - 2 * tr {Y} v)) (Z.map fun ρ => (ε ρ : ℂ)).sum :=
    R.1 _ _ _ (by
      filter_upwards [G', hc] with v g c
      simp only [c, mul_one]
      rw [← p2_bind]
      exact g.2.2) MZ
  have E := R.2.2.2.2.1 _ _ _ (sq_mean ip mb pk tX tY) MZ'
  rw [pr_singleton_left, pr_singleton_right, pr_singleton_left, Multiset.count_singleton_self] at E
  have E' : (pr X X : ℤ) + -2 * (X.count Y : ℤ) + (-2 * (X.count Y : ℤ) + 4 * 1) = (Z.map ε).sum := by
    have : (((Z.map ε).sum : ℤ) : ℂ) = (Z.map fun ρ => (ε ρ : ℂ)).sum := by
      rw [Int.cast_multiset_sum, Multiset.map_map]
      rfl
    rw [← this] at E
    exact_mod_cast E
  have L : (Z.map ε).sum ≤ Multiset.card Z := by
    have := Multiset.sum_le_card_nsmul (Z.map ε) 1 fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      exact (hε y hy).2
    simpa using this
  have C := card_le_pr' Z
  have : 0 < X.count Y := by omega
  exact Multiset.count_pos.1 this
end WeakBaseChange₃
end CompletedLFunctionTheory
end
end
section
namespace CompletedLFunctionTheory
theorem wT : WeakTransfersAdmissible := fun kit kd => ⟨WeakBaseChange₃.wbc kit kd, WeakBaseChange₃.weakTensorProductAdmissible_of_hypotheses kit kd⟩
theorem a1y : A1y := fun fs te => WeakBaseChange₃.a1k fs te CyclicBaseChange.A.ip' CyclicBaseChange.A.dual_cusp_form_properties CyclicBaseChange.A.meanB CyclicBaseChange.A.plK'
end CompletedLFunctionTheory
end
