import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.LineCuspVectors

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology Matrix Module AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃ AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (Eig EigBasis Eqv GaussField₂ Hol IsHolomorphicOverRadius IsEig KK Split ThetaConnection Tors beta chi dZ dd es expSeries_add₅ expSeries_zero₅ form onS onZ
  shift toV val)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (exponentialProperties independentEigensectionFamily y_rad cusp_vectors_linearIndependent powerSeriesSaturation shiftedSectionSpan eigenDefectOperator differentialLinearMap rad_normal₂)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint res ConvergesOnOpenPolydisc₂)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC CC' : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] [NontriviallyNormedField CC'] [IsUltrametricDist CC']
  [CompleteSpace CC'] [CharZero CC'] [IsAlgClosed CC'] {h R n : ℕ} {io : ℂ_[p] →+* CC} (φ : CC →+* CC')
  {β : (Fin h → ℤ_[p]) → CC}

theorem exists_preimage_of_pow_eq_one {N : ℕ} (hN : N ≠ 0) {t : CC'} (ht : t ^ N = 1) : ∃ w, φ w = t := by
  have : NeZero N := ⟨hN⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot CC N
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective φ.injective).eq_pow_of_pow_eq_one ht
  exact ⟨ζ ^ i, by rw [map_pow, hi]⟩

theorem exists_tors_addChar_map_eq {ψ' : AddChar (Fin h → ℤ_[p]) CC'} (hψ : Tors (fun a => φ (β a)) ψ') :
    ∃ ψ : AddChar (Fin h → ℤ_[p]) CC, Tors β ψ ∧ ∀ a, φ (ψ a) = ψ' a := by
  obtain ⟨⟨m, hm⟩, h0⟩ := hψ
  choose f hf using fun a => exists_preimage_of_pow_eq_one φ (pow_ne_zero m (Fact.out : p.Prime).ne_zero) (hm a)
  refine ⟨⟨f, φ.injective (by rw [hf, map_one, AddChar.map_zero_eq_one]),
    fun a b => φ.injective (by rw [map_mul, hf, hf, hf, AddChar.map_add_eq_mul])⟩,
    ⟨⟨m, fun a => φ.injective ?_⟩, fun a ha => φ.injective ?_⟩, hf⟩
  · show φ (f a ^ p ^ m) = φ 1
    rw [map_pow, map_one, hf, hm]
  · show φ (f a) = φ 1
    rw [map_one, hf, h0 a (by simp only [ha, map_zero])]

theorem lin_comp_ringHom (hL : Lin io β) : Lin (φ.comp io) fun a => φ (β a) := W72.U.lin_comp_ringHom₂ φ (fun _ => rfl) hL

theorem val_map_eq_map_val (hio : ∀ a, ‖io a‖ = ‖a‖) (hφ : ∀ a, ‖φ a‖ = ‖a‖) (hL : Lin io β)
    {ψ' : AddChar (Fin h → ℤ_[p]) CC'} (h' : Tors (fun a => φ (β a)) ψ') {ψ : AddChar (Fin h → ℤ_[p]) CC}
    (h1 : Tors β ψ) (e : ∀ a, φ (ψ a) = ψ' a) {f : PowerSeries CC} (hf : Hol β f) :
    val (fun a => φ (β a)) ψ' (PowerSeries.map φ f) = φ (val β ψ f) := by
  obtain ⟨r1, a1⟩ := ((discFunctionProperties_holds₃ p CC io h β hio hL).2.1 ψ h1).2.1 f hf
  obtain ⟨r2, a2⟩ := ((discFunctionProperties_holds₃ p CC' (φ.comp io) h _ (fun a => (hφ _).trans (hio a)) (lin_comp_ringHom φ hL)).2.1 ψ' h').2.1
    _ (map_hol φ hφ hf)
  obtain ⟨T, g, b1, b2⟩ := hf (max 1 (max r1 r2)) (lt_max_of_lt_left one_pos)
  rw [a1 _ ((le_max_left _ _).trans (le_max_right _ _)) T g ⟨b1, b2⟩,
    a2 _ ((le_max_right _ _).trans (le_max_right 1 _)) T (fun a => PowerSeries.map φ (g a))
      ⟨by rw [b1]; simp [fieldExtension_map_es], fun a ha => by simpa [AbsoluteGrothendieck.L0.Conv, hφ] using b2 a ha⟩]
  simp only [map_sum, map_mul, e, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]

omit [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC] [IsUltrametricDist CC'] [CompleteSpace CC']
  [IsAlgClosed CC'] [CharZero CC] [CharZero CC'] in
theorem map_cycles_eq_sum_of_dotProduct_eq_zero {d : Fin R → PowerSeries CC} (hd : d ≠ 0) : ∃ e : Fin R → Fin R → PowerSeries CC,
    (∀ r, d ⬝ᵥ e r = 0) ∧ ∀ v : Fin R → PowerSeries CC', (fun r => PowerSeries.map φ (d r)) ⬝ᵥ v = 0 →
      v = ∑ r, v r • fun l => PowerSeries.map φ (e r l) := by
  classical
  obtain ⟨r1, h1⟩ := Function.ne_iff.1 hd
  obtain ⟨r0, -, h0⟩ := Finset.exists_min_image Finset.univ
    (fun r => IsDiscreteValuationRing.addVal (PowerSeries CC) (d r)) ⟨r1, Finset.mem_univ _⟩
  choose q hq using fun r => IsDiscreteValuationRing.addVal_le_iff_dvd.1 (h0 r (Finset.mem_univ r))
  have h2 : PowerSeries.map φ (d r0) ≠ 0 := fun e => h1 (by
    rw [hq r1, PowerSeries.map_injective φ φ.injective (e.trans (map_zero _).symm), zero_mul]; rfl)
  refine ⟨fun r => Pi.single r 1 - Pi.single r0 (q r), fun r => by simp [dotProduct_sub, ← hq], fun v hv => ?_⟩
  have h3 : ∑ r, v r * PowerSeries.map φ (q r) = 0 := by
    refine (mul_eq_zero.1 (Eq.trans ?_ hv)).resolve_left h2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by simp only [hq r, map_mul]; ring
  funext l
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_sub, mul_sub, Finset.sum_sub_distrib,
    Pi.single_apply, apply_ite (PowerSeries.map φ), map_one, map_zero, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp [h3]

theorem gradedMatrix_baseChange (hio : ∀ a, ‖io a‖ = ‖a‖) (hφ : ∀ a, ‖φ a‖ = ‖a‖) (hL : Lin io β)
    {T T' : Matrix (Fin R) (Fin R) (PowerSeries CC)} (hT : ∀ i j, Hol β (T i j)) {d : Fin R → PowerSeries CC}
    {ι : Type} {w : ι → Fin R → PowerSeries CC} {S : Set ι} {F : Subfield CC}
    (G : Grd F β T d (Submodule.span (PowerSeries CC) (w '' S)) T') :
    Grd ⊤ (fun a => φ (β a)) (T.map (PowerSeries.map φ)) (fun r => PowerSeries.map φ (d r))
      (Submodule.span (PowerSeries CC') ((fun i r => PowerSeries.map φ (w i r)) '' S))
      (T'.map (PowerSeries.map φ)) := by
  obtain ⟨-, g2, g3, g4, g5, x, u, i0, hE, g6, g7, g8⟩ := G
  have mv : ∀ (A : Matrix (Fin R) (Fin R) (PowerSeries CC)) (v : Fin R → PowerSeries CC),
      A.map (PowerSeries.map φ) *ᵥ (fun r => PowerSeries.map φ (v r)) = fun r => PowerSeries.map φ ((A *ᵥ v) r) :=
    fun A v => funext fun r => (RingHom.map_mulVec (PowerSeries.map φ) A v r).symm
  have dv : ∀ v : Fin R → PowerSeries CC, (fun r => PowerSeries.map φ (d r)) ⬝ᵥ (fun r => PowerSeries.map φ (v r)) =
      PowerSeries.map φ (d ⬝ᵥ v) := fun v => by simp [dotProduct]
  have sp : ∀ v ∈ Submodule.span (PowerSeries CC) (w '' S), (fun r => PowerSeries.map φ (v r)) ∈
      Submodule.span (PowerSeries CC') ((fun i r => PowerSeries.map φ (w i r)) '' S) := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨i, hi, rfl⟩ := hv; exact Submodule.subset_span ⟨i, hi, rfl⟩
    | zero => simp only [Pi.zero_apply, map_zero]; exact Submodule.zero_mem _
    | add a b _ _ h1 h2 => simp only [Pi.add_apply, map_add]; exact Submodule.add_mem _ h1 h2
    | smul c a _ h1 => simp only [Pi.smul_apply, smul_eq_mul, map_mul]; exact Submodule.smul_mem _ _ h1
  refine ⟨fun _ _ _ => trivial, fun v ⟨c, c0, hc⟩ => ?_, fun v hv => ?_, fun v => ?_, fun ψ' h' => ?_,
    _, _, i0, (eigenbasisBaseChange_holds p CC CC' io φ h R β T' x u hio hφ hL hE).1, by simp only [g6, map_zero],
    by rw [dv, g7, PowerSeries.map_X], fun i hi => by rw [dv, g8 i hi, map_zero]⟩
  · have : Submodule.span (PowerSeries CC') ((fun i r => PowerSeries.map φ (w i r)) '' S) ≤
        LinearMap.eqLocus (T'.map (PowerSeries.map φ)).mulVecLin (T.map (PowerSeries.map φ)).mulVecLin :=
      Submodule.span_le.2 (by
        rintro _ ⟨i, hi, rfl⟩
        show T'.map (PowerSeries.map φ) *ᵥ _ = T.map (PowerSeries.map φ) *ᵥ _
        rw [mv, mv, g2 _ ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span ⟨i, hi, rfl⟩⟩])
    have e : T'.map (PowerSeries.map φ) *ᵥ (c • v) = T.map (PowerSeries.map φ) *ᵥ (c • v) := this hc
    rw [mulVec_smul, mulVec_smul] at e
    exact smul_right_injective _ c0 e
  · obtain ⟨e, e1, e2⟩ := map_cycles_eq_sum_of_dotProduct_eq_zero φ (d := d) (fun e => PowerSeries.X_ne_zero (by rw [← g7, e, zero_dotProduct]))
    rw [e2 v hv, mulVec_sum, mulVec_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [mulVec_smul, mulVec_smul, ← smul_sub, mv, mv]
    refine Submodule.smul_mem _ _ ?_
    have := sp _ (g3 _ (e1 r))
    simp only [Pi.sub_apply, map_sub] at this
    exact this
  · have e : d ᵥ* T' = d ᵥ* T := funext fun j => by
      simpa only [dotProduct_mulVec, dotProduct_single, mul_one] using g4 (Pi.single j 1)
    have vm : ∀ A : Matrix (Fin R) (Fin R) (PowerSeries CC), (fun r => PowerSeries.map φ (d r)) ᵥ*
        A.map (PowerSeries.map φ) = fun r => PowerSeries.map φ ((d ᵥ* A) r) :=
      fun A => funext fun r => (RingHom.map_vecMul (PowerSeries.map φ) A d r).symm
    rw [dotProduct_mulVec, dotProduct_mulVec, vm, vm, e]
  · obtain ⟨ψ, h1, e⟩ := exists_tors_addChar_map_eq φ h'
    have k : ∀ A : Matrix (Fin R) (Fin R) (PowerSeries CC), (∀ i j, Hol β (A i j)) →
        (A.map (PowerSeries.map φ)).map (val (fun a => φ (β a)) ψ') = φ.mapMatrix (A.map (val β ψ)) :=
      fun A hA => Matrix.ext fun i j => val_map_eq_map_val φ hio hφ hL h' h1 e (hA i j)
    rw [k _ hE.1.1, k _ hT, g5 ψ h1, map_sub, ← map_pow, ← map_pow]
    congr 1 <;> ext i j <;> simp [map_ofNat]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
