import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.HeckeEquivariance
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.AdelicIdentification
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.FormTransportHeckeEquivariance
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open ArtinGaloisProofs.DeterminantTwistForms

section zdir
variable {B : Base} {D : Datum B} {j : DworkFamily.St.Qb →+* ℂ}

def Y0 (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) : RealLieAlgebraCoordinates D j := fun _ a b => if a = b then 1 else 0

theorem Y0_eq_one (τ : D.K →+* ℂ) (h : Phi D j τ) : Matrix.of (Y0 D j ⟨τ, h⟩) = 1 := by
  ext a b; simp [Y0, Matrix.one_apply]

theorem rl_Y0_eq_centralDirection (τ : D.K →+* ℂ) : rl D j (Y0 D j) τ = zV D j τ := by
  by_cases h : Phi D j τ
  · rw [ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_of_mem D j _ τ h, Y0_eq_one, zV, if_pos h]
  · rw [ArtinGaloisProofs.DeRhamAugmentation₂.rl_of_not_phi_eq_neg_conjTranspose D j _ τ h, Y0_eq_one, zV, if_neg h, Matrix.conjTranspose_one]

theorem firstComponent_centralVector : Y1 D j (zV D j) = Y0 D j := by
  funext τ a b
  have h : ¬ Phi D j (cj D τ.1) := fun h => ArtinGaloisProofs.DeRhamAugmentation₂.not_both D j _ τ.2 h
  simp only [Y1, zV, if_pos τ.2, if_neg h, Y0]
  by_cases e : a = b <;> simp [e]

theorem secondComponent_centralVector : Y2 D j (zV D j) = 0 := by
  funext τ a b
  have h : ¬ Phi D j (cj D τ.1) := fun h => ArtinGaloisProofs.DeRhamAugmentation₂.not_both D j _ τ.2 h
  simp [Y2, zV, if_pos τ.2, if_neg h]

theorem dC_zV_eq_dR_Y0 (F : RamanujanSelberg.G D.K D.N → ℂ) (x : RamanujanSelberg.G D.K D.N) : dC D j F (zV D j) x = rightDerivative₃ D j F (Y0 D j) x := by
  unfold ArtinGalois.HarmonicFormComparison.dC ArtinGalois.HarmonicFormComparison.rightDerivative₃
  rw [firstComponent_centralVector, secondComponent_centralVector, map_zero, mul_zero, add_zero]

theorem bracket_centralVector (Z : ComplexLieAlgebraCoordinates D) : complexLieBracket D (zV D j) Z = 0 := by
  funext τ
  simp only [complexLieBracket, zV]
  split_ifs <;> simp

theorem ex_add (s t : ℝ) (Y : RealLieAlgebraCoordinates D j) : ex D j ((s + t) • Y) = ex D j (s • Y) * ex D j (t • Y) := by
  apply ArtinGaloisProofs.DeRhamAugmentation₂.eq_of_finitePart_twistedCoordHom D j
  · rw [map_mul, ArtinGaloisProofs.DeRhamAugmentation₂.finitePart_archExp, ArtinGaloisProofs.DeRhamAugmentation₂.finitePart_archExp, ArtinGaloisProofs.DeRhamAugmentation₂.finitePart_archExp, mul_one]
  · intro τ _
    rw [← ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ← ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_mul, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom,
      ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom_ex, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom_ex, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom_ex]
    refine Units.ext ?_
    rw [Units.val_mul, ArtinGaloisProofs.DeRhamAugmentation₂.coe_eU_eq_exp, ArtinGaloisProofs.DeRhamAugmentation₂.coe_eU_eq_exp, ArtinGaloisProofs.DeRhamAugmentation₂.coe_eU_eq_exp, ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_smul, ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_smul,
      ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_smul, Complex.ofReal_add, add_smul]
    exact NormedSpace.exp_add_of_commute (((Commute.refl (rl D j Y τ)).smul_left _).smul_right _)

variable {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
  {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} {wt : (D.K →+* ℂ) → Fin D.N → ℤ}

def aw (wt : (D.K →+* ℂ) → Fin D.N → ℤ) : ℤ :=
  ∑ i : AutomorphicRepresentationsGL.CP D.K, ((∑ k, wt (AutomorphicRepresentationsGL.coE i) k) + ∑ k, wt (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) k)

theorem derivedRep_centralVector (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) (w : V) (ℓ : Module.Dual ℂ V) :
    dRho D ρi (zV D j) w ℓ = (aw wt : ℂ) * ℓ w := by
  obtain ⟨L, hL⟩ := ArtinGaloisProofs.DeRhamAugmentation₂.dRho_lin hE w ℓ
  obtain ⟨h1, h2⟩ := hL (zV D j)
  rw [h1]
  refine h2.unique ?_
  have e : ∀ t : ℝ, ℓ (ρi (fun τ => eU D ((t : ℂ) • zV D j τ)) w) = Complex.exp ((aw wt : ℂ) * t) * ℓ w := by
    intro t
    have hk : ∀ τ, (eU D ((t : ℂ) • zV D j τ)).val =
        (if Phi D j τ then ((Real.exp t : ℝ) : ℂ) else ((Real.exp t : ℝ) : ℂ)⁻¹) • (1 : Matrix (Fin D.N) (Fin D.N) ℂ) := by
      intro τ
      rw [ArtinGaloisProofs.DeRhamAugmentation₂.coe_eU_eq_exp]
      unfold zV
      split_ifs
      · rw [exp_smul_one, Complex.ofReal_exp]
      · rw [smul_neg, ← neg_smul, exp_smul_one, Complex.exp_neg, Complex.ofReal_exp]
    rw [rho_scal hwt hE (fun _ => Real.exp t) (fun _ => Real.exp_pos t) w ℓ _ hk]
    congr 1
    rw [WeightScalarValue, aw, Int.cast_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_add₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'), Complex.exp_int_mul, Complex.ofReal_exp]
  rw [funext e]
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (aw wt : ℂ)).cexp.mul_const (ℓ w)

theorem dC_zero_fun₂ (x : RamanujanSelberg.G D.K D.N) (Z : ComplexLieAlgebraCoordinates D) : dC D j (fun _ => (0 : ℂ)) Z x = 0 := by
  unfold ArtinGalois.HarmonicFormComparison.dC ArtinGalois.HarmonicFormComparison.rightDerivative₃
  simp

theorem form_mul_ex_smul_Y0_eq_exp_mul (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) {U : Subgroup (FiniteAdelicGL₁₁ D)}
    {d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)} (hd : IsChevalleyEilenbergOnForms D j ρi U d) {i : ℕ} (ω : Om D j ρi U i) (h0 : d i ω = 0)
    (hh : ∀ (X : Fin i → ComplexLieAlgebraCoordinates D) m (c : ℂ), X m = c • zV D j → (ω : Alt D V i) X = 0)
    (X : Fin i → ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) (t : ℝ) :
    ℓ ((ω : Alt D V i) X (x * ex D j (t • Y0 D j))) = Complex.exp (-((aw wt : ℂ) * t)) * ℓ ((ω : Alt D V i) X x) := by
  have key : ∀ y, rightDerivative₃ D j (fun y => ℓ ((ω : Alt D V i) X y)) (Y0 D j) y = -((aw wt : ℂ) * ℓ ((ω : Alt D V i) X y)) := by
    intro y
    have h := hd i ω (Fin.cons (zV D j) X) y ℓ
    rw [h0] at h
    have hp : chevalleyEilenbergPairTerm D i (ω : Alt D V i) (Fin.cons (zV D j) X) y = 0 := by
      cases i with
      | zero => rfl
      | succ k =>
        show (∑ a : Fin (k + 2), ∑ m : Fin (k + 2), _) = (0 : V)
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun m _ => ?_
        split_ifs with ham
        · rcases eq_or_ne a 0 with rfl | ha
          · rw [Fin.cons_zero, bracket_centralVector]
            rw [(ω : Alt D V (k + 1)).map_coord_zero (0 : Fin (k + 1)) (by simp)]
            simp
          · cases k with
            | zero =>
              exfalso
              have := Fin.pos_of_ne_zero ha
              have := m.isLt
              simp only [Fin.lt_def, Fin.val_zero] at *
              omega
            | succ k' =>
              rw [hh _ (1 : Fin (k' + 2)) 1 ?_]
              · simp
              · rw [one_smul]
                show Fin.cons _ _ (Fin.succ (0 : Fin (k' + 1))) = _
                rw [Fin.cons_succ]
                have e1 : (⟨(m : ℕ) - 1, by omega⟩ : Fin (k' + 2)).succAbove 0 = 0 :=
                  Fin.succAbove_ne_zero_zero (by
                    intro e
                    have := congrArg Fin.val e
                    simp only [Fin.val_zero] at this
                    have := Fin.pos_of_ne_zero ha
                    simp only [Fin.lt_def, Fin.val_zero] at *
                    omega)
                show (Fin.cons (zV D j) X : Fin (k' + 3) → ComplexLieAlgebraCoordinates D) (a.succAbove (Fin.succAbove _ 0)) = _
                rw [e1, Fin.succAbove_ne_zero_zero ha, Fin.cons_zero]
        · rfl
    simp only [diagonalChevalleyEilenbergValue, hp, map_zero, add_zero, Fin.sum_univ_succ] at h
    have hz : ∀ m : Fin i, (ω : Alt D V i) (Fin.removeNth m.succ (Fin.cons (zV D j) X : Fin (i + 1) → ComplexLieAlgebraCoordinates D)) = 0 := by
      intro m
      cases i with
      | zero => exact m.elim0
      | succ k =>
        refine hh _ 0 1 ?_
        rw [one_smul]
        show (Fin.cons (zV D j) X : Fin (k + 2) → ComplexLieAlgebraCoordinates D) (m.succ.succAbove 0) = _
        rw [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero m), Fin.cons_zero]
    simp only [hz, Pi.zero_apply, map_zero, dC_zero_fun₂] at h
    have hz2 : ∀ m : Fin i, dRho D ρi ((Fin.cons (zV D j) X : Fin (i + 1) → ComplexLieAlgebraCoordinates D) m.succ) (0 : V) ℓ = 0 := fun m => by
      simp [dRho]
    simp only [hz2, add_zero, mul_zero, Finset.sum_const_zero, Fin.val_zero, pow_zero, one_mul,
      Fin.removeNth_zero, Fin.tail_cons, Fin.cons_zero, dC_zV_eq_dR_Y0, derivedRep_centralVector hwt hE] at h
    simp at h
    linear_combination -h
  let F : ℝ → ℂ := fun t => ℓ ((ω : Alt D V i) X (x * ex D j (t • Y0 D j)))
  have hF : ∀ t, HasDerivAt F (-((aw wt : ℂ) * F t)) t := by
    intro t
    have h := hasDerivAt_right_exp_curve_of_smooth (ω.2.2.1 X ℓ) (Y0 D j) (x * ex D j (t • Y0 D j))
    rw [key] at h
    have h' : HasDerivAt (fun u : ℝ => F (t + u)) (-((aw wt : ℂ) * F t)) 0 := by
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      simp only [F, mul_assoc, ← ex_add]
    simpa using HasDerivAt.comp_sub_const (f := fun u : ℝ => F (t + u)) t t (by simpa using h')
  have hG : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F t * Complex.exp ((aw wt : ℂ) * t)) 0 t := by
    intro t
    refine ((hF t).mul ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (aw wt : ℂ)).cexp).congr_deriv ?_
    simp; ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt) (fun t => (hG t).deriv) t 0
  have e0 : ex D j ((0 : ℝ) • Y0 D j) = 1 := mul_left_cancel (a := ex D j ((0 : ℝ) • Y0 D j))
    (by rw [← ex_add, add_zero, mul_one])
  simp only [F, e0, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hc
  rw [← hc, Complex.exp_neg]
  field_simp

end zdir

section pin
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A} {j : DworkFamily.St.Qb →+* ℂ}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}
  {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
  {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} {wt : (D.K →+* ℂ) → Fin D.N → ℤ}

theorem sum_emb (F : (D.K →+* ℂ) → ℝ) :
    ∑ τ, F τ = ∑ i : AutomorphicRepresentationsGL.CP D.K, (F (AutomorphicRepresentationsGL.coE i) + F (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun τ => plQ τ) F]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (Finset.univ.filter fun τ : D.K →+* ℂ => plQ τ = i) = {AutomorphicRepresentationsGL.coE i, ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)} := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro e
      have e' : InfinitePlace.mk τ = InfinitePlace.mk (AutomorphicRepresentationsGL.coE i) :=
        (congrArg Subtype.val e).trans (InfinitePlace.mk_embedding i.1).symm
      rcases InfinitePlace.mk_eq_iff.1 e' with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [← h]; exact (star_star τ).symm)
    · rintro (rfl | rfl)
      · exact Subtype.ext (InfinitePlace.mk_embedding i.1)
      · exact Subtype.ext ((InfinitePlace.mk_conjugate_eq _).trans (InfinitePlace.mk_embedding i.1))
  rw [h, Finset.sum_pair (fun e => ?_)]
  exact (InfinitePlace.isComplex_iff.1 i.2) e.symm

theorem aw_eq_rank_mul_card_mul_exponent (ha : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)) :
    (aw wt : ℝ) = (M.n + 1 : ℕ) * Fintype.card (AutomorphicRepresentationsGL.CP D.K) * M.l.ex := by
  have e : ∀ τ, ∑ k, (M.l.a τ k : ℝ) = ((∑ k, wt τ k : ℤ) : ℝ) := fun τ => by
    push_cast
    simp only [ha]
    exact Fintype.sum_equiv (finCongr M.hN.symm) _ _ fun k => rfl
  have hs : (aw wt : ℝ) = ∑ τ, ∑ k, (M.l.a τ k : ℝ) := by
    rw [sum_emb]
    simp only [e, aw]
    push_cast
    rfl
  have hne : ((M.n + 1 : ℕ) : ℝ) * Fintype.card (AutomorphicRepresentationsGL.CP D.K) ≠ 0 := by
    have : Nonempty (AutomorphicRepresentationsGL.CP D.K) := ⟨⟨Classical.arbitrary _, IsTotallyComplex.isComplex _⟩⟩
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rw [hs, ArtinGalois.RCt.WeightWithModels.ex, mul_div_cancel₀ _ hne]

theorem pin (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) (ha : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k))
    (hI : IsStandardIdentification j M ι) (ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)) (Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D)
    (tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ) (s : ℝ)
    (htw : ∀ x, tw x = (((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm x))) ^ s : ℝ) : ℂ))
    {U : Subgroup (FiniteAdelicGL₁₁ D)} {d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)} (hd : IsChevalleyEilenbergOnForms D j ρi U d) {i : ℕ}
    (ω : Om D j ρi U i) (h0 : d i ω = 0)
    (hh : ∀ (X : Fin i → ComplexLieAlgebraCoordinates D) m (c : ℂ), X m = c • zV D j → (ω : Alt D V i) X = 0)
    (hF : AutomorphicCohomology.IsEquivariantForm M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (TfQ M ι ev Yf tw i ω))
    (hne : TfQ M ι ev Yf tw i ω ≠ 0) : s = M.l.ex / 2 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hx
  set L := Real.log 2 with hL
  set zc : AutomorphicRepresentationsGL.GA D.K (Fin (M.n + 1)) := AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI L) with hzc
  set E := ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n with hEd
  set g := E zc with hg
  have h2 : g.2 = 1 := by
    refine (congrArg (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm ?_).trans (map_one (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm)
    exact map_one (Matrix.GeneralLinearGroup.scalar (Fin (M.n + 1)))
  have hmem : g ∈ M.u.Γ := ⟨zc, Subgroup.mem_sup_right (Subgroup.mem_zpowers _), rfl⟩
  have hcomm : g * x = x * g := by
    rw [← E.apply_symm_apply x, hg, ← map_mul, ← map_mul, hzc, ArtinGaloisProofs.StandardAdelicIdentification.scA_mul_comm]
  have hi : ι g = ex D j (L • Y0 D j) := by
    rw [show g = (g.1, 1) from Prod.ext rfl h2]
    refine iota_ex hI _ _ fun τ hτ => ?_
    obtain ⟨sg, hsg⟩ := hI.inf
    have hgp : g.1 (plQ τ) = scale₃ (eu (L : ℂ)) := by
      rw [← ArtinGaloisProofs.StandardAdelicIdentification.eH_symm_archimedean_component M.n g (plQ τ), hg, E.symm_apply_apply]
      show scale₃ ((AutomorphicRepresentationsGL.aI L : AutomorphicRepresentationsGL.IdeleGroup₃ D.K).1.2 (plQ τ)) = scale₃ (eu (L : ℂ))
      exact congrArg scale₃ (Units.ext rfl)
    have h1 := hsg g.1 τ hτ
    rw [hgp, map_scalar_eq, show Units.map ((starRingEnd ℂ : ℂ →+* ℂ) : ℂ →* ℂ) (eu (L : ℂ)) = eu (L : ℂ) from
      Units.ext (by simp [eu, ← Complex.exp_conj]), ite_self] at h1
    refine (ArtinGaloisProofs.StandardAdelicIdentification.cE M.hN ℂ).injective (h1.trans (Units.ext ?_))
    show _ = Matrix.reindex (finCongr M.hN) (finCongr M.hN) (eU D _).val
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.coe_eU_eq_exp, ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_smul, rl_Y0_eq_centralDirection, zV, if_pos hτ, exp_smul_one, scalar_val₂]
    ext a b
    simp [eu, Matrix.one_apply]
  have hc := congrFun (hF.inv g hmem x) p
  rw [hcomm] at hc
  have hk : p.1.card = i := by
    by_contra hk
    exact hp (show (if h : p.1.card = i then _ else (0 : ℂ)) = 0 from dif_neg hk)
  have hval : TfQ M ι ev Yf tw i ω (x * g) p =
      ((Real.exp (((AutomorphicRepresentationsGL.dK D.K : ℝ) * L * (M.n + 1 : ℕ)) * s) * Real.exp (-((aw wt : ℝ) * L)) : ℝ) : ℂ) *
        TfQ M ι ev Yf tw i ω x p := by
    show (if h : p.1.card = i then _ else _) = _ * (if h : p.1.card = i then _ else _)
    rw [dif_pos hk, dif_pos hk, map_mul, hi]
    have e1 := form_mul_ex_smul_Y0_eq_exp_mul hwt hE hd ω h0 hh (fun m => Yf (p.1.orderEmbOfFin hk m))
      ((LinearMap.proj p.2).comp ev) (ι x) L
    simp only [LinearMap.comp_apply, LinearMap.proj_apply] at e1
    rw [e1, htw, htw, map_mul, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃, hg, E.symm_apply_apply, hzc, AutomorphicRepresentationsGL.adelicDet_adelicScalar, Fintype.card_fin,
      ← AutomorphicRepresentationsGL.aI_nat_mul_eq_pow, AutomorphicRepresentationsGL.ideleNorm_archimedeanScalar, Real.mul_rpow (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le (Real.exp_pos _).le, ← Real.exp_mul]
    push_cast
    ring_nf
  rw [hval] at hc
  have h3 : Real.exp (((AutomorphicRepresentationsGL.dK D.K : ℝ) * L * (M.n + 1 : ℕ)) * s) * Real.exp (-((aw wt : ℝ) * L)) = 1 := by
    exact_mod_cast mul_right_cancel₀ hp (hc.trans (one_mul _).symm)
  rw [← Real.exp_add, Real.exp_eq_one_iff, aw_eq_rank_mul_card_mul_exponent ha] at h3
  have hdg : (AutomorphicRepresentationsGL.dK D.K : ℝ) = 2 * Fintype.card (AutomorphicRepresentationsGL.CP D.K) := by
    have : IsEmpty (AutomorphicRepresentationsGL.RP D.K) :=
      ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) w.2⟩
    simp [AutomorphicRepresentationsGL.dK]
  rw [hdg] at h3
  have : Nonempty (AutomorphicRepresentationsGL.CP D.K) := ⟨⟨Classical.arbitrary _, IsTotallyComplex.isComplex _⟩⟩
  have hne' : (Fintype.card (AutomorphicRepresentationsGL.CP D.K) : ℝ) * (M.n + 1 : ℕ) * L ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)))
      (ne_of_gt (Real.log_pos one_lt_two))
  have h4 : (Fintype.card (AutomorphicRepresentationsGL.CP D.K) : ℝ) * (M.n + 1 : ℕ) * L * (2 * s - M.l.ex) = 0 := by linear_combination h3
  linarith [(mul_eq_zero.1 h4).resolve_left hne']

end pin
end ArtinGaloisProofs.FormTransportHeckeEquivariance
