import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.IsomorphismInvariance
open NumberField Filter
namespace ArtinSoluble.X.A12
open ArtinGalois.Aut ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
namespace EpsAbs
variable {F : Type} [Field F] [NumberField F] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} {f g : RamanujanSelberg.Form F} {φ η : Fam F}

theorem exists_tensor_of_rankinSelberg (o : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) (tw : ArtinGalois.LocalGlobalCompatibilityInputs.CompTw) (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (hg : Sph g.φ) (h : IsRankinSelbergFamily r f g η) :
    ∃ g φ ψ, OfForm r f φ ∧ OfForm r g ψ ∧ IsTensorFamily₃ φ ψ η := by
  obtain ⟨φ, ψ, ψ', hφ, hψ, d, t⟩ := h
  obtain ⟨g', s, -, e⟩ := (o F g hg).1
  exact ⟨g', φ, ψ', hφ, (tw a ε r L F g g' ψ ψ' hψ s).1 d e, t⟩

theorem exists_isobaric_of_ofForm (h : OfForm r f φ) : ∃ (π : AutomorphicRepresentation.Rep F f.n) (ψ : _), IsSameParameterFamily φ ψ ∧ ψ.IsIsobaricSum r (fun _ : Fin 1 => π) 0 := by
  obtain ⟨n, _, _, _⟩ := f
  obtain ⟨e, π, ψ, ⟨c, u, -⟩, h, x⟩ := h
  obtain rfl : n = φ.n := e
  refine ⟨π, ψ, x, ⟨fun _ => ψ, fun _ => ⟨c, h⟩, fun v => ⟨by simp, fun _ => 1, by simp, by simp [LocalCorrespondence.LF.nrm]⟩, fun τ => ?_⟩,
    fun _ z => by simpa using u z⟩
  exact ⟨.symm (.mk (DirectSum.linearEquivFunOnFintype ℂ _ _ ≪≫ₗ LinearEquiv.funUnique (Fin 1) ℂ _) fun _ => rfl)⟩

theorem norm_archimedeanEpsilon_eq_one {Γ : Subgroup (Quaternion ℝ)ˣ} {V : Type} [AddCommGroup V] [Module ℂ V] (a : Representation ℂ Γ V) (P s) : ‖CompletedLFunctionResults.archimedeanEpsilon a P 1 s‖ = 1 := by
  have mul (x y : ℂ) (a : ‖x‖ = 1) (b : ‖y‖ = 1) : ‖x * y‖ = 1 := by simp [a, b]
  unfold CompletedLFunctionResults.archimedeanEpsilon CompletedLFunctionResults.overIrr
  split_ifs
  refine mul _ _ ?_ ?_
  all_goals
    repeat refine finprod_induction (fun x : ℂ => ‖x‖ = 1) norm_one mul fun _ => ?_
    simp [ArchimedeanLanglandsParameter.realQuasiCharacter, ArchimedeanLanglandsParameter.complexQuasiCharacter]
end EpsAbs

theorem rankinSelbergFunEqOfTwist_holds : ArtinGalois.BaseChangeLemmaOfInputs.RankinSelbergFunEqOfTwist := fun fe _ o tw a ε r L F _ _ f _ η _ hg h =>
  let ⟨g, φ, ψ, hφ, hψ, t⟩ := EpsAbs.exists_tensor_of_rankinSelberg o tw L hg h
  (fe a ε r L F f g φ ψ η hφ hψ t).1

theorem CEpsAbs_holds : ArtinGalois.BaseChangeLemmaOfInputs.CEpsAbs := by
  intro lent br aw _ _ o tw a ε r L F _ _ f g η D Φ _ hg h hD hΦ
  obtain ⟨g, φ, φ', hφ, hφ', t⟩ := h.elim (EpsAbs.exists_tensor_of_rankinSelberg o tw L hg) fun h => ⟨g, h⟩
  obtain ⟨π, ψ, x, i⟩ := EpsAbs.exists_isobaric_of_ofForm hφ
  obtain ⟨π', ψ', x', i'⟩ := EpsAbs.exists_isobaric_of_ofForm hφ'
  obtain ⟨e, χ, t, y⟩ := (br.1 F).2.2.2 φ φ' η ψ ψ' x x' t
  obtain ⟨ae, W, hW, root⟩ := ((lent.h4 a ε r L F).2.1 _ _ _ _ _ i).2 _ _ _ _ _ χ i' t
  obtain ⟨T, ⟨weak, -⟩, -⟩ := ((lent.xh.1 a ε r L F).2.1 _ _ _ _ _ one_pos i).2 _ _ _ _ _ χ one_pos i' t
  clear t
  generalize φ.n * φ'.n = n at e χ y ae root weak
  subst e
  let A : CompletedLFunctionResults.Aux F := ⟨1, fun v => (D v).ψ, fun v => (D v).cont, hD.1, fun x => Circle.ext (by
    refine Eq.trans (congrArg₂ (· * ·) (Circle.coeHom.map_finprod_of_injective Circle.coe_injective _) ?_) (hD.2 x)
    simp [mul_right_comm _ Complex.I]), Φ, hΦ, (·.embedding), InfinitePlace.mk_embedding⟩
  obtain ⟨χ', d⟩ := (lent.xh.2.2.1 F).2.1 _ χ
  obtain ⟨_, -, _, _, -, -, -, -, -, one, -⟩ := (weak A χ' d).1
  have ie (v Φ ψ s) : (η.fin v).eps ε Φ ψ s = (χ.fin v).eps ε Φ ψ s := (ArtinGaloisProofs.LocalFactorComparisonTwist.iso_eps (y.1 v) ε Φ ψ s).symm
  have ic (v) : weilDeligneArtinConductor ε (η.fin v) = WeilDeligneDictionary.cond (χ.fin v) := by simp only [(aw a ε r L _ _ _).2, weilDeligneArtinConductor, ie]
  simp only [ie, ic]
  replace one := Sum.inl_injective.tendsto_cofinite.eventually one
  refine ⟨ae.and (one.mono fun _ => congrFun), fun s => ?_⟩
  have split : CompletedLFunctionResults.globalEpsilon ε A χ s = (∏ᶠ v, (χ.fin v).eps ε (Φ v) (D v).ψ s) * ∏ᶠ w, CompletedLFunctionResults.epsAt ε A χ (.inr w) s := by
    rw [CompletedLFunctionResults.globalEpsilon, ← finprod_mem_univ, ← Set.range_inl_union_range_inr, finprod_mem_union' Set.isCompl_range_inl_range_inr.disjoint _
      ((Set.finite_range _).inter_of_left _), finprod_mem_range Sum.inl_injective, finprod_mem_range Sum.inr_injective]
    · rfl
    refine ((eventually_cofinite.1 one).image Sum.inl).subset ?_
    rintro _ ⟨⟨v, rfl⟩, h⟩
    exact ⟨v, fun k => h (congrFun k s), rfl⟩
  have inf : ‖∏ᶠ w, CompletedLFunctionResults.epsAt ε A χ (.inr w) s‖ = 1 := by simp [finprod_eq_prod_of_fintype, CompletedLFunctionResults.epsAt, A, EpsAbs.norm_archimedeanEpsilon_eq_one]
  have pos : 0 < CompletedLFunctionResults.globalConductorNorm χ := mul_pos (pow_pos (Int.cast_pos.2 (abs_pos.2 (discr_ne_zero F))) _) <|
    finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun v => pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot))) _
  have := congrArg norm (root A s)
  rw [split, norm_mul, norm_mul, inf, hW, Complex.norm_cpow_eq_rpow_re_of_pos pos] at this
  simpa [CompletedLFunctionResults.globalConductorNorm] using this
end ArtinSoluble.X.A12
