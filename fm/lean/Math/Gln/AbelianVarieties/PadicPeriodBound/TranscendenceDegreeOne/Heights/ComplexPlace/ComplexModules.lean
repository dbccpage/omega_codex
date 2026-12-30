import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.ComplexPlace.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo Rel mx Tri n2)
variable {A : Arith} {dg : Degree A} {b : Base} {K : Type} [Field K] [NumberField K] {W : BoundedHeightWordSystem dg b (cF K)} {m : LevelwiseModuleStructure W.L} {σ : K →+* ℂ} {et r : ℕ → ℝ}
  {ι ι' κ ν ν' : ExponentialSizeIndexSets b}
theorem Tame.qi {θ : Mat (fun _ => K) κ ι} (h : Tame (ι := ι) (κ := κ) et fun j => (θ j).map σ) : IsQuasiIsomorphism₂ θ :=
  let ⟨s, _, h⟩ := h; IsQuasiIsomorphism₂.iff.2 ⟨s, ExponentialSizeIndexSets.Lil.iff.2 fun ε e => (h ε e).mono fun j a => by
    have := a.2.rank_le
    rw [rank_one, MumfordTateTateForms.N.rk_map] at this
    rw [abs_of_nonneg (sub_nonneg.2 (rk_le θ j).1)]; linarith⟩
theorem Off.of_up {t t' : ComplexMatrixFamily κ ι} (k : ∀ᶠ j in (b.U : Filter ℕ), Up 0 (-r j) (t j - t' j)) : Off et r t t' :=
  ⟨0, fun _ p => k.mono fun j k => k.mono (mul_pos p (ι.pos j)).le (by simp)⟩
namespace Eye
variable (E : Eye m σ et r)
theorem rename_one₂ (x : W.L.X ι) : E.ren 1 (E.red x) = E.red x := by rw [(E.rename_iso ι 1 1).2.2, W.S.rename_one₂ 1 (.of_forall fun _ => rfl)]
theorem act_red {t : ComplexMatrixFamily κ ι} {θ : Mat (fun _ => K) κ ι} (h : Tame et t) (o : Off et r t fun j => (θ j).map σ) :
    IsQuasiIsomorphism₂ θ ∧ ∀ x, E.act t (E.red x) = E.red (W.S.op θ x) := by
  obtain ⟨h', e⟩ := E.act_off _ _ h o
  refine ⟨h'.qi, fun x => ?_⟩
  have i := (mapsIntoStatement_holds _ _ _ m.ms).one 1 θ x h'.qi
  rw [show m.ms.ren 1 x = x from W.S.rename_one₂ _ (.of_forall fun _ => rfl) x] at i
  rw [← e, ← E.rename_one₂, E.alg _ _ _ 1 _ i (by rw [m.ms.op_eq h'.qi, TruncationEvaluationBound.mean_fil]) h' (.of_forall fun j => Submodule.subset_span ⟨_, rfl, rfl⟩)]
  rfl
end Eye
section
variable {V ι ι' κ ν : Type} [Fintype V] [DecidableEq V] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype ν] [DecidableEq ι] [DecidableEq ι'] [DecidableEq ν]
def Over (σ : K →+* ℂ) (Ψ : PolynomialModuleStructure V ℂ ν) : Prop := ∃ 𝒜 : Subalgebra K (Matrix ν ν K), (∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x * y = y * x) ∧
  ∀ v, Ψ (.X v) ∈ Submodule.span ℂ {s | ∃ a ∈ 𝒜, s = a.map σ}
theorem exists_cont (p : MvPolynomial V K) : ∃ f : (V → Matrix ν ν ℂ) → Matrix ν ν ℂ, Continuous f ∧ (∀ Ψ : PolynomialModuleStructure V ℂ ν, f (fun v => Ψ (.X v)) = Ψ (p.map σ)) ∧
    ∀ ψ : PolynomialModuleStructure V K ν, f (fun v => (ψ (.X v)).map σ) = (ψ p).map σ := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨fun _ => σ a • 1, continuous_const, fun Ψ => by rw [MvPolynomial.map_C, MvPolynomial.algHom_C, Algebra.algebraMap_eq_smul_one], fun ψ => by
      rw [MvPolynomial.algHom_C, Algebra.algebraMap_eq_smul_one]; ext; simp [one_apply, apply_ite σ]⟩
  | add p q a c =>
    obtain ⟨f, f₁, f₂, f₃⟩ := a
    obtain ⟨g, g₁, g₂, g₃⟩ := c
    exact ⟨fun x => f x + g x, f₁.add g₁, fun Ψ => by simp only [f₂, g₂, map_add], fun ψ => by simp only [f₃, g₃, map_add, Matrix.map_add _ (map_add σ)]⟩
  | mul_X p v a =>
    obtain ⟨f, f₁, f₂, f₃⟩ := a
    exact ⟨fun x => f x * x v, f₁.mul (continuous_apply v), fun Ψ => by simp only [f₂, map_mul, MvPolynomial.map_X], fun ψ => by simp only [f₃, map_mul, Matrix.map_mul]⟩
theorem exists_module_of_commuting_subalgebra {𝒜 : Subalgebra K (Matrix ν ν K)} (cm : ∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x * y = y * x) {a : V → Matrix ν ν K} (h : ∀ v, a v ∈ 𝒜) :
    ∃ ψ : PolynomialModuleStructure V K ν, ∀ v, ψ (.X v) = a v :=
  letI : CommRing 𝒜 := { (inferInstance : Ring 𝒜) with mul_comm := fun x y => Subtype.ext (cm _ x.2 _ y.2) }
  ⟨𝒜.val.comp (MvPolynomial.aeval fun v => (⟨a v, h v⟩ : 𝒜)), fun v => congrArg Subtype.val (MvPolynomial.aeval_X (fun v => (⟨a v, h v⟩ : 𝒜)) v)⟩
theorem mem_cl (i : Complex.I ∈ σ.range) (U : Submodule K (Matrix κ ι K)) {t : Matrix κ ι ℂ} (h : t ∈ Submodule.span ℂ {s | ∃ a ∈ U, s = a.map σ}) :
    t ∈ closure {s | ∃ a ∈ U, s = a.map σ} := by
  have := TruncationEvaluationBound.approx (Y.places i) (V := U) (fun _ => (AddMonoidHom.mapMatrix (σ : K →+ ℂ)).comp U.subtype.toAddMonoidHom)
    (fun p α v => by ext; simp) (t := fun _ => t) fun _ => Submodule.span_mono (by rintro _ ⟨θ, m, rfl⟩; exact ⟨⟨θ, m⟩, rfl⟩) h
  exact map_mem_closure (f := fun x : Unit → Matrix κ ι ℂ => x ()) (continuous_apply ()) this (by rintro _ ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩)
theorem near_ev (Ψ : PolynomialModuleStructure V ℂ ν) (θ : Matrix κ ι (MvPolynomial V K)) (c : ℝ) : ∀ᶠ u in 𝓝 fun v => Ψ (.X v), ∀ ψ : PolynomialModuleStructure V K ν,
    (fun v => (ψ (.X v)).map σ) = u → Up 0 c (atM Ψ (θ.map (MvPolynomial.map σ)) - (atM ψ θ).map σ) := by
  choose f f₁ f₂ f₃ using exists_cont (σ := σ) (V := V) (ν := ν)
  let g : (V → Matrix ν ν ℂ) → Matrix (κ × ν) (ι × ν) ℂ := fun u y x => f (θ y.1 x.1) u y.2 x.2
  have k : Continuous g := continuous_matrix fun y x => (f₁ (θ y.1 x.1)).matrix_elem y.2 x.2
  have e : g (fun v => Ψ (.X v)) = atM Ψ (θ.map (MvPolynomial.map σ)) := by ext y x; exact congrFun₂ (f₂ _ Ψ) _ _
  refine ((k.tendsto' _ _ e).eventually (TruncationEvaluationBound.up_nhds _ c)).mono ?_
  rintro _ l ψ rfl
  rwa [show (atM ψ θ).map σ = g fun v => (ψ (.X v)).map σ by ext y x; exact congrFun₂ (f₃ _ ψ).symm _ _]
theorem near_unit (Ψ : PolynomialModuleStructure V ℂ ν) {d : MvPolynomial V K} (hd : IsUnit (Ψ (d.map σ))) : ∀ᶠ u in 𝓝 fun v => Ψ (.X v), ∀ ψ : PolynomialModuleStructure V K ν,
    (fun v => (ψ (.X v)).map σ) = u → IsUnit (ψ d) := by
  obtain ⟨f, f₁, f₂, f₃⟩ := exists_cont (σ := σ) (ν := ν) d
  have n : (f fun v => Ψ (.X v)).det ≠ 0 := by rw [f₂]; exact ((isUnit_iff_isUnit_det _).1 hd).ne_zero
  have k : ∀ᶠ u in 𝓝 fun v => Ψ (.X v), (f u).det ≠ 0 := (f₁.matrix_det.tendsto _).eventually_ne n
  refine k.mono ?_
  rintro _ l ψ rfl
  rw [f₃, ← RingHom.mapMatrix_apply, ← RingHom.map_det, _root_.map_ne_zero] at l
  exact (isUnit_iff_isUnit_det _).2 l.isUnit
theorem near_module_complex_bounds (i : Complex.I ∈ σ.range) {Ψ : PolynomialModuleStructure V ℂ ν} (h : Over σ Ψ) (θ : Matrix κ ι (MvPolynomial V K)) (θ' : Matrix κ ι' (MvPolynomial V K)) (c : ℝ)
    {d : MvPolynomial V K} (hd : IsUnit (Ψ (d.map σ))) : ∃ ψ : PolynomialModuleStructure V K ν, IsUnit (ψ d) ∧ Up 0 c (atM Ψ (θ.map (MvPolynomial.map σ)) - (atM ψ θ).map σ) ∧ Up 0 c (atM Ψ (θ'.map (MvPolynomial.map σ)) - (atM ψ θ').map σ) := by
  obtain ⟨𝒜, cm, h⟩ := h
  obtain ⟨u, l, n⟩ := mem_closure_iff_nhds.1 (mem_closure_pi.2 fun v (_ : v ∈ Set.univ) => mem_cl i 𝒜.toSubmodule (h v)) _
    ((near_unit Ψ hd).and ((near_ev (σ := σ) Ψ θ c).and (near_ev (σ := σ) Ψ θ' c)))
  choose a a₁ a₂ using fun v => n v trivial
  obtain ⟨ψ, e⟩ := exists_module_of_commuting_subalgebra cm a₁
  have e' : (fun v => (ψ (.X v)).map σ) = u := funext fun v => by rw [e, a₂]
  exact ⟨ψ, l.1 ψ e', l.2.1 ψ e', l.2.2 ψ e'⟩
end
theorem Eye.near (E : Eye m σ et r) (i : Complex.I ∈ σ.range) {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (Ψ : ∀ j, PolynomialModuleStructure (V j) ℂ (ν.ι j)) (θ : Mat (fun j => MvPolynomial (V j) K) κ ι) (θ' : Mat (fun j => MvPolynomial (V j) K) κ ι') (d : ∀ j, MvPolynomial (V j) K)
    {t : ComplexMatrixFamily (κ.mul ν) (ι.mul ν)} {t' : ComplexMatrixFamily (κ.mul ν) (ι'.mul ν)} (h : ∀ᶠ j in (b.U : Filter ℕ), Over σ (Ψ j) ∧ IsUnit (Ψ j ((d j).map σ)) ∧
      t j = atM (Ψ j) ((θ j).map (MvPolynomial.map σ)) ∧ t' j = atM (Ψ j) ((θ' j).map (MvPolynomial.map σ))) (a : Tame et t) (a' : Tame et t') :
    ∃ (ψ : ∀ j, PolynomialModuleStructure (V j) K (ν.ι j)) (u : Mat (fun _ => K) (κ.mul ν) (ι.mul ν)) (u' : Mat (fun _ => K) (κ.mul ν) (ι'.mul ν)),
      (∀ᶠ j in (b.U : Filter ℕ), IsUnit (ψ j (d j))) ∧ (∀ j, u j = atM (ψ j) (θ j) ∧ u' j = atM (ψ j) (θ' j)) ∧
      (IsQuasiIsomorphism₂ u ∧ ∀ x, E.act t (E.red x) = E.red (W.S.op u x)) ∧ IsQuasiIsomorphism₂ u' ∧ ∀ x, E.act t' (E.red x) = E.red (W.S.op u' x) := by
  haveI : ∀ j, Nonempty (PolynomialModuleStructure (V j) K (ν.ι j)) := fun j => ⟨(Algebra.ofId K _).comp (MvPolynomial.aeval 0)⟩
  obtain ⟨ψ, k⟩ := Wb.ev_choice (h.mono fun j h => near_module_complex_bounds i h.1 (θ j) (θ' j) (-r j) h.2.1)
  have q := E.act_red (θ := fun j => atM (ψ j) (θ j)) a (.of_up ((h.and k).mono fun j h => h.1.2.2.1 ▸ h.2.2.1))
  have q' := E.act_red (θ := fun j => atM (ψ j) (θ' j)) a' (.of_up ((h.and k).mono fun j h => h.1.2.2.2 ▸ h.2.2.2))
  exact ⟨ψ, _, _, k.mono fun _ k => k.1, fun _ => ⟨rfl, rfl⟩, q, q'⟩
theorem Eye.cor (E : Eye m σ et r) (i : Complex.I ∈ σ.range) {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (e : ∀ j, V j → ℕ)
    (Ψ : ∀ j, PolynomialModuleStructure (V j) ℂ (ν.ι j)) (ψ' : ∀ j, PolynomialModuleStructure (V j) K (ν'.ι j)) (θ : Mat (fun j => MvPolynomial (V j) K) κ ι) (θ' : Mat (fun j => MvPolynomial (V j) K) κ ι')
    {t : ComplexMatrixFamily (κ.mul ν) (ι.mul ν)} {t' : ComplexMatrixFamily (κ.mul ν) (ι'.mul ν)} {s : Mat (fun _ => K) (κ.mul ν') (ι.mul ν')} {s' : Mat (fun _ => K) (κ.mul ν') (ι'.mul ν')}
    (h : ∀ᶠ j in (b.U : Filter ℕ), Over σ (Ψ j) ∧ (∀ a' v, (∀ a, (θ j a' a).degreeOf v ≤ e j v) ∧ ∀ a, (θ' j a' a).degreeOf v ≤ e j v) ∧
      t j = atM (Ψ j) ((θ j).map (MvPolynomial.map σ)) ∧ t' j = atM (Ψ j) ((θ' j).map (MvPolynomial.map σ)) ∧ s j = atM (ψ' j) (θ j) ∧ s' j = atM (ψ' j) (θ' j))
    (g : m.ms.IsGeneralForDegrees e ψ') (a : Tame et t) (a' : Tame et t') : IsQuasiIsomorphism₂ s ∧ IsQuasiIsomorphism₂ s' ∧ ∀ x y,
      dist (E.act t (E.red (W.S.cp 1 x))) (E.act t' (E.red (W.S.cp 1 y))) ≤ dist (W.S.op s (W.S.cp 1 x)) (W.S.op s' (W.S.cp 1 y)) := by
  obtain ⟨ψ, _, _, -, k, ⟨q, z⟩, q', z'⟩ := E.near i Ψ θ θ' 1 (h.mono fun j h => ⟨h.1, by simp, h.2.2.1, h.2.2.2.1⟩) a a'
  obtain ⟨u, u', l⟩ := (module_systems_all_laws_hold _ _ _ m.ms).gen e ψ ψ' θ θ' _ _ s s' (h.mono fun j h => ⟨h.2.1, (k j).1, (k j).2, h.2.2.2.2⟩) g q q'
  exact ⟨u, u', fun x y => by rw [z, z']; exact (((E.red_lip _).1.dist_le_mul _ _).trans_eq (one_mul _)).trans (l x y)⟩

end TranscendenceDegreeOne.E
