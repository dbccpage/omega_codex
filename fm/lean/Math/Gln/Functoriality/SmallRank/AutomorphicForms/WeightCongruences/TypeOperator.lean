import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.AdicWeight
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.GroupAlgebraOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Twisting
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.EigenvalueUniqueness
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ConjugatePlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.WeilGroupTrace
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.SplitQuadraticField
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.CuspidalBaseChange
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineSemisimplification.Main
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Cl
variable {k : Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)} (F : Frame n B C S) (N : ReducedNormProperties n k B)
  {κ : Type} [Fintype κ] [DecidableEq κ] {τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ} {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)}
def TypeKernelLevel (s : Pl k) {d : ℕ} (r : (LocalAlgebraAt B s)ˣ →* Mat d ℂ) : Subgroup (FiniteAdelicUnitaryGroup₄ B C) :=
  (F.K ⊓ LocalUnitarySubgroup₂ B C s) ⊓ (r.comp (prG C s)).ker
def ContainsDivisionType (n : ℕ) (s : Pl k) {d : ℕ} (r : (LocalAlgebraAt B s)ˣ →* Mat d ℂ) (ρ : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)) : Prop :=
  ∃ j' : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ), j' ≠ 0 ∧ (∀ y, j' y ∈ ρ) ∧
    ∀ g ∈ LocalReducedNormUnitSet B n C s, ∀ y, j' (r (prG C s g) *ᵥ y) = act (o1 _) g (j' y)
theorem Gv_le_Aw_compl (D : Datum B n C S) {s} (hs : s ∈ S) : LocalUnitarySubgroup₂ B C s ≤ TrivialComponentsSubgroup B C (S : Set (Pl k))ᶜ := fun g hg =>
  mem_trivialComponentsSubgroup_iff.2 fun u hu => mem_Gv'.1 hg u (fun e => hu (e ▸ hs)) fun e => hu (e ▸ (D.spl s hs).2)
include N in
theorem normal_Jn {s} (hs : s ∈ S) {d : ℕ} (r : (LocalAlgebraAt B s)ˣ →* Mat d ℂ) : (TypeKernelLevel F s r).Normal :=
  haveI := level_inf_localSubgroup_normal F N hs
  Subgroup.normal_inf_normal _ _
include N in
theorem containsDivisionType_of_typeOperator_ne_zero (D : Datum B n C S) (hπ : Const (RationalPoints B C) τ π) {s} (hs : s ∈ S) {d : ℕ}
    {r : (LocalAlgebraAt B s)ˣ →* Mat d ℂ} (hr : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r) (j : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)) (j0 : j ≠ 0)
    (hj : ∀ y, j y ∈ π) (he : ∀ g ∈ LocalUnitarySubgroup₂ B C s, ∀ y, j (r (prG C s g) *ᵥ y) = act τ g (j y)) :
    (∀ x ∈ π, ∀ g ∈ TypeKernelLevel F s r, act τ g x = x) ∧ ∀ v ∈ π, v ≠ 0 →
      ∃ e ∈ GroupAlgebraPairImage (act τ) (act (o1 (FiniteAdelicUnitaryGroup₄ B C))) (TrivialComponentsSubgroup B C (S : Set (Pl k))ᶜ), e.1 v ≠ 0 ∧
      ∀ ρ : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ), (∀ g, ∀ x ∈ ρ, act (o1 _) g x ∈ ρ) →
        (∀ x ∈ ρ, ∀ g ∈ TypeKernelLevel F s r, act (o1 _) g x = x) → ∀ u ∈ ρ, e.2 u ≠ 0 → ContainsDivisionType n s r ρ := by
  have H := F.facts
  have := H.top
  have inj : Function.Injective j := by
    obtain ⟨i, -, i1, i2, -⟩ := H.iota s (D.spl s hs).1
    refine LinearMap.ker_eq_bot.1 ((hr.2.2 _ fun g v hv => ?_).resolve_right fun e => j0 (LinearMap.ker_eq_top.1 e))
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← i2 g, he _ (i1.le ⟨g, rfl⟩), hv, map_zero]
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 j0
  refine ⟨fixall hπ.irr _ (normal_Jn F N hs r) (hj y) hy fun g hg => ?_, fun v hv v0 => ?_⟩
  · rw [← he g hg.1.2, show r (prG C s g) = 1 from hg.2, Matrix.one_mulVec]
  · haveI : CompactSpace (F.K ⊓ LocalUnitarySubgroup₂ B C s : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) := isCompact_iff_compactSpace.1 (H.cptV s)
    haveI : Finite ((F.K ⊓ LocalUnitarySubgroup₂ B C s : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) ⧸ (TypeKernelLevel F s r).subgroupOf (F.K ⊓ LocalUnitarySubgroup₂ B C s)) := by
      rw [TypeKernelLevel, Subgroup.inf_subgroupOf_left]
      exact Subgroup.quotient_finite_of_isOpen _ ((hr.1.preimage (H.projectionContinuous₂ s)).preimage continuous_subtype_val)
    haveI := Fintype.ofFinite ((F.K ⊓ LocalUnitarySubgroup₂ B C s : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) ⧸ (TypeKernelLevel F s r).subgroupOf (F.K ⊓ LocalUnitarySubgroup₂ B C s))
    obtain ⟨e, h1, h2, h3⟩ := typeOp (ρ' := act (o1 (FiniteAdelicUnitaryGroup₄ B C))) (F.K ⊓ LocalUnitarySubgroup₂ B C s) (TypeKernelLevel F s r) (r.comp (prG C s))
      (fun g hg => hg.2) hπ.irr _ _ inf_le_right (H.exists_trivialComponents_mul_localUnitary s) (H.cm s) hr.2.1 j inj hj (fun g hg => he g hg.2) hv v0
    refine ⟨e, GroupAlgebraPairImage.mono (Gv_le_Aw_compl D hs) h1, h2, fun ρ a b u hu u0 => ?_⟩
    obtain ⟨j', c1, c2, c3⟩ := h3 ρ a b u hu u0
    exact ⟨j', c1, c2, fun g hg => c3 g ((mem_KD_iff F N hs g).1 hg)⟩

theorem GroupAlgebraPairImage.diag_fst_mem_groupAlgebraPairImage {Γ V W : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ Γ V} {ρ' : Representation ℂ Γ W} {H : Subgroup Γ} {e} (he : e ∈ GroupAlgebraPairImage ρ ρ' H) :
    (e.1, e.1) ∈ GroupAlgebraPairImage ρ ρ H := by
  induction he using Algebra.adjoin_induction with
  | mem e he => obtain ⟨g, hg, rfl⟩ := he; exact GroupAlgebraPairImage.gen hg
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add e e' _ _ h h' => exact add_mem h h'
  | mul e e' _ _ h h' => exact mul_mem h h'
theorem GroupAlgebraPairImage.diag2 {Γ V W : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ Γ V} {ρ' : Representation ℂ Γ W} {H : Subgroup Γ} {e} (he : e ∈ GroupAlgebraPairImage ρ ρ' H) :
    (e.2, e.2) ∈ GroupAlgebraPairImage ρ' ρ' H := by
  induction he using Algebra.adjoin_induction with
  | mem e he => obtain ⟨g, hg, rfl⟩ := he; exact GroupAlgebraPairImage.gen hg
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add e e' _ _ h h' => exact add_mem h h'
  | mul e e' _ _ h h' => exact mul_mem h h'
theorem fixed_map_twist {H : Set (FiniteAdelicUnitaryGroup₄ B C)} (h : HasNonzeroFixedVector UnitaryBaseChange.t1 π H) : HasNonzeroFixedVector τ (π.map (tw τ).toLinearMap) H := by
  obtain ⟨f, h1, h2, h3⟩ := h
  exact ⟨tw τ f, ⟨f, h1, rfl⟩, by simpa using h2, fun u hu => by rw [← tw_act, h3 u hu]⟩
theorem hpoly_twistIdentification {w : Pl k} {ψ : Spl B n w} {H} (h : HasHeckePolynomialAt C τ (π.map (tw τ).toLinearMap) ψ H) :
    HasHeckePolynomialAt C UnitaryBaseChange.t1 π ψ H := by
  obtain ⟨_, ⟨f, h1, rfl⟩, h2, h3, t, h4, h5⟩ := h
  refine ⟨f, h1, by simpa using h2, fun u hu => (tw τ).injective (by rw [tw_act]; exact h3 u hu), t,
    fun j hj => ?_, h5⟩
  obtain ⟨J, a, b, c⟩ := h4 j hj
  refine ⟨J, a, b, (tw τ).injective ?_⟩
  simp only [map_sum, map_smul, tw_act]
  exact c
theorem bad_fin (hπ : Const (RationalPoints B C) τ π) :
    {w | ¬ HasNonzeroFixedVector τ π (F.K ⊓ LocalUnitarySubgroup₂ B C w : Subgroup (FiniteAdelicUnitaryGroup₄ B C))}.Finite := by
  have := F.facts.top
  obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 hπ.2.1
  obtain ⟨T, hT⟩ := F.facts.nhd (stab (act τ) x) (isOpen_stabilizer_of_mem_SF (hπ.1 hx))
  refine (T ∪ T.image (conjPlace k)).finite_toSet.subset fun w hw => ?_
  by_contra h
  simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, not_or] at h
  refine hw ⟨x, hx, x0, fun u hu => hT u hu.1 fun v hv => mem_Gv'.1 hu.2 v (fun e => h.1 (e ▸ hv)) fun e =>
    h.2 ⟨v, hv, by rw [e, cPl_cPl]⟩⟩
end UnitarySimilitudeShimura.Cl
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedVariables false
noncomputable section
namespace UnitarySimilitudeShimura.Cl
section gen
variable {Γ X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
def PI (a : Γ → X → X) (W π : Submodule ℂ X) : Prop := π ≤ W ∧ π ≠ ⊥ ∧ (∀ g, ∀ f ∈ π, a g f ∈ π) ∧
  ∀ π' ≤ π, (∀ g, ∀ f ∈ π', a g f ∈ π') → π' = ⊥ ∨ π' = π

theorem PI.map {a : Γ → X → X} {b : Γ → Y → Y} (e : X ≃ₗ[ℂ] Y) (he : ∀ g f, e (a g f) = b g (e f))
    {W : Submodule ℂ X} {π : Submodule ℂ X} (h : PI a W π) : PI b (W.map e.toLinearMap) (π.map e.toLinearMap) := by
  obtain ⟨hle, hne, hinv, hirr⟩ := h
  refine ⟨Submodule.map_mono hle, fun h0 => hne ?_, ?_, fun π' hle' hinv' => ?_⟩
  · exact Submodule.map_injective_of_injective e.injective (h0.trans (Submodule.map_bot _).symm)
  · rintro g _ ⟨f, hf, rfl⟩
    exact ⟨a g f, hinv g f hf, he g f⟩
  · have hm : (π'.comap e.toLinearMap).map e.toLinearMap = π' := Submodule.map_comap_eq_of_surjective e.surjective π'
    have h1 : π'.comap e.toLinearMap ≤ π := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := hle' hx
      rwa [← e.injective hyx]
    have h2 : ∀ g, ∀ f ∈ π'.comap e.toLinearMap, a g f ∈ π'.comap e.toLinearMap := by
      intro g f hf
      change e (a g f) ∈ π'
      rw [he]
      exact hinv' g _ hf
    rcases hirr _ h1 h2 with h3 | h3
    · left; rw [← hm, h3, Submodule.map_bot]
    · right; rw [← hm, h3]

theorem PI.map_iff {a : Γ → X → X} {b : Γ → Y → Y} (e : X ≃ₗ[ℂ] Y) (he : ∀ g f, e (a g f) = b g (e f))
    {W : Submodule ℂ X} {W' : Submodule ℂ Y} (hW : W.map e.toLinearMap = W') (π : Submodule ℂ X) :
    PI a W π ↔ PI b W' (π.map e.toLinearMap) := by
  subst hW
  refine ⟨PI.map e he, fun h => ?_⟩
  have he' : ∀ g f, e.symm (b g f) = a g (e.symm f) := fun g f => e.injective (by simp [he])
  have := PI.map e.symm he' h
  have hc : ∀ Z : Submodule ℂ X, (Z.map e.toLinearMap).map e.symm.toLinearMap = Z := fun Z => by
    ext x; simp [Submodule.mem_map]
  rwa [hc, hc] at this
end gen

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {B : Type} [DivisionRing B] [Algebra E B]
  [StarRing B] [StarModule E B] [FiniteDimensional E B] {N : ℕ} {C : AdConj E} {S : Finset (Pl E)}

theorem algebraicForms_map (F : Frame N B C S) (A : UnitaryTraceComparison.Arch N (E := E) B) (a : UnitaryBaseChange.HighestWeightDatum A) (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix a.κ a.κ ℂ)
    (hτ : ∀ γ, τ (jG B C γ) = a.ρ γ) : (UnitaryBaseChange.AlgebraicAutomorphicForms C a).map (tw τ).toLinearMap = SmoothAlgebraicForms (RationalPoints B C) τ := by
  have H : FrameFacts F := tFacts N E B C S F
  haveI := H.top
  unfold UnitaryBaseChange.AlgebraicAutomorphicForms SmoothAlgebraicForms
  rw [Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨Fn, ⟨h1, U, hUo, hU⟩, rfl⟩
    refine ⟨fun γ hγ x => ?_, U ⊓ F.K, hUo.inter H.K_open, ?_, fun u hu => ?_⟩
    · rw [← range_jG_eq_rationalPoints] at hγ
      obtain ⟨b, rfl⟩ := hγ
      change τ (jG B C b * x)⁻¹ *ᵥ Fn (jG B C b * x) = τ x⁻¹ *ᵥ Fn x
      rw [h1, ← hτ b, Matrix.mulVec_mulVec, ← map_mul]
      simp
    · exact H.K_cpt.inter_left (Subgroup.isClosed_of_isOpen U hUo)
    · change act τ u (tw τ Fn) = tw τ Fn
      rw [← tw_act, hU u hu.1]
  · rintro ⟨h1, V, hVo, hVc, hV⟩
    refine ⟨(tw τ).symm f, ⟨fun γ g => ?_, V, hVo, fun u hu => (tw τ).injective ?_⟩, (tw τ).apply_symm_apply f⟩
    · change τ (jG B C γ * g) *ᵥ f (jG B C γ * g) = a.ρ γ *ᵥ (τ g *ᵥ f g)
      rw [h1 _ (by rw [← range_jG_eq_rationalPoints]; exact ⟨γ, rfl⟩), ← hτ γ, Matrix.mulVec_mulVec, ← map_mul]
    · rw [tw_act, (tw τ).apply_symm_apply, hV u hu]

theorem twistIdentification_holds : Tw := by
  intro E _ _ _ B _ _ _ _ _ N C S F A a τ hτ
  have hS := algebraicForms_map F A a τ hτ
  exact ⟨hS, fun π => PI.map_iff (a := fun g => act UnitaryBaseChange.t1 g) (b := fun g => act τ g) (tw τ)
    (fun g f => tw_act τ g f) hS π⟩
end UnitarySimilitudeShimura.Cl
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
set_option linter.unusedVariables false
noncomputable section
namespace UnitarySimilitudeShimura.Cl
theorem irred_one {H : Type} [Group H] : WeilDeligneTheory.Irred (1 : H →* Mat 1 ℂ) := by
  refine ⟨one_pos, fun V hV => ?_⟩
  by_cases h : V = ⊥
  · exact Or.inl h
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have h0 : v 0 ≠ 0 := fun e => hv0 (by funext i; rw [Subsingleton.elim i 0, e]; rfl)
  refine (Submodule.eq_top_iff').2 fun x => ?_
  have : x = (x 0 / v 0) • v := by
    funext i
    rw [Subsingleton.elim i 0]
    simp [h0]
  rw [this]
  exact V.smul_mem _ hv

theorem isHighestWeight_zero_one {n : ℕ} : IsHighestWeightRep (0 : Fin n → ℤ) (1 : GL (Fin n) ℂ →* Mat 1 ℂ) := by
  refine ⟨⟨0, fun i j => MvPolynomial.C ((1 : Mat 1 ℂ) i j), fun g i j => by simp⟩, irred_one, fun _ => 1, ?_, fun b _ => by simp⟩
  exact fun e => one_ne_zero (congrFun e 0)

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {B : Type} [DivisionRing B] [Algebra E B]
  [StarRing B] [StarModule E B] [FiniteDimensional E B] {N : ℕ} {C : AdConj E} {S : Finset (Pl E)}

def wz (A : UnitaryTraceComparison.Arch N (E := E) B) : UnitaryBaseChange.HighestWeightDatum A where
  a := 0
  anti := fun _ _ _ _ => le_rfl
  cj := fun _ _ => by simp
  d := fun _ => 1
  ξ := fun _ => 1
  hw := fun _ => isHighestWeight_zero_one

instance weightZero_unique (A : UnitaryTraceComparison.Arch N (E := E) B) : Unique (wz A).κ := inferInstanceAs (Unique (∀ i : A.I, Fin 1))

theorem weightZero_rho (A : UnitaryTraceComparison.Arch N (E := E) B) (γ : unitary B) : (wz A).ρ γ = 1 := by
  ext a b
  rw [Subsingleton.elim b a, Matrix.one_apply_eq]
  refine Finset.prod_eq_one fun i _ => ?_
  change (1 : Mat 1 ℂ) (a i) (a i) = 1
  exact Matrix.one_apply_eq _

section rx
variable {Γ κ : Type} [Group Γ] [Fintype κ] [DecidableEq κ] [Unique κ]
theorem act_one (g : Γ) (F : Γ → κ → ℂ) (h : Γ) : act (1 : Γ →* Matrix κ κ ℂ) g F h = F (h * g) := by
  change ((1 : Γ →* Matrix κ κ ℂ) g) *ᵥ F (h * g) = F (h * g)
  simp

def rx : (Γ → κ → ℂ) ≃ₗ[ℂ] (Γ → Fin 1 → ℂ) where
  toFun F h _ := F h default
  invFun f h _ := f h 0
  map_add' F F' := rfl
  map_smul' c F := rfl
  left_inv F := by funext h i; rw [Subsingleton.elim i default]
  right_inv f := by funext h i; rw [Subsingleton.elim i 0]

theorem rx_act_one (g : Γ) (F : Γ → κ → ℂ) : rx (act (1 : Γ →* Matrix κ κ ℂ) g F) = act (UnitarySimilitudeShimura.tr1 Γ) g (rx F) := by
  funext h i
  rw [act_one]
  change act (1 : Γ →* Matrix κ κ ℂ) g F h default = _
  rw [act_one]
  rfl

theorem map_rx_SF [TopologicalSpace Γ] (Δ : Subgroup Γ) :
    (SmoothAlgebraicForms Δ (1 : Γ →* Matrix κ κ ℂ)).map (rx (Γ := Γ) (κ := κ)).toLinearMap = SmoothAlgebraicForms Δ (UnitarySimilitudeShimura.tr1 Γ) := by
  unfold SmoothAlgebraicForms
  rw [Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨F, ⟨h1, V, a, b, c⟩, rfl⟩
    refine ⟨fun γ hγ x => ?_, V, a, b, fun u hu => ?_⟩
    · funext i
      exact congrFun (h1 γ hγ x) default
    · change act (UnitarySimilitudeShimura.tr1 Γ) u (rx F) = rx F
      rw [← rx_act_one, c u hu]
  · rintro ⟨h1, V, a, b, c⟩
    refine ⟨rx.symm f, ⟨fun γ hγ x => ?_, V, a, b, fun u hu => rx.injective ?_⟩, rx.apply_symm_apply f⟩
    · funext i
      exact congrFun (h1 γ hγ x) 0
    · rw [rx_act_one, rx.apply_symm_apply, c u hu]
end rx

def WeightZeroFormsEquiv (A : UnitaryTraceComparison.Arch N (E := E) B) : (FiniteAdelicUnitaryGroup₄ B C → (wz A).κ → ℂ) ≃ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ) :=
  (tw (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix (wz A).κ (wz A).κ ℂ)).trans rx

theorem weightZeroFormsEquiv_act (A : UnitaryTraceComparison.Arch N (E := E) B) (g : FiniteAdelicUnitaryGroup₄ B C) (F : FiniteAdelicUnitaryGroup₄ B C → (wz A).κ → ℂ) :
    WeightZeroFormsEquiv A (act UnitaryBaseChange.t1 g F) = act (UnitarySimilitudeShimura.tr1 _) g (WeightZeroFormsEquiv A F) := by
  change rx (tw _ (act UnitaryBaseChange.t1 g F)) = _
  rw [tw_act, rx_act_one]
  rfl

theorem weightZeroFormsEquiv_forms (F : Frame N B C S) (A : UnitaryTraceComparison.Arch N (E := E) B) :
    (UnitaryBaseChange.AlgebraicAutomorphicForms C (wz A)).map (WeightZeroFormsEquiv A).toLinearMap = SmoothAlgebraicForms (RationalPoints B C) (UnitarySimilitudeShimura.tr1 _) := by
  have h := algebraicForms_map F A (wz A) 1 fun γ => (weightZero_rho A γ).symm
  rw [← map_rx_SF (κ := (wz A).κ), ← h, ← Submodule.map_comp]
  rfl

theorem weightZeroFormsEquiv_const (F : Frame N B C S) (A : UnitaryTraceComparison.Arch N (E := E) B) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → (wz A).κ → ℂ)) :
    UnitaryBaseChange.ConstA (C := C) (wz A) π ↔ Const (RationalPoints B C) (UnitarySimilitudeShimura.tr1 _) (π.map (WeightZeroFormsEquiv A).toLinearMap) :=
  PI.map_iff (a := fun g => act UnitaryBaseChange.t1 g) (b := fun g => act (UnitarySimilitudeShimura.tr1 _) g) (WeightZeroFormsEquiv A) (fun g f => weightZeroFormsEquiv_act A g f) (weightZeroFormsEquiv_forms F A) π

theorem map_weightZeroFormsEquiv_symm (A : UnitaryTraceComparison.Arch N (E := E) B) (ρ : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)) :
    (ρ.map (WeightZeroFormsEquiv (C := C) A).symm.toLinearMap).map (WeightZeroFormsEquiv A).toLinearMap = ρ := by
  ext x; simp

theorem w0 : W0 := by
  intro hU h4 E _ _ B _ _ _ _ _ N C S A hUnr hodd h1 hdat
  obtain ⟨-, ⟨F, -⟩, hsup, -⟩ := hU E B N C S A hUnr hodd h1 hdat
  refine ⟨?_, fun ρ hρ w hw σ hσ d r hr hJ j' hj0 hjm hjeq => ?_⟩
  · rw [← weightZeroFormsEquiv_forms F A, Submodule.map_le_iff_le_comap]
    refine (hsup (wz A)).trans (sSup_le fun π hπ => ?_)
    rw [← Submodule.map_le_iff_le_comap]
    exact le_sSup ((weightZeroFormsEquiv_const F A π).1 hπ)
  · have hc : UnitaryBaseChange.ConstA (C := C) (wz A) (ρ.map (WeightZeroFormsEquiv A).symm.toLinearMap) := by
      rw [weightZeroFormsEquiv_const F A, map_weightZeroFormsEquiv_symm]; exact hρ
    obtain ⟨σ', ⟨hSC, d', r', hI, hJL, j, hj0', hjm', hje⟩, -⟩ := h4 E B N C S A hUnr hodd h1 hdat (wz A) _ hc w hw σ hσ d r hr hJ
      ((WeightZeroFormsEquiv A).symm.toLinearMap ∘ₗ j') (fun e => hj0 (by
        refine LinearMap.ext fun y => (WeightZeroFormsEquiv A).symm.injective ?_
        simpa using LinearMap.congr_fun e y))
      (fun y => Submodule.mem_map_of_mem (hjm y))
      (fun g hg y => (WeightZeroFormsEquiv A).injective (by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, weightZeroFormsEquiv_act]
        exact hjeq g hg y))
    refine ⟨σ', hSC, d', r', hI, hJL, (WeightZeroFormsEquiv A).toLinearMap ∘ₗ j, fun e => hj0' ?_, fun y => ?_, fun g hg y => ?_⟩
    · refine LinearMap.ext fun y => (WeightZeroFormsEquiv A).injective ?_
      simpa using LinearMap.congr_fun e y
    · obtain ⟨x, hx, e⟩ := hjm' y
      have : (WeightZeroFormsEquiv A) (j y) = x := by rw [← e]; simp
      simpa [this] using hx
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hje g hg y, weightZeroFormsEquiv_act]
end UnitarySimilitudeShimura.Cl
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
open Hk LocalHeckeLift HS
variable {H L V : Type} [Group H] [Group L] [AddCommGroup V] [Module ℂ V]
variable [TopologicalSpace H] [IsTopologicalGroup H]

theorem eig_prod {K₀ : Subgroup H} (hKo : IsOpen (K₀ : Set H)) (hKc : IsCompact (K₀ : Set H))
    {ρ : H × L →* Module.End ℂ V} {P : Submodule ℂ V} (hP : Irr ρ P) {T : H → ℤ}
    (hT : HFn K₀ T) (hc : ∀ D, HFn K₀ D → conv K₀ T D = conv K₀ D T)
    {f f' : V} (hf : f ∈ P) (hf' : f' ∈ P) (h0 : f ≠ 0)
    (hx : ∀ c ∈ K₀, ρ (c, 1) f = f) (hx' : ∀ c ∈ K₀, ρ (c, 1) f' = f') {t : ℂ}
    (e : hk K₀ (ρ.comp (MonoidHom.inl H L)) T f = t • f) :
    hk K₀ (ρ.comp (MonoidHom.inl H L)) T f' = t • f' := by
  let _ : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  have S := HeckeEigenvalueUniqueness.sp_fst_inl_prod_bot (L := L) K₀
  have fixi : ∀ x : V, (∀ c ∈ K₀, ρ (c, 1) x = x) → x ∈ subgroupFixedVectors (K₀.prod ⊥) ρ := fun x h =>
    mem_subgroupFixedVectors₂.2 fun a ha => by
      obtain ⟨a1, a2⟩ := a
      have h2 : a2 = 1 := Subgroup.mem_bot.1 ha.2
      subst h2
      exact h a1 ha.1
  have hset : ((K₀.prod ⊥ : Subgroup (H × L)) : Set (H × L)) = (K₀ : Set H) ×ˢ {1} := by
    ext ⟨a, b⟩
    simp [Subgroup.mem_prod]
  have hKo' : IsOpen ((K₀.prod ⊥ : Subgroup (H × L)) : Set (H × L)) := by
    rw [hset]; exact hKo.prod (isOpen_discrete _)
  have hKc' : IsCompact ((K₀.prod ⊥ : Subgroup (H × L)) : Set (H × L)) := by
    rw [hset]; exact hKc.prod isCompact_singleton
  let U : H × L → ℤ := up (MonoidHom.fst H L) (MonoidHom.inl H L) (K₀.prod ⊥) T
  let W : Submodule ℂ V :=
    { carrier := {x | x ∈ P ∧ x ∈ subgroupFixedVectors (K₀.prod ⊥) ρ ∧ hk (K₀.prod ⊥) ρ U x = t • x}
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, add_mem ha.2.1 hb.2.1, by
        rw [map_add, ha.2.2, hb.2.2, smul_add]⟩
      zero_mem' := ⟨zero_mem _, zero_mem _, by simp⟩
      smul_mem' := fun c x hx => ⟨Submodule.smul_mem _ c hx.1, Submodule.smul_mem _ c hx.2.1, by
        rw [map_smul, hx.2.2, smul_comm]⟩ }
  have hfW : f ∈ W := ⟨hf, fixi f hx, by rw [S.heckeOperator_lift_eq hT (fixi f hx)]; exact e⟩
  have hle : W ≤ P ⊓ subgroupFixedVectors (K₀.prod ⊥) ρ := fun x hx => ⟨hx.1, hx.2.1⟩
  have hst : ∀ φ, HFn (K₀.prod ⊥) φ → ∀ x ∈ W, hk (K₀.prod ⊥) ρ φ x ∈ W := fun φ hφ x hx =>
    ⟨hk_mem hP.2.1 hφ hx.1, heckeOperator_mem_fixedVectors₃ hφ hx.2.1, by
      rw [S.heckeOperator_lift_comm hT hφ hc hx.2.1, hx.2.2, map_smul]⟩
  have hW := (simple hKo' hKc' hP hle hst).resolve_left fun h =>
    h0 ((Submodule.mem_bot ℂ).1 (h ▸ hfW))
  have hf'W : f' ∈ W := hW ▸ (⟨hf', fixi f' hx'⟩ : f' ∈ P ⊓ subgroupFixedVectors (K₀.prod ⊥) ρ)
  rw [← S.heckeOperator_lift_eq hT (fixi f' hx')]
  exact hf'W.2.2

theorem eig_split {Γ : Type} [Group Γ] {p : Γ →* H} {a : H →* Γ} (pa : ∀ g, p (a g) = g)
    (comm : ∀ g δ, p δ = 1 → Commute (a g) δ) {K₀ : Subgroup H} (hKo : IsOpen (K₀ : Set H))
    (hKc : IsCompact (K₀ : Set H)) {ρ : Γ →* Module.End ℂ V} {P : Submodule ℂ V} (hP : Irr ρ P)
    {T : H → ℤ} (hT : HFn K₀ T) (hc : ∀ D, HFn K₀ D → conv K₀ T D = conv K₀ D T)
    {f f' : V} (hf : f ∈ P) (hf' : f' ∈ P) (h0 : f ≠ 0)
    (hx : ∀ c ∈ K₀, ρ (a c) f = f) (hx' : ∀ c ∈ K₀, ρ (a c) f' = f') {t : ℂ}
    (e : hk K₀ (ρ.comp a) T f = t • f) : hk K₀ (ρ.comp a) T f' = t • f' := by
  let m : H × p.ker →* Γ := MonoidHom.noncommCoprod a p.ker.subtype fun g δ => comm g δ δ.2
  have hm : ∀ h l, m (h, l) = a h * l := fun _ _ => rfl
  have hs : Function.Surjective m := fun g =>
    ⟨(p g, ⟨(a (p g))⁻¹ * g, by simp [MonoidHom.mem_ker, pa]⟩), by simp [hm]⟩
  have hi : ∀ c : H, m (c, 1) = a c := fun c => by simp [hm]
  have hρ : (ρ.comp m).comp (MonoidHom.inl H p.ker) = ρ.comp a := by
    ext1 c
    simp [hi]
  have hI : Irr (ρ.comp m) P := by
    refine ⟨hP.1, fun g => hP.2.1 _, fun P' hle hst => hP.2.2 P' hle fun g x hx => ?_⟩
    obtain ⟨z, rfl⟩ := hs g
    exact hst z x hx
  have := eig_prod hKo hKc hI hT hc hf hf' h0 (fun c hc' => by simpa [hi] using hx c hc')
    (fun c hc' => by simpa [hi] using hx' c hc') (t := t) (by rw [hρ]; exact e)
  rwa [hρ] at this

theorem heckeOperator_comp_commute {Γ : Type} [Group Γ] {a : H →* Γ} {K₀ : Subgroup H} {ρ : Γ →* Module.End ℂ V} {T : H → ℤ}
    (hT : HFn K₀ T) {δ : Γ} (h : ∀ g, Commute (a g) δ) (x : V) :
    ρ δ (hk K₀ (ρ.comp a) T x) = hk K₀ (ρ.comp a) T (ρ δ x) := by
  rw [hk_eq hT, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [LinearMap.smul_apply, map_zsmul, MonoidHom.comp_apply]
  congr 1
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, (h _).eq]

theorem exists_eig {Γ : Type} [Group Γ] {p : Γ →* H} {a : H →* Γ} (pa : ∀ g, p (a g) = g)
    (comm : ∀ g δ, p δ = 1 → Commute (a g) δ) {K₀ : Subgroup H} (hKo : IsOpen (K₀ : Set H))
    (hKc : IsCompact (K₀ : Set H)) {ρ : Γ →* Module.End ℂ V} {P : Submodule ℂ V} (hP : Irr ρ P)
    {T : H → ℤ} (hT : HFn K₀ T) (hc : ∀ D, HFn K₀ D → conv K₀ T D = conv K₀ D T)
    {y : V} (hy : y ∈ P) (y0 : y ≠ 0) (hx : ∀ c ∈ K₀, ρ (a c) y = y) (Vg : Subgroup Γ)
    (h1 : ∀ v ∈ Vg, ρ v y = y) (h2 : ∀ v ∈ Vg, p v ∈ K₀) {M : Submodule ℂ V}
    [FiniteDimensional ℂ M] (hM : P ⊓ DefiniteUnitaryGroup.Iso' ρ Vg 1 ≤ M) :
    ∃ t : ℂ, ∀ x ∈ P, (∀ c ∈ K₀, ρ (a c) x = x) → hk K₀ (ρ.comp a) T x = t • x := by
  let W : Submodule ℂ V :=
    { carrier := {x | x ∈ P ∧ (∀ c ∈ K₀, ρ (a c) x = x) ∧ ∀ δ, p δ = 1 → ρ δ y = y → ρ δ x = x}
      add_mem' := fun {u v} hu hv => ⟨add_mem hu.1 hv.1, fun c h => by rw [map_add, hu.2.1 c h, hv.2.1 c h],
        fun δ h h' => by rw [map_add, hu.2.2 δ h h', hv.2.2 δ h h']⟩
      zero_mem' := ⟨zero_mem _, fun c _ => map_zero _, fun δ _ _ => map_zero _⟩
      smul_mem' := fun r x hx => ⟨Submodule.smul_mem _ r hx.1, fun c h => by rw [map_smul, hx.2.1 c h],
        fun δ h h' => by rw [map_smul, hx.2.2 δ h h']⟩ }
  have hWM : W ≤ M := fun z hz => hM ⟨hz.1, DefiniteUnitaryGroup.mem_iso1.2 fun v hv => by
    have e : v = a (p v) * ((a (p v))⁻¹ * v) := by group
    have hp : p ((a (p v))⁻¹ * v) = 1 := by simp [pa]
    have hy' : ρ ((a (p v))⁻¹ * v) y = y := by
      rw [map_mul, Module.End.mul_apply, h1 v hv]
      have := congrArg (ρ (a (p v))⁻¹) (hx _ (h2 v hv))
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at this
      simpa using this.symm
    rw [e, map_mul, Module.End.mul_apply, hz.2.2 _ hp hy', hz.2.1 _ (h2 v hv)]⟩
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWM
  have hyW : y ∈ W := ⟨hy, hx, fun _ _ h => h⟩
  let O := hk K₀ (ρ.comp a) T
  have fixi : ∀ x : V, (∀ c ∈ K₀, ρ (a c) x = x) → x ∈ subgroupFixedVectors K₀ (ρ.comp a) := fun x h =>
    mem_subgroupFixedVectors₂.2 fun c hc' => h c hc'
  have hst : ∀ x ∈ W, O x ∈ W := fun x hx' =>
    ⟨hk_mem (ρ := ρ.comp a) (fun g z hz => hP.2.1 _ _ hz) hT hx'.1,
      fun c h => mem_subgroupFixedVectors₂.1 (heckeOperator_mem_fixedVectors₃ hT (fixi x hx'.2.1)) c h,
      fun δ h h' => by
        rw [heckeOperator_comp_commute hT (fun g => comm g δ h), hx'.2.2 δ h h']⟩
  have : Nontrivial W := ⟨⟨⟨y, hyW⟩, 0, fun e => y0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨t, ht⟩ := Module.End.exists_eigenvalue (O.restrict hst)
  obtain ⟨z, hz⟩ := ht.exists_hasEigenvector
  have ez : O z.1 = t • z.1 := congrArg Subtype.val hz.apply_eq_smul
  have z0 : z.1 ≠ 0 := fun e => hz.2 (Subtype.ext e)
  exact ⟨t, fun x hxP hxf => eig_split pa comm hKo hKc hP hT hc z.2.1 hxP z0 z.2.2.1 hxf ez⟩
end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedVariables false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Cl
open Hk LocalHeckeLift HS

theorem scal : Scal := by
  intro E _ _ _ B _ _ _ _ _ N C S F w ψ j hw
  obtain ⟨a, Sa⟩ := HeckeEigenvalueUniqueness.exists_sec (C := C) hw ψ
  have hT : HFn (KOs w N) (HeckeIndicator₂ w N j) := heckeFunction_heckeIndicator j
  have hq : ∀ η ∈ sup hT, η.out ∈ HeckeDoubleCoset₂ w N j := fun η hη => by
    by_contra hn
    exact (mem_sup hT).1 hη (Set.indicator_of_notMem hn _)
  have hinj : Set.InjOn (fun η : GLw w N ⧸ KOs w N => a η.out) (sup hT : Set _) := fun η _ η' _ e => by
    have : η.out = η'.out := by
      have := congrArg (splitPlaceProjection C ψ) e
      simpa [Sa.pa] using this
    rw [← QuotientGroup.out_eq' η, ← QuotientGroup.out_eq' η', this]
  refine ⟨(sup hT).image fun η => a η.out, fun b hb => ?_, fun g hg hgT => ?_, ?_⟩
  · obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨Sa.gv _, by rw [Sa.pa]; exact hq η hη⟩
  · let η : GLw w N ⧸ KOs w N := QuotientGroup.mk (splitPlaceProjection C ψ g)
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (KOs w N) (splitPlaceProjection C ψ g)
    have ho : η.out = splitPlaceProjection C ψ g * c := hc
    have hηT : η.out ∈ HeckeDoubleCoset₂ w N j := by rw [ho]; exact mul_mem_Tset_right c.2 hgT
    have hηs : η ∈ sup hT := (mem_sup hT).2 (by
      rw [show HeckeIndicator₂ w N j η.out = 1 from Set.indicator_of_mem hηT _]; exact one_ne_zero)
    refine ⟨a η.out, ⟨Finset.mem_image.2 ⟨η, hηs, rfl⟩, mul_mem (inv_mem (Sa.gv _)) hg, ?_⟩, ?_⟩
    · rw [map_mul, map_inv, Sa.pa]
      refine (mem_kos _).1 ?_
      rw [ho, mul_inv_rev, inv_mul_cancel_right]
      exact inv_mem c.2
    · rintro b ⟨hb, hb'⟩
      obtain ⟨η', hη', rfl⟩ := Finset.mem_image.1 hb
      have h2 : (η'.out)⁻¹ * splitPlaceProjection C ψ g ∈ KOs w N := by
        have := hb'.2
        rw [map_mul, map_inv, Sa.pa] at this
        exact (mem_kos _).2 this
      have e : η' = η := by
        conv_lhs => rw [← QuotientGroup.out_eq' η']
        exact QuotientGroup.eq.2 h2
      rw [e]
  · intro κ _ _ τ π hc
    have hP : HS.Irr (act τ) π := ⟨hc.2.1, hc.2.2.1, hc.2.2.2⟩
    have key : ∀ y, (∀ u ∈ Kw C ψ, act τ u y = y) → ∑ b ∈ (sup hT).image (fun η => a η.out), act τ b y =
        hk (KOs w N) ((act τ).comp a) (HeckeIndicator₂ w N j) y := fun y hy => by
      rw [Finset.sum_image hinj, hk_eq hT, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun η hη => ?_
      rw [show HeckeIndicator₂ w N j η.out = 1 from Set.indicator_of_mem (hq η hη) _]
      simp
    by_cases h : ∃ y ∈ π, y ≠ 0 ∧ ∀ u ∈ Kw C ψ, act τ u y = y
    · obtain ⟨y, hy, y0, hyf⟩ := h
      obtain ⟨e, -, -, -⟩ := F.cmp
      have := e.index_nonempty
      let Vg : Subgroup (FiniteAdelicUnitaryGroup₄ B C) := AutomorphicComparison.stab (act τ) y ⊓ (KOs w N).comap (splitPlaceProjection C ψ)
      have Vo : IsOpen (Vg : Set (FiniteAdelicUnitaryGroup₄ B C)) :=
        (isOpen_stabilizer_of_mem_SF (hc.1 hy)).inter (HeckeEigenvalueUniqueness.kos_open.preimage (F.facts.continuous_splitMatrixComponent ψ))
      have := iso_fin (Δ := RationalPoints B C) (J := Vg) τ 1 (cls_fin e C Vg Vo)
      obtain ⟨t, ht⟩ := ParahoricTrace₂.exists_eig (p := splitPlaceProjection C ψ) (a := a) Sa.pa Sa.comm HeckeEigenvalueUniqueness.kos_open HeckeEigenvalueUniqueness.kos_compact hP hT
        (fun D hD => conv_comm hT hD) hy y0 (fun c hc' => hyf _ (Sa.kw hc')) Vg (fun v hv => hv.1) (fun v hv => hv.2)
        (M := SmoothAlgebraicForms (RationalPoints B C) τ ⊓ Iso' (act τ) Vg 1) (inf_le_inf_right _ hc.1)
      exact ⟨t, fun x hx hxf => by
        rw [key x hxf]; exact ht x hx fun c hc' => hxf _ (Sa.kw hc')⟩
    · refine ⟨0, fun x hx hxf => ?_⟩
      have : x = 0 := by
        by_contra h0
        exact h ⟨x, hx, h0, hxf⟩
      subst this
      simp
end Cl
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Cl
variable {k : Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)} (F : Frame n B C S)
theorem Gv_le_Aw_of_not_mem {T : Set (Pl k)} (hc : ∀ w, conjPlace k w ∈ T → w ∈ T) {w} (hw : w ∉ T) : LocalUnitarySubgroup₂ B C w ≤ TrivialComponentsSubgroup B C T :=
  fun g hg => mem_trivialComponentsSubgroup_iff.2 fun u hu => mem_Gv'.1 hg u (fun e => hw (e ▸ hu)) fun e => hw (hc w (e ▸ hu))
theorem exists_hecke_operators_heckePoly (sc : Scal) {T : Set (Pl k)} (hc : ∀ w, conjPlace k w ∈ T → w ∈ T) (hS : ∀ w ∈ S, w ∈ T) :
    ∃ JJ : Pl k × ℕ → Finset (FiniteAdelicUnitaryGroup₄ B C), (∀ i, ∀ g ∈ JJ i, g ∈ TrivialComponentsSubgroup B C T) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) π, Const (RationalPoints B C) τ π →
        ∀ y ∈ π, y ≠ 0 → (∀ g ∈ F.K ⊓ TrivialComponentsSubgroup B C T, act τ g y = y) → ∃ t : Pl k × ℕ → ℂ,
          (∀ i, ∑ a ∈ JJ i, act τ a y = t i • y) ∧ ∀ w ∉ T, conjPlace k w ≠ w → ∃ ψ : Spl B n w,
            HasHeckePolynomialAt C τ π ψ (hpoly n (qw w) fun j => t (w, j)) := by
  choose J h1 h2 h3 using fun (w : Pl k) (h : w ∉ T ∧ conjPlace k w ≠ w) (j : ℕ) =>
    sc k B n C S F w (F.ψ w fun e => h.1 (hS w e)) j h.2
  refine ⟨fun i => if h : i.1 ∉ T ∧ conjPlace k i.1 ≠ i.1 then J i.1 h i.2 else ∅, fun i g hg => ?_,
    fun κ _ _ τ π hπ y hy y0 hf => ?_⟩
  · beta_reduce at hg
    split_ifs at hg with h
    · exact Gv_le_Aw_of_not_mem hc h.1 (h1 _ h _ g hg).1
    · simp at hg
  have fx : ∀ w (h : w ∉ T ∧ conjPlace k w ≠ w), ∀ u ∈ Kw C (F.ψ w fun e => h.1 (hS w e)), act τ u y = y :=
    fun w h u hu => hf u ⟨((mem_Kw_iff₂ F _ h.2 u).1 hu).1, Gv_le_Aw_of_not_mem hc h.1 hu.1⟩
  have : ∀ i : Pl k × ℕ, ∃ t : ℂ, ∑ a ∈ (if h : i.1 ∉ T ∧ conjPlace k i.1 ≠ i.1 then J i.1 h i.2 else ∅),
      act τ a y = t • y := fun i => by
    split_ifs with h
    · obtain ⟨t, ht⟩ := h3 _ h i.2 κ τ π hπ
      exact ⟨t, ht y hy (fx _ h)⟩
    · exact ⟨0, by simp⟩
  choose t ht using this
  refine ⟨t, ht, fun w a b => ⟨_, y, hy, y0, fx w ⟨a, b⟩, _, fun j _ => ⟨J w ⟨a, b⟩ j, h1 _ _ _, h2 _ _ _, ?_⟩, rfl⟩⟩
  have := ht (w, j)
  rwa [dif_pos ⟨a, b⟩] at this

theorem comm_fix {κ : Type} [Fintype κ] [DecidableEq κ] {τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ} {T : Set (Pl k)}
    (H : FrameFacts F) (hS : ∀ w ∈ S, w ∈ T) {g} (hg : g ∈ TrivialComponentsSubgroup B C T) :
    ∀ x ∈ TrivialComponentsSubgroup B C (S : Set (Pl k))ᶜ, ∀ y, act τ g (act τ x y) = act τ x (act τ g y) := fun x hx y => by
  rw [← Module.End.mul_apply, ← map_mul, H.comm (a := g) (b := x) fun w => (em (w ∈ S)).imp
    (fun h => mem_trivialComponentsSubgroup_iff.1 hg w (hS w h)) (mem_trivialComponentsSubgroup_iff.1 hx w), map_mul, Module.End.mul_apply]

theorem cgL_of (tw' : Tw) (w0 : W0) (sc : Scal) (soft : UnitaryBaseChange.UnitaryBasicFacts) (s4 : Soft4') : Cg.CgL := by
  intro k _ _ B _ _ _ _ _ n C S A a π l _ ι unr odd n1 D hA hS hI hl W₀ _ hW
  obtain ⟨-, ⟨F, hyp⟩, -, -⟩ := soft k B n C S A unr odd n1 D
  obtain ⟨cr, ty⟩ := w0 soft s4 k B n C S A unr odd n1 D
  have N := reducedNormStatement_holds n k B (by omega) D.central D.dim
  have H := F.facts
  have := H.top
  obtain ⟨τ, τ1, τ2, τ3⟩ := tauL F N ι a fun w h => (hl w h).2
  have hπ := ((tw' k B n C S F A a τ τ1).2 π).1 hA
  set π' := π.map (tw τ).toLinearMap
  let T : Set (Pl k) := {w | ¬ HasNonzeroFixedVector τ π' (F.K ⊓ LocalUnitarySubgroup₂ B C w : Subgroup (FiniteAdelicUnitaryGroup₄ B C))} ∪ S ∪ {w | (l : 𝓞 k) ∈ w.asIdeal}
  have Tf : T.Finite := ((bad_fin F hπ).union S.finite_toSet).union (fin_over (Fact.out : l.Prime).ne_zero)
  have Tc : ∀ w, conjPlace k w ∈ T → w ∈ T := by
    rintro w ((h | h) | h)
    · exact .inl (.inl (by rwa [Set.mem_ofPred_eq, localUnitarySubgroup_conjPlace] at h))
    · exact .inl (.inr (cPl_cPl w ▸ (D.spl _ h).2))
    · exact .inr ((nat_c w l).1 h)
  have TS : ∀ w ∈ S, w ∈ T := fun w h => .inl (.inr h)
  have τT : ∀ g ∈ TrivialComponentsSubgroup B C T, τ g = 1 := fun g hg => τ2 g (mem_trivialComponentsSubgroup_iff.2 fun u hu => mem_trivialComponentsSubgroup_iff.1 hg u (.inr hu))
  have τS : ∀ g ∈ TrivialComponentsSubgroup B C (S : Set (Pl k))ᶜ, τ g = 1 := fun g hg =>
    τ2 g (mem_trivialComponentsSubgroup_iff.2 fun u hu => mem_trivialComponentsSubgroup_iff.1 hg u (hl u hu).2)
  have Ti : ∀ w, conjPlace k w = w → w ∉ T := by
    rintro w hw ((h | h) | h)
    · exact h (fixed_map_twist (hI w hw _ (hyp w hw)))
    · exact (D.spl w h).1 hw
    · exact (hl w h).1 hw
  have TR : ∀ w ∉ Tf.toFinset \ W₀, conjPlace k w ≠ w → (l : 𝓞 k) ∉ w.asIdeal → w ∉ T := fun w h hc h' hT => by
    have hw : w ∈ W₀ := by
      by_contra e
      exact h (Finset.mem_sdiff.2 ⟨Tf.mem_toFinset.2 hT, e⟩)
    obtain ⟨ψ, P, hP⟩ := hW w hw
    have nS := not_mem_of_split D n1 ψ
    obtain ⟨f, f1, f2, f3, -⟩ := HeckeEigenvalueUniqueness.hpoly_tr (ψ := F.ψ w nS) hc hA.2.2.1 hP
    rcases hT with (e | e) | e
    · exact e (fixed_map_twist ⟨f, f1, f2, fun u hu => f3 u ((mem_Kw_iff₂ F nS hc u).2 hu)⟩)
    · exact nS e
    · exact h' e
  obtain ⟨f, f1, f0, f2⟩ := H.glob hπ T fun w hw => by
    by_contra e
    exact hw (.inl (.inl e))
  choose σ sc' d r irr jl j j0 j1 j2 using fun s : S => hS s.1 s.2
  have ts := fun s : S => containsDivisionType_of_typeOperator_ne_zero F N D hπ s.2 (irr s) ((tw τ).toLinearMap ∘ₗ j s)
    (fun e => j0 s (LinearMap.ext fun y => (tw τ).map_eq_zero_iff.1 (DFunLike.congr_fun e y)))
    (fun y => ⟨_, j1 s y, rfl⟩) fun g hg y => by
      change tw τ (j s _) = act τ g (tw τ _)
      rw [j2 s g hg, tw_act]
  obtain ⟨e, he, e0, e1⟩ := word (ρ' := act (o1 (FiniteAdelicUnitaryGroup₄ B C))) (H := TrivialComponentsSubgroup B C (S : Set (Pl k))ᶜ) Finset.univ hπ.2.2.1
    {ρ | (∀ g, ∀ x ∈ ρ, act (o1 _) g x ∈ ρ) ∧ ∀ s : S, ∀ x ∈ ρ, ∀ g ∈ TypeKernelLevel F s.1 (r s), act (o1 _) g x = x}
    (fun _ h => h.1) (fun (s : S) ρ => ContainsDivisionType n s.1 (r s) ρ) (fun s _ v hv v0 => by
      obtain ⟨e, a1, a2, a3⟩ := (ts s).2 v hv v0
      exact ⟨e, a1, a2, fun ρ h => a3 ρ h.1 (h.2 s)⟩) f1 f0
  obtain ⟨JJ, J1, J2⟩ := exists_hecke_operators_heckePoly F sc Tc TS
  obtain ⟨t, t1, t2⟩ := J2 _ τ π' hπ _ (GroupAlgebraPairImage.st1 he (fun g _ => hπ.2.2.1 g) f1) e0 fun g hg => by
    have := GroupAlgebraPairImage.int (ρ' := act τ) (e := (e.1, e.1)) ?_ (act τ g) (comm_fix F H TS hg.2) f
    · rw [this, f2 g hg]
    · exact GroupAlgebraPairImage.diag_fst_mem_groupAlgebraPairImage he
  obtain ⟨α, α1, α2⟩ := core (ι := ι) H.K_open H.K_cpt (fc F (by omega)) τ3 (hπ.1 f1) τS
    {g | g ∈ F.K ⊓ TrivialComponentsSubgroup B C T ∨ ∃ s : S, g ∈ TypeKernelLevel F s.1 (r s)} (by
      rintro g (h | ⟨s, h⟩)
      · exact ⟨h.1, τT g h.2, f2 g h⟩
      · exact ⟨h.1.1, τS g (Gv_le_Aw_compl D s.2 h.1.2), (ts s).1 f f1 g h⟩) JJ (fun i g hg => τT g (J1 i g hg)) he e0 t t1 cr
    (fun ρ t => Const (RationalPoints B C) (tr1 _) ρ ∧ (∀ w ∈ S, ∃ σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) w), UnitaryBaseChange.LocalJacquetLanglandsComponent ρ w σ) ∧
      (∀ w, conjPlace k w = w → ∃ H, DefiniteUnitaryGroup.Hyp B n C w H ∧ HasNonzeroFixedVector UnitaryBaseChange.t1 ρ H) ∧ ∀ w ∉ T, conjPlace k w ≠ w → ∃ ψ : Spl B n w,
        HasHeckePolynomialAt C (tr1 _) ρ ψ (hpoly n (qw w) fun j => t (w, j))) fun ρ hρ u hu fu u0 => by
      have u1 : u ≠ 0 := fun h => u0 (by rw [h, map_zero])
      obtain ⟨s, s1, s2⟩ := J2 _ _ ρ hρ _ (GroupAlgebraPairImage.st2 he (fun g _ => hρ.2.2.1 g) hu) u0 fun g hg => by
        have := GroupAlgebraPairImage.int (ρ := act (o1 _)) (e := (e.2, e.2)) (GroupAlgebraPairImage.diag2 he) (act (o1 _) g) (comm_fix F H TS hg.2) u
        rw [this, fu g (.inl hg)]
      refine ⟨s, s1, hρ, fun w hw => ?_, fun w hw => ⟨_, hyp w hw, u, hu, u1, fun g hg =>
        fu g (.inl ⟨hg.1, Gv_le_Aw_of_not_mem Tc (Ti w hw) hg.2⟩)⟩, s2⟩
      obtain ⟨j', c1, c2, c3⟩ := e1 ρ ⟨hρ.2.2.1, fun s => fixall hρ.irr _ (normal_Jn F N s.2 _) hu u1
        fun g hg => fu g (.inr ⟨s, hg⟩)⟩ u hu u0 ⟨w, hw⟩ (Finset.mem_univ _)
      exact ty ρ hρ w hw _ (sc' ⟨w, hw⟩) _ _ (irr ⟨w, hw⟩) (jl ⟨w, hw⟩) j' c1 c2 c3
  choose m b ρ b1 b2 using α2
  refine ⟨Tf.toFinset \ W₀, α, fun i => Fin (m i), fun _ => inferInstance, b, ρ, Finset.sdiff_disjoint, b1,
    fun w h1 h2 h3 => ?_, fun i j => ⟨(b2 i j).1, (b2 i j).2.1, (b2 i j).2.2.1, fun w h1 h2 h3 =>
      (b2 i j).2.2.2 w (TR w h1 h2 h3) h2⟩⟩
  obtain ⟨ψ, h⟩ := t2 w (TR w h1 h2 h3) h2
  exact ⟨ψ, by simpa only [α1] using hpoly_twistIdentification h⟩
end UnitarySimilitudeShimura.Cl
theorem UnitarySimilitudeShimura.Cg.cgL (soft : UnitaryBaseChange.UnitaryBasicFacts) (s4 : UnitarySimilitudeShimura.Cl.Soft4') : UnitarySimilitudeShimura.Cg.CgL :=
  UnitarySimilitudeShimura.Cl.cgL_of UnitarySimilitudeShimura.Cl.twistIdentification_holds UnitarySimilitudeShimura.Cl.w0 UnitarySimilitudeShimura.Cl.scal soft s4
end
end
section
namespace UnitarySimilitudeShimura
theorem galoisRep_cuspidal_GL_of_unitary (h : GaloisRepWeightZeroUnitary) (ub : UnitaryBaseChangeInputs) (s4 : Cl.Soft4') (i : AutomorphicTensorProduct.In) (f : AutomorphicTensorProduct.Fl) : GaloisRepOfCuspidalGL :=
  galoisRep_cuspidal_GL_of_split (stG0 h (stCong' h ub Cg.uniqH_holds (Cg.cgL ub.soft s4)) ub i fun _ _ _ => unr_of) stQ (baseChangePreservesAdmissible_holds i f) i f crystallineSemisimplificationTwist_holds
end UnitarySimilitudeShimura
end
