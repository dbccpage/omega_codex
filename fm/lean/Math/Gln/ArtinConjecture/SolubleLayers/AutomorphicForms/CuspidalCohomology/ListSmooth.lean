import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.ListDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.ComplexModel
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology
open NumberField Filter Matrix ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ finitePlaceInclusion₂ cpt)
open Z.K (cob)
open Cl AdelicRules
namespace ClassesAllLevels
variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {δ H : Type} [Fintype δ] [DecidableEq δ] [AddCommGroup H] [Module ℂ H]
  {V : GL (Fin N) K →* Matrix δ δ ℂ} {U U' : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {θ : AdelicCochain K N ℂ δ} {E : RamanujanSelberg.Pl K → Polynomial ℂ}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

variable (K) in
theorem nonempty_place₅ : Nonempty (RamanujanSelberg.Pl K) := (Ideal.exists_maximal (𝓞 K)).elim fun I h =>
  ⟨I, h.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField h (RingOfIntegers.not_isField _)⟩

theorem isCx_heckeOperator {I : Type} (s : Finset I) (x : I → FiniteAdelicGeneralLinear₂ K N) (e : ℂ) (h : IsComplexCochain V U θ)
    (r : ∀ u ∈ U', ∀ t a, hop s x e θ t (a * u) = hop s x e θ t a) : IsComplexCochain V U' (hop s x e θ) :=
  ⟨by ext1; simp [heckeOperator_apply₂, h.nil], by simp [heckeOperator_apply₂, sub_vecMul, smul_vecMul, sum_vecMul, mul_assoc, h.left], r⟩

variable (V) in
def classes (H : RamanujanSelberg.Pl K → Polynomial ℂ) (o : IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N))) (le : ∀ u ∈ U, ∀ w, cpt w u ∈ RamanujanSelberg.KO w N) : Submodule ℂ (AdelicCochain K N ℂ δ) where
  carrier := {θ | IsClass (IsComplexCochain V U) H θ}
  zero_mem' := ⟨(cx V U).zero_mem, fun _ _ => rfl, map_zero cochainCoboundaryEnd, .of_forall fun _ _ _ _ _ => ⟨0, ((cx V U).map cochainCoboundaryEnd).zero_mem⟩⟩
  smul_mem' c θ h := ⟨(cx V U).smul_mem c h.mem, fun t l => by simp [h.deg t l], (map_smul cochainCoboundaryEnd c θ).trans (smul_eq_zero_of_right c h.closed),
    h.eig.mono fun _ k ϖ u j l => (k ϖ u j l).imp fun _ => by simp only [iter_sph, map_smul]; exact ((cx V U).map cochainCoboundaryEnd).smul_mem c⟩
  add_mem' {θ θ'} h h' := by
    refine ⟨(cx V U).add_mem h.mem h'.mem, fun t l => by simp [h.deg t l, h'.deg t l], (LinearMap.ker cochainCoboundaryEnd).add_mem h.closed h'.closed, ?_⟩
    filter_upwards [h.eig, h'.eig, eventually_jF_mem (o.mem_nhds U.one_mem)] with w a b c ϖ u j l
    obtain ⟨m, a⟩ := a ϖ u j l
    obtain ⟨n, b⟩ := b ϖ u j l
    generalize (RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin N) _) = y, eigen w (H w) j = e at a b
    have st : Set.MapsTo (fun θ : AdelicCochain K N ℂ δ => sph w y θ - e • θ) ((cx V U).map cochainCoboundaryEnd) ((cx V U).map cochainCoboundaryEnd) := by
      rintro _ ⟨β, k, rfl⟩
      simp only [sph_eq]
      refine ⟨_, isCx_heckeOperator _ _ _ k fun u m t a => ?_, coboundary_hop_comm ..⟩
      rw [heckeOperator_mul_right₃ (fun g m => k.right _ (c g m)) (le u m w) (A := 1) (by simp [k.right u m]), vecMul_one]
    have := add_mem (st.iterate n a) (st.iterate m b)
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm n, iter_sph, iter_sph, ← map_add, ← iter_sph] at this
    exact ⟨_, this⟩

theorem eventually_cpt (a : FiniteAdelicGeneralLinear₂ K N) : ∀ᶠ w in cofinite, cpt w a ∈ RamanujanSelberg.KO w N := by
  have (a : FiniteAdelicGeneralLinear₂ K N) : ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, ∃ m : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers K), m.map (algebraMap _ _) = (cpt w a).val :=
    (eventually_all.2 fun i => eventually_all.2 fun j => (a.val i j).2).mono fun w h => ⟨.of fun i j => ⟨_, h i j⟩, rfl⟩
  filter_upwards [this a, this a⁻¹] with w ⟨m, e⟩ ⟨n, d⟩
  exact ⟨Units.mkOfMulEqOne m n (Matrix.map_injective (f := algebraMap _ (w.adicCompletion K)) Subtype.val_injective <| by
    dsimp only; rw [Matrix.map_mul, e, d, map_inv, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]), Units.ext e⟩

theorem isClass_heckeOperator {I : Type} (o : IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N))) (h : IsClass (IsComplexCochain V U) E θ) (s : Finset I) (g : I → FiniteAdelicGeneralLinear₂ K N)
    (pres : ∀ {θ}, IsComplexCochain V U θ → IsComplexCochain V U' (hop s g 0 θ)) : IsClass (IsComplexCochain V U') E (hop s g 0 θ) := by
  refine ⟨pres h.mem, fun t l => by funext a; simp [Cl.heckeOperator_apply₂, h.deg t l], by rw [Cl.coboundary_hop_comm, h.closed, LinearMap.map_zero], ?_⟩
  filter_upwards [h.eig, Cl.eventually_jF_mem (o.mem_nhds U.one_mem), s.eventually_all.2 fun x _ => eventually_cpt (g x)] with w a b c ϖ u j l
  obtain ⟨n, ζ, m, e⟩ := a ϖ u j l
  generalize (RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin N) _) = y, eigen w (E w) j = r at e
  have same {θ} (h : IsComplexCochain V U θ) : Cl.hop s g 0 θ = Cl.hop s (fun x => part ({w}ᶜ : Set (RamanujanSelberg.Pl K)) (g x)) 0 θ := by
    simp only [Cl.heckeOperator_apply₂, zero_smul, sub_zero]
    refine funext₂ fun t a => Finset.sum_congr rfl fun x m => .symm ?_
    rw [← h.right _ (b _ (c x m)), localEmbedding_cpt_eq_part, mul_assoc, part_comm disjoint_compl_left, part_mul_compl]
  refine ⟨n, _, pres m, ?_⟩
  rw [same m, same h.mem, Cl.coboundary_hop_comm, e]
  refine Function.Commute.iterate_right (fun θ => ?_) n θ
  simp only [Cl.sph_eq, Cl.heckeOperator_apply₂, zero_smul, sub_zero, Finset.sum_sub_distrib, Finset.smul_sum]
  funext t a
  rw [Finset.sum_comm]
  simp only [fun (x : FiniteAdelicGeneralLinear₂ K N) g => (Cl.commute_localEmbedding₃ (w := w) (a := part ({w}ᶜ : Set (RamanujanSelberg.Pl K)) x) (by simp) g).right_comm]


theorem exists_le (o : IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N))) : ∃ W ≤ U, IsOpen (W : Set (FiniteAdelicGeneralLinear₂ K N)) ∧ ∀ u ∈ W, ∀ w, cpt w u ∈ RamanujanSelberg.KO w N := by
  obtain ⟨W, le, n, J, m, k, -⟩ := exists_neat_product_subgroup o (nonempty_place₅ K).some
  exact ⟨W, le, n.isOpen, fun u h w => k w ((m u).1 h w)⟩

theorem isCx_mono (le : U' ≤ U) (θ) (h : IsComplexCochain V U θ) : IsComplexCochain V U' θ := ⟨h.1, h.2, fun u m => h.3 u (le m)⟩

variable (V E) in
def cls : Submodule ℂ (AdelicCochain K N ℂ δ) where
  carrier := {θ | ∃ U : Subgroup (FiniteAdelicGeneralLinear₂ K N), IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N)) ∧ IsClass (IsComplexCochain V U) E θ}
  zero_mem' := let ⟨U, _, o, k⟩ := exists_le (K := K) (N := N) (U := ⊤) isOpen_univ; ⟨U, o, (classes V E o k).zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨U, o, a⟩ ⟨U', o', b⟩
    obtain ⟨W, le, o, k⟩ := exists_le (U := U ⊓ U') (o.inter o')
    rw [le_inf_iff] at le
    exact ⟨W, o, (classes V E o k).add_mem (class_mono a (isCx_mono le.1)) (class_mono b (isCx_mono le.2))⟩
  smul_mem' := by
    rintro c _ ⟨U, o, a⟩
    obtain ⟨W, le, o, k⟩ := exists_le o
    exact ⟨W, o, (classes V E o k).smul_mem c (class_mono a (isCx_mono le))⟩

variable (V) in
def coboundariesAllLevels : Submodule ℂ (AdelicCochain K N ℂ δ) where
  carrier := {θ | ∃ U : Subgroup (FiniteAdelicGeneralLinear₂ K N), IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N)) ∧ Exact (IsComplexCochain V U) θ}
  zero_mem' := ⟨⊤, isOpen_univ, ((cx V ⊤).map cochainCoboundaryEnd).zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨U, o, x, a, e⟩ ⟨U', o', y, b, d⟩
    exact ⟨U ⊓ U', o.inter o', ((cx V (U ⊓ U')).map cochainCoboundaryEnd).add_mem ⟨x, isCx_mono inf_le_left _ a, e⟩ ⟨y, isCx_mono inf_le_right _ b, d⟩⟩
  smul_mem' := by rintro c _ ⟨U, o, a⟩; exact ⟨U, o, ((cx V U).map cochainCoboundaryEnd).smul_mem c a⟩

theorem levels (M : Submodule ℂ (AdelicCochain K N ℂ δ)) (P : Subgroup (FiniteAdelicGeneralLinear₂ K N) → AdelicCochain K N ℂ δ → Prop)
    (sm : ∀ U (c : ℂ) θ, P U θ → P U (c • θ))
    (mem : ∀ {θ}, θ ∈ M ↔ ∃ U : Subgroup (FiniteAdelicGeneralLinear₂ K N), IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N)) ∧ P U θ) (inv : ∀ U θ, P U θ → ∀ u ∈ U, ∀ t a, θ t (a * u) = θ t a)
    (h : ∀ (U U' : Subgroup (FiniteAdelicGeneralLinear₂ K N)) θ (I : Type) (s : Finset I) (g : I → FiniteAdelicGeneralLinear₂ K N), IsOpen (U : Set (FiniteAdelicGeneralLinear₂ K N)) → P U θ →
      (∀ θ, IsComplexCochain V U θ → IsComplexCochain V U' (hop s g 0 θ)) → P U' (hop s g 0 θ)) :
    (∀ g, ∀ θ ∈ M, right g θ ∈ M) ∧ ∀ {U}, IsNeat U → ∀ θ, P U θ ↔ θ ∈ M ∧ ∀ u ∈ U, right u θ = θ := by
  refine ⟨fun g θ m => ?_, fun {U} n θ => ⟨fun k => ⟨mem.2 ⟨U, n.isOpen, k⟩, fun u m => funext₂ (inv U θ k u m)⟩, fun k => ?_⟩⟩
  · obtain ⟨U, o, k⟩ := mem.1 m
    have := h U (U.comap (MulAut.conj g⁻¹).toMonoidHom) θ _ {g} id o k fun θ c => isCx_heckeOperator _ _ _ c fun u m t a => by
      simpa [heckeOperator_apply₂, mul_assoc] using c.right _ m t (a * g)
    simp only [heckeOperator_apply₂, zero_smul, sub_zero, Finset.sum_singleton] at this
    exact mem.2 ⟨_, by exact o.preimage (IsTopologicalGroup.continuous_conj g⁻¹), this⟩
  · obtain ⟨W, o, c⟩ := mem.1 k.1
    obtain ⟨I, _, _, g, e⟩ := exists_mean n.compact o
    have := sm _ (Fintype.card I : ℂ)⁻¹ _ <| h W U θ I .univ (g · |>.1) o c fun θ c => isCx_heckeOperator _ _ _ c fun u m t a => by
      simpa [heckeOperator_apply₂, mul_assoc] using e (fun x => θ t (a * x.1)) (fun x y m => by rw [Subgroup.coe_mul, ← mul_assoc, c.right _ m]) ⟨u, m⟩
    have i (i t a) : θ t (a * (g i).1) = θ t a := congrFun₂ (k.2 _ (g i).2) t a
    exact (congrArg (P U) (by funext t a j; simp [heckeOperator_apply₂, i])).mp this

variable (V E)

theorem cls_spec : (∀ g, ∀ θ ∈ cls V E, right g θ ∈ cls V E) ∧
    ∀ {U}, IsNeat U → ∀ θ, IsClass (IsComplexCochain V U) E θ ↔ θ ∈ cls V E ∧ ∀ u ∈ U, right u θ = θ :=
  levels (V := V) _ (fun U => IsClass (IsComplexCochain V U) E) (fun U c θ h => ⟨(cx V U).smul_mem c h.mem, fun t l => by simp [h.deg t l],
    (map_smul cochainCoboundaryEnd c θ).trans (smul_eq_zero_of_right c h.closed),
    h.eig.mono fun _ k ϖ u j l => (k ϖ u j l).imp fun _ => by simp only [iter_sph, map_smul]; exact ((cx V U).map cochainCoboundaryEnd).smul_mem c⟩)
    .rfl (fun _ _ h => h.mem.right) fun _ _ _ _ s g o h k => isClass_heckeOperator o h s g (k _)

theorem coboundaries_spec : (∀ g, ∀ θ ∈ coboundariesAllLevels V, right g θ ∈ coboundariesAllLevels V) ∧ ∀ {U}, IsNeat U → ∀ θ, Exact (IsComplexCochain V U) θ ↔ θ ∈ coboundariesAllLevels V ∧ ∀ u ∈ U, right u θ = θ :=
  levels (V := V) _ (fun U => Exact (IsComplexCochain V U)) (fun U c _ => ((cx V U).map cochainCoboundaryEnd).smul_mem c) .rfl
    (by rintro U _ ⟨θ, h, rfl⟩ u m t a; simp only [Z.K.cob_apply, h.right u m])
    (by rintro _ _ _ _ s g - ⟨θ, h, rfl⟩ k; exact ⟨_, k _ h, coboundary_hop_comm ..⟩)

end ArtinSoluble.X.CuspidalCohomology.ClassesAllLevels
