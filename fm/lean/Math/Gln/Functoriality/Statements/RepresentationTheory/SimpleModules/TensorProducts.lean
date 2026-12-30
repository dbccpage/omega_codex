import Gln.Functoriality.Statements.Statements.LanglandsQuotients.IrreducibilityStatements
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.OrthogonalProjection
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.PositiveForms
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
section
open scoped Classical TensorProduct
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.FiniteIrreducibilityStep
section gen
variable {G L Y : Type} [Group G] [AddCommGroup L] [Module ℂ L] [AddCommGroup Y] [Module ℂ Y]
def HasScalarCommutant (ρ : Representation ℂ G L) : Prop :=
  ∀ T : L →ₗ[ℂ] L, (∀ g x, T (ρ g x) = ρ g (T x)) → ∃ c : ℂ, ∀ x, T x = c • x
theorem alg_mem (ρ : Representation ℂ G L) (U : Submodule ℂ L) (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U)
    (a : MonoidAlgebra ℂ G) (x) (hx : x ∈ U) : ρ.asAlgebraHom a x ∈ U := by
  induction a using MonoidAlgebra.induction_on with
  | of g => simpa using hU g x hx
  | add a b ha hb => rw [map_add]; exact U.add_mem ha hb
  | smul c a ha => rw [map_smul]; exact U.smul_mem c ha
theorem alg_eqv (ρ : Representation ℂ G L) (σ : Representation ℂ G Y) (T : L →ₗ[ℂ] Y) (hT : ∀ g x, T (ρ g x) = σ g (T x))
    (a : MonoidAlgebra ℂ G) (x) : T (ρ.asAlgebraHom a x) = σ.asAlgebraHom a (T x) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => simpa using hT g x
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul c a ha => simp only [map_smul, LinearMap.smul_apply, ha]
theorem alg_span (ρ : Representation ℂ G L) (a : MonoidAlgebra ℂ G) :
    ρ.asAlgebraHom a ∈ Submodule.span ℂ (Set.range fun g => ρ g) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => exact Submodule.subset_span ⟨g, by simp⟩
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
abbrev groupAlgebraModule (ρ : Representation ℂ G L) : Module (MonoidAlgebra ℂ G) L := Module.compHom L ρ.asAlgebraHom.toRingHom
theorem groupAlgebra_isScalarTower (ρ : Representation ℂ G L) : letI := groupAlgebraModule ρ; IsScalarTower ℂ (MonoidAlgebra ℂ G) L := by
  letI := groupAlgebraModule ρ
  exact ⟨fun c a x => by
    show ρ.asAlgebraHom (c • a) x = c • ρ.asAlgebraHom a x
    rw [map_smul]; rfl⟩
theorem of_smul (ρ : Representation ℂ G L) (g : G) (x : L) :
    ρ.asAlgebraHom (MonoidAlgebra.of ℂ G g) x = ρ g x := by simp
def groupAlgebraSubmodule (ρ : Representation ℂ G L) (U : Submodule ℂ L) (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) :
    letI := groupAlgebraModule ρ; Submodule (MonoidAlgebra ℂ G) L :=
  letI := groupAlgebraModule ρ
  { toAddSubmonoid := U.toAddSubmonoid, smul_mem' := fun a x hx => alg_mem ρ U hU a x hx }
theorem groupAlgebra_isSimpleModule (ρ : Representation ℂ G L) (hi : SymplecticTransfer.Irred ρ) : letI := groupAlgebraModule ρ; IsSimpleModule (MonoidAlgebra ℂ G) L := by
  letI := groupAlgebraModule ρ
  haveI := groupAlgebra_isScalarTower ρ
  haveI := hi.1
  haveI : Nontrivial (Submodule (MonoidAlgebra ℂ G) L) := (Submodule.nontrivial_iff _).2 hi.1
  haveI : IsSimpleOrder (Submodule (MonoidAlgebra ℂ G) L) := ⟨fun W => by
    rcases hi.2 (W.restrictScalars ℂ) (fun g x hx => by
      rw [← of_smul]; exact W.smul_mem (MonoidAlgebra.of ℂ G g) hx) with e | e
    · exact Or.inl ((Submodule.restrictScalars_eq_bot_iff ℂ _ _).1 e)
    · exact Or.inr ((Submodule.restrictScalars_eq_top_iff ℂ _ _).1 e)⟩
  exact ⟨⟩
theorem dens (ρ : Representation ℂ G L) (hi : SymplecticTransfer.Irred ρ) (hs : HasScalarCommutant ρ) (a : L →ₗ[ℂ] L) (s : Finset L) :
    ∃ e ∈ Submodule.span ℂ (Set.range fun g => ρ g), ∀ x ∈ s, a x = e x := by
  letI := groupAlgebraModule ρ
  haveI := groupAlgebra_isScalarTower ρ
  haveI := groupAlgebra_isSimpleModule ρ hi
  let f : Module.End (Module.End (MonoidAlgebra ℂ G) L) L :=
    { toFun := a, map_add' := a.map_add
      map_smul' := fun T x => by
        obtain ⟨c, hc⟩ := hs (T.restrictScalars ℂ) fun g x => by
          rw [← of_smul, ← of_smul]; exact T.map_smul (MonoidAlgebra.of ℂ G g) x
        show a (T x) = T (a x)
        rw [show T x = c • x from hc x, show T (a x) = c • a x from hc _, map_smul] }
  obtain ⟨r, hr⟩ := jacobson_density f s
  exact ⟨ρ.asAlgebraHom r, alg_span ρ r, hr⟩
end gen
section ten
open PiTensorProduct
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Y : ι → Type} [∀ i, Group (G i)] [∀ i, AddCommGroup (Y i)]
  [∀ i, Module ℂ (Y i)] (ρ : ∀ i, Representation ℂ (G i) (Y i))
theorem fin_dep (t : ⨂[ℂ] i, Y i) : ∃ s : ∀ i, Finset (Y i), ∀ a e : ∀ i, Y i →ₗ[ℂ] Y i,
    (∀ i, ∀ x ∈ s i, a i x = e i x) → map a t = map e t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c t =>
    refine ⟨fun i => {t i}, fun a e h => ?_⟩
    rw [map_smul, map_smul, map_tprod, map_tprod, funext fun i => h i (t i) (by simp)]
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨s', hs'⟩ := hy
    refine ⟨fun i => s i ∪ s' i, fun a e h => ?_⟩
    rw [map_add, map_add, hs a e fun i x hx => h i x (by simp [hx]), hs' a e fun i x hx => h i x (by simp [hx])]
theorem map_span (e : ∀ i, Y i →ₗ[ℂ] Y i) (he : ∀ i, e i ∈ Submodule.span ℂ (Set.range fun g => ρ i g)) :
    map e ∈ Submodule.span ℂ (Set.range fun l : ∀ i, G i => map fun i => ρ i (l i)) := by
  choose s c z h using fun i => Submodule.mem_span_set'.1 (he i)
  choose g hg using fun i b => (z i b).2
  rw [← funext h, ← mapMultilinear_apply ℂ Y Y, MultilinearMap.map_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [MultilinearMap.map_smul_univ]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => g i (b i), ?_⟩)
  rw [mapMultilinear_apply]; simp only [← hg]
theorem tensor_density_two_vectors (hi : ∀ i, SymplecticTransfer.Irred (ρ i)) (hs : ∀ i, HasScalarCommutant (ρ i)) (a : ∀ i, Y i →ₗ[ℂ] Y i) (t t' : ⨂[ℂ] i, Y i) :
    ∃ E ∈ Submodule.span ℂ (Set.range fun l : ∀ i, G i => map fun i => ρ i (l i)), map a t = E t ∧ map a t' = E t' := by
  obtain ⟨s, h⟩ := fin_dep t
  obtain ⟨s', h'⟩ := fin_dep t'
  choose e h1 h2 using fun i => dens (ρ i) (hi i) (hs i) (a i) (s i ∪ s' i)
  exact ⟨map e, map_span ρ e h1, h a e fun i x hx => h2 i x (by simp [hx]), h' a e fun i x hx => h2 i x (by simp [hx])⟩
def tensorProductFunctional (φ : ∀ i, Y i →ₗ[ℂ] ℂ) : (⨂[ℂ] i, Y i) →ₗ[ℂ] ℂ :=
  lift ((MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap φ)
theorem fnl_tprod_eq_prod (φ : ∀ i, Y i →ₗ[ℂ] ℂ) (x) : tensorProductFunctional φ (tprod ℂ x) = ∏ i, φ i (x i) := by simp [tensorProductFunctional]
theorem map_rk (φ : ∀ i, Y i →ₗ[ℂ] ℂ) (y : ∀ i, Y i) (t) :
    map (fun i => (φ i).smulRight (y i)) t = tensorProductFunctional φ t • tprod ℂ y := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c t =>
    rw [map_smul, map_smul, map_tprod, fnl_tprod_eq_prod, smul_assoc]
    simp only [LinearMap.smulRight_apply, MultilinearMap.map_smul_univ]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_smul]
theorem exists_fnl_ne_zero (t : ⨂[ℂ] i, Y i) (ht : t ≠ 0) : ∃ φ, tensorProductFunctional φ t ≠ 0 := by
  let b := fun i => Module.Basis.ofVectorSpace ℂ (Y i)
  by_contra c
  push Not at c
  refine ht ((Basis.piTensorProduct b).forall_coord_eq_zero_iff.1 fun p => ?_)
  rw [← c fun i => (b i).coord (p i)]
  congr 1
  ext x
  simp [fnl_tprod_eq_prod]
theorem tensor_invariant_eq_bot_or_top (hi : ∀ i, SymplecticTransfer.Irred (ρ i)) (hs : ∀ i, HasScalarCommutant (ρ i)) (U : Submodule ℂ (⨂[ℂ] i, Y i))
    (hU : ∀ l : ∀ i, G i, ∀ t ∈ U, map (fun i => ρ i (l i)) t ∈ U) : U = ⊥ ∨ U = ⊤ := by
  refine or_iff_not_imp_left.2 fun c => ?_
  obtain ⟨t, ht, t0⟩ := (Submodule.ne_bot_iff _).1 c
  obtain ⟨φ, hφ⟩ := exists_fnl_ne_zero t t0
  rw [eq_top_iff, ← span_tprod_eq_top, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  obtain ⟨E, h1, h2, -⟩ := tensor_density_two_vectors ρ hi hs (fun i => (φ i).smulRight (y i)) t t
  have : E t ∈ U := by
    clear h2
    induction h1 using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hU l t ht
    | zero => exact U.zero_mem
    | add x y _ _ hx hy => exact U.add_mem hx hy
    | smul c x _ hx => exact U.smul_mem c hx
  rw [← h2, map_rk] at this
  exact (U.smul_mem_iff hφ).1 this
theorem exists_scalar_of_commute_piTensor_map (hi : ∀ i, SymplecticTransfer.Irred (ρ i)) (hs : ∀ i, HasScalarCommutant (ρ i)) (T : (⨂[ℂ] i, Y i) →ₗ[ℂ] ⨂[ℂ] i, Y i)
    (hT : ∀ l : ∀ i, G i, ∀ t, T (map (fun i => ρ i (l i)) t) = map (fun i => ρ i (l i)) (T t)) :
    ∃ c : ℂ, ∀ t, T t = c • t := by
  choose x hx using fun i => (haveI := (hi i).1; exists_ne (0 : Y i))
  choose φ hφ using fun i => Module.Projective.exists_dual_eq_one ℂ (hx i)
  refine ⟨tensorProductFunctional φ (T (tprod ℂ x)), fun t => ?_⟩
  have key : ∀ y, T (tprod ℂ y) = tensorProductFunctional φ (T (tprod ℂ x)) • tprod ℂ y := fun y => by
    obtain ⟨E, h1, h2, h3⟩ := tensor_density_two_vectors ρ hi hs (fun i => (φ i).smulRight (y i)) (tprod ℂ x) (T (tprod ℂ x))
    have : T (E (tprod ℂ x)) = E (T (tprod ℂ x)) := by
      clear h2 h3
      induction h1 using Submodule.span_induction with
      | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hT l _
      | zero => simp
      | add x y _ _ hx hy => simp only [LinearMap.add_apply, map_add, hx, hy]
      | smul c x _ hx => simp only [LinearMap.smul_apply, map_smul, hx]
    rw [← h2, ← h3, map_rk, map_rk, fnl_tprod_eq_prod] at this
    simpa [hφ] using this
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c t => rw [map_smul, key, smul_comm]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]
end ten
end InducedModule.FiniteIrreducibilityStep
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.FiniteIrreducibilityStep
variable {G L Y E : Type} [Group G] [AddCommGroup L] [Module ℂ L] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup E] [Module ℂ E]
theorem mem_of_forall_mem_sup_of_invariant (hA : AbstractSimpleModuleCriterion) (ρ : Representation ℂ G L) (σ : Representation ℂ G Y) (hi : SymplecticTransfer.Irred ρ) (hs : HasScalarCommutant ρ)
    (P : Subgroup G) (τ : Representation ℂ P E) (ev : L →ₗ[ℂ] E) (hev : ∀ (p : P) x, ev (ρ p x) = τ p (ev x))
    (ti : ∀ W : Submodule ℂ E, (∀ p, ∀ x ∈ W, τ p x ∈ W) → W = ⊥ ∨ W = ⊤) (ts : HasScalarCommutant τ)
    (Z : Submodule ℂ Y) (𝒦 : Set G) (𝓗 : Set (L →ₗ[ℂ] Y))
    (h1 : ∀ α ∈ 𝓗, (∀ g x, α (ρ g x) = σ g (α x)) ∧ ∀ x, ev x = 0 → α x ∈ Z)
    (h2 : ∀ y, y ∈ Submodule.span ℂ {y | ∃ α ∈ 𝓗, ∃ x, y = α x})
    (h3 : ∀ p ∈ P, ∀ y ∈ Z, σ p y ∈ Z) (h4 : ∀ y, (∀ g, σ g y ∈ Z) → y = 0)
    (h5 : ∀ x, (∀ k ∈ 𝒦, ev (ρ k x) = 0) → x = 0)
    (V : Submodule ℂ Y) (hV : ∀ g, ∀ y ∈ V, σ g y ∈ V) (f : Y) (hf : ∀ k ∈ 𝒦, σ k f ∈ V ⊔ Z) : f ∈ V := by
  letI := groupAlgebraModule ρ
  letI := groupAlgebraModule σ
  haveI := groupAlgebra_isScalarTower ρ
  haveI := groupAlgebra_isScalarTower σ
  haveI := groupAlgebra_isSimpleModule ρ hi
  have e1 : ∀ g (x : L), MonoidAlgebra.of ℂ G g • x = ρ g x := of_smul ρ
  have e2 : ∀ g (x : Y), MonoidAlgebra.of ℂ G g • x = σ g x := of_smul σ
  refine hA (MonoidAlgebra ℂ G) L Y (LinearMap.ker ev) Z (MonoidAlgebra.of ℂ G '' P) (MonoidAlgebra.of ℂ G '' 𝒦)
    {α | α.restrictScalars ℂ ∈ 𝓗} (fun T => hs (T.restrictScalars ℂ) fun g x => ?_) ?_ (fun α hα x hx => (h1 _ hα).2 x hx)
    ?_ (fun U u1 u2 => ?_) (fun T t1 t2 => ?_) (fun W hW => ?_) (fun x hx => h5 x fun k hk => ?_) (groupAlgebraSubmodule σ V hV) f ?_
  · rw [← e1, ← e1]; exact T.map_smul _ _
  · refine Submodule.eq_top_iff'.2 fun y => ?_
    refine (Submodule.span_le (p := (⨆ α ∈ {α : L →ₗ[MonoidAlgebra ℂ G] Y | α.restrictScalars ℂ ∈ 𝓗},
      LinearMap.range α).restrictScalars ℂ)).2 ?_ (h2 y)
    rintro _ ⟨α, hα, x, rfl⟩
    let α' : L →ₗ[MonoidAlgebra ℂ G] Y :=
      { toFun := α, map_add' := α.map_add, map_smul' := fun a x => alg_eqv ρ σ α (h1 α hα).1 a x }
    exact Submodule.mem_iSup_of_mem α' (Submodule.mem_iSup_of_mem (show α'.restrictScalars ℂ ∈ 𝓗 from hα) ⟨x, rfl⟩)
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨fun x hx => ?_, fun y hy => e2 p y ▸ h3 p hp y hy⟩
    rw [LinearMap.mem_ker] at hx ⊢
    rw [e1, hev ⟨p, hp⟩, hx, map_zero]
  · rcases ti (U.map ev) (by
      rintro p _ ⟨x, hx, rfl⟩
      exact ⟨ρ p x, e1 p x ▸ u2 _ ⟨p, p.2, rfl⟩ x hx, hev p x⟩) with e | e
    · exact Or.inl (le_antisymm (LinearMap.le_ker_iff_map.2 e) u1)
    · right
      rw [← sup_eq_left.2 u1, ← Submodule.comap_map_eq, e, Submodule.comap_top]
  · rcases ti (LinearMap.range ev) (by
      rintro p _ ⟨x, rfl⟩
      exact ⟨ρ p x, hev p x⟩) with e | e
    · exact ⟨0, fun x => (Submodule.eq_bot_iff _).1 e _ ⟨_, rfl⟩⟩
    · obtain ⟨s, hs⟩ := ev.exists_rightInverse_of_surjective e
      have s1 : ∀ y, ev (s y) = y := LinearMap.congr_fun hs
      have s2 : ∀ x, ev (T (s (ev x))) = ev (T x) := fun x => by
        have := t1 (s (ev x) - x) (by rw [LinearMap.mem_ker, map_sub, s1, sub_self])
        rwa [LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero] at this
      obtain ⟨c, hc⟩ := ts (ev ∘ₗ T ∘ₗ s) fun p y => by
        have := t2 _ ⟨p, p.2, rfl⟩ (s y)
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero, e1, e1, hev, ← s2, hev, s1] at this
        exact this
      refine ⟨c, fun x => ?_⟩
      rw [LinearMap.mem_ker, map_sub, map_smul, ← hc, ← s2, sub_eq_zero]; rfl
  · exact (Submodule.eq_bot_iff _).2 fun y hy => h4 y fun g => e2 g y ▸ hW _ (W.smul_mem _ hy)
  · rw [← e1]; exact hx _ ⟨k, hk, rfl⟩
  · rintro _ ⟨k, hk, rfl⟩
    rw [e2]; exact hf k hk
theorem mem_of_forall_mem_sup_of_invariant_le (hA : AbstractSimpleModuleCriterion) (ρ : Representation ℂ G L) (σ : Representation ℂ G Y) (hi : SymplecticTransfer.Irred ρ) (hs : HasScalarCommutant ρ)
    (P : Subgroup G) (τ : Representation ℂ P E) (ev : L →ₗ[ℂ] E) (hev : ∀ (p : P) x, ev (ρ p x) = τ p (ev x))
    (ti : ∀ W : Submodule ℂ E, (∀ p, ∀ x ∈ W, τ p x ∈ W) → W = ⊥ ∨ W = ⊤) (ts : HasScalarCommutant τ)
    (I N Z : Submodule ℂ Y) (𝒦 : Set G) (𝓗 : Set (L →ₗ[ℂ] Y))
    (hI : ∀ g, ∀ y ∈ I, σ g y ∈ I) (hN : ∀ g, ∀ y ∈ N, σ g y ∈ N) (hNZ : N ≤ Z) (hZ : Z ≤ I)
    (h1 : ∀ α ∈ 𝓗, (∀ x, α x ∈ I) ∧ (∀ g x, α (ρ g x) = σ g (α x)) ∧ ∀ x, ev x = 0 → α x ∈ Z)
    (h2 : I ≤ Submodule.span ℂ {y | ∃ α ∈ 𝓗, ∃ x, y = α x})
    (h3 : ∀ p ∈ P, ∀ y ∈ Z, σ p y ∈ Z) (h4 : ∀ y ∈ I, (∀ g, σ g y ∈ Z) → y ∈ N)
    (h5 : ∀ x, (∀ k ∈ 𝒦, ev (ρ k x) = 0) → x = 0)
    (V : Submodule ℂ Y) (hVI : V ≤ I) (hV : ∀ g, ∀ y ∈ V, σ g y ∈ V) (f : Y) (hfI : f ∈ I)
    (hf : ∀ k ∈ 𝒦, σ k f ∈ V ⊔ Z) : f ∈ V ⊔ N := by
  let σ1 : Representation ℂ G (Y ⧸ N) := σ.quotient N hN
  have q1 : ∀ g y, σ1 g (N.mkQ y) = N.mkQ (σ g y) := fun g y => rfl
  let I' := I.map N.mkQ
  have hI' : ∀ g, I' ≤ I'.comap (σ1 g) := by
    rintro g _ ⟨y, hy, rfl⟩; exact ⟨σ g y, hI g y hy, rfl⟩
  let σ2 : Representation ℂ G I' := σ1.subrepresentation I' hI'
  have q2 : ∀ g (y : I'), (σ2 g y).1 = σ1 g y.1 := fun g y => rfl
  let cv : Submodule ℂ Y → Submodule ℂ I' := fun U => (U.map N.mkQ).comap I'.subtype
  have cm : ∀ U y (hy : N.mkQ y ∈ I'), ⟨_, hy⟩ ∈ cv U ↔ y ∈ U ⊔ N := fun U y hy => by
    have := Submodule.comap_map_eq N.mkQ U
    rw [Submodule.ker_mkQ] at this
    rw [← this]; rfl
  have inv : ∀ U g, (∀ y ∈ U, σ g y ∈ U) → ∀ y ∈ cv U, σ2 g y ∈ cv U := by
    rintro U g hU y ⟨z, hz, e⟩
    exact ⟨σ g z, hU z hz, by rw [← q1, e]; rfl⟩
  refine (cm V f ⟨f, hfI, rfl⟩).1 (mem_of_forall_mem_sup_of_invariant hA ρ σ2 hi hs P τ ev hev ti ts (cv Z) 𝒦
    {β | ∃ α ∈ 𝓗, ∀ x, (β x).1 = N.mkQ (α x)} ?_ ?_ (fun p hp => inv Z p (h3 p hp)) ?_ h5 (cv V)
    (fun g => inv V g (hV g)) _ fun k hk => ?_)
  · rintro β ⟨α, hα, e⟩
    refine ⟨fun g x => Subtype.ext ?_, fun x hx => ⟨α x, (h1 α hα).2.2 x hx, (e x).symm⟩⟩
    rw [q2, e, e, q1, (h1 α hα).2.1]
  · rintro ⟨_, y, hy, rfl⟩
    rw [← Submodule.apply_mem_span_image_iff_mem_span I'.injective_subtype]
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span N.mkQ (h2 hy))
    rintro _ ⟨_, ⟨α, hα, x, rfl⟩, rfl⟩
    exact ⟨_, ⟨(N.mkQ ∘ₗ α).codRestrict I' fun x => ⟨_, (h1 α hα).1 x, rfl⟩, ⟨α, hα, fun _ => rfl⟩, x, rfl⟩, rfl⟩
  · rintro ⟨_, y, hy, rfl⟩ c
    refine Subtype.ext ((Submodule.Quotient.mk_eq_zero N).2 (h4 y hy fun g => ?_))
    have := (cm Z (σ g y) ⟨_, hI g y hy, rfl⟩).1 (c g)
    rwa [sup_eq_left.2 hNZ] at this
  · obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (hf k hk)
    refine Submodule.mem_sup.2 ⟨⟨_, a, hVI ha, rfl⟩, ⟨a, ha, rfl⟩, ⟨_, b, hZ hb, rfl⟩, ⟨b, hb, rfl⟩, Subtype.ext ?_⟩
    rw [q2, q1, ← e, map_add]; rfl
end InducedModule.FiniteIrreducibilityStep
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical TensorProduct
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.FiniteIrreducibilityStep
open SymplecticTransfer (rt FSmooth rtL)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule)
open RamanujanSelberg (GK Pl)
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open InducedModule.Fsp
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {π : ∀ i, Cusp K (Fin (m i))}
  {h : ∀ i, 0 < m i} {v : Pl K}
def FinitePlaceImageSpan (π : ∀ i, Cusp K (Fin (m i))) (h : ∀ i, 0 < m i) (v : Pl K) : Submodule ℂ (Fa K (∑ i, m i)) :=
  Submodule.span ℂ {φ | ∃ α, (IsFinitePlaceInducedMap π h v α ∧ ∀ F ∈ localInducedModule π h v, F 1 = 0 → ∀ k ∈ StandardMaximalCompactAdelic K _, finitePlaceProjection v k = 1 → slc (rt k (α F)) = 0) ∧
    φ ∈ (localInducedModule π h v).map α}
theorem onePiece2 {Q} (hQ : KeF π v Q) {Ψ} (hΨ : Ψ ∈ lifts (rhoP π h v) (Tms π h v)) : ∃ f ∈ globalInducedModule π,
    f ∈ FinitePlaceImageSpan π h v ∧ ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k f) = Q k (Ψ (finitePlaceProjection v k)) := by
  induction hΨ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T, hT, F, f1, f2, rfl⟩ := hx
    obtain ⟨α, a1, a2⟩ := exMap grp finC ((placeStructure_holds K).2 v) ind0 gExt hQ hT
    have hm := (mem_localInduced_iff_smooth_and_equivariant π h v).2 ⟨f1, f2⟩
    exact ⟨α F, (a1 F hm).1, Submodule.subset_span ⟨α, ⟨a1, fun F hF F0 k hk k1 => by
      rw [a2 F hF k hk, k1, F0, map_zero, map_zero]⟩, F, hm, rfl⟩, a2 F hm⟩
  | zero => exact ⟨0, zero_mem _, zero_mem _, fun k _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, a, b, c⟩ := hx
    obtain ⟨f', a', b', c'⟩ := hy
    exact ⟨f + f', add_mem a a', add_mem b b', fun k hk => by
      rw [SymplecticTransfer.rightTranslate_add, map_add, c k hk, c' k hk, ← map_add]; rfl⟩
  | smul t x _ hx =>
    obtain ⟨f, a, b, c⟩ := hx
    exact ⟨t • f, Submodule.smul_mem _ _ a, Submodule.smul_mem _ _ b, fun k hk => by
      rw [SymplecticTransfer.rightTranslate_smul, map_smul, c k hk, ← map_smul]; rfl⟩
theorem inducedModule_le_finitePlaceImageSpan : globalInducedModule π ≤ FinitePlaceImageSpan π h v := by
  intro f hf
  obtain ⟨s, φ, Q, a, e⟩ := averagingAwayFromPlace₂ K r m h π _ _ _ _ ((placeStructure_holds K).2 v) f hf
  choose g g1 g2 g3 using fun b => onePiece2 (a b).2 (psi_lift (h := h) grp ((placeStructure_holds K).2 v) ind0 (a b).1)
  have : f = ∑ b, g b := uniq h ind0 hf (Submodule.sum_mem _ fun b _ => g1 b) fun k hk => by
    rw [e k hk, SymplecticTransfer.rightTranslate_sum, map_sum]
    exact Finset.sum_congr rfl fun b _ => (g3 b k hk).symm
  rw [this]
  exact Submodule.sum_mem _ fun b _ => g2 b
theorem mem_van {C : Subgroup (GK K (∑ i, m i))} {f} : f ∈ inducedVanishingOn π C ↔ f ∈ globalInducedModule π ∧ ∀ k ∈ C, slc (rt k f) = 0 := by
  simp only [inducedVanishingOn, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  exact Iff.rfl
def localRightRegularRep (v : Pl K) (n : ℕ) : Representation ℂ (GLv (Fin n) v) (Fa K n) where
  toFun g := rtL (finitePlaceEmbeddingGL v g)
  map_one' := LinearMap.ext fun f => by rw [map_one]; exact SymplecticTransfer.rightTranslate_one₃ f
  map_mul' a b := LinearMap.ext fun f => by rw [map_mul]; exact SymplecticTransfer.rightTranslate_mul₂ _ _ f
theorem localRightRegularRep_apply {n : ℕ} (g) (f) : localRightRegularRep v n g f = rt (finitePlaceEmbeddingGL v g) f := rfl
theorem good (i) : ((π i).loc v).Good := (LocalHarmonicAnalysis.locAll.1 K _ (π i) v).1.1
theorem lev_surj (y : LocalLevi v m) : ∃ p : par h (AdelicSymplecticBasics.Fv K v), lev h p = y :=
  ⟨⟨leviBlockDiagonalHom y, exists_inParabolic_of_levi h ((grp K r m).1 _ y)⟩, levi_uniq (lev_spec h _) ((grp K r m).1 _ y)⟩
theorem dlt_jL_ne_zero (y : LocalLevi v m) : dlt (localLeviEmbedding v y) ≠ 0 := ((grp K r m).2.2.1 _ 1).2.2
theorem hasScalarCommutant_component_via_schur (i) : HasScalarCommutant (L := (locR π h v i).Y) (localBlockRepresentation π h v i) :=
  LocalHarmonicAnalysis.schur_adm (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v _ (good i).1 (good i).2) (good i).2
theorem irr_i (i) : SymplecticTransfer.Irred (V := (locR π h v i).Y) (localBlockRepresentation π h v i) := (good i).2
theorem rho_simp (W : Submodule ℂ (LocalTensorSpace π h v)) (hW : ∀ p, ∀ x ∈ W, rhoP π h v p x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine tensor_invariant_eq_bot_or_top (fun i => localBlockRepresentation π h v i) irr_i hasScalarCommutant_component_via_schur W fun l t ht => ?_
  obtain ⟨p, rfl⟩ := lev_surj (h := h) l
  exact (W.smul_mem_iff (dlt_jL_ne_zero _)).1 (hW p t ht)
theorem sch_rhoP : HasScalarCommutant (rhoP π h v) := by
  refine fun T hT => exists_scalar_of_commute_piTensor_map (fun i => localBlockRepresentation π h v i) irr_i hasScalarCommutant_component_via_schur T fun l t => ?_
  obtain ⟨p, rfl⟩ := lev_surj (h := h) l
  have := hT p t
  rw [parabolicActionLocalTensor_apply, parabolicActionLocalTensor_apply, map_smul] at this
  exact smul_right_injective _ (dlt_jL_ne_zero _) this
theorem ind_irr (hi : IrrFn (localInducedModule π h v)) : SymplecticTransfer.Irred (AutomorphicComparison.rightInvariant_parabolicInducedSpace (blks h) (locR π h v) 0).rep := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.2 hi.1, fun W hW => ?_⟩
  rcases hi.2 (W.map (Submodule.subtype _)) (Submodule.map_subtype_le _ _) (by
    rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, hW g x hx, rfl⟩) with e | e
  · exact Or.inl (Submodule.map_injective_of_injective (Submodule.injective_subtype _) (by rw [e, Submodule.map_bot]))
  · exact Or.inr (Submodule.map_injective_of_injective (Submodule.injective_subtype _) (by rw [e, Submodule.map_subtype_top]))
theorem van_inv (h : ∀ i, 0 < m i) {C : Subgroup (GK K (∑ i, m i))} (hC : C ≤ StandardMaximalCompactAdelic K _)
    (hK : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (∑ i, m i)), finitePlaceEmbeddingGL v k ∈ C) (a) (f) (hf : f ∈ inducedVanishingOn π C) : rt (finitePlaceEmbeddingGL v a) f ∈ inducedVanishingOn π C := by
  have hP := (placeStructure_holds K).2 v
  obtain ⟨f1, f2⟩ := mem_van.1 hf
  refine mem_van.2 ⟨(ind0 K r m h π).2.2.2.2.1 _ f1 _, fun k hk => ?_⟩
  obtain ⟨p, c, hc, e1⟩ := iwasawa_decomposition_parabolic₂ grp hP h (finitePlaceProjection v k * a)
  have hk' := C.mul_mem hk (C.inv_mem (hK _ (hP.kR _ _ (hC hk))))
  have e2 : k * finitePlaceEmbeddingGL v a = finitePlaceEmbeddingGL v p.1 * (k * (finitePlaceEmbeddingGL v (finitePlaceProjection v k))⁻¹ * finitePlaceEmbeddingGL v c) := by
    rw [← mul_assoc, hP.commuteOfEqOne₂ _ _ _ (away hP k), mul_assoc, ← map_mul, ← e1, map_mul]; simp [mul_assoc]
  rw [SymplecticTransfer.rightTranslate_rightTranslate, e2, slc_rt_jF_mul_eq_tauP grp hP ind0 f1, f2 _ (C.mul_mem hk' (hK _ hc)), map_zero]
end InducedModule.FiniteIrreducibilityStep
namespace InducedModule
open FiniteIrreducibilityStep Fsp
open SymplecticTransfer (rt)
theorem asStf : FiniteStepImplication := by
  intro hA K _ _ r m h π v hi C hC hK V hV hS f hf hk
  have hP := (placeStructure_holds K).2 v
  have hI : ∀ g, ∀ y ∈ globalInducedModule π, rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g) y ∈ globalInducedModule π := fun g y hy => (ind0 K r m h π).2.2.2.2.1 _ hy _
  refine mem_of_forall_mem_sup_of_invariant_le hA (AutomorphicComparison.rightInvariant_parabolicInducedSpace (blks h) (locR π h v) 0).rep (localRightRegularRep v _) (ind_irr hi)
    (LocalHarmonicAnalysis.schur_adm (AutomorphicRepresentationsGL.Ld.ind_adm fun i => AutomorphicRepresentationsGL.Lc.good_reidx _ (good i)) (ind_irr hi))
    (par h _) (rhoP π h v) (LinearMap.proj 1 ∘ₗ (localInducedModule π h v).subtype) (fun p x => ?_) rho_simp sch_rhoP
    (globalInducedModule π) (inducedVanishingOn π C) (inducedVanishingOn π (C ⊓ (finitePlaceProjection v).ker)) ((SymplecticTransfer.IntegralGLSubgroup v (Fin (∑ i, m i)) : Subgroup _) : Set _)
    {β | ∃ α, (IsFinitePlaceInducedMap π h v α ∧ ∀ F ∈ localInducedModule π h v, F 1 = 0 → ∀ k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K _, finitePlaceProjection v k = 1 → slc (rt k (α F)) = 0) ∧
      β = α ∘ₗ (localInducedModule π h v).subtype} hI (van_inv h hC hK)
    (fun y hy => mem_van.2 ⟨(mem_van.1 hy).1, fun k hk => (mem_van.1 hy).2 k hk.1⟩) (fun y hy => (mem_van.1 hy).1)
    ?_ ?_ (fun p hp y hy => ?_) (fun y hy c => mem_van.2 ⟨hy, fun k hk => ?_⟩) (fun x hx => ?_) V hV
    (fun g y hy => (hS y hy).2.2 _) f hf hk
  · have := ((mem_localInduced_iff_smooth_and_equivariant π h v).1 x.2).2 p 1
    rw [mul_one, ← one_mul p.1] at this
    exact this
  · rintro _ ⟨α, ⟨a1, a2⟩, rfl⟩
    exact ⟨fun x => (a1 _ x.2).1, fun g x => (a1 _ x.2).2 g, fun x hx =>
      mem_van.2 ⟨(a1 _ x.2).1, fun k hk => a2 _ x.2 hx k (hC hk.1) hk.2⟩⟩
  · refine (inducedModule_le_finitePlaceImageSpan (h := h) (v := v)).trans (Submodule.span_mono ?_)
    rintro _ ⟨α, a, F, hF, rfl⟩
    exact ⟨_, ⟨α, a, rfl⟩, ⟨F, hF⟩, rfl⟩
  · obtain ⟨y1, y2⟩ := mem_van.1 hy
    refine mem_van.2 ⟨hI _ _ y1, fun k hk => ?_⟩
    rw [localRightRegularRep_apply, SymplecticTransfer.rightTranslate_rightTranslate, ← hP.commuteOfEqOne₂ _ _ _ hk.2, slc_rt_jF_mul_eq_tauP grp hP ind0 y1 ⟨p, hp⟩, y2 k hk, map_zero]
  · have := (mem_van.1 (c (finitePlaceProjection v k))).2 _ ⟨C.mul_mem hk (C.inv_mem (hK _ (hP.kR _ _ (hC hk)))), away hP k⟩
    rwa [localRightRegularRep_apply, SymplecticTransfer.rightTranslate_rightTranslate, inv_mul_cancel_right] at this
  · refine Subtype.ext (funext fun g => ?_)
    obtain ⟨p, c, hc, rfl⟩ := iwasawa_decomposition_parabolic₂ grp hP h g
    have : x.1 (1 * c) = 0 := hx c hc
    rw [one_mul] at this
    rw [((mem_localInduced_iff_smooth_and_equivariant π h v).1 x.2).2 p c, this, map_zero]; rfl
end InducedModule
end
end
