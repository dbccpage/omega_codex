import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BoundaryProducts
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Kunneth.GermValue
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
open C.Rec Loc IteratedIntegrals
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F} {J : Type} [LinearOrder J] [Fintype J]
variable {R : Type} [CommRing R] [Algebra ℂ_[p] R] {x : Pt p R} {g g' : Pt p R → ℂ_[p]} {ρ : J → Pt p R → ℂ_[p]}

variable (g) in
def sing : Set (Pt p R) := {x | ∀ c, ¬∀ᶠ y in 𝓝 x, g y = c}
theorem isClosed_sing : IsClosed (sing g) := by rw [sing, Set.setOf_forall]; exact isClosed_iInter fun _ => isOpen_setOf_eventually_nhds.isClosed_compl
theorem sing_le : sing g ⊆ tsupport g := fun _ h => by_contra fun n => h 0 (notMem_tsupport_iff_eventuallyEq.1 n)

def stepCoboundaryProd (L : List J) (ρ : J → Pt p R → ℂ_[p]) : AlexanderSpanierDeRhamCochain p R := (L.map fun j => AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.step (ρ j))).prod
theorem stepCoboundaryProd_append_cons (L L' : List J) (j) : stepCoboundaryProd (L ++ j :: L') ρ = stepCoboundaryProd L ρ * (AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.step (ρ j)) * stepCoboundaryProd L' ρ) := by
  simp only [stepCoboundaryProd, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
theorem exists_split (j : J) : ∃ L L', Finset.univ.toList = L ++ j :: L' ∧ j ∉ L ∧ j ∉ L' := by
  obtain ⟨L, L', e⟩ := List.append_of_mem (Finset.mem_toList.2 (Finset.mem_univ j))
  exact ⟨L, L', e, by simpa using (List.nodup_cons.1 (List.nodup_middle.1 (e ▸ Finset.nodup_toList _))).1⟩
theorem stepCoboundaryProd_update {_ : DecidableEq J} {L : List J} {j} (h : j ∉ L) : stepCoboundaryProd L (Function.update ρ j g) = stepCoboundaryProd L ρ :=
  congrArg List.prod (List.map_congr_left fun i m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m h)])

def beta : MultilinearMap ℂ_[p] (fun _ : J => Pt p R → ℂ_[p]) (AlexanderSpanierDeRhamCochain p R) where
  toFun := stepCoboundaryProd Finset.univ.toList
  map_update_add' ρ j g g' := by
    obtain ⟨L, L', e, a, b⟩ := exists_split j
    simp only [e, stepCoboundaryProd_append_cons, stepCoboundaryProd_update a, stepCoboundaryProd_update b, Function.update_self, map_add, mul_add, add_mul]
  map_update_smul' ρ j c g := by
    obtain ⟨L, L', e, a, b⟩ := exists_split j
    simp only [e, stepCoboundaryProd_append_cons, stepCoboundaryProd_update a, stepCoboundaryProd_update b, Function.update_self, map_smul, mul_smul_comm, smul_mul_assoc]
theorem beta_eq : beta ρ = stepCoboundaryProd Finset.univ.toList ρ := rfl

theorem stepCoboundaryProd_mem_null {L : List J} {j} (m : j ∈ L) (h : x ∉ sing (ρ j)) : stepCoboundaryProd L ρ ∈ deRhamComplex.null x :=
  have ⟨_, h⟩ := not_forall_not.1 h
  Wall.germ_eq_zero.1 (Wall.list_zero m (Wall.germ_eq_zero.2 (AlexanderSpanierDeRhamCochain.null_D_step h)))
theorem beta_null (h : ¬∀ j, x ∈ sing (ρ j)) : beta ρ ∈ deRhamComplex.null x := have ⟨_, h⟩ := not_forall.1 h; stepCoboundaryProd_mem_null (by simp) h
theorem stepCoboundaryProd_mem_reg (L : List J) : stepCoboundaryProd L ρ ∈ deRhamComplex.reg x :=
  L.rec (map_one (AlexanderSpanierDeRhamCochain.step (p := p) (R := R)) ▸ AlexanderSpanierDeRhamCochain.reg_step 1 : (1 : AlexanderSpanierDeRhamCochain p R) ∈ deRhamComplex.reg x) fun _ _ h => AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_D (AlexanderSpanierDeRhamCochain.reg_step _)) h
theorem beta_bdd {M : ℝ} (M0 : 0 ≤ M) (h : ∀ j y, ‖ρ j y‖ ≤ M) : beta ρ ∈ AlexanderSpanierDeRhamCochain.bdd x (M ^ Fintype.card J) := by
  rw [beta_eq, Fintype.card, ← Finset.length_toList]
  induction (Finset.univ (α := J)).toList with
  | nil => simpa [stepCoboundaryProd] using AlexanderSpanierDeRhamCochain.bdd_step (x := x) (g := 1) (B := 1) (by simp)
  | cons j L ih => rw [List.length_cons, pow_succ']; exact AlexanderSpanierDeRhamCochain.bdd_mul (AlexanderSpanierDeRhamCochain.bdd_D (AlexanderSpanierDeRhamCochain.bdd_step (.of_forall (h j)))) ih M0 (pow_nonneg M0 _)
theorem map_beta (f : R →ₐ[ℂ_[p]] R) : AlexanderSpanierDeRhamCochain.map f (beta ρ) = beta fun j => ρ j ∘ Pt.comap f := by
  simp only [beta_eq, stepCoboundaryProd, map_list_prod, List.map_map, Function.comp_def, ← AlexanderSpanierDeRhamCochain.D_map, AlexanderSpanierDeRhamCochain.map_step]
theorem germ_prod {φ : J → AlexanderSpanierDeRhamCochain p R} {c : J → ℂ_[p]} (h : ∀ j, Wall.germ x (φ j) = c j • Wall.germ x (AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.step (ρ j)))) :
    Wall.germ x (AlexanderSpanierDeRhamCochain.prod φ) = (∏ j, c j) • Wall.germ x (beta ρ) := by
  rw [beta_eq, stepCoboundaryProd, AlexanderSpanierDeRhamCochain.prod, ← Finset.prod_map_toList]
  induction (Finset.univ (α := J)).toList with
  | nil => simp
  | cons j L ih => simp only [List.map_cons, List.prod_cons, map_mul, ih, h, smul_mul_smul_comm]

section
variable (fin : ∀ j, (Set.range (ρ j)).Finite)
include fin
theorem stepCoboundaryProd_mem_deg_and_closed (L : List J) : stepCoboundaryProd L ρ ∈ deRhamComplex.deg L.length ∧ AlexanderSpanierDeRhamCochain.D (stepCoboundaryProd L ρ) = 0 := by
  induction L with
  | nil => exact ⟨(Wall.one_cocycle (Z := ∅)).1.deg, AlexanderSpanierDeRhamCochain.D_one⟩
  | cons j L ih =>
    have d := AlexanderSpanierDeRhamCochain.deg_D (AlexanderSpanierDeRhamCochain.deg_step (fin j))
    rw [show stepCoboundaryProd (j :: L) ρ = AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.step (ρ j)) * stepCoboundaryProd L ρ from rfl]
    exact ⟨by simpa [add_comm] using AlexanderSpanierDeRhamCochain.deg_mul d ih.1, by rw [AlexanderSpanierDeRhamCochain.D_mul d, ih.2, AlexanderSpanierDeRhamCochain.D_D]; simp⟩
theorem beta_deg : beta ρ ∈ deRhamComplex.deg (Fintype.card J) := by simpa [beta_eq] using (stepCoboundaryProd_mem_deg_and_closed fin Finset.univ.toList).1
theorem exists_bdd : ∃ M ≥ 0, ∀ j y, ‖ρ j y‖ ≤ M :=
  have ⟨M, a, b⟩ := (Set.finite_iUnion fin).isBounded.exists_pos_norm_le
  ⟨M, a.le, fun j y => b _ (Set.mem_iUnion.2 ⟨j, y, rfl⟩)⟩
theorem beta_prim (j) : ∃ c ∈ deRhamComplex.deg (Fintype.card J - 1), (∀ x, c ∈ deRhamComplex.reg x) ∧ AlexanderSpanierDeRhamCochain.D c = beta ρ ∧
    ∀ x i, x ∉ (if i = j then tsupport (ρ i) else sing (ρ i)) → c ∈ deRhamComplex.null x := by
  obtain ⟨L, L', e, -⟩ := exists_split j
  obtain ⟨d, z⟩ := stepCoboundaryProd_mem_deg_and_closed fin L
  obtain ⟨d', z'⟩ := stepCoboundaryProd_mem_deg_and_closed fin L'
  have len := congrArg List.length e
  simp only [Finset.length_toList, Finset.card_univ, List.length_append, List.length_cons] at len
  rw [show (Fintype.card J : ℤ) - 1 = L.length + (0 + L'.length) by omega]
  refine ⟨_, AlexanderSpanierDeRhamCochain.deg_smul (AlexanderSpanierDeRhamCochain.deg_mul d (AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_step (fin j)) d')) ((-1) ^ (L.length : ℤ))⁻¹,
    fun x => AlexanderSpanierDeRhamCochain.reg_smul (AlexanderSpanierDeRhamCochain.reg_mul (stepCoboundaryProd_mem_reg _) (AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_step _) (stepCoboundaryProd_mem_reg _))) _, ?_, fun x i h => AlexanderSpanierDeRhamCochain.null_smul ?_ _⟩
  · rw [map_smul, AlexanderSpanierDeRhamCochain.D_mul d, AlexanderSpanierDeRhamCochain.D_mul (AlexanderSpanierDeRhamCochain.deg_step (fin j)), z, z', beta_eq, e, stepCoboundaryProd_append_cons]; simp
  split_ifs at h with ij
  · exact AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.null_step (notMem_tsupport_iff_eventuallyEq.1 (ij ▸ h))) _)
  rcases (by simpa only [e, List.mem_append, List.mem_cons, ij, false_or] using Finset.mem_toList.2 (Finset.mem_univ i) : i ∈ L ∨ i ∈ L') with m | m
  exacts [AlexanderSpanierDeRhamCochain.null_mul (stepCoboundaryProd_mem_null m h) _, AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.mul_null _ (stepCoboundaryProd_mem_null m h))]
end

attribute [local irreducible] Pt.nullForms Pt.analyticForms Pt.smallForms AlexanderSpanierCochain₃.loc
variable {Z C : Set (Pt p R)} {k : ℤ} {φ : AlexanderSpanierDeRhamCochain p R} {r : Pt p R → ℝ} {G : CylinderFunction ℂ_[p] R}
theorem deg_fn_mul (G) (h : φ ∈ deRhamComplex.deg k) : AlexanderSpanierDeRhamCochain.fn G * φ ∈ deRhamComplex.deg k := by simpa using AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_fn G) h
theorem exact_of_small (d : φ ∈ deRhamComplex.deg k) (h : ∀ x ∈ Z, φ ∈ (small (r x)).null x) : (weighted r).Exact Z k φ :=
  ⟨d, 0, Cx.Closed.zero.1, fun x m => by rw [map_zero, sub_zero]; exact h x m⟩
theorem exact_fn_D (d : φ ∈ deRhamComplex.deg (k - 1)) (reg : ∀ x, φ ∈ deRhamComplex.reg x) (le : C ⊆ Z) (c : IsCompact C) (n : ∀ x ∈ Z, x ∉ C → φ ∈ deRhamComplex.null x)
    (an : ∀ x ∈ C, x.IsAnalyticNear G) (r0 : ∀ x ∈ Z, 0 ≤ r x) : (weighted r).Exact Z k (AlexanderSpanierDeRhamCochain.fn G * AlexanderSpanierDeRhamCochain.D φ) := by
  refine ⟨deg_fn_mul G (by simpa using AlexanderSpanierDeRhamCochain.deg_D d), AlexanderSpanierDeRhamCochain.fn G * φ, ⟨deg_fn_mul G d, fun x m => ?_, C, le, c, fun x m => AlexanderSpanierDeRhamCochain.small_of_null (r := r x) (AlexanderSpanierDeRhamCochain.mul_null _ (n x m.1 m.2))⟩, fun x m => ?_⟩
  · exact (em (x ∈ C)).elim (fun h => AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_fn (an x h)) (reg x)) fun h => AlexanderSpanierDeRhamCochain.reg_of_null (AlexanderSpanierDeRhamCochain.mul_null _ (n x m h))
  show _ - AlexanderSpanierDeRhamCochain.D _ ∈ (small (r x)).null x
  rw [AlexanderSpanierDeRhamCochain.D_mul (AlexanderSpanierDeRhamCochain.deg_fn G), zpow_zero, one_smul, sub_add_cancel_right]
  exact neg_mem ((em (x ∈ C)).elim (fun h => AlexanderSpanierDeRhamCochain.small_mono (AlexanderSpanierDeRhamCochain.reg_mul_small (reg x) (AlexanderSpanierDeRhamCochain.small_D_fn (an x h))).2 le_rfl (r0 x m))
    fun h => AlexanderSpanierDeRhamCochain.small_of_null (AlexanderSpanierDeRhamCochain.mul_null _ (n x m h)))
theorem small_fn_beta {M r : ℝ} (M0 : 0 ≤ M) (h : ∀ j y, ‖ρ j y‖ ≤ M) {v} (hv : PerfectoidKunneth.Val x G v) (lt : ‖v‖ * M ^ Fintype.card J < r) :
    AlexanderSpanierDeRhamCochain.fn G * beta ρ ∈ (small r).null x :=
  AlexanderSpanierDeRhamCochain.small_of_bdd (AlexanderSpanierDeRhamCochain.bdd_mul (AlexanderSpanierDeRhamCochain.bdd_fn hv.isAnalytic_of_value hv.tendsto) (beta_bdd M0 h) (norm_nonneg _) (pow_nonneg M0 _)) (by positivity) lt
theorem val_smul {v} (c : ℂ_[p]) (h : PerfectoidKunneth.Val x G v) : PerfectoidKunneth.Val x (c • G) (c • v) := by simpa only [Algebra.smul_def] using (PerfectoidKunneth.Val.const c).mul h
theorem val_prod {ι : Type} (s : Finset ι) {G : ι → CylinderFunction ℂ_[p] R} {v : ι → x.H} (h : ∀ i, PerfectoidKunneth.Val x (G i) (v i)) : PerfectoidKunneth.Val x (∏ i ∈ s, G i) (∏ i ∈ s, v i) :=
  Finset.prod_hom_rel .one fun i _ _ k => (h i).mul k
theorem val_pow {v} (n : ℕ) (h : PerfectoidKunneth.Val x G v) : PerfectoidKunneth.Val x (G ^ n) (v ^ n) := by simpa using val_prod (.range n) fun _ => h

theorem eventually_low {X : Type} [TopologicalSpace X] {C : Set X} (c : IsCompact C) {f : X → ℝ} (hf : ContinuousOn f C) (h : ∀ x ∈ C, 0 < f x) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ C, ε < f x :=
  have ⟨_, a, b⟩ := c.exists_forall_le' hf h
  mem_of_superset (Ioo_mem_nhdsGT a) fun _ l x m => l.2.trans_le (b x m)
theorem exists_small {P : ℝ → Prop} (h : ∀ᶠ ε in 𝓝[>] 0, P ε) : ∃ ε > 0, P ε := (eventually_mem_nhdsWithin.and h).exists
def fr (a d : R) (ε : ℝ) : CylinderFunction ℂ_[p] R := .X a * .inv ε d
theorem val_fr (c : IsCompact C) {d} (h : ∀ x ∈ C, x d ≠ 0) : ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ C, ∀ a, PerfectoidKunneth.Val x (fr a d ε) (x.ev a / x.ev d) := by
  filter_upwards [self_mem_nhdsWithin, eventually_low c (Pt.continuous_val d).continuousOn fun x m => (x.nonneg d).lt_of_ne' (h x m)] with ε e l x m a
  rw [div_eq_mul_inv]; exact .mul (.X a) (.inv e (l x m))
end ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
