import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.Defs
import Gln.ArtinConjecture.GaloisFields.Topology.Subdivision.GeometricHypotheses
noncomputable section
namespace ArtinSoluble.L.FE.IteratedSubdivision
open Filter Topology ArtinGalois.Z ArtinGaloisProofs.SubdivisionArgument
open scoped Classical
open ArtinSoluble.Z.K (cob)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {c : ℝ} {A : Type} [AddCommGroup A] {k m : ℕ}

variable (X) in
abbrev TupleChain (m : ℕ) := (Fin m → X.H) →₀ ℤ

def E (b : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (f : List X.Z → A) : TupleChain X m →ₗ[ℤ] A :=
  Finsupp.linearCombination ℤ fun t => f (.ofFn fun i => (t i, b))

theorem E_single (b) (f : List X.Z → A) (t : Fin m → X.H) (r : ℤ) : E b f (.single t r) = r • f (.ofFn fun i => (t i, b)) :=
  Finsupp.linearCombination_single ..

theorem E_eq_zero {b} {f : List X.Z → A} {x : TupleChain X m} (h : ∀ t ∈ x.support, f (.ofFn fun i => (t i, b)) = 0) : E b f x = 0 := by
  rw [E, Finsupp.linearCombination_apply]
  exact Finset.sum_eq_zero fun t ht => by simp only [h t ht, smul_zero]

theorem E_cob (b) (f : List X.Z → A) (x : TupleChain X (k + 2)) : E b (cob f) x = E b f (bdM k x) := by
  refine Finsupp.induction_linear x (by simp) (fun x y hx hy => by simp only [map_add, hx, hy]) fun t r => ?_
  rw [boundaryMap_single, map_zsmul, E_single, ArtinGalois.FineTriangulation.bdS, map_sum, ArtinSoluble.Z.K.cob_ofFn]
  simp only [E_single, Function.comp_apply]

def pull (Φ : TupleChain X (k + 1) →ₗ[ℤ] TupleChain X m) (f : List X.Z → A) : List X.Z → A :=
  Function.extend List.ofFn (fun σ : Fin (k + 1) → X.Z => E (σ 0).2 f (Φ (.single (pts X σ) 1))) 0

theorem pull_ofFn (Φ : TupleChain X (k + 1) →ₗ[ℤ] TupleChain X m) (f : List X.Z → A) (σ : Fin (k + 1) → X.Z) :
    pull Φ f (.ofFn σ) = E (σ 0).2 f (Φ (.single (pts X σ) 1)) := List.ofFn_injective.extend_apply ..

theorem pull_of_ne (Φ : TupleChain X (k + 1) →ₗ[ℤ] TupleChain X m) (f : List X.Z → A) {s : List X.Z} (h : s.length ≠ k + 1) : pull Φ f s = 0 :=
  Function.extend_apply' _ _ _ fun ⟨σ, e⟩ => h (by rw [← e, List.length_ofFn])

theorem E_pull (b) (Φ : TupleChain X (k + 1) →ₗ[ℤ] TupleChain X m) (f : List X.Z → A) (x) : E b (pull Φ f) x = E b f (Φ x) := by
  refine Finsupp.induction_linear x (by simp) (fun x y hx hy => by simp only [map_add, hx, hy]) fun t r => ?_
  rw [E_single, pull_ofFn, ← Finsupp.smul_single_one t r, map_zsmul, map_zsmul]
  rfl

theorem ok_ofFn_of_inS_cone (b) {t : Fin m → X.H} (h : VerticesIn X.cone t) : Ok X (.ofFn fun i => (t i, b)) :=
  ⟨b, List.forall_mem_ofFn_iff.2 fun i => ⟨h i, rfl⟩⟩

theorem inS_cone_of_ok {σ : Fin m → X.Z} (h : Ok X (.ofFn σ)) : VerticesIn X.cone (pts X σ) := by
  obtain ⟨b, h⟩ := h
  exact fun i => (List.forall_mem_ofFn_iff.1 h i).1

theorem apply_ofFn_eq_of_ok {σ : Fin (k + 1) → X.Z} (h : Ok X (.ofFn σ)) (f : List X.Z → A) :
    f (.ofFn σ) = E (σ 0).2 f (.single (pts X σ) 1) := by
  obtain ⟨b, h⟩ := h
  have := List.forall_mem_ofFn_iff.1 h
  rw [E_single, one_smul]
  exact congrArg (fun τ => f (.ofFn τ)) (funext fun i => Prod.ext rfl ((this i).2.trans (this 0).2.symm))

theorem rel_pull {Φ : TupleChain X (k + 1) →ₗ[ℤ] TupleChain X m} (nat : ∀ g x, Φ (PointChainAction X g _ x) = PointChainAction X g _ (Φ x))
    (conv : ∀ S, Convex ℝ S → ∀ x, ForallSupport (VerticesIn S) x → ForallSupport (VerticesIn S) (Φ x)) {f : List X.Z → A} (h : Rel X c f) :
    Rel X c (pull Φ f) := by
  constructor
  · intro g s
    by_cases l : s.length = k + 1
    · obtain ⟨σ, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn l
      have e : Finsupp.single (pts X (X.vertexAction₂ g ∘ σ)) (1 : ℤ) = PointChainAction X g _ (.single (pts X σ) 1) := by rw [pointChainAction_single]; rfl
      rw [List.map_ofFn, pull_ofFn, pull_ofFn, e, nat]
      refine Finsupp.induction_linear (Φ (.single (pts X σ) 1)) (by simp) (fun x y hx hy => by simp only [map_add, hx, hy]) fun t r => ?_
      rw [pointChainAction_single, E_single, E_single, ← h.inv g (.ofFn fun i => (t i, _)), List.map_ofFn]
      rfl
    · rw [pull_of_ne _ _ l, pull_of_ne _ _ (by rwa [List.length_map])]
  · rintro s ok ⟨a, ha, v, v0, lat, hv⟩
    by_cases l : s.length = k + 1
    · obtain ⟨σ, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn l
      have mem (i) : σ i ∈ (List.ofFn σ).toFinset := List.mem_toFinset.2 (List.mem_ofFn.2 ⟨i, rfl⟩)
      rw [pull_ofFn]
      refine E_eq_zero fun t ht => h.bdc _ (ok_ofFn_of_inS_cone _ (conv _ (ArtinGaloisProofs.CapProductCycle.cone_convex X) _ (forallSupport_single (inS_cone_of_ok ok)) t ht))
        ⟨a, fun z hz => ?_, v, v0, lat, fun y hy => hv y (convexHull_min (fun y hy => ?_) (convex_convexHull ..) hy)⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_toFinset.1 hz)
        exact ha (σ 0) (mem 0)
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_toFinset.1 hz)
        refine conv _ (convex_convexHull ..) _ (forallSupport_single fun i => ?_) t ht i
        exact subset_convexHull _ _ (Finset.mem_image_of_mem Prod.fst (mem i))
    · exact pull_of_ne _ _ l

theorem eventually_small {t : Fin (k + 1) → X.H} (ht : VerticesIn X.cone t) (O : X.H → Set X.H) (hO : ∀ y ∈ X.cone, O y ∈ 𝓝 y) :
    ∀ᶠ j : ℕ in atTop, ForallSupport (fun s => ∃ y ∈ X.cone, ∀ i, s i ∈ O y) ((sdM k ^ j) (.single t 1)) := by
  obtain ⟨δ, pos, h⟩ := lebesgue_number_lemma_of_metric ((Set.finite_range t).isCompact_convexHull (𝕜 := ℝ))
    (c := fun y : X.cone => interior (O y)) (fun _ => isOpen_interior) fun y hy =>
    have := convexHull_subset_of_verticesIn (ArtinGaloisProofs.CapProductCycle.cone_convex X) ht hy
    Set.mem_iUnion.2 ⟨⟨y, this⟩, mem_interior_iff_mem_nhds.2 (hO y this)⟩
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (k : ℝ) / (k + 1)) (by positivity)
    ((div_lt_one (by positivity)).2 (lt_add_one _))).mul_const (‖t‖ + ‖t‖)
  rw [zero_mul] at lim
  filter_upwards [lim.eventually_lt_const pos] with j hj s hs
  obtain ⟨y, hy⟩ := h (s 0) (verticesIn_subdivisionMap_pow (convex_convexHull ..) k j (forallSupport_single fun i => subset_convexHull _ _ (Set.mem_range_self i)) s hs 0)
  refine ⟨y, y.2, fun i => interior_subset (hy (mem_ball_iff_norm.2 (lt_of_le_of_lt ?_ hj)))⟩
  refine meshLe_subdivisionMap_pow k j _ (forallSupport_single fun a b => ?_) s hs i 0
  exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm t a) (norm_le_pi_norm t b))

def val (D : (Fin m → X.Z) →₀ ℤ) (f : List X.Z → A) : A := ∑ σ ∈ D.support, D σ • f (.ofFn σ)

theorem main (ne : X.cone.Nonempty) (D : (Fin m → X.Z) →₀ ℤ) (ok : ∀ σ ∈ D.support, Ok X (.ofFn σ))
    (st : ∀ {A : Type} [AddCommGroup A] {h : List X.Z → A}, Rel X c h → val D (cob h) = 0)
    (O : X.Z → Set X.H) (hO : ∀ z, z.1 ∈ X.cone → O z ∈ 𝓝 z.1) : ∃ D' : (Fin m → X.Z) →₀ ℤ,
    (∀ σ ∈ D'.support, Ok X (.ofFn σ)) ∧ (∀ {A : Type} [AddCommGroup A] {h : List X.Z → A}, Rel X c h → val D' (cob h) = 0) ∧
    (∀ σ ∈ D'.support, ∃ z, z.1 ∈ X.cone ∧ ∀ i, (σ i).1 ∈ O z ∧ (σ i).2 = z.2) ∧
    ∀ {A : Type} [AddCommGroup A] {f : List X.Z → A}, Rel X c f → (∀ s, Ok X s → s.length = m + 1 → cob f s = 0) →
      val D' f = val D f := by
  match m, D with
  | 0, D => exact ⟨D, ok, st, fun _ _ => ⟨(ne.some, QuotientGroup.mk 1), ne.some_mem, (·.elim0)⟩, fun _ _ => rfl⟩
  | 1, D =>
    refine ⟨D, ok, st, fun σ hσ => ⟨σ 0, inS_cone_of_ok (ok σ hσ) 0, fun i => ?_⟩, fun _ _ => rfl⟩
    rw [Subsingleton.elim i 0]
    exact ⟨mem_of_mem_nhds (hO _ (inS_cone_of_ok (ok σ hσ) 0)), rfl⟩
  | k + 2, D =>
    obtain ⟨j, hj⟩ := ((eventually_all_finset D.support).2 fun σ hσ =>
      eventually_small (inS_cone_of_ok (ok σ hσ)) (fun y => O (y, (σ 0).2)) fun y hy => hO (y, _) hy).exists
    let D' := Finsupp.linearCombination ℤ (fun σ : Fin (k + 2) → X.Z =>
      ((sdM (k + 1) ^ j) (.single (pts X σ) 1)).mapDomain fun t i => (t i, (σ 0).2)) D
    have e {A : Type} [AddCommGroup A] (f : List X.Z → A) :
        val D' f = ∑ σ ∈ D.support, D σ • E (σ 0).2 f ((sdM (k + 1) ^ j) (.single (pts X σ) 1)) := by
      refine (Finsupp.linearCombination_apply ℤ (v := fun σ : Fin (k + 2) → X.Z => f (.ofFn σ)) D').symm.trans ?_
      rw [Finsupp.linearCombination_linearCombination, Finsupp.linearCombination_apply]
      simp only [Finsupp.linearCombination_mapDomain]
      rfl
    have cv := ArtinGaloisProofs.CapProductCycle.cone_convex X
    have inPhi (k) (S) (hS : Convex ℝ S) (x) (hx : ForallSupport (VerticesIn S) x) : ForallSupport (VerticesIn S) (Phi X k j x) := by
      rw [Phi_apply]
      exact forallSupport_sum _ _ fun i _ => verticesIn_homotopyMap hS k (verticesIn_subdivisionMap_pow hS k i hx)
    refine ⟨D', ?_, fun {A} _ h hh => ?_, ?_, fun {A} _ f hf coc => ?_⟩
    · refine forallSupport_linearCombination (P := fun σ => Ok X (.ofFn σ)) _ _ fun σ hσ => forallSupport_mapDomain _ fun t ht => ?_
      exact ok_ofFn_of_inS_cone _ (verticesIn_subdivisionMap_pow cv _ j (forallSupport_single (inS_cone_of_ok (ok σ hσ))) t ht)
    · rw [e, ← st (rel_pull (Φ := sdM k ^ j) (fun g => subdivision_pow_comm_Pm X g k j) (fun S hS x => verticesIn_subdivisionMap_pow hS k j) hh)]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [apply_ofFn_eq_of_ok (ok σ hσ) (cob _), E_cob, E_cob, E_pull, boundaryMap_subdivisionMap_pow]
    · refine forallSupport_linearCombination _ _ fun σ hσ => forallSupport_mapDomain _ fun t ht => ?_
      obtain ⟨y, hy, h⟩ := hj σ hσ t ht
      exact ⟨(y, (σ 0).2), hy, fun i => ⟨h i, rfl⟩⟩
    · rw [← sub_eq_zero, e, ← st (rel_pull (Φ := Phi X k j) (fun g => iteratedHomotopy_pointChainAction X g k j) (inPhi k) hf), val, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have z : E (σ 0).2 (cob f) (Phi X (k + 1) j (.single (pts X σ) 1)) = 0 :=
        E_eq_zero fun t ht => coc _ (ok_ofFn_of_inS_cone _ (inPhi _ _ cv _ (forallSupport_single (inS_cone_of_ok (ok σ hσ))) t ht)) List.length_ofFn
      have := congrArg (E (σ 0).2 f) (subdivision_homotopy_telescope k j (.single (pts X σ) 1))
      rw [← Phi_apply, ← Phi_apply, map_sub, map_sub, ← E_cob, z] at this
      rw [apply_ofFn_eq_of_ok (ok σ hσ) (cob _), apply_ofFn_eq_of_ok (ok σ hσ) f, E_cob, E_pull, this, ← smul_sub, sub_zero, sub_sub_cancel]

end ArtinSoluble.L.FE.IteratedSubdivision
