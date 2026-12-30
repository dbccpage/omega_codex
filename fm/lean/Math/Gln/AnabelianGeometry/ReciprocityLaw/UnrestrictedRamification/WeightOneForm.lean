import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.WeightOneHeisenberg
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Duality
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingExists
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalBasic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.WeightOne
open Filter Topology Layers.Cusps Weights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CrossedProductTowers.CP (mem_cyc_conj_iff_conj_mem_cyc)

variable {G H M : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [NormedAddCommGroup M] {p : ℕ} [Fact p.Prime]

structure IsClass (C : Set G) (f : G → M) : Prop where
  continuous : Continuous f
  map_mul : ∀ x y, f (x * y) = f x + f y
  eq_zero : ∀ x ∈ C, f x = 0

variable {C : Set G}

namespace IsClass
variable {f : G → M} (hf : IsClass C f)
include hf

def hom : G →* Multiplicative M := .mk' (fun x => .ofAdd (f x)) hf.map_mul

theorem map_zpow (x : G) (k : ℤ) : f (x ^ k) = k • f x := hf.hom.map_zpow x k

theorem map_conj (d x : G) : f (d * x * d⁻¹) = f x := by
  change hf.hom _ = hf.hom _
  simp

theorem isClosed_ker : IsClosed (hf.hom.ker : Set G) :=
  isClosed_singleton (x := (0 : M)).preimage hf.continuous

theorem comp (j : H →* G) (hj : Continuous j) : IsClass (j ⁻¹' C) (f ∘ j) :=
  ⟨hf.continuous.comp hj, fun x y => by simp [hf.map_mul], fun _ => hf.eq_zero _⟩

theorem mono {D : Set G} (h : D ⊆ C) : IsClass D f := ⟨hf.1, hf.2, fun x hx => hf.3 x (h hx)⟩

end IsClass

omit [Group G] [TopologicalSpace G] in
theorem intersectionForm_scale {g : ℕ} (a b : Fin g → G) {f f' : G → ℚ_[p]} {l l' : G → ℤ_[p]}
    {d d' : ℚ_[p]} (h : ∀ x, f x = d * l x) (h' : ∀ x, f' x = d' * l' x) :
    intersectionForm a b f f' = d * d' * (intersectionForm a b l l' : ℤ_[p]) := by
  simp only [intersectionForm, PadicInt.coe_sum, Finset.mul_sum, h, h']
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem IsClass.exists_integral [CompactSpace G] {f : G → ℚ_[p]} (hf : IsClass C f) :
    ∃ (d : ℚ_[p]) (l : G → ℤ_[p]), IsClass C l ∧ ∀ x, f x = d * l x := by
  obtain ⟨d, l, hl, h⟩ := DeRham.Duality.exists_integral p hf.1 hf.2
  obtain rfl | hd := eq_or_ne d 0
  · exact ⟨0, 0, ⟨continuous_const, by simp, by simp⟩, by simp [h]⟩
  exact ⟨d, l, ⟨continuousOn_univ.1 hl.1, fun x y => hl.2 x trivial y trivial,
    fun x hx => by simpa [h, hd] using hf.eq_zero x hx⟩, h⟩

theorem intersectionForm_eq_of_integral [CompactSpace G] {g g' : ℕ} (a' b' : Fin g' → G)
    (a b : Fin g → G) {u : ℤ_[p]} (h : ∀ l l' : G → ℤ_[p], AbsoluteGrothendieck.SecondMomentDistributions.IsHom p ⊤ l →
      AbsoluteGrothendieck.SecondMomentDistributions.IsHom p ⊤ l' → intersectionForm a' b' l l' = u * intersectionForm a b l l')
    {f f' : G → ℚ_[p]} (hf : IsClass C f) (hf' : IsClass C f') :
    intersectionForm a' b' f f' = u * intersectionForm a b f f' := by
  obtain ⟨d, l, hl, e⟩ := DeRham.Duality.exists_integral p hf.1 hf.2
  obtain ⟨d', l', hl', e'⟩ := DeRham.Duality.exists_integral p hf'.1 hf'.2
  simp only [intersectionForm_scale _ _ e e', h l l' hl hl', PadicInt.coe_mul]
  ring

theorem isSurfacePresentation_iff {g n : ℕ} {a b : Fin g → G} {c : Fin n → G} :
    IsSurfacePresentation a b c ↔ PreAll a b c := by
  simp only [IsSurfacePresentation, funext_iff]
  rfl

variable [IsTopologicalGroup G] [IsTopologicalGroup H]

theorem map_mem_cyc (j : H →* G) (hj : IsInducing j) (x z : H) : j x ∈ Cyc (j z) ↔ x ∈ Cyc z := by
  refine .trans ?_ (Set.ext_iff.1 (hj.closure_eq_preimage_closure_image (Subgroup.zpowers z)) x).symm
  rw [Cyc, ← MonoidHom.map_zpowers]
  rfl

def cusp (c : G) : Set G := {x | ∃ d, x ∈ Cyc (d * c * d⁻¹)}

theorem mem_cusp_self (c : G) : c ∈ cusp c := ⟨1, by simpa using self_mem_procyclic c⟩

theorem cusp_subset {c : G} {N : Subgroup G} [hN : N.Normal] (h : IsClosed (N : Set G)) (hc : c ∈ N) :
    cusp c ⊆ N := fun _ ⟨d, hx⟩ => procyclic_le_of_isClosed₄ h (hN.conj_mem c hc d) hx

structure Presentation (C : Set G) where
  {g n : ℕ}
  a : Fin g → G
  b : Fin g → G
  c : Fin n → G
  presents : IsSurfacePresentation a b c
  hyperbolic : 2 < 2 * g + n
  mem_iff : ∀ x, x ∈ C ↔ ∃ i, x ∈ cusp (c i)

namespace Presentation
variable (P : Presentation C)

abbrev form (f f' : G → ℚ_[p]) : ℚ_[p] := intersectionForm P.a P.b f f'

theorem loop_mem (i) : P.c i ∈ C := (P.mem_iff _).2 ⟨i, mem_cusp_self _⟩

theorem subset_normal {N : Subgroup G} [N.Normal] (h : IsClosed (N : Set G)) (hc : ∀ i, P.c i ∈ N) :
    C ⊆ N := fun x hx => ((P.mem_iff x).1 hx).elim fun i hi => cusp_subset h (hc i) hi

theorem isClass {f : G → M} (hf : IsClass ∅ f) (hc : ∀ i, f (P.c i) = 0) : IsClass C f :=
  ⟨hf.1, hf.2, fun _ hx => P.subset_normal hf.isClosed_ker hc hx⟩

theorem exists_class (u v : Fin P.g → ℤ_[p]) :
    ∃ f : G → ℚ_[p], IsClass C f ∧ (∀ i, f (P.a i) = u i) ∧ ∀ i, f (P.b i) = v i := by
  obtain ⟨φ, hx, -, -, ha, hb, hc⟩ := Heisenberg.exists_hom P.presents <|
    (Heisenberg.surfaceWord_eq_one_iff (⟨u ·, 0, 0⟩) (⟨v ·, 0, 0⟩) 0).2 (by simp [intersectionForm])
  exact ⟨fun s => (φ s).x, P.isClass ⟨continuous_subtype_val.comp hx, by simp, by simp⟩
    (by simp [hc]), by simp [ha], by simp [hb]⟩

variable [CompactSpace G] [TotallyDisconnectedSpace G]

theorem class_ext {f f' : G → M} (hf : IsClass C f) (hf' : IsClass C f')
    (ha : ∀ i, f (P.a i) = f' (P.a i)) (hb : ∀ i, f (P.b i) = f' (P.b i)) (x : G) : f x = f' x :=
  (isClosed_eq hf.1 hf'.1).closure_subset <|
    (topologicalClosure_eq_top P.presents (H := hf.hom.eqLocus hf'.hom) ha hb fun i =>
      (hf.3 _ (P.loop_mem i)).trans (hf'.3 _ (P.loop_mem i)).symm).ge (Subgroup.mem_top x)

variable {f f' : G → ℚ_[p]}

theorem eq_zero_of_form (hf : IsClass C f) (h : ∀ f', IsClass C f' → P.form f f' = 0) : f = 0 := by
  have e (i j : Fin P.g) : ((Pi.single i 1 : _ → ℤ_[p]) j : ℚ_[p]) = if j = i then 1 else 0 := by
    split_ifs with hj <;> simp [hj]
  refine funext (P.class_ext hf ⟨continuous_const, by simp, by simp⟩ (fun i => ?_) fun i => ?_)
  · obtain ⟨f', hf', ha, hb⟩ := P.exists_class (p := p) 0 (Pi.single i 1)
    simpa [intersectionForm, ha, hb, e] using h f' hf'
  · obtain ⟨f', hf', ha, hb⟩ := P.exists_class (p := p) (Pi.single i 1) 0
    simpa [intersectionForm, ha, hb, e] using h f' hf'

theorem exists_heisenberg_entry (hf : IsClass C f) (hf' : IsClass C f') (i : Fin P.n) :
    ∃ r : G → ℚ_[p], Continuous r ∧
      (∀ j d (k : ℤ), r ((d * P.c j * d⁻¹) ^ k) = if j = i then k * P.form f f' else 0) ∧
      ∀ (g n : ℕ) (a b : Fin g → G) (c : Fin n → G), surfaceWord a b c = 1 → (∀ j, c j ∈ C) →
        intersectionForm a b f f' = ∑ j, r (c j) := by
  obtain ⟨d, l, hl, e⟩ := hf.exists_integral
  obtain ⟨d', l', hl', e'⟩ := hf'.exists_integral
  let s (x : G) : Heisenberg ℤ_[p] := ⟨l x, l' x, 0⟩
  obtain ⟨φ, hx, hy, hz, ha, hb, hc⟩ := Heisenberg.exists_hom P.presents <|
    (Heisenberg.surfaceWord_eq_one_iff (s ∘ P.a) (s ∘ P.b)
      (Pi.single i (-intersectionForm P.a P.b l l'))).2 (by simp [intersectionForm, s])
  replace hx : ∀ u, (φ u).x = l u := P.class_ext (P.isClass ⟨hx, by simp, by simp⟩ (by simp [hc])) hl
    (by simp [ha, s]) (by simp [hb, s])
  replace hy : ∀ u, (φ u).y = l' u := P.class_ext (P.isClass ⟨hy, by simp, by simp⟩ (by simp [hc])) hl'
    (by simp [ha, s]) (by simp [hb, s])
  simp only [form, intersectionForm_scale _ _ e e']
  refine ⟨fun u => -(d * d') * (φ u).z, continuous_const.mul (continuous_subtype_val.comp hz),
    fun j u k => ?_, fun g n a b c hw hC => ?_⟩
  · simp only [map_zpow, map_mul, map_inv, hc, Heisenberg.conj_central, Heisenberg.central_zpow,
      Pi.single_apply]
    split_ifs <;> push_cast <;> ring
  · have : φ ∘ c = fun j => ⟨0, 0, (φ (c j)).z⟩ := funext fun j =>
      Heisenberg.ext ((hx _).trans (hl.3 _ (hC j))) ((hy _).trans (hl'.3 _ (hC j))) rfl
    replace hw := congrArg φ hw
    rw [map_surfaceWord, map_one, this, Heisenberg.surfaceWord_eq_one_iff] at hw
    replace hw : intersectionForm a b l l' = -∑ j, (φ (c j)).z := by
      simpa only [intersectionForm, Function.comp_apply, hx, hy] using eq_neg_of_add_eq_zero_left hw
    simp [hw, PadicInt.coe_sum, Finset.mul_sum]

theorem form_comp_mul (hf : IsClass C f) (hf' : IsClass C f') (T : G →* G)
    (hT : ∀ j, T (P.c j) ∈ cusp (P.c j)) {ψ : G → ℂ_[p]} (hψ : IsClass ∅ ψ) (i : Fin P.n) :
    algebraMap _ _ (P.form (f ∘ T) (f' ∘ T)) * ψ (P.c i) =
      ψ (T (P.c i)) * algebraMap _ _ (P.form f f') := by
  obtain ⟨r, hc, hr, h⟩ := P.exists_heisenberg_entry hf hf' i
  replace h : P.form (f ∘ T) (f' ∘ T) = ∑ j, r (T (P.c j)) := h _ _ (T ∘ P.a) (T ∘ P.b) (T ∘ P.c)
    (by rw [← map_surfaceWord, P.presents.1, map_one]) fun j => (P.mem_iff _).2 ⟨j, hT j⟩
  choose d hd using hT
  rw [h, Fintype.sum_eq_single i fun j hj => ?_]
  · refine closure_minimal ?_ (isClosed_eq (((continuous_algebraMap _ _).comp hc).mul_const _)
      (hψ.1.mul_const _)) (hd i)
    rintro _ ⟨k, rfl⟩
    change algebraMap _ _ (r (_ ^ k)) * _ = ψ (_ ^ k) * _
    rw [hr, hψ.map_zpow, hψ.map_conj]
    simp [mul_right_comm]
  · refine closure_minimal ?_ (isClosed_eq hc continuous_const) (hd j)
    rintro _ ⟨k, rfl⟩
    exact (hr ..).trans (by simp [hj])

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem eventually_mem_cusp (i : Fin P.n) : ∀ᶠ x in 𝓝 (P.c i), x ∈ C → x ∈ cusp (P.c i) := by
  choose φ hφ hi hj using exists_hom_separating P.presents P.hyperbolic i
  filter_upwards [eventually_all.2 fun j => (hφ j).eventually_eq (P.c i)] with x hx hC
  obtain ⟨j, h⟩ := (P.mem_iff x).1 hC
  obtain rfl | hne := eq_or_ne j i
  · exact h
  · exact (hi j ((hx j).symm.trans
      (cusp_subset (N := (φ j).ker) ((hφ j).isClosed_fiber 1) (hj j hne) h))).elim

variable [T2Space G]

theorem coe_mem_iff {U : Subgroup G} (hU : IsOpen (U : Set G)) {m : ℕ} {base : Fin m → Fin P.n}
    {t : Fin m → G} (h : ListsCuspDoubleCosets P.c U base t) {y : Fin m → U} (hy : AbsoluteGrothendieck.CurveGroupType.IsConjCuspElements P.c U base t y) (x : U) :
    (x : G) ∈ C ↔ ∃ j, x ∈ cusp (y j) := by
  choose u hu using hy
  have key (j) (v : U) : x ∈ Cyc (v * y j * v⁻¹) ↔
      (x : G) ∈ Cyc (v * u j * t j * P.c (base j) * (v * u j * t j : G)⁻¹) := by
    rw [← map_mem_cyc U.subtype .subtypeVal, map_mul, map_mul, map_inv]
    simp only [U.subtype_apply, hu, mem_cyc_conj_iff_conj_mem_cyc, procyclic_cuspElement_eq_inf hU, Subgroup.mem_inf]
    refine (and_iff_left ((u j)⁻¹ * (v⁻¹ * x * v) * u j).2).trans (by simp [mul_assoc])
  rw [P.mem_iff]
  refine ⟨fun ⟨i, d, hx⟩ => ?_, fun ⟨j, v, hx⟩ => ⟨_, _, (key j v).1 hx⟩⟩
  obtain ⟨j, ⟨rfl, v, hv, z, hz, rfl⟩, -⟩ := h i d
  refine ⟨j, ⟨v, hv⟩ * (u j)⁻¹, (key ..).2 ?_⟩
  rw [mem_cyc_conj_iff_conj_mem_cyc] at hx ⊢
  simpa [mul_assoc] using mul_mem (mul_mem hz hx) (inv_mem hz)

variable (p)

theorem exists_subgroup {U : Subgroup G} (hU : IsOpen (U : Set G)) :
    ∃ (Q : Presentation (U.subtype ⁻¹' C)) (d : ℕ), d ≠ 0 ∧ ∀ f f' : G → ℚ_[p], IsClass C f →
      IsClass C f' → Q.form (f ∘ U.subtype) (f' ∘ U.subtype) = d * P.form f f' := by
  have := U.quotient_finite_of_isOpen hU
  have := U.finiteIndex_of_finite_quotient
  have hd : 0 < U.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  obtain hn | hn := P.n.eq_zero_or_pos
  · obtain @⟨g, n, a, b, c, h, hg, hC⟩ := P
    obtain rfl : n = 0 := hn
    obtain ⟨a', b', h', e⟩ := AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.OpenSubgroupType.openSubgroupIsSurfaceGroup_of_hasType AbsoluteGrothendieck.CurveGroupType.openSubgroupHasType_holds G g a b U (by omega)
      (Subsingleton.elim c (AbsoluteGrothendieck.ClosedSurfaceTowers.nil G) ▸ isSurfacePresentation_iff.1 h) hU
    have := Nat.mul_pos hd (show 0 < g - 1 by omega)
    exact ⟨⟨a', b', _, isSurfacePresentation_iff.2 h', by omega, by simp [hC]⟩, U.index, hd.ne',
      fun f f' => intersectionForm_eq_of_integral (U.subtype ∘ a') (U.subtype ∘ b') a b (e p)⟩
  obtain ⟨m, base, t, hl⟩ := ProPQuotientSignature.exists_lst_of_isOpen (x := P.c) hU
  obtain ⟨g, a, b, y, hy, h, hurwitz⟩ := AbsoluteGrothendieck.CurveGroupType.openSubgroupHasType_holds G _ _ _ _ _ U m base t hn
    (isSurfacePresentation_iff.1 P.presents) hU hl
  have := mul_pos (Int.natCast_pos.2 hd) (show 0 < 2 * (P.g : ℤ) - 2 + P.n by
    have := P.hyperbolic; omega)
  let Q : Presentation (U.subtype ⁻¹' C) :=
    ⟨a, b, y, isSurfacePresentation_iff.2 h, by omega, P.coe_mem_iff hU hl hy⟩
  have power (j) : ∃ (k : ℕ) (d : G), k ≠ 0 ∧ (y j : G) = (d * P.c (base j) * d⁻¹) ^ (k : ℤ) := by
    obtain ⟨u, hu⟩ := hy j
    refine ⟨U.relIndex (.zpowers (t j * P.c (base j) * (t j)⁻¹)), u * t j,
      Subgroup.FiniteIndex.index_ne_zero, ?_⟩
    rw [hu, cu, zpow_natCast, conj_pow, conj_pow]
    simp [mul_assoc]
  choose k d hk hy using power
  obtain ⟨i, -⟩ := hl ⟨0, hn⟩ 1
  refine ⟨Q, ∑ j, if base j = base i then k j else 0, by simp [hk], fun f f' hf hf' => ?_⟩
  obtain ⟨r, -, hr, e⟩ := P.exists_heisenberg_entry hf hf' (base i)
  refine (e _ _ (U.subtype ∘ Q.a) (U.subtype ∘ Q.b) (U.subtype ∘ Q.c)
    (by rw [← map_surfaceWord, Q.presents.1, map_one]) Q.loop_mem).trans ?_
  change ∑ j, r (y j) = _
  simp only [hy, hr]
  simp [Finset.sum_mul]

theorem exists_cover (j : H →* G) (hj : IsOpenEmbedding j) :
    ∃ (Q : Presentation (j ⁻¹' C)) (d : ℕ), d ≠ 0 ∧ ∀ f f' : G → ℚ_[p], IsClass C f →
      IsClass C f' → Q.form (f ∘ j) (f' ∘ j) = d * P.form f f' := by
  obtain ⟨Q, d, hd, h⟩ := P.exists_subgroup p (U := j.range) hj.isOpen_range
  obtain ⟨e, he⟩ : ∃ e : j.range ≃ₜ* H, ∀ x, j (e x) = x :=
    let e : H ≃ₜ* j.range := .mk' hj.isEmbedding.toHomeomorph fun x y => Subtype.ext (map_mul j x y)
    ⟨e.symm, fun x => congrArg Subtype.val (e.apply_symm_apply x)⟩
  refine ⟨⟨_, _, _, isSurfacePresentation_iff.2 (preAll_of_isSurfacePresentation e Q.presents),
    Q.hyperbolic, e.surjective.forall.2 fun x => ?_⟩, d, hd, ?_⟩
  · rw [Set.mem_preimage, he]
    refine (Q.mem_iff x).trans (exists_congr fun i => .trans ?_ e.surjective.exists.symm)
    exact exists_congr fun d =>
      (map_mem_cyc (e : j.range →* H) e.toHomeomorph.isInducing ..).symm.trans (by simp)
  · simpa only [form, intersectionForm, Function.comp_apply, he, Subgroup.subtype_apply] using h

end Presentation
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.WeightOne
