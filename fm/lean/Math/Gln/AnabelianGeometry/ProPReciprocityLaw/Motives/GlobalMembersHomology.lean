import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Existence
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.LocalSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives.GlobalMembers
open Matrix Module AnabelianReciprocityLaw AnabelianReciprocityLaw.Layers.Existence

section coordinates
variable {P k : Type} [Field k] {H : Submodule k (P → k)} {n : ℕ} (b : Basis (Fin n) k H)

def coordinates (x : P) (i : Fin n) : k := (b i).1 x

theorem equivFun_symm_apply (c : Fin n → k) (x : P) :
    (b.equivFun.symm c).1 x = c ⬝ᵥ coordinates b x := by
  simp [dotProduct, coordinates]

theorem apply_eq_dotProduct (f : H) (x : P) : f.1 x = b.equivFun f ⬝ᵥ coordinates b x := by
  rw [← equivFun_symm_apply, LinearEquiv.symm_apply_apply]

theorem eq_of_dotProduct_coordinates {c d : Fin n → k}
    (h : ∀ x, c ⬝ᵥ coordinates b x = d ⬝ᵥ coordinates b x) : c = d :=
  b.equivFun.symm.injective (Subtype.ext (funext fun x => by simp only [equivFun_symm_apply, h]))

theorem eq_of_mulVec_coordinates {A B : Matrix (Fin n) (Fin n) k}
    (h : ∀ x, A *ᵥ coordinates b x = B *ᵥ coordinates b x) : A = B :=
  funext fun i => eq_of_dotProduct_coordinates b fun x => congrFun (h x) i

theorem span_coordinates : Submodule.span k (Set.range (coordinates b)) = ⊤ :=
  span_flip_eq_top_iff_linearIndependent.2 (b.linearIndependent.map' _ H.ker_subtype)

end coordinates

variable {p g N : ℕ} {P : Type} [Group P] [TopologicalSpace P] {U : Subgroup P}

theorem exists_generators [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    (hP : IsProSurfaceGroup p g P) (hU : IsOpen (U : Set P)) :
    ∃ T : Set U, T.Finite ∧ Dense (Subgroup.closure T : Set U) := by
  obtain ⟨hp, a, b, hab, h⟩ := hP
  have map {G Q : Type} [Group G] [Group Q] (f : G →* Q) (a b : Fin g → G) :
      f (surfaceWord a b ![]) = surfaceWord (f ∘ a) (f ∘ b) ![] := by
    simp [surfaceWord, map_list_prod, Function.comp_def]
  refine exists_finite_dense_of_isOpenEmbedding U.subtype hU.isOpenEmbedding_subtypeVal
    (Set.range a ∪ Set.range b).toFinite.toFinset fun x => mem_closure_iff.2 fun V hV hx => ?_
  rw [Set.Finite.coe_toFinset]
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hV.preimage (f := (x * ·)) (by fun_prop)) (by simpa using hx)
  let q := QuotientGroup.mk' N.toSubgroup
  let H := (Subgroup.closure (Set.range a ∪ Set.range b)).map q
  have hw : surfaceWord (q ∘ a) (q ∘ b) ![] = 1 := by rw [← map, hab, map_one]
  obtain ⟨f, ⟨hf, fa, fb⟩, -⟩ := h H
    (fun i => ⟨q (a i), _, Subgroup.subset_closure (by simp), rfl⟩)
    (fun i => ⟨q (b i), _, Subgroup.subset_closure (by simp), rfl⟩) ((hp N).to_subgroup H)
    (Subtype.ext ((map H.subtype _ _).trans hw))
  have hq : H.subtype.comp f = q := (h _ _ _ (hp N) hw).unique
    ⟨hf.comp Subtype.val, congrArg (Subtype.val ∘ ·) fa, congrArg (Subtype.val ∘ ·) fb⟩
    ⟨(IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, rfl, rfl⟩
  obtain ⟨y, hy, e⟩ := (f x).2
  exact ⟨y, by simpa using hN (QuotientGroup.eq.1 (e.trans (DFunLike.congr_fun hq x)).symm), hy⟩

def IsClass {M : Type} [AddCommGroup M] [TopologicalSpace M] (U : Subgroup P) (f : P → M) : Prop :=
  Continuous f ∧ (∀ x ∉ U, f x = 0) ∧ ∀ x ∈ U, ∀ y ∈ U, f (x * y) = f x + f y

section classes
variable {M : Type} [AddCommGroup M] [TopologicalSpace M] {f : P → M} (hf : IsClass U f)
include hf

theorem IsClass.comp {α : MulAut P} (hα : Continuous α) (hU : ∀ x, α x ∈ U ↔ x ∈ U) :
    IsClass U (f ∘ α) :=
  ⟨hf.1.comp hα, fun x hx => hf.2.1 _ (mt (hU x).1 hx), fun x hx y hy =>
    (congrArg f (map_mul α x y)).trans (hf.2.2 _ ((hU x).2 hx) _ ((hU y).2 hy))⟩

theorem IsClass.conj {u : P} (hu : u ∈ U) (x : P) : f (u * x * u⁻¹) = f x := by
  have h : u * x * u⁻¹ ∈ U ↔ x ∈ U := by
    rw [mul_mem_cancel_right (inv_mem hu), mul_mem_cancel_left hu]
  by_cases hx : x ∈ U
  · refine add_right_cancel (b := f u) ?_
    rw [← hf.2.2 _ (h.2 hx) _ hu, inv_mul_cancel_right, hf.2.2 _ hu _ hx, add_comm]
  · rw [hf.2.1 x hx, hf.2.1 _ (mt h.1 hx)]

theorem IsClass.mem {T : Set U} (hT : Dense (Subgroup.closure T : Set U)) (W : AddSubgroup M)
    (hW : IsClosed (W : Set M)) (h : ∀ x ∈ T, f x ∈ W) (x : P) : f x ∈ W := by
  by_cases hx : x ∈ U
  · exact mem_of_dense_closure (f := fun x : U => f x) hT (hf.1.comp continuous_subtype_val)
      (fun x y => hf.2.2 _ x.2 _ y.2) W hW h ⟨x, hx⟩
  · exact hf.2.1 x hx ▸ zero_mem W

end classes

variable [Fact p.Prime]

variable (p U) in
def rationalLayer : Submodule ℚ_[p] (P → ℚ_[p]) where
  carrier := {f | IsClass U f}
  zero_mem' := ⟨continuous_const, by simp, by simp⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun x h => by simp [hf.2.1 x h, hg.2.1 x h],
    fun x hx y hy => by simp [hf.2.2 x hx y hy, hg.2.2 x hx y hy, add_add_add_comm]⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, fun x h => by simp [hf.2.1 x h],
    fun x hx y hy => by simp [hf.2.2 x hx y hy, mul_add]⟩

variable [IsTopologicalGroup P]

theorem isHomologyBasis_coordinates (hU : IsOpen (U : Set P))
    (b : Basis (Fin N) ℚ_[p] (rationalLayer p U)) : IsHomologyBasis U (coordinates b) where
  continuousOn := (continuous_pi fun i => (b i).2.1).continuousOn
  map_mul x hx y hy := funext fun i => (b i).2.2.2 x hx y hy
  existsUnique f hc ha := by
    have clopen : IsClopen (U : Set P) := ⟨U.isClosed_of_isOpen hU, hU⟩
    let F : rationalLayer p U := ⟨(U : Set P).indicator f,
      continuous_indicator (by simp [clopen.frontier_eq]) (by rwa [clopen.1.closure_eq]),
      fun x hx => by simp [hx], fun x hx y hy => by simp [hx, hy, mul_mem hx hy, ha]⟩
    have hF (x) (hx : x ∈ U) : f x = b.equivFun F ⬝ᵥ coordinates b x :=
      (Set.indicator_of_mem (s := (U : Set P)) hx f).symm.trans (apply_eq_dotProduct b F x)
    refine ⟨_, hF, fun c h => eq_of_dotProduct_coordinates b fun x => ?_⟩
    by_cases hx : x ∈ U
    · rw [← h x hx, hF x hx]
    · simp [show coordinates b x = 0 from funext fun i => (b i).2.2.1 x hx]

variable [CompactSpace P] [TotallyDisconnectedSpace P] (hP : IsProSurfaceGroup p g P)
  (hU : IsOpen (U : Set P))
include hP hU

theorem finiteDimensional_rationalLayer : FiniteDimensional ℚ_[p] (rationalLayer p U) := by
  obtain ⟨T, hfin, hT⟩ := exists_generators hP hU
  have := hfin.to_subtype
  refine .of_injective
    (LinearMap.funLeft ℚ_[p] ℚ_[p] (fun x : T => x.1.1) ∘ₗ (rationalLayer p U).subtype) ?_
  exact (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext <| funext <|
    IsClass.mem f.2 hT ⊥ isClosed_singleton fun x hx => congrFun hf ⟨x, hx⟩

theorem exists_dotProduct (b : Basis (Fin N) ℚ_[p] (rationalLayer p U)) {f : P → PadicAlgCl p}
    (hf : IsClass U f) : ∃ c, ∀ x, f x = c ⬝ᵥ algebraMap ℚ_[p] _ ∘ coordinates b x := by
  obtain ⟨T, hfin, hT⟩ := exists_generators hP hU
  let W := Submodule.span ℚ_[p] ((fun x : U => f x) '' T)
  have : FiniteDimensional ℚ_[p] W := .span_of_finite _ (hfin.image _)
  let F (x : P) : W := ⟨f x, hf.mem hT W.toAddSubgroup W.closed_of_finiteDimensional
    (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩) x⟩
  have hF : IsClass U F := ⟨hf.1.subtype_mk _, fun x hx => Subtype.ext (hf.2.1 x hx),
    fun x hx y hy => Subtype.ext (hf.2.2 x hx y hy)⟩
  let w := finBasis ℚ_[p] W
  let G (j) : rationalLayer p U := ⟨fun x => w.coord j (F x),
    (w.coord j).continuous_of_finiteDimensional.comp hF.1,
    fun x hx => by simp only [hF.2.1 x hx, map_zero],
    fun x hx y hy => by simp only [hF.2.2 x hx y hy, map_add]⟩
  refine ⟨∑ j, (w j).1 • algebraMap ℚ_[p] _ ∘ b.equivFun (G j), fun x => ?_⟩
  simp only [sum_dotProduct, smul_dotProduct, ← RingHom.map_dotProduct, ← apply_eq_dotProduct]
  refine (congrArg Subtype.val (w.sum_repr (F x))).symm.trans ?_
  rw [Submodule.coe_sum]
  exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ (w j).1).trans (mul_comm _ _)

end MainClauses.AnabelianReciprocity.ProP.Motives.GlobalMembers
