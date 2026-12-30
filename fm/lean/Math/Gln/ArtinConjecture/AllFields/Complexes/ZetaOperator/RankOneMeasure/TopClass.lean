import Gln.ArtinConjecture.AllFields.Chains.FundamentalFamily
import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.EquivariantFunctions
import Gln.ArtinConjecture.AllFields.Chains.Cuts.PairChains
import Gln.ArtinConjecture.AllFields.Chains.Orbits
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Zeta.RankOneMeasure
open Ch
variable {Γ I 𝒜 Y Y' M N W : Type} [Group Γ] [AddCommGroup M] [AddCommGroup N] [AddCommGroup W] {𝔉 : Fib Γ I} {D : ℕ}
  {α : Γ →* Equiv.Perm 𝒜} {good : Set 𝒜} {f : List 𝒜 → List I → ℤ} {mv : Γ →* Equiv.Perm Y} {ℓ ℓ' : Y → 𝒜} {η η' : Y → List I → M}

variable (𝔉 f ℓ η) in
def top : M := 𝔉.sum fun t => ∑ᶠ y, f [ℓ y] t • η y t

variable (α good mv ℓ) in
structure IsCocompactLabelling : Prop where
  mem : ∀ y, ℓ y ∈ good
  eqv : ∀ γ y, ℓ (mv γ y) = α γ (ℓ y)
  fib : ∀ a, {y | ℓ y = a}.Finite
  orb : ∃ T : Finset Y, ∀ y, ∃ γ, mv γ y ∈ T

variable (𝔉 mv η) in
structure IsCoc : Prop where
  nil : ∀ y, η y [] = 0
  bd : ∀ y t, 𝔉.bd t → η y t = 0
  inv : ∀ γ y t, η (mv γ y) (t.map (𝔉.act γ)) = η y t
  closed : ∀ y t, cob (η y) t = 0

theorem IsCoc.comp (h : IsCoc 𝔉 mv η) {mv' : Γ →* Equiv.Perm Y'} (q : Y' → Y) (e : ∀ γ y, q (mv' γ y) = mv γ (q y)) :
    IsCoc 𝔉 mv' fun y => η (q y) :=
  ⟨fun _ => h.nil _, fun _ => h.bd _, fun γ y t => by rw [e, h.inv], fun _ => h.closed _⟩

theorem IsCocompactLabelling.comp (h : IsCocompactLabelling α good mv ℓ) {mv' : Γ →* Equiv.Perm Y'} (q : Y' → Y) (e : ∀ γ y, q (mv' γ y) = mv γ (q y))
    (fin : ∀ y, (q ⁻¹' {y}).Finite) : IsCocompactLabelling α good mv' fun y => ℓ (q y) := by
  obtain ⟨T, hT⟩ := h.orb
  exact ⟨fun _ => h.mem _, fun γ y => by rw [e, h.eqv], fun a => (h.fib a).preimage' fun y _ => fin y,
    (T.finite_toSet.preimage' fun y _ => fin y).toFinset, fun y => by simpa [e] using hT (q y)⟩

omit [Group Γ] in
theorem top_equiv (e : Y' ≃ Y) : top 𝔉 f (fun y => ℓ (e y)) (fun y => η (e y)) = top 𝔉 f ℓ η :=
  congrArg 𝔉.sum (funext fun t => finsum_comp_equiv e (f := fun y => f [ℓ y] t • η y t))

omit [Group Γ] in
@[simp] theorem top_zero : top 𝔉 f ℓ (fun _ _ => (0 : M)) = 0 := by simp [top, Fib.sum]

variable (W) in
def fs (Z : Set Y) : Submodule ℤ (Y → W) where
  carrier := {h | (support h).Finite ∧ support h ⊆ Z}
  zero_mem' := by simp
  add_mem' a b := ⟨(a.1.union b.1).subset (support_add _ _), (support_add _ _).trans (Set.union_subset a.2 b.2)⟩
  smul_mem' r h a := ⟨a.1.subset (support_const_smul_subset r h), (support_const_smul_subset r h).trans a.2⟩

variable (mv) in
def fsRep (σ : Representation ℤ Γ W) : Representation ℤ Γ (Y → W) where
  toFun γ := LinearMap.pi fun y => σ γ ∘ₗ .proj (mv γ⁻¹ y)
  map_one' := LinearMap.ext fun _ => funext fun _ => by simp
  map_mul' _ _ := LinearMap.ext fun _ => funext fun _ => by simp

@[simp] theorem fsRep_apply (σ : Representation ℤ Γ W) (γ h y) : fsRep mv σ γ h y = σ γ (h (mv γ⁻¹ y)) := rfl

theorem fs_lin (Z : Set Y) (F : Y → W →+ M) : LinOn (fs W Z) fun h => ∑ᶠ y, F y (h y) := by
  have fin {h} (m : h ∈ fs W Z) : (support fun y => F y (h y)).Finite := m.1.subset fun y a b => a (by simp [b])
  exact ⟨fun a ha b hb => by simpa using finsum_add_distrib (fin ha) (fin hb),
    fun r a ha => by simpa only [Pi.smul_apply, map_zsmul] using (smul_finsum' r (fin ha)).symm⟩

variable (𝔉 mv) in
abbrev fsSys (Z : Set Y) : Sys ℤ Γ I (Y → ℤ) := 𝔉.sys (fun γ => fsRep mv (.trivial ℤ Γ ℤ) γ) (fs ℤ Z)

theorem IsCoc.isCo (h : IsCoc 𝔉 mv η) (Z) : (fsSys 𝔉 mv Z).IsCo fun t a => ∑ᶠ y, a y • η y t where
  nil := by simp [h.nil]
  lin t :=
    have := fs_lin Z fun y => zmultiplesHom M (η y t)
    ⟨fun a ha b hb => this.add a (Fn.mem_sub.1 ha).1 b (Fn.mem_sub.1 hb).1, fun r a ha => this.smul r a (Fn.mem_sub.1 ha).1⟩
  null t a _ n := by
    by_cases z : a = 0
    · simp [z]
    · simp [h.bd _ _ (Fn.mem_null.1 n z)]
  inv γ t a _ _ := by rw [← finsum_comp_equiv (mv γ)]; exact finsum_congr fun y => congrArg₂ _ (by simp) (h.inv γ y t)

theorem isSoft (σ : Representation ℤ Γ W) {Z : Set Y} (st : ∀ γ, ∀ y ∈ Z, mv γ y ∈ Z) (g : ∀ y ∈ Z, ℓ y ∈ good)
    (e : ∀ γ y, ℓ (mv γ y) = α γ (ℓ y)) : IsSoft α good (fsRep mv σ) mv (fs W Z) ℓ where
  act γ y := ⟨.ofBijective (σ γ) (σ.apply_bijective γ), by simp⟩
  stable γ h m := by
    have : support (fsRep mv σ γ h) ⊆ mv γ '' support h := fun y a => ⟨mv γ⁻¹ y, fun b => a (by rw [fsRep_apply, b, map_zero]), by simp⟩
    exact ⟨(m.1.image _).subset this, this.trans (Set.image_subset_iff.2 fun y a => st γ y (m.2 a))⟩
  lat h m y a := ⟨g y (m.2 a), (e · y)⟩
  cut h m a := by
    have : support ({y | ℓ y = a}.indicator h) ⊆ support h := by simp
    exact ⟨m.1.subset this, this.trans m.2⟩
  fin h m := m.1.image _

theorem IsCocompactLabelling.isSoft (h : IsCocompactLabelling α good mv ℓ) : IsSoft α good (fsRep mv (.trivial ℤ Γ ℤ)) mv (fs ℤ .univ) ℓ :=
  RankOneMeasure.isSoft _ (by simp) (fun y _ => h.mem y) h.eqv

namespace IsCocompactLabelling
variable (h : IsCocompactLabelling α good mv ℓ) (hf : 𝔉.IsFam D α good f)
include h hf

theorem length {y t} (n : f [ℓ y] t ≠ 0) : t.length = D + 1 := ((hf.per [ℓ y] (by simp [h.mem])).supp t n).1

theorem pairs : ∃ (T : Finset (List I)) (Z : Finset Y), ∀ t y, f [ℓ y] t ≠ 0 → ∃ γ, t.map (𝔉.act γ) ∈ T ∧ mv γ y ∈ Z := by
  obtain ⟨Z, hZ⟩ := h.orb
  choose T hT using fun y => (hf.per [ℓ y] (by simp [h.mem])).fin
  refine ⟨Z.biUnion T, Z.biUnion fun y => (h.fib (ℓ y)).toFinset, fun t y n => ?_⟩
  obtain ⟨γ, m⟩ := hZ y
  obtain ⟨δ, a, b⟩ := hT (mv γ y) (t.map (𝔉.act γ)) (by rw [h.eqv]; exact (hf.eqv γ [ℓ y] t).trans_ne n)
  refine ⟨δ * γ, Finset.mem_biUnion.2 ⟨_, m, by rwa [← Fn.mv_mv hf.valid]⟩, Finset.mem_biUnion.2 ⟨_, m, ?_⟩⟩
  simpa [h.eqv] using Fn.mem_stab₁.1 a

theorem finite (t) : {y | f [ℓ y] t ≠ 0}.Finite := by
  obtain ⟨T, Z, H⟩ := h.pairs hf
  by_cases ne : t = []
  · exact Set.finite_empty.subset fun y n => by simpa [ne] using h.length hf n
  refine (T.finite_toSet.biUnion fun u _ => (Fn.finite_mv hf.valid ne u).image2 (fun γ y => mv γ⁻¹ y) Z.finite_toSet).subset fun y n => ?_
  obtain ⟨γ, a, b⟩ := H t y n
  exact Set.mem_biUnion a ⟨γ, List.Subset.refl _, _, b, by simp⟩

theorem exists_sum : ∃ (T : Finset (Fn.Orb 𝔉)) (Z : Fn.Orb 𝔉 → Finset Y), ∀ (M : Type) [AddCommGroup M] (η : Y → List I → M),
    top 𝔉 f ℓ η = ∑ o ∈ T, ∑ y ∈ Z o, f [ℓ y] o.out • η y o.out := by
  obtain ⟨T, Z, H⟩ := h.pairs hf
  refine ⟨T.image (Quot.mk _), fun o => (h.finite hf o.out).toFinset, fun M _ η => ?_⟩
  refine (finsum_congr fun o => finsum_eq_sum_of_support_subset_of_finite _ (fun y n => left_ne_zero_of_smul n) (h.finite hf _)).trans
    (finsum_eq_sum_of_support_subset _ fun o n => ?_)
  obtain ⟨y, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  obtain ⟨γ, a, -⟩ := H _ y (left_ne_zero_of_smul n)
  exact Finset.mem_image.2 ⟨_, a, Eq.trans (Eq.symm (Quot.sound ⟨γ, rfl⟩)) o.out_eq⟩

theorem map_top {F : Type} [FunLike F M N] [AddMonoidHomClass F M N] (g : F) (η) : g (top 𝔉 f ℓ η) = top 𝔉 f ℓ fun y t => g (η y t) := by
  obtain ⟨T, Z, H⟩ := h.exists_sum hf
  simp only [H, map_sum, map_zsmul]

theorem top_add (η η' : Y → List I → M) : (top 𝔉 f ℓ fun y t => η y t + η' y t) = top 𝔉 f ℓ η + top 𝔉 f ℓ η' := by
  obtain ⟨T, Z, H⟩ := h.exists_sum hf
  simp only [H, smul_add, Finset.sum_add_distrib]

theorem top_sub (η η' : Y → List I → M) : (top 𝔉 f ℓ fun y t => η y t - η' y t) = top 𝔉 f ℓ η - top 𝔉 f ℓ η' :=
  eq_sub_of_add_eq (by simp [← h.top_add hf])

theorem top_sum {ι : Type} (T : Finset ι) (η : ι → Y → List I → M) : (top 𝔉 f ℓ fun y t => ∑ i ∈ T, η i y t) = ∑ i ∈ T, top 𝔉 f ℓ (η i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T n ih => simp only [Finset.sum_insert n, h.top_add hf, ih]

theorem top_congr (e : ∀ y t, t.length = D + 1 → η y t = η' y t) : top 𝔉 f ℓ η = top 𝔉 f ℓ η' :=
  congrArg 𝔉.sum <| funext fun t => finsum_congr fun y => by
    by_cases n : f [ℓ y] t = 0
    · simp [n]
    · rw [e y t (h.length hf n)]

theorem top_push (q : Y' → Y) (F : Y → Finset Y') (hF : ∀ y y', y' ∈ F y ↔ q y' = y) (η : Y' → List I → M) :
    top 𝔉 f (fun y => ℓ (q y)) η = top 𝔉 f ℓ fun y t => ∑ y' ∈ F y, η y' t := congrArg 𝔉.sum <| funext fun t => by
  rw [finsum_eq_sum_of_support_subset_of_finite _ (fun y n => left_ne_zero_of_smul n) (h.finite hf t),
    finsum_eq_sum_of_support_subset (s := (h.finite hf t).toFinset.biUnion F) _ fun y n => by simpa [hF] using left_ne_zero_of_smul n,
    Finset.sum_biUnion fun a _ b _ n => Finset.disjoint_left.2 (by simp +contextual [hF, n])]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun y' m => by rw [← (hF y y').1 m]

theorem desc_d (c : IsCoc 𝔉 mv η) (x) : (fsSys 𝔉 mv .univ).desc (fun t a => ∑ᶠ y, a y • η y t) (d x) = 0 := by
  induction x using Sys.Ch.ind with
  | add x y a b => rw [map_add, map_add, a, b, add_zero]
  | of s a ha =>
    rw [(c.isCo _).desc_d (Fn.valid_sys hf.valid h.isSoft.stable) ha]
    simp only [fun t => finsum_eq_sum_of_support_subset_of_finite (fun y => a y • η y t) (fun y n => left_ne_zero_of_smul n)
      (Fn.mem_sub.1 ha).1.1, ArtinSoluble.Z.K.cob_sum, ArtinSoluble.Z.K.cob_smul, c.closed, smul_zero, Finset.sum_const_zero]

theorem top_eq (h' : IsCocompactLabelling α good mv ℓ') (c : IsCoc 𝔉 mv η) : top 𝔉 f ℓ' η = top 𝔉 f ℓ η := by
  obtain ⟨T, hT⟩ := h.orb
  have s : IsSection α (fsRep mv (.trivial ℤ Γ ℤ)) (fs ℤ .univ) ℓ 1 :=
    ⟨fun _ => rfl, fun a => ⟨(h.fib a).subset Set.support_indicator_subset, Set.subset_univ _⟩,
      T.image ℓ, fun y _ => (hT y).imp fun γ m => Finset.mem_image.2 ⟨_, m, h.eqv _ _⟩⟩
  obtain ⟨s', y, e⟩ := hf.cls_congr h.isSoft h'.isSoft s
  have := congrArg ((fsSys 𝔉 mv .univ).desc fun t a => ∑ᶠ y, a y • η y t) e
  rw [map_add, h.desc_d hf c, hf.desc_cls h.isSoft s (c.isCo _), hf.desc_cls h'.isSoft s' (c.isCo _)] at this
  simpa [Fib.cls, top] using this

theorem top_shift (c : IsCoc 𝔉 mv η) (e : Y ≃ Y) (k : ∀ γ y, e (mv γ y) = mv γ (e y)) : (top 𝔉 f ℓ fun y => η (e y)) = top 𝔉 f ℓ η :=
  ((h.comp e k fun y => (Set.finite_singleton y).preimage e.injective.injOn).top_eq hf h (c.comp e k)).trans (top_equiv e)

end IsCocompactLabelling

theorem exactAt_graded (hf : 𝔉.IsFund D α good f) (σ : Representation ℤ Γ W) (cut : 𝒜 → W →+ W)
    (eqv : ∀ γ a w, cut (α γ a) (σ γ w) = σ γ (cut a w)) (fin : ∀ w, (cut · w) ∈ fs W good ∧ ∑ᶠ a, cut a w = w) {n : ℤ} (l : D < n) :
    Ch.ExactAt (Cut.sy 𝔉 σ).Ch n := by
  have s := isSoft (mv := α) (ℓ := id) σ hf.good_act (fun _ h => h) fun _ _ => rfl
  have v := Cut.valid hf.valid σ
  have w := Fn.valid_sys hf.valid s.stable
  have i : (Cut.sy 𝔉 σ).IsMap (𝔉.sys (fun γ => fsRep α σ γ) (fs W good)) id id fun w a => cut a w :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => funext (by simp), fun _ _ _ => funext (by simp)⟩,
      fun γ _ _ w _ => funext fun a => by simpa using eqv γ (α γ⁻¹ a) w,
      fun _ _ w m => by rw [List.map_id]; exact Fn.mem_sub.2 ⟨(fin w).1, fun n => (Fn.mem_sub.1 m).2 fun z => n (funext (by simp [z]))⟩,
      fun _ _ w _ m => by rw [List.map_id]; exact Fn.mem_null.2 fun n => Fn.mem_null.1 m fun z => n (funext (by simp [z]))⟩
  have L := fs_lin good fun _ => AddMonoidHom.id W
  have r : (𝔉.sys (fun γ => fsRep α σ γ) (fs W good)).IsMap (Cut.sy 𝔉 σ) id id fun h => ∑ᶠ a, h a :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨fun a ha b hb => L.add a (Fn.mem_sub.1 ha).1 b (Fn.mem_sub.1 hb).1, fun r a ha => L.smul r a (Fn.mem_sub.1 ha).1⟩,
      fun γ _ _ h m => by rw [← finsum_comp_equiv (α γ)]; simpa using (map_finsum (σ γ) (Fn.mem_sub.1 m).1.1).symm,
      fun _ _ h m => by rw [List.map_id]; exact Fn.mem_sub.2 ⟨trivial, fun n => (Fn.mem_sub.1 m).2 fun z => n (by simp [z])⟩,
      fun _ _ h _ m => by rw [List.map_id]; exact Fn.mem_null.2 fun n => Fn.mem_null.1 m fun z => n (by simp [z])⟩
  intro x deg cl
  obtain ⟨y, e⟩ := hf.exactAt s l _ (by simpa using (i.isHom v w).deg deg) (by rw [(i.isHom v w).comm, cl, map_zero])
  refine ⟨_, ((r.isHom w v).comm y).trans ?_⟩
  rw [e]
  clear e deg cl
  induction x using Sys.Ch.ind' with
  | zero => simp
  | add x y a b => rw [map_add, map_add, a, b]
  | of s ne a m => rw [i.map_of m, r.map_of (i.sub s ne a m), (fin a).2, List.map_id, List.map_id]

def translationAction₂ {G : Type} [Group G] (ι : Γ →* G) : Γ →* Equiv.Perm G := (MulAction.toPermHom G G).comp ι

@[simp] theorem translationAction_apply {G : Type} [Group G] (ι : Γ →* G) (γ g) : translationAction₂ ι γ g = ι γ * g := rfl

theorem IsCocompactLabelling.top_mul {G : Type} [Group G] {ι : Γ →* G} {ℓ} {η : G → List I → M} (h : IsCocompactLabelling α good (translationAction₂ ι) ℓ) (hf : 𝔉.IsFam D α good f)
    (c : IsCoc 𝔉 (translationAction₂ ι) η) (g : G) : (top 𝔉 f ℓ fun y => η (y * g)) = top 𝔉 f ℓ η :=
  h.top_shift hf c (Equiv.mulRight g) fun _ _ => mul_assoc _ _ _

end ArtinAllFields.Zeta.RankOneMeasure
