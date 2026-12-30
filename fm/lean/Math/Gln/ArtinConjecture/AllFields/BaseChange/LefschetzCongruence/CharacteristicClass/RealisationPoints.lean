import Mathlib
noncomputable section
namespace ArtinAllFields.ComplexKTheory.RealisationPoints
open CategoryTheory Simplicial Opposite

abbrev D (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

section Simplex
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem map_apply [DecidableEq κ] (f : ι → κ) (t : stdSimplex ℝ ι) (j : κ) :
    stdSimplex.map f t j = ∑ i, if f i = j then t i else 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

theorem map_apply_inj {f : ι → κ} (hf : Function.Injective f) (t : stdSimplex ℝ ι) (i : ι) : stdSimplex.map f t (f i) = t i := by
  classical
  rw [map_apply]; simp [hf.eq_iff]

theorem map_ne_zero (f : ι → κ) (t : stdSimplex ℝ ι) (j : κ) : stdSimplex.map f t j ≠ 0 ↔ ∃ i, f i = j ∧ t i ≠ 0 := by
  classical
  rw [map_apply, Ne, Finset.sum_eq_zero_iff_of_nonneg fun i _ => by split_ifs <;> simp]
  simp

theorem exists_map {f : ι → κ} (hf : Function.Injective f) (t : stdSimplex ℝ κ) (h : ∀ j, t j ≠ 0 → j ∈ Set.range f) :
    ∃ s, stdSimplex.map f s = t := by
  refine ⟨⟨fun i => t (f i), fun i => t.2.1 _, ?_⟩, ?_⟩
  · rw [← stdSimplex.sum_eq_one t]
    exact Fintype.sum_of_injective f hf _ _ (fun j hj => by_contra fun h0 => hj (h j h0)) fun _ => rfl
  · ext j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj; exact map_apply_inj hf _ _
    · rw [not_not.1 (mt (h j) hj)]
      by_contra h0
      obtain ⟨i, hi, -⟩ := (map_ne_zero _ _ _).1 h0
      exact hj ⟨i, hi⟩

theorem exists_enum [LinearOrder ι] (S : Set ι) (hS : S.Nonempty) :
    ∃ (n : ℕ) (e : Fin (n + 1) →o ι), StrictMono e ∧ Set.range e = S := by
  lift S to Finset ι using S.toFinite
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 hS)
  exact ⟨n, (S.orderEmbOfFin hn).toOrderHom, (S.orderEmbOfFin hn).strictMono, S.range_orderEmbOfFin hn⟩

theorem exists_interior [LinearOrder ι] (t : stdSimplex ℝ ι) :
    ∃ (n : ℕ) (e : Fin (n + 1) →o ι) (s : D n), StrictMono e ∧ (∀ i, 0 < s i) ∧ stdSimplex.map e s = t := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((stdSimplex.sum_eq_one t).trans_ne one_ne_zero)
  obtain ⟨n, e, he, hr⟩ := exists_enum {i | t i ≠ 0} ⟨i, hi⟩
  obtain ⟨s, rfl⟩ := exists_map he.injective t fun j hj => hr.ge hj
  refine ⟨n, e, s, he, fun i => (stdSimplex.zero_le s i).lt_of_ne' ?_, rfl⟩
  rw [← map_apply_inj he.injective]; exact hr.le ⟨i, rfl⟩

theorem sum_prod_map (f : ι → κ) (t : stdSimplex ℝ ι) {k : ℕ} (F : (Fin k → κ) → ℝ) :
    ∑ b : Fin k → κ, (∏ i, stdSimplex.map f t (b i)) * F b = ∑ a : Fin k → ι, (∏ i, t (a i)) * F (f ∘ a) := by
  classical
  simp only [map_apply, Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single (f ∘ a)]
  · simp
  · intro b hb
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hb.symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by exact if_neg hi), zero_mul]

end Simplex

variable {X Y : SSet.{0}} {k m n : ℕ} {T : Type} [TopologicalSpace T]

def res (f : Fin (m + 1) →o Fin (n + 1)) (x : X _⦋n⦌) : X _⦋m⦌ := X.map (SimplexCategory.mkHom f).op x

theorem res_id (x : X _⦋n⦌) : res .id x = x := X.map_id_apply _ x

theorem res_res (g : Fin (k + 1) →o Fin (m + 1)) (f : Fin (m + 1) →o Fin (n + 1)) (x : X _⦋n⦌) :
    res g (res f x) = res (f.comp g) x := (X.map_comp_apply _ _ x).symm

def toStd (n : ℕ) : D n ≃ₜ Convexity.StdSimplex ℝ (Fin (n + 1)) where
  toFun t := ⟨Finsupp.equivFunOnFinite.symm t.1, t.2.1, by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; exact t.2.2⟩
  invFun s := ⟨s.weights, s.nonneg, by rw [← s.total, Finsupp.sum_fintype _ _ (fun _ => rfl)]⟩
  left_inv _ := rfl
  right_inv s := by ext; rfl
  continuous_toFun := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.2 continuous_subtype_val
  continuous_invFun := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous.subtype_mk _

theorem toStd_map (f : Fin (m + 1) → Fin (n + 1)) (t : D m) : toStd n (stdSimplex.map f t) = (toStd m t).map f := by
  ext i
  exact congrFun (show ⇑(Finsupp.equivFunOnFinite.symm (FunOnFinite.linearMap ℝ ℝ f t.1)) = ⇑(Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm t.1)) from rfl) i

def pt (x : X _⦋n⦌) (t : D n) : SSet.toTop.obj X := SSet.toTop.map (SSet.yonedaEquiv.symm x) (⦋n⦌.toTopHomeo.symm (toStd n t))

theorem pt_eq (x : X _⦋n⦌) (t : D n) : pt x t = TopCat.Hom.hom ((sSetTopAdj.unit.app X).app _ x).down (ULift.up (toStd n t)) := by
  rw [sSetTopAdj_unit_app_app_down]; rfl

theorem continuous_pt (x : X _⦋n⦌) : Continuous (pt x) :=
  (SSet.toTop.map _).hom.continuous.comp (⦋n⦌.toTopHomeo.symm.continuous.comp (toStd n).continuous)

theorem pt_res (f : Fin (m + 1) →o Fin (n + 1)) (x : X _⦋n⦌) (t : D m) : pt (res f x) t = pt x (stdSimplex.map f t) := by
  rw [pt_eq, pt_eq, toStd_map]
  exact congrArg (fun u => TopCat.Hom.hom u.down (ULift.up (toStd m t)))
    (NatTrans.naturality_apply (sSetTopAdj.unit.app X) (SimplexCategory.mkHom f).op x)

theorem map_pt (f : X ⟶ Y) (x : X _⦋n⦌) (t : D n) : SSet.toTop.map f (pt x t) = pt (f.app _ x) t := by
  rw [pt_eq, pt_eq]
  exact congrArg (fun u => TopCat.Hom.hom (u.app _ x).down (ULift.up (toStd n t))) (sSetTopAdj.unit.naturality f).symm

theorem exists_desc (F : ∀ n, X _⦋n⦌ → D n → T) (hc : ∀ n x, Continuous (F n x))
    (h : ∀ m n f x t, F m (res f x) t = F n x (stdSimplex.map f t)) : ∃ g : C(SSet.toTop.obj X, T), ∀ n x t, g (pt x t) = F n x t := by
  let φ : X ⟶ TopCat.toSSet.obj (.of T) :=
    { app n := ↾fun x => ((TopCat.of T).toSSetObjEquiv n).symm ⟨F n.unop.len x ∘ (toStd _).symm, (hc _ _).comp (toStd _).symm.continuous⟩
      naturality n m f := by
        ext x
        apply ((TopCat.of T).toSSetObjEquiv m).injective
        ext t
        obtain ⟨t, rfl⟩ := (toStd _).surjective t
        exact (h _ _ f.unop.toOrderHom x t).trans (congrArg (F _ x) ((toStd _).toEquiv.eq_symm_apply.2 (toStd_map _ t))) }
  obtain ⟨g, hg⟩ := (sSetTopAdj.homEquiv _ _).surjective φ
  rw [Adjunction.homEquiv_unit] at hg
  refine ⟨g.hom, fun n x t => ?_⟩
  rw [pt_eq]
  exact congrArg (fun u => TopCat.Hom.hom (u.app _ x).down (ULift.up (toStd n t))) hg

theorem hom_ext (f g : C(SSet.toTop.obj X, T)) (h : ∀ n (x : X _⦋n⦌) t, f (pt x t) = g (pt x t)) : ⇑f = g := by
  have : (TopCat.ofHom f : SSet.toTop.obj X ⟶ _) = TopCat.ofHom g := by
    apply (sSetTopAdj.homEquiv X _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    ext n x
    apply ((TopCat.of T).toSSetObjEquiv n).injective
    ext t
    obtain ⟨t, rfl⟩ := (toStd _).surjective t
    exact (congrArg f (pt_eq (n := n.unop.len) x t)).symm.trans ((h _ _ _).trans (congrArg g (pt_eq _ t)))
  exact congrArg (fun u : SSet.toTop.obj X ⟶ TopCat.of T => ⇑u.hom) this

theorem exists_pt (q : SSet.toTop.obj X) : ∃ (n : ℕ) (x : X _⦋n⦌) (t : D n), pt x t = q := by
  letI : TopologicalSpace Prop := ⊤
  exact of_eq_true (congrFun (hom_ext (T := Prop) ⟨fun q => ∃ (n : ℕ) (x : X _⦋n⦌) (t : D n), pt x t = q, continuous_top⟩
    ⟨fun _ => True, continuous_top⟩ fun n x t => eq_true ⟨n, x, t, rfl⟩) q)

theorem continuous_of_pt {f : SSet.toTop.obj X → T} (h : ∀ n (x : X _⦋n⦌), Continuous fun t => f (pt x t)) : Continuous f := by
  obtain ⟨g, hg⟩ := exists_desc _ h fun m n e x t => by rw [pt_res]
  refine g.continuous.congr fun q => ?_
  obtain ⟨n, x, t, rfl⟩ := exists_pt q
  exact hg ..

theorem isClosed_of_pt {S : Set (SSet.toTop.obj X)} (h : ∀ n (x : X _⦋n⦌), IsClosed (pt x ⁻¹' S)) : IsClosed S :=
  ⟨isOpen_iff_continuous_mem.2 (continuous_of_pt fun n x => isOpen_iff_continuous_mem.1 (h n x).1)⟩

theorem exists_normal_pt (x : X _⦋n⦌) (t : D n) : ∃ m ≤ n, ∃ (f : Fin (m + 1) →o Fin (n + 1)) (s : D m),
    res f x ∈ X.nonDegenerate m ∧ (∀ i, 0 < s i) ∧ pt (res f x) s = pt x t := by
  obtain ⟨k, e, s, he, hs, rfl⟩ := exists_interior t
  obtain ⟨m, g, hg, y, hy⟩ := X.exists_nonDegenerate (res e x)
  have := isSplitEpi_of_epi g
  have h1 : res (m := m) (e.comp (section_ g).toOrderHom) x = y := by
    refine (res_res _ _ _).symm.trans ?_
    show X.map (section_ g).op _ = _
    rw [hy, ← X.map_comp_apply, ← op_comp]; simp
  refine ⟨m, (SimplexCategory.len_le_of_epi g).trans (by simpa using Fintype.card_le_of_injective _ he.injective),
    e.comp (section_ g).toOrderHom, stdSimplex.map g.toOrderHom s, h1 ▸ y.2, fun j => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := SimplexCategory.epi_iff_surjective.1 hg j
    exact (stdSimplex.zero_le _ j).lt_of_ne' ((map_ne_zero _ _ _).2 ⟨i, hi, (hs i).ne'⟩)
  · rw [h1, ← pt_res e, hy]; exact (pt_res _ _ _).symm

theorem exists_normal (q : SSet.toTop.obj X) :
    ∃ (n : ℕ) (x : X _⦋n⦌) (t : D n), x ∈ X.nonDegenerate n ∧ (∀ i, 0 < t i) ∧ pt x t = q := by
  obtain ⟨n, x, t, rfl⟩ := exists_pt q
  obtain ⟨m, -, f, h⟩ := exists_normal_pt x t
  exact ⟨m, _, h⟩

def sortedOrderHom (a : Fin k → Fin n) : Fin k →o Fin n := ⟨a ∘ Tuple.sort a, Tuple.monotone_sort a⟩

theorem srt_orderHom_comp (f : Fin m →o Fin n) (a : Fin k → Fin m) : sortedOrderHom (f ∘ a) = f.comp (sortedOrderHom a) :=
  OrderHom.ext _ _ (Tuple.unique_monotone (f := f ∘ a) (τ := Tuple.sort a) (Tuple.monotone_sort _) (f.comp (sortedOrderHom a)).2)

theorem srt_id_eq_id : sortedOrderHom (id : Fin n → Fin n) = .id :=
  OrderHom.ext _ _ (Tuple.unique_monotone (f := id) (τ := 1) (Tuple.monotone_sort _) monotone_id)

open Classical in
def prob (y : X _⦋k⦌) (n : ℕ) (x : X _⦋n⦌) (t : D n) : ℝ :=
  ∑ a : Fin (k + 1) → Fin (n + 1), (∏ i, t (a i)) * if res (sortedOrderHom a) x = y then 1 else 0

@[fun_prop] theorem continuous_coord {ι : Type} [Fintype ι] (i : ι) : Continuous fun t : stdSimplex ℝ ι => t i :=
  (continuous_apply i).comp continuous_subtype_val

theorem exists_prob (y : X _⦋k⦌) : ∃ g : C(SSet.toTop.obj X, ℝ), ∀ n x t, g (pt x t) = prob y n x t := by
  refine exists_desc _ (fun n x => ?_) fun m n f x t => ?_
  · exact continuous_finset_sum _ fun a _ => (continuous_finset_prod _ fun i _ => continuous_coord _).mul continuous_const
  · rw [prob, prob, sum_prod_map]
    exact Finset.sum_congr rfl fun a _ => by rw [srt_orderHom_comp, res_res]

theorem prob_self {x : X _⦋n⦌} (hx : x ∈ X.nonDegenerate n) (b : Fin (k + 1) → Fin (n + 1)) (hb : Function.Surjective b) :
    ∃ C : ℝ, C ≠ 0 ∧ ∀ t, prob (res (sortedOrderHom b) x) n x t = (∏ i, t (b i)) * C := by
  classical
  refine ⟨∑ a : Fin (k + 1) → Fin (n + 1), if res (sortedOrderHom a) x = res (sortedOrderHom b) x then 1 else 0, ?_, fun t => ?_⟩
  · exact (Finset.sum_pos' (fun _ _ => by positivity) ⟨b, by simp⟩).ne'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  swap; · simp
  have : Epi (SimplexCategory.mkHom (sortedOrderHom b)) := SimplexCategory.epi_iff_surjective.2 (hb.comp (Tuple.sort b).surjective)
  have h1 : sortedOrderHom b = sortedOrderHom a := congrArg SimplexCategory.Hom.toOrderHom
    (X.unique_nonDegenerate_map _ (SimplexCategory.mkHom (sortedOrderHom b)) ⟨x, hx⟩ h (SimplexCategory.mkHom (sortedOrderHom a)) ⟨x, hx⟩ rfl)
  have h2 (a : Fin (k + 1) → Fin (n + 1)) : ∏ i, t (sortedOrderHom a i) = ∏ i, t (a i) := Equiv.prod_comp (Tuple.sort a) fun i => t (a i)
  rw [← h2 a, ← h2 b, h1]

theorem face_of_prob {x : X _⦋n⦌} {y : X _⦋m⦌} {t : D n} {s : D m} (hx : x ∈ X.nonDegenerate n) (ht : ∀ i, 0 < t i)
    (h : prob x n x t = prob x m y s) : ∃ f : ⦋n⦌ ⟶ ⦋m⦌, Mono f ∧ X.map f.op y = x := by
  obtain ⟨C, hC, h1⟩ := prob_self hx id Function.surjective_id
  rw [srt_id_eq_id, res_id] at h1
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((h.symm.trans (h1 t)).trans_ne (mul_ne_zero (Finset.prod_pos fun i _ => ht _).ne' hC))
  have : res (sortedOrderHom a) y = x := by by_contra h; simp [h] at ha
  exact ⟨_, X.mono_of_nonDegenerate ⟨x, hx⟩ _ y this, this⟩

theorem eq_of_prob {x : X _⦋n⦌} {y : X _⦋m⦌} {t : D n} {s : D m} (hx : x ∈ X.nonDegenerate n) (ht : ∀ i, 0 < t i)
    (hy : y ∈ X.nonDegenerate m) (hs : ∀ i, 0 < s i) (H : ∀ g : C(SSet.toTop.obj X, ℝ), g (pt x t) = g (pt y s)) :
    (⟨n, x, t⟩ : Σ n, X _⦋n⦌ × D n) = ⟨m, y, s⟩ := by
  have h {k} (z : X _⦋k⦌) : prob z n x t = prob z m y s := by
    obtain ⟨g, hg⟩ := exists_prob z
    rw [← hg, H, hg]
  obtain ⟨f, hf, h1⟩ := face_of_prob hx ht (h x)
  obtain ⟨g, hg, -⟩ := face_of_prob hy hs (h y).symm
  obtain rfl : n = m := (SimplexCategory.len_le_of_mono f).antisymm (SimplexCategory.len_le_of_mono g)
  obtain rfl : y = x := by simpa [SimplexCategory.eq_id_of_mono f] using h1
  have h2 {k} (b : Fin (k + 1) → Fin (n + 1)) (hb : Function.Surjective b) : ∏ i, t (b i) = ∏ i, s (b i) := by
    obtain ⟨C, hC, h1⟩ := prob_self hx b hb
    exact mul_right_cancel₀ hC (by rw [← h1, h, h1])
  suffices t = s by rw [this]
  ext i
  have h3 := h2 (k := n + 1) (Fin.cons i id) fun j => ⟨j.succ, by simp⟩
  simp only [Fin.prod_univ_succ (n := n + 1), Fin.cons_zero, Fin.cons_succ, h2 id Function.surjective_id] at h3
  exact mul_right_cancel₀ (Finset.prod_pos fun i _ => hs _).ne' h3

theorem normal_unique {x : X _⦋n⦌} {y : X _⦋m⦌} {t : D n} {s : D m} (hx : x ∈ X.nonDegenerate n) (ht : ∀ i, 0 < t i)
    (hy : y ∈ X.nonDegenerate m) (hs : ∀ i, 0 < s i) (H : pt x t = pt y s) : (⟨n, x, t⟩ : Σ n, X _⦋n⦌ × D n) = ⟨m, y, s⟩ :=
  eq_of_prob hx ht hy hs fun g => congrArg g H

instance t2 (X : SSet.{0}) : T2Space (SSet.toTop.obj X) := by
  refine .of_injective_continuous (f := fun q (g : C(SSet.toTop.obj X, ℝ)) => g q) (fun q r h => ?_) (continuous_pi fun g => g.2)
  obtain ⟨n, x, t, hx, ht, rfl⟩ := exists_normal q
  obtain ⟨m, y, s, hy, hs, rfl⟩ := exists_normal r
  cases eq_of_prob hx ht hy hs (congrFun h)
  rfl

theorem injective (f : X ⟶ Y) [Mono f] : Function.Injective (SSet.toTop.map f) := by
  intro q r h
  obtain ⟨n, x, t, hx, ht, rfl⟩ := exists_normal q
  obtain ⟨m, y, s, hy, hs, rfl⟩ := exists_normal r
  rw [map_pt, map_pt] at h
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj (normal_unique ((SSet.nonDegenerate_iff_of_mono f x).2 hx) ht
    ((SSet.nonDegenerate_iff_of_mono f y).2 hy) hs h)
  obtain ⟨h2, rfl⟩ := Prod.mk.inj (eq_of_heq h1)
  rw [injective_of_mono (f.app _) h2]

theorem compact (X : SSet.{0}) [X.Finite] : CompactSpace (SSet.toTop.obj X) := by
  refine ⟨(isCompact_iUnion fun x : X.N => isCompact_range (continuous_pt x.simplex)).of_isClosed_subset isClosed_univ fun q _ => ?_⟩
  obtain ⟨n, x, t, hx, -, h⟩ := exists_normal q
  exact Set.mem_iUnion.2 ⟨SSet.N.mk x hx, t, h⟩

theorem exists_finite {C : Set (SSet.toTop.obj X)} (hC : IsCompact C) :
    ∃ F : Set (Σ n, X _⦋n⦌), F.Finite ∧ ∀ q ∈ C, ∃ x ∈ F, ∃ t, pt x.2 t = q := by
  choose d x t hx ht h using exists_normal (X := X)
  let c (q) : Σ n, X _⦋n⦌ := ⟨d q, x q⟩
  refine ⟨c '' C, ?_, fun q hq => ⟨c q, ⟨q, hq, rfl⟩, t q, h q⟩⟩
  obtain ⟨S, hSC, hS⟩ := Set.exists_subset_bijOn C c
  have hcl (U) (hU : U ⊆ S) : IsClosed U := isClosed_of_pt fun n y => by
    rw [← Set.preimage_inter_range]
    refine (Set.Finite.of_finite_image ?_ (hS.injOn.mono (Set.inter_subset_left.trans hU))).isClosed.preimage (continuous_pt y)
    have (m : ℕ) : Finite (Fin m →o Fin (n + 1)) := DFunLike.finite _
    refine (Set.finite_range fun f : Σ m : Fin (n + 1), Fin (m + 1) →o Fin (n + 1) =>
      (⟨f.1, res f.2 y⟩ : Σ n, X _⦋n⦌)).subset ?_
    rintro _ ⟨_, ⟨-, s, rfl⟩, rfl⟩
    obtain ⟨m, hm, f, r, h1, h2, h3⟩ := exists_normal_pt y s
    exact ⟨⟨⟨m, by omega⟩, f⟩, congrArg (fun u : Σ n, X _⦋n⦌ × D n => (⟨u.1, u.2.1⟩ : Σ n, X _⦋n⦌))
      (normal_unique h1 h2 (hx _) (ht _) (h3.trans (h _).symm))⟩
  rw [← hS.image_eq]
  refine ((hC.of_isClosed_subset (hcl S le_rfl) hSC).finite ⟨discreteTopology_iff_forall_isClosed.2 fun U => ?_⟩).image _
  simpa using (hcl (Subtype.val '' U) (by simp)).preimage (continuous_subtype_val (p := (· ∈ S)))

theorem exists_lift [CompactSpace T] (g : C(T, SSet.toTop.obj X)) :
    ∃ (A : X.Subcomplex) (_ : A.toSSet.Finite) (u : C(T, SSet.toTop.obj A.toSSet)), (SSet.toTop.map A.ι).hom.comp u = g := by
  obtain ⟨F, hF, h⟩ := exists_finite (isCompact_range g.continuous)
  have := hF.to_subtype
  obtain ⟨A, hA, hm⟩ : ∃ A : X.Subcomplex, A.toSSet.Finite ∧ ∀ x ∈ F, x.2 ∈ A.obj _ :=
    ⟨⨆ x : F, .ofSimplex x.1.2, (SSet.finite_iSup_iff _).2 fun _ => inferInstance, fun x hx =>
      le_iSup (fun x : F => SSet.Subcomplex.ofSimplex x.1.2) ⟨x, hx⟩ _ (SSet.Subcomplex.mem_ofSimplex_obj _)⟩
  have h1 (y) : ∃ q, SSet.toTop.map A.ι q = g y := by
    obtain ⟨x, hx, t, ht⟩ := h _ ⟨y, rfl⟩
    exact ⟨pt (X := A.toSSet) ⟨x.2, hm x hx⟩ t, (map_pt ..).trans ht⟩
  choose u hu using h1
  have := compact A.toSSet
  exact ⟨A, hA, ⟨u, ((SSet.toTop.map A.ι).hom.continuous.isClosedEmbedding (injective _)).continuous_iff.2
    (g.continuous.congr fun y => (hu y).symm)⟩, ContinuousMap.ext hu⟩

end ArtinAllFields.ComplexKTheory.RealisationPoints
