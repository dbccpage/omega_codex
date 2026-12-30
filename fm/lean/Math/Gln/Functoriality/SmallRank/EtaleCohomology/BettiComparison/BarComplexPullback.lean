import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.PushForward
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.InhomogeneousCochains
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace BarComplexPullback
set_option linter.unusedSectionVars false
open FiniteFibreCoverPushForward BarTraceCompatibility BarChainComplex
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] {Λ : Type} [CommRing Λ]

theorem good_sum {q q' : LocalHomeoOver T} {J : Type} (I : Finset J) (F : J → (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ))
    (hF : ∀ j (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)), Good Λ q f → Good Λ q' (F j ∘ f))
    (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)) (hf : Good Λ q f) : Good Λ q' (⇑(∑ j ∈ I, F j) ∘ f) := by
  have : ⇑(∑ j ∈ I, F j) ∘ f = ∑ j ∈ I, F j ∘ f := by
    funext v
    simp [Finset.sum_apply]
  rw [this]
  exact (goodSub Λ q' V).sum_mem fun j _ => hF j V f hf

theorem pHom_add {q q' : LocalHomeoOver T} (F F' : (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ))
    (hF : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)), Good Λ q f → Good Λ q' (F ∘ f))
    (hF' : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)), Good Λ q f → Good Λ q' (F' ∘ f))
    (hS : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)), Good Λ q f → Good Λ q' ((F + F') ∘ f)) :
    pHom (F + F') hS = pHom F hF + pHom F' hF' := by
  apply Sheaf.hom_ext
  ext V f
  apply Subtype.ext
  funext v
  rfl

theorem pHom_zero {q q' : LocalHomeoOver T}
    (hS : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)), Good Λ q f → Good Λ q' ((0 : (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ)) ∘ f)) :
    pHom 0 hS = 0 := by
  apply Sheaf.hom_ext
  ext V f
  apply Subtype.ext
  funext v
  rfl

theorem pHom_sum {q q' : LocalHomeoOver T} {J : Type} (I : Finset J) (F : J → (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ))
    (hF : ∀ j (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)), Good Λ q f → Good Λ q' (F j ∘ f)) :
    pHom (∑ j ∈ I, F j) (good_sum I F hF) = ∑ j ∈ I, pHom (F j) (hF j) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have hz : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)), Good Λ q f →
        Good Λ q' ((0 : (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ)) ∘ f) := fun V f _ => by
      have : ((0 : (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ)) ∘ f) = 0 := by funext v; simp
      rw [this]; exact (goodSub Λ q' V).zero_mem
    rw [Finset.sum_empty (f := fun j => pHom (F j) (hF j))]
    exact (pHom_congr _ hz Finset.sum_empty).trans (pHom_zero hz)
  | insert a I ha ih =>
    have hs : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)), Good Λ q f →
        Good Λ q' ((F a + ∑ j ∈ I, F j) ∘ f) := fun V f h => by
      rw [← Finset.sum_insert ha]; exact good_sum _ F hF V f h
    rw [Finset.sum_insert (f := fun j => pHom (F j) (hF j)) ha, ← ih]
    exact (pHom_congr _ hs (Finset.sum_insert ha)).trans (pHom_add _ _ (hF a) (good_sum I F hF) hs)

theorem add_act_sh {F F' : Sh Λ (SpecContinuousFunctions T)} (a b : F ⟶ F') (m : ℤ) (x : EtaleHypercohomology ((singleTerm₂ Λ (SpecContinuousFunctions T)).obj F) m) :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (SpecContinuousFunctions T)).map (a + b))).act x m (zero_add m) =
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (SpecContinuousFunctions T)).map a)).act x m (zero_add m) + (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (SpecContinuousFunctions T)).map b)).act x m (zero_add m) := by
  rw [DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofD_degreeZero_single_map, Preadditive.comp_add, DerivedArrowOver.ofSh_add, DerivedArrowOver.add_act _ _ _ (zero_add m)]

theorem zero_act_sh {F F' : Sh Λ (SpecContinuousFunctions T)} (m : ℤ) (x : EtaleHypercohomology ((singleTerm₂ Λ (SpecContinuousFunctions T)).obj F) m) :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (SpecContinuousFunctions T)).map (0 : F ⟶ F'))).act x m (zero_add m) = 0 := by
  have := add_act_sh (0 : F ⟶ F') 0 m x
  rw [add_zero] at this
  exact left_eq_add.1 this

theorem sum_act_sh {F F' : Sh Λ (SpecContinuousFunctions T)} {J : Type} (I : Finset J) (a : J → (F ⟶ F')) (m : ℤ)
    (x : EtaleHypercohomology ((singleTerm₂ Λ (SpecContinuousFunctions T)).obj F) m) :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (SpecContinuousFunctions T)).map (∑ j ∈ I, a j))).act x m (zero_add m) = ∑ j ∈ I, (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (SpecContinuousFunctions T)).map (a j))).act x m (zero_add m) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero_act_sh m x
  | insert b I hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, add_act_sh, ih]

variable {G D S S' : Type} [Group G] [TopologicalSpace D] [MulAction G D] [MulAction G S] [MulAction G S']
  {B : BarDat T G D S} {B' : BarDat T' G D S'} {φ : C(T', T)} {π : S' →[G] S} {n : ℕ}
  {o : ∀ (T : Type) [TopologicalSpace T] [CHaus T] (s : D → T) (hs : IsLocalHomeomorph s),
      EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, s, hs⟩ : LocalHomeoOver T)) n}

def barMapOver (c : Cov B B' φ π) (hc : BarCon B o) (hc' : BarCon B' o) : AcyclicResolutionData.MapOver Λ φ (barAcyclicResolution hc) (barAcyclicResolution hc') where
  f k := arr φ (B'.bar k) (loc_bar c k) (trB c k)
  a := arr φ B'.im (loc_im c) (trM c)
  wd k := arr_naturality (B'.d Λ k) (dP c k) (dP_iota c k) (trB c (k + 1)) (trB c k) (B.d Λ k) (tr_d c k)
  wε := arr_naturality (B'.ε Λ) (eP c) (imagePushForward_iota c) (trB c 0) (trM c) (B.ε Λ) (tr_ε c)
end BarComplexPullback
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace PullbackOnChains
set_option linter.unusedSectionVars false
open FiniteFibreCoverPushForward BarTraceCompatibility BarComplexPullback BarChainComplex
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] {Λ : Type} [CommRing Λ]
  {G D S S' : Type} [Group G] [TopologicalSpace D] [MulAction G D] [MulAction G S] [MulAction G S']
  {B : BarDat T G D S} {B' : BarDat T' G D S'} {φ : C(T', T)} {π : S' →[G] S} {n : ℕ}
  {o : ∀ (T : Type) [TopologicalSpace T] [CHaus T] (s : D → T) (hs : IsLocalHomeomorph s),
      EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, s, hs⟩ : LocalHomeoOver T)) n}

theorem pull_single (hfin : ∀ s, (π ⁻¹' {s}).Finite) (k : ℕ) (g : Fin k → G) (s : S) :
    (groupHomology.chainsMap (A := Rep.ofMulAction Λ G S) (B := Rep.ofMulAction Λ G S') (MonoidHom.id G)
      (pullRep Λ π hfin)).f k (Finsupp.single g (MonoidAlgebra.single s (1 : Λ))) =
    ∑ a : ↥(hfin s).toFinset, Finsupp.single g (MonoidAlgebra.single a.1 (1 : Λ)) := by
  rw [groupHomology.chainsMap_f_single]
  erw [pullRep_single]
  rw [one_smul, Finset.sum_coe_sort (hfin s).toFinset fun a => Finsupp.single g (MonoidAlgebra.single a (1 : Λ))]
  exact map_sum (Finsupp.singleAddHom g) (fun t => MonoidAlgebra.single t (1 : Λ)) _

theorem lin_ext {k : ℕ} {V V' M : Type*} [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V']
    [AddCommGroup M] [Module Λ M]
    (X : V ≃ₗ[Λ] ((Fin k → G) →₀ (Rep.ofMulAction Λ G S))) (Y : V' →ₗ[Λ] M) (A : V →ₗ[Λ] V')
    (C : ((Fin k → G) →₀ (Rep.ofMulAction Λ G S)) →ₗ[Λ] M) (b : (Fin k → G) × S → V)
    (hb : ∀ i, X (b i) = Finsupp.single i.1 (MonoidAlgebra.single i.2 1))
    (h : ∀ i, Y (A (b i)) = C (Finsupp.single i.1 (MonoidAlgebra.single i.2 1))) (v : V) :
    Y (A v) = C (X v) := by
  have key : Y ∘ₗ A ∘ₗ X.symm.toLinearMap = C := by
    refine Finsupp.lhom_ext' fun g => MonoidAlgebra.lhom_ext' fun s => LinearMap.ext_ring ?_
    show Y (A (X.symm (Finsupp.single g (MonoidAlgebra.single s 1)))) = C (Finsupp.single g (MonoidAlgebra.single s 1))
    have e : X.symm (Finsupp.single g (MonoidAlgebra.single s 1)) = b (g, s) := X.symm_apply_eq.2 (by exact (hb (g, s)).symm)
    rw [e]
    exact h (g, s)
  rw [← key]
  simp

theorem chainsMap_compat_of_generators {k : ℕ} {A' : Rep Λ G} (X : InhomogeneousChainModel.Cx (Rep.ofMulAction Λ G S)) (Y : InhomogeneousChainModel.Cx A')
    (φ : Rep.ofMulAction Λ G S ⟶ A') (F : X.V k →ₗ[Λ] Y.V k) (b : (Fin k → G) × S → X.V k)
    (hb : ∀ i, X.ψ k (b i) = Finsupp.single i.1 (MonoidAlgebra.single i.2 1))
    (h : ∀ i, Y.ψ k (F (b i)) = (groupHomology.chainsMap (MonoidHom.id G) φ).f k
      (Finsupp.single i.1 (MonoidAlgebra.single i.2 1))) (v : X.V k) :
    Y.ψ k (F v) = (groupHomology.chainsMap (MonoidHom.id G) φ).f k (X.ψ k v) :=
  lin_ext (X.ψ k) (Y.ψ k).toLinearMap F ((groupHomology.chainsMap (MonoidHom.id G) φ).f k).hom b hb h v

theorem o_transport (Q : LocalHomeoOver T) {r₁ r₂ : D → T} (hr : r₁ = r₂) (h₁ : IsLocalHomeomorph r₁)
    (h₂ : IsLocalHomeomorph r₂) (cc : D → Q.E) (hc : Continuous cc) (hq₁ : ∀ x, Q.q (cc x) = r₁ x)
    (hq₂ : ∀ x, Q.q (cc x) = r₂ x) :
    (pushforwardArrow₂ (q := Q) (q' := (⟨D, r₁, h₁⟩ : LocalHomeoOver T)) cc hc hq₁).act (o T r₁ h₁) n (zero_add _) =
      (pushforwardArrow₂ (q := Q) (q' := (⟨D, r₂, h₂⟩ : LocalHomeoOver T)) cc hc hq₂).act (o T r₂ h₂) n (zero_add _) := by
  subst hr; rfl

theorem lc_sum {E E' X J : Type} [Fintype J] (w : E → E' →₀ Λ) (c₀ : X → E) (c₁ : J → X → E')
    (h : ∀ x, w (c₀ x) = ∑ j, Finsupp.single (c₁ j x) 1) :
    Finsupp.linearCombination Λ w ∘ₗ Finsupp.lmapDomain Λ Λ c₀ = ∑ j, Finsupp.lmapDomain Λ Λ (c₁ j) := by
  refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
  simp [h]

theorem sh_q (c : Cov B B' φ π) (k : ℕ) (i : (Fin k → G) × S) (a : ↥(c.fin i.2).toFinset) (x : D) :
    ((B'.bar k).push φ (loc_bar c k)).q ⟨(i.1, a.1), x⟩ = (B.sheet i.2).q x := by
  have ha : π a.1 = i.2 := (c.fin _).mem_toFinset.1 a.2
  show φ (B'.u x a.1) = B.u x i.2
  rw [c.comm, ha]

theorem inc_tr (c : Cov B B' φ π) (k : ℕ) (i : (Fin k → G) × S) :
    freeSheafPushforward (Λ := Λ) (q := B.bar k) (q' := B.sheet i.2) (fun x : D => (⟨i, x⟩ : Σ _ : (Fin k → G) × S, D))
      (continuous_sigmaMk (σ := fun _ : (Fin k → G) × S => D)) (fun _ => rfl) ≫ trB c k =
    ∑ a : ↥(c.fin i.2).toFinset, freeSheafPushforward (q := (B'.bar k).push φ (loc_bar c k)) (q' := B.sheet i.2)
      (fun x : D => (⟨(i.1, a.1), x⟩ : Σ _ : (Fin k → G) × S', D))
      (continuous_sigmaMk (σ := fun _ : (Fin k → G) × S' => D)) (sh_q c k i a) := by
  refine Eq.trans ?_ (pHom_sum _ _ _)
  refine (pHom_comp _ _ _ _).trans (pHom_congr _ _ ?_)
  refine lc_sum _ _ (fun (a : ↥(c.fin i.2).toFinset) (x : D) => (⟨(i.1, a.1), x⟩ : Σ _ : (Fin k → G) × S', D)) ?_
  intro x
  exact (Finset.sum_coe_sort _ fun a => Finsupp.single (⟨(i.1, a), x⟩ : Σ _ : (Fin k → G) × S', D) (1 : Λ)).symm

theorem iota_sheet (ho : ∀ (s : D → T') (hs : IsLocalHomeomorph s) (h : IsLocalHomeomorph (φ ∘ s)),
      (iotaArrow φ (⟨D, s, hs⟩ : LocalHomeoOver T') h).act (o T (φ ∘ s) h) n (zero_add _) = o T' s hs)
    (c : Cov B B' φ π) (k : ℕ) (i : (Fin k → G) × S) (a : ↥(c.fin i.2).toFinset) :
    (iotaArrow φ (B'.bar k) (loc_bar c k)).act ((pushforwardArrow₂ (q := (B'.bar k).push φ (loc_bar c k)) (q' := B.sheet i.2)
      (fun x : D => (⟨(i.1, a.1), x⟩ : Σ _ : (Fin k → G) × S', D))
      (continuous_sigmaMk (σ := fun _ : (Fin k → G) × S' => D)) (sh_q c k i a)).act
        (o T (fun x => B.u x i.2) (B.loc i.2)) n (zero_add _)) n (zero_add _) = zb B' o k (i.1, a.1) := by
  have hr : (fun x => B.u x i.2) = φ ∘ (B'.sheet a.1).q := funext fun x => (sh_q c k i a x).symm
  have e1 := o_transport (o := o) ((B'.bar k).push φ (loc_bar c k)) hr (B.loc i.2) (loc_sheet c a.1)
    (fun x : D => (⟨(i.1, a.1), x⟩ : Σ _ : (Fin k → G) × S', D))
    (continuous_sigmaMk (σ := fun _ : (Fin k → G) × S' => D)) (sh_q c k i a) (fun _ => rfl)
  refine (congrArg (fun z => (iotaArrow φ (B'.bar k) (loc_bar c k)).act z n (zero_add _)) e1).trans ?_
  have e2 := iota_push_act (Λ := Λ) φ (q := B'.bar k) (q' := B'.sheet a.1)
    (fun x : D => (⟨(i.1, a.1), x⟩ : Σ _ : (Fin k → G) × S', D))
    (continuous_sigmaMk (σ := fun _ : (Fin k → G) × S' => D)) (fun _ => rfl) (loc_bar c k) (loc_sheet c a.1) n
    (o T (φ ∘ (B'.sheet a.1).q) (loc_sheet c a.1))
  refine e2.trans ?_
  exact congrArg (fun z => (pushforwardArrow₂ (q := B'.bar k) (q' := B'.sheet a.1)
    (fun x : D => (⟨(i.1, a.1), x⟩ : Σ _ : (Fin k → G) × S', D))
    (continuous_sigmaMk (σ := fun _ : (Fin k → G) × S' => D)) (fun _ => rfl)).act z n (zero_add _))
    (ho (fun x => B'.u x a.1) (B'.loc a.1) (loc_sheet c a.1))

theorem barPullback_act_zb_eq_sum (ho : ∀ (s : D → T') (hs : IsLocalHomeomorph s) (h : IsLocalHomeomorph (φ ∘ s)),
      (iotaArrow φ (⟨D, s, hs⟩ : LocalHomeoOver T') h).act (o T (φ ∘ s) h) n (zero_add _) = o T' s hs)
    (c : Cov B B' φ π) (k : ℕ) (i : (Fin k → G) × S) :
    (arr φ (B'.bar k) (loc_bar c k) (trB c k)).act (zb B o k i) n (zero_add _) =
      ∑ a : ↥(c.fin i.2).toFinset, zb B' o k (i.1, a.1) := by
  have h1 : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (SpecContinuousFunctions T)).map (trB c k))).act (zb B o k i) n (zero_add _) =
      ∑ a : ↥(c.fin i.2).toFinset, (pushforwardArrow₂ (q := (B'.bar k).push φ (loc_bar c k)) (q' := B.sheet i.2)
      (fun x : D => (⟨(i.1, a.1), x⟩ : Σ _ : (Fin k → G) × S', D))
      (continuous_sigmaMk (σ := fun _ : (Fin k → G) × S' => D)) (sh_q c k i a)).act
        (o T (fun x => B.u x i.2) (B.loc i.2)) n (zero_add _) := by
    let inc := freeSheafPushforward (Λ := Λ) (q := B.bar k) (q' := B.sheet i.2) (fun x : D => (⟨i, x⟩ : Σ _ : (Fin k → G) × S, D))
      (continuous_sigmaMk (σ := fun _ : (Fin k → G) × S => D)) (fun _ => rfl)
    have e0 := DerivedArrowOver.act_act (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (SpecContinuousFunctions T)).map (trB c k))) (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (SpecContinuousFunctions T)).map inc))
      (o T (fun x => B.u x i.2) (B.loc i.2)) (Category.id_comp _) (zero_add _) (zero_add _) (zero_add 0)
    have e1 : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (SpecContinuousFunctions T)).map (trB c k))).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (SpecContinuousFunctions T)).map inc)) (𝟙 _) 0 =
        DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (SpecContinuousFunctions T)).map (inc ≫ trB c k)) := by
      rw [DerivedArrowOver.ofD₀_comp, ← Functor.map_comp]
    refine e0.trans ((congrArg (fun z => z.act (o T (fun x => B.u x i.2) (B.loc i.2)) n (zero_add _)) e1).trans ?_)
    exact (congrArg (fun a => (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (SpecContinuousFunctions T)).map a)).act (o T (fun x => B.u x i.2) (B.loc i.2)) n
      (zero_add _)) (inc_tr c k i)).trans (sum_act_sh _ _ _ _)
  have e2 := DerivedArrowOver.act_act (iotaArrow φ (B'.bar k) (loc_bar c k)) (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (SpecContinuousFunctions T)).map (trB c k)))
    (zb B o k i) (Category.comp_id _) (zero_add _) (zero_add _) (zero_add 0)
  refine e2.symm.trans ?_
  refine (congrArg (fun z => (iotaArrow φ (B'.bar k) (loc_bar c k)).act z n (zero_add _)) h1).trans ?_
  refine (map_sum (DerivedArrowOver.actLinearMap (iotaArrow φ (B'.bar k) (loc_bar c k)) n n (zero_add _)) _ _).trans ?_
  exact Finset.sum_congr rfl fun a _ => iota_sheet ho c k i a

theorem chain (ho : ∀ (s : D → T') (hs : IsLocalHomeomorph s) (h : IsLocalHomeomorph (φ ∘ s)),
      (iotaArrow φ (⟨D, s, hs⟩ : LocalHomeoOver T') h).act (o T (φ ∘ s) h) n (zero_add _) = o T' s hs)
    (c : Cov B B' φ π) (hc : BarCon B o) (hc' : BarCon B' o) (k : ℕ) (v : (barChains hc).V k) :
    (barChains hc').ψ k ((arr φ (B'.bar k) (loc_bar c k) (trB c k)).act v n (zero_add _)) =
      (groupHomology.chainsMap (MonoidHom.id G) (pullRep Λ π c.fin)).f k ((barChains hc).ψ k v) := by
  refine chainsMap_compat_of_generators (barChains hc) (barChains hc') (pullRep Λ π c.fin)
    (DerivedArrowOver.actLinearMap (arr φ (B'.bar k) (loc_bar c k) (trB c k)) n n (zero_add _)) (zb B o k) (barChains_basis hc k)
    (fun i => ?_) v
  refine (congrArg ((barChains hc').ψ k) (barPullback_act_zb_eq_sum ho c k i)).trans ?_
  refine (map_sum ((barChains hc').ψ k) _ _).trans ?_
  refine (Finset.sum_congr rfl fun a _ => barChains_basis hc' k (i.1, a.1)).trans ?_
  exact (pull_single c.fin k i.1 i.2).symm
end PullbackOnChains
end UniformisedCohomology
end
end
