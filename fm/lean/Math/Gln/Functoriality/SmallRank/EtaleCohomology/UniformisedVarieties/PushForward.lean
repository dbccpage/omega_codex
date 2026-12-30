import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.IntervalFibresAcyclic
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Sheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] {Λ : Type} [CommRing Λ]
abbrev pushforwardArrow₂ {q q' : LocalHomeoOver T} (c : q'.E → q.E) (hc : Continuous c) (hq : ∀ x, q.q (c x) = q'.q x) :
    DerivedArrowOver (𝟙 (SpecContinuousFunctions T)) 0 (LocalHomeoSheafComplex Λ q) (LocalHomeoSheafComplex Λ q') :=
  DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (freeSheafPushforward c hc hq))
namespace LocalHomeoPushforward
theorem freeSheafPushforward_trans {q₀ q₁ q₂ : LocalHomeoOver T} (c : q₂.E → q₁.E) (hc : Continuous c) (hq : ∀ x, q₁.q (c x) = q₂.q x)
    (c' : q₁.E → q₀.E) (hc' : Continuous c') (hq' : ∀ x, q₀.q (c' x) = q₁.q x) :
    freeSheafPushforward (Λ := Λ) c hc hq ≫ freeSheafPushforward c' hc' hq' = freeSheafPushforward (c' ∘ c) (hc'.comp hc) (fun x => (hq' (c x)).trans (hq x)) := by
  apply Sheaf.hom_ext
  ext V f
  apply Subtype.ext
  funext v
  show Finsupp.lmapDomain Λ Λ c' (Finsupp.lmapDomain Λ Λ c (f.1 v)) = Finsupp.lmapDomain Λ Λ (c' ∘ c) (f.1 v)
  exact (Finsupp.mapDomain_comp (f := c) (g := c')).symm
theorem freeSheafPushforward_refl (q : LocalHomeoOver T) : freeSheafPushforward (Λ := Λ) (q := q) (q' := q) id continuous_id (fun _ => rfl) = 𝟙 _ := by
  apply Sheaf.hom_ext
  ext V f
  apply Subtype.ext
  funext v
  show Finsupp.lmapDomain Λ Λ id (f.1 v) = f.1 v
  simp
open scoped Classical in
theorem filter_mapDomain {E E' S : Type} (c : E' → E) (a : E → S) (a' : E' → S) (h : ∀ x, a (c x) = a' x) (t : S)
    (y : E' →₀ Λ) : Finsupp.mapDomain c (y.filter fun e => a' e = t) = (Finsupp.mapDomain c y).filter fun e => a e = t := by
  induction y using Finsupp.induction_linear with
  | zero => simp only [Finsupp.filter_zero, Finsupp.mapDomain_zero]
  | add y z hy hz => rw [Finsupp.filter_add, Finsupp.mapDomain_add, Finsupp.mapDomain_add, hy, hz, Finsupp.filter_add]
  | single e r =>
    by_cases he : a' e = t
    · rw [Finsupp.filter_single_of_pos (fun x => a' x = t) he, Finsupp.mapDomain_single,
        Finsupp.filter_single_of_pos (fun x => a x = t) (show a (c e) = t by rw [h]; exact he)]
    · rw [Finsupp.filter_single_of_neg (fun x => a' x = t) he, Finsupp.mapDomain_zero, Finsupp.mapDomain_single,
        Finsupp.filter_single_of_neg (fun x => a x = t) (show ¬a (c e) = t by rw [h]; exact he)]
open scoped Classical in
theorem iota_push_sh (φ : C(T', T)) {q q' : LocalHomeoOver T'} (c : q'.E → q.E) (hc : Continuous c) (hq : ∀ x, q.q (c x) = q'.q x)
    (h : IsLocalHomeomorph (φ ∘ q.q)) (h' : IsLocalHomeomorph (φ ∘ q'.q)) :
    iota (Λ := Λ) φ q' h' ≫ (push Λ (spc φ)).map (freeSheafPushforward c hc hq) =
      freeSheafPushforward (q := q.push φ h) (q' := q'.push φ h') c hc (fun x => congrArg φ (hq x)) ≫ iota φ q h := by
  apply Sheaf.hom_ext
  ext V f
  apply Subtype.ext
  funext w
  show Finsupp.lmapDomain Λ Λ c ((f.1 (CPt.over φ (etaleBaseChangeFst (spc φ) V.unop) (etaleBaseChange_isPullback (spc φ) V.unop).w w)).filter
      fun e => q'.q e = w.tp) = (Finsupp.lmapDomain Λ Λ c (f.1 (CPt.over φ (etaleBaseChangeFst (spc φ) V.unop)
        (etaleBaseChange_isPullback (spc φ) V.unop).w w))).filter fun e => q.q e = w.tp
  exact filter_mapDomain c q.q q'.q hq w.tp _
end LocalHomeoPushforward
theorem pushforwardArrow_act_comp {q₀ q₁ q₂ : LocalHomeoOver T} (c : q₂.E → q₁.E) (hc : Continuous c) (hq : ∀ x, q₁.q (c x) = q₂.q x)
    (c' : q₁.E → q₀.E) (hc' : Continuous c') (hq' : ∀ x, q₀.q (c' x) = q₁.q x) (m : ℤ) (x : EtaleHypercohomology (LocalHomeoSheafComplex Λ q₂) m) :
    (pushforwardArrow₂ c' hc' hq').act ((pushforwardArrow₂ c hc hq).act x m) m =
      (pushforwardArrow₂ (c' ∘ c) (hc'.comp hc) (fun x => (hq' (c x)).trans (hq x))).act x m := by
  rw [DerivedArrowOver.act_act _ _ x (Category.id_comp _) (by omega) (by omega) (zero_add 0)]
  unfold pushforwardArrow₂
  rw [DerivedArrowOver.ofD₀_comp, ← Functor.map_comp, LocalHomeoPushforward.freeSheafPushforward_trans]
theorem pushforwardArrow_id_act (q : LocalHomeoOver T) (m : ℤ) (x : EtaleHypercohomology (LocalHomeoSheafComplex Λ q) m) :
    (pushforwardArrow₂ (q := q) (q' := q) id continuous_id (fun _ => rfl)).act x m = x := by
  unfold pushforwardArrow₂
  rw [DerivedArrowOver.act_id_map _ _ (by omega), LocalHomeoPushforward.freeSheafPushforward_refl, CategoryTheory.Functor.map_id]
  exact DerivedArrowOver.id_comp x
theorem iota_push_act (φ : C(T', T)) {q q' : LocalHomeoOver T'} (c : q'.E → q.E) (hc : Continuous c) (hq : ∀ x, q.q (c x) = q'.q x)
    (h : IsLocalHomeomorph (φ ∘ q.q)) (h' : IsLocalHomeomorph (φ ∘ q'.q)) (m : ℤ) (x : EtaleHypercohomology (LocalHomeoSheafComplex Λ (q'.push φ h')) m) :
    (iotaArrow φ q h).act ((pushforwardArrow₂ (q := q.push φ h) (q' := q'.push φ h') c hc (fun x => congrArg φ (hq x))).act x m) m =
      (pushforwardArrow₂ c hc hq).act ((iotaArrow φ q' h').act x m) m := by
  rw [DerivedArrowOver.act_act _ _ x (Category.comp_id _) (by omega) (by omega) (zero_add 0),
    DerivedArrowOver.act_act _ _ x (Category.id_comp _) (by omega) (by omega) (zero_add 0)]
  congr 1
  unfold iotaArrow pushforwardArrow₂
  rw [ofSh_comp_ofD_single_map, ofD_single_map_comp_ofSh]
  congr 1
  apply ((etalePullbackPushAdj Λ (spc φ)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact (LocalHomeoPushforward.iota_push_sh φ c hc hq h h').symm
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace CubeOnePointComparison
def toPlus {D Y : Type} (g : D → Y) (y : Y) : OnePoint D :=
  Function.extend g (fun x => (x : OnePoint D)) (fun _ => OnePoint.infty) y
theorem toPlus_apply {D Y : Type} {g : D → Y} (hg : Function.Injective g) (x : D) :
    toPlus g (g x) = (x : OnePoint D) := hg.extend_apply _ _ _
theorem toPlus_other {D Y : Type} {g : D → Y} {y : Y} (h : ∀ x, g x ≠ y) : toPlus g y = OnePoint.infty :=
  Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => h x hx
theorem continuous_toPlus {D Y : Type} [TopologicalSpace D] [TopologicalSpace Y] [T2Space Y] {g : D → Y}
    (hg : Topology.IsOpenEmbedding g) : Continuous (toPlus g) := by
  have hi := hg.injective
  rw [continuous_def]
  intro U hU
  by_cases hU' : (OnePoint.infty : OnePoint D) ∈ U
  · have hc := ((OnePoint.isOpen_iff_of_mem hU').1 hU).2
    have : toPlus g ⁻¹' U = (g '' ((fun x : D => (x : OnePoint D)) ⁻¹' U)ᶜ)ᶜ := by
      ext y
      by_cases hy : ∃ x, g x = y
      · obtain ⟨x, rfl⟩ := hy
        simp [toPlus_apply hi, hi.eq_iff]
      · have hy' : ∀ x, g x ≠ y := fun x hx => hy ⟨x, hx⟩
        simp only [Set.mem_preimage, toPlus_other hy', hU', Set.mem_compl_iff, Set.mem_image, true_iff]
        exact fun ⟨x, _, hx⟩ => hy' x hx
    rw [this]
    exact (hc.image hg.continuous).isClosed.isOpen_compl
  · have hV := (OnePoint.isOpen_iff_of_notMem hU').1 hU
    have : toPlus g ⁻¹' U = g '' ((fun x : D => (x : OnePoint D)) ⁻¹' U) := by
      ext y
      by_cases hy : ∃ x, g x = y
      · obtain ⟨x, rfl⟩ := hy
        simp [toPlus_apply hi, hi.eq_iff]
      · have hy' : ∀ x, g x ≠ y := fun x hx => hy ⟨x, hx⟩
        simp only [Set.mem_preimage, toPlus_other hy', hU', Set.mem_image, false_iff]
        exact fun ⟨x, _, hx⟩ => hy' x hx
    rw [this]
    exact hg.isOpenMap _ hV
def openCubeHomeomorph (n : ℕ) : (Fin n → Set.Ioo (-1 : ℝ) 1) ≃ₜ (Fin n → ℝ) :=
  Homeomorph.piCongrRight fun _ => (orderIsoIooNegOneOne ℝ).toHomeomorph.symm
theorem cube_emb (n : ℕ) : Topology.IsOpenEmbedding (openCubeLocalHomeo n).q :=
  Topology.IsOpenEmbedding.piMap fun _ => Topology.IsOpenEmbedding.inclusion Set.Ioo_subset_Icc_self
    (isOpen_Ioo.preimage continuous_subtype_val)
section
variable {n : ℕ} {D : Type} [TopologicalSpace D] [CHaus (OnePoint D)] (h : (Fin n → Set.Ioo (-1 : ℝ) 1) ≃ₜ D)
def kap : C(Cube n, OnePoint D) :=
  ⟨toPlus ((openCubeLocalHomeo n).q ∘ h.symm), continuous_toPlus ((cube_emb n).comp h.symm.isOpenEmbedding)⟩
theorem kap_q (x : (openCubeLocalHomeo n).E) : kap h ((openCubeLocalHomeo n).q x) = (h x : OnePoint D) := by
  have e : (openCubeLocalHomeo n).q x = ((openCubeLocalHomeo n).q ∘ h.symm) (h x) := by
    simp only [Function.comp_apply, h.symm_apply_apply]
  rw [e]
  exact toPlus_apply ((cube_emb n).comp h.symm.isOpenEmbedding).injective (h x)
theorem kap_loc : IsLocalHomeomorph (kap h ∘ (openCubeLocalHomeo n).q) := by
  have : kap h ∘ (openCubeLocalHomeo n).q = (fun x : D => (x : OnePoint D)) ∘ h := funext (kap_q h)
  rw [this]
  exact OnePoint.isOpenEmbedding_coe.isLocalHomeomorph.comp h.isLocalHomeomorph
abbrev cubePlus : LocalHomeoOver (OnePoint D) := (openCubeLocalHomeo n).push (kap h) (kap_loc h)
theorem pushforwardArrow_congr {T : Type} [TopologicalSpace T] [CHaus T] {Λ : Type} [CommRing Λ] {q q' : LocalHomeoOver T} {c c' : q'.E → q.E}
    (e : c = c') (hc hq hc' hq') : pushforwardArrow₂ (Λ := Λ) c hc hq = pushforwardArrow₂ c' hc' hq' := by
  subst e
  rfl
variable {Λ : Type} [CommRing Λ]
abbrev toCube : DerivedArrowOver (𝟙 (SpecContinuousFunctions (OnePoint D))) 0 (LocalHomeoSheafComplex Λ (cubePlus h)) (LocalHomeoSheafComplex Λ (onePointLocalHomeo D)) :=
  pushforwardArrow₂ (q := cubePlus h) (q' := onePointLocalHomeo D) h.symm h.symm.continuous fun x => by
    show kap h ((openCubeLocalHomeo n).q (h.symm x)) = (x : OnePoint D)
    rw [kap_q, h.apply_symm_apply]
abbrev ofCube : DerivedArrowOver (𝟙 (SpecContinuousFunctions (OnePoint D))) 0 (LocalHomeoSheafComplex Λ (onePointLocalHomeo D)) (LocalHomeoSheafComplex Λ (cubePlus h)) :=
  pushforwardArrow₂ (q := onePointLocalHomeo D) (q' := cubePlus h) h h.continuous fun x => (kap_q h x).symm
theorem ofCube_toCube (m : ℤ) (c : EtaleHypercohomology (LocalHomeoSheafComplex Λ (onePointLocalHomeo D)) m) : (ofCube h).act ((toCube h).act c m) m = c := by
  refine (pushforwardArrow_act_comp (q₀ := onePointLocalHomeo D) (q₁ := cubePlus h) (q₂ := onePointLocalHomeo D) h.symm _ _ h _ _ m c).trans ?_
  exact (congrArg (fun a => a.act c m) (pushforwardArrow_congr (funext h.apply_symm_apply) _ _ continuous_id fun _ => rfl)).trans
    (pushforwardArrow_id_act _ m c)
theorem toCube_ofCube (m : ℤ) (c : EtaleHypercohomology (LocalHomeoSheafComplex Λ (cubePlus h)) m) : (toCube h).act ((ofCube h).act c m) m = c := by
  refine (pushforwardArrow_act_comp (q₀ := cubePlus h) (q₁ := onePointLocalHomeo D) (q₂ := cubePlus h) h _ _ h.symm _ _ m c).trans ?_
  exact (congrArg (fun a => a.act c m) (pushforwardArrow_congr (funext h.symm_apply_apply) _ _ continuous_id fun _ => rfl)).trans
    (pushforwardArrow_id_act _ m c)
theorem toCube_bij (m : ℤ) : Function.Bijective ((toCube (Λ := Λ) h).actLinearMap m m) :=
  Function.bijective_iff_has_inverse.2 ⟨fun c => (ofCube h).act c m, fun c => ofCube_toCube h m c,
    fun c => toCube_ofCube h m c⟩
end
theorem free_of_bij {Λ A B : Type*} [CommRing Λ] [AddCommGroup A] [AddCommGroup B] [Module Λ A] [Module Λ B]
    (F : A →ₗ[Λ] B) (hF : Function.Bijective F) {ω : B} (hω : ∀ c, ∃! r : Λ, c = r • ω) :
    ∃ o : A, ∀ c, ∃! r : Λ, c = r • o := by
  obtain ⟨o, rfl⟩ := hF.2 ω
  refine ⟨o, fun c => ?_⟩
  obtain ⟨r, hr, hu⟩ := hω (F c)
  refine ⟨r, hF.1 (hr.trans (map_smul F r o).symm), fun s hs => hu s ?_⟩
  exact (congrArg F hs).trans (map_smul F s o)
end CubeOnePointComparison
open CubeOnePointComparison in
theorem stModel (Λ : Type) [CommRing Λ] (hCube : StCube Λ) (hIota : StIota Λ) : StModel Λ := by
  intro n D _ _ e
  have : T2Space (OnePoint D) := inferInstance
  let h : (Fin n → Set.Ioo (-1 : ℝ) 1) ≃ₜ D := (openCubeHomeomorph n).trans e.symm
  let Φ : ∀ m : ℤ, EtaleHypercohomology (LocalHomeoSheafComplex Λ (onePointLocalHomeo D)) m →ₗ[Λ] EtaleHypercohomology (LocalHomeoSheafComplex Λ (openCubeLocalHomeo n)) m := fun m =>
    (iotaArrow (kap h) (openCubeLocalHomeo n) (kap_loc h)).actLinearMap m m ∘ₗ (toCube h).actLinearMap m m
  have hΦ : ∀ m, Function.Bijective (Φ m) := fun m =>
    (hIota _ _ (kap h) (openCubeLocalHomeo n) (kap_loc h) m m (by omega)).comp (toCube_bij h m)
  obtain ⟨hv, ω, hω⟩ := hCube n
  refine ⟨fun m hm => ?_, free_of_bij (Φ n) (hΦ n) hω⟩
  have := hv m hm
  exact (hΦ m).1.subsingleton
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace LocalHomeoCodRestrict
theorem loc_codRestrict {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (hf : IsLocalHomeomorph f)
    (S : Set Y) (hS : ∀ x, f x ∈ S) : IsLocalHomeomorph (S.codRestrict f hS) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict] at hf ⊢
  intro x
  obtain ⟨U, hU, he⟩ := hf x
  refine ⟨U, hU, ?_⟩
  have : U.domRestrict (S.codRestrict f hS) = S.codRestrict (U.domRestrict f) (fun y => hS y) := rfl
  rw [this]
  refine ⟨⟨he.isInducing.codRestrict _, fun a b h => he.injective (congrArg Subtype.val h)⟩, ?_⟩
  have hr : Set.range (S.codRestrict (U.domRestrict f) (fun y => hS y)) =
      Subtype.val ⁻¹' Set.range (U.domRestrict f) := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩; exact ⟨a, Subtype.ext ha⟩
  rw [hr]
  exact he.isOpen_range.preimage continuous_subtype_val
theorem loc_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : X → Y} (hf : IsLocalHomeomorph f)
    (h : ∀ x, f x = g x) : IsLocalHomeomorph g := by
  rwa [← funext h]
end LocalHomeoCodRestrict
variable {Λ : Type} [CommRing Λ] {n : ℕ} {D : Type} [TopologicalSpace D] [CHaus (OnePoint D)]
variable (Λ) in
def orientationClass (hI : StIota Λ) (o₀ : EtaleHypercohomology (LocalHomeoSheafComplex Λ (onePointLocalHomeo D)) n) (T : Type) [TopologicalSpace T] [CHaus T] (s : D → T)
    (hs : IsLocalHomeomorph s) : EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, s, hs⟩ : LocalHomeoOver T)) n :=
  (Equiv.ofBijective _ (hI T (GraphClosureSpace s) (gamFst s) (graphClosureLocalHomeo s hs.continuous) hs n n (zero_add _))).symm
    ((iotaArrow (gamSnd s) (graphClosureLocalHomeo s hs.continuous) OnePoint.isOpenEmbedding_coe.isLocalHomeomorph).act o₀ n)
theorem orientationClass_spec (hI : StIota Λ) (o₀ : EtaleHypercohomology (LocalHomeoSheafComplex Λ (onePointLocalHomeo D)) n) (T : Type) [TopologicalSpace T] [CHaus T] (s : D → T)
    (hs : IsLocalHomeomorph s) :
    (iotaArrow (gamFst s) (graphClosureLocalHomeo s hs.continuous) hs).act (orientationClass Λ hI o₀ T s hs) n =
      (iotaArrow (gamSnd s) (graphClosureLocalHomeo s hs.continuous) OnePoint.isOpenEmbedding_coe.isLocalHomeomorph).act o₀ n :=
  (Equiv.ofBijective _ (hI T (GraphClosureSpace s) (gamFst s) (graphClosureLocalHomeo s hs.continuous) hs n n (zero_add _))).apply_symm_apply _
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
variable {Λ : Type} [CommRing Λ] {n : ℕ} {D : Type} [TopologicalSpace D] [CHaus (OnePoint D)]
section univ
variable {T Z : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace Z] [CHaus Z]
theorem orientationClass_univ (hI : StIota Λ) (o₀ : EtaleHypercohomology (LocalHomeoSheafComplex Λ (onePointLocalHomeo D)) n) (s : D → T) (hs : IsLocalHomeomorph s)
    (r : D → Z) (hr : IsLocalHomeomorph r) (α : C(Z, T)) (β : C(Z, OnePoint D)) (γ : C(Z, GraphClosureSpace s))
    (eα : α = (gamFst s).comp γ) (eβ : β = (gamSnd s).comp γ)
    (hα : ∀ x, α (r x) = s x) (hβ : ∀ x, β (r x) = (x : OnePoint D))
    (h₁ : IsLocalHomeomorph (α ∘ r)) (h₂ : IsLocalHomeomorph (β ∘ r)) :
    (iotaArrow α (⟨D, r, hr⟩ : LocalHomeoOver Z) h₁).act
      ((pushforwardArrow₂ (q := (⟨D, α ∘ r, h₁⟩ : LocalHomeoOver T)) (q' := (⟨D, s, hs⟩ : LocalHomeoOver T)) id continuous_id hα).act
        (orientationClass Λ hI o₀ T s hs) n) n =
    (iotaArrow β (⟨D, r, hr⟩ : LocalHomeoOver Z) h₂).act
      ((pushforwardArrow₂ (q := (⟨D, β ∘ r, h₂⟩ : LocalHomeoOver (OnePoint D))) (q' := onePointLocalHomeo D) id continuous_id hβ).act o₀ n) n := by
  subst eα eβ
  let R : LocalHomeoOver Z := ⟨D, r, hr⟩
  have hγ : ∀ x, γ (r x) = gamMap s x := fun x => Subtype.ext (Prod.ext (hα x) (hβ x))
  have hG : IsLocalHomeomorph (γ ∘ R.q) :=
    LocalHomeoCodRestrict.loc_congr (graphClosureLocalHomeo s hs.continuous).loc (fun x => (hγ x).symm)
  let G₀ : LocalHomeoOver (GraphClosureSpace s) := R.push γ hG
  let Γl : LocalHomeoOver (GraphClosureSpace s) := graphClosureLocalHomeo s hs.continuous
  have hq : ∀ x, G₀.q (id x) = Γl.q x := hγ
  let X : EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, (gamFst s).comp γ ∘ r, h₁⟩ : LocalHomeoOver T)) n :=
    (pushforwardArrow₂ (q := (⟨D, (gamFst s).comp γ ∘ r, h₁⟩ : LocalHomeoOver T)) (q' := (⟨D, s, hs⟩ : LocalHomeoOver T)) id continuous_id hα).act
      (orientationClass Λ hI o₀ T s hs) n
  let Y : EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, (gamSnd s).comp γ ∘ r, h₂⟩ : LocalHomeoOver (OnePoint D))) n :=
    (pushforwardArrow₂ (q := (⟨D, (gamSnd s).comp γ ∘ r, h₂⟩ : LocalHomeoOver (OnePoint D))) (q' := onePointLocalHomeo D) id continuous_id hβ).act o₀ n
  have e2 := iota_act_comp (Λ := Λ) γ (gamFst s) R hG h₁ h₁ n X
  have e3 := iota_push_act (Λ := Λ) (gamFst s) (q := G₀) (q' := Γl) id continuous_id hq h₁ hs n (orientationClass Λ hI o₀ T s hs)
  have e4 := orientationClass_spec hI o₀ T s hs
  have e5 := iota_push_act (Λ := Λ) (gamSnd s) (q := G₀) (q' := Γl) id continuous_id hq h₂
    OnePoint.isOpenEmbedding_coe.isLocalHomeomorph n o₀
  have e6 := iota_act_comp (Λ := Λ) γ (gamSnd s) R hG h₂ h₂ n Y
  refine e2.symm.trans (Eq.trans ?_ e6)
  refine congrArg (fun c => (iotaArrow γ R hG).act c n) ?_
  exact e3.trans ((congrArg (fun c => (pushforwardArrow₂ (q := G₀) (q' := Γl) id continuous_id hq).act c n) e4).trans e5.symm)
end univ
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace OrientationClassNaturality
variable {Λ : Type} [CommRing Λ] {n : ℕ} {D : Type} [TopologicalSpace D] [CHaus (OnePoint D)]
  {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T']
def gamFun (φ : C(T', T)) (s : D → T') : C(GraphClosureSpace s, GraphClosureSpace (φ ∘ s)) :=
  ⟨fun p => ⟨(φ p.1.1, p.1.2), map_mem_closure (f := fun p : T' × OnePoint D => (φ p.1, p.2))
      ((φ.continuous.comp continuous_fst).prodMk continuous_snd) p.2 (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)⟩,
    Continuous.subtype_mk (((φ.continuous.comp continuous_fst).comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val)) _⟩
theorem nat_o (hI : StIota Λ) (o₀ : EtaleHypercohomology (LocalHomeoSheafComplex Λ (onePointLocalHomeo D)) n) (φ : C(T', T)) (s : D → T') (hs : IsLocalHomeomorph s)
    (h : IsLocalHomeomorph (φ ∘ s)) :
    (iotaArrow φ (⟨D, s, hs⟩ : LocalHomeoOver T') h).act (orientationClass Λ hI o₀ T (φ ∘ s) h) n = orientationClass Λ hI o₀ T' s hs := by
  apply (hI T' (GraphClosureSpace s) (gamFst s) (graphClosureLocalHomeo s hs.continuous) hs n n (zero_add _)).1
  have hu := orientationClass_univ hI o₀ (φ ∘ s) h (gamMap s) (graphClosureLocalHomeo s hs.continuous).loc (φ.comp (gamFst s)) (gamSnd s)
    (gamFun φ s) rfl rfl (fun _ => rfl) (fun _ => rfl) h OnePoint.isOpenEmbedding_coe.isLocalHomeomorph
  have p1 := pushforwardArrow_id_act (Λ := Λ) (⟨D, φ ∘ s, h⟩ : LocalHomeoOver T) n (orientationClass Λ hI o₀ T (φ ∘ s) h)
  have p2 := pushforwardArrow_id_act (Λ := Λ) (onePointLocalHomeo D) n o₀
  have hc := iota_act_comp (Λ := Λ) (gamFst s) φ (graphClosureLocalHomeo s hs.continuous) hs h h n (orientationClass Λ hI o₀ T (φ ∘ s) h)
  have hsp := orientationClass_spec hI o₀ T' s hs
  exact hc.trans ((congrArg (fun c => (iotaArrow (φ.comp (gamFst s)) (graphClosureLocalHomeo s hs.continuous) h).act c n) p1.symm).trans
    (hu.trans ((congrArg (fun c => (iotaArrow (gamSnd s) (graphClosureLocalHomeo s hs.continuous)
      OnePoint.isOpenEmbedding_coe.isLocalHomeomorph).act c n) p2).trans hsp.symm)))
theorem basis_transport {R M N Q : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup Q] [Module R Q] (A : M →ₗ[R] Q) (B : N →ₗ[R] Q) (hA : Function.Bijective A)
    (hB : Function.Bijective B) (o : M) (o₀ : N) (h : A o = B o₀) (hb : ∀ c, ∃! r : R, c = r • o₀) :
    ∀ c, ∃! r : R, c = r • o := by
  intro c
  obtain ⟨c', hc'⟩ := hB.2 (A c)
  obtain ⟨r, hr, hu⟩ := hb c'
  refine ⟨r, hA.1 ?_, fun r' hr' => hu r' (hB.1 ?_)⟩
  · show A c = A (r • o)
    rw [map_smul, h, ← map_smul, ← hr, hc']
  · show B c' = B (r' • o₀)
    rw [hc', map_smul, ← h, ← map_smul, ← hr']
end OrientationClassNaturality
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace OrientationClassNaturality
variable {Λ : Type} [CommRing Λ] {n : ℕ} {D : Type} [TopologicalSpace D] [CHaus (OnePoint D)]
  {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T']
section inv
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MulAction H D] [ContinuousSMul H D]
def gamAct (g : H) (s : D → T) : C(GraphClosureSpace s, GraphClosureSpace fun x => s (g⁻¹ • x)) :=
  ⟨fun p => ⟨(p.1.1, plusAct g p.1.2), map_mem_closure (f := fun p : T × OnePoint D => (p.1, plusAct g p.2))
      (continuous_fst.prodMk ((plusAct g).continuous.comp continuous_snd)) p.2
      (by rintro _ ⟨x, rfl⟩
          exact ⟨g • x, Prod.ext (by show s (g⁻¹ • g • x) = s x; rw [inv_smul_smul]) rfl⟩)⟩,
    Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      (((plusAct g).continuous.comp continuous_snd).comp continuous_subtype_val)) _⟩
theorem inv_o (hI : StIota Λ) (hH : HomotopyInvariance Λ) (o₀ : EtaleHypercohomology (LocalHomeoSheafComplex Λ (onePointLocalHomeo D)) n) (e : D ≃ₜ (Fin n → ℝ)) (s : D → T)
    (hs : IsLocalHomeomorph s) (g : H) (hj : Joined 1 g) (hs' : IsLocalHomeomorph fun x => s (g⁻¹ • x)) :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (freeSheafPushforward (q := (⟨D, s, hs⟩ : LocalHomeoOver T)) (q' := (⟨D, fun x => s (g⁻¹ • x), hs'⟩ : LocalHomeoOver T))
      (fun x => g⁻¹ • x) (continuous_const_smul _) fun _ => rfl))).act (orientationClass Λ hI o₀ T _ hs') n = orientationClass Λ hI o₀ T s hs := by
  apply (hI T (GraphClosureSpace s) (gamFst s) (graphClosureLocalHomeo s hs.continuous) hs n n (zero_add _)).1
  let s' : D → T := fun x => s (g⁻¹ • x)
  let r : D → GraphClosureSpace s := fun x => gamMap s (g⁻¹ • x)
  have hr : IsLocalHomeomorph r := (graphClosureLocalHomeo s hs.continuous).loc.comp (Homeomorph.smul g⁻¹).isLocalHomeomorph
  let Rp : LocalHomeoOver (GraphClosureSpace s) := ⟨D, r, hr⟩
  let R : LocalHomeoOver (GraphClosureSpace s) := graphClosureLocalHomeo s hs.continuous
  have hT : IsLocalHomeomorph (gamSnd s ∘ Rp.q) := (twistLocalHomeo (D := D) g).loc
  have hu := orientationClass_univ hI o₀ s' hs' r hr (gamFst s) ((plusAct g).comp (gamSnd s)) (gamAct g s) rfl rfl (fun _ => rfl)
    (OnePointTwistAction.twist_q g) hs' (OnePointTwistAction.twist_loc g)
  have p1 := pushforwardArrow_id_act (Λ := Λ) (⟨D, s', hs'⟩ : LocalHomeoOver T) n (orientationClass Λ hI o₀ T s' hs')
  let Y := (pushforwardArrow₂ (Λ := Λ) (q := (twistLocalHomeo g).push (plusAct g) (OnePointTwistAction.twist_loc g)) (q' := onePointLocalHomeo D) (id : D → D)
    continuous_id (OnePointTwistAction.twist_q g)).act o₀ n
  let V := (iotaArrow (plusAct g) (twistLocalHomeo g) (OnePointTwistAction.twist_loc g)).act Y n
  have ec := iota_act_comp (Λ := Λ) (gamSnd s) (plusAct g) Rp hT (OnePointTwistAction.twist_loc (D := D) g) (OnePointTwistAction.twist_loc (D := D) g) n Y
  have hc : Continuous (fun x : D => (g⁻¹ • x : D)) := continuous_const_smul _
  have hq : ∀ x, R.q ((fun x : D => (g⁻¹ • x : D)) x) = Rp.q x := fun _ => rfl
  have n1 := iota_push_act (Λ := Λ) (gamFst s) (q := R) (q' := Rp) (fun x : D => (g⁻¹ • x : D)) hc hq hs hs' n
    (orientationClass Λ hI o₀ T s' hs')
  have n2 := iota_push_act (Λ := Λ) (gamSnd s) (q := R) (q' := Rp) (fun x : D => (g⁻¹ • x : D)) hc hq
    OnePoint.isOpenEmbedding_coe.isLocalHomeomorph hT n V
  have hh := hH n D e H g hj n o₀
  have hsp := orientationClass_spec hI o₀ T s hs
  refine n1.trans ?_
  refine Eq.trans ?_ ((congrArg (fun c => (iotaArrow (gamSnd s) R OnePoint.isOpenEmbedding_coe.isLocalHomeomorph).act c n)
    hh).trans hsp.symm)
  refine Eq.trans ?_ n2.symm
  refine congrArg (fun c => (pushforwardArrow₂ (Λ := Λ) (q := R) (q' := Rp) _ hc hq).act c n) ?_
  exact (congrArg (fun c => (iotaArrow (gamFst s) Rp hs').act c n) p1.symm).trans (hu.trans ec.symm)
end inv
end OrientationClassNaturality
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
theorem stOri {Λ : Type} [CommRing Λ] (hI : StIota Λ) (hM : StModel Λ) (hH : HomotopyInvariance Λ) : SheetOrientationCohomology Λ := by
  intro n D _ e H _ _ _ _ _
  have : CHaus (OnePoint D) := OnePointTwistAction.compactHausdorff_onePoint e
  obtain ⟨hv, o₀, hb⟩ := hM n D e
  refine ⟨fun T _ _ s hs => orientationClass Λ hI o₀ T s hs, ?_, ?_, ?_, ?_⟩
  · intro T _ _ s hs m hm
    have h0 : Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ (LocalHomeoOver.push (gamSnd s) (graphClosureLocalHomeo s hs.continuous)
      OnePoint.isOpenEmbedding_coe.isLocalHomeomorph)) m) := hv m hm
    have h1 : Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ (graphClosureLocalHomeo s hs.continuous)) m) :=
      (hI (OnePoint D) (GraphClosureSpace s) (gamSnd s) (graphClosureLocalHomeo s hs.continuous) OnePoint.isOpenEmbedding_coe.isLocalHomeomorph
        m m (zero_add _)).2.subsingleton
    exact (hI T (GraphClosureSpace s) (gamFst s) (graphClosureLocalHomeo s hs.continuous) hs m m (zero_add _)).1.subsingleton
  · intro T _ _ s hs
    exact OrientationClassNaturality.basis_transport ((iotaArrow (gamFst s) (graphClosureLocalHomeo s hs.continuous) hs).actLinearMap n n)
      ((iotaArrow (gamSnd s) (graphClosureLocalHomeo s hs.continuous) OnePoint.isOpenEmbedding_coe.isLocalHomeomorph).actLinearMap n n)
      (hI T (GraphClosureSpace s) (gamFst s) (graphClosureLocalHomeo s hs.continuous) hs n n (zero_add _))
      (hI (OnePoint D) (GraphClosureSpace s) (gamSnd s) (graphClosureLocalHomeo s hs.continuous) OnePoint.isOpenEmbedding_coe.isLocalHomeomorph
        n n (zero_add _)) _ o₀ (orientationClass_spec hI o₀ T s hs) hb
  · intro T _ _ s hs g hj hs'
    exact OrientationClassNaturality.inv_o hI hH o₀ e s hs g hj hs'
  · intro T T' _ _ _ _ φ s hs h
    exact OrientationClassNaturality.nat_o hI o₀ φ s hs h
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace FiniteFibreCoverPushForward
set_option linter.unusedSectionVars false
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] {Λ : Type} [CommRing Λ]

theorem good_w {q q' : LocalHomeoOver T} (w : q.E → (q'.E →₀ Λ))
    (H : ∀ e₀ : q.E, ∃ (N : Set q.E) (J : Type) (_ : Fintype J) (τ : J → q.E → q'.E), IsOpen N ∧ e₀ ∈ N ∧
      (∀ j, ContinuousOn (τ j) N ∧ ∀ e ∈ N, q'.q (τ j e) = q.q e) ∧
      ∀ e ∈ N, w e = ∑ j, Finsupp.single (τ j e) 1)
    (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)) (hf : Good Λ q f) :
    Good Λ q' (Finsupp.linearCombination Λ w ∘ f) := by
  intro v₀
  obtain ⟨O, U, n, σ, c, hO, hv, hU, hOU, hσ, he⟩ := hf v₀
  choose N J fJ τ hN hm hτ hw using H
  let e₀ : Fin n → q.E := fun i => σ i v₀.tp
  let W : Set T := U ∩ ⋂ i, (U ∩ σ i ⁻¹' N (e₀ i))
  have hW : IsOpen W := hU.inter (isOpen_iInter_of_finite fun i => (hσ i).1.isOpen_inter_preimage hU (hN _))
  have hvW : v₀.tp ∈ W := ⟨hOU _ hv, Set.mem_iInter.2 fun i => ⟨hOU _ hv, hm _⟩⟩
  have hWi : ∀ t ∈ W, ∀ i, σ i t ∈ N (e₀ i) := fun t ht i => (Set.mem_iInter.1 ht.2 i).2
  let I := Σ i : Fin n, J (e₀ i)
  let ee := Fintype.equivFin I
  refine ⟨O ∩ CPt.tp ⁻¹' W, W, Fintype.card I, fun a t => τ _ (ee.symm a).2 (σ (ee.symm a).1 t),
    fun a => c (ee.symm a).1, hO.inter (hW.preimage LocalHomeoSigma.basePoint_continuous), ⟨hv, hvW⟩, hW, fun v h => h.2,
    fun a => ⟨?_, fun t ht => ?_⟩, fun v h => ?_⟩
  · exact (hτ _ _).1.comp ((hσ _).1.mono Set.inter_subset_left) fun t ht => hWi t ht _
  · rw [(hτ _ _).2 _ (hWi t ht _)]; exact (hσ _).2 t ht.1
  · rw [Function.comp_apply, he v h.1, map_sum,
      Equiv.sum_comp ee.symm (fun x : I => Finsupp.single (τ _ x.2 (σ x.1 v.tp)) (c x.1)), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.linearCombination_single, hw _ _ (hWi _ h.2 i), Finset.smul_sum]
    simp

variable {G D S S' : Type} [Group G] [TopologicalSpace D] [MulAction G D] [MulAction G S] [MulAction G S']

structure Cov (B : BarDat T G D S) (B' : BarDat T' G D S') (φ : C(T', T)) (π : S' →[G] S) : Prop where
  comm : ∀ x s, φ (B'.u x s) = B.u x (π s)
  fin : ∀ s, (π ⁻¹' {s}).Finite
  fre : ∀ (g : G) (x : D) (s : S), g • x = x → g • s = s → g = 1
  fib : ∀ x s x' s', B.u x s = B.u x' s' → ∃ g : G, g • x = x' ∧ g • s = s'
  fib' : ∀ x s x' s', B'.u x s = B'.u x' s' → ∃ g : G, g • x = x' ∧ g • s = s'

variable {B : BarDat T G D S} {B' : BarDat T' G D S'} {φ : C(T', T)} {π : S' →[G] S}

theorem loc_sheet (c : Cov B B' φ π) (s : S') : IsLocalHomeomorph (φ ∘ (B'.sheet s).q) := by
  have : φ ∘ (B'.sheet s).q = fun x => B.u x (π s) := funext fun x => c.comm x s
  rw [this]; exact B.loc _

theorem loc_bar (c : Cov B B' φ π) (k : ℕ) : IsLocalHomeomorph (φ ∘ (B'.bar k).q) := by
  have : φ ∘ (B'.bar k).q = fun x : Σ i : (Fin k → G) × S', D =>
      (fun (i : (Fin k → G) × S') (x : D) => B.u x (π i.2)) x.1 x.2 := funext fun x => c.comm x.2 x.1.2
  rw [this]; exact isLocalHomeomorph_sigma (fun (i : (Fin k → G) × S') (x : D) => B.u x (π i.2)) fun i => B.loc _

def mkM (B : BarDat T G D S) (x : D) (s : S) : B.im.E := ⟨B.u x s, x, s, rfl⟩

theorem imagePoint_val (B : BarDat T G D S) (x : D) (s : S) : (mkM B x s).1 = B.u x s := rfl

theorem loc_im (c : Cov B B' φ π) : IsLocalHomeomorph (φ ∘ B'.im.q) := by
  refine IsLocalHomeomorph.mk _ fun e => ?_
  obtain ⟨t, x, s, rfl⟩ := e
  obtain ⟨e3, h3, f3⟩ := B'.im.loc ⟨B'.u x s, x, s, rfl⟩
  obtain ⟨e1, h1, f1⟩ := B'.loc s x
  obtain ⟨e2, h2, f2⟩ := B.loc (π s) x
  have f1' : ∀ z, B'.u z s = e1 z := fun z => congrFun f1 z
  have f2' : ∀ z, B.u z (π s) = e2 z := fun z => congrFun f2 z
  have f3' : ∀ z, B'.im.q z = e3 z := fun z => congrFun f3 z
  refine ⟨e3.trans (e1.symm.trans e2), ?_, ?_⟩
  · have hy0 : e3 ⟨B'.u x s, x, s, rfl⟩ = e1 x := ((f3' _).symm.trans (f1' x))
    rw [e3.trans_source]
    refine ⟨h3, ?_⟩
    show e3 ⟨B'.u x s, x, s, rfl⟩ ∈ (e1.symm.trans e2).source
    rw [hy0, e1.symm.trans_source e2]
    refine ⟨e1.map_source h1, ?_⟩
    show e1.symm (e1 x) ∈ e2.source
    rw [e1.left_inv h1]; exact h2
  · intro y hy
    rw [e3.trans_source] at hy
    have hy2 := hy.2
    rw [Set.mem_preimage, e1.symm.trans_source e2] at hy2
    show φ (B'.im.q y) = e2 (e1.symm (e3 y))
    rw [← f2', ← c.comm, f1', e1.right_inv hy2.1, f3']

def rx (e : B.im.E) : D := Classical.choose (show ∃ x s, B.u x s = e.1 from e.2)
def rs (e : B.im.E) : S := Classical.choose (Classical.choose_spec (show ∃ x s, B.u x s = e.1 from e.2))
theorem r_spec (e : B.im.E) : B.u (rx e) (rs e) = e.1 :=
  Classical.choose_spec (Classical.choose_spec (show ∃ x s, B.u x s = e.1 from e.2))

def wBar (c : Cov B B' φ π) (k : ℕ) (e : Σ _ : (Fin k → G) × S, D) : (Σ _ : (Fin k → G) × S', D) →₀ Λ :=
  ∑ s ∈ (c.fin e.1.2).toFinset, Finsupp.single (⟨(e.1.1, s), e.2⟩ : Σ _ : (Fin k → G) × S', D) 1

def imageTransfer (c : Cov B B' φ π) (e : B.im.E) : B'.im.E →₀ Λ :=
  ∑ s ∈ (c.fin (rs e)).toFinset, Finsupp.single (mkM B' (rx e) s) 1

theorem imageTransfer_eq (c : Cov B B' φ π) (x : D) (s : S) :
    imageTransfer (Λ := Λ) c (mkM B x s) = ∑ s' ∈ (c.fin s).toFinset, Finsupp.single (mkM B' x s') 1 := by
  obtain ⟨g, hg1, hg2⟩ := c.fib _ _ _ _ (r_spec (mkM B x s))
  unfold imageTransfer
  refine Finset.sum_nbij' (fun a => g • a) (fun a => g⁻¹ • a) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at ha ⊢
    rw [map_smul, ha, hg2]
  · intro a ha
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at ha ⊢
    rw [map_smul, ha]; exact inv_smul_eq_iff.2 hg2.symm
  · intro a _; exact inv_smul_smul _ _
  · intro a _; exact smul_inv_smul _ _
  · intro a _
    congr 1
    apply Subtype.ext
    rw [imagePoint_val, imagePoint_val]
    have := B'.inv g (rx (mkM B x s)) a
    rw [hg1] at this
    exact this.symm

theorem good_linearCombination_comp (c : Cov B B' φ π) (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (B.im.E →₀ Λ)) (hf : Good Λ B.im f) :
    Good Λ (B'.im.push φ (loc_im c)) (Finsupp.linearCombination Λ (imageTransfer c) ∘ f) := by
  refine good_w _ (fun e₀ => ?_) V f hf
  obtain ⟨e, hx, he⟩ := B.loc (rs e₀) (rx e₀)
  have he' : ∀ z, B.u z (rs e₀) = e z := fun z => congrFun he z
  refine ⟨Subtype.val ⁻¹' e.target, ↥(c.fin (rs e₀)).toFinset, inferInstance, fun j y => mkM B' (e.symm y.1) j.1,
    e.open_target.preimage continuous_subtype_val, ?_, fun j => ⟨?_, fun y hy => ?_⟩, fun y hy => ?_⟩
  · show e₀.1 ∈ e.target
    rw [← r_spec e₀, he']; exact e.map_source hx
  · refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ((B'.loc j.1).continuous.comp_continuousOn
      (e.continuousOn_symm.comp continuous_subtype_val.continuousOn fun y hy => hy))
  · have hj : π j.1 = rs e₀ := (c.fin _).mem_toFinset.1 j.2
    show φ (B'.u (e.symm y.1) j.1) = y.1
    rw [c.comm, hj, he', e.right_inv hy]
  · have hy' : y = mkM B (e.symm y.1) (rs e₀) := Subtype.ext (by
      rw [imagePoint_val, he', e.right_inv hy])
    rw [hy', imageTransfer_eq, ← hy', ← Finset.sum_coe_sort]
    rfl

theorem good_wBar (c : Cov B B' φ π) (k : ℕ) (V : (SpecContinuousFunctions T).Etale) (f : CPt V → ((B.bar k).E →₀ Λ))
    (hf : Good Λ (B.bar k) f) :
    Good Λ ((B'.bar k).push φ (loc_bar c k)) (Finsupp.linearCombination Λ (wBar c k) ∘ f) := by
  refine good_w _ (fun e₀ => ?_) V f hf
  refine ⟨Sigma.fst ⁻¹' {e₀.1}, ↥(c.fin e₀.1.2).toFinset, inferInstance, fun j e => ⟨(e.1.1, j.1), e.2⟩,
    isOpen_sigma_fst_preimage _, rfl, fun j => ⟨?_, fun y hy => ?_⟩, fun y hy => ?_⟩
  · refine (continuous_sigma fun i => ?_).continuousOn
    show Continuous fun a : D => (⟨(i.1, j.1), a⟩ : Σ _ : (Fin k → G) × S', D)
    exact continuous_sigmaMk (σ := fun _ : (Fin k → G) × S' => D)
  · have hj : π j.1 = e₀.1.2 := (c.fin _).mem_toFinset.1 j.2
    have hy' : y.1 = e₀.1 := hy
    have key : ∀ (x : D) (s₁ s₂ : S), s₂ = s₁ → π j.1 = s₁ → φ (B'.u x j.1) = B.u x s₂ := by
      rintro x s₁ _ rfl h
      rw [c.comm, h]
    exact key y.2 _ _ (congrArg Prod.snd hy') hj
  · have hy' : y.1 = e₀.1 := hy
    have key : ∀ (a b : S) (_ : a = b) (F : S' → (Σ _ : (Fin k → G) × S', D) →₀ Λ),
        ∑ s ∈ (c.fin a).toFinset, F s = ∑ j : ↥(c.fin b).toFinset, F j.1 := by
      rintro a _ rfl F
      rw [← Finset.sum_coe_sort]
    exact key _ _ (congrArg Prod.snd hy') _
end FiniteFibreCoverPushForward
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace BarTraceCompatibility
set_option linter.unusedSectionVars false
open FiniteFibreCoverPushForward
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] {Λ : Type} [CommRing Λ]

theorem pHom_comp {q₀ q₁ q₂ : LocalHomeoOver T} (F : (q₀.E →₀ Λ) →ₗ[Λ] (q₁.E →₀ Λ)) (F' : (q₁.E →₀ Λ) →ₗ[Λ] (q₂.E →₀ Λ))
    (hF : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q₀.E →₀ Λ)), Good Λ q₀ f → Good Λ q₁ (F ∘ f))
    (hF' : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q₁.E →₀ Λ)), Good Λ q₁ f → Good Λ q₂ (F' ∘ f)) :
    pHom F hF ≫ pHom F' hF' = pHom (F' ∘ₗ F) (fun V f h => hF' V _ (hF V f h)) := by
  apply Sheaf.hom_ext
  ext V f
  apply Subtype.ext
  funext v
  rfl

theorem pHom_congr {q q' : LocalHomeoOver T} {F F' : (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ)}
    (hF : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)), Good Λ q f → Good Λ q' (F ∘ f))
    (hF' : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)), Good Λ q f → Good Λ q' (F' ∘ f)) (e : F = F') :
    pHom F hF = pHom F' hF' := by
  subst e; rfl

theorem pHom_sq {q₁ q₂ q₃ q₄ : LocalHomeoOver T} (F₁ : (q₁.E →₀ Λ) →ₗ[Λ] (q₂.E →₀ Λ)) (F₂ : (q₂.E →₀ Λ) →ₗ[Λ] (q₄.E →₀ Λ))
    (G₁ : (q₁.E →₀ Λ) →ₗ[Λ] (q₃.E →₀ Λ)) (G₂ : (q₃.E →₀ Λ) →ₗ[Λ] (q₄.E →₀ Λ))
    (hF₁ : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q₁.E →₀ Λ)), Good Λ q₁ f → Good Λ q₂ (F₁ ∘ f))
    (hF₂ : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q₂.E →₀ Λ)), Good Λ q₂ f → Good Λ q₄ (F₂ ∘ f))
    (hG₁ : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q₁.E →₀ Λ)), Good Λ q₁ f → Good Λ q₃ (G₁ ∘ f))
    (hG₂ : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q₃.E →₀ Λ)), Good Λ q₃ f → Good Λ q₄ (G₂ ∘ f))
    (e : F₂ ∘ₗ F₁ = G₂ ∘ₗ G₁) : pHom F₁ hF₁ ≫ pHom F₂ hF₂ = pHom G₁ hG₁ ≫ pHom G₂ hG₂ :=
  (pHom_comp _ _ _ _).trans ((pHom_congr _ _ e).trans (pHom_comp _ _ _ _).symm)

theorem tr_sq {E₁ E₂ E₃ E₄ : Type} (w₁ : E₁ → E₂ →₀ Λ) (w₂ : E₃ → E₄ →₀ Λ) (c₁ : E₂ → E₄) (c₂ : E₁ → E₃)
    (h : ∀ e, Finsupp.mapDomain c₁ (w₁ e) = w₂ (c₂ e)) :
    Finsupp.lmapDomain Λ Λ c₁ ∘ₗ Finsupp.linearCombination Λ w₁ =
      Finsupp.linearCombination Λ w₂ ∘ₗ Finsupp.lmapDomain Λ Λ c₂ := by
  refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
    Finsupp.linearCombination_single, one_smul, Finsupp.mapDomain_single, h]

def arr (φ : C(T', T)) (q' : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q'.q)) {q : LocalHomeoOver T}
    (F : P Λ q ⟶ P Λ (q'.push φ h)) : DerivedArrowOver (spc φ) 0 (LocalHomeoSheafComplex Λ q') (LocalHomeoSheafComplex Λ q) :=
  (iotaArrow φ q' h).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map F)) (spc φ) 0 (Category.comp_id _)

theorem arr_eq_ofSh (φ : C(T', T)) (q' : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q'.q)) {q : LocalHomeoOver T}
    (F : P Λ q ⟶ P Λ (q'.push φ h)) :
    arr φ q' h F = DerivedArrowOver.ofSh (((etalePullbackPushAdj Λ (spc φ)).homEquiv _ _).symm (F ≫ iota φ q' h)) := by
  unfold arr iotaArrow
  rw [ofSh_comp_ofD_single_map]
  congr 1
  apply ((etalePullbackPushAdj Λ (spc φ)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem arr_naturality {φ : C(T', T)} {q₁ q₂ : LocalHomeoOver T'} {h₁ : IsLocalHomeomorph (φ ∘ q₁.q)}
    {h₂ : IsLocalHomeomorph (φ ∘ q₂.q)} {Q₁ Q₂ : LocalHomeoOver T} (a : P Λ q₁ ⟶ P Λ q₂)
    (b : P Λ (q₁.push φ h₁) ⟶ P Λ (q₂.push φ h₂))
    (hab : b ≫ iota φ q₂ h₂ = iota φ q₁ h₁ ≫ (push Λ (spc φ)).map a)
    (F₁ : P Λ Q₁ ⟶ P Λ (q₁.push φ h₁)) (F₂ : P Λ Q₂ ⟶ P Λ (q₂.push φ h₂)) (d : P Λ Q₁ ⟶ P Λ Q₂)
    (hF : F₁ ≫ b = d ≫ F₂) :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map a)).comp (arr φ q₁ h₁ F₁) (spc φ) 0 =
      (arr φ q₂ h₂ F₂).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map d)) (spc φ) 0 := by
  rw [arr_eq_ofSh, arr_eq_ofSh, ofD_single_map_comp_ofSh, ofSh_comp_ofD_single_map]
  congr 1
  apply ((etalePullbackPushAdj Λ (spc φ)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, Category.assoc, ← hab, ← Category.assoc, hF, Category.assoc]

variable {G D S S' : Type} [Group G] [TopologicalSpace D] [MulAction G D] [MulAction G S] [MulAction G S']
  {B : BarDat T G D S} {B' : BarDat T' G D S'} {φ : C(T', T)} {π : S' →[G] S}

def trB (c : Cov B B' φ π) (k : ℕ) : P Λ (B.bar k) ⟶ P Λ ((B'.bar k).push φ (loc_bar c k)) :=
  pHom (Finsupp.linearCombination Λ (wBar c k)) (good_wBar c k)

def trM (c : Cov B B' φ π) : P Λ B.im ⟶ P Λ (B'.im.push φ (loc_im c)) :=
  pHom (Finsupp.linearCombination Λ (imageTransfer c)) (good_linearCombination_comp c)

theorem wBar_mk (c : Cov B B' φ π) (k : ℕ) (g : Fin k → G) (s : S) (x : D) :
    wBar (Λ := Λ) c k ⟨(g, s), x⟩ = ∑ a ∈ (c.fin s).toFinset,
      Finsupp.single (⟨(g, a), x⟩ : Σ _ : (Fin k → G) × S', D) 1 := rfl

theorem wBar_face (c : Cov B B' φ π) (k : ℕ) (j : Fin (k + 2)) (e : Σ _ : (Fin (k + 1) → G) × S, D) :
    Finsupp.mapDomain (B'.face k j) (wBar (Λ := Λ) c (k + 1) e) = wBar c k (B.face k j e) := by
  obtain ⟨⟨g, s⟩, x⟩ := e
  rw [wBar_mk, Finsupp.mapDomain_finsetSum]
  by_cases h : j = 0
  · have F1 : B.face k j ⟨(g, s), x⟩ = ⟨(fun l => g l.succ, (g 0)⁻¹ • s), (g 0)⁻¹ • x⟩ := dif_pos h
    have F2 : ∀ a, B'.face k j ⟨(g, a), x⟩ = ⟨(fun l => g l.succ, (g 0)⁻¹ • a), (g 0)⁻¹ • x⟩ :=
      fun a => dif_pos h
    rw [F1, wBar_mk]
    refine Finset.sum_nbij' (fun a => (g 0)⁻¹ • a) (fun a => g 0 • a) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      have ha' : π a = s := (c.fin _).mem_toFinset.1 ha
      exact (c.fin _).mem_toFinset.2 (by show π _ = _; rw [map_smul, ha'])
    · intro a ha
      have ha' : π a = (g 0)⁻¹ • s := (c.fin _).mem_toFinset.1 ha
      exact (c.fin _).mem_toFinset.2 (by show π _ = _; rw [map_smul, ha', smul_inv_smul])
    · intro a _; exact smul_inv_smul _ _
    · intro a _; exact inv_smul_smul _ _
    · intro a _
      rw [Finsupp.mapDomain_single, F2]
  · have F1 : B.face k j ⟨(g, s), x⟩ = ⟨(Fin.contractNth (j.pred h) (· * ·) g, s), x⟩ := dif_neg h
    have F2 : ∀ a, B'.face k j ⟨(g, a), x⟩ = ⟨(Fin.contractNth (j.pred h) (· * ·) g, a), x⟩ :=
      fun a => dif_neg h
    rw [F1, wBar_mk]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.mapDomain_single, F2]

def dP (c : Cov B B' φ π) (k : ℕ) :
    P Λ ((B'.bar (k + 1)).push φ (loc_bar c (k + 1))) ⟶ P Λ ((B'.bar k).push φ (loc_bar c k)) :=
  ∑ j : Fin (k + 2), ((-1 : ℤ) ^ (j : ℕ)) • freeSheafPushforward (q := (B'.bar k).push φ (loc_bar c k))
    (q' := (B'.bar (k + 1)).push φ (loc_bar c (k + 1))) (B'.face k j) (B'.face_cont k j)
    (fun x => congrArg φ (B'.face_q k j x))

theorem dP_iota (c : Cov B B' φ π) (k : ℕ) :
    dP (Λ := Λ) c k ≫ iota φ (B'.bar k) (loc_bar c k) =
      iota φ (B'.bar (k + 1)) (loc_bar c (k + 1)) ≫ (push Λ (spc φ)).map (B'.d Λ k) := by
  unfold dP BarDat.d
  rw [Preadditive.sum_comp, Functor.map_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.zsmul_comp, Functor.map_zsmul, Preadditive.comp_zsmul,
    LocalHomeoPushforward.iota_push_sh φ (B'.face k j) (B'.face_cont k j) (B'.face_q k j) (loc_bar c k) (loc_bar c (k + 1))]

theorem tr_d (c : Cov B B' φ π) (k : ℕ) : trB (Λ := Λ) c (k + 1) ≫ dP c k = B.d Λ k ≫ trB c k := by
  unfold dP BarDat.d
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  congr 1
  exact pHom_sq _ _ _ _ _ _ _ _ (tr_sq _ _ _ _ (wBar_face c k j))

def cE (B : BarDat T G D S) (x : Σ _ : (Fin 0 → G) × S, D) : B.im.E := mkM B x.2 x.1.2

theorem continuous_barAugmentation (B : BarDat T G D S) : Continuous (cE B) :=
  continuous_sigma fun i => Continuous.subtype_mk (B.loc i.2).continuous _

theorem ε_eq (B : BarDat T G D S) : B.ε Λ = freeSheafPushforward (cE B) (continuous_barAugmentation B) fun _ => rfl := rfl

def eP (c : Cov B B' φ π) :
    P Λ ((B'.bar 0).push φ (loc_bar c 0)) ⟶ P Λ (B'.im.push φ (loc_im c)) :=
  freeSheafPushforward (q := B'.im.push φ (loc_im c)) (q' := (B'.bar 0).push φ (loc_bar c 0)) (cE B') (continuous_barAugmentation B') fun _ => rfl

theorem imagePushForward_iota (c : Cov B B' φ π) :
    eP (Λ := Λ) c ≫ iota φ B'.im (loc_im c) =
      iota φ (B'.bar 0) (loc_bar c 0) ≫ (push Λ (spc φ)).map (B'.ε Λ) := by
  rw [ε_eq]
  unfold eP
  rw [LocalHomeoPushforward.iota_push_sh φ (cE B') (continuous_barAugmentation B') (fun _ => rfl) (loc_im c) (loc_bar c 0)]

theorem mapDomain_barAugmentation_wBar (c : Cov B B' φ π) (e : Σ _ : (Fin 0 → G) × S, D) :
    Finsupp.mapDomain (cE B') (wBar (Λ := Λ) c 0 e) = imageTransfer c (mkM B e.2 e.1.2) := by
  obtain ⟨⟨g, s⟩, x⟩ := e
  rw [imageTransfer_eq, wBar_mk, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.mapDomain_single]
  rfl

theorem tr_ε (c : Cov B B' φ π) : trB (Λ := Λ) c 0 ≫ eP c = B.ε Λ ≫ trM c := by
  rw [ε_eq]
  unfold eP trB trM freeSheafPushforward
  exact pHom_sq _ _ _ _ _ _ _ _ (tr_sq _ _ _ _ (mapDomain_barAugmentation_wBar c))
end BarTraceCompatibility
end UniformisedCohomology
end
end
