import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.MinimalComplexRank
open CategoryTheory IsLocalRing ArtinAllFieldsProofs.BlockStagewiseFiniteness

set_option linter.unusedSectionVars false

variable {A : Type} [CommRing A] [IsLocalRing A] {P : Type} [Group P]

def augSub (Z : ArtinAllFields.OperatorCalculus.Cx A) (act : P → (Z ⟶ Z)) (m : ℤ) : Submodule A (Z.X m) :=
  (maximalIdeal A • ⊤ : Submodule A (Z.X m)) ⊔
    Submodule.span A (⋃ q : P, Set.range fun v : Z.X m => ((act q).f m).hom v - v)

theorem map_augSub {Y G : ArtinAllFields.OperatorCalculus.Cx A} (actY : P → (Y ⟶ Y)) (actG : P → (G ⟶ G)) (φ : Y ⟶ G)
    (hφ : ∀ q, actY q ≫ φ = φ ≫ actG q) (m : ℤ) {x : Y.X m} (hx : x ∈ augSub Y actY m) :
    (φ.f m).hom x ∈ augSub G actG m := by
  suffices h : augSub Y actY m ≤ (augSub G actG m).comap (φ.f m).hom from h hx
  refine sup_le ?_ ?_
  · refine Submodule.map_le_iff_le_comap.1 ?_
    rw [Submodule.map_smul'']
    exact (Submodule.smul_mono le_rfl le_top).trans le_sup_left
  · rw [Submodule.span_le]
    intro z hz
    simp only [Set.mem_iUnion, Set.mem_range] at hz
    obtain ⟨q, v, rfl⟩ := hz
    refine Submodule.mem_sup_right (Submodule.subset_span ?_)
    simp only [Set.mem_iUnion, Set.mem_range]
    refine ⟨q, (φ.f m).hom v, ?_⟩
    have e := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (hφ q) m) v
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at e
    simp only [map_sub]
    exact congrArg (fun w => w - (φ.f m).hom v) e.symm

theorem length_quot_le_homology {Y G Q : ArtinAllFields.OperatorCalculus.Cx A} (act : P → (Y ⟶ Y)) (actG : P → (G ⟶ G))
    (φ : Y ⟶ G) (ψ : G ⟶ Y) (hφ : ∀ q, act q ≫ φ = φ ≫ actG q) (hψ : ∀ q, actG q ≫ ψ = ψ ≫ act q)
    (h₂ : Homotopy (ψ ≫ φ) (𝟙 G)) (hh : ∀ q i j, (actG q).f i ≫ h₂.hom i j = h₂.hom i j ≫ (actG q).f j)
    (hmin : ∀ m (x : G.X m), (G.d m (m + 1)).hom x ∈ augSub G actG (m + 1))
    (π : Y ⟶ Q) (surj : ∀ m, Function.Surjective (π.f m).hom)
    (ker : ∀ m, LinearMap.ker (π.f m).hom = augSub Y act m) (m : ℤ) :
    Module.length A (G.X m ⧸ augSub G actG m) ≤ Module.length A (Q.homology m) := by
  have hd : ∀ i j, i + 1 = j → ∀ x, (G.d i j).hom x ∈ augSub G actG j := by
    rintro i j rfl x; exact hmin i x
  have hd' : ∀ i x, (G.d (i - 1) i).hom x ∈ augSub G actG i := fun i x => hd _ _ (by omega) x
  have hK : ∀ (i j : ℤ) (x : G.X i), x ∈ augSub G actG i → (h₂.hom i j).hom x ∈ augSub G actG j := by
    intro i j x hx
    suffices h : augSub G actG i ≤ (augSub G actG j).comap (h₂.hom i j).hom from h hx
    refine sup_le ?_ ?_
    · refine Submodule.map_le_iff_le_comap.1 ?_
      rw [Submodule.map_smul'']
      exact (Submodule.smul_mono le_rfl le_top).trans le_sup_left
    · rw [Submodule.span_le]
      intro z hz
      simp only [Set.mem_iUnion, Set.mem_range] at hz
      obtain ⟨q, v, rfl⟩ := hz
      refine Submodule.mem_sup_right (Submodule.subset_span ?_)
      simp only [Set.mem_iUnion, Set.mem_range]
      refine ⟨q, (h₂.hom i j).hom v, ?_⟩
      have e := ConcreteCategory.congr_hom (hh q i j) v
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
      simp only [map_sub]
      exact congrArg (fun w => w - (h₂.hom i j).hom v) e.symm
  have hid : ∀ x : G.X m, (φ.f m).hom ((ψ.f m).hom x) - x ∈ augSub G actG m := by
    intro x
    have hc := h₂.comm m
    rw [dNext_eq h₂.hom (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl),
      prevD_eq h₂.hom (show (ComplexShape.up ℤ).Rel (m - 1) m by simp)] at hc
    have e := ConcreteCategory.congr_hom hc x
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_add, ModuleCat.hom_comp,
      ModuleCat.hom_id, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at e
    erw [e]
    rw [add_sub_cancel_right]
    exact add_mem (hK _ _ _ (hmin m x)) (hd' _ _)
  let S := Q.sc' (m - 1) m (m + 1)
  have cyc : ∀ x : G.X m, (π.f m).hom ((ψ.f m).hom x) ∈ LinearMap.ker S.g.hom := by
    intro x
    show (Q.d m (m + 1)).hom ((π.f m).hom ((ψ.f m).hom x)) = 0
    have e := ConcreteCategory.congr_hom ((ψ ≫ π).comm m (m + 1)) x
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at e
    erw [e]
    exact LinearMap.mem_ker.1 ((ker (m + 1)).symm ▸ map_augSub actG act ψ hψ (m + 1) (hmin m x))
  let θ : G.X m →ₗ[A] S.moduleCatLeftHomologyData.H :=
    (LinearMap.range S.moduleCatToCycles).mkQ ∘ₗ
      LinearMap.codRestrict (LinearMap.ker S.g.hom) ((π.f m).hom ∘ₗ (ψ.f m).hom) cyc
  have hθ : LinearMap.ker θ ≤ augSub G actG m := by
    intro x hx
    have hx' : LinearMap.codRestrict (LinearMap.ker S.g.hom) ((π.f m).hom ∘ₗ (ψ.f m).hom) cyc x ∈
        LinearMap.range S.moduleCatToCycles := (Submodule.Quotient.mk_eq_zero _).1 hx
    obtain ⟨w, hw⟩ := hx'
    obtain ⟨v, rfl⟩ := surj (m - 1) w
    have hw' : (Q.d (m - 1) m).hom ((π.f (m - 1)).hom v) = (π.f m).hom ((ψ.f m).hom x) := congrArg Subtype.val hw
    have e := ConcreteCategory.congr_hom (π.comm (m - 1) m) v
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
    have hv : (ψ.f m).hom x - (Y.d (m - 1) m).hom v ∈ augSub Y act m := by
      rw [← ker m, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hw'.symm.trans e
    have h1 := map_augSub act actG φ hφ m hv
    rw [map_sub] at h1
    have h3 : (φ.f m).hom ((Y.d (m - 1) m).hom v) ∈ augSub G actG m := by
      have e' := ConcreteCategory.congr_hom (φ.comm (m - 1) m) v
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e'
      exact e' ▸ hd' m _
    have h4 := sub_mem (add_mem h1 h3) (hid x)
    simpa using h4
  have iso : Q.homology m ≅ S.moduleCatLeftHomologyData.H :=
    Q.homologyIsoSc' (m - 1) m (m + 1) (CochainComplex.prev ℤ m) (CochainComplex.next ℤ m) ≪≫ S.moduleCatHomologyIso
  calc Module.length A (G.X m ⧸ augSub G actG m)
      ≤ Module.length A (G.X m ⧸ LinearMap.ker θ) :=
        Module.length_le_of_surjective _ (Submodule.factor_surjective hθ)
    _ ≤ Module.length A S.moduleCatLeftHomologyData.H :=
        Module.length_le_of_injective ((LinearMap.ker θ).liftQ θ le_rfl)
          (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    _ = Module.length A (Q.homology m) := iso.toLinearEquiv.length_eq.symm

theorem act_bas {G : ArtinAllFields.OperatorCalculus.Cx A} (actG : P → (G ⟶ G)) (actG_mul : ∀ q q', actG (q * q') = actG q ≫ actG q')
    {m : ℤ} {ι : Type} (bas : Module.Basis (ι × P) A (G.X m))
    (hb : ∀ j q, bas (j, q) = ((actG q).f m).hom (bas (j, 1))) (q : P) (j : ι) (r : P) :
    ((actG q).f m).hom (bas (j, r)) = bas (j, r * q) := by
  rw [hb j r, hb j (r * q), actG_mul]; rfl

theorem exists_embedding {G : ArtinAllFields.OperatorCalculus.Cx A} (actG : P → (G ⟶ G))
    (actG_mul : ∀ q q', actG (q * q') = actG q ≫ actG q')
    {m : ℤ} {ι : Type} (bas : Module.Basis (ι × P) A (G.X m))
    (hb : ∀ j q, bas (j, q) = ((actG q).f m).hom (bas (j, 1))) {n : ℕ}
    (hn : Module.length A (G.X m ⧸ augSub G actG m) ≤ n) : Nonempty (ι ↪ Fin n) := by
  have no : IsEmpty (Fin (n + 1) ↪ ι) := ⟨fun f => by
    let k := A ⧸ maximalIdeal A
    let ev : G.X m →ₗ[A] (Fin (n + 1) → k) :=
      bas.constr A fun x i => if f i = x.1 then 1 else 0
    have evb : ∀ j r, ev (bas (j, r)) = fun i => if f i = j then 1 else 0 := fun j r => bas.constr_basis A _ _
    have hle : augSub G actG m ≤ LinearMap.ker ev := by
      refine sup_le ?_ ?_
      · rw [Submodule.smul_le]
        intro a ha x _
        rw [LinearMap.mem_ker, map_smul]
        funext i
        obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (ev x i)
        show a • ev x i = 0
        rw [← hz]
        show Ideal.Quotient.mk (maximalIdeal A) (a * z) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ ha)
      · rw [Submodule.span_le]
        intro z hz
        simp only [Set.mem_iUnion, Set.mem_range] at hz
        obtain ⟨q, v, rfl⟩ := hz
        have hev : ev ∘ₗ ((actG q).f m).hom = ev := bas.ext fun x => by
          obtain ⟨j, r⟩ := x
          rw [LinearMap.comp_apply, act_bas actG actG_mul bas hb, evb, evb]
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact LinearMap.congr_fun hev v
    have hsurj : Function.Surjective ev := by
      intro c
      choose a ha using fun i => Ideal.Quotient.mk_surjective (c i)
      refine ⟨∑ i, a i • bas (f i, 1), ?_⟩
      funext i
      simp only [map_sum, map_smul, evb, Finset.sum_apply, Pi.smul_apply, f.injective.eq_iff, smul_ite, smul_zero]
      rw [Finset.sum_ite_eq Finset.univ i, if_pos (Finset.mem_univ _)]
      exact (Algebra.algebraMap_eq_smul_one (a i)).symm.trans (ha i)
    have : IsSimpleModule A k := isSimpleModule_iff_isCoatom.2 (IsLocalRing.maximalIdeal.isMaximal A).out
    have h := (Module.length_le_of_surjective ((augSub G actG m).liftQ ev hle) fun c => by
      obtain ⟨x, hx⟩ := hsurj c
      exact ⟨Submodule.Quotient.mk x, hx⟩).trans hn
    rw [Module.length_pi, Module.length_eq_one, mul_one, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
    exact absurd (Nat.cast_le.1 h) (Nat.not_succ_le_self n)⟩
  have : Finite ι := by
    by_contra hi
    have := not_finite_iff_infinite.1 hi
    exact no.false (Fin.valEmbedding.trans (Infinite.natEmbedding ι))
  have := Fintype.ofFinite ι
  refine Function.Embedding.nonempty_of_card_le ?_
  rw [Fintype.card_fin]
  by_contra hc
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (n + 1)) (β := ι) (by rw [Fintype.card_fin]; omega)
  exact no.false f

theorem exists_through {G : ArtinAllFields.OperatorCalculus.Cx A} (actG : P → (G ⟶ G))
    (actG_mul : ∀ q q', actG (q * q') = actG q ≫ actG q')
    {m : ℤ} {ι : Type} (bas : Module.Basis (ι × P) A (G.X m))
    (hb : ∀ j q, bas (j, q) = ((actG q).f m).hom (bas (j, 1))) {n : ℕ} (e : ι ↪ Fin n) :
    ∃ (s : G.X m ⟶ ModuleCat.of A (Fin n → P →₀ A)) (t : ModuleCat.of A (Fin n → P →₀ A) ⟶ G.X m),
      (∀ q, (actG q).f m ≫ s = s ≫ rmulFree A n q) ∧ (∀ q, rmulFree A n q ≫ t = t ≫ (actG q).f m) ∧ s ≫ t = 𝟙 _ := by
  let s : G.X m →ₗ[A] (Fin n → P →₀ A) := bas.constr A fun x => Pi.single (e x.1) (Finsupp.single x.2 1)
  let T : Fin n → P → G.X m := fun i r => if h : ∃ j, e j = i then bas (h.choose, r) else 0
  let t : (Fin n → P →₀ A) →ₗ[A] G.X m := ∑ i, (Finsupp.linearCombination A (T i)).comp (LinearMap.proj i)
  have sb : ∀ j r, s (bas (j, r)) = Pi.single (e j) (Finsupp.single r 1) := fun j r => bas.constr_basis A _ _
  have Te : ∀ j r, T (e j) r = bas (j, r) := fun j r => by
    have h : ∃ j', e j' = e j := ⟨j, rfl⟩
    simp only [T, dif_pos h, e.injective h.choose_spec]
  have rm : ∀ (q : P) (i : Fin n) (r : P), (rmulFree A n q).hom (Pi.single i (Finsupp.single r 1)) = Pi.single i (Finsupp.single (r * q) 1) := by
    intro q i r
    funext i'
    show Finsupp.mapDomain (· * q) ((Pi.single i (Finsupp.single r 1) : Fin n → P →₀ A) i') = _
    by_cases h : i' = i
    · subst h; simp [Finsupp.mapDomain_single]
    · simp [h]
  refine ⟨ModuleCat.ofHom s, ModuleCat.ofHom t, fun q => ?_, fun q => ?_, ?_⟩
  · refine ModuleCat.hom_ext (bas.ext fun x => ?_)
    obtain ⟨j, r⟩ := x
    show s (((actG q).f m).hom (bas (j, r))) = (rmulFree A n q).hom (s (bas (j, r)))
    rw [act_bas actG actG_mul bas hb, sb, sb, rm]
  · refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    show t ((rmulFree A n q).hom c) = ((actG q).f m).hom (t c)
    simp only [t, LinearMap.sum_apply, map_sum, LinearMap.comp_apply, LinearMap.proj_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show Finsupp.linearCombination A (T i) (Finsupp.mapDomain (· * q) (c i)) = _
    rw [Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination]
    congr 2
    funext r
    show T i (r * q) = ((actG q).f m).hom (T i r)
    by_cases h : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := h
      rw [Te, Te, act_bas actG actG_mul bas hb]
    · simp [T, h]
  · refine ModuleCat.hom_ext (bas.ext fun x => ?_)
    obtain ⟨j, r⟩ := x
    show t (s (bas (j, r))) = bas (j, r)
    rw [sb]
    simp only [t, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single (e j) (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [Te]

end ArtinAllFieldsProofs.MinimalComplexRank
