import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.RetractData.HomotopyTransport
noncomputable section
namespace ArtinSoluble.L.PatchedFamilies.OrdinarySummand
open CategoryTheory ArtinGaloisProofs.CochainHomotopyLifting ArtinGaloisProofs.RetractFromCohomologyInjection
open HomologicalComplex (homologyMap)
variable {R : Type} [CommRing R] {P X Y : CochainComplex (ModuleCat.{0} R) ℕ} {M : ℕ}

variable (R) in
abbrev ho := HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℕ)

theorem homotopic_iff_map_eq {f g : P ⟶ X} : Hq f g ↔ (ho R).map f = (ho R).map g :=
  ⟨fun h => HomotopyCategory.eq_of_homotopy _ _ (ArtinGaloisProofs.RetractFromCohomologyInjection.ElementHomotopy.homotopy h).some,
    fun h => Hq.of_homotopy (HomotopyCategory.homotopyOfEq _ _ h)⟩

theorem homotopyQuotient_map_pow (e : X ⟶ X) : ∀ r, (ho R).map (pw e r) = (End.of ((ho R).map e) ^ r : End _)
  | 0 => (ho R).map_id _
  | r + 1 => by rw [pw, Functor.map_comp, homotopyQuotient_map_pow e r, pow_succ']; rfl

theorem pw_comp_comm_of_comm {e t : X ⟶ X} (h : e ≫ t = t ≫ e) : ∀ r, pw e r ≫ t = t ≫ pw e r
  | 0 => by simp [pw]
  | r + 1 => by rw [pw, Category.assoc, h, reassoc_of% (pw_comp_comm_of_comm h r)]

theorem exists_pow_homotopic_idempotent (hY : Finite (Y ⟶ Y)) (eqv : HomotopyEquiv X Y) (e : X ⟶ X) :
    ∃ N, 0 < N ∧ Hq (pw e N ≫ pw e N) (pw e N) := by
  have : Finite (End ((ho R).obj Y)) := Finite.of_surjective _ ((ho R).map_surjective (X := Y) (Y := Y))
  have : Finite (End ((ho R).obj X)) := Finite.of_injective _ (HomotopyCategory.isoOfHomotopyEquiv eqv).conj.injective
  obtain ⟨N, h0, h⟩ := exists_idem (End.of ((ho R).map e))
  exact ⟨N, h0, by rw [homotopic_iff_map_eq, Functor.map_comp, homotopyQuotient_map_pow]; exact h⟩

theorem exists_split (hP : Nice P M) (hY : Nice Y M) (hfin : Finite (Y ⟶ Y)) (eqv : HomotopyEquiv X Y)
    (f : P ⟶ X) (e : X ⟶ X) (hinj : ∀ i, Function.Injective (homologyMap f i).hom)
    (hr : ∀ i, i ≤ M → LinearMap.range (hm e i) ≤ LinearMap.range (homologyMap f i).hom)
    (hfix : ∀ i, i ≤ M → ∀ x ∈ LinearMap.range (homologyMap f i).hom, hm e i x = x) :
    ∃ (N : ℕ) (i : P ⟶ X) (r : X ⟶ P), i = f ≫ pw e N ∧ (∀ q, homologyMap i q = homologyMap f q) ∧
      Hq (i ≫ r) (𝟙 P) ∧ Hq (r ≫ i) (pw e N) := by
  obtain ⟨N, h0, hE⟩ := exists_pow_homotopic_idempotent hfin eqv e
  refine ⟨N, f ≫ pw e N, ?_⟩
  have hfix' : ∀ i, i ≤ M → ∀ x ∈ LinearMap.range (homologyMap f i).hom, hm (pw e N) i x = x :=
    fun i hi x hx => by rw [hm_pw_eq_pow]; exact pow_fix _ _ (hfix i hi x hx) _
  have hr' : ∀ i, i ≤ M → LinearMap.range (hm (pw e N) i) ≤ LinearMap.range (homologyMap f i).hom := by
    rintro i hi _ ⟨x, rfl⟩
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    rw [hm_pw_eq_pow, pow_succ']
    exact hr i hi ⟨_, rfl⟩
  generalize pw e N = E at *
  have hH : ∀ q, homologyMap (f ≫ E) q = homologyMap f q := fun q => by
    ext x
    by_cases hq : q ≤ M
    · rw [HomologicalComplex.homologyMap_comp]; exact hfix' q hq _ ⟨x, rfl⟩
    · rw [hom_zero hP (not_le.1 hq) x, map_zero, map_zero]
  have hl : Hq (𝟙 P ≫ f ≫ E) ((f ≫ E) ≫ E) := by simpa using hE.symm.whiskerL f
  have E1 : Eff (f ≫ E) E M := eff_of hP (by simpa only [hH] using hinj) (by simpa only [hH] using hr')
    (by simpa only [hH] using hfix') ⟨_, hl⟩
  obtain ⟨g, r, hg⟩ := exists_lift hl E1.2.1 E1.2.2.1 hY.1 hY.2 (eqv.inv ≫ E)
  have hp : ∀ r, Hq (E ≫ pw E r) E := fun r => by
    induction r with
    | zero => simpa [pw] using Hq.rfl' E
    | succ r ih => simpa [pw] using (ih.whiskerR E).trans hE
  have hri : Hq ((eqv.hom ≫ g) ≫ f ≫ E) E := by
    have h1 := hg.symm.whiskerL eqv.hom
    have h2 := (Hq.of_homotopy eqv.homotopyHomInvId).whiskerR (E ≫ pw E r)
    simp only [Category.assoc, Category.id_comp] at h1 h2 ⊢
    exact (h1.trans h2).trans (hp r)
  refine ⟨eqv.hom ≫ g, rfl, hH, E1.unique hP ?_, hri⟩
  simpa using (hri.whiskerL (f ≫ E)).trans hl.symm

theorem exists_inv (hP : Nice P M) (hfin : Finite (Y ⟶ Y)) (eqv : HomotopyEquiv X Y) {i : P ⟶ X} {u : P ⟶ P}
    {t : X ⟶ X} (hinj : ∀ q, Function.Injective (homologyMap i q).hom) (h : Hq (u ≫ i) (i ≫ t))
    (ht : ∀ q, LinearMap.range (homologyMap i q).hom ≤ ArtinGalois.Fam.fittingInvertiblePart (hm t q)) :
    ∃ v, Hq (u ≫ v) (𝟙 P) ∧ Hq (v ≫ u) (𝟙 P) := by
  obtain ⟨N, h0, hE⟩ := exists_pow_homotopic_idempotent hfin eqv t
  obtain ⟨b, h1, h2⟩ := two_inv hP (pw u N) fun q => by
    refine LinearMap.ext fun x => hinj q ?_
    have a1 := LinearMap.congr_fun ((elementwiseHomotopic_pow_comm h N).homology q) x
    obtain ⟨y, hy⟩ := (Submodule.mem_iInf _).1 (ht q ⟨x, rfl⟩) N
    have a2 := LinearMap.congr_fun (hE.homology q) y
    rw [← hm_pw_eq_pow] at hy
    simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at a1 a2
    rw [a1, LinearMap.id_apply, ← hy, a2]
  rw [homotopic_iff_map_eq, Functor.map_comp, CategoryTheory.Functor.map_id, homotopyQuotient_map_pow] at h1 h2
  have : IsUnit (End.of ((ho R).map u) ^ N) := isUnit_iff_exists.2 ⟨(ho R).map b, h1, h2⟩
  obtain ⟨v, h1, h2⟩ := isUnit_iff_exists.1 ((isUnit_pow_iff h0.ne').1 this)
  obtain ⟨v, rfl⟩ := (ho R).map_surjective v
  exact ⟨v, homotopic_iff_map_eq.2 h2, homotopic_iff_map_eq.2 h1⟩

theorem exists_ret {ι κ : Type} [Finite ι] [Finite κ] (hP : Nice P M) (hY : Nice Y M) (hfin : ∀ j, Finite (Y.X j))
    (hH : ∀ q, Finite (X.homology q)) (eqv : HomotopyEquiv X Y) (U : ι → (X ⟶ X)) (N : κ → (X ⟶ X)) (f : P ⟶ X)
    (hf : ∀ q, Function.Injective (homologyMap f q).hom ∧
      LinearMap.range (homologyMap f q).hom = ArtinGalois.Fam.InvertibleNilpotentSummand X ι κ U N q)
    (hc : ∀ u v, Sum.elim U N u ≫ Sum.elim U N v = Sum.elim U N v ≫ Sum.elim U N u) :
    ∃ (i : P ⟶ X) (r : X ⟶ P), Hq (i ≫ r) (𝟙 P) ∧ ∀ t, (∀ u, Sum.elim U N u ≫ t = t ≫ Sum.elim U N u) →
      (∀ a, Hq (a ≫ f) (f ≫ t) → Hq (a ≫ i) (i ≫ t)) ∧
      ∀ j, (∀ q, ArtinGalois.Fam.fittingInvertiblePart (hm t q) = ArtinGalois.Fam.fittingInvertiblePart (hm (U j) q)) →
        ∃ u v, Hq (u ≫ v) (𝟙 P) ∧ Hq (v ≫ u) (𝟙 P) ∧ Hq (u ≫ i) (i ≫ t) := by
  have := Fintype.ofFinite (ι ⊕ κ)
  obtain ⟨e, he, hproj⟩ := exists_proj (Sum.elim (fun _ => true) (fun _ => false)) (Sum.elim U N) M (fun i _ => hH i)
    (fun i _ u v => by rw [commute_iff_eq, ← cohomologyEnd_comp₂, ← cohomologyEnd_comp₂, hc])
    (fun e => ∀ t, (∀ u, Sum.elim U N u ≫ t = t ≫ Sum.elim U N u) → e ≫ t = t ≫ e) (fun t _ => by simp)
    (fun a b ha hb t h => by rw [Category.assoc, hb t h, reassoc_of% (ha t h)])
    (fun a b ha hb t h => by rw [Preadditive.sub_comp, Preadditive.comp_sub, ha t h, hb t h]) (fun u t h => h u)
  have r1 := fun i => (hf i).2.trans (part3_eq _ _ i)
  obtain ⟨n, i, r, hi, hq, hir, hri⟩ := exists_split hP hY (finite_end hY hfin) eqv f e (fun i => (hf i).1)
    (fun i hi => (r1 i).symm ▸ (hproj i hi).1) (fun i hi x hx => (hproj i hi).2 x ((r1 i) ▸ hx))
  refine ⟨i, r, hir, fun t ht => ?_⟩
  have hE := pw_comp_comm_of_comm (he t ht) n
  refine ⟨fun a ha => ?_, fun j hj => ?_⟩
  · simpa only [hi, Category.assoc, hE] using ha.whiskerR (pw e n)
  · have hu : Hq ((i ≫ t ≫ r) ≫ i) (i ≫ t) := by
      have h1 := hri.whiskerL (i ≫ t)
      have h2 := (hri.symm.whiskerL i).whiskerR t
      have h3 := hir.whiskerR (i ≫ t)
      simp only [Category.assoc, Category.id_comp, hE] at h1 h2 h3 ⊢
      exact (h1.trans h2).trans h3
    obtain ⟨v, h1, h2⟩ := exists_inv hP (finite_end hY hfin) eqv (fun q => by rw [hq]; exact (hf q).1) hu fun q => by
      rw [hq, (hf q).2, hj]; exact inf_le_left.trans (iInf_le _ j)
    exact ⟨_, v, h1, h2, hu⟩

end ArtinSoluble.L.PatchedFamilies.OrdinarySummand
