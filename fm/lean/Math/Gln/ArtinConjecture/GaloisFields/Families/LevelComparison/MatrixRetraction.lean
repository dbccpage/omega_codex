import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.MatrixComplexRingChange
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam Matrix
open HomologicalComplex (homologyMap)
noncomputable section
namespace ArtinGaloisProofs.ResCorHomologicalComparison
open ArtinGaloisProofs.CochainHomotopyLifting

section tr
variable {R : Type} [CommRing R] {P P' X : CochainComplex (ModuleCat.{0} R) ℕ}

theorem eff_tr {f : P ⟶ X} {e : X ⟶ X} {m : ℕ} (hinj : InjectiveOnCohomology f) (himg : CohomologyImageContained f e m) (a b : P ⟶ P)
    (ha : Hq (a ≫ f) (f ≫ e)) (hb : Hq (b ≫ a) (𝟙 P)) (hb' : Hq (a ≫ b) (𝟙 P)) (u : P' ⟶ P) (v : P ⟶ P')
    (huv : u ≫ v = 𝟙 _) (hvu : v ≫ u = 𝟙 _) (hP' : Nice P' m) : Eff (u ≫ f) e m := by
  have evu : ∀ j x, ev u j (ev v j x) = x := fun j x => by
    rw [← ev_comp, hvu]; rfl
  have evv : ∀ j x, ev v j (ev u j x) = x := fun j x => by
    rw [← ev_comp, huv]; rfl
  refine ⟨hP', fun i z hz hy => ?_, fun i hi x hx => ?_, u ≫ a ≫ v, u ≫ b ≫ v, ?_, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hinj i (ev u i z) (by rw [ev_d, hz, map_zero]) hy
    refine ⟨ev v (i - 1) q, ?_⟩
    rw [ev_d, hq, evv]
  · obtain ⟨z, y, hz, h⟩ := himg i hi x hx
    refine ⟨ev v i z, y, by rw [ev_d, hz, map_zero], ?_⟩
    rw [h, ev_comp, evu]
  · have e1 : (u ≫ a ≫ v) ≫ u ≫ f = u ≫ a ≫ f := by
      simp only [Category.assoc]; rw [reassoc_of% hvu]
    rw [e1]
    simpa using ha.whiskerL u
  · have e1 : (u ≫ b ≫ v) ≫ u ≫ a ≫ v = u ≫ (b ≫ a) ≫ v := by
      simp only [Category.assoc]; rw [reassoc_of% hvu]
    rw [e1]
    have := (hb.whiskerL u).whiskerR v
    simpa [huv] using this
  · have e1 : (u ≫ a ≫ v) ≫ u ≫ b ≫ v = u ≫ (a ≫ b) ≫ v := by
      simp only [Category.assoc]; rw [reassoc_of% hvu]
    rw [e1]
    have := (hb'.whiskerL u).whiskerR v
    simpa [huv] using this
end tr


theorem nice_matrixComplex_of_bounded {T : Type} [CommRing T] (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) T)
    (hd : ∀ i, d (i + 1) * d i = 0) {m : ℕ} (hm : ∀ i, m < i → rk i = 0) : Nice (toCC rk d hd) m := by
  refine ⟨fun j => ?_, fun j hj x => ?_⟩
  · change Module.Projective T (Fin (rk j) → T)
    infer_instance
  · funext a
    exact absurd (lt_of_lt_of_eq a.2 (hm j hj)) (Nat.not_lt_zero _)

theorem chain_map {A T : Type} [CommRing A] [CommRing T] (f : A →+* T) {rk : ℕ → ℕ}
    {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A} {t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A}
    (h : IsChain d t) : IsChain (fun i => (d i).map f) (fun i => (t i).map f) := by
  intro i; simp only [← Matrix.map_mul, h i]

theorem map_differential_sq_eq_zero {A T : Type} [CommRing A] [CommRing T] (f : A →+* T) {rk : ℕ → ℕ}
    {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A} (hd : ∀ i, d (i + 1) * d i = 0) :
    ∀ i, (d (i + 1)).map f * (d i).map f = 0 := by
  intro i; rw [← Matrix.map_mul, hd, Matrix.map_zero _ (map_zero f)]

theorem assemble_abs {S R : Type} [CommRing S] [CommRing R] {φ : S →+* R} (hφ : Function.Surjective φ) {m : ℕ}
    {P0S PnS : CochainComplex (ModuleCat.{0} S) ℕ} {P0 Pn X0 : CochainComplex (ModuleCat.{0} R) ℕ}
    {Xn : CochainComplex (ModuleCat.{0} S) ℕ}
    (F0 : P0S ⟶ (rsC φ).obj P0) (B0 : (rsC φ).obj P0 ⟶ P0S) (Fn : PnS ⟶ (rsC φ).obj Pn) (Bn : (rsC φ).obj Pn ⟶ PnS)
    (FB0 : F0 ≫ B0 = 𝟙 _) (BF0 : B0 ≫ F0 = 𝟙 _) (FBn : Fn ≫ Bn = 𝟙 _) (BFn : Bn ≫ Fn = 𝟙 _) (hN0 : Nice P0S m)
    (f0 : P0 ⟶ X0) (e0 : X0 ⟶ X0)
    (hinj0 : InjectiveOnCohomology f0) (himg0 : CohomologyImageContained f0 e0 m) (a0 b0 : P0 ⟶ P0)
    (ha0 : Hq (a0 ≫ f0) (f0 ≫ e0)) (hb0 : Hq (b0 ≫ a0) (𝟙 _)) (hb0' : Hq (a0 ≫ b0) (𝟙 _))
    (fn : PnS ⟶ Xn) (en : Xn ⟶ Xn) (hn : Eff fn en m)
    (res : (rsC φ).obj X0 ⟶ Xn) (cor : Xn ⟶ (rsC φ).obj X0)
    (hbij : ∀ (g : PnS ⟶ PnS) (r s : ℕ), Hq (g ≫ fn) (fn ≫ cor ≫ pw ((rsC φ).map e0) r ≫ res ≫ pw en (s + 1)) →
      ∀ i, Function.Bijective (homologyMap g i).hom)
    {Ω : Type} (oPnS : Ω → (PnS ⟶ PnS)) (oP0S : Ω → (P0S ⟶ P0S)) (oPn : Ω → (Pn ⟶ Pn)) (oP0 : Ω → (P0 ⟶ P0))
    (oXn : Ω → (Xn ⟶ Xn)) (oX0 : Ω → (X0 ⟶ X0))
    (opF0 : ∀ ω, oP0S ω ≫ F0 = F0 ≫ (rsC φ).map (oP0 ω)) (opFn : ∀ ω, oPnS ω ≫ Fn = Fn ≫ (rsC φ).map (oPn ω))
    (hPn : ∀ ω, Hq (oPnS ω ≫ fn) (fn ≫ oXn ω)) (hP0 : ∀ ω, Hq (oP0 ω ≫ f0) (f0 ≫ oX0 ω))
    (hres : ∀ ω, Hq (res ≫ oXn ω) ((rsC φ).map (oX0 ω) ≫ res))
    (hcor : ∀ ω, Hq (cor ≫ (rsC φ).map (oX0 ω)) (oXn ω ≫ cor))
    (hen : ∀ ω, en ≫ oXn ω = oXn ω ≫ en) (he0 : ∀ ω, e0 ≫ oX0 ω = oX0 ω ≫ e0) :
    ∃ (ι : Pn ⟶ P0) (π : P0 ⟶ Pn), Hq (ι ≫ π) (𝟙 _) ∧ ∀ ω, Hq (oPn ω ≫ ι) (ι ≫ oP0 ω) ∧ Hq (π ≫ oPn ω) (oP0 ω ≫ π) := by
  have opB : ∀ {A : CochainComplex (ModuleCat.{0} S) ℕ} {C : CochainComplex (ModuleCat.{0} R) ℕ}
      (F : A ⟶ (rsC φ).obj C) (Bk : (rsC φ).obj C ⟶ A) (_ : F ≫ Bk = 𝟙 _) (_ : Bk ≫ F = 𝟙 _) (oA : A ⟶ A) (oC : C ⟶ C),
      oA ≫ F = F ≫ (rsC φ).map oC → (rsC φ).map oC ≫ Bk = Bk ≫ oA := by
    intro A C F Bk hFB hBF oA oC h
    calc (rsC φ).map oC ≫ Bk = (Bk ≫ F) ≫ (rsC φ).map oC ≫ Bk := by rw [hBF, Category.id_comp]
      _ = Bk ≫ (F ≫ (rsC φ).map oC) ≫ Bk := by simp only [Category.assoc]
      _ = Bk ≫ (oA ≫ F) ≫ Bk := by rw [h]
      _ = Bk ≫ oA ≫ (F ≫ Bk) := by simp only [Category.assoc]
      _ = Bk ≫ oA := by rw [hFB, Category.comp_id]
  have E0 : Eff (F0 ≫ (rsC φ).map f0) ((rsC φ).map e0) m := by
    refine eff_tr (InjH.rs hinj0) (ImgH.rs himg0) ((rsC φ).map a0) ((rsC φ).map b0) ?_ ?_ ?_ F0 B0 FB0 BF0 hN0
    · simpa [CategoryTheory.Functor.map_comp] using ScalarRestrictionHomotopy.rs (f := φ) ha0
    · simpa [CategoryTheory.Functor.map_comp] using ScalarRestrictionHomotopy.rs (f := φ) hb0
    · simpa [CategoryTheory.Functor.map_comp] using ScalarRestrictionHomotopy.rs (f := φ) hb0'
  obtain ⟨ι', π', hιπ, hops⟩ := core hn E0 res cor hbij oPnS oP0S oXn (fun ω => (rsC φ).map (oX0 ω)) hPn
    (fun ω => by
      have h1 := (ScalarRestrictionHomotopy.rs (f := φ) (hP0 ω)).whiskerL F0
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h1
      rw [← Category.assoc, opF0 ω]
      simpa using h1) hres hcor hen
    (fun ω => by rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, he0 ω])
  refine ⟨unrestrictScalarsHom hφ (Bn ≫ ι' ≫ F0), unrestrictScalarsHom hφ (B0 ≫ π' ≫ Fn), ?_, fun ω => ⟨?_, ?_⟩⟩
  · refine ScalarRestrictionHomotopy.of_restrictScalars₂ hφ ?_
    rw [CategoryTheory.Functor.map_comp, restrictScalars_map_unrestrictScalarsHom, restrictScalars_map_unrestrictScalarsHom, CategoryTheory.Functor.map_id]
    have e1 : (Bn ≫ ι' ≫ F0) ≫ B0 ≫ π' ≫ Fn = Bn ≫ (ι' ≫ π') ≫ Fn := by
      simp only [Category.assoc]; rw [reassoc_of% FB0]
    rw [e1, ← BFn]
    simpa using (hιπ.whiskerL Bn).whiskerR Fn
  · refine ScalarRestrictionHomotopy.of_restrictScalars₂ hφ ?_
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, restrictScalars_map_unrestrictScalarsHom, ← Category.assoc, opB Fn Bn FBn BFn _ _ (opFn ω)]
    have := ((hops ω).1.whiskerL Bn).whiskerR F0
    simp only [Category.assoc] at this ⊢
    rw [opF0 ω] at this
    exact this
  · refine ScalarRestrictionHomotopy.of_restrictScalars₂ hφ ?_
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, restrictScalars_map_unrestrictScalarsHom]
    have e1 : (B0 ≫ π' ≫ Fn) ≫ (rsC φ).map (oPn ω) = B0 ≫ (π' ≫ oPnS ω) ≫ Fn := by
      simp only [Category.assoc]; rw [opFn ω]
    have e2 : (rsC φ).map (oP0 ω) ≫ B0 ≫ π' ≫ Fn = B0 ≫ (oP0S ω ≫ π') ≫ Fn := by
      rw [← Category.assoc, opB F0 B0 FB0 BF0 _ _ (opF0 ω)]; simp only [Category.assoc]
    rw [e1, e2]
    exact ((hops ω).2.whiskerL B0).whiskerR Fn
end ArtinGaloisProofs.ResCorHomologicalComparison
