import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.SummandOverLocalRing
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentSummand.ImageComplex
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentSummand.IdempotentExistence
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam
open HomologicalComplex (homologyMap)
noncomputable section
namespace ArtinGaloisProofs.CommutingIdempotentAlgebra

def lin' {R : Type} [CommRing R] {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R}
    {dd : ∀ i, d (i + 1) * d i = 0} (φ : toCC rk d dd ⟶ toCC rk d dd) (i : ℕ) :
    (Fin (rk i) → R) →ₗ[R] (Fin (rk i) → R) := (φ.f i).hom

theorem finite_hom {R : Type} [CommRing R] [Finite R] (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R)
    (dd : ∀ i, d (i + 1) * d i = 0) (m : ℕ) (hm : ∀ i, m < i → rk i = 0) :
    Finite (toCC rk d dd ⟶ toCC rk d dd) := by
  refine Finite.of_injective (fun φ : toCC rk d dd ⟶ toCC rk d dd =>
    fun (i : Fin (m + 1)) => ⇑(lin' φ i)) ?_
  intro φ ψ hφ
  ext i v
  by_cases hi : i ≤ m
  · exact congrFun (congrFun hφ ⟨i, by omega⟩) v
  · have h0 : rk i = 0 := hm i (by omega)
    have : Subsingleton (Fin (rk i) → R) := by rw [h0]; infer_instance
    exact Subsingleton.elim (α := Fin (rk i) → R) _ _

theorem finite_end {R : Type} [CommRing R] {C X : CochainComplex (ModuleCat.{0} R) ℕ} (h : HomotopyEquiv C X)
    (hC : Finite (C ⟶ C)) : Finite (End ((HomotopyQuotientFunctor₂ R).obj X)) := by
  refine Finite.of_surjective (fun c : C ⟶ C => ((HomotopyQuotientFunctor₂ R).map (h.inv ≫ c ≫ h.hom) : End ((HomotopyQuotientFunctor₂ R).obj X))) fun y => ?_
  obtain ⟨y0, rfl⟩ := (HomotopyQuotientFunctor₂ R).map_surjective y
  refine ⟨h.hom ≫ y0 ≫ h.inv, ?_⟩
  have e : (HomotopyQuotientFunctor₂ R).map h.inv ≫ (HomotopyQuotientFunctor₂ R).map h.hom = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, HomotopyCategory.eq_of_homotopy _ _ h.homotopyInvHomId, CategoryTheory.Functor.map_id]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% e, e, Category.comp_id]

theorem main : SumAlgL := by
  unfold SumAlgL
  intro R _ _ hA X rk d dd ⟨m, hm⟩ ⟨h⟩ ι κ Ω Uops Nops opX hc hop
  have hCf := finite_hom rk d dd m hm
  have hK := finite_end h hCf
  obtain ⟨e, he, hopc, hpart⟩ := exists_e X hK ι κ Ω Uops Nops opX hc hop
  have hee : (HomotopyQuotientFunctor₂ R).map e ≫ (HomotopyQuotientFunctor₂ R).map e = (HomotopyQuotientFunctor₂ R).map e := he
  have hba : (HomotopyQuotientFunctor₂ R).map h.inv ≫ (HomotopyQuotientFunctor₂ R).map h.hom = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, HomotopyCategory.eq_of_homotopy _ _ h.homotopyInvHomId, CategoryTheory.Functor.map_id]
  have hab : (HomotopyQuotientFunctor₂ R).map h.hom ≫ (HomotopyQuotientFunctor₂ R).map h.inv = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, HomotopyCategory.eq_of_homotopy _ _ h.homotopyHomInvId, CategoryTheory.Functor.map_id]
  let x : End (toCC rk d dd) := h.hom ≫ e ≫ h.inv
  have : Finite (End (toCC rk d dd)) := hCf
  obtain ⟨M, hM0, hM⟩ := ArtinGaloisProofs.CochainHomotopyLifting.exists_idem x
  let E : toCC rk d dd ⟶ toCC rk d dd := x ^ M
  have hE : E ≫ E = E := hM
  have hpow : ∀ k, qR _ x ^ (k + 1) = (HomotopyQuotientFunctor₂ R).map h.hom ≫ (HomotopyQuotientFunctor₂ R).map e ≫ (HomotopyQuotientFunctor₂ R).map h.inv := by
    intro k
    induction k with
    | zero =>
      rw [zero_add, pow_one]
      show (HomotopyQuotientFunctor₂ R).map (h.hom ≫ e ≫ h.inv) = _
      simp only [CategoryTheory.Functor.map_comp]
    | succ k ih =>
      rw [pow_succ, End.mul_def, ih]
      show (HomotopyQuotientFunctor₂ R).map (h.hom ≫ e ≫ h.inv) ≫ _ = _
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      rw [reassoc_of% hba, reassoc_of% hee]
  have hQE : (HomotopyQuotientFunctor₂ R).map (h.inv ≫ E ≫ h.hom) = (HomotopyQuotientFunctor₂ R).map e := by
    have h1 : (HomotopyQuotientFunctor₂ R).map E = qR _ x ^ M := map_pow (qR _) x M
    have hM1 : M = (M - 1) + 1 := by omega
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, h1, hM1, hpow (M - 1)]
    simp only [Category.assoc]
    rw [reassoc_of% hba, hba, Category.comp_id]
  have hP : ∀ i, Module.Projective R ((toCC rk d dd).X i) := fun i =>
    (inferInstance : Module.Projective R (Fin (rk i) → R))
  have hF : ∀ i, Module.Finite R ((toCC rk d dd).X i) := fun i =>
    (inferInstance : Module.Finite R (Fin (rk i) → R))
  have hm' : ∀ i, m < i → Subsingleton ((toCC rk d dd).X i) := fun i hi => by
    have h0 := hm i hi
    show Subsingleton (Fin (rk i) → R)
    rw [h0]; infer_instance
  obtain ⟨r, d', dd', hr, f0, g0, hfg, hgf⟩ := split_mat hA (toCC rk d dd) hP hF m hm' E hE
  let f : toCC r d' dd' ⟶ X := f0 ≫ h.hom
  let g : X ⟶ toCC r d' dd' := h.inv ≫ g0
  have hQfg : (HomotopyQuotientFunctor₂ R).map (f ≫ g) = (HomotopyQuotientFunctor₂ R).map (𝟙 _) := by
    show (HomotopyQuotientFunctor₂ R).map (f0 ≫ h.hom ≫ h.inv ≫ g0) = _
    simp only [CategoryTheory.Functor.map_comp]
    rw [reassoc_of% hab, ← CategoryTheory.Functor.map_comp, hfg]
  have hQgf : (HomotopyQuotientFunctor₂ R).map (g ≫ f) = (HomotopyQuotientFunctor₂ R).map e := by
    have : g ≫ f = h.inv ≫ E ≫ h.hom := by
      show h.inv ≫ g0 ≫ f0 ≫ h.hom = _
      rw [← Category.assoc g0, hgf]
    rw [this, hQE]
  choose t ht hteq using fun ω => toCCHom_of (f ≫ opX ω ≫ g)
  refine ⟨r, d', dd', hr, t, ht, ?_⟩
  have h1 : ∀ i, ∀ a, (homologyMap g i).hom ((homologyMap f i).hom a) = a := fun i a => by
    have h1 := hom_eq_of_q hQfg i
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at h1
    have := congrArg (fun u => u.hom a) h1
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply] using this
  refine ⟨f, fun i => ⟨?_, ?_⟩, fun ω => ?_⟩
  · exact Function.LeftInverse.injective (g := (homologyMap g i).hom) (h1 i)
  · rw [hpart i]
    have h2 := hom_eq_of_q hQgf i
    rw [HomologicalComplex.homologyMap_comp] at h2
    have h3 : hR X i e = (homologyMap f i).hom ∘ₗ (homologyMap g i).hom := by
      show (homologyMap e i).hom = _
      rw [← h2]
      rfl
    rw [h3, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun a => ⟨_, h1 i a⟩)]
  · refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
    beta_reduce
    rw [hteq ω]
    have hgf' : (HomotopyQuotientFunctor₂ R).map g ≫ (HomotopyQuotientFunctor₂ R).map f = (HomotopyQuotientFunctor₂ R).map e := by rw [← CategoryTheory.Functor.map_comp]; exact hQgf
    have hfe : (HomotopyQuotientFunctor₂ R).map f ≫ (HomotopyQuotientFunctor₂ R).map e = (HomotopyQuotientFunctor₂ R).map f := by
      rw [← hgf', ← Category.assoc, ← CategoryTheory.Functor.map_comp, hQfg, CategoryTheory.Functor.map_id, Category.id_comp]
    have hopc' : (HomotopyQuotientFunctor₂ R).map (opX ω) ≫ (HomotopyQuotientFunctor₂ R).map e = (HomotopyQuotientFunctor₂ R).map e ≫ (HomotopyQuotientFunctor₂ R).map (opX ω) := hopc ω
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [hgf', hopc', reassoc_of% hfe]

end ArtinGaloisProofs.CommutingIdempotentAlgebra

theorem ArtinGalois.Fam.sumAlgL_holds : ArtinGalois.Fam.SumAlgL := ArtinGaloisProofs.CommutingIdempotentAlgebra.main
