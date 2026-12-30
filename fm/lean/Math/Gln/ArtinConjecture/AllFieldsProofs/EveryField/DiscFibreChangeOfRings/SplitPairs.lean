import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DiscFibreChangeOfRings.Lemmas
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DiscFibreChangeOfRings.ListPolynomials
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LetterPolynomialDefs

noncomputable section

namespace ArtinAllFieldsProofs.DiscComplexOperators
open CategoryTheory _root_.ArtinAllFields ArtinAllFields.Cx ArtinAllFields.EF.BlockStep₂ HomologicalComplex

section
variable {A A' : Type} [CommRing A] [CommRing A']

theorem map_split (G : ModuleCat.{0} A ⥤ ModuleCat.{0} A') [G.Additive] {X Y Z : ArtinAllFields.OperatorCalculus.Cx A} {f : X ⟶ Y} {g : Y ⟶ Z} (h : CyclicPatchedModules.IsSplit f g) :
    CyclicPatchedModules.IsSplit ((G.mapHomologicalComplex _).map f) ((G.mapHomologicalComplex _).map g) := by
  refine ⟨by rw [← Functor.map_comp, h.1, Functor.map_zero], fun i => ?_⟩
  obtain ⟨r, s, a, b, c⟩ := h.2 i
  refine ⟨G.map r, G.map s, ?_, ?_, ?_⟩
  · show G.map (f.f i) ≫ G.map r = _
    rw [← G.map_comp, a, G.map_id]; rfl
  · show G.map s ≫ G.map (g.f i) = _
    rw [← G.map_comp, b, G.map_id]; rfl
  · show G.map r ≫ G.map (f.f i) + G.map (g.f i) ≫ G.map s = _
    rw [← G.map_comp, ← G.map_comp, ← G.map_add, c, G.map_id]; rfl

theorem homologyMap_ker {Y Z Q : ArtinAllFields.OperatorCalculus.Cx A} {i : Y ⟶ Z} {g : Z ⟶ Q} (sp : CyclicPatchedModules.IsSplit i g) {t : Y ⟶ Y} {t' : Z ⟶ Z} (h : t ≫ i = i ≫ t') (k : ℤ)
    (hyp : ∀ v, (g.f k).hom v = 0 → (Z.d k (k + 1)).hom v = 0 → ∃ u, (g.f (k - 1)).hom u = 0 ∧ (Z.d (k - 1) k).hom u = (t'.f k).hom v) :
    homologyMap t k = 0 := by
  refine homologyMap_zero t k fun v hv => ?_
  have gi (j x) : (g.f j).hom ((i.f j).hom x) = 0 := LinearMap.congr_fun (congrArg (fun φ : Y ⟶ Q => (φ.f j).hom) sp.1) x
  have di (a b x) : (Z.d a b).hom ((i.f a).hom x) = (i.f b).hom ((Y.d a b).hom x) := congr($(i.comm a b).hom x)
  obtain ⟨u, gu, du⟩ := hyp _ (gi k v) (by rw [di, hv, map_zero])
  obtain ⟨r, s, ri, -, tot⟩ := sp.2 (k - 1)
  obtain ⟨r', -, ri', -, -⟩ := sp.2 k
  have eu : (i.f (k - 1)).hom (r.hom u) = u := by
    have := congr($(tot).hom u)
    simpa [gu] using this
  refine ⟨r.hom u, ?_⟩
  have inj : Function.Injective (i.f k).hom := Function.LeftInverse.injective (g := r'.hom) fun x => congr($(ri').hom x)
  apply inj
  rw [← di, eu, du]
  exact (LinearMap.congr_fun (congrArg (fun φ : Y ⟶ Z => (φ.f k).hom) h) v).symm

theorem map_evalListPolynomial {ι : Type*} {R S T : Type*} [CommRing R] [CommRing T] {𝔄 𝔄' : Type*} [CommRing S] [Ring 𝔄] [Ring 𝔄'] [Algebra S 𝔄] [Algebra T 𝔄']
    (φ : 𝔄 →+* 𝔄') (c : R → S) (d : R → T) (h : ∀ a x, φ (c a • x) = d a • φ x) (v : ι → 𝔄) (P : List ι →₀ R) : φ (evalWords c v P) = evalWords d (φ ∘ v) P := by
  unfold evalWords
  rw [map_finsuppSum]
  exact Finsupp.sum_congr fun w _ => by rw [h, map_list_prod, List.map_map]

theorem map_evalLinearCombination {ι : Type*} {R S T : Type*} [CommRing R] [CommRing T] {𝔄 𝔄' : Type*} [CommRing S] [Ring 𝔄] [Ring 𝔄'] [Algebra S 𝔄] [Algebra T 𝔄']
    (φ : 𝔄 →+* 𝔄') (c : R → S) (d : R → T) (h : ∀ a x, φ (c a • x) = d a • φ x) (v : ι → 𝔄) (P : ι →₀ R) : φ (evalLetters c v P) = evalLetters d (φ ∘ v) P := by
  unfold evalLetters
  rw [map_finsuppSum]
  exact Finsupp.sum_congr fun w _ => h _ _

theorem exists_clear {ι : Type*} {R L : Type*} [CommRing R] [IsDomain R] [Field L] [Algebra R L] [IsFractionRing R L] (w : ι →₀ L) :
    ∃ (w₀ : ι →₀ R) (c : L), c ≠ 0 ∧ w₀.mapRange (algebraMap R L) (map_zero _) = c • w := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) w.support w
  choose! r hr using hb
  refine ⟨Finsupp.onFinset w.support (fun i => if i ∈ w.support then r i else 0) (fun i h => by by_contra n; exact h (if_neg n)), algebraMap R L b,
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2, Finsupp.ext fun i => ?_⟩
  simp only [Finsupp.mapRange_apply, Finsupp.onFinset_apply, Finsupp.smul_apply, smul_eq_mul]
  split_ifs with m
  · rw [hr i m, Algebra.smul_def]
  · simp [Finsupp.notMem_support_iff.1 m]

theorem nilpotent_conj {Y Z : ArtinAllFields.OperatorCalculus.Cx A} (e : Y ≅ Z) (f : Y ⟶ Y) (k : ℤ) (h : IsNilpotent (homologyMap f k).hom) :
    IsNilpotent (homologyMap (e.inv ≫ f ≫ e.hom) k).hom := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m + 1, ?_⟩
  let a := (homologyMap e.hom k).hom
  let b := (homologyMap e.inv k).hom
  have ba : b ∘ₗ a = LinearMap.id := by
    rw [← ModuleCat.hom_comp, ← homologyMap_comp, e.hom_inv_id, homologyMap_id]; rfl
  rw [homologyMap_comp, homologyMap_comp, ModuleCat.hom_comp, ModuleCat.hom_comp]
  have key : ∀ j : ℕ, ((a ∘ₗ (homologyMap f k).hom) ∘ₗ b) ^ (j + 1) = (a ∘ₗ (homologyMap f k).hom ^ (j + 1)) ∘ₗ b := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ih, Module.End.mul_eq_comp]
      ext x
      simp only [LinearMap.comp_apply]
      rw [show b (a ((homologyMap f k).hom (b x))) = (homologyMap f k).hom (b x) from LinearMap.congr_fun ba _]
      rw [pow_succ ((homologyMap f k).hom) (j + 1)]; rfl
  exact (key m).trans (by rw [pow_succ, hm, zero_mul, LinearMap.comp_zero, LinearMap.zero_comp])

theorem nilpotent_smul {Y : ArtinAllFields.OperatorCalculus.Cx A} {u : A} (hu : IsUnit u) (f : Y ⟶ Y) (k : ℤ) (h : IsNilpotent (homologyMap (u • f) k).hom) :
    IsNilpotent (homologyMap f k).hom := by
  obtain ⟨m, hm⟩ := h
  rw [show homologyMap (u • f) k = u • homologyMap f k from ShortComplex.homologyMap_smul ((shortComplexFunctor _ _ k).map f) u, ModuleCat.hom_smul, smul_pow] at hm
  exact ⟨m, (hu.pow m).smul_eq_zero.1 hm⟩

end
end ArtinAllFieldsProofs.DiscComplexOperators
