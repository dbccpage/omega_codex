import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.IntegralFunctions
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.KoszulRetracts.KoszulComplex
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open CategoryTheory
open RankInduction₂ (Vec)
open ArtinAllFields.OperatorCalculus (Htpy)
variable {R k L : Type} [CommRing R] [Field k] {j : ℤ}

theorem htpy_iff {Y Y' : ArtinAllFields.OperatorCalculus.Cx R} {f g : Y ⟶ Y'} : Htpy f g ↔ (HomotopyCategory.quotient _ _).map f = (HomotopyCategory.quotient _ _).map g :=
  ⟨fun h => HomotopyCategory.eq_of_homotopy _ _ h.some, fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩⟩

theorem val_htpy {Y : ArtinAllFields.OperatorCalculus.Cx R} (c : Vec Y j) {f g : Y ⟶ Y} {t : R} (h : Htpy f (t • g)) : c.val f = t * c.val g := by
  have co (x) : c.ℓ ((Y.d (j - 1) j).hom x) = 0 := LinearMap.congr_fun c.cocyc x
  have := h.some.comm j
  rw [dNext_eq (i' := j + 1) _ rfl, prevD_eq (j' := j - 1) _ (by simp)] at this
  simpa [c.cyc, co, Vec.val] using congrArg (fun f => c.ℓ (f.hom c.v)) this

theorem kos_vec {m} {r : Fin m → k} (z : ∀ i, r i = 0) : Nonempty (Vec (kosLine r j) j) := by
  have h := ScalarKoszulComplex.choose_le_rank (L := k) (j := j) m 0
  rw [Nat.cast_zero, sub_zero, show List.replicate m (0 : k) = Finset.univ.toList.map r by simp [show r = _ from funext z], ← ScalarKoszulComplex.kosLine_eq] at h
  generalize kosLine r j = Y at h
  have : ¬ Y.ExactAt j := fun e => by
    have := ModuleCat.subsingleton_of_isZero e.isZero_homology
    simp [rank_subsingleton'] at h
  rw [Y.exactAt_iff' (j - 1) j (j + 1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff] at this
  obtain ⟨x, z, n⟩ : ∃ x, ∃ _ : (Y.d j (j + 1)).hom x = 0, x ∉ LinearMap.range (Y.d (j - 1) j).hom := not_forall₂.1 this
  obtain ⟨ℓ, ne, le⟩ := Submodule.exists_le_ker_of_notMem n
  exact ⟨(ℓ x)⁻¹ • x, ℓ, by simp [z], LinearMap.range_le_ker_iff.1 le, by simp [ne]⟩

theorem retract_of_homotopyEquiv {P Y Y' : ArtinAllFields.OperatorCalculus.Cx R} {E : Type*} {B : Type} [CommRing B] {a : L → (Y ⟶ Y)} {b : E → (Y' ⟶ Y')} {z : L → E} {e : L →₀ B} {γ : B →+* R}
    (c : HomotopyEquiv Y Y') (ca : ∀ l, a l ≫ c.hom = c.hom ≫ b (z l)) {ι : P ⟶ Y'} {π} (h : Htpy (ι ≫ π) (𝟙 _)) (k : Htpy (π ≫ ι) ((e.mapDomain z).sum fun T x => γ x • b T)) :
    ∃ (ι : P ⟶ Y) (π : _ ⟶ _), Htpy (ι ≫ π) (𝟙 _) ∧ Htpy (π ≫ ι) (e.sum fun l x => γ x • a l) := by
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])] at k
  refine ⟨ι ≫ c.inv, c.hom ≫ π, ⟨((c.homotopyInvHomId.compRightId π).compLeft ι).trans h.some⟩,
    ⟨((k.some.compLeft c.hom).compRight c.inv).trans (.trans (.ofEq ?_) (c.homotopyHomInvId.compLeftId _))⟩⟩
  simp only [Finsupp.sum, Preadditive.comp_sum, Preadditive.sum_comp, ← Category.assoc]
  exact Finset.sum_congr rfl fun l _ => congrArg (· ≫ c.inv) ((Linear.comp_smul ..).trans (by rw [← ca]; exact (Linear.smul_comp ..).symm))

theorem eigen_cat {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear k 𝒞] {P Y Y' : 𝒞} (c : Y ≅ Y') {ι : P ⟶ Y'} {π a b} {t : k} (h : ι ≫ π = 𝟙 _)
    (ca : a ≫ c.hom = c.hom ≫ b) (v : ι ≫ b ≫ π = t • 𝟙 P) : ι ≫ c.inv ≫ a ≫ c.hom ≫ π = t • 𝟙 P ∧ ((π ≫ ι) ≫ b = b ≫ π ≫ ι → ∀ f,
      ι ≫ c.inv ≫ a ≫ f ≫ c.hom ≫ π = t • ι ≫ c.inv ≫ f ≫ c.hom ≫ π ∧ ι ≫ c.inv ≫ f ≫ a ≫ c.hom ≫ π = t • ι ≫ c.inv ≫ f ≫ c.hom ≫ π) := by
  obtain rfl := c.eq_comp_inv.2 ca
  refine ⟨by simpa, fun e f => ?_⟩
  have l : ι ≫ b = t • ι := by simpa [reassoc_of% h, reassoc_of% v] using ι ≫= e
  have r : b ≫ π = t • π := by simpa [h, v] using e.symm =≫ π
  simp [reassoc_of% l, r]

theorem vector_of_homotopyEquiv {P Y Y' : ArtinAllFields.OperatorCalculus.Cx k} (w : Vec P j) (c : HomotopyEquiv Y Y') {ι : P ⟶ Y'} {π E} (h : Htpy (ι ≫ π) (𝟙 _)) (h' : Htpy (π ≫ ι) E) :
    ∃ v : Vec Y j, ∀ {a b} {t : k}, a ≫ c.hom = c.hom ≫ b → Htpy (ι ≫ b ≫ π) (t • 𝟙 P) →
      v.val a = t ∧ (End.of E ∈ homotopyCentralizer b → ∀ f, v.val (a ≫ f) = t * v.val f ∧ v.val (f ≫ a) = t * v.val f) := by
  have one : w.val (𝟙 P) = 1 := w.one
  obtain ⟨v, e⟩ : ∃ v : Vec Y j, ∀ f, v.val f = w.val (ι ≫ c.inv ≫ f ≫ c.hom ≫ π) :=
    ⟨⟨((ι ≫ c.inv).f j).hom w.v, w.ℓ ∘ₗ ((c.hom ≫ π).f j).hom, (congrArg (·.hom w.v) ((ι ≫ c.inv).comm j (j + 1))).trans (by simp [w.cyc]),
      LinearMap.ext fun x => (congrArg (fun f => w.ℓ (f.hom x)) ((c.hom ≫ π).comm (j - 1) j)).symm.trans (LinearMap.congr_fun w.cocyc _),
      (val_htpy w (f := ι ≫ c.inv ≫ c.hom ≫ π) (g := 𝟙 P) (t := 1)
        (by rw [one_smul]; exact ⟨((c.homotopyInvHomId.compRightId π).compLeft ι).trans h.some⟩)).trans (by rw [one, one_mul])⟩, fun _ => rfl⟩
  refine ⟨v, fun {a b t} ca val => ?_⟩
  let Q := HomotopyCategory.quotient (ModuleCat.{0} k) (.up ℤ)
  have ev {f g : P ⟶ P} (e : Q.map f = t • Q.map g) := val_htpy w (htpy_iff.2 (e.trans (Q.map_smul t g).symm))
  obtain ⟨x, y⟩ := eigen_cat (HomotopyCategory.isoOfHomotopyEquiv c) (ι := Q.map ι) (π := Q.map π) (a := Q.map a) (b := Q.map b) (t := t) (htpy_iff.1 h)
    (congrArg Q.map ca) (htpy_iff.1 val)
  simp only [e]
  refine ⟨(ev (g := 𝟙 P) x).trans (by rw [one, mul_one]), fun m f => ?_⟩
  obtain ⟨l, r⟩ := y (by rw [← Q.map_comp, show Q.map _ = _ from htpy_iff.1 h']; exact htpy_iff.1 m) (Q.map f)
  exact ⟨ev l, ev r⟩

end ArtinAllFields.EF.Sh.AutomorphicLocus
