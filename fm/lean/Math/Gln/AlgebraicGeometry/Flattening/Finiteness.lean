import Gln.AlgebraicGeometry.Flattening.Saturation

open scoped nonZeroDivisors TensorProduct
open MvPolynomial Filter

universe u

namespace FlatteningTheory.FinC

variable {n r : ℕ} {A O : Type u} [CommRing A] [CommRing O]

lemma pow_mem_of_le {L : Sub n r A} {t : A} {w : Fr n r A} {k j : ℕ} (h : t ^ k • w ∈ L)
    (hj : k ≤ j) : t ^ j • w ∈ L := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [pow_add, mul_smul]
  exact const_smul_mem₂ _ h

def sat (t : A) (L : Sub n r A) : Sub n r A where
  carrier := {w | ∃ k : ℕ, t ^ k • w ∈ L}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro v w ⟨k, hk⟩ ⟨j, hj⟩
    refine ⟨max k j, ?_⟩
    rw [smul_add]
    exact add_mem (pow_mem_of_le hk (le_max_left _ _)) (pow_mem_of_le hj (le_max_right _ _))
  smul_mem' := by
    rintro p w ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [smul_comm]
    exact L.smul_mem _ hk

lemma le_sat (t : A) (L : Sub n r A) : L ≤ sat t L := fun w hw => ⟨0, by simpa using hw⟩

lemma sat_le {t : A} {L M : Sub n r A} (h : L ≤ sat t M) : sat t L ≤ sat t M := by
  rintro w ⟨k, hk⟩
  obtain ⟨j, hj⟩ := h hk
  exact ⟨j + k, by rwa [pow_add, mul_smul]⟩

lemma baseChange_le_saturation (φ : A →+* O) {t : A} {L M : Sub n r A} (h : L ≤ sat t M) :
    bc φ L ≤ sat (φ t) (bc φ M) := by
  refine baseChange_le_iff₂.2 fun w hw => ?_
  obtain ⟨k, hk⟩ := h hw
  refine ⟨k, ?_⟩
  rw [← map_pow, ← fmap_const_smul]
  exact freeMap_mem_baseChange φ hk

lemma isSat_iff {t : A} {L N : Sub n r A} : IsSat {t} L N ↔ N = sat t L := by
  simp only [IsSat, Set.mem_singleton_iff, forall_eq, SetLike.ext_iff]
  rfl

lemma sat_flat {t : A} {N : Sub n r A} (ht : t ∈ A⁰) (h : FlatQ N) : sat t N ≤ N := by
  rintro w ⟨k, hk⟩
  have : Module.Flat A (Fr n r A ⧸ N) := h
  have hr : IsSMulRegular (Fr n r A ⧸ N) (t ^ k) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (pow_mem ht k)
  refine (Submodule.Quotient.mk_eq_zero N).1 (hr ?_)
  simp only [smul_zero]
  rw [← Submodule.Quotient.mk_smul]
  exact (Submodule.Quotient.mk_eq_zero N).2 hk

lemma ev_poly (R : Type*) [CommRing R] [Algebra R O] (p : MvPolynomial (Fin n) O) :
    ∀ᶠ T : Finset O in atTop,
      ∃ p', MvPolynomial.map (algebraMap (Algebra.adjoin R (T : Set O)) O) p' = p := by
  filter_upwards [eventually_ge_atTop p.coeffs] with T hT
  exact mem_range_map_iff_coeffs_subset.2 fun x hx =>
    ⟨⟨x, Algebra.subset_adjoin (hT hx)⟩, rfl⟩

lemma ev_vec (R : Type*) [CommRing R] [Algebra R O] (v : Fr n r O) :
    ∀ᶠ T : Finset O in atTop,
      ∃ v', fmap (algebraMap (Algebra.adjoin R (T : Set O)) O) v' = v := by
  filter_upwards [eventually_all.2 fun i => ev_poly R (v i)] with T hT
  choose w hw using hT
  exact ⟨w, funext hw⟩

lemma eventually_exists_mem_baseChange [Algebra A O] (M : Sub n r A) (v : Fr n r O) (hv : v ∈ bc (algebraMap A O) M) :
    ∀ᶠ T : Finset O in atTop, ∃ v' ∈ bc (algebraMap A (Algebra.adjoin A (T : Set O))) M,
      fmap (algebraMap (Algebra.adjoin A (T : Set O)) O) v' = v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact Eventually.of_forall fun T => ⟨_, freeMap_mem_baseChange _ hw, fmap_fmap _ _ _⟩
  | zero => exact Eventually.of_forall fun T => ⟨0, zero_mem _, fmap_zero _⟩
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with T ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
    exact ⟨a + b, add_mem ha hb, by rw [fmap_add, ea, eb]⟩
  | smul p x _ hx =>
    filter_upwards [hx, ev_poly A p] with T ⟨a, ha, ea⟩ ⟨b, eb⟩
    exact ⟨b • a, Submodule.smul_mem _ _ ha, by rw [fmap_smul, ea, eb]⟩

lemma push {A₀ O₁ : Type u} [CommRing A₀] [CommRing O₁] (α : A₀ →+* A) (β : A₀ →+* O₁)
    (γ : O₁ →+* O) (φ : A →+* O) (hc : γ.comp β = φ.comp α) (hfp : β.FinitePresentation) :
    ∃ (A' : Type u) (_ : CommRing A') (ι : A →+* A') (ψ : A' →+* O) (j : O₁ →+* A'),
      ι.FinitePresentation ∧ ψ.comp ι = φ ∧ j.comp β = ι.comp α := by
  let _ := α.toAlgebra
  let _ := β.toAlgebra
  let _ := (φ.comp α).toAlgebra
  have : Algebra.FinitePresentation A₀ O₁ := hfp
  let φ' : A →ₐ[A₀] O := ⟨φ, fun _ => rfl⟩
  let γ' : O₁ →ₐ[A₀] O := ⟨γ, fun x => RingHom.congr_fun hc x⟩
  refine ⟨A ⊗[A₀] O₁, inferInstance, algebraMap A _,
    (Algebra.TensorProduct.productMap φ' γ').toRingHom,
    (Algebra.TensorProduct.includeRight (R := A₀) (A := A)).toRingHom,
    RingHom.finitePresentation_algebraMap.2 inferInstance, ?_, ?_⟩
  · ext a
    exact Algebra.TensorProduct.productMap_left_apply φ' γ' a
  · ext a
    exact (Algebra.TensorProduct.includeRight (R := A₀) (A := A) (B := O₁)).commutes a

lemma noeth (hD : RowDesc.{u}) [IsNoetherianRing A] (φ : A →+* O) (t : A) (L : Sub n r A)
    (hN : Fine (sat (φ t) (bc φ L))) :
    ∃ (O₁ : Type u) (_ : CommRing O₁) (β : A →+* O₁) (γ : O₁ →+* O) (N₁ : Sub n r O₁),
      β.FinitePresentation ∧ γ.comp β = φ ∧ Fine N₁ ∧ bc β L ≤ N₁ ∧ N₁ ≤ sat (β t) (bc β L) := by
  let _ := φ.toAlgebra
  obtain ⟨⟨G, hG⟩, hF⟩ := hN
  have h1 : ∀ l ∈ G, ∀ᶠ T : Finset O in atTop,
      ∃ l' ∈ sat (algebraMap A _ t) (bc (algebraMap A (Algebra.adjoin A (T : Set O))) L),
        fmap (algebraMap (Algebra.adjoin A (T : Set O)) O) l' = l := by
    intro l hl
    obtain ⟨k, hk⟩ : l ∈ sat (φ t) (bc φ L) := hG ▸ Submodule.subset_span hl
    filter_upwards [ev_vec A l, eventually_exists_mem_baseChange L _ hk] with T ⟨a, ea⟩ ⟨b, hb, eb⟩
    refine ⟨a, ⟨k, ?_⟩, ea⟩
    convert hb using 1
    apply fmap_injective (φ := algebraMap (Algebra.adjoin A (T : Set O)) O) Subtype.val_injective
    rw [eb, fmap_const_smul, ea, map_pow]
    rfl
  obtain ⟨T, hT⟩ := ((eventually_all_finset G).2 h1).exists
  have hfg := Subalgebra.fg_adjoin_finset (R := A) T
  generalize Algebra.adjoin A (T : Set O) = S at hT hfg
  have := isNoetherianRing_of_fg hfg
  have e : bc (algebraMap S O) (sat (algebraMap A S t) (bc (algebraMap A S) L)) =
      sat (φ t) (bc φ L) := by
    apply le_antisymm
    · have := baseChange_le_saturation (algebraMap S O) (le_refl (sat (algebraMap A S t) (bc (algebraMap A S) L)))
      rwa [baseChange_baseChange₃] at this
    · rw [← hG, Submodule.span_le]
      intro l hl
      obtain ⟨a, ha, rfl⟩ := hT l hl
      exact freeMap_mem_baseChange _ ha
  obtain ⟨O₁, h2, h3⟩ := hD n r S O _ (e ▸ hF)
  refine ⟨O₁, inferInstance, (algebraMap S O₁).comp (algebraMap A S), algebraMap O₁ O, _, ?_, rfl,
    ⟨fg_baseChange _ (IsNoetherian.noetherian _), h3⟩, ?_, ?_⟩
  · refine RingHom.FinitePresentation.of_finiteType.1 (RingHom.FiniteType.comp ?_ ?_)
    · exact RingHom.finiteType_algebraMap.2 ((Subalgebra.fg_iff_finiteType _).1 h2)
    · exact RingHom.finiteType_algebraMap.2 ((Subalgebra.fg_iff_finiteType _).1 hfg)
  · rw [← baseChange_baseChange₃]
    exact baseChange_mono₂ _ (le_sat _ _)
  · rw [← baseChange_baseChange₃]
    exact baseChange_le_saturation _ le_rfl

lemma model (hL : RowLoc.{u}) (t : A) (L : Sub n r A)
    (h : (bc (algebraMap A (Localization.Away t)) L).FG) :
    ∃ (A₀ : Type u) (_ : CommRing A₀) (_ : IsNoetherianRing A₀) (α : A₀ →+* A) (t₀ : A₀)
      (L₀ : Sub n r A₀), α t₀ = t ∧ bc α L₀ ≤ L ∧ L ≤ sat t (bc α L₀) := by
  obtain ⟨G', hG', e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 h
  obtain ⟨G, hGL, hG, eG⟩ := Set.Finite.exists_subset_finite_image_eq G'.finite_toSet hG'
  obtain ⟨T, hT, ht⟩ := (((eventually_all_finite hG).2 fun l _ => ev_vec ℤ l).and
    (eventually_ge_atTop {t})).exists
  have ht' : t ∈ Algebra.adjoin ℤ (T : Set A) :=
    Algebra.subset_adjoin (ht (Finset.mem_singleton_self t))
  have hfg := Subalgebra.fg_adjoin_finset (R := ℤ) T
  generalize Algebra.adjoin ℤ (T : Set A) = S at hT hfg ht'
  have e2 : fmap (algebraMap S A) '' (fmap (algebraMap S A) ⁻¹' G) = G :=
    Set.image_preimage_eq_of_subset hT
  refine ⟨S, inferInstance, isNoetherianRing_of_fg hfg, algebraMap S A, ⟨t, ht'⟩,
    Submodule.span _ (fmap (algebraMap S A) ⁻¹' G), rfl, ?_, ?_⟩
  · rw [baseChange_span₂, e2]
    exact Submodule.span_le.2 hGL
  · rw [baseChange_span₂, e2]
    intro w hw
    refine ((hL n r A _).1 t w).1 ?_
    rw [baseChange_span₂, eG, ← e]
    exact freeMap_mem_baseChange _ hw

end FlatteningTheory.FinC

namespace FlatteningTheory

open FinC

theorem rowFin (hD : RowDesc.{u}) (hBC : RowBC.{u}) (hL : RowLoc.{u}) : RowFin.{u} := by
  intro n r A O _ _ φ t L N h hs hN
  obtain ⟨A₀, _, _, α, t₀, L₀, rfl, h1, h2⟩ := model hL t L h
  have key : ∀ (E : Type u) [CommRing E] (χ : A →+* E),
      sat (χ (α t₀)) (bc χ L) = sat (χ.comp α t₀) (bc (χ.comp α) L₀) := by
    intro E _ χ
    rw [← baseChange_baseChange₃]
    exact le_antisymm (sat_le (baseChange_le_saturation χ h2)) (sat_le ((baseChange_mono₂ χ h1).trans (le_sat _ _)))
  rw [isSat_iff.1 hs, key] at hN
  obtain ⟨O₁, _, β, γ, N₁, hβ, hc, hF, h3, h4⟩ := noeth hD _ t₀ L₀ hN
  obtain ⟨A', _, ι, ψ, j, hι, e1, e2⟩ := push α β γ φ hc hβ
  refine ⟨A', inferInstance, ι, ψ, hι, e1, fun E _ χ hr N' hs' => ?_⟩
  have hF' := fine_baseChange hBC (χ.comp j) hF
  have e3 : (χ.comp ι).comp α = (χ.comp j).comp β := by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, e2]
  have hr' : (χ.comp j) (β t₀) ∈ E⁰ := by
    have := RingHom.congr_fun e3 t₀
    simp only [RingHom.comp_apply] at this ⊢
    exact this ▸ hr
  have e4 : N' = bc (χ.comp j) N₁ := by
    rw [isSat_iff.1 hs']
    refine (key E (χ.comp ι)).trans ?_
    rw [e3, ← baseChange_baseChange₃]
    exact le_antisymm ((sat_le ((baseChange_mono₂ _ h3).trans (le_sat _ _))).trans (sat_flat hr' hF'.2))
      (baseChange_le_saturation _ h4)
  exact e4 ▸ hF'

end FlatteningTheory
