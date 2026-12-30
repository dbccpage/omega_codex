import Gln.AlgebraicGeometry.Flattening.Finiteness

open scoped nonZeroDivisors TensorProduct
open MvPolynomial Filter

universe u

namespace FlatteningTheory.Core

open FinC

variable {n r : ℕ} {A E : Type u} [CommRing A] [CommRing E]

lemma of_gens (φ : A →+* E) (G : Set A) (M : Sub n r E) (x : Fr n r E)
    (h : ∀ g ∈ G, ∃ k : ℕ, φ g ^ k • x ∈ M) : ∀ f ∈ Ideal.span G, ∃ k : ℕ, φ f ^ k • x ∈ M := by
  let c : Ideal E := Submodule.comap (LinearMap.toSpanSingleton E _ x) (M.restrictScalars E)
  have : Ideal.span G ≤ c.radical.comap φ := Ideal.span_le.2 h
  exact this

lemma isSat_loc (hL : RowLoc.{u}) (φ : A →+* E) {I : Ideal A} (hI : I.FG) {M N : Sub n r E}
    (h : IsSat (φ '' I) M N) (d : E) :
    IsSat (((algebraMap E (Localization.Away d)).comp φ) '' I)
      (bc (algebraMap E (Localization.Away d)) M) (bc (algebraMap E (Localization.Away d)) N) := by
  intro v
  constructor
  · rintro hv _ ⟨f, hf, rfl⟩
    exact baseChange_le_saturation _ (t := φ f) (fun w hw => (h w).1 hw _ ⟨f, hf, rfl⟩) hv
  · intro hv
    obtain ⟨G, rfl⟩ := hI
    obtain ⟨k, w, e⟩ := (hL n r E M).2.1 d v
    have h1 : ∀ g ∈ G, ∀ᶠ J : ℕ in atTop, ∃ k : ℕ, φ g ^ k • d ^ J • w ∈ M := by
      intro g hg
      obtain ⟨m, hm⟩ := hv _ ⟨g, Ideal.subset_span hg, rfl⟩
      obtain ⟨j, hj⟩ := ((hL n r E M).1 d (φ g ^ m • w)).1 (by
        rw [fmap_const_smul, ← e, smul_comm, map_pow]
        exact const_smul_mem₂ _ hm)
      filter_upwards [eventually_ge_atTop j] with J hJ
      exact ⟨m, by rw [smul_comm]; exact pow_mem_of_le hj hJ⟩
    obtain ⟨J, hJ⟩ := ((eventually_all_finset G).2 h1).exists
    have h2 : d ^ J • w ∈ N := (h _).2 (by
      rintro _ ⟨f, hf, rfl⟩
      exact of_gens φ _ M _ hJ f hf)
    have h3 := ((hL n r E N).1 d w).2 ⟨J, h2⟩
    obtain ⟨c, hc⟩ := ((IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away d) d).pow k).exists_left_inv
    have h4 := const_smul_mem₂ c h3
    rwa [← e, ← mul_smul, hc, one_smul] at h4

lemma isSat_principal (φ : A →+* E) {I : Ideal A} {t : A} (ht : t ∈ I)
    (e : I.map φ = Ideal.span {φ t}) {M N : Sub n r E} (h : IsSat (φ '' I) M N) :
    IsSat {φ t} M N := by
  intro w
  rw [h w]
  constructor
  · rintro hw _ rfl
    exact hw _ ⟨t, ht, rfl⟩
  · rintro hw _ ⟨f, hf, rfl⟩
    exact of_gens (RingHom.id E) _ M w hw _ (e ▸ Ideal.mem_map_of_mem φ hf)

end FlatteningTheory.Core

namespace FlatteningTheory

open FinC Core

theorem rowCore (hZ : RowZorn.{u}) (hF : RowFin.{u}) (hO : RowO.{u}) (hL : RowLoc.{u})
    (hBC : RowBC.{u}) : RowCore.{u} := by
  intro n r A _ I L hI h
  refine hZ A I hI (fun E _ φ => ∀ N : Sub n r E, IsSat (φ '' I) (bc φ L) N → Fine N) ?_ ?_
  · intro E _ φ T hT hQ N hN
    refine (hL n r E N).2.2 T hT fun d hd => hQ d hd _ ?_
    rw [← baseChange_baseChange₃]
    exact isSat_loc hL φ hI hN d
  · intro O _ φ t ht hv _
    have hN : Fine (sat (φ t) (bc φ L)) := by
      refine hO n r O (φ t) _ hv (fun w hw => sat_le le_rfl ⟨1, by simpa using hw⟩) ?_
      have e : bc (algebraMap O (Localization.Away (φ t))) (sat (φ t) (bc φ L)) =
          bc (algebraMap O (Localization.Away (φ t))) (bc φ L) :=
        le_antisymm (baseChange_le_iff₂.2 fun w hw => ((hL n r O _).1 _ w).2 hw) (baseChange_mono₂ _ (le_sat _ _))
      have hu : IsUnit (((algebraMap O (Localization.Away (φ t))).comp φ) t) :=
        IsLocalization.Away.algebraMap_isUnit (φ t)
      rw [e, baseChange_baseChange₃, ← IsLocalization.Away.lift_comp (S := Localization.Away t) t hu, ← baseChange_baseChange₃]
      exact fine_baseChange hBC _ (h t ht)
    obtain ⟨A', _, ι, ψ, h1, h2, h3⟩ := hF n r A O φ t L _ (h t ht).1 (isSat_iff.2 rfl) hN
    exact ⟨A', inferInstance, ι, ψ, h1, h2, fun E _ χ hr e N hs =>
      h3 E χ hr N (isSat_principal (χ.comp ι) ht e hs)⟩

end FlatteningTheory
