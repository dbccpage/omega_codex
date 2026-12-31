import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Slice
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.CoverBasic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial

variable {G G' : Type} [Group G] [Group G'] (e : G ≃* G') {n g : ℕ} {A B : Type} [CommRing A] [CommRing B]

namespace Series

def relabel : Series G n A ≃ₐ[A] Series G' n A :=
  .ofAlgHom (comap e.symm) (comap e) (by ext; simp) (by ext; simp)

variable (f : Series G n A)

theorem coeff_relabel (i j) : coeff i j (relabel e f) = coeff (e.symm i.1, i.2) j f := rfl

theorem relabel_coord : relabel e (coord : Series G n A) = coord := rfl

theorem poly_eq_relabel (p : A[X]) : (poly p : Series G' n A) = relabel e (poly p) :=
  aeval_algHom_apply (relabel e) coord p

theorem smul_relabel (γ : G) : e γ • relabel e f = relabel e (γ • f) := by ext; simp [coeff_relabel]

theorem map_relabel (φ : A →+* B) : map φ (relabel e f) = relabel e (map φ f) := rfl

theorem mapCoeff_relabel (δ : A →+ B) : mapCoeff δ (relabel e f) = relabel e (mapCoeff δ f) := rfl

theorem deriv_relabel : deriv (relabel e f) = relabel e (deriv f) := rfl

theorem relabel_mem_degreeLE {m : ℤ} : relabel e f ∈ degreeLE G' n A m ↔ f ∈ degreeLE G n A m := by
  simp [mem_degreeLE, coeff_relabel, e.surjective.forall]

theorem relabel_mem_invariants : relabel e f ∈ invariants G' n A ↔ f ∈ invariants G n A := by
  simp [mem_invariants, e.surjective.forall, smul_relabel]

theorem residue_relabel [Fintype G] [Fintype G'] : residue (relabel e f) = residue f := by
  simp only [residue, LinearMap.sum_apply]
  exact Fintype.sum_equiv (.prodCongr e.symm.toEquiv (.refl _)) _ _ fun _ => rfl

theorem relabel_mem_map {M : Submodule A (Series G n A)} :
    relabel e f ∈ M.map (relabel e).toAlgHom.toLinearMap ↔ f ∈ M := (relabel e).injective.mem_set_image

end Series

namespace Cover
variable (W : Cover G n A) {f : Series G n A}

def relabel : Cover G' n A where
  ring := W.ring.map (Series.relabel e).toAlgHom
  coord_mem := ⟨_, W.coord_mem, rfl⟩
  smul_mem := e.surjective.forall.2 fun γ _ ⟨w, hw, h⟩ => ⟨_, W.smul_mem γ w hw, h ▸ (smul_relabel e w γ).symm⟩
  exists_projection := by
    obtain ⟨ρ, m, hρ, h₀, hm⟩ := W.exists_projection
    have h (f) : (Series.relabel e).toLinearEquiv.conj ρ (Series.relabel e f) = Series.relabel e (ρ f) := by simp
    refine ⟨(Series.relabel e).toLinearEquiv.conj ρ, m, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      refine (Series.relabel e).surjective.forall.2 fun f => ?_ <;> rw [h]
    · exact ⟨_, hρ.map_mem f, rfl⟩
    · exact fun hf => congrArg _ (hρ.map_id f ((relabel_mem_map e f).1 hf))
    · exact fun hf => by rw [h₀ f ((relabel_mem_degreeLE e f).1 hf), map_zero]
    · exact map_sub (Series.relabel e) f _ ▸ (relabel_mem_degreeLE e _).2 (hm f)

theorem relabel_mem : Series.relabel e f ∈ (W.relabel e).ring ↔ f ∈ W.ring :=
  (Series.relabel e).injective.mem_set_image

theorem relabel_relabel : (W.relabel e).relabel e.symm = W := by
  ext f
  rw [← relabel_mem e W, ← relabel_mem e.symm (W.relabel e)]
  exact Iff.of_eq (congrArg _ ((Series.relabel e).symm_apply_apply f).symm)

theorem relabel_bijective : Function.Bijective (relabel e : Cover G n A → _) :=
  Function.bijective_iff_has_inverse.2 ⟨relabel e.symm, relabel_relabel e, relabel_relabel e.symm⟩

theorem relabel_mem_fractions : Series.relabel e f ∈ (W.relabel e).fractions ↔ f ∈ W.fractions :=
  exists_congr fun p => by rw [poly_eq_relabel e, ← map_mul, relabel_mem]

variable [Fintype G] [Fintype G']

theorem map_relabel (φ : A →+* B) : (W.relabel e).map φ = (W.map φ).relabel e := by
  ext1
  change Algebra.adjoin B (_ '' (_ '' _)) = (Algebra.adjoin B _).map _
  rw [AlgHom.map_adjoin, Set.image_image, Set.image_image]
  rfl

theorem relabel_mem_dualizing : Series.relabel e f ∈ (W.relabel e).dualizing ↔ f ∈ W.dualizing :=
  (Series.relabel e).surjective.forall.trans <| forall_congr' fun w => by
    rw [relabel_mem, ← map_mul, residue_relabel]

theorem quadratic_relabel : (W.relabel e).quadratic = W.quadratic.map (Series.relabel e).toAlgHom.toLinearMap := by
  have h : (W.relabel e).dualizing = W.dualizing.map (Series.relabel e).toAlgHom.toLinearMap :=
    Submodule.ext <| (Series.relabel e).surjective.forall.2 fun f => by rw [relabel_mem_dualizing, relabel_mem_map]
  refine Submodule.ext <| (Series.relabel e).surjective.forall.2 fun f => ?_
  simp only [quadratic, differentials, h, ← Submodule.map_pow, Submodule.mem_inf, relabel_mem_map,
    relabel_mem_degreeLE, relabel_mem_invariants]

variable {W} {Δ : A[X]}

theorem IsAdmissible.relabel (h : W.IsAdmissible Δ) : (W.relabel e).IsAdmissible Δ := by
  refine ⟨h.monic, ?_⟩
  simpa only [(Series.relabel e (n := n) (A := A)).surjective.forall,
    (Series.relabel e (n := n) (A := A)).surjective.exists, poly_eq_relabel e, ← map_mul (Series.relabel e),
    ← map_sub (Series.relabel e), relabel_mem, relabel_mem_dualizing, relabel_mem_invariants] using h.exists_generator

theorem IsStable.relabel (h : W.IsStable g Δ) : (W.relabel e).IsStable g Δ where
  toIsAdmissible := h.toIsAdmissible.relabel e
  natDegree := h.natDegree
  nodal := h.nodal
  pos := h.pos
  connected K _ t := Submodule.ext <| (Series.relabel e).surjective.forall.2 fun f => by
    rw [← Submodule.map_one (Series.relabel e).toAlgHom, relabel_mem_map, ← h.connected K t, map_relabel]
    exact and_congr (relabel_mem e _) (relabel_mem_degreeLE e f)
  nonspecial K _ t := Submodule.ext <| (Series.relabel e).surjective.forall.2 fun f => by
    simpa [map_relabel, relabel_mem_dualizing, relabel_mem_invariants, relabel_mem_degreeLE] using
      SetLike.ext_iff.1 (h.nonspecial K t) f
  vectorField K _ t := by
    simpa only [(Series.relabel e (n := n) (A := K)).surjective.forall, map_relabel, relabel_mem_degreeLE,
      deriv_relabel, ← map_mul (Series.relabel e), relabel_mem, EmbeddingLike.map_eq_zero_iff] using h.vectorField K t

theorem Lifts.relabel {t : A →+* B} {δ : A →+ B} {ξ : Series G n B} (h : W.Lifts t δ ξ) :
    (W.relabel e).Lifts t δ (Series.relabel e ξ) := by
  rintro _ ⟨w, hw, rfl⟩
  rw [map_relabel]
  exact ⟨_, h w hw, rfl⟩

theorem IsUniversal.relabel {k : Type} [Field k] [Algebra k A] (h : W.IsUniversal k) :
    (W.relabel e).IsUniversal k := fun R _ _ I hI => (relabel_bijective e).2.forall.2 fun W' φ => by
  simpa only [map_relabel, (relabel_bijective e).1.eq_iff] using h R I hI W' φ

end Cover

variable [Fintype G] [Fintype G'] {k k' : Type} [Field k] [Field k']

abbrev Chart.relabel (U : Chart k g G n) : Chart k g G' n :=
  { U with cover := U.cover.relabel e, isStable := U.isStable.relabel e, isUniversal := U.isUniversal.relabel e }

abbrev Slice.relabel (S : Slice k g G) : Slice k g G' :=
  { S with
    chart := S.chart.relabel e
    frame i := Series.relabel e (S.frame i)
    span_frame := by
      change _ = ((S.chart.cover.relabel e).map _).quadratic
      rw [Cover.map_relabel, Cover.quadratic_relabel, ← S.span_frame, Submodule.map_span, ← Set.range_comp]
      rfl
    kodairaSpencer i := by
      obtain ⟨δ, p, h, h'⟩ := S.kodairaSpencer i
      refine ⟨δ, p, ?_, fun j => ⟨(h' j).1, ?_⟩⟩
      · change ((S.chart.cover.relabel e).map _).Lifts _ _ _
        rw [Cover.map_relabel, poly_eq_relabel e]
        exact h.relabel e
      · rw [poly_eq_relabel e, ← map_mul, residue_relabel, (h' j).2, Fintype.card_congr e.toEquiv] }

theorem Slice.fibre_relabel (S : Slice k g G) [Algebra k A] (t : S.A →ₐ[k] A) :
    (S.relabel e).fibre t = (S.fibre t).relabel e := by
  simp only [Slice.fibre, Slice.cover, Chart.fibre, Cover.map_relabel]

theorem Cover.mapsTo_fractions (W : Cover G n A) (φ : A →+* B) :
    Set.MapsTo (Series.map φ : Series G n A → _) W.fractions (W.map φ).fractions := fun _ ⟨p, hp, h⟩ =>
  ⟨p.map φ, hp.map φ, by
    have := W.map_mem φ h
    rwa [map_mul, map_aeval_eq_aeval_map (φ := φ) (RingHom.ext fun a => (Series.map_algebraMap φ a).symm),
      map_coord] at this⟩

omit [Fintype G'] in
theorem GaloisCurve.Presentation.exists_relabel [IsAlgClosed k] [CharZero k] [IsAlgClosed k'] [CharZero k']
    {C : GaloisCurve k g G} {C' : GaloisCurve k' g G'} {W : Cover G n k} {W' : Cover G' n k'} (j : C.Presentation W)
    (σ : k ≃+* k') (ε : C.F ≃+* C'.F) (hσ : ∀ c, ε (algebraMap k _ c) = algebraMap k' _ (σ c))
    (he : ∀ (γ : G) f, ε (γ • f) = e γ • ε f) (hW : W' = (W.map (σ : k →+* k')).relabel e) :
    ∃ j' : C'.Presentation W', ∀ f, j'.expand (ε f) = relabel e (Series.map (σ : k →+* k') (j.expand f)) := by
  subst hW
  let φ : C'.F →ₐ[k'] Series G n k' :=
    ⟨(Series.map (σ : k →+* k')).comp (j.expand.toRingHom.comp ε.symm), σ.surjective.forall.2 fun c => by simp [← hσ]⟩
  have hφ (f) : φ (ε f) = Series.map (σ : k →+* k') (j.expand f) := by simp [φ]
  refine ⟨⟨(relabel e).toAlgHom.comp φ, e.surjective.forall.2 fun γ => ε.surjective.forall.2 fun f => ?_,
    le_antisymm ?_ ((relabel e).surjective.forall.2 fun s hs => ?_)⟩, fun f => congrArg (relabel e) (hφ f)⟩
  · simp [← he, hφ, smul_relabel, j.expand_smul]
  · rintro _ ⟨f, rfl⟩
    exact (Cover.relabel_mem_fractions e _).2 (W.mapsTo_fractions _ (j.range_eq.le ⟨_, rfl⟩))
  · have h := Cover.mapsTo_fractions _ (σ.symm : k' →+* k) ((Cover.relabel_mem_fractions e _).1 hs)
    rw [Cover.map_map, RingEquiv.symm_comp, Cover.map_id, ← j.range_eq] at h
    obtain ⟨f, (hf : j.expand f = _)⟩ := h
    exact ⟨ε f, by simp [hφ, hf, Series.map_map]⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli
