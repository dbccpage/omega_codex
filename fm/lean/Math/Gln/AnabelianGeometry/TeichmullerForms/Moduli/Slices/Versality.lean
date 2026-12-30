import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Slices.Basic
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Slices.Foliation
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Isotrivial

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial Hurwitz Slices TensorProduct

variable {k K L A ι : Type} [Field k] [CharZero k] [Field K] [IsAlgClosed K] [CharZero K] [Field L] [IsAlgClosed L]
  [CharZero L] [CommRing A] [Algebra k A] {g n : ℕ} {G : Type} [Group G] [Fintype G] {W : Cover G n A} {Δ : A[X]}

namespace Slices

omit [CharZero k] [IsAlgClosed K] in
theorem exists_derivation_of_mapsTo {F : Type} [Field F] [Algebra K F] (η : A →+* F) (E : Derivation k A A)
    (h : Set.MapsTo E (RingHom.ker η) (RingHom.ker η)) (hK : ∀ c, ∃ a, η a = algebraMap K F c ∧ E a = 0) :
    ∃ D : Derivation K F F, ∀ a, D (η a) = η (E a) := by
  have := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨D, hD⟩ := exists_derivation_extension η.kerLift_injective
    (QuotientAddGroup.lift (RingHom.ker η).toAddSubgroup ((η : A →+ F).comp E) fun _ ha => h ha) (by
      rintro ⟨a⟩ ⟨b⟩
      change η (E (a * b)) = η (E a) * η b + η a * η (E b)
      simp [add_comm, mul_comm])
  replace hD (a) : D (η a) = η (E a) := hD (Ideal.Quotient.mk _ a)
  refine ⟨.mk' ⟨⟨D, D.map_add⟩, fun c f => ?_⟩ D.leibniz, hD⟩
  obtain ⟨a, ha, h₀⟩ := hK c
  simp [Algebra.smul_def, ← ha, hD, h₀]

theorem IsLeaf.exists_mapsTo (hg : 2 ≤ g) (hW : W.IsStable g Δ) {E : ι → Derivation k A A} {ψ : A →+* K} {q : Ideal A}
    (h : IsLeaf E (RingHom.ker ψ) q) (hE : ∀ i, E i ∈ vertical k W) (σ : K →+* A) (hσ : ψ.comp σ = .id K)
    (h₀ : ∀ i c, E i (σ c) = 0) (hΔ : (Δ.map ψ).Separable) {C : GaloisCurve K g G} (j : C.Presentation (W.map ψ))
    (θ : A →+* L) (hθ : q ≤ RingHom.ker θ) :
    ∃ C' : GaloisCurve L g G, C.MapsTo (θ.comp σ) C' ∧ (Δ.map θ).Separable ∧ Nonempty (C'.Presentation (W.map θ)) := by
  let := ratAlgebra k A
  have := h.isPrime
  obtain ⟨F, _, η, rfl, hF⟩ : ∃ (F : Type) (_ : Field F) (η : A →+* F), RingHom.ker η = q ∧
      ∀ z, ∃ a b, η b ≠ 0 ∧ η a = η b * z := by
    refine ⟨q.ResidueField, inferInstance, algebraMap _ _, q.ker_algebraMap_residueField, fun z => ?_⟩
    obtain ⟨⟨⟨a⟩, ⟨b⟩, hb⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (A ⧸ q)) z
    exact ⟨a, b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := A ⧸ q) hb, e.symm.trans (mul_comm ..)⟩
  algebraize [η.comp σ]
  have := charZero_of_injective_algebraMap (algebraMap K F).injective
  choose D hD using fun i => exists_derivation_of_mapsTo (K := K) η (E i) (h.mapsTo i) fun c => ⟨σ c, rfl, h₀ i c⟩
  have hs : (W.map η).IsSmooth g := ⟨_, hW.map η, by
    rw [Separable, derivative_map, isCoprime_map_iff hW.monic] at hΔ ⊢
    exact fun e => hΔ (h.le e)⟩
  obtain ⟨C₀, hC₀⟩ := hs.isIsotrivial (k := K) hg D (fun i => by
      obtain ⟨p, hp, hv⟩ := map_mem_vertical hW (hE i) η (hD i)
      exact IsVertical.exists_lifts (by rwa [Cover.map_id]) hp) fun a b hb e => by
    obtain ⟨c, hc⟩ := h.exists_eq σ (fun c => congr($hσ c)) (fun _ => rfl) hD (z := a / b)
      (fun i => by simp [Derivation.leibniz_div, ← e, mul_comm]) (hF _)
    exact ⟨c, by rw [Algebra.smul_def, ← hc, div_mul_cancel₀ _ hb]⟩
  let τ := algebraMap F (AlgebraicClosure F)
  obtain ⟨C₁, ⟨j₁⟩⟩ := (hs.map τ).exists_galoisCurve
  obtain ⟨n₀, W₀, hW₀, ⟨j₀⟩⟩ := C₀.exists_presentation hg
  obtain ⟨j₂⟩ : Nonempty (C₁.Presentation ((W₀.map σ).map (τ.comp η))) := by
    rw [Cover.map_map]
    exact ((hC₀ _ τ (hs.map τ) C₁).2 ⟨j₁⟩).nonempty_presentation j₀
  rw [Cover.map_map] at j₁
  have key {L : Type} [Field L] [IsAlgClosed L] [CharZero L] (θ : A →+* L) (hθ : RingHom.ker η ≤ RingHom.ker θ)
      (C' : GaloisCurve L g G) (h : C₀.MapsTo (θ.comp σ) C') : (Δ.map θ).Separable ∧ Nonempty (C'.Presentation (W.map θ)) := by
    refine j₂.specialize hg (t := θ) (fun a ha => hθ ((map_eq_zero τ).1 ha)) j₁ ?_ (hW.map θ) ?_ <;> rw [Cover.map_map]
    exacts [hW₀.map _, (h.nonempty_presentation j₀).some]
  have h₁ : C.MapsTo (.id K) C₀ := by
    rw [j.mapsTo_iff hW.pos, Cover.map_id]
    exact (key ψ h.le C₀ (hσ ▸ .refl C₀)).2
  obtain ⟨C', hC'⟩ := C₀.exists_mapsTo (θ.comp σ) hg
  exact ⟨C', h₁.trans hC', key θ hθ C' hC'⟩

theorem exists_isLeaf_le [IsNoetherianRing A] [Fintype ι] (T : Trait k) (ψ : A →ₐ[k] T.O) {u : A →ₐ[k] k}
    (hu : T.special.comp ψ = u) {y : ι → A} {V : ι → Derivation k A A} (h₀ : ∀ i, u (y i) = 0)
    (hy : ∀ i, u (V i (y i)) ≠ 0) (hV : ∀ i l, i ≠ l → V i (y l) = 0) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (φ : A →ₐ[k] R) (σ : T.K →ₐ[k] R) (E : ι → Derivation k R R)
      (Ψ : R →+* T.K) (q p : Ideal R), (∀ i a, E i (φ a) = φ (V i a)) ∧ (∀ i c, E i (σ c) = 0) ∧
      Ψ.comp (φ : A →+* R) = (algebraMap T.O T.K).comp ψ ∧ Ψ.comp (σ : T.K →+* R) = .id _ ∧ IsLeaf E (RingHom.ker Ψ) q ∧
      p.IsPrime ∧ q ≤ p ∧ (∀ i, φ (y i) ∈ p) ∧
      ∀ a (b c : T.O), φ a * σ (algebraMap _ _ b) - σ (algebraMap _ _ c) ∈ p → u a * T.special b = T.special c := by
  choose E hE using fun i => exists_derivation_tensor (V i) (0 : Derivation k T.K T.K)
  simp only [Derivation.zero_apply, tmul_zero, add_zero] at hE
  let v := IsScalarTower.toAlgHom k T.O T.K
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : A ⊗[k] T.K →+* T.K, ∀ a c, Ψ (a ⊗ₜ c) = v (ψ a) * c :=
    ⟨(Algebra.TensorProduct.productMap (v.comp ψ) (.id k T.K)).toRingHom, fun _ _ => rfl⟩
  obtain ⟨q, hq⟩ := exists_isLeaf E (RingHom.ker_isPrime Ψ)
  have hs : Slices.Specializes u v T.special q := fun f hf => by
    obtain ⟨b, h₁, h₂⟩ : ∃ b, Ψ (Algebra.TensorProduct.map (.id A A) v f) = v b ∧
        Algebra.TensorProduct.productMap u T.special f = T.special b := by
      refine ⟨Algebra.TensorProduct.productMap ψ (.id k _) f, ?_⟩
      clear hf
      induction f with
      | add f f' e e' => simp only [map_add, e, e', and_self]
      | tmul a b => simp [hΨ, ← hu]
    rw [h₂, IsFractionRing.to_map_eq_zero_iff.1 (h₁.symm.trans (hq.le hf)), map_zero]
  obtain ⟨p, h, hqp, hp, hyp⟩ := hs.exists_isPrime hE hq.mapsTo h₀ hy hV
  refine ⟨A ⊗[k] T.K, inferInstance, inferInstance, Algebra.TensorProduct.includeLeft, Algebra.TensorProduct.includeRight,
    E, Ψ, q, p, fun i a => hE i a 1, by simp [hE], by ext; simp [hΨ, v], by ext; simp [hΨ], hq, h, hqp, hyp, fun a b c e => ?_⟩
  have h := hp (a ⊗ₜ b - 1 ⊗ₜ c) (by simpa [v] using e)
  have : u a * T.special b - u 1 * T.special c = 0 :=
    ((Algebra.TensorProduct.productMap u T.special).toRingHom.map_sub (a ⊗ₜ b) (1 ⊗ₜ c)).symm.trans h
  rwa [map_one, one_mul, sub_eq_zero] at this

theorem exists_point [IsNoetherianRing A] [Fintype ι] [DecidableEq ι] (hg : 2 ≤ g) (hW : W.IsStable g Δ) (T : Trait k)
    (ψ : A →ₐ[k] T.O) {u : A →ₐ[k] k} (hu : T.special.comp ψ = u) {y : ι → A} (h₀ : ∀ i, u (y i) = 0)
    (hy : ∀ i, ∃ V ∈ vertical k W, ∀ l, u (V (y l)) = if i = l then 1 else 0)
    (hΔ : (Δ.map ((algebraMap T.O T.K).comp ψ)).Separable) {C : GaloisCurve T.K g G}
    (j : C.Presentation (W.map ((algebraMap T.O T.K).comp ψ))) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (_ : Algebra k L) (σ : T.K →ₐ[k] L) (θ : A →ₐ[k] L)
      (C' : GaloisCurve L g G), C.MapsTo (σ : T.K →+* L) C' ∧ (Δ.map (θ : A →+* L)).Separable ∧
      Nonempty (C'.Presentation (W.map (θ : A →+* L))) ∧ (∀ i, θ (y i) = 0) ∧
      ∀ a (b c : T.O), θ a * σ (algebraMap _ _ b) = σ (algebraMap _ _ c) → u a * T.special b = T.special c := by
  obtain ⟨a, ha, hy⟩ : ∃ a, u a = 1 ∧ ∀ i, ∃ V ∈ vertical k W, ∀ l, V (y l) = if i = l then a else 0 := by
    choose V hV h using hy
    let M : Matrix ι ι A := .of fun i l => V i (y l)
    refine ⟨M.det, ?_, fun i => ⟨∑ l, M.adjugate i l • V l, sum_mem fun l _ => Submodule.smul_mem _ _ (hV l), fun l => ?_⟩⟩
    · rw [u.map_det, show u.mapMatrix M = 1 from Matrix.ext h, Matrix.det_one]
    · simpa [Matrix.mul_apply, Matrix.one_apply, M] using congr($(M.adjugate_mul) i l)
  choose V hV hy using hy
  obtain ⟨R, _, _, φ, σ, E, Ψ, q, p, hE, hσ, hφ, hΨ, hq, _, hqp, hyp, hp⟩ := exists_isLeaf_le T ψ hu (V := V) h₀
    (by simp [hy, ha]) fun i l h => by simp [hy, h]
  have := Ψ.domain_nontrivial
  obtain ⟨L, _, _, _, Θ, hΘ⟩ : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra k L) (Θ : R →ₐ[k] L),
      ∀ f, Θ f = 0 ↔ f ∈ p :=
    ⟨AlgebraicClosure p.ResidueField, inferInstance, inferInstance, inferInstance,
      (IsScalarTower.toAlgHom k p.ResidueField _).comp (IsScalarTower.toAlgHom k _ _),
      fun f => (map_eq_zero (algebraMap p.ResidueField _)).trans Ideal.algebraMap_residueField_eq_zero⟩
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨C', h₁, h₂, h₃⟩ := hq.exists_mapsTo hg (letI := ratAlgebra k A; hW.map (φ : A →+* R))
    (fun i => map_mem_vertical hW (hV i) _ (hE i)) (σ : T.K →+* R) hΨ hσ (by rwa [Polynomial.map_map, hφ]) (C := C)
    (by rwa [Cover.map_map, hφ]) (Θ : R →+* L) fun f hf => (hΘ f).2 (hqp hf)
  rw [Polynomial.map_map] at h₂
  rw [Cover.map_map] at h₃
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, Θ.comp σ, Θ.comp φ, C', h₁, h₂, h₃,
    fun i => (hΘ _).2 (hyp i), fun a b c e => hp a b c ((hΘ _).1 (by simpa [sub_eq_zero] using e))⟩

end Slices

namespace Slice
variable (S : Slice k g G)

theorem exists_comp_eq [Algebra k K] [Algebra k L] (hg : 2 ≤ g) {σ : K →ₐ[k] L} {θ : S.A →ₐ[k] L} (hθ : θ S.boundary ≠ 0)
    {C : GaloisCurve K g G} {C' : GaloisCurve L g G} (h : C.MapsTo (σ : K →+* L) C') (j : C'.Presentation (S.fibre θ)) :
    ∃ η : S.A →ₐ[k] K, σ.comp η = θ ∧ Nonempty (C.Presentation (S.fibre η)) := by
  algebraize [σ.toRingHom]
  obtain ⟨n₀, W₀, hW₀, ⟨j₀⟩⟩ := C.exists_presentation hg
  obtain ⟨j₁⟩ := h.nonempty_presentation j₀
  have hσ (a) : θ a ∈ σ.range := by_contra fun ha => by
    obtain ⟨δ, hδ⟩ := exists_derivation_eq_one (Rigidity.transcendental_iff_notMem_range (k := K).2 ha)
    obtain ⟨ξ, hξ, hl⟩ := (j.exists_keepsPlaces_iff ((S.isSmooth_fibre θ).2 hθ.isUnit) (δ.restrictScalars ℤ)).1
      ((j₁.exists_keepsPlaces_iff (hW₀.map _) _).2 ⟨0, zero_mem _, lifts_zero _ δ.map_algebraMap⟩)
    exact one_ne_zero (hδ.symm.trans congr($(S.eq_zero_of_lifts θ ((δ.restrictScalars k).toLinearMap ∘ₗ θ.toLinearMap)
      (by simp [add_comm, mul_comm]) hξ hl) a))
  obtain ⟨η, rfl⟩ := exists_algHom_comp_eq σ.injective hσ
  obtain ⟨C₁, ⟨j₂⟩⟩ := ((S.isSmooth_fibre η).2 (.mk0 _ fun e => hθ (by simp [e]))).exists_galoisCurve
  have h₁ : C₁.MapsTo (σ : K →+* L) C' := (j₂.mapsTo_iff S.chart.isStable.pos).2 (by rw [Cover.map_map]; exact ⟨j⟩)
  exact ⟨η, rfl, by simpa using (GaloisCurve.MapsTo.descend (σ := .id K) hg h₁ h).nonempty_presentation j₂⟩

theorem exists_product (ψ : S.chart.A →ₐ[k] A) (s : A →ₐ[k] k) {t : S.A →ₐ[k] k} (hψ : s.comp ψ = t.comp S.restrict) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : IsNoetherianRing R) (φ : S.chart.A →ₐ[k] R) (φ' : S.A →ₐ[k] R)
      (Ψ : R →ₐ[k] A), Ψ.comp φ = ψ ∧ s.comp (Ψ.comp φ') = t ∧ ∀ i, ∃ V ∈ vertical k (S.chart.fibre φ), ∀ l,
        s (Ψ (V (φ (S.chart.coordinate l) - φ' (S.restrict (S.chart.coordinate l))))) = if i = l then 1 else 0 := by
  have := S.chart.isCoordinates_coordinate.isNoetherianRing
  replace hψ (a) : s (ψ a) = t (S.restrict a) := congr($hψ a)
  refine ⟨S.chart.A ⊗[k] S.A, inferInstance, inferInstance, Algebra.FiniteType.isNoetherianRing S.chart.A _,
    Algebra.TensorProduct.includeLeft, Algebra.TensorProduct.includeRight,
    Algebra.TensorProduct.productMap ψ ((Algebra.ofId k _).comp t), by ext; simp, by ext; simp, fun i => ?_⟩
  obtain ⟨V, hV, D, e⟩ := S.exists_vertical t fun l => if i = l then 1 else 0
  obtain ⟨E, hE⟩ := exists_derivation_tensor V (-D)
  exact ⟨E, map_mem_vertical S.chart.isStable hV _ (by simp [hE]), fun l => by simpa [hE, hψ] using e l⟩

theorem exists_trait_of_chart (hg : 2 ≤ g) (T : Trait k) {ψ : S.chart.A →ₐ[k] T.O} {t : S.A →ₐ[k] k}
    (hψ : T.special.comp ψ = t.comp S.restrict) (h : ψ S.chart.boundary ≠ 0) {C : GaloisCurve T.K g G}
    (j : C.Presentation ((S.chart.fibre ψ).map (algebraMap T.O T.K))) :
    ∃ ψ : S.A →ₐ[k] T.O, T.special.comp ψ = t ∧ ψ S.boundary ≠ 0 ∧
      Nonempty (C.Presentation ((S.fibre ψ).map (algebraMap T.O T.K))) := by
  let v := IsScalarTower.toAlgHom k T.O T.K
  obtain ⟨R, _, _, _, φ, φ', Ψ, rfl, rfl, hV⟩ := S.exists_product ψ T.special hψ
  have := Ψ.toRingHom.domain_nontrivial
  have hu (a) : T.special (Ψ (φ a)) = T.special (Ψ (φ' (S.restrict a))) := congr($hψ a)
  rw [Cover.map_map] at j
  obtain ⟨L, _, _, _, _, σ, θ, C', hC, hΔ, ⟨j'⟩, hy, hs⟩ := exists_point hg (S.chart.isStable_fibre_map φ) T Ψ rfl
    (y := fun i => φ (S.chart.coordinate i) - φ' (S.restrict (S.chart.coordinate i))) (by simp [hu]) hV
    (by rw [Polynomial.map_map]; exact (S.chart.separable_map_iff (v.comp (Ψ.comp φ))).2 (by simpa [v] using h))
    (C := C) (by rw [Cover.map_map]; exact j)
  have e : θ.comp φ = (θ.comp φ').comp S.restrict := by
    obtain ⟨e, he, h⟩ := S.chart.isCoordinates_coordinate.exists_mul_eq (f := (Ideal.Quotient.mkₐ k (RingHom.ker θ)).comp φ)
      (f' := (Ideal.Quotient.mkₐ k _).comp (φ'.comp S.restrict)) (fun i => Ideal.Quotient.eq.2 (hy i))
      (Ideal.Quotient.liftₐ _ (T.special.comp Ψ) fun a ha => by simpa using hs a 1 0 (by simpa)) (AlgHom.ext hu)
    have := RingHom.ker_isPrime θ
    exact AlgHom.ext fun a => congrArg (Ideal.kerLiftAlg θ)
      (sub_eq_zero.1 ((mul_eq_zero.1 (h a)).resolve_right fun h => by simp [h] at he)).symm
  rw [Polynomial.map_map, ← AlgHom.comp_toRingHom, e, Chart.separable_map_iff, AlgHom.comp_apply, restrict_chart_boundary] at hΔ
  rw [Cover.map_map, ← AlgHom.comp_toRingHom, e, AlgHom.comp_toRingHom, ← Cover.map_map] at j'
  obtain ⟨η, hη, hj⟩ := S.exists_comp_eq hg hΔ.ne_zero hC j'
  replace hs (a b c) (h : η a * v b = v c) : T.special (Ψ (φ' a)) * T.special b = T.special c :=
    hs (φ' a) b c (by rw [← AlgHom.comp_apply, ← hη]; exact (map_mul σ ..).symm.trans (congrArg σ h))
  obtain ⟨ψ', rfl⟩ := exists_algHom_comp_eq (σ := v) (θ := η) (IsFractionRing.injective T.O T.K) fun a => by
    by_cases h₀ : η a = 0
    · exact h₀ ▸ zero_mem _
    obtain h | ⟨b, hb⟩ := ValuationRing.isInteger_or_isInteger T.O (η a)
    · exact h
    obtain ⟨b, rfl⟩ := IsUnit.of_map (T.special : T.O →+* k) b
      (.of_mul_eq_one_right _ ((hs a b 1 (by simp [v, hb, h₀])).trans (map_one _)))
    exact ⟨↑b⁻¹, by simp [v, hb]⟩
  refine ⟨ψ', AlgHom.ext fun a => ?_, fun h => hΔ.ne_zero (by simp [← hη, h]), by rwa [Cover.map_map]⟩
  simpa using (hs a 1 (ψ' a) (by simp)).symm

end Slice
end MainClauses.AnabelianReciprocity.Forms.Moduli
