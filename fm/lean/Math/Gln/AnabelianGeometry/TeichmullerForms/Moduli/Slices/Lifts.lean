import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Slices.Coordinates
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Hurwitz.Universal
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Covers.Admissible
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.NodalFibre

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
namespace Slices
open Series Polynomial Covers

variable {k k' A B R ι : Type} [Field k] [Field k'] [CommRing A] [CommRing B] [CommRing R] {G G' : Type} [Group G]
  [Fintype G] [Group G'] [Fintype G'] {g n : ℕ} {W : Cover G n A} {Δ p : A[X]} {q ξ : Series G n A}

variable (k A) in
abbrev ratAlgebra [CharZero k] [Algebra k A] : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra

theorem lifts_map_iff (φ : A →+* R) {t : R →+* B} {δ : R →+ B} (hδ : ∀ a b, δ (a * b) = δ a * t b + t a * δ b)
    {ξ : Series G n B} : (W.map φ).Lifts t δ ξ ↔ W.Lifts (t.comp φ) (δ.comp φ) ξ := by
  rw [Cover.Lifts, Cover.Lifts, ← Cover.map_map]
  refine ⟨fun h w hw => h _ (W.map_mem φ hw), fun h w hw => ?_⟩
  induction hw using Hurwitz.ring_induction with
  | base w hw => exact h w hw
  | add f f' _ _ e e' => simpa only [map_add, mul_add, add_add_add_comm] using add_mem e e'
  | smul b f hf e =>
    have : mapCoeff δ (b • f) = δ b • Series.map t f + t b • mapCoeff δ f := by ext; simp [hδ]
    rw [this, map_const_smul, map_smul, mul_smul_comm, add_assoc, ← smul_add]
    exact add_mem (Subalgebra.smul_mem _ ((W.map φ).map_mem t hf) _) (Subalgebra.smul_mem _ e _)

theorem lifts_zero (t : A →+* B) {δ : A →+ B} (h : ∀ a, δ a = 0) : W.Lifts t δ 0 := fun w _ => by
  simp [show mapCoeff δ w = 0 from Series.ext fun _ _ => h _]

theorem lifts_congr {t : A →+* B} {δ : A →+ B} {ξ ξ' : Series G n B} (h : W.Lifts t δ ξ)
    (e : ∀ q ∈ (W.map t).dualizing ^ 2, residue (ξ' * q) = residue (ξ * q)) : W.Lifts t δ ξ' := fun w hw => by
  have : (ξ' - ξ) * deriv (Series.map t w) ∈ (W.map t).ring := (Cover.mem_ring_iff _).2 fun f hf => by
    rw [mul_left_comm, sub_mul, map_sub, sub_eq_zero]
    exact e _ (sq (W.map t).dualizing ▸ Submodule.mul_mem_mul hf (Cover.deriv_mem_dualizing _ (W.map_mem t hw)))
  convert add_mem (h w hw) this using 1; ring

theorem mem_of_lifts {t : A →+* B} {δ : A →+ B} {ξ : Series G n B} (h : W.Lifts t δ ξ) : ξ ∈ (W.map t).ring := by
  have e := mapCoeff_poly (G := G) (n := n) δ X
  rw [aeval_X] at e
  simpa [deriv_coord] using sub_mem (h _ W.coord_mem) (e ▸ (W.map t).poly_mem _ : mapCoeff δ coord ∈ (W.map t).ring)

variable (W) in
def IsFlow [Algebra k A] (D : Derivation k A A) (p : A[X]) : Prop := W.Lifts (.id A) D.toLinearMap.toAddMonoidHom (poly p)

theorem lifts_sum [Algebra k A] [Fintype ι] {D : ι → Derivation k A A} {p : ι → A[X]} (h : ∀ i, IsFlow W (D i) (p i))
    (t : A →+* B) (c : ι → B) {δ : A →+ B} (e : ∀ a, δ a = ∑ i, c i * t (D i a)) :
    W.Lifts t δ (poly (∑ i, c i • (p i).map t)) := fun w hw => by
  have := (W.map t).ring.sum_mem (t := .univ) fun i _ =>
    Subalgebra.smul_mem _ (W.map_mem t (W.map_id ▸ h i w hw)) (c i)
  convert this using 1
  simp only [map_add, smul_add, Finset.sum_add_distrib, map_mul, map_poly, map_deriv, Series.map_id, map_sum, map_smul,
    Finset.sum_mul, smul_mul_assoc, add_left_inj]
  ext; simp [e]

theorem IsFlow.lifts [Algebra k A] {D : Derivation k A A} (h : IsFlow W D p) (t : A →+* B) (c : B) {δ : A →+ B}
    (e : ∀ a, δ a = c * t (D a)) : W.Lifts t δ (poly (c • p.map t)) := by
  simpa only [Fintype.sum_unique] using lifts_sum (fun _ : Unit => h) t (fun _ => c) (δ := δ) (by simpa)

theorem isFlow_map_iff [Algebra k B] (φ : A →+* B) {D : Derivation k B B} {p : B[X]} :
    IsFlow (W.map φ) D p ↔ W.Lifts φ (D.toLinearMap.toAddMonoidHom.comp φ) (poly p) :=
  lifts_map_iff φ (IsTangent.derivation D).leibniz

theorem IsFlow.map [Algebra k A] [Algebra k' B] {D : Derivation k A A} (h : IsFlow W D p) (φ : A →+* B)
    {D' : Derivation k' B B} (e : ∀ a, D' (φ a) = φ (D a)) : IsFlow (W.map φ) D' (p.map φ) :=
  (isFlow_map_iff φ).2 (one_smul B (p.map φ) ▸ h.lifts φ 1 (by simpa))

def pairing : A[X] →ₗ[A] Series G n A →ₗ[A] A := (LinearMap.mul A _).compr₂ residue ∘ₗ poly.toLinearMap

omit [Group G] in
theorem pairing_apply (p : A[X]) (q : Series G n A) : pairing p q = residue (poly p * q) := rfl

omit [Group G] in
@[simp] theorem pairing_map (φ : A →+* B) (p : A[X]) (q : Series G n A) :
    pairing (p.map φ) (Series.map φ q) = φ (pairing p q) := by
  rw [pairing_apply, pairing_apply, ← residue_map, map_mul (Series.map φ), map_poly]

theorem pairing_congr [Algebra ℚ A] (h : W.IsAdmissible Δ) {p' : A[X]} (e : Δ ∣ p - p') (hq : q ∈ W.dualizing ^ 2) :
    pairing p q = pairing p' q := by
  obtain ⟨r, e⟩ := e
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, e, pairing_apply, map_mul poly, mul_right_comm]
  exact W.ring_le_dualizing (h.poly_mul_mem hq) _ (W.poly_mem r)

theorem map_mem_sq {W' : Cover G' n B} (F : Series G n A →+* Series G' n B) (h : ∀ f ∈ W.dualizing, F f ∈ W'.dualizing)
    (hq : q ∈ W.dualizing ^ 2) : F q ∈ W'.dualizing ^ 2 := by
  rw [sq] at hq ⊢
  exact Submodule.mul_induction_on hq (fun a ha b hb => map_mul F a b ▸ Submodule.mul_mem_mul (h a ha) (h b hb))
    fun a b ha hb => map_add F a b ▸ add_mem ha hb

theorem map_mem_quadratic (φ : A →+* B) (hq : q ∈ W.quadratic) : Series.map φ q ∈ (W.map φ).quadratic :=
  ⟨⟨map_mem_sq _ (fun _ => map_dualizing φ) hq.1.1, map_mem_degreeLE φ hq.1.2⟩, map_mem_invariants φ hq.2⟩

variable (W) in
def IsVertical (p : A[X]) : Prop := ∀ q ∈ W.quadratic, pairing p q = 0

theorem IsVertical.map [Algebra ℚ A] (hW : W.IsStable g Δ) (h : IsVertical W p) (φ : A →+* B) :
    IsVertical (W.map φ) (p.map φ) := fun _ =>
  apply_mem (hW.quadratic_map φ).2.2 (pairing (p.map φ)) ⊥ fun q hq => by simp [h q hq]

theorem IsVertical.exists_lifts [CharZero k] {t : A →+* k} {δ : A →+ k} {p : k[X]} (hp : IsVertical (W.map t) p)
    (h : W.Lifts t δ (poly p)) : ∃ ξ ∈ degreeLE G n k 2, W.Lifts t δ ξ := by
  have : pairing p ∈ ((W.map t).differentials 2).dualAnnihilator := (Submodule.mem_dualAnnihilator _).2 fun q hq => by
    have e (γ : G) : pairing p (γ • q) = pairing p q := by
      rw [pairing_apply, ← smul_poly γ, ← smul_mul', residue_group_smul]; rfl
    rw [← hp (average q) ⟨?_, average_mem_invariants q⟩, average_apply, map_smul, map_sum]
    · simp only [e, inv_card_smul_sum]
    rw [average_apply]
    exact Submodule.smul_mem _ _ (sum_mem fun γ _ => ⟨map_mem_sq (MulSemiringAction.toRingHom G _ γ)
      (fun _ => smul_dualizing γ) hq.1, fun i j => hq.2 _ j⟩)
  rw [Cover.differentials, Subspace.dualAnnihilator_inf_eq] at this
  obtain ⟨l, hl, l', hl', e⟩ := Submodule.mem_sup.1 this
  rw [Submodule.mem_dualAnnihilator] at hl hl'
  obtain ⟨ξ, hξ⟩ := exists_residue_mul_eq l' hl'
  simp only [Series.map_id] at hξ
  refine ⟨ξ, fun i j hj => ?_, lifts_congr h fun q hq => ?_⟩
  · rw [← sub_sub_cancel 1 j, ← residue_mul_monomialAt, hξ]
    exact hl' _ (monomialAt_mem_degreeLE _ (by omega))
  · rw [hξ, ← pairing_apply, ← e, LinearMap.add_apply, hl q hq, zero_add]

theorem exists_isVertical [Algebra ℚ B] {t : A →+* B} {Δ : B[X]} (hW : (W.map t).IsAdmissible Δ) {δ : A →+ B}
    {ξ : Series G n B} (hξ : ξ ∈ degreeLE G n B 2) (h : W.Lifts t δ ξ) :
    ∃ p, IsVertical (W.map t) p ∧ W.Lifts t δ (poly p) := by
  have h' : W.Lifts t δ (average ξ) := fun w hw => by
    rw [average_apply, ← inv_card_smul_sum (G := G) (A := B) (mapCoeff δ w), smul_mul_assoc, ← smul_add, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Subalgebra.smul_mem _ (sum_mem fun γ _ => ?_) _
    rw [← smul_inv_smul γ w]
    exact (W.map t).smul_mem γ _ (h _ (W.smul_mem γ⁻¹ w hw))
  have hd : average ξ ∈ degreeLE G n B 2 := by
    rw [average_apply]
    exact Submodule.smul_mem _ _ (sum_mem fun γ _ i j => hξ _ j)
  obtain ⟨f, H⟩ := exists_isGenerator hW
  obtain ⟨p, hp⟩ := H.exists_sub_mul_mem (mem_of_lifts h') (average_mem_invariants ξ)
  have e (q) (hq : q ∈ (W.map t).dualizing ^ 2) : residue (poly p * q) = residue (average ξ * q) := by
    rw [sq] at hq
    refine Submodule.mul_induction_on hq (fun a ha b hb => ?_) fun a b ha hb => by simp only [mul_add, map_add, ha, hb]
    have := ha _ (H.mul_mem_ring (sub_mem (mem_of_lifts h') ((W.map t).poly_mem p)) hp hb)
    rwa [mul_left_comm, sub_mul, map_sub, sub_eq_zero, eq_comm] at this
  exact ⟨p, fun q hq => (e q hq.1.1).trans (residue_mul_eq_zero hd hq.1.2 (by norm_num)), lifts_congr h' e⟩

theorem smul_eq_sum [IsDomain A] [Algebra ℚ A] (hW : W.IsStable g Δ) {p : Fin (3 * g - 3) → A[X]}
    {f : Fin (3 * g - 3) → Series G n A} (hf : ∀ i, f i ∈ W.quadratic) {a : A} (ha : a ≠ 0)
    (h : ∀ i j, pairing (p i) (f j) = if i = j then a else 0) (hq : q ∈ W.quadratic) :
    a • q = ∑ i, pairing (p i) q • f i := by
  have := algebraRat.charZero A
  obtain ⟨K, _, _, η, hη⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (η : A →+* K), Function.Injective η :=
    ⟨FractionRing A, inferInstance, inferInstance, _, IsFractionRing.injective A _⟩
  have ha' : η a ≠ 0 := (map_ne_zero_iff η hη).2 ha
  let L : (W.map η).quadratic →ₗ[K] Fin (3 * g - 3) → K := .pi fun i => pairing ((p i).map η) ∘ₗ Submodule.subtype _
  have := ((hW.map η).quadratic_map (.id K)).1
  have hL : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [(hW.map η).finrank_quadratic])).2 fun c =>
      ⟨∑ i, (c i / η a) • ⟨_, map_mem_quadratic η (hf i)⟩, funext fun i => by simp [L, h, apply_ite η, ha']⟩
  refine injective_map hη (congrArg Subtype.val (@hL ⟨_, map_mem_quadratic η (Submodule.smul_mem _ a hq)⟩
    ⟨_, map_mem_quadratic η (sum_mem fun i _ => Submodule.smul_mem _ _ (hf i))⟩ (funext fun i => ?_)))
  simp [L, h, apply_ite η, mul_comm]

theorem exists_dual [CharZero k] [Algebra k A] [Fintype ι] [DecidableEq ι] (hW : W.IsStable g Δ) (u : A →ₐ[k] k)
    (p : ι → A[X]) (h : ∀ j, ∃ q ∈ (W.map (u : A →+* k)).quadratic,
      ∀ i, pairing ((p i).map (u : A →+* k)) q = if i = j then 1 else 0) :
    ∃ (a : A) (f : ι → Series G n A), u a = 1 ∧ (∀ i, f i ∈ W.quadratic) ∧
      ∀ i j, pairing (p i) (f j) = if i = j then a else 0 := by
  let := ratAlgebra k A
  have : RingHomSurjective (u : A →+* k) := ⟨fun c => ⟨_, u.commutes c⟩⟩
  have (j : ι) : ∃ f ∈ W.quadratic, ∀ i, u (pairing (p i) f) = if i = j then 1 else 0 := by
    obtain ⟨q, hq, h⟩ := h j
    obtain ⟨f, hf, rfl⟩ := apply_mem (hW.quadratic_map _).2.2 .id (W.quadratic.map (mapₛₗ (u : A →+* k)))
      (fun f hf => ⟨f, hf, rfl⟩) hq
    exact ⟨f, hf, by simpa using h⟩
  choose f hf h using this
  let M : Matrix ι ι A := .of fun i j => pairing (p i) (f j)
  refine ⟨M.det, fun j => ∑ l, M.adjugate l j • f l, ?_, fun j => sum_mem fun l _ => Submodule.smul_mem _ _ (hf l),
    fun i j => ?_⟩
  · rw [u.map_det, show u.mapMatrix M = 1 from Matrix.ext fun i j => h j i, Matrix.det_one]
  · simpa [Matrix.mul_apply, Matrix.one_apply, M, mul_comm] using congr($(M.mul_adjugate) i j)

section quotient
variable {π : G' →* G} {W' : Cover G' n A}

theorem residue_pushforward (hπ : Function.Surjective π) (f : Series G' n A) : residue (pushforward hπ f) = residue f := by
  classical
  simp only [residue_apply, coeff_pushforward, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fintype.sum_prod_type']
  have e (γ : G) (κ : π.ker) : π (κ * Function.surjInv hπ γ) = γ := by
    rw [map_mul, κ.2, one_mul, Function.surjInv_eq hπ]
  refine Fintype.sum_bijective (fun a : G × π.ker => a.2 * Function.surjInv hπ a.1) ⟨fun a b h => ?_, fun γ =>
    ⟨(π γ, ⟨γ / Function.surjInv hπ (π γ), by simp [Function.surjInv_eq hπ]⟩), by simp⟩⟩ _ _ fun _ => rfl
  have h₁ : a.1 = b.1 := by simpa only [e] using congrArg π h
  exact Prod.ext h₁ (by simpa [h₁] using h)

theorem pairing_comap (hπ : Function.Surjective π) (p : A[X]) (q : Series G n A) :
    pairing p (comap π q) = Nat.card π.ker * pairing p q := by
  rw [pairing_apply, ← comap_poly π, ← map_mul, ← residue_pushforward hπ, pushforward_comap, map_smul]; rfl

theorem comap_mem_quadratic (h : W.IsQuotient π W') (hq : q ∈ W.quadratic) : comap π q ∈ W'.quadratic := by
  refine ⟨⟨map_mem_sq (comap π).toRingHom (fun f hf w hw => ?_) hq.1.1, fun i j => hq.1.2 _ j⟩, fun γ => ?_⟩
  · rw [← residue_pushforward h.1, ← hf (pushforward h.1 w) (h.2.ge (comap_pushforward_mem h.1 hw))]
    simp only [pushforward, LinearMap.sum_apply, Finset.mul_sum, AlgHom.toLinearMap_apply, map_mul]
    congr! 3 with κ
    ext; simp [show π κ = 1 from κ.2, Function.surjInv_eq h.1]
  · conv_rhs => rw [← mem_invariants.1 hq.2 (π γ)]
    ext; simp

theorem IsFlow.quotient [Algebra k A] {D : Derivation k A A} (hD : IsFlow W' D p) (h : W.IsQuotient π W') :
    IsFlow W D p := fun w hw => by
  rw [h.2] at hw
  rw [Cover.map_id, h.2, Subalgebra.mem_comap, map_add, map_mul, comap_poly, ← W'.map_id]
  exact hD _ hw

end quotient

theorem eq_of_map_eq [CharZero k] [Algebra k A] [Algebra.FiniteType k A] [Algebra k B] [IsDomain B] (hW : W.IsUniversal k)
    {f f' : A →ₐ[k] B} (h : W.map (f : A →+* B) = W.map (f' : A →+* B)) (t : B →ₐ[k] k) (ht : t.comp f = t.comp f') :
    f = f' := by
  wlog hB : IsNoetherianRing B generalizing B
  · let F := Algebra.TensorProduct.productMap f f'
    have h₁ : Algebra.FiniteType k (TensorProduct k A A) := .trans (S := A) inferInstance inferInstance
    have h₂ : Algebra.FiniteType k F.range := .of_surjective _ F.rangeRestrict_surjective
    refine congrArg F.range.val.comp (this (f := f.codRestrict F.range fun a => ⟨a ⊗ₜ 1, by simp [F]⟩)
      (f' := f'.codRestrict F.range fun a => ⟨1 ⊗ₜ a, by simp [F]⟩) ?_ (t.comp F.range.val) ht
      (Algebra.FiniteType.isNoetherianRing k _))
    refine Cover.ext (Subalgebra.ext fun w => ?_)
    simp only [← Cover.map_mem_iff _ (F.range.val : F.range →+* B) Subtype.val_injective, Cover.map_map]
    exact iff_of_eq congr(_ ∈ ($h).ring)
  obtain ⟨I, hI⟩ : ∃ I : Ideal B, ∀ J, I ≤ J ↔ ∀ a, f a - f' a ∈ J :=
    ⟨.span (Set.range fun a => f a - f' a), fun J => Ideal.span_le.trans Set.range_subset_iff⟩
  have key {R : Type} [CommRing R] [Algebra k R] (π : B →ₐ[k] R) (hπ : (I ^ 2).map π = ⊥) : π.comp f = π.comp f' := by
    refine (hW R (I.map π) (by rwa [← Ideal.map_pow]) (W.map ((π.comp f : A →ₐ[k] R) : A →+* R)) ((Ideal.Quotient.mkₐ k _).comp (π.comp f))
      (by rw [Cover.map_map, AlgHom.comp_toRingHom, ← Ideal.Quotient.mkₐ_toRingHom k, AlgHom.toRingHom_eq_coe])).unique ⟨rfl, rfl⟩
      ⟨AlgHom.ext fun a => (Ideal.Quotient.eq.2 ?_).symm, ?_⟩
    · simpa using Ideal.mem_map_of_mem π ((hI I).1 le_rfl a)
    · rw [AlgHom.comp_toRingHom, AlgHom.comp_toRingHom, ← Cover.map_map, ← h, Cover.map_map]
  have h₂ : I ≤ I ^ 2 := (hI _).2 fun a =>
    Ideal.Quotient.eq.1 (AlgHom.congr_fun (key (Ideal.Quotient.mkₐ k (I ^ 2)) (Ideal.map_quotient_self _)) a)
  obtain e | e := (I.isIdempotentElem_iff_eq_bot_or_top (IsNoetherian.noetherian I)).1
    (le_antisymm Ideal.mul_le_left (sq I ▸ h₂))
  · exact AlgHom.ext fun a => sub_eq_zero.1 ((hI ⊥).1 e.le a)
  · refine (RingHom.ker_ne_top t (top_unique (e ▸ (hI _).2 fun a => ?_))).elim
    simpa [sub_eq_zero] using congr($ht a)

end Slices
end MainClauses.AnabelianReciprocity.Forms.Moduli
