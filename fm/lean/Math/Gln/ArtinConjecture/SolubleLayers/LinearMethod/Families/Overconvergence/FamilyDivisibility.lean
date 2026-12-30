import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Values
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.DivisibilityAtPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.EdgeFilters
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.DivisionWithRemainder
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra
variable {p : ℕ} [Fact p.Prime] {G H A A₁ I : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁]
  {E : Edge p G} {E' : Edge p H} {φ : G →ₜ* H} {x : A →+* Ultra ℂ_[p]} {Θ F : E.𝔸 A}

theorem regular_of_primitive (h : Θ.Primitive) : Regular E Θ := fun _ => E.mem_of_primitive_mul _ h
theorem regular_algebraMap {a : Iwasawa A G} (h : Iwasawa.IsPrimitive a) : Regular E (algebraMap _ (E.𝔸 A) a) := fun F => by
  rw [IsScalarTower.algebraMap_eq A (Iwasawa A G), ← Ideal.map_map]
  refine FlatRegular.mem_map_of_mul_mem fun r => ?_
  rw [← ker_residue, ← Iwasawa.ker_mapCoeff (p := p) _ (IsNoetherian.noetherian _), RingHom.mem_ker, map_mul]
  exact mul_left_mem_nonZeroDivisors_eq_zero_iff h.residue_mem_nonZeroDivisors
theorem regular_eul {P : Polynomial A} (hP : P.coeff 0 = 1) {g : G} (hg : ¬ IsOfFinOrder g) : Regular E (eul E P g) := 
  regular_algebraMap (Iwasawa.isPrimitive_aeval hg fun e => by simpa [hP] using congrArg (·.coeff 0) e)
theorem isUnit_eul {P : Polynomial A} (hP : P.coeff 0 = 1) : IsUnit (eul E P E.γ) := by
  obtain ⟨Q, e, ne⟩ := (P.map (residue A)).exists_eq_pow_rootMultiplicity_mul_and_not_dvd (fun e => by simpa [hP] using congrArg (·.coeff 0) e) 1
  generalize (P.map (residue A)).rootMultiplicity 1 = n at e
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective _ residue_surjective Q
  have := IsLocalHom.of_surjective (Iwasawa.aug A G).toRingHom fun a => ⟨_, (Iwasawa.aug A G).commutes a⟩
  have u : IsUnit (Q.aeval (Iwasawa.of A E.γ)) := this.1 _ (by simpa [← Polynomial.aeval_algHom_apply] using mt Polynomial.dvd_iff_isRoot.2 ne)
  let f := (algebraMap _ (E.𝔸 A)).comp (Polynomial.aeval (R := A) (Iwasawa.of A E.γ)).toRingHom
  have le : RingHom.ker (Polynomial.mapRingHom (residue A)) ≤ (E.𝕀 A).comap f := by
    rw [Polynomial.ker_mapRingHom, ker_residue]
    exact Ideal.map_le_iff_le_comap.2 fun a h => Ideal.mem_map_of_mem (algebraMap (Iwasawa A G) _) (by simpa using E.algebraMap_mem_I h)
  refine (isLocalHom_of_le_jacobson_bot _ (IsAdicComplete.le_jacobson_bot (E.𝕀 A))).1 (f P) ?_
  rw [(Ideal.Quotient.eq (x := f P) (y := f ((.X - 1) ^ n * Q))).2 (by rw [← map_sub]; exact le (by simp [e]))]
  refine IsUnit.map _ ?_
  rw [map_mul, map_pow]
  exact (IsUnit.pow n (E.isUnit_of_sub_mem E.γ_mem E.ℓ_γ (by simp))).mul (u.map (algebraMap _ (E.𝔸 A)))
theorem Regular.mul (h : Regular E Θ) (k : Regular E F) : Regular E (Θ * F) := fun _ e => k _ (h _ (by rwa [← mul_assoc]))
theorem Regular.mem_of_mul (h : Regular E Θ) (J : Ideal A) (k : Θ * F ∈ J.map (algebraMap A _)) : F ∈ J.map (algebraMap A _) := 
  FlatRegular.of_le_jacobson h (FamilyDivisibility.le_jacobson E) k
theorem Regular.mem_nonZeroDivisors (h : Regular E Θ) : Θ ∈ nonZeroDivisors _ := 
  mem_nonZeroDivisors_iff_left.2 fun F => by simpa using h.mem_of_mul (F := F) ⊥

section
variable {P Q R P' Q' : Bool → E.𝔸 A}
theorem Sim.refl (P : Bool → E.𝔸 A) : Sim E P P := ⟨1, 1, by simp⟩
theorem Sim.symm (h : Sim E P Q) : Sim E Q P := by
  obtain ⟨b, u, e, h⟩ := h
  have un := IsUnit.mul_iff.1 (e ▸ u.isUnit.map (algebraMap A (E.units.𝔸 A)))
  choose c hc using fun t => (show IsUnit (b t) by cases t; exacts [un.2, un.1]).exists_left_inv
  refine ⟨c, u⁻¹, left_inv_eq_right_inv (a := b true * b false) ?_ ?_, fun t => ?_⟩
  · rw [mul_mul_mul_comm, hc, hc, one_mul]
  · rw [e, ← map_mul, u.mul_inv, map_one]
  · rw [h, ← mul_assoc, ← map_mul, hc, map_one, one_mul]
theorem Sim.trans (h : Sim E P Q) (k : Sim E Q R) : Sim E P R := 
  let ⟨b, u, e, h⟩ := h; let ⟨c, v, f, k⟩ := k
  ⟨fun t => c t * b t, v * u, by rw [mul_mul_mul_comm, e, f, Units.val_mul, map_mul], fun t => by rw [k, h, map_mul, mul_assoc]⟩
theorem Sim.mul (h : Sim E P Q) (k : Sim E P' Q') : Sim E (P * P') (Q * Q') := 
  let ⟨b, u, e, h⟩ := h; let ⟨c, v, f, k⟩ := k
  ⟨fun t => b t * c t, u * v, by rw [mul_mul_mul_comm, e, f, Units.val_mul, map_mul],
    fun t => by rw [Pi.mul_apply, Pi.mul_apply, k, h, map_mul, mul_mul_mul_comm]⟩

theorem FamilyDivisibility.map_const (k : E.IsHom E' φ) (j : A →+* A₁) [IsLocalHom j] (a : A) : Edge.map k j (algebraMap A _ a) = algebraMap A₁ _ (j a) := by
  rw [IsScalarTower.algebraMap_apply A (Iwasawa A G), Edge.map_algebraMap, Iwasawa.mapCoeff_algebraMap, AlgHom.commutes]; rfl
theorem sim_unit (u : Bool → Aˣ) : Sim E P fun t => algebraMap A _ (u t) * P t := 
  ⟨fun t => algebraMap A _ (u t), u true * u false, by simp, fun t => by rw [FamilyDivisibility.map_const]; rfl⟩
theorem Sim.associated (h : Sim E P Q) (t : Bool) : Associated (P t) (Q t) := by
  obtain ⟨b, u, e, h⟩ := h
  have un := IsUnit.mul_iff.1 (e ▸ u.isUnit.map (algebraMap A (E.units.𝔸 A)))
  rw [h]
  exact associated_unit_mul_right _ _ (.map _ (by cases t; exacts [un.2, un.1]))
theorem Sim.map (h : Sim E P Q) (k : E.IsHom E' φ) (j : A →+* A₁) [IsLocalHom j] :
    Sim E' (fun t => Edge.map k j (P t)) fun t => Edge.map k j (Q t) := by
  obtain ⟨b, u, e, h⟩ := h
  let ψ : E.D →ₜ* E'.D := ⟨(φ.comp E.incl).toMonoidHom.codRestrict E'.D fun d => k.mem d d.2, (φ.comp E.incl).continuous.subtype_mk _⟩
  have k' : E.units.IsHom E'.units ψ := ⟨fun _ _ => trivial, fun d _ => k.ker d d.2⟩
  refine ⟨fun t => Edge.map k' j (b t), u.map j, by rw [← map_mul, e, FamilyDivisibility.map_const]; rfl, fun t => ?_⟩
  beta_reduce
  rw [h, map_mul, Edge.map_map _ _ _ _ (k.comp E.isHom_incl), Edge.map_map _ _ _ _ (E'.isHom_incl.comp k')]; rfl
theorem Sim.cancel (k : Θ ∈ nonZeroDivisors _) (h : Sim E (fun t => Θ * P t) fun t => Θ * Q t) : Sim E P Q := 
  let ⟨b, u, e, h⟩ := h; ⟨b, u, e, fun t => (mul_cancel_left_mem_nonZeroDivisors k).1 ((h t).trans (mul_left_comm _ _ _))⟩

variable [IsAdicComplete (maximalIdeal A) A]

theorem Sim.twist (h : Sim E P Q) (η : G →* Aˣ) (hη : ∀ g, (η g : A) - 1 ∈ maximalIdeal A) :
    Sim E (fun t => E.twist η hη (P t)) fun t => E.twist η hη (Q t) := by
  obtain ⟨b, u, e, h⟩ := h
  have sq : (E.twist η hη).comp (E.ofD A) = (E.ofD A).comp (E.units.twist (η.comp E.incl.toMonoidHom) fun _ => hη _) := by
    have := Iwasawa.ringHom_ext' (p := p) (maximalIdeal (Iwasawa A G)) (F := (Edge.twist₀ η hη).comp (Iwasawa.push A E.incl).toRingHom)
      (F' := (Iwasawa.push A E.incl).toRingHom.comp (Edge.twist₀ (η.comp E.incl.toMonoidHom) fun _ => hη _)) (PComplete.mem_maximalIdeal p _)
      (fun g h => hη g (by simpa using IsUnit.map (Iwasawa.aug A G) h)) (by simp) (by simp)
    refine Bdry.hom_ext (E.𝕀 A) (fun a h => ?_) fun a => ?_ <;> simp only [RingHom.comp_apply, Edge.map_algebraMap, Edge.twist_algebraMap]
    · exact Ideal.mem_map_of_mem _ ((E.extends_twist η hη).le (E.isHom_incl.I_le (.id A) h))
    · rw [Iwasawa.mapCoeff_id, Iwasawa.mapCoeff_id]; exact congrArg _ (RingHom.congr_fun this a)
  refine ⟨fun t => E.units.twist (η.comp E.incl.toMonoidHom) (fun _ => hη _) (b t), u, ?_, fun t => ?_⟩
  · rw [← map_mul, e, IsScalarTower.algebraMap_apply A (Iwasawa A E.D), Edge.twist_algebraMap, AlgEquiv.commutes]
  · beta_reduce; rw [h, map_mul, ← RingHom.comp_apply, sq, RingHom.comp_apply]

theorem Regular.dvd (h : Regular E Θ) (k : Dense fun x => ∃ y : Pt p A, y.x = x ∧ E.spec y.f Θ ∣ E.spec y.f F) : Θ ∣ F := by
  let S := {K : Ideal A // ∀ J : Ideal A, F ∈ Ideal.span {Θ} ⊔ J.map (algebraMap A _) → F ∈ Ideal.span {Θ} ⊔ (J ⊓ K).map (algebraMap A _)}
  refine Ideal.mem_span_singleton.1 (FamilyDivisibility.krull (FamilyDivisibility.le_jacobson E) fun n => ?_)
  obtain ⟨K, hK⟩ := CA.chevalley (fun K : S => K.1) (fun a b => ⟨⟨a.1 ⊓ b.1, fun J h => by
    rw [← inf_assoc]; exact b.2 _ (a.2 J h)⟩, inf_le_left, inf_le_right⟩) (eq_bot_iff.2 fun a ha => k a (by
      rintro _ ⟨y, rfl, d⟩
      exact congrArg Subtype.val (show y.f a = 0 from FamilyDivisibility.krull (K := ⊥) (maximalIdeal_le_jacobson _) fun n =>
        Ideal.mem_sup_right (Ideal.mem_iInf.1 ha ⟨(maximalIdeal _ ^ n).comap y.f, fun J k => FamilyDivisibility.mem_inf E y.f h d k n⟩)))) n
  rw [← Ideal.map_pow]
  have := sup_le_sup_left (α := Ideal (E.𝔸 A)) (Ideal.map_mono (f := algebraMap A (E.𝔸 A)) ((inf_le_right (a := ⊤)).trans hK)) (Ideal.span {Θ})
  exact this (K.2 ⊤ (by simp [Ideal.map_top]))

theorem FamilyDivisibility.sim_of_spec (h : ∀ t, (P t).Primitive) {B : I → Type} [∀ i, CommRing (B i)] [∀ i, IsLocalRing (B i)] [∀ i, IsNoetherianRing (B i)]
    [∀ i, PComplete p (B i)] (f : ∀ i, A →+* B i) [∀ i, IsLocalHom (f i)] (hf : ∀ a, (∀ i, f i a = 0) → a = 0)
    (k : ∀ i, Sim E (fun t => E.spec (f i) (P t)) fun t => E.spec (f i) (Q t)) : Sim E P Q := by
  choose b u e k using k
  choose c h1 h2 using fun t => E.exists_eq_ofD_mul_of_spec f hf (h t) (b · t) (k · t)
  replace e i : E.units.spec (f i) (c true * c false) = algebraMap (B i) _ (u i) := by rw [map_mul, h2, h2, e]
  obtain ⟨a, ha⟩ := E.units.exists_measure_of_spec f hf fun i => ⟨algebraMap (B i) _ (u i), e i⟩
  have h3 i : f i (Iwasawa.aug A _ a) = u i := by
    have := e i
    rw [ha, (E.units.extends_spec _).eq, IsScalarTower.algebraMap_apply (B i) (Iwasawa (B i) E.D)] at this
    simpa using congrArg (Iwasawa.aug _ _) (E.units.algebraMap_injective this)
  obtain ⟨i, -⟩ := not_forall.1 (mt (hf 1) one_ne_zero)
  obtain ⟨v, hv⟩ := IsUnit.of_map (f i) _ (h3 i ▸ (u i).isUnit)
  exact ⟨c, v, sub_eq_zero.1 (E.units.eq_zero_of_spec f hf fun i => by rw [map_sub, e, FamilyDivisibility.map_const, hv, h3, sub_self]), h1⟩

theorem Sim.of_dense (h : ∀ t, (P t).Primitive)
    (k : Dense fun x => ∃ y : Pt p A, y.x = x ∧ Sim E (fun t => E.spec y.f (P t)) fun t => E.spec y.f (Q t)) : Sim E P Q := by
  refine FamilyDivisibility.sim_of_spec h (fun y : {y : Pt p A // Sim E (fun t => E.spec y.f (P t)) fun t => E.spec y.f (Q t)} => y.1.f) (fun a h => k a ?_) (·.2)
  rintro _ ⟨y, rfl, s⟩
  exact congrArg Subtype.val (h ⟨y, s⟩)
end


end ArtinSoluble.L.Fam
