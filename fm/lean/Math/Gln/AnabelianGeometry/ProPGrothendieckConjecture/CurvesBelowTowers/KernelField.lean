import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck

theorem rep_ext {F Ω : Type} [Field F] [Field Ω] (e : F →+* Ω) (O : ValuationSubring F) :
    ∃ V : ValuationSubring Ω, ∀ z, e z ∈ V ↔ z ∈ O := by
  obtain ⟨V, hV⟩ := (O.toLocalSubring.map e).exists_le_valuationSubring
  obtain ⟨h1, h2⟩ := LocalSubring.le_def.1 hV
  have h3 : ∀ z ∈ O, e z ∈ V := fun z hz => h1 ⟨z, hz, rfl⟩
  refine ⟨V, fun z => ⟨fun hz => ?_, h3 z⟩⟩
  by_contra hn
  have z0 : z ≠ 0 := fun h => hn (h ▸ O.zero_mem)
  have hi := (O.mem_or_inv_mem z).resolve_left hn
  obtain ⟨⟨_, w, hw, rfl⟩, hw'⟩ := (h2.map_nonunit ⟨e z⁻¹, z⁻¹, hi, rfl⟩ (IsUnit.of_mul_eq_one ⟨e z, hz⟩ (Subtype.ext (by
    change e z⁻¹ * e z = 1
    rw [← map_mul, inv_mul_cancel₀ z0, map_one])))).exists_right_inv
  have h4 : e z⁻¹ * e w = 1 := congrArg Subtype.val hw'
  rw [← map_mul, ← map_one e, e.injective.eq_iff, inv_mul_eq_one₀ z0] at h4
  exact hn (h4 ▸ hw)

section
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

theorem rep_top [Algebra.IsAlgebraic F Ω] (V : ValuationSubring Ω) (h : ∀ a : F, algebraMap F Ω a ∈ V) : V = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  let _ : Algebra F V := ((algebraMap F Ω).codRestrict V h).toAlgebra
  have : IsScalarTower F V Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1
    ((Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral.tower_top (A := V))
  exact y.2

theorem rep_fix [IsGalois F Ω] (H : Subgroup (Ω ≃ₐ[F] Ω)) (hH : IsClosed (H : Set (Ω ≃ₐ[F] Ω))) (t : Ω ≃ₐ[F] Ω)
    (ht : ∀ x, (∀ s ∈ H, s x = x) → t x = x) : t ∈ H := by
  have := InfiniteGalois.fixingSubgroup_fixedField (k := F) (K := Ω) ⟨H, hH⟩
  change _ = H at this
  rw [← this, IntermediateField.mem_fixingSubgroup_iff]
  exact fun x hx => ht x ((IntermediateField.mem_fixedField_iff _ _).1 hx)

theorem rep_conj [IsGalois F Ω] (H : Subgroup (Ω ≃ₐ[F] Ω)) (hH : IsClosed (H : Set (Ω ≃ₐ[F] Ω))) (V W : ValuationSubring Ω)
    (h : ∀ x, (∀ s ∈ H, s x = x) → (x ∈ V ↔ x ∈ W)) : ∃ s ∈ H, ∀ x, s x ∈ W ↔ x ∈ V := by
  obtain ⟨g, hg⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := IntermediateField.fixedField H) V W (by
    ext a
    exact h a ((IntermediateField.mem_fixedField_iff _ _).1 a.2))
  exact ⟨g.restrictScalars F, rep_fix H hH _ fun x hx => g.commutes ⟨x, (IntermediateField.mem_fixedField_iff _ _).2 hx⟩, hg⟩
end

theorem rep_act {k Ω Γ G : Type} [Field k] [Field Ω] [Algebra k Ω] [Group Γ] [Group G] [MulSemiringAction Γ Ω]
    (hk : ∀ (s : Γ) (c : k), s • algebraMap k Ω c = algebraMap k Ω c) (h : Γ →* G) (hs : Function.Surjective h) :
    ∃ (E : IntermediateField k Ω) (af : G →* RingAut E), (∀ x, x ∈ E ↔ ∀ s ∈ h.ker, s • x = x) ∧
      ∀ s z, (af (h s) z : Ω) = s • (z : Ω) := by
  let E : IntermediateField k Ω :=
    { carrier := {x | ∀ s ∈ h.ker, s • x = x}
      mul_mem' := fun ha hb d hd => by rw [smul_mul', ha d hd, hb d hd]
      add_mem' := fun ha hb d hd => by rw [smul_add, ha d hd, hb d hd]
      algebraMap_mem' := fun c d _ => hk d c
      inv_mem' := fun a ha d hd => by rw [smul_inv'', ha d hd] }
  have : IsInvariantSubfield Γ E.toSubfield := ⟨fun t x hx s hs => by
    have := hx _ (h.normal_ker.conj_mem' s hs t)
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
    exact this⟩
  let _ : MulSemiringAction Γ E := IsInvariantSubfield.toMulSemiringAction Γ E.toSubfield
  let a0 : Γ →* RingAut E := MulSemiringAction.toRingAut Γ E
  have h0 : ∀ s z, (a0 s z : Ω) = s • (z : Ω) := fun _ _ => rfl
  refine ⟨E, h.liftOfSurjective hs ⟨a0, fun s hs => RingEquiv.ext fun z => Subtype.ext ((h0 s z).trans (z.2 s hs))⟩,
    fun _ => Iff.rfl, fun s z => ?_⟩
  rw [MonoidHom.liftOfRightInverse_comp_apply]
  rfl

theorem mem_fixedField_top_iff₂ {k E G : Type} [Field k] [Field E] [Algebra k E] [Group G] (af : G →* RingAut E)
    (hl : ∀ d c, af d (algebraMap k E c) = algebraMap k E c) (z : E) : z ∈ fx k af ⊤ ↔ ∀ d, af d z = z := by
  let M : IntermediateField k E :=
    { carrier := {z | ∀ d, af d z = z}
      mul_mem' := fun ha hb d => by rw [map_mul, ha d, hb d]
      add_mem' := fun ha hb d => by rw [map_add, ha d, hb d]
      algebraMap_mem' := fun c d => hl d c
      inv_mem' := fun a ha d => by rw [map_inv₀, ha d] }
  exact ⟨fun h => (IntermediateField.adjoin_le_iff.2 (fun x hx d => hx d trivial) : fx k af ⊤ ≤ M) h,
    fun h => IntermediateField.subset_adjoin _ _ fun d _ => h d⟩
end ProPGrothendieck
