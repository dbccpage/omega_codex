import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Boundary.Equations
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Boundary
open Transfer Zariski Filter GenericCurve LocalModel

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} {𝒳 : GenericCurve g P} {N N' : OpenNormalSubgroup P}
  {w : Point 𝒳.K} {X : IntermediateField Qbar 𝒳.F} {t : Set 𝒳.F} {M : 𝒳.LocalModel N} {M' : 𝒳.LocalModel N'}
  {u : M.A →ₐ[Qbar] Qbar} {u' : M'.A →ₐ[Qbar] Qbar} {C : Coordinates 𝒳.K (3 * g - 3)}

theorem jacobian_le (h : M.HasCentre w u) {y : Fin (3 * g - 3) → 𝒳.K}
    (H : ∀ D : Derivation Qbar 𝒳.K 𝒳.K, (∀ a, D (M.embed a) ∈ w.ring) → ∀ i, D (y i) ∈ w.ring) :
    w.ring.valuation (C.jacobian y) ≤ w.ring.valuation (C.jacobian (M.embed ∘ M.coordinate)) := by
  obtain ⟨C', hC'⟩ := Transfer.exists_coordinates M.isTranscendenceBasis
  refine hC' ▸ valuation_jacobian_le C C' fun i => H _ ((h.derivation_mem_iff _).2 fun k => ?_)
  rw [← Function.comp_apply (f := M.embed), ← hC', C'.D_x]
  split_ifs <;> simp

theorem jacobian_eq (h : M.HasCentre w u) (h' : M'.HasCentre w u')
    (H : ∀ D : Derivation Qbar 𝒳.K 𝒳.K, (∀ a, D (M.embed a) ∈ w.ring) ↔ ∀ a, D (M'.embed a) ∈ w.ring) :
    w.ring.valuation (C.jacobian (M.embed ∘ M.coordinate)) = w.ring.valuation (C.jacobian (M'.embed ∘ M'.coordinate)) :=
  (jacobian_le h' fun D h _ => (H D).2 h _).antisymm (jacobian_le h fun D h _ => (H D).1 h _)

theorem logForm_of_isKummer {r} (h : M.IsKummer M' r) : M.logForm C = (∏ i, r i : ℕ) * M'.logForm C := by
  have h₁ : C.jacobian (M.embed ∘ M.coordinate) =
      (∏ i, r i * M'.embed (M'.coordinate i) ^ (r i - 1)) * C.jacobian (M'.embed ∘ M'.coordinate) := by
    simp [Coordinates.jacobian, ← Matrix.det_mul_row, ← h.pow_eq, mul_assoc]
  have h₂ : M.embed M.boundary = (∏ i, M'.embed (M'.coordinate i) ^ (r i - 1)) * M'.embed M'.boundary := by
    rw [← Fintype.prod_of_injective _ M.node.injective _ _ (fun i hi => by simp [h.eq_one i hi]) fun _ => rfl,
      h.boundary_eq]
    simp [Slice.boundary, ← Finset.prod_mul_distrib, pow_sub_one_mul (h.ne_zero _), h.pow_eq]
  rw [logForm, h₁, h₂, Finset.prod_mul_distrib, mul_assoc, mul_div_assoc,
    mul_div_mul_left _ _ (left_ne_zero_of_mul (h₂ ▸ equation_ne_zero M)), Nat.cast_prod, logForm]

variable (hg : 2 ≤ g)
include hg

theorem exists_valuation_logForm_eq (hN : N' ≤ N) (h : M.HasCentre w u) : ∃ M' : 𝒳.LocalModel N',
    M'.HasCentre w M'.centre ∧ w.ring.valuation (M.logForm C) = w.ring.valuation (M'.logForm C) := by
  obtain ⟨M₁, h₁, e⟩ := h.exists_isEtaleOver hg
  obtain ⟨M', r, h', hr⟩ := M₁.exists_isKummer hg hN h₁
  refine ⟨M', h', .trans (b := w.ring.valuation (M₁.logForm C)) ?_ ?_⟩
  · simp only [logForm, map_div₀, valuation_equation_of_isEtaleOver hg e h₁,
      jacobian_eq h₁ h (e.derivation_mem_iff h₁.embed_mem_ring)]
  · rw [logForm_of_isKummer hr, map_mul, value_ne_zero_iff.1, one_mul]
    rw [← map_natCast (algebraMap Qbar 𝒳.K), w.value_algebraMap]
    exact Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => hr.ne_zero i)

variable (C) in
def logCanonical : BDivisor 𝒳.K :=
  .mk _ fun w => (𝒳.exists_localModel ⟨⊤, Subgroup.normal_of_characteristic ⊤⟩ w hg).choose.logForm_ne_zero C

variable (C N) in
def canonical : BDivisor 𝒳.K := logCanonical C hg + ideal 𝒳 N hg

variable [Rigidity.RiemannExistence] (hP : IsProSurfaceGroup p g P) (h𝒳 : 𝒳.HasPrymLevels p)
include hP h𝒳

theorem logCanonical_apply (h : M.HasCentre w u) : logCanonical C hg w = w.ring.valuation (M.logForm C) := by
  obtain ⟨N', hN, A, hA⟩ := h𝒳.exists_periodMap N
  obtain ⟨M₁, h₁, e₁⟩ := exists_valuation_logForm_eq (C := C) hg hN h
  obtain ⟨M₂, h₂, e₂⟩ := exists_valuation_logForm_eq (C := C) (N' := N') hg (by exact fun _ _ => trivial)
    (𝒳.exists_localModel ⟨⊤, Subgroup.normal_of_characteristic ⊤⟩ w hg).choose_spec
  refine e₂.trans (.trans ?_ e₁.symm)
  simp only [logForm, map_div₀, ← ideal_apply hg hA hP h₁, ← ideal_apply hg hA hP h₂,
    jacobian_eq h₁ h₂ fun D => (hA.derivation_mem_iff hg h₁ D).trans (hA.derivation_mem_iff hg h₂ D).symm]

variable (hX : 𝒳.IsCompactLevel N X t)
include hX

theorem canonical_apply (h : M.HasCentre w u) :
    canonical N C hg w = w.ring.valuation (C.jacobian (M.embed ∘ M.coordinate)) := by
  rw [canonical, BDivisor.add_apply, logCanonical_apply hg hP h𝒳 h, ideal_apply hg hX hP h, ← map_mul, logForm,
    div_mul_cancel₀ _ (equation_ne_zero M)]

variable {C₀ : Coordinates 𝒳.F (3 * g - 3)} (hC : ∀ i, 𝒳.val (C₀.x i) = C.x i)
include hC

theorem jacobian_le_canonical {y : Fin (3 * g - 3) → 𝒳.F} (hy : ∀ i, y i ∈ (w.comap 𝒳.val).stalk X t) :
    w.ring.valuation (𝒳.val (C₀.jacobian y)) ≤ canonical N C hg w := by
  obtain ⟨M, h⟩ := 𝒳.exists_localModel N w hg
  rw [canonical_apply hg hP h𝒳 hX h, map_jacobian hC]
  exact jacobian_le h fun D H i => (hX.derivation_mem_iff hg h D).1 H _ (hy i)

theorem canonical_of_isEtaleAt {C' : Coordinates 𝒳.F (3 * g - 3)} (H : C'.IsEtaleAt X t (w.comap 𝒳.val)) :
    canonical N C hg w = w.ring.valuation (𝒳.val (C₀.jacobian C'.x)) := by
  refine le_antisymm ?_ (jacobian_le_canonical hg hP h𝒳 hX hC H.x_mem)
  obtain ⟨M, h⟩ := 𝒳.exists_localModel N w hg
  obtain ⟨C'', e⟩ := C.exists_of_jacobian_ne_zero (map_jacobian hC _ ▸ (map_ne_zero 𝒳.val).2 (C₀.jacobian_ne_zero C'))
  rw [canonical_apply hg hP h𝒳 hX h, map_jacobian hC, ← e]
  refine valuation_jacobian_le C C'' fun i k => (hX.derivation_mem_iff hg h _).2 (fun f hf => ?_) _
  rw [← map_D (C := C') (congrFun e.symm), ← Point.mem_comap]
  exact Point.mem_ring_of_mem_stalk (H.D_mem i f hf)

variable (hx : ∀ i, C₀.x i ∈ X)
include hx

theorem logCanonical_mem_invariant : logCanonical C hg ∈ BDivisor.invariant (X.map 𝒳.val) := by
  intro τ hτ w
  obtain ⟨M, h⟩ := 𝒳.exists_localModel N (w.comap τ.toAlgHom) hg
  obtain ⟨M', u', h', e, e'⟩ := exists_conjugate hg hX hP (.inl rfl) hτ h
  refine ⟨_, logCanonical_apply hg hP h𝒳 h, (logCanonical_apply hg hP h𝒳 h').trans (congrArg _ ?_)⟩
  rw [logForm, e, e', logForm, map_div₀]
  exact congrArg (· / _) (map_jacobian (j := τ.toAlgHom) (fun i => apply_eq_of_mem hτ ⟨_, hx i, hC i⟩) _).symm

theorem logCanonical_mem_cartier (hS : IsSmoothLevel X t) :
    logCanonical C hg ∈ BDivisor.cartier (X.map 𝒳.val) (𝒳.val '' t) := by
  refine (add_mem_cancel_right (ideal_mem_cartier hg hX hP)).1 fun w => ?_
  have ht := hX.isLinearSystem
  obtain ⟨C', H⟩ := hS.exists_isEtaleAt C₀ (w.comap 𝒳.val)
  obtain ⟨u, fin, hu, H'⟩ := H.exists_finite ht hX.fg
  refine ⟨_, ⟨_, C₀.jacobian_mem hx fun i => Point.mem_of_mem_stalk (H.x_mem i), rfl⟩, ?_⟩
  filter_upwards [fin.eventually_all.2 fun f hf =>
    eventually_mem_stalk (isLinearSystem_image _ ht) ((stalk_image _ ht).ge ⟨f, hu hf, rfl⟩)] with w' h
  exact canonical_of_isEtaleAt hg hP h𝒳 hX hC
    (H' _ fun f hf => 𝒳.val.injective.mem_set_image.1 ((stalk_image _ ht).le (h f hf)))

end MainClauses.AnabelianReciprocity.Forms.Moduli.Boundary
