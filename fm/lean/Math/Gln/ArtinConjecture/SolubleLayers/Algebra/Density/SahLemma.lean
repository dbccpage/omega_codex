import Gln.ArtinConjecture.SolubleLayers.Algebra.Density.Defs
namespace ArtinSoluble.Density

section ring
variable {R G V : Type} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  {ρ : Representation R G V} {h : G → V} {H : Subgroup G}

theorem cocycle_one (hh : ∀ a b, h (a * b) = h a + ρ a (h b)) : h 1 = 0 := by
  simpa using hh 1 1

theorem cocycle_conj (hh : ∀ a b, h (a * b) = h a + ρ a (h b)) {γ : G} (hγ : ρ γ = 1) (g : G) :
    h (g * γ * g⁻¹) = ρ g (h γ) := by
  have h1 := hh g g⁻¹
  rw [mul_inv_cancel, cocycle_one hh] at h1
  rw [hh, hh, map_mul, hγ, mul_one, add_right_comm, ← h1, zero_add]

theorem sahLemmaHypotheses_identity (hh : ∀ a b, h (a * b) = h a + ρ a (h b)) {z g : G}
    (h1 : ρ (z * g * z⁻¹ * g⁻¹) = 1) (h0 : h (z * g * z⁻¹ * g⁻¹) = 0) :
    ρ z (h g) - h g = ρ g (h z) - h z := by
  have e := hh (z * g * z⁻¹ * g⁻¹) (g * z)
  rw [h1, h0, show z * g * z⁻¹ * g⁻¹ * (g * z) = z * g by group, hh, hh] at e
  simp only [Module.End.one_apply, zero_add] at e
  rw [sub_eq_sub_iff_add_eq_add, add_comm, e, add_comm]

theorem sah_cocycle_eq_coboundary (hH : ∀ γ ∈ H, ρ γ = 1) {z : G} (hz : ∀ g, z * g * z⁻¹ * g⁻¹ ∈ H)
    (hu : IsUnit (ρ z - 1)) (hh : ∀ a b, h (a * b) = h a + ρ a (h b)) (h0 : ∀ γ ∈ H, h γ = 0) :
    ∃ v, ∀ g, h g = ρ g v - v := by
  have hb := (Module.End.isUnit_iff _).1 hu
  obtain ⟨v, hv⟩ := hb.2 (h z)
  refine ⟨v, fun g => hb.1 ?_⟩
  have hc : ρ z (ρ g v) = ρ g (ρ z v) := by
    have : ρ (z * g) = ρ (g * z) := by
      rw [← show z * g * z⁻¹ * g⁻¹ * (g * z) = z * g by group, map_mul, hH _ (hz g), one_mul]
    simpa using congr($this v)
  simp only [LinearMap.sub_apply, Module.End.one_apply] at hv ⊢
  rw [sahLemmaHypotheses_identity hh (hH _ (hz g)) (h0 _ (hz g)), ← hv, map_sub, map_sub, hc]
  abel

end ring

section avoid
variable {G A : Type} [Group G] [AddCommGroup A] {H : Subgroup G}

theorem exists_forall_add_ne_zero {J : Type} [Finite J] (a : J → G → A) (c : J → A)
    (ha : ∀ j, ∀ γ ∈ H, ∀ δ ∈ H, a j (γ * δ) = a j γ + a j δ) (hinf : ∀ j, (a j '' H).Infinite) :
    ∃ γ ∈ H, ∀ j, a j γ + c j ≠ 0 := by
  classical
  by_contra! hc
  let f (j : J) : H →* Multiplicative A :=
    MonoidHom.mk' (fun γ => .ofAdd (a j γ)) fun x y => congrArg Multiplicative.ofAdd (ha j x x.2 y y.2)
  let J' := {j : J // ∃ γ : H, a j γ + c j = 0}
  have := Fintype.ofFinite J'
  choose x hx using fun j : J' => j.2
  obtain ⟨j, -, hj⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (s := Finset.univ)
    (H := fun j : J' => (f j).ker) (g := x) (by
      refine Set.eq_univ_of_forall fun γ => ?_
      obtain ⟨j, hj⟩ := hc γ γ.2
      refine Set.mem_biUnion (Finset.mem_univ (⟨j, γ, hj⟩ : J')) ?_
      rw [mem_leftCoset_iff, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      exact congrArg Multiplicative.ofAdd (add_right_cancel ((hx ⟨j, γ, hj⟩).trans hj.symm)))
  have : Finite (f j).range := .of_equiv _ (QuotientGroup.quotientKerEquivRange (f j)).toEquiv
  refine hinf j ((Set.finite_range fun y : (f j).range => y.1.toAdd).subset ?_)
  rintro _ ⟨γ, hγ, rfl⟩
  exact ⟨⟨f j ⟨γ, hγ⟩, _, rfl⟩, rfl⟩

structure Moves (H : Subgroup G) (F : G → A) : Prop where
  affine : ∀ γ ∈ H, ∀ δ ∈ H, F (γ * δ) = F γ + F δ - F 1
  infinite : (F '' H).Infinite

theorem Moves.exists_forall_ne_zero {J : Type} [Finite J] {F : J → G → A} (hF : ∀ j, Moves H (F j)) :
    ∃ γ ∈ H, ∀ j, F j γ ≠ 0 := by
  simpa using exists_forall_add_ne_zero (H := H) (fun j γ => F j γ - F j 1) (fun j => F j 1)
    (fun j γ hγ δ hδ => by rw [(hF j).affine γ hγ δ hδ]; abel)
    (fun j => by
      simpa only [Set.image_image] using (hF j).infinite.image (sub_left_injective (b := F j 1)).injOn)

end avoid

variable {κ G V V' : Type} [Field κ] [Group G] [AddCommGroup V] [Module κ V]
  [AddCommGroup V'] [Module κ V'] {ρ : Representation κ G V} {ρ' : Representation κ G V'}
  {h : G → V} {h' : G → V'} {H : Subgroup G}

theorem isUnit_sub_one_of_scalar {z : G} {ζ : κ} (hz : ∀ v, ρ z v = ζ • v) (hζ : ζ ≠ 1) :
    IsUnit (ρ z - 1) := by
  have : ρ z - 1 = algebraMap κ _ (ζ - 1) := by ext v; simp [hz]
  exact this ▸ (sub_ne_zero.2 hζ).isUnit.map _

theorem SahLemmaHypotheses.cocycle_mul (S : SahLemmaHypotheses ρ H) (hh : ∀ a b, h (a * b) = h a + ρ a (h b)) {γ : G} (hγ : γ ∈ H)
    (g : G) : h (γ * g) = h γ + h g := by
  rw [hh, S.trivial γ hγ]; rfl

theorem SahLemmaHypotheses.exists_ne_zero (S : SahLemmaHypotheses ρ H) (hh : ∀ a b, h (a * b) = h a + ρ a (h b))
    (h0 : ¬ ∃ v, ∀ g, h g = ρ g v - v) {ℓ : V →ₗ[κ] κ} (hℓ : ℓ ≠ 0) : ∃ γ ∈ H, ℓ (h γ) ≠ 0 := by
  by_contra! hc
  obtain ⟨z, hz, hu⟩ := S.central
  refine h0 (sah_cocycle_eq_coboundary S.trivial hz hu hh fun γ hγ => ?_)
  have : ℓ ∘ₗ LinearMap.applyₗ (h γ) = 0 := LinearMap.ext_on_range S.span_eq_top fun g => by
    simpa [cocycle_conj hh (S.trivial γ hγ)] using hc _ (S.normal.conj_mem γ hγ g)
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := DFunLike.ne_iff.1 hℓ
  refine (Module.forall_dual_apply_eq_zero_iff κ _).1 fun m => ?_
  simpa [hv] using congr($this (m.smulRight v))

theorem SahLemmaHypotheses.exists_two_ne_zero (h2 : (2 : κ) ≠ 0) (S : SahLemmaHypotheses ρ H) (S' : SahLemmaHypotheses ρ' H)
    (hh : ∀ a b, h (a * b) = h a + ρ a (h b)) (hh' : ∀ a b, h' (a * b) = h' a + ρ' a (h' b))
    (h0 : ¬ ∃ v, ∀ g, h g = ρ g v - v) (h0' : ¬ ∃ v, ∀ g, h' g = ρ' g v - v)
    {ℓ : V →ₗ[κ] κ} {ℓ' : V' →ₗ[κ] κ} (hℓ : ℓ ≠ 0) (hℓ' : ℓ' ≠ 0) (g : G) :
    ∃ γ ∈ H, ℓ (h (γ * g)) ≠ 0 ∧ ℓ' (h' (γ * g)) ≠ 0 := by
  obtain ⟨γ, hγ, ha, hb⟩ : ∃ γ ∈ H, ℓ (h γ) ≠ 0 ∧ ℓ' (h' γ) ≠ 0 := by
    obtain ⟨x, hx, ax⟩ := S.exists_ne_zero hh h0 hℓ
    obtain ⟨y, hy, ay⟩ := S'.exists_ne_zero hh' h0' hℓ'
    by_cases bx : ℓ' (h' x) = 0
    · by_cases cy : ℓ (h y) = 0
      · exact ⟨x * y, mul_mem hx hy, by simpa [S.cocycle_mul hh hx, cy],
          by simpa [S'.cocycle_mul hh' hx, bx]⟩
      · exact ⟨y, hy, cy, ay⟩
    · exact ⟨x, hx, ax, bx⟩
  simp only [← mul_ne_zero_iff]
  by_contra! hc
  have e0 := hc 1 (one_mem _)
  have e1 := hc γ hγ
  have e2 := hc (γ * γ) (mul_mem hγ hγ)
  simp only [one_mul, mul_assoc, S.cocycle_mul hh hγ, S'.cocycle_mul hh' hγ, map_add] at e0 e1 e2
  exact mul_ne_zero h2 (mul_ne_zero ha hb) (by linear_combination e0 - 2 * e1 + e2)

theorem SahLemmaHypotheses.exists_pairing_ne_zero (S : SahLemmaHypotheses ρ H) (S' : SahLemmaHypotheses ρ' H) {z : G} {ζ ζ' : κ}
    (hz : ∀ v, ρ z v = ζ • v) (hz' : ∀ v, ρ' z v = ζ' • v) (hζ : ζ ≠ ζ')
    (hh : ∀ a b, h (a * b) = h a + ρ a (h b)) (hh' : ∀ a b, h' (a * b) = h' a + ρ' a (h' b))
    (h0 : ¬ ∃ v, ∀ g, h g = ρ g v - v) (h0' : ¬ ∃ v, ∀ g, h' g = ρ' g v - v)
    {B : V →ₗ[κ] V' →ₗ[κ] κ} (hB : B ≠ 0) : ∃ γ ∈ H, B (h γ) (h' γ) ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, B v ≠ 0 := DFunLike.ne_iff.1 hB
  obtain ⟨y, hy, ay⟩ := S'.exists_ne_zero hh' h0' hv
  obtain ⟨x, hx, ax⟩ := S.exists_ne_zero hh h0 (ℓ := B.flip (h' y)) (DFunLike.ne_iff.2 ⟨v, ay⟩)
  by_contra! hc
  have key : ∀ x ∈ H, B (h x) (h' y) + B (h y) (h' x) = 0 := fun x hx => by
    have := hc _ (mul_mem hx hy)
    simp only [S.cocycle_mul hh hx, S'.cocycle_mul hh' hx, map_add, LinearMap.add_apply] at this
    linear_combination this - hc x hx - hc y hy
  have e := key _ (S.normal.conj_mem x hx z)
  simp only [cocycle_conj hh (S.trivial x hx), cocycle_conj hh' (S'.trivial x hx), hz, hz', map_smul,
    LinearMap.smul_apply, smul_eq_mul] at e
  exact mul_ne_zero (sub_ne_zero.2 hζ) ax (by
    rw [LinearMap.flip_apply]; linear_combination e - ζ' * key x hx)

theorem scalar_pow {z : G} {ζ : κ} (hz : ∀ v, ρ z v = ζ • v) (n : ℕ) (v : V) :
    ρ (z ^ n) v = ζ ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', map_mul, Module.End.mul_apply, ih, hz, smul_smul, pow_succ']

theorem scalar_pow_injective {z : G} {ζ : κ} (hz : ∀ v, ρ z v = ζ • v) (hζ : ¬ IsOfFinOrder ζ)
    {ℓ : V →ₗ[κ] κ} (hℓ : ℓ ≠ 0) : Function.Injective fun n : ℕ => ζ ^ n := by
  have h0 : ζ ≠ 0 := by
    rintro rfl
    refine hℓ (LinearMap.ext fun v => ?_)
    rw [show v = 0 by simpa using hz (ρ z⁻¹ v)]; simp
  lift ζ to κˣ using h0.isUnit
  intro a b hab
  exact injective_pow_iff_not_isOfFinOrder.2 (fun h => hζ ((Units.coeHom κ).isOfFinOrder h))
    (Units.ext (by simpa using hab))

theorem SahLemmaHypotheses.moves_split (S : SahLemmaHypotheses ρ H) {z : G} {ζ : κ} (hz : ∀ v, ρ z v = ζ • v)
    (hζ : ¬ IsOfFinOrder ζ) (hh : ∀ a b, h (a * b) = h a + ρ a (h b))
    (h0 : ¬ ∃ v, ∀ g, h g = ρ g v - v) {ℓ : V →ₗ[κ] κ} (hℓ : ℓ ≠ 0) (g : G) :
    Moves H fun γ => ℓ (h (γ * g)) := by
  constructor
  · intro γ hγ δ hδ
    simp only [mul_assoc, one_mul, S.cocycle_mul hh hγ, S.cocycle_mul hh hδ, map_add]; ring
  obtain ⟨x, hx, ax⟩ := S.exists_ne_zero hh h0 hℓ
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ζ ^ n * ℓ (h x) + ℓ (h g))
    (fun a b hab => scalar_pow_injective hz hζ hℓ (by simpa [ax] using hab)) fun n => ?_
  have hm := S.normal.conj_mem x hx (z ^ n)
  refine ⟨_, hm, ?_⟩
  simp only [S.cocycle_mul hh hm, cocycle_conj hh (S.trivial x hx), scalar_pow hz, map_add, map_smul,
    smul_eq_mul]

theorem SahLemmaHypotheses.moves_inert (S : SahLemmaHypotheses ρ H) (θ : G →* G) (hθ : ∀ γ ∈ H, θ γ ∈ H) {z : G} {ζ ζ' : κ}
    (hz : ∀ v, ρ z v = ζ • v) (hz' : ∀ v, ρ (θ z) v = ζ' • v) (hζ : ¬ IsOfFinOrder ζ) (hne : ζ ≠ ζ')
    (hh : ∀ a b, h (a * b) = h a + ρ a (h b)) (h0 : ¬ ∃ v, ∀ g, h g = ρ g v - v)
    {ℓ : V →ₗ[κ] κ} (hℓ : ℓ ≠ 0) (g₂ : G) : Moves H fun γ => ℓ (h (γ * θ γ * g₂)) := by
  have e : ∀ γ ∈ H, ℓ (h (γ * θ γ * g₂)) = ℓ (h γ) + ℓ (h (θ γ)) + ℓ (h g₂) := fun γ hγ => by
    simp only [mul_assoc, S.cocycle_mul hh hγ, S.cocycle_mul hh (hθ γ hγ), map_add, add_assoc]
  constructor
  · intro γ hγ δ hδ
    rw [e _ (mul_mem hγ hδ), e _ hγ, e _ hδ]
    simp only [map_mul, map_one, one_mul, S.cocycle_mul hh hγ, S.cocycle_mul hh (hθ γ hγ), map_add]
    ring
  obtain ⟨x, hx, ax⟩ := S.exists_ne_zero hh h0 hℓ
  have hm (n : ℕ) : ζ ^ n * ℓ (h x) + ζ' ^ n * ℓ (h (θ x)) + ℓ (h g₂) ∈
      (fun γ => ℓ (h (γ * θ γ * g₂))) '' H := by
    have hm := S.normal.conj_mem x hx (z ^ n)
    refine ⟨_, hm, (e _ hm).trans ?_⟩
    rw [map_mul θ, map_mul θ, map_inv θ, map_pow θ]
    simp only [cocycle_conj hh (S.trivial x hx), cocycle_conj hh (S.trivial _ (hθ x hx)),
      scalar_pow hz, scalar_pow hz', map_smul, smul_eq_mul]
  intro hf
  refine Set.infinite_of_injective_forall_mem ?_ (fun n => Set.mk_mem_prod (hm n) (hm (n + 1)))
    (hf.prod hf)
  intro a b hab
  obtain ⟨e1, e2⟩ := Prod.mk.inj hab
  refine scalar_pow_injective hz hζ hℓ (mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.2 hne) ax) ?_)
  linear_combination e2 - ζ' * e1

end ArtinSoluble.Density
