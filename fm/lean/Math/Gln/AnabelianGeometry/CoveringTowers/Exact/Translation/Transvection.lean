import Gln.AnabelianGeometry.CoveringTowers.Exact.Translation.Isotropic
import Gln.AnabelianGeometry.CoveringTowers.Exact.Translation.Symbol

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Translation

open Filter

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] (ι : F →+* F) (R : Subring F)

def small : Filter F where
  sets := {s | ∃ d ∈ R, d ≠ 0 ∧ ι d = d ∧ ∀ a ∈ R, ι a = a → d * a ∈ s}
  univ_sets := ⟨1, by simp⟩
  sets_of_superset := fun ⟨d, hd, h₀, hι, h⟩ hs => ⟨d, hd, h₀, hι, fun a ha e => hs (h a ha e)⟩
  inter_sets := fun ⟨d, hd, h₀, hι, h⟩ ⟨d', hd', h₀', hι', h'⟩ =>
    ⟨d * d', R.mul_mem hd hd', mul_ne_zero h₀ h₀', by simp [hι, hι'], fun a ha e =>
      ⟨mul_assoc d d' a ▸ h _ (R.mul_mem hd' ha) (by simp [hι', e]),
        mul_comm d' d ▸ mul_assoc d' d a ▸ h' _ (R.mul_mem hd ha) (by simp [hι, e])⟩⟩

structure HasDenominators : Prop where
  map_mem : ∀ a ∈ R, ι a ∈ R
  exists_mul_mem : ∀ a, ∃ d ∈ R, d ≠ 0 ∧ ι d = d ∧ d * a ∈ R

variable {ι R} {B : V →ₗ[F] V →ₛₗ[ι] F}

theorem exists_of_small {Q : F → Prop} (h : ∀ᶠ a in small ι R, Q a) : ∃ d ≠ 0, ι d = d ∧ Q d :=
  let ⟨d, _, h₀, hι, h⟩ := h
  ⟨d, h₀, hι, by simpa using h 1⟩

theorem HasDenominators.tendsto (hR : HasDenominators ι R) {c : F} (hc : ι c = c) :
    Tendsto (· * c) (small ι R) (small ι R) := by
  rintro s ⟨d, hd, h₀, hι, h⟩
  obtain ⟨d', hd', h₀', hι', h'⟩ := hR.exists_mul_mem c
  refine ⟨d * d', R.mul_mem hd hd', mul_ne_zero h₀ h₀', by simp [hι, hι'], fun a ha e => ?_⟩
  rw [Set.mem_preimage]
  convert h _ (R.mul_mem h' ha) (by simp [hι', hc, e]) using 1
  ring

variable (B) in
def logTransvection (u : V) (a : F) : Module.End ℤ V := (a • rankOne B u u).restrictScalars ℤ

@[simp]
theorem logTransvection_apply (u v : V) (a : F) : logTransvection B u a v = (a * B v u) • u :=
  smul_smul ..

variable (hR : HasDenominators ι R) (A : Subring (Module.End ℤ V))

def HasDenominators.linearPart : NonUnitalSubring (Module.End F V) where
  carrier := {Z | ∀ᶠ a in small ι R, (a • Z).restrictScalars ℤ ∈ A}
  zero_mem' := by simp
  add_mem' h h' := by
    rw [Set.mem_ofPred] at *
    filter_upwards [h, h'] with a h h'
    simpa using A.add_mem h h'
  neg_mem' := by simp
  mul_mem' h h' := by
    obtain ⟨d, h₀, hι, hd⟩ := exists_of_small h
    refine ((hR.tendsto (c := d⁻¹) (by simp [hι])).eventually h').mono fun a ha => ?_
    convert A.mul_mem hd ha using 1
    ext v
    simp [smul_smul]
    congr 1
    field_simp

variable {p n : ℕ} [Fact p.Prime] [CharP F p] (h : IsUnitarySpace B)
  (hF : ∃ T : Set F, T.Finite ∧ Subfield.closure (T ∪ Set.range fun a : F => a ^ p) = ⊤)
  {D : Module.End ℤ V} (hq : ∀ (a : F) v, D (a ^ p ^ n • v) = a ^ p ^ n • D v)
  (hD : ¬ ∀ (a : F) v, D (a • v) = a • D v)
include h hF hq hD

theorem exists_mem_linearPart (lie : ∀ u, B u u = 0 → ∀ᶠ a in small ι R, ∀ Z ∈ insert D (A : Set _),
      logTransvection B u a * Z - Z * logTransvection B u a ∈ A) :
    ∃ Z ∈ hR.linearPart A, ∃ v, B v v = 0 ∧ B (Z v) v ≠ 0 := by
  obtain ⟨x, y, P, hxy⟩ : ∃ x y, IsPlane B x y ∧ B (D x) y ≠ 0 := by
    by_contra! hn
    exact hD (h.map_smul_of_orthogonal D hn)
  let m := (Algebra.lmul ℤ F).toRingHom
  let φ := m.prod (m.toOpposite fun a b => (Commute.all a b).map m)
  let entry (x y : V) : Module.End ℤ F :=
    (B.flip y).restrictScalars ℤ ∘ₗ D ∘ₗ (LinearMap.toSpanSingleton F V x).restrictScalars ℤ
  have hφ (a X) : Commute (φ a) X ↔ (∀ t, X.1 (a * t) = a * X.1 t) ∧ ∀ t, X.2.unop (a * t) = a * X.2.unop t := by
    rw [Prod.commute_iff, ← MulOpposite.commute_unop]
    exact and_congr (eq_comm.trans LinearMap.ext_iff) (eq_comm.trans LinearMap.ext_iff)
  obtain ⟨X, hX, h₀, hlin⟩ := exists_commute (n := n) φ (X := (entry x y, .op (entry y x)))
    (P := {X | ∀ᶠ a in small ι R ×ˢ small ι R, ∃ Z ∈ A, ∀ v,
      Z v = (a.1 * X.1 (a.2 * B v x)) • y + (a.2 * X.2.unop (a.1 * B v y)) • x})
    h.two_ne_zero h.involutive h.exists_imaginary hF
    (fun z hz X hX => by
      refine ((((hR.tendsto hz).prodMap tendsto_id).eventually hX).and
        ((tendsto_id.prodMap (hR.tendsto hz)).eventually hX)).mono ?_
      rintro a ⟨⟨Z, hZ, e⟩, Z', hZ', e'⟩
      refine ⟨_, A.sub_mem hZ hZ', fun v => ?_⟩
      simp [e, e', φ, m, mul_assoc, mul_left_comm z]
      module)
    (((lie y P.right).prod_mk (lie x P.left)).mono fun a ha =>
      ⟨_, A.neg_mem (ha.1 _ (.inr (ha.2 D (.inl rfl)))), fun v => by
        simp [entry, P.orthogonal, h.symm P.orthogonal, add_comm]⟩)
    (fun e => hxy (by simpa [entry] using congr(($e).1 1)))
    (fun a => (hφ _ _).2 (by simp [entry, mul_smul, hq]))
  obtain ⟨α, hα⟩ : ∃ α, ∀ t, X.1 t = t * α := ⟨X.1 1, fun t => by simpa using ((hφ t X).1 (hlin t)).1 1⟩
  obtain ⟨β, hβ⟩ : ∃ β, ∀ t, X.2.unop t = t * β :=
    ⟨X.2.unop 1, fun t => by simpa using ((hφ t X).1 (hlin t)).2 1⟩
  obtain ⟨d, hd, -, hX⟩ := exists_of_small (Eventually.curry hX)
  refine ⟨d • (α • rankOne B y x + β • rankOne B x y), hX.mono fun a ⟨Z, hZ, e⟩ => ?_, ?_⟩
  · convert hZ using 1
    ext v
    simp [e, hα, hβ]
    module
  by_contra! hn
  have key (t) : α * t + β * ι t = 0 := by
    obtain ⟨v, hv, hxv, hyv⟩ := h.exists_dual P t
    have := hn v hv
    simp [h.skew x v, h.skew y v, hxv, hyv] at this
    exact mul_left_cancel₀ hd (by linear_combination -this)
  obtain ⟨w, hw₀, hw⟩ := h.exists_imaginary
  have hα₀ : α = 0 := mul_left_cancel₀ (mul_ne_zero h.two_ne_zero hw₀) (by
    linear_combination key w + w * key 1 - β * hw - w * β * ι.map_one)
  have hβ₀ : β = 0 := by simpa [hα₀] using key 1
  exact h₀ (Prod.ext (LinearMap.ext (by simp [hα, hα₀]))
    (MulOpposite.unop_injective (LinearMap.ext (by simp [hβ, hβ₀]))))

include hR in
theorem exists_smul_mem [FiniteDimensional F V]
    (conj : ∀ u, B u u = 0 → ∀ᶠ a in small ι R, ∀ Z ∈ insert D (A : Set _),
      (1 + logTransvection B u a) * Z * (1 - logTransvection B u a) - Z ∈ A) (Z : Module.End F V) :
    ∃ d ∈ R, d ≠ 0 ∧ ∀ a ∈ R, ((d * a) • Z).restrictScalars ℤ ∈ A := by
  have h₂ := h.two_ne_zero
  have lie (u) (hu : B u u = 0) : ∀ᶠ a in small ι R, ∀ Z ∈ insert D (A : Set _),
      logTransvection B u a * Z - Z * logTransvection B u a ∈ A := by
    filter_upwards [(hR.tendsto (c := 2⁻¹) (by simp [map_ofNat])).eventually (conj u hu),
      (hR.tendsto (c := -2⁻¹) (by simp [map_ofNat])).eventually (conj u hu)] with a ha ha' Z hZ
    have e : logTransvection B u a = logTransvection B u (a * 2⁻¹) + logTransvection B u (a * 2⁻¹) := by
      ext v
      simp [← add_smul]
      congr 1
      field_simp
      ring
    have e' : logTransvection B u (a * -2⁻¹) = -logTransvection B u (a * 2⁻¹) := by ext; simp
    convert A.sub_mem (ha Z hZ) (ha' Z hZ) using 1
    rw [e, e']
    noncomm_ring
  obtain ⟨Z₀, hZ₀, v, hv, hZv⟩ := exists_mem_linearPart hR A h hF hq hD lie
  have all : ∀ Z : Module.End F V, ∀ᶠ a in small ι R, (a • Z).restrictScalars ℤ ∈ A :=
    h.mem_of_apply_ne_zero (hR.linearPart A)
    (fun c hc Z hZ => ((hR.tendsto hc).eventually hZ).mono fun a ha => by rwa [smul_smul])
    (fun u hu Z hZ => by
      obtain ⟨d, h₀, hι, hd⟩ := exists_of_small (lie u hu)
      refine ((hR.tendsto (c := d⁻¹) (by simp [hι])).eventually hZ).mono fun a ha => ?_
      convert hd _ (.inr ha) using 1
      ext v
      simp
      match_scalars <;> field_simp) hZ₀ hv hZv
  obtain ⟨w, hwR, hw₀, hw⟩ : ∃ w ∈ R, w ≠ 0 ∧ ι w = -w := by
    obtain ⟨w, hw₀, hw⟩ := h.exists_imaginary
    obtain ⟨d, -, h₀, hι, hd⟩ := hR.exists_mul_mem w
    exact ⟨_, hd, mul_ne_zero h₀ hw₀, by simp [hι, hw]⟩
  obtain ⟨d, hd, h₀, -, H⟩ := Eventually.and (all ((2 : F)⁻¹ • Z)) (all ((2 * w)⁻¹ • Z))
  refine ⟨d, hd, h₀, fun a ha => ?_⟩
  convert A.add_mem (H _ (R.add_mem ha (hR.map_mem a ha)) (by simp [h.involutive, add_comm])).1
    (H _ (R.mul_mem hwR (R.sub_mem ha (hR.map_mem a ha))) (by simp [h.involutive, hw]; ring)).2 using 1
  ext v
  simp
  match_scalars
  field_simp
  ring

end MainClauses.AnabelianReciprocity.Tower.Exact.Translation
