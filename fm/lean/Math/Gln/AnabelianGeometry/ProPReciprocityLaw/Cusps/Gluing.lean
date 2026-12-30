import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Filling
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Rigid

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Cusps
open Filter Topology MulAction Forms.Rigidity Descent
open AnabelianReciprocityLaw (Extension)
open scoped Pointwise

variable {p : ℕ} {K k : Type} [Field K] [Field k] {X : Extension K} {N M : OpenNormalSubgroup X.E}
  {Y Y' Y'' : PuncturedCover p X k} {σ τ : k ≃+* k} {e e' : X.E} {f f' : Y.E → Y'.E}

variable (N σ e f) in
structure IsIsoOn : Prop where
  bijOn : Set.BijOn f (Y.filled N) (Y'.filled N)
  map_add : ∀ x ∈ Y.filled N, ∀ y ∈ Y.filled N, f (x + y) = f x + f y
  map_mul : ∀ x ∈ Y.filled N, ∀ y ∈ Y.filled N, f (x * y) = f x * f y
  map_algebraMap : ∀ c, f (algebraMap k Y.E c) = algebraMap k Y'.E (σ c)
  map_smul : ∀ γ : X.Δ, γ.1 ∈ N → ∀ y ∈ Y.filled N, f (γ • y) = MulAut.conjNormal e γ • f y

theorem IsIsoOn.comp {g : Y'.E → Y''.E} (hg : IsIsoOn N τ e' g) (h : IsIsoOn N σ e f) :
    IsIsoOn N (τ * σ) (e' * e) (g ∘ f) where
  bijOn := hg.bijOn.comp h.bijOn
  map_add x hx y hy := (congrArg g (h.map_add x hx y hy)).trans (hg.map_add _ (h.bijOn.1 hx) _ (h.bijOn.1 hy))
  map_mul x hx y hy := (congrArg g (h.map_mul x hx y hy)).trans (hg.map_mul _ (h.bijOn.1 hx) _ (h.bijOn.1 hy))
  map_algebraMap c := (congrArg g (h.map_algebraMap c)).trans (hg.map_algebraMap _)
  map_smul γ hγ y hy := by
    rw [Function.comp_apply, h.map_smul γ hγ y hy,
      hg.map_smul (MulAut.conjNormal e γ) (N.isNormal'.conj_mem _ hγ e) _ (h.bijOn.1 hy), _root_.map_mul]
    rfl

theorem PuncturedCover.IsSymmetry.isIsoOn {ε : Y.E ≃+* Y.E} (h : Y.IsSymmetry σ e ε) (hX : IsProHyperbolic p X)
    (N : OpenNormalSubgroup X.E) : IsIsoOn N σ e ε :=
  have := normal_cuspidalPart hX N
  ⟨ε.toEquiv.bijOn' (fun _ => h.mem_level _) fun _ => h.inv.mem_level _, by simp, by simp, h.1, fun γ _ y _ => h.2 γ y⟩

section
variable {A : Filling N} {Z Z' : UniversalCover p k A.P} {φ : Z.E →ₐ[k] Y.E} {φ' : Z'.E →ₐ[k] Y'.E}
  (hφ : A.IsCover φ) (hφ' : A.IsCover φ')
include hφ hφ'

theorem IsIsoOn.exists_ringEquiv (h : IsIsoOn N σ e f) : ∃ ε : Z.E ≃+* Z'.E, (∀ z, φ' (ε z) = f (φ z)) ∧
    (∀ c, ε (algebraMap k _ c) = algebraMap k _ (σ c)) ∧ ∀ γ z, ε (γ • z) = A.conj e γ • ε z := by
  have inj : Function.Injective φ' := φ'.injective
  choose ε hε using fun z => hφ'.exists_eq (h.bijOn.1 (hφ.mem z))
  have bijective : Function.Bijective ε := by
    refine ⟨fun x y eq => φ.injective (h.bijOn.injOn (hφ.mem x) (hφ.mem y) (hε x ▸ eq ▸ hε y)), fun z => ?_⟩
    obtain ⟨y, hy, eq⟩ := h.bijOn.surjOn (hφ'.mem z)
    obtain ⟨x, rfl⟩ := hφ.exists_eq hy
    exact ⟨x, inj ((hε x).trans eq)⟩
  refine ⟨⟨.ofBijective ε bijective, fun x y => inj ?_, fun x y => inj ?_⟩, hε, fun c => inj ?_,
    A.surjective_q.forall.2 fun x z => inj ((hε _).trans ?_)⟩
  · simp [hε, h.map_mul _ (hφ.mem x) _ (hφ.mem y)]
  · simp [hε, h.map_add _ (hφ.mem x) _ (hφ.mem y)]
  · simp [hε, h.map_algebraMap]
  · rw [A.conj_q, hφ'.map_smul, hφ.map_smul, h.map_smul _ x.2 _ (hφ.mem z), ← hε]
    rfl

theorem exists_isIsoOn (ε : Z.E ≃+* Z'.E) (const : ∀ c, ε (algebraMap k _ c) = algebraMap k _ (σ c))
    (deck : ∀ γ z, ε (γ • z) = A.conj e γ • ε z) : ∃ f : Y.E → Y'.E, IsIsoOn N σ e f := by
  obtain ⟨f, hf⟩ : ∃ f : Y.E → Y'.E, ∀ z, f (φ z) = φ' (ε z) := ⟨_, φ.injective.extend_apply (φ' ∘ ε) 0⟩
  have all {Q : Y.E → Prop} (h : ∀ z, Q (φ z)) : ∀ ⦃y⦄, y ∈ Y.filled N → Q y := fun _ hy =>
    (hφ.exists_eq hy).elim fun z hz => hz ▸ h z
  refine ⟨f, ⟨all fun z => hf z ▸ hφ'.mem _, all fun x => all fun y eq => ?_, fun y hy => ?_⟩,
    all fun x => all fun y => ?_, all fun x => all fun y => ?_, fun c => ?_, fun γ hγ => all fun z => ?_⟩
  · rw [hf, hf] at eq
    rw [ε.injective (φ'.injective eq)]
  · obtain ⟨z, rfl⟩ := hφ'.exists_eq hy
    exact ⟨_, hφ.mem (ε.symm z), by simp [hf]⟩
  · rw [← map_add, hf, hf, hf, map_add, map_add]
  · rw [← map_mul, hf, hf, hf, map_mul, map_mul]
  · rw [← φ.commutes, hf, const, φ'.commutes]
  · rw [← hφ.map_smul ⟨γ, hγ⟩, hf, hf, deck, A.conj_q, hφ'.map_smul]

end

variable [RiemannExistence] [Fact p.Prime] [IsAlgClosed k] [CharZero k] (hX : IsProHyperbolic p X)

namespace IsIsoOn
variable (h : IsIsoOn N σ e f) (deep : ∃ (A : Filling N) (g : ℕ), 2 ≤ g ∧ IsProSurfaceGroup p g A.P)
include h deep

theorem unique (h' : IsIsoOn N σ e f') {y : Y.E} (hy : y ∈ Y.filled N) : f y = f' y := by
  obtain ⟨A, g, hg, hP⟩ := deep
  obtain ⟨Z, φ, hφ⟩ := A.exists_cover Y
  obtain ⟨Z', φ', hφ'⟩ := A.exists_cover Y'
  obtain ⟨ε, hε, const, deck⟩ := h.exists_ringEquiv hφ hφ'
  obtain ⟨ε', hε', const', deck'⟩ := h'.exists_ringEquiv hφ hφ'
  obtain ⟨z, rfl⟩ := hφ.exists_eq hy
  rw [← hε, ← hε', Z.ringEquiv_ext Z' hg hP (fun c => (const c).trans (const' c).symm) deck deck']

include hX

theorem apply_smul (δ : X.Δ) {y : Y.E} (hy : y ∈ Y.filled N) : f (δ • y) = MulAut.conjNormal e δ • f y := by
  have other := ((Y'.isSymmetry_deck (MulAut.conjNormal e δ)).isIsoOn hX N).comp h
  rw [MulAut.conjNormal_apply, inv_mul_cancel_right] at other
  exact (h.comp ((Y.isSymmetry_deck δ).isIsoOn hX N)).unique deep other hy

theorem mono (le : N ≤ M) : IsIsoOn M σ e f := by
  have sub := Y.filled_antitone le
  have key {y} (hy : y ∈ Y.filled N) : f y ∈ Y'.filled M ↔ y ∈ Y.filled M := by
    rw [Y.mem_level, Y'.mem_level, (MulAut.conjNormal e).surjective.forall]
    refine forall_congr' fun γ => imp_congr ?_ ?_
    · rw [Subgroup.mem_subgroupOf, MulAut.conjNormal_apply, (normal_cuspidalPart hX M).mem_comm_iff, inv_mul_cancel_left]
      rfl
    · rw [← h.apply_smul hX deep γ hy]
      exact h.bijOn.injOn.eq_iff (((Y.isSymmetry_deck γ).isIsoOn hX N).bijOn.1 hy) hy
  refine ⟨⟨fun y hy => (key (sub hy)).2 hy, h.bijOn.injOn.mono sub, fun z hz => ?_⟩,
    fun x hx y hy => h.map_add x (sub hx) y (sub hy), fun x hx y hy => h.map_mul x (sub hx) y (sub hy),
    h.map_algebraMap, fun γ _ y hy => h.apply_smul hX deep γ (sub hy)⟩
  obtain ⟨y, hy, rfl⟩ := h.bijOn.surjOn (Y'.filled_antitone le hz)
  exact ⟨y, (key hy).1 hz, rfl⟩

end IsIsoOn

include hX in
theorem exists_ringEquiv_of_eventually (h : ∀ᶠ N in atBot, ∃ f : Y.E → Y'.E, IsIsoOn N σ e f) :
    ∃ ε : Y.E ≃+* Y'.E, (∀ c, ε (algebraMap k _ c) = algebraMap k _ (σ c)) ∧
      ∀ (γ : X.Δ) y, ε (γ • y) = MulAut.conjNormal e γ • ε y := by
  obtain ⟨f, h⟩ := h.choice
  have deep := Y.eventually_exists_filling hX
  have stable : ∀ᶠ M in atBot, ∀ y ∈ Y.filled M, ∀ᶠ N in atBot, f N y = f M y := by
    filter_upwards [h, deep] with M hM dM y hy
    filter_upwards [h, deep, eventually_le_atBot M] with N hN dN le using (hN.mono hX dN le).unique dM hM hy
  have limit (y) : ∃ z, ∀ᶠ N in atBot, f N y = z :=
    (stable.and (Y.eventually_mem_filled y)).exists.elim fun _ h => ⟨_, h.1 y h.2⟩
  choose ε hε using limit
  have of {Q : Prop} (h : ∀ᶠ _ : OpenNormalSubgroup X.E in atBot, Q) : Q := eventually_const.1 h
  have mem := Y.eventually_mem_filled
  have bijective : Function.Bijective ε := by
    refine ⟨fun x y eq => of ?_, fun z => of ?_⟩
    · filter_upwards [h, mem x, mem y, hε x, hε y] with N h hx hy a b using h.bijOn.injOn hx hy (by rw [a, b, eq])
    · filter_upwards [h, stable, Y'.eventually_mem_filled z] with N h stable hz
      obtain ⟨y, hy, rfl⟩ := h.bijOn.surjOn hz
      exact ⟨y, of (((hε y).and (stable y hy)).mono fun _ h => h.1.symm.trans h.2)⟩
  refine ⟨⟨.ofBijective ε bijective, fun x y => of (Q := ε _ = ε x * ε y) ?_, fun x y => of (Q := ε _ = ε x + ε y) ?_⟩,
    fun c => of ?_, fun γ y => of (Q := ε _ = _ • ε y) ?_⟩
  · filter_upwards [h, mem x, mem y, hε x, hε y, hε (x * y)] with N h hx hy a b c
    rw [← a, ← b, ← c, h.map_mul x hx y hy]
  · filter_upwards [h, mem x, mem y, hε x, hε y, hε (x + y)] with N h hx hy a b c
    rw [← a, ← b, ← c, h.map_add x hx y hy]
  · filter_upwards [h, hε (algebraMap k _ c)] with N h a using a.symm.trans (h.map_algebraMap c)
  · filter_upwards [h, deep, mem y, hε y, hε (γ • y)] with N h deep hy a b
    rw [← a, ← b, h.apply_smul hX deep γ hy]

end MainClauses.AnabelianReciprocity.ProP.Cusps
