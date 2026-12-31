import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Graph.Affine
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Graph
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups Graph.Affine

variable {p g n : ℕ} {D P : Type} [Group D] [Group P]

theorem map_rel (φ : D →* P) (α β : Fin g → D) (z : Fin n → D) :
    φ (rel α β z) = rel (fun i => φ (α i)) (fun i => φ (β i)) fun j => φ (z j) := by
  simp [rel, map_list_prod, Function.comp_def]

theorem rel_eq_prod {C : Type} [CommGroup C] (α β : Fin g → C) (z : Fin n → C) : rel α β z = ∏ j, z j := by
  simp [rel, List.prod_ofFn]

variable [TopologicalSpace D]

variable (p) in
def IsBoundary (y : Fin n → D) : Prop :=
  ∃ (g : ℕ) (α β : Fin g → D) (z d : Fin n → D), MarkSys p α β z ∧
    ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∃ N, p.Coprime N ∧
      ∀ (φ : D →* P) j, φ (z j) = φ (d j) * φ (y j) ^ N * (φ (d j))⁻¹

theorem IsBoundary.prod_eq_one {y : Fin n → D} (hy : IsBoundary p y) {C : Type} [CommGroup C] [Finite C]
    (hC : IsPGroup p C) (φ : D →* C) : ∏ j, φ (y j) = 1 := by
  obtain ⟨g, α, β, z, d, marked, power⟩ := hy
  obtain ⟨N, coprime, hN⟩ := power C hC
  refine (hC.powEquiv coprime).injective ?_
  simpa [map_rel, rel_eq_prod, hN, Finset.prod_pow] using congrArg φ marked.2.2.1

theorem IsBoundary.exists_cocycle {y : Fin n → D} (hy : IsBoundary p y) {Γ M : Type} [Group Γ] [Finite Γ]
    [AddCommGroup M] [Finite M] [DistribMulAction Γ M] (hΓ : IsPGroup p Γ) (hM : IsPGroup p (Multiplicative M))
    (π : D →* Γ) (hπ : IsLocallyConstant π) (onto : Function.Surjective π) (m : Fin n → M)
    (balanced : ∀ (T : Type) [AddCommGroup T] (ε : M →+ T), (∀ d μ, ε (π d • μ) = ε μ) → ∑ j, ε (m j) = 0) :
    ∃ u : D → M, IsLocallyConstant u ∧ (∀ a b, u (a * b) = u a + π a • u b) ∧
      ∀ j, ∃ κ, u (y j) = m j + κ - π (y j) • κ := by
  obtain ⟨g, α, β, z, d, ⟨-, -, relation, universal⟩, power⟩ := hy
  have hP := isPGroup hM hΓ
  obtain ⟨N, coprime, hN⟩ := power _ hP
  let s : D →* Affine M Γ := .mk' (fun a => ⟨0, π a⟩) fun _ _ => by ext <;> simp
  have hs (a) : (s a).linear = π a := rfl
  let η (j) : Affine M Γ := ⟨m j, π (y j)⟩
  let ξ (j) := s (d j) * η j ^ N * (s (d j))⁻¹
  have hξ (j) : (ξ j).linear = π (z j) := by simpa [ξ, η, hs] using congrArg linear (hN s j).symm
  have image := (map_rel π α β z).symm.trans ((congrArg π relation).trans π.map_one)
  have unique (φ : D →* Γ) (h) : φ = π :=
    (universal Γ hΓ _ _ _ image).unique h ⟨hπ, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨J, hα, hβ, hz, adjust⟩ := exists_surfaceWord_eq (fun i => s (α i)) (fun i => s (β i)) ξ
  simp only [hs, hξ] at hα hβ hz
  let ε := QuotientAddGroup.mk' J
  have invariant (γ : Γ) (μ) : ε (γ • μ) = ε μ := by
    obtain ⟨a, rfl⟩ := onto γ
    obtain ⟨φ, ⟨hφ, h₁, h₂, h₃⟩, -⟩ := universal (trivialModulo Γ J) (hΓ.to_subgroup _) (fun i => ⟨_, hα i⟩)
      (fun i => ⟨_, hβ i⟩) (fun j => ⟨_, hz j⟩) (Subtype.ext ((map_rel (trivialModulo Γ J).subtype _ _ _).trans image))
    rw [← unique ((Subgroup.subtype _).comp φ) ⟨hφ.comp Subtype.val, by simp [h₁, h₂, h₃]⟩]
    exact (QuotientAddGroup.eq_iff_sub_mem.2 ((φ a).2 μ)).symm
  let χ : Affine M Γ →* Multiplicative (M ⧸ J) := .mk' (fun a => .ofAdd (ε a.vector)) fun a b => by
    simp only [mul_vector, map_add, invariant, ofAdd_add]
  let w := rel (fun i => s (α i)) (fun i => s (β i)) ξ
  have hw : χ w = 1 := by
    have : ∏ j, χ (η j) = 1 := balanced _ ε fun _ => invariant _
    simp [w, map_rel, rel_eq_prod, ξ, Finset.prod_pow, this]
  have hw' : w.linear = 1 := (map_rel linearHom _ _ _).trans (by simpa only [linearHom_apply, hs, hξ] using image)
  obtain ⟨a, b, κ, ha, hb, eq⟩ := adjust (-w.vector) (neg_mem ((QuotientAddGroup.eq_zero_iff _).1 hw))
  obtain ⟨φ, ⟨hφ, h₁, h₂, h₃⟩, -⟩ := universal _ hP a b _
    (eq.trans (show translation (-w.vector) * w = 1 by ext <;> simp [hw']))
  have lifts (x) : (φ x).linear = π x :=
    DFunLike.congr_fun (unique (linearHom.comp φ) ⟨hφ.comp linear, by simp [h₁, h₂, h₃, ha, hb, hs, hξ]⟩) x
  refine ⟨fun x => (φ x).vector, hφ.comp vector, by simp [lifts], fun j => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (φ (d j))⁻¹ * translation (κ j) * s (d j) := ⟨_, rfl⟩
  have one : θ.linear = 1 := by simp [hθ, lifts, hs]
  have : φ (y j) = θ * η j * θ⁻¹ := (hP.powEquiv coprime).injective <| (MulAut.conj (φ (d j))).injective <| by
    simp only [IsPGroup.powEquiv_apply, MulAut.conj_apply, conj_pow]
    rw [← hN, h₃, hθ]
    simp [ξ, mul_assoc]
  exact ⟨θ.vector, by simp [this, one, η, sub_eq_add_neg, add_comm]⟩

theorem isBoundary_flags [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k genus : ℕ}
    {G : CuspidalGraphOfGroups F k 0} {legs : Fin 0 → F} (good : G.Good p legs genus) (v : Fin (G.r + 1)) :
    ∃ y : Fin (G.nv v) → G.D v, IsBoundary p y ∧ ∀ j, y j = G.y (G.ev v j) := by
  obtain ⟨u, power⟩ := good.2.2.2.2.2.1
  choose d hd e continuous one value using power v
  have mem (j) : G.y (G.ev v j) ∈ G.D v := by simpa only [(G.ev v j).2] using G.hy (G.ev v j)
  have natural (n : ℕ) : Multiplicative.ofAdd (n : ℤ_[p]) = Multiplicative.ofAdd 1 ^ n := by simp [← ofAdd_nsmul]
  have range (j) (a : ℤ_[p]) : e j (.ofAdd a) ∈ G.D v :=
    PadicInt.denseRange_natCast.induction_on a ((good.1.1 v).1.preimage ((continuous j).comp continuous_ofAdd))
      fun n => by simpa only [natural, map_pow, one] using pow_mem (mem j) n
  refine ⟨fun j => ⟨_, mem j⟩, ⟨_, G.α v, G.β v, G.z v, fun j => ⟨_, hd j⟩, (good.1.1 v).2.1, fun P _ _ hP => ?_⟩,
    fun _ => rfl⟩
  obtain ⟨m, card⟩ := hP.exists_card_eq
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec (m + 1) (u v).1)
  generalize (u v).1.appr (m + 1) = N at ha
  refine ⟨N, (Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_, fun φ j => ?_⟩
  · rintro ⟨b, rfl⟩
    exact PadicInt.irreducible_p.not_isUnit
      (isUnit_of_dvd_unit (x := (p : ℤ_[p])) ⟨(p : ℤ_[p]) ^ m * a + b, by push_cast at ha; linear_combination ha⟩ (u v).isUnit)
  have split : Multiplicative.ofAdd (u v).1 = .ofAdd 1 ^ N * .ofAdd (p * a) ^ Nat.card P := by
    rw [← natural, ← ofAdd_nsmul, ← ofAdd_add, card, nsmul_eq_mul]
    exact congrArg _ (by push_cast; linear_combination ha)
  have : G.z v j = ⟨_, hd j⟩ * (⟨_, mem j⟩ ^ N * ⟨_, range j (p * a)⟩ ^ Nat.card P) * ⟨_, hd j⟩⁻¹ := by
    have := value j
    rw [split, map_mul, map_pow, map_pow, one] at this
    ext
    simp only [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_inv, this]
    group
  simp only [this, map_mul, map_pow, map_inv, pow_card_eq_one', mul_one]

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Graph
