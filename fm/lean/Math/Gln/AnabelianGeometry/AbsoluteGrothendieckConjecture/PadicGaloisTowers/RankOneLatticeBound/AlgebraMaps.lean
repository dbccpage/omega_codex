import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.RootsOfUnity

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

def inertiaAlgHom (σ : padicInertiaSubgroup p) : ℂ_[p] →ₐ[completedMaxUnramified p] ℂ_[p] where
  toRingHom := MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ
  commutes' k := completedMaxUnramified_fix σ k k.2

theorem inertiaAlgHom_apply (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : inertiaAlgHom σ x = σ • x := rfl

theorem inertia_smul_algebraMap (σ : padicInertiaSubgroup p) (c : completedMaxUnramified p) :
    σ • algebraMap (completedMaxUnramified p) ℂ_[p] c = algebraMap (completedMaxUnramified p) ℂ_[p] c :=
  completedMaxUnramified_fix σ _ c.2

def inertiaEqualizerField (σ τ : padicInertiaSubgroup p) : IntermediateField (completedMaxUnramified p) ℂ_[p] :=
  (AlgHom.equalizer (inertiaAlgHom σ) (inertiaAlgHom τ)).toIntermediateField fun x hx => by
    show inertiaAlgHom σ x⁻¹ = inertiaAlgHom τ x⁻¹
    rw [map_inv₀, map_inv₀]
    exact congrArg _ hx

theorem mem_inertiaEqualizerField_iff {σ τ : padicInertiaSubgroup p} {y : ℂ_[p]} : y ∈ inertiaEqualizerField σ τ ↔ σ • y = τ • y := Iff.rfl

theorem coe_eq_sum_repr_smul_basis {M : IntermediateField (completedMaxUnramified p) ℂ_[p]} {r : ℕ}
    (b : Module.Basis (Fin r) (completedMaxUnramified p) M) (y : M) :
    (y : ℂ_[p]) = ∑ i, (b.repr y i : completedMaxUnramified p) • ((b i : M) : ℂ_[p]) := by
  conv_lhs => rw [← b.sum_repr y]
  rw [IntermediateField.coe_sum]
  rfl

theorem agree_M {M : IntermediateField (completedMaxUnramified p) ℂ_[p]} {r : ℕ}
    (b : Module.Basis (Fin r) (completedMaxUnramified p) M) {σ τ : padicInertiaSubgroup p}
    (h : ∀ i, σ • ((b i : M) : ℂ_[p]) = τ • ((b i : M) : ℂ_[p])) : M ≤ inertiaEqualizerField σ τ := by
  intro y hy
  have hs := coe_eq_sum_repr_smul_basis b ⟨y, hy⟩
  change ((⟨y, hy⟩ : M) : ℂ_[p]) ∈ inertiaEqualizerField σ τ
  rw [hs, mem_inertiaEqualizerField_iff, ← inertiaAlgHom_apply, ← inertiaAlgHom_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, inertiaAlgHom_apply,
    inertiaAlgHom_apply, h i]

theorem agree_F {M : IntermediateField (completedMaxUnramified p) ℂ_[p]} {r : ℕ}
    (b : Module.Basis (Fin r) (completedMaxUnramified p) M) (ζ : ℂ_[p]) {σ τ : padicInertiaSubgroup p}
    (h : ∀ i, σ • ((b i : M) : ℂ_[p]) = τ • ((b i : M) : ℂ_[p])) (hζ : σ • ζ = τ • ζ) :
    ∀ y ∈ M ⊔ IntermediateField.adjoin (completedMaxUnramified p) {ζ}, σ • y = τ • y := fun y hy =>
  mem_inertiaEqualizerField_iff.1 (sup_le (agree_M b h) (IntermediateField.adjoin_simple_le_iff.2 hζ) hy)

theorem smul_mem_sup_adjoin_rootOfUnity (M : IntermediateField (completedMaxUnramified p) ℂ_[p]) (m : ℕ) (ζ : ℂ_[p])
    (hζ : ζ ^ (p ^ m) = 1) (σ : padicInertiaSubgroup p) (hM : ∀ y ∈ M, σ • y ∈ M) :
    ∀ y ∈ M ⊔ IntermediateField.adjoin (completedMaxUnramified p) {ζ},
      σ • y ∈ M ⊔ IntermediateField.adjoin (completedMaxUnramified p) {ζ} := by
  intro y hy
  have hle : M ⊔ IntermediateField.adjoin (completedMaxUnramified p) {ζ} ≤
      (M ⊔ IntermediateField.adjoin (completedMaxUnramified p) {ζ}).comap (inertiaAlgHom σ) := by
    refine sup_le (fun z hz => ?_) (IntermediateField.adjoin_simple_le_iff.2 ?_)
    · show σ • z ∈ M ⊔ IntermediateField.adjoin (completedMaxUnramified p) {ζ}
      exact (le_sup_left : M ≤ M ⊔ IntermediateField.adjoin (completedMaxUnramified p) {ζ}) (hM z hz)
    · show σ • ζ ∈ M ⊔ IntermediateField.adjoin (completedMaxUnramified p) {ζ}
      rw [inertiaCyclotomicChar_cyc m ζ hζ σ]
      exact pow_mem ((le_sup_right : IntermediateField.adjoin (completedMaxUnramified p) {ζ} ≤
        M ⊔ IntermediateField.adjoin (completedMaxUnramified p) {ζ})
        (IntermediateField.mem_adjoin_simple_self _ _)) _
  exact hle hy

theorem mem_of_minpoly_unique_root (E : IntermediateField (completedMaxUnramified p) ℂ_[p]) (t : ℂ_[p])
    (ht : IsIntegral E t) (h : ∀ z : ℂ_[p], aeval z (minpoly E t) = 0 → z = t) : t ∈ E := by
  set P := (minpoly E t).map (algebraMap E ℂ_[p]) with hP
  have hsep : P.Separable := ((minpoly.irreducible ht).separable).map
  have hnd := nodup_roots hsep
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero (minpoly.ne_zero ht))
  have hsub : P.roots ≤ {t} := by
    rw [Multiset.le_iff_subset hnd]
    intro z hz
    rw [mem_roots hP0, IsRoot, hP, eval_map, ← aeval_def] at hz
    rw [Multiset.mem_singleton]
    exact h z hz
  have hcard := Multiset.card_le_card hsub
  rw [IsAlgClosed.card_roots_eq_natDegree, hP, natDegree_map, Multiset.card_singleton] at hcard
  have hpos := minpoly.natDegree_pos ht
  have h1 : (minpoly E t).natDegree = 1 := by omega
  obtain ⟨a, ha⟩ := (minpoly.natDegree_eq_one_iff).1 h1
  rw [← ha]
  exact a.2

theorem antitone_finite_eventually_const {α : Type*} (V : ℕ → Set α) (hV : Antitone V) (h0 : (V 0).Finite) :
    ∃ n1, ∀ m, n1 ≤ m → V m = V n1 := by
  have hne : (Set.range fun m => (V m).ncard).Nonempty := Set.range_nonempty _
  obtain ⟨n1, hn1⟩ := Nat.sInf_mem hne
  simp only at hn1
  refine ⟨n1, fun m hm => ?_⟩
  have hsub : V m ⊆ V n1 := hV hm
  have hfin : (V n1).Finite := h0.subset (hV (Nat.zero_le _))
  refine Set.eq_of_subset_of_ncard_le hsub ?_ hfin
  rw [hn1]
  exact Nat.sInf_le ⟨m, rfl⟩

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup
