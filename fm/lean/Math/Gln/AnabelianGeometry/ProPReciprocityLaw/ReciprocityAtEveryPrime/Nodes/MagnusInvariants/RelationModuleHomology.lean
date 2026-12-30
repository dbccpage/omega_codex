import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Monsky
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.FreeProPGroups
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Layer
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Power

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Invariants
open Function Multiplicative Density.Measures
open Tower (Layer IsFree IsBasis IsProP)

variable {p : ℕ} [Fact p.Prime] {D I T : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CommGroup T]
  [TopologicalSpace T] {x : I → D}

theorem apply_eq_of_isHomology {π : D →ₜ* T} (hπ : IsHomology π) {A : Type} [CommGroup A] (f : D →* A)
    (hf : IsClosed (f.ker : Set D)) {u v : D} (h : π u = π v) : f u = f v :=
  f.eq_iff.2 (closure_commutator_le_ker f hf (hπ.ker.le (π.toMonoidHom.eq_iff.1 h)))

theorem isHomology_layer (U : Subgroup D) : IsHomology (Layer.mk U) :=
  ⟨Layer.mk_surjective U, QuotientGroup.ker_mk' _⟩

variable [TotallyDisconnectedSpace D]

theorem basis_induction [CompactSpace D] (h : IsFreeBasis p x) {P : D → Prop} (closed : IsClosed {γ | P γ}) (one : P 1)
    (basis : ∀ i, P (x i)) (mul : ∀ γ δ, P γ → P δ → P (γ * δ)) (γ : D) : P γ :=
  closure_minimal (Submonoid.closure_le (S := ⟨⟨{γ | P γ}, mul _ _⟩, one⟩).2 (Set.range_subset_iff.2 basis)) closed
    (dense_submonoidClosure_iff_subgroupClosure.2 h.dense γ)

theorem isFree_layer [Fintype I] {U : Subgroup D} [CompactSpace U] {y : I → U} (h : IsFreeBasis p y) :
    IsFree p (Layer U) := by
  classical
  have : IsProP p U := .of_isPGroup_quotient h.1
  have basis : IsBasis p fun i : I => ofAdd (Pi.single i 1 : I → ℤ_[p]) := ⟨.refl _, fun _ => rfl⟩
  obtain ⟨f, hf⟩ := h.exists_lift (Forms.Rigidity.isProPGroup_of_tendsto (IsFree.isProP p _).tendsto_pow)
    fun i => ofAdd (Pi.single i 1 : I → ℤ_[p])
  simp only [funext_iff, comp_apply] at hf
  let g := Tower.padicCombination p (Layer.mk U ∘ y)
  have left : ∀ u, g (f u) = Layer.mk U u := basis_induction h (isClosed_eq (by fun_prop) (by fun_prop)) (by simp)
    (by simp [hf, g]) (by simp +contextual only [map_mul, implies_true])
  have right : (Layer.lift f).comp g = .id _ := basis.hom_ext (by simp [hf, g])
  exact .of_equiv_pi ⟨⟨⟨Layer.lift f, g, (Layer.mk_surjective U).forall.2 left, DFunLike.congr_fun right⟩,
    map_mul (Layer.lift f)⟩, map_continuous (Layer.lift f), map_continuous g⟩

variable [CompactSpace D] (h : IsFreeBasis p x) (U : OpenNormalSubgroup D)
include h

theorem exists_crossedHom {A : Type} [AddCommGroup A] [Finite A] {n : ℕ} (hA : Nat.card A = p ^ n)
    (v : I → D ⧸ U.toSubgroup → A) : ∃ d : D → D ⧸ U.toSubgroup → A, IsLocallyConstant d ∧ (∀ i, d (x i) = v i) ∧
      ∀ γ δ q, d (γ * δ) q = d γ q + d δ ((γ : D ⧸ U.toSubgroup)⁻¹ * q) := by
  obtain ⟨m, hm⟩ := (h.1 U).exists_card_eq
  obtain ⟨f, ⟨hf, values⟩, -⟩ := h.2 (Multiplicative A ≀ᵣ (D ⧸ U.toSubgroup)) (fun i => ⟨ofAdd ∘ v i, x i⟩) <|
    .of_card (n := n * p ^ m + m) (by rw [RegularWreathProduct.card, Nat.card_congr toAdd, hA, hm, pow_add, pow_mul])
  simp only [funext_iff, comp_apply] at values
  have right : ∀ γ, (f γ).right = γ := basis_induction h
    (isClosed_eq (hf.comp (·.right)).continuous QuotientGroup.continuous_mk) (by simp) (by simp [values]) (by simp +contextual)
  exact ⟨fun γ q => ((f γ).left q).toAdd, hf.comp fun w q => (w.left q).toAdd, by simp [values], by simp [right]⟩

theorem index_dvd [Fintype I] {π : U.toSubgroup →ₜ* T} (hπ : IsHomology π) {a : ℕ} (b : D → U.toSubgroup)
    (mul : ∀ γ δ, π (b (γ * δ)) = π (b γ * MulAut.conjNormal γ (b δ))) (res : ∀ u : U.toSubgroup, π (b u) = π (u ^ a)) :
    U.toSubgroup.index ∣ a := by
  classical
  have := Fintype.ofFinite (D ⧸ U.toSubgroup)
  obtain ⟨n, hn⟩ := (h.1 U).exists_card_eq
  rw [Subgroup.index, ← ZMod.natCast_eq_zero_iff]
  rw [Nat.card_eq_fintype_card] at hn ⊢
  obtain ⟨d, hd, values, add⟩ := exists_crossedHom h U (A := I → ZMod (Fintype.card (D ⧸ U.toSubgroup)))
    (n := n * Nat.card I) (by rw [Nat.card_fun, Nat.card_zmod, hn, pow_mul])
    fun i q j => if j = i then if q = 1 then 1 else 0 else 0
  have one (u : U.toSubgroup) : (u.1 : D ⧸ U.toSubgroup) = 1 := (QuotientGroup.eq_one_iff _).2 u.2
  have fox : ∀ (γ : D) q, ∑ i, (d γ (q * (x i : D ⧸ U.toSubgroup)⁻¹) i - d γ q i) =
      (if q = γ then 1 else 0) - if q = 1 then 1 else 0 := by
    refine basis_induction h ?_ (fun q => ?_) (by simp [values, mul_inv_eq_one]) fun γ δ hγ hδ q => ?_
    · exact (isClosed_discrete {z : (D ⧸ U.toSubgroup → I → ZMod (Fintype.card (D ⧸ U.toSubgroup))) × D ⧸ U.toSubgroup |
        ∀ q, ∑ i, (z.1 (q * (x i : D ⧸ U.toSubgroup)⁻¹) i - z.1 q i) = (if q = z.2 then 1 else 0) - if q = 1 then 1 else 0}).preimage
          (hd.continuous.prodMk QuotientGroup.continuous_mk)
    · simp [show ∀ q, d 1 q = 0 by simpa using add 1 1]
    simp only [add, Pi.add_apply, add_sub_add_comm, Finset.sum_add_distrib, ← mul_assoc, hγ, hδ]
    simp [inv_mul_eq_iff_eq_mul]
    congr
  let φ : U.toSubgroup →* _ := .mk' (fun u => ofAdd (d u)) fun u v =>
    congrArg ofAdd (show d (u * v) = d u + d v from funext (by simp [add, one]))
  have congr {u v} (e : π u = π v) : d u = d v :=
    apply_eq_of_isHomology hπ φ ((hd.comp_continuous continuous_subtype_val).isClosed_fiber 0) e
  have conj (γ : D) (u : U.toSubgroup) (q) : d (MulAut.conjNormal γ u) q = d u ((γ : D ⧸ U.toSubgroup)⁻¹ * q) := by
    have := add (MulAut.conjNormal γ u) γ q
    rw [one, inv_one, one_mul, show (MulAut.conjNormal γ u).1 * γ = γ * u by simp, add] at this
    linear_combination -this
  let e (γ : D) (q) := a • d γ q - d (b γ) q
  have he (γ δ q) : e (γ * δ) q = e γ q + e δ ((γ : D ⧸ U.toSubgroup)⁻¹ * q) := by
    simp only [e, congr (mul γ δ), Subgroup.coe_mul, add, one, conj, inv_one, one_mul]
    module
  have out (γ : D) (q) : e (γ : D ⧸ U.toSubgroup).out q = e γ q := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup γ
    rw [hu, he, add_eq_left]
    exact sub_eq_zero.2 (congrFun ((congr (res u)).trans (congrArg toAdd (φ.map_pow u a))).symm _)
  have const (δ : D) (i) : ∑ g : D ⧸ U.toSubgroup, (e g.out (δ : D ⧸ U.toSubgroup)⁻¹ i - e g.out 1 i) = 0 := by
    have (g : D ⧸ U.toSubgroup) := out (δ * g.out) 1
    simp only [QuotientGroup.mk_mul, QuotientGroup.out_eq', he, mul_one] at this
    rw [Finset.sum_sub_distrib, ← Equiv.sum_comp (.mulLeft (δ : D ⧸ U.toSubgroup)) fun g => e g.out 1 i]
    simp [this, Finset.sum_add_distrib]
  have trace (γ : D) : ∑ i, (e γ (x i : D ⧸ U.toSubgroup)⁻¹ i - e γ 1 i) =
      a * ((if 1 = (γ : D ⧸ U.toSubgroup) then 1 else 0) - 1) := by
    have h₁ := fox γ 1
    have h₂ := fox (b γ) 1
    simp only [e, Pi.sub_apply, Pi.smul_apply, Finset.sum_sub_distrib, ← Finset.smul_sum, one, one_mul, ite_true] at h₁ h₂ ⊢
    linear_combination a * h₁ - h₂
  have := Finset.sum_eq_zero (s := .univ) fun i _ => const (x i) i
  rw [Finset.sum_comm] at this
  simp only [trace, ← Finset.mul_sum] at this
  simpa using this

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Invariants
