import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.OrdinaryLine.Lemmas
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
open ThetaMeasures
open scoped BigOperators
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_LineContract
open Classical
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {P : Finset (AdelicSymplecticBasics.Pl E)}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (LocalGLProduct₂ E N P) V} {J : Subgroup (LocalGLProduct₂ E N P)}

abbrev orb (J : Subgroup (LocalGLProduct₂ E N P)) (g : LocalGLProduct₂ E N P) : Set (LocalGLProduct₂ E N P ⧸ J) :=
  MulAction.orbit J ((g : LocalGLProduct₂ E N P) : LocalGLProduct₂ E N P ⧸ J)

theorem fix_inv {y : V} (hy : y ∈ levelInvariants π J) {j : LocalGLProduct₂ E N P} (hj : j ∈ J) : π j y = y := by
  have := (Submodule.mem_iInf _).1 hy ⟨j, hj⟩
  simpa [sub_eq_zero] using this

theorem mem_levelInvariants {y : V} (h : ∀ j ∈ J, π j y = y) : y ∈ levelInvariants π J :=
  (Submodule.mem_iInf _).2 fun g => by simp [h g.1 g.2]

theorem pi_mul (a b : LocalGLProduct₂ E N P) (z : V) : π (a * b) z = π a (π b z) := by rw [map_mul]; rfl

theorem out_eq {y : V} (hy : y ∈ levelInvariants π J) (a : LocalGLProduct₂ E N P) : π (a : LocalGLProduct₂ E N P ⧸ J).out y = π a y := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul J a
  rw [e, pi_mul, fix_inv hy h.2]

theorem smul_coe' {G : Type} [Group G] (J : Subgroup G) (x y : G) :
    x • ((y : G) : G ⧸ J) = ((x * y : G) : G ⧸ J) := rfl

theorem hecke_eq_sum_of_finite {g : LocalGLProduct₂ E N P} (hf : (orb J g).Finite) (z : V) :
    hk π J g z = ∑ h ∈ hf.toFinset, π h.out z := by
  unfold hk ArithmeticGroupCohomology.dbl
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun h _ => by simp

theorem hecke_eq_zero_of_infinite {g : LocalGLProduct₂ E N P} (hf : ¬ (orb J g).Finite) : hk π J g = 0 := by
  unfold hk ArithmeticGroupCohomology.dbl
  rw [finsum_mem_eq_zero_of_infinite, map_zero]
  have : (Function.support fun h : LocalGLProduct₂ E N P ⧸ J =>
      (MonoidAlgebra.single ((MonoidHom.id (LocalGLProduct₂ E N P)) h.out) (1 : ℂ))) = Set.univ :=
    Set.eq_univ_of_forall fun h => by simp
  rw [this, Set.inter_univ]
  exact hf

theorem hecke_congr_orbit {g g' : LocalGLProduct₂ E N P} (h : orb J g = orb J g') : hk π J g = hk π J g' := by
  unfold hk ArithmeticGroupCohomology.dbl
  simp only [orb] at h
  rw [h]

theorem hecke_mul_mul_of_mem₂ {g a b : LocalGLProduct₂ E N P} (ha : a ∈ J) (hb : b ∈ J) : hk π J (a * g * b) = hk π J g := by
  apply hecke_congr_orbit
  apply MulAction.orbit_eq_iff.2
  refine ⟨⟨a, ha⟩, ?_⟩
  show ((a * g : LocalGLProduct₂ E N P) : LocalGLProduct₂ E N P ⧸ J) = ((a * g * b : LocalGLProduct₂ E N P) : LocalGLProduct₂ E N P ⧸ J)
  rw [QuotientGroup.eq, show (a * g)⁻¹ * (a * g * b) = b by group]; exact hb

theorem doubleCosetOp_mul_left {k : LocalGLProduct₂ E N P} (hk₁ : ∀ x ∈ J, k * x * k⁻¹ ∈ J) (hk₂ : ∀ x ∈ J, k⁻¹ * x * k ∈ J)
    (g : LocalGLProduct₂ E N P) {z : V} (hz : z ∈ levelInvariants π J) : hk π J (k * g) z = π k (hk π J g z) := by
  have e : orb J (k * g) = (fun q : LocalGLProduct₂ E N P ⧸ J => k • q) '' orb J g := by
    ext q
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      refine ⟨_, ⟨⟨_, hk₂ j hj⟩, rfl⟩, ?_⟩
      show ((k * (k⁻¹ * j * k * g) : LocalGLProduct₂ E N P) : LocalGLProduct₂ E N P ⧸ J) = ((j * (k * g) : LocalGLProduct₂ E N P) : LocalGLProduct₂ E N P ⧸ J)
      congr 1; group
    · rintro ⟨_, ⟨⟨j, hj⟩, rfl⟩, rfl⟩
      refine ⟨⟨_, hk₁ j hj⟩, ?_⟩
      show ((k * j * k⁻¹ * (k * g) : LocalGLProduct₂ E N P) : LocalGLProduct₂ E N P ⧸ J) = ((k * (j * g) : LocalGLProduct₂ E N P) : LocalGLProduct₂ E N P ⧸ J)
      congr 1; group
  by_cases hf : (orb J g).Finite
  · have hf' : (orb J (k * g)).Finite := e ▸ hf.image _
    rw [hecke_eq_sum_of_finite hf', hecke_eq_sum_of_finite hf, map_sum]
    have e' : hf'.toFinset = hf.toFinset.image fun q => k • q := by
      ext; simp only [Set.Finite.mem_toFinset, e, Finset.mem_image, Set.mem_image]
    rw [e', Finset.sum_image fun a _ b _ h => smul_left_cancel k h]
    refine Finset.sum_congr rfl fun q _ => ?_
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rw [MulAction.Quotient.smul_coe, out_eq hz, smul_eq_mul, pi_mul]
  · have hf' : ¬ (orb J (k * g)).Finite := by
      rw [e]; exact fun h => hf (h.of_finite_image fun a _ b _ h => smul_left_cancel k h)
    rw [hecke_eq_zero_of_infinite hf, hecke_eq_zero_of_infinite hf']; simp

theorem hk_mem (g : LocalGLProduct₂ E N P) {z : V} (hz : z ∈ levelInvariants π J) : hk π J g z ∈ levelInvariants π J := mem_levelInvariants fun j hj => by
  rw [← doubleCosetOp_mul_left (fun x hx => mul_mem (mul_mem hj hx) (inv_mem hj))
    (fun x hx => mul_mem (mul_mem (inv_mem hj) hx) hj) g hz,
    show j * g = j * g * 1 by rw [mul_one], hecke_mul_mul_of_mem₂ hj (one_mem _)]

theorem stable_sum {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v) (φ : V →ₗ[ℂ] ℂ) {y : V} (hy : y ∈ levelInvariants π J)
    {C : ℝ} (hC : 0 < C) (n : LocalGLProduct₂ E N P ⧸ J → ℕ) (hn : ∀ (j : J) q, n (j • q) = n q) :
    ∀ U : Finset (LocalGLProduct₂ E N P ⧸ J), (∀ (j : J), ∀ q ∈ U, j • q ∈ U) →
      (∀ q ∈ U, n q ≠ 0 → v (φ (hk π J q.out y)) < C) →
      v (φ (∑ q ∈ U, n q • π q.out y)) < C := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hst hb
    rcases U.eq_empty_or_nonempty with rfl | ⟨q₀, h₀⟩
    · simpa using hC
    let O := U.filter fun q => q ∈ MulAction.orbit J q₀
    have hsub : U \ O ⊂ U :=
      Finset.sdiff_ssubset (Finset.filter_subset _ _) ⟨q₀, Finset.mem_filter.2 ⟨h₀, MulAction.mem_orbit_self _⟩⟩
    have h1 := ih _ hsub (fun j q hq => by
        simp only [Finset.mem_sdiff, O, Finset.mem_filter, not_and] at hq ⊢
        refine ⟨hst j q hq.1, fun _ h => hq.2 hq.1 ?_⟩
        rwa [← MulAction.orbit_eq_iff, MulAction.orbit_smul, MulAction.orbit_eq_iff] at h)
      fun q hq => hb q (Finset.mem_sdiff.1 hq).1
    have he : (O : Set (LocalGLProduct₂ E N P ⧸ J)) = orb J q₀.out := by
      ext q
      simp only [O, Finset.coe_filter, orb, QuotientGroup.out_eq', Set.mem_setOf_eq, and_iff_right_iff_imp]
      rintro ⟨j, rfl⟩
      exact hst j _ h₀
    have hf : (orb J q₀.out).Finite := he ▸ O.finite_toSet
    have hO : ∑ q ∈ O, n q • π q.out y = n q₀ • hk π J q₀.out y := by
      have hO' : hf.toFinset = O := Finset.coe_injective (by rw [Set.Finite.coe_toFinset, he])
      rw [hecke_eq_sum_of_finite hf, hO', Finset.smul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨j, rfl⟩ := (Finset.mem_filter.1 hq).2
      rw [hn]
    have h2 : v (φ (n q₀ • hk π J q₀.out y)) < C := by
      by_cases h : n q₀ = 0
      · simpa [h] using hC
      · rw [map_nsmul, nsmul_eq_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (v.nonneg _) (CompatibilityTheory.IsNonarchimedean.apply_natCast_le_one hv)) (hb q₀ h₀ h)
    rw [← Finset.sum_sdiff (Finset.filter_subset _ U : O ⊆ U), map_add, hO]
    exact lt_of_le_of_lt (hv _ _) (max_lt h1 h2)

theorem comp_bound {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v) (φ : V →ₗ[ℂ] ℂ) {y : V} (hy : y ∈ levelInvariants π J)
    {C : ℝ} (hC : 0 < C) {g k s : LocalGLProduct₂ E N P} (hg : (orb J g).Finite) (hs : (orb J s).Finite)
    (hk₂ : ∀ x ∈ J, k⁻¹ * x * k ∈ J) (hb : ∀ j ∈ J, v (φ (hk π J (g * (k * j) * s) y)) < C) :
    v (φ (hk π J g (π k (hk π J s y)))) < C := by
  let a : LocalGLProduct₂ E N P ⧸ J → LocalGLProduct₂ E N P := fun h => h.out * k
  let U : Finset (LocalGLProduct₂ E N P ⧸ J) := hg.toFinset.biUnion fun h => hs.toFinset.image fun h' => a h • h'
  let n : LocalGLProduct₂ E N P ⧸ J → ℕ := fun q => (hg.toFinset.filter fun h => (a h)⁻¹ • q ∈ orb J s).card
  have key : ∀ (j : J) (h : LocalGLProduct₂ E N P ⧸ J), ∃ j' : J, (j : LocalGLProduct₂ E N P) * a h = a (j • h) * j' := fun j h => by
    have e1 : (j • h) = (((j : LocalGLProduct₂ E N P) * h.out : LocalGLProduct₂ E N P) : LocalGLProduct₂ E N P ⧸ J) := by
      conv_lhs => rw [← QuotientGroup.out_eq' h]
      rfl
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul J ((j : LocalGLProduct₂ E N P) * h.out)
    refine ⟨⟨k⁻¹ * (c : LocalGLProduct₂ E N P)⁻¹ * k, hk₂ _ (inv_mem c.2)⟩, ?_⟩
    simp only [a, e1, hc]; group
  have inv : ∀ (j : J) q h, (a (j • h))⁻¹ • j • q ∈ orb J s ↔ (a h)⁻¹ • q ∈ orb J s := fun j q h => by
    obtain ⟨j', e⟩ := key j h
    have : (a (j • h))⁻¹ • j • q = j' • (a h)⁻¹ • q := by
      show (a (j • h))⁻¹ • (j : LocalGLProduct₂ E N P) • q = (j' : LocalGLProduct₂ E N P) • (a h)⁻¹ • q
      rw [smul_smul, smul_smul]; congr 1
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, e]; group
    rw [this, ← MulAction.orbit_eq_iff, MulAction.orbit_smul, MulAction.orbit_eq_iff]
  have hn : ∀ (j : J) q, n (j • q) = n q := fun j q => by
    refine (Finset.card_bij (fun h _ => j • h) (fun h hh => ?_) (fun _ _ _ _ e => smul_left_cancel j e)
      fun h hh => ⟨j⁻¹ • h, ?_, smul_inv_smul j h⟩).symm
    · simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hh ⊢
      refine ⟨?_, (inv j q h).2 hh.2⟩
      obtain ⟨i, rfl⟩ := hh.1
      exact ⟨j * i, mul_smul _ _ _⟩
    · simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hh ⊢
      refine ⟨?_, (inv j q _).1 (by rw [smul_inv_smul]; exact hh.2)⟩
      obtain ⟨i, rfl⟩ := hh.1
      exact ⟨j⁻¹ * i, mul_smul _ _ _⟩
  have hsum : hk π J g (π k (hk π J s y)) = ∑ q ∈ U, n q • π q.out y := by
    have h1 : ∀ h ∈ hg.toFinset, π h.out (π k (hk π J s y)) =
        ∑ q ∈ U, if (a h)⁻¹ • q ∈ orb J s then π q.out y else 0 := fun h hh => by
      rw [← pi_mul, hecke_eq_sum_of_finite hs, map_sum, ← Finset.sum_filter]
      refine Finset.sum_bij (fun h' _ => a h • h') (fun h' hh' => ?_) (fun _ _ _ _ e => smul_left_cancel _ e)
        (fun q hq => ⟨(a h)⁻¹ • q, ?_, smul_inv_smul _ _⟩) fun h' _ => ?_
      · simp only [Finset.mem_filter, inv_smul_smul]
        exact ⟨Finset.mem_biUnion.2 ⟨h, hh, Finset.mem_image_of_mem _ hh'⟩, hs.mem_toFinset.1 hh'⟩
      · exact hs.mem_toFinset.2 (Finset.mem_filter.1 hq).2
      · conv_rhs => rw [← QuotientGroup.out_eq' h']
        rw [MulAction.Quotient.smul_coe, out_eq hy, smul_eq_mul]
        simp only [a, pi_mul]
    rw [hecke_eq_sum_of_finite hg, Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const]
  rw [hsum]
  refine stable_sum hv φ hy hC n hn U (fun j q hq => ?_) fun q hq _ => ?_
  · simp only [U, Finset.mem_biUnion, Finset.mem_image, Set.Finite.mem_toFinset] at hq ⊢
    obtain ⟨h, hh, h', hh', rfl⟩ := hq
    obtain ⟨j', e⟩ := key j h
    refine ⟨j • h, ?_, j' • h', ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := hh; exact ⟨j * i, mul_smul _ _ _⟩
    · obtain ⟨i, rfl⟩ := hh'; exact ⟨j' * i, mul_smul _ _ _⟩
    · show a (j • h) • (j' : LocalGLProduct₂ E N P) • h' = (j : LocalGLProduct₂ E N P) • a h • h'
      rw [smul_smul, smul_smul, e]
  · simp only [U, Finset.mem_biUnion, Finset.mem_image, Set.Finite.mem_toFinset] at hq
    obtain ⟨h, ⟨i, rfl⟩, h', ⟨i', rfl⟩, rfl⟩ := hq
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul J ((i : LocalGLProduct₂ E N P) * g)
    obtain ⟨c', hc'⟩ := QuotientGroup.mk_out_eq_mul J
      ((i : LocalGLProduct₂ E N P) * g * c * k * ((i' : LocalGLProduct₂ E N P) * s))
    have e : (a (i • ((g : LocalGLProduct₂ E N P) : LocalGLProduct₂ E N P ⧸ J)) • i' • ((s : LocalGLProduct₂ E N P) : LocalGLProduct₂ E N P ⧸ J)).out =
        (i : LocalGLProduct₂ E N P) * (g * (k * ((k⁻¹ * c * k) * i')) * s) * c' := by
      have h1 : i • ((g : LocalGLProduct₂ E N P) : LocalGLProduct₂ E N P ⧸ J) = (((i : LocalGLProduct₂ E N P) * g : LocalGLProduct₂ E N P) : LocalGLProduct₂ E N P ⧸ J) := rfl
      have h2 : i' • ((s : LocalGLProduct₂ E N P) : LocalGLProduct₂ E N P ⧸ J) = (((i' : LocalGLProduct₂ E N P) * s : LocalGLProduct₂ E N P) : LocalGLProduct₂ E N P ⧸ J) := rfl
      have h3 : a ((((i : LocalGLProduct₂ E N P) * g : LocalGLProduct₂ E N P)) : LocalGLProduct₂ E N P ⧸ J) = (i : LocalGLProduct₂ E N P) * g * c * k := by
        show (((i : LocalGLProduct₂ E N P) * g : LocalGLProduct₂ E N P) : LocalGLProduct₂ E N P ⧸ J).out * k = _
        exact congrArg (· * k) hc
      rw [h1, h2, h3]
      refine (congrArg Quotient.out (smul_coe' J _ _)).trans ?_
      refine hc'.trans ?_
      group
    rw [e, hecke_mul_mul_of_mem₂ i.2 c'.2]
    exact hb _ (mul_mem (hk₂ _ c.2) i'.2)

end ArtinAllFieldsLemmas.JO3_d11_LineContract
