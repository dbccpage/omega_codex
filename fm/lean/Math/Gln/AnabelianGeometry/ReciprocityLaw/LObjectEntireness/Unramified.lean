import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntireness.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.CuspSequence
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.FrobeniusDense
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.InductionPlaces
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Tame
import Gln.AnabelianGeometry.ReciprocityLaw.LocalToGlobal

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
open NumberField Filter Topology
open scoped Pointwise

namespace Unramified

section characters
variable {L : Type} [Field L] [NumberField L] {p : ℕ} [Fact p.Prime]

theorem eventually_inertia_mem {U : Set (GaloisGroup L)} (hU : U ∈ 𝓝 1) :
    ∀ᶠ w : Place L in cofinite, ∀ τ, IsInertia w τ → τ ∈ U := by
  obtain ⟨F, hF⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois U).1 hU
  have : NumberField F := .of_module_finite L F
  filter_upwards [Galois.FrobeniusDense.eventually_restrict_eq_one (K := L) F] with w hw τ hτ
  exact hF (F.toIntermediateField.restrictNormalHom_ker.le (hw τ hτ))

theorem norm_pow_sub_one (n : ℕ) {u : ℤ_[p]} (hu : ‖u - 1‖ < ‖(p : ℤ_[p])‖) :
    ‖u ^ n - 1‖ = ‖(n : ℤ_[p])‖ * ‖u - 1‖ := by
  induction n using induction_on_primes generalizing u with
  | zero => simp
  | one => simp
  | prime_mul l n hl ih =>
    have hp : ‖(p : ℤ_[p])‖ ≤ ‖(l : ℤ_[p])‖ := by
      obtain rfl | h := eq_or_ne p l
      · rfl
      · exact (PadicInt.norm_le_one _).trans
          (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hl).2 h)).ge
    obtain ⟨t, ht⟩ : u - 1 ∣ ∑ i ∈ Finset.range l, (u ^ i - 1) :=
      Finset.dvd_sum fun i _ => sub_one_dvd_pow_sub_one u i
    have lt : ‖(u - 1) * t‖ < ‖(l : ℤ_[p])‖ :=
      (norm_mul_le_of_le le_rfl t.norm_le_one).trans_lt (by simpa using hu.trans_le hp)
    have h : ‖u ^ l - 1‖ = ‖(l : ℤ_[p])‖ * ‖u - 1‖ := by
      rw [← geom_sum_mul, norm_mul, ← max_eq_right lt.le, ← PadicInt.norm_add_eq_max_of_ne lt.ne, ← ht]
      simp
    rw [pow_mul, ih (h.trans_lt ((mul_le_of_le_one_left (norm_nonneg _)
      (PadicInt.norm_le_one _)).trans_lt hu)), h, Nat.cast_mul, norm_mul]
    ring

theorem norm_absNorm {w : Place L} (hw : (p : 𝓞 L) ∉ w.asIdeal) :
    ‖(w.asIdeal.absNorm : ℤ_[p])‖ = 1 := by
  refine PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 fun h => ?_)
  let _ := Ideal.Quotient.field w.asIdeal
  let _ := Fintype.ofFinite (𝓞 L ⧸ w.asIdeal)
  refine not_isUnit_prime_of_dvd_card (R := 𝓞 L ⧸ w.asIdeal) (p := p) ?_
    (Ne.isUnit (mt (Ideal.Quotient.eq_zero_iff_mem (a := (p : 𝓞 L))).1 hw))
  rwa [← Nat.card_eq_fintype_card]

theorem eventually_eq_one (η : GaloisGroup L →* ℤ_[p]ˣ) (hη : Continuous η) :
    ∀ᶠ w : Place L in cofinite, ∀ τ, IsInertia w τ → η τ = 1 := by
  have limit : Tendsto (fun σ => ‖(η σ).val - 1‖) (𝓝 1) (𝓝 0) :=
    ((Units.continuous_val.comp hη).sub continuous_const).norm.tendsto' _ _ (by simp)
  have pos : 0 < ‖(p : ℤ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (NeZero.ne p))
  filter_upwards [eventually_inertia_mem (limit.eventually_lt_const pos),
    eventually_natCast_notMem L p] with w small hw τ hτ
  obtain ⟨φ, -, -, h⟩ := Galois.tameRelation L w τ hτ
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm w)
  have power (k : ℕ) : η ((φ * τ * φ⁻¹ * (τ ^ w.asIdeal.absNorm)⁻¹) ^ k)⁻¹ = η τ ^ ((1 + m) * k) := by
    simp [hm, pow_mul, pow_succ]
  replace h := limit.comp (inv_one (G := GaloisGroup L) ▸ h.inv)
  simp only [Function.comp_def, power, Units.val_pow_eq_pow_val, norm_pow_sub_one _ (small τ hτ),
    Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_absNorm hw, one_pow, mul_one,
    tendsto_const_nhds_iff, mul_eq_zero, norm_eq_zero, Nat.cast_eq_zero] at h
  exact Units.ext (sub_eq_zero.1 (h.resolve_left (by omega)))

end characters

section cusps
variable {K : Type} [Field K] {X : Extension K} {Y : X.Level} {C C' : Set (Subgroup X.E)}
open LObject LObject.Cusp

theorem smul_eq_self (P : Presentation X) (hC : C ∈ Y.cusps) {r : Y.R} (hr : Y.proj r = 1) :
    MulAut.conj r.1 • C = C := by
  obtain ⟨x, -, rfl⟩ := (cusps_eq P Y).le hC
  exact (cusp_conjNormal Y r x).symm.trans (cusp_conj Y (u := ⟨r, (Y.mem_ker_proj r).1 hr⟩) r.2 x)

variable (hX : X.IsHyperbolic) (P : Presentation X)
include hX P

theorem smul_mem_cusps (r : Y.R) (hC : C ∈ Y.cusps) : MulAut.conj r.1 • C ∈ Y.cusps := by
  obtain ⟨x, hx, rfl⟩ := (cusps_eq P Y).le hC
  refine ⟨procyclicClosure (MulAut.conjNormal r.1 x), ?_, cusp_conjNormal Y r x⟩
  rw [procyclicClosure_conjNormal]
  exact hX.conj_mem_cuspGroups ((cuspGroups_eq P).ge ⟨x, hx, rfl⟩) r

theorem isClosed_smul_eq (hC : C ∈ Y.cusps) (hC' : C' ∈ Y.cusps) :
    IsClosed {r : Y.R | MulAut.conj r.1 • C = C'} := by
  obtain ⟨x, hx, rfl⟩ := (cusps_eq P Y).le hC
  obtain ⟨y, hy, rfl⟩ := (cusps_eq P Y).le hC'
  have closed : IsClosed {z : Y.R × X.Δ | z.2.1 ∈ Y.R ∧
      z.2.1 * (z.1.1 * x.1 * z.1.1⁻¹) * z.2.1⁻¹ ∈ procyclicClosure y} :=
    (Y.R.isClosed.preimage (by fun_prop)).inter (isClosed_closure.preimage (by fun_prop))
  refine (congrArg IsClosed (Set.ext fun r => ⟨?_, fun h => ?_⟩)).mp
    (isClosedMap_fst_of_compactSpace _ closed)
  · rintro ⟨⟨r, d⟩, ⟨hd, h⟩, rfl⟩
    have : procyclicClosure (MulAut.conjNormal d.1 (MulAut.conjNormal r.1 x)) = procyclicClosure y := by
      refine Layers.Cusps.cuspGroup_eq_of_le hX ?_ ((cuspGroups_eq P).ge ⟨y, hy, rfl⟩)
        (Layers.Cusps.closure_zpowers_le isClosed_closure h)
      rw [procyclicClosure_conjNormal, procyclicClosure_conjNormal]
      exact hX.conj_mem_cuspGroups (hX.conj_mem_cuspGroups ((cuspGroups_eq P).ge ⟨x, hx, rfl⟩) r) d
    refine ((cusp_conj Y hd _).trans (cusp_conjNormal Y r x)).symm.trans ?_
    rw [cusp, cusp, ← this]
    rfl
  · obtain ⟨d, hd, hΔ, h⟩ : procyclicClosure y ∈ cusp Y (MulAut.conjNormal r.1 x) :=
      ((cusp_conjNormal Y r x).trans h).ge ⟨1, one_mem _, one_mem _, by simp⟩
    rw [← procyclicClosure_conjNormal] at h
    exact ⟨(r, ⟨d, hΔ⟩), ⟨hd, h.ge (Layers.Cusps.mem_closure_zpowers _)⟩, rfl⟩

variable (Y) in
theorem eventually_smul_eq : ∀ᶠ w : Place Y.L in cofinite, ∀ r : Y.R, IsInertia w (Y.proj r) →
    ∀ C ∈ Y.cusps, MulAut.conj r.1 • C = C := by
  have finite : Y.cusps.Finite := finite_cusps P Y
  have near : ∀ᶠ r : Y.R in 𝓝 1, ∀ C ∈ Y.cusps, ∀ C' ∈ Y.cusps, C ≠ C' → MulAut.conj r.1 • C ≠ C' :=
    finite.eventually_all.2 fun C hC => finite.eventually_all.2 fun C' hC' =>
      eventually_imp_distrib_left.2 fun h =>
        (isClosed_smul_eq hX P hC hC').compl_mem_nhds (by simpa using h)
  filter_upwards [eventually_inertia_mem (map_one Y.proj ▸ Y.isOpenMap_proj.image_mem_nhds near)]
    with w hw r hr C hC
  obtain ⟨s, hs, h⟩ := hw _ hr
  have same := smul_eq_self P hC (r := s⁻¹ * r) (by simp [h])
  change MulAut.conj (s.1⁻¹ * r.1) • C = C at same
  rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff] at same
  exact by_contra fun ne => hs C hC _ (smul_mem_cusps hX P r hC) (Ne.symm ne) same.symm

theorem cuspFactor_congr {k : Type} [CommRing k] {r r' : Y.R} (c : Y.R) (h : ∀ C ∈ Y.cusps,
    MulAut.conj c.1 • MulAut.conj r.1 • C = MulAut.conj r'.1 • MulAut.conj c.1 • C) (T : k) :
    Y.cuspFactor r T = Y.cuspFactor r' T := by
  have power (i : ℕ) : ∀ C ∈ Y.cusps, MulAut.conj c.1 • MulAut.conj (r.1 ^ i) • C =
      MulAut.conj (r'.1 ^ i) • MulAut.conj c.1 • C := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro C hC
      simp only [pow_succ, map_mul, mul_smul, ih _ (smul_mem_cusps hX P r hC), h C hC]
  refine finprod_mem_eq_of_bijOn (MulAut.conj c.1 • ·) ⟨?_, (MulAction.injective _).injOn, ?_⟩
    fun O _ => by rw [Set.ncard_smul_set]
  · rintro _ ⟨C, hC, rfl⟩
    exact ⟨_, smul_mem_cusps hX P c hC, by simp only [Set.smul_set_range, power _ C hC]⟩
  · rintro _ ⟨C, hC, rfl⟩
    have hC' : MulAut.conj c.1⁻¹ • C ∈ Y.cusps := smul_mem_cusps hX P c⁻¹ hC
    refine ⟨_, ⟨_, hC', rfl⟩, ?_⟩
    simp only [Set.smul_set_range, power _ _ hC']
    rw [map_inv, smul_inv_smul]

end cusps
end Unramified

open Unramified in
theorem elementaryUnramified : ElementaryUnramified := by
  intro K _ _ X hX p _ ε Y
  obtain ⟨P⟩ : Nonempty (LObject.Presentation X) :=
    have ⟨g, n, h, a, b, c, hp, hc⟩ := hX.type
    ⟨g, n, a, b, c, h, hp, hc⟩
  filter_upwards [eventually_smul_eq Y hX P, eventually_eq_one (ε.toMonoidHom.comp Y.restrict)
    (ε.continuous.comp Y.isOpenEmbedding_restrict.continuous)] with w cusps character r r' hr hr'
  obtain ⟨c, hc⟩ := Y.surjective.exists.1 (Galois.InductionPlaces.exists_isInertia hr hr')
  have hε : ε (X.proj r) = ε (X.proj r') := by
    simpa [Y.restrict_proj, mul_inv_eq_one] using character _ hc
  ext1 T
  simp only [Extension.Level.elementaryFactor, hε]
  rw [cuspFactor_congr hX P (r' := r') c fun C hC => ?_]
  simpa [mul_smul] using cusps (c * r * c⁻¹ * r'⁻¹) (by simpa using hc) _
    (smul_mem_cusps hX P r' (smul_mem_cusps hX P c hC))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
