import Gln.ArtinConjecture.AllFields.PadicFamilies.GenericFibre.Nullstellensatz
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension

set_option synthInstance.maxHeartbeats 200000
open PadicHodge IsLocalRing
open scoped TensorProduct Topology
noncomputable section
namespace ArtinAllFields.SL.RigidGenericFibre
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {A σ : Type} [CommRing A] [Algebra (OE E) A]
  [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [Fintype σ]

open Aux

theorem Aux.inc_finite {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] (le : E ≤ E') : (inc le).Finite :=
  letI := (inc le).toAlgebra
  finite_of_complete (A := OE E') (maximalIdeal (OE E))
    (Ideal.map_le_iff_le_comap.2 fun o h => (mem_maximalIdeal_integers_iff_norm_lt_one (o := inc le o)).2 ((mem_maximalIdeal_integers_iff_norm_lt_one (o := o)).1 h))
    fun P hP h => (le_maximalIdeal hP.ne_top).antisymm fun o ho =>
      Aux.algebraMap_mem (E := E') hP (by simpa only [map_natCast] using h p (mem_maximalIdeal_integers_iff_norm_lt_one.2 norm_p)) (mem_maximalIdeal_integers_iff_norm_lt_one.1 ho)

theorem Aux.max_disc : maximalIdeal (MvPowerSeries σ A) = (maximalIdeal A).map MvPowerSeries.C ⊔ .span (Set.range MvPowerSeries.X) := by
  rw [ArtinSoluble.CA.maximalIdeal_mvPowerSeries, ArtinSoluble.CA.comap_constantCoeff]

theorem exists_disc_pt (x : Pts E A) (t : σ → Qp p) (ht : ∀ i, ‖t i‖ < 1) :
    ∃ y : Pts E (MvPowerSeries σ A), (∀ a, y (.C a) = x a) ∧ ∀ i, y (.X i) = t i := by
  obtain ⟨E', _, mem, tmem⟩ : ∃ E' : PadicCoeffField p, FiniteDimensional ℚ_[p] E' ∧ (∀ a, x a ∈ E') ∧ ∀ i, t i ∈ E' := by
    obtain ⟨C, _, -, h⟩ := exists_field x
    have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := Set.range t) fun a _ => Algebra.IsIntegral.isIntegral a
    exact ⟨C ⊔ .adjoin _ (Set.range t), inferInstance, fun a => le_sup_left (a := C) (h a),
      fun i => le_sup_right (a := C) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩
  let := (x.toRingHom.codRestrict (OE E') fun a => show x a ∈ OE E' from ⟨mem a, norm_le_one x a⟩).toAlgebra
  obtain ⟨f, hf⟩ := ArtinSoluble.CA.exists_eval (R := A) (maximalIdeal (OE E')) (fun i => ⟨t i, tmem i, (ht i).le⟩) fun i => mem_maximalIdeal_integers_iff_norm_lt_one.2 (ht i)
  have e (a) : (f (.C a)).val = x a := congrArg Subtype.val (f.commutes a)
  exact ⟨⟨(OE E').val.toRingHom.comp f.toRingHom, fun o => by
    rw [MvPowerSeries.algebraMap_apply]; exact (e _).trans (x.commutes o)⟩, e, fun i => congrArg Subtype.val (hf i)⟩

theorem norm_X (y : Pts E (MvPowerSeries σ A)) (i : σ) : ‖y (.X i)‖ < 1 := norm_lt y (by simp [MvPowerSeries.isUnit_iff_constantCoeff])

theorem hasSum_disc (y : Pts E (MvPowerSeries σ A)) (g : MvPowerSeries σ A) :
    HasSum (fun d : σ →₀ ℕ => y (.C (MvPowerSeries.coeff d g)) * ∏ i, y (.X i) ^ d i) (y g) := by
  classical
  refine (tendsto_of_adic y (l := .atTop) (f := fun s : Finset (σ →₀ ℕ) => ∑ d ∈ s, MvPowerSeries.monomial d (MvPowerSeries.coeff d g))
    fun n => ?_).congr fun s => ?_
  · filter_upwards [Filter.eventually_ge_atTop (Finsupp.finite_of_degree_le (σ := σ) n).toFinset] with s hs
    refine LocalLiftingRing.A.mem_of_coeff fun d hd => ?_
    have : d ∈ s := hs (by simpa using hd.le)
    simp [MvPowerSeries.coeff_monomial, this]
  · simp only [map_sum, MvPowerSeries.monomial_eq', Finsupp.prod_pow, map_mul, map_prod, map_pow]

theorem disc_ext {y y' : Pts E (MvPowerSeries σ A)} (hC : ∀ a, y (.C a) = y' (.C a)) (hX : ∀ i, y (.X i) = y' (.X i)) : y = y' :=
  AlgHom.ext fun g => (hasSum_disc y g).unique (by simpa only [hC, hX] using hasSum_disc y' g)

theorem Formal.disc_reduced (X : Formal p) (g : MvPowerSeries σ X.A) (h : ∀ y : Pts X.E (MvPowerSeries σ X.A), y g = 0) :
    g = 0 := MvPowerSeries.ext fun d => X.reduced _ fun x => by
  by_contra ne
  have : IsDomain (MvPowerSeries σ (Qp p)) := NoZeroDivisors.to_isDomain _
  have := RingHom.ker_isPrime (MvPowerSeries.map (σ := σ) x.toRingHom)
  obtain ⟨y, -, hy⟩ := exists_pt X.E (RingHom.ker (MvPowerSeries.map (σ := σ) x.toRingHom)) (a := g)
    (fun h => p_ne (p := p) (by simpa only [map_natCast, map_zero] using congrArg MvPowerSeries.constantCoeff (RingHom.mem_ker.1 h)))
    fun h => ne (congrArg (MvPowerSeries.coeff d) (RingHom.mem_ker.1 h))
  exact hy (h y)

theorem Aux.exists_gens {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (h : f.Finite) :
    ∃ (n : ℕ) (b : Fin n → S), ∀ s, ∃ c : Fin n → R, ∑ i, f (c i) * b i = s := by
  algebraize [f]
  obtain ⟨n, b, h⟩ := Module.Finite.exists_fin (R := R) (M := S)
  exact ⟨n, b, fun s => (Submodule.mem_span_range_iff_exists_fun R).1 (h.ge (Submodule.mem_top (x := s)))⟩

theorem exists_fn_hasSum {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] (le : E ≤ E') (g : MvPowerSeries σ (OE E')) :
    ∃ c : Fn E (MvPowerSeries σ (OE E)), ∀ y : Pts E (MvPowerSeries σ (OE E)),
      HasSum (fun d : σ →₀ ℕ => (MvPowerSeries.coeff d g).val * ∏ i, y (.X i) ^ d i) (ev y c) := by
  obtain ⟨n, b, h⟩ := exists_gens (inc_finite le)
  choose c hc using fun d => h (MvPowerSeries.coeff d g)
  obtain ⟨G, hG⟩ : ∃ G : Fin n → MvPowerSeries σ (OE E), ∀ i d, MvPowerSeries.coeff d (G i) = c d i := ⟨fun i d => c d i, fun _ _ => rfl⟩
  refine ⟨∑ i, (b i).val ⊗ₜ G i, fun y => ?_⟩
  simp only [← hc, AddSubmonoidClass.coe_finset_sum, Finset.sum_mul, map_sum, ev_tmul]
  refine hasSum_sum fun i _ => ((hasSum_disc y (G i)).mul_left _).congr_fun fun d => ?_
  rw [hG, show y (.C (c d i)) = (c d i).val from y.commutes _, Subalgebra.coe_mul, inc_val]; ring

namespace Aux

variable (E A σ) in
theorem exists_taylor : ∃ θ : Fn E (MvPowerSeries σ A) →+* MvPowerSeries σ (Fn E A),
    ∀ c g d, MvPowerSeries.coeff d (θ (c ⊗ₜ g)) = c ⊗ₜ MvPowerSeries.coeff d g := by
  suffices ∀ (O K : Type) [CommRing O] [CommRing K] [Algebra O K] [Algebra O A], ∃ θ : K ⊗[O] MvPowerSeries σ A →+* MvPowerSeries σ (K ⊗[O] A),
    ∀ c g d, MvPowerSeries.coeff d (θ (c ⊗ₜ g)) = c ⊗ₜ MvPowerSeries.coeff d g from this _ _
  intro O K _ _ _ _
  exact ⟨(Algebra.TensorProduct.lift (Algebra.ofId K (MvPowerSeries σ (K ⊗[O] A)))
    (MvPowerSeries.mapAlgHom Algebra.TensorProduct.includeRight) fun _ _ => .all _ _).toRingHom,
    fun c g d => show MvPowerSeries.coeff d (algebraMap K (MvPowerSeries σ (K ⊗[O] A)) c *
      MvPowerSeries.map (Algebra.TensorProduct.includeRight : A →ₐ[O] K ⊗[O] A).toRingHom g) = _ by simp [MvPowerSeries.algebraMap_apply]⟩

theorem taylor_injective {X : Formal p} {θ : Fn X.E (MvPowerSeries σ X.A) →+* MvPowerSeries σ X.Fn}
    (hθ : ∀ c g d, MvPowerSeries.coeff d (θ (c ⊗ₜ g)) = c ⊗ₜ MvPowerSeries.coeff d g) (c)
    (h : ∀ (x : X.Pts) d, ev x (MvPowerSeries.coeff d (θ c)) = 0) : c = 0 := by
  obtain ⟨n, b, a, li, rfl⟩ := exists_repr c
  simp only [map_sum, hθ, ev_tmul] at h
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [show a i = 0 from MvPowerSeries.ext fun d => X.reduced _ fun x =>
    eq_zero_of_conjugates li _ (fun i => x (MvPowerSeries.coeff d (a i))) (fun γ => h (γ.comp x) d) i hi, TensorProduct.tmul_zero]

theorem series_domain {T : Type} [CommRing T] (h : IsDomain T) : IsDomain (MvPowerSeries σ T) := NoZeroDivisors.to_isDomain _

end Aux

theorem Formal.Irred.isDomain_disc {X : Formal p} (h : X.Irred) : IsDomain (Fn X.E (MvPowerSeries σ X.A)) := by
  obtain ⟨θ, hθ⟩ := exists_taylor X.E X.A σ
  have := series_domain (σ := σ) (T := X.Fn) h
  exact ((injective_iff_map_eq_zero θ).2 fun c z => taylor_injective hθ c fun x d => by rw [z]; exact map_zero (ev x)).isDomain θ

abbrev Formal.disc (X : Formal p) (σ : Type) [Fintype σ] : Formal p :=
  { E := X.E, A := MvPowerSeries σ X.A, reduced := X.disc_reduced }

theorem Formal.Irred.disc {X : Formal p} (h : X.Irred) : (X.disc σ).Irred := h.isDomain_disc

theorem Aux.map_mem {R : Type} [CommRing R] [IsLocalRing R] (f : R →+* A) {r : R} (h : r ∈ maximalIdeal R) : f r ∈ maximalIdeal A := by
  have := Fintype.ofFinite (ResidueField A)
  rw [← residue_eq_zero_iff]
  by_contra ne
  refine (((isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem _ h (Fintype.card (ResidueField A) - 1)
    (Nat.sub_pos_of_lt Fintype.one_lt_card))).map f).map (residue A)).ne_zero ?_
  simp only [map_sub, map_one, map_pow, FiniteField.pow_card_sub_one_eq_one _ ne, sub_self]

theorem finite_of_primes (φ : MvPowerSeries σ (OE E) →ₐ[OE E] A)
    (h : ∀ P : Ideal A, P.IsPrime → (p : A) ∈ P → (∀ i, φ (.X i) ∈ P) → P = maximalIdeal A) : φ.Finite := 
  letI := φ.toRingHom.toAlgebra
  finite_of_complete (maximalIdeal (MvPowerSeries σ (OE E))) (Ideal.map_le_iff_le_comap.2 fun _ => Aux.map_mem φ.toRingHom)
    fun P hP le => h P hP (by simpa only [map_natCast] using le p (p_mem E))
      fun i => le _ (by simp [MvPowerSeries.isUnit_iff_constantCoeff])

theorem Aux.dim_disc : ringKrullDim (MvPowerSeries σ (OE E)) = (Fintype.card σ + 1 : ℕ) := by
  rw [ArtinSoluble.CA.ringKrullDim_mvPowerSeries, IsPrincipalIdealRing.ringKrullDim_eq_one (OE E) fun h =>
    p_ne (p := p) (congrArg Subtype.val (Ideal.mem_bot.1 ((isField_iff_maximalIdeal_eq.1 h).le (p_mem E)))), add_comm]
  rfl

theorem Aux.injective_iff_dim {B : Type} [CommRing B] (φ : MvPowerSeries σ (OE E) →+* B) (fin : φ.Finite) :
    Function.Injective φ ↔ ringKrullDim B = (Fintype.card σ + 1 : ℕ) := by
  refine ⟨fun h => (ArtinSoluble.CA.ringKrullDim_eq_of_isIntegral φ fin.to_isIntegral h).trans dim_disc, fun h => ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun g z => by_contra fun ne => ?_
  have h₁ := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (RingHom.ker φ)) Ideal.Quotient.mk_surjective
    (mem_nonZeroDivisors_of_ne_zero ne) (Ideal.Quotient.eq_zero_iff_mem.2 z)
  rw [← ArtinSoluble.CA.ringKrullDim_eq_of_isIntegral φ.kerLift (RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk _) fin).to_isIntegral
    φ.kerLift_injective, h, dim_disc] at h₁
  norm_cast at h₁
  omega

theorem Aux.exists_params [IsDomain A] {a : A} (ne : a ≠ 0) (mem : a ∈ maximalIdeal A) : ∃ (n : ℕ) (x : Fin n → A),
    ringKrullDim A = (n + 1 : ℕ) ∧ (∀ i, x i ∈ maximalIdeal A) ∧ ∀ P : Ideal A, P.IsPrime → a ∈ P → (∀ i, x i ∈ P) → P = maximalIdeal A := by
  have : Nontrivial (A ⧸ Ideal.span {a}) := Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_ne_top mem)
  have surj := Ideal.Quotient.mk_surjective (I := Ideal.span {a})
  have := ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial _ surj
  obtain ⟨s, min, card⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal (A ⧸ Ideal.span {a}))
  choose x hx using fun i => surj (s.equivFin.symm i)
  refine ⟨_, x, ?_, fun i u => min.1.2 (Ideal.subset_span (s.equivFin.symm i).2) (hx i ▸ u.map _), fun P hP ha h => ?_⟩
  · rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ne) mem,
      ← maximalIdeal_height_eq_ringKrullDim, ← card]
    rfl
  have le := (Ideal.span_singleton_le_iff_mem P).2 ha
  have prime := Ideal.map_isPrime_of_surjective surj (I := P) (Ideal.mk_ker.le.trans le)
  have := min.2 ⟨prime, Ideal.span_le.2 fun b hb => by
    simpa only [hx, Equiv.symm_apply_apply, SetLike.mem_coe] using
      Ideal.mem_map_of_mem (Ideal.Quotient.mk (.span {a})) (h (s.equivFin ⟨b, hb⟩))⟩ (le_maximalIdeal prime.ne_top)
  exact (le_maximalIdeal hP.ne_top).antisymm fun b hb =>
    (Ideal.mem_quotient_iff_mem le).1 (this fun u => hb ((IsLocalHom.of_surjective _ surj).1 _ u))

variable (E) in
theorem exists_noether [IsDomain A] (hp : (p : A) ≠ 0) : ∃ (n : ℕ) (φ : MvPowerSeries (Fin n) (OE E) →ₐ[OE E] A),
    φ.Finite ∧ Function.Injective φ ∧ ringKrullDim A = (n + 1 : ℕ) := by
  obtain ⟨n, x, dim, mem, h⟩ := exists_params hp (p_mem E)
  obtain ⟨φ, hφ⟩ := ArtinSoluble.CA.exists_eval (R := OE E) _ x mem
  have fin := finite_of_primes φ (by simpa only [hφ] using h)
  exact ⟨n, φ, fin, (injective_iff_dim φ.toRingHom fin).2 (by rwa [Fintype.card_fin]), dim⟩

end ArtinAllFields.SL.RigidGenericFibre
