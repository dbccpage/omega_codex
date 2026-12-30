import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.VerticalConstants.Derivations
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.VerticalConstants.FlatAlgebras
namespace ArtinAllFields.EF.VerticalConstants
open IsLocalRing ArtinSoluble.CA Function Smo
variable {O Λ A U : Type} [CommRing O] [CommRing Λ] [CommRing A] [CommRing U] [Algebra O Λ] [Algebra Λ A]

theorem exists_fn [IsNoetherianRing U] (𝔮 : Ideal U) [𝔮.IsPrime] {c} (e : Fin c → 𝔮) (i)
    (h : ∀ a : Fin c → Localization.AtPrime 𝔮, ∑ k, a k * algebraMap U _ (e k) ∈ maximalIdeal (Localization.AtPrime 𝔮) ^ 2 → ∀ k, a k ∈ maximalIdeal _) :
    ∃ l, Fn (Ideal.Quotient.mk 𝔮) 𝔮 l ∧ l (e i) ≠ 0 ∧ ∀ k ≠ i, l (e k) = 0 := by
  let R := Localization.AtPrime 𝔮
  let j : 𝔮 →ₗ[U] maximalIdeal R := ((Algebra.linearMap U R).restrict (p := 𝔮) (q := (maximalIdeal R).restrictScalars U)
    fun x => (IsLocalization.AtPrime.to_map_mem_maximal_iff R 𝔮 x).2)
  have li : LinearIndependent (ResidueField R) fun k => ((maximalIdeal R).toCotangent (j (e k)) : CotangentSpace R) := by
    refine Fintype.linearIndependent_iff.2 (residue_surjective.comp_left.forall.2 fun a z k => (residue_eq_zero_iff _).2 (h a ?_ k))
    have := ((maximalIdeal R).toCotangent_eq_zero (∑ k, a k • j (e k))).1 (by rw [map_sum]; exact z)
    rwa [Submodule.coe_sum] at this
  obtain ⟨ν, a, b⟩ : ∃ ν : 𝔮 →ₗ[U] 𝔮.ResidueField, ν (e i) ≠ 0 ∧ ∀ k ≠ i, ν (e k) = 0 := by
    obtain ⟨g, a, b⟩ := Submodule.exists_le_ker_of_notMem (li.notMem_span i)
    exact ⟨(g.restrictScalars R ∘ₗ (maximalIdeal R).toCotangent).restrictScalars U ∘ₗ j, a, fun k ne => b (Submodule.subset_span ⟨k, ne, rfl⟩)⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := U) (M := 𝔮)
  obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (U ⧸ 𝔮)) s ν
  have le : ⊤ ≤ (LinearMap.range (IsScalarTower.toAlgHom U (U ⧸ 𝔮) 𝔮.ResidueField).toLinearMap).comap (u.1 • ν) := hs ▸ Submodule.span_le.2 hu
  have ex (x) (m : x ∈ 𝔮) : ∃ y : U ⧸ 𝔮, algebraMap _ _ y = u.1 • ν ⟨x, m⟩ := le (x := ⟨x, m⟩) trivial
  choose! l hl using ex
  have inj := IsFractionRing.injective (U ⧸ 𝔮) 𝔮.ResidueField
  refine ⟨l, ⟨fun x m y k => inj ?_, fun x y k => inj ?_, fun _ => Ideal.Quotient.eq_zero_iff_mem.2⟩, fun z => ?_, fun k ne => inj ?_⟩
  · rw [map_add, hl x m, hl y k, hl _ (add_mem m k), ← smul_add, ← map_add]; rfl
  · rw [map_mul, hl y k, hl _ (𝔮.mul_mem_left x k), mul_smul_comm]
    exact congrArg _ ((ν.map_smul x ⟨y, k⟩).trans (Algebra.smul_def ..))
  · simpa [z, a] using (hl _ (e i).2).symm
  · simp [hl _ (e k).2, b k ne]

variable (p : ℕ) [Fact p.Prime] [IsScal p O] [IsCNL Λ]
include p

theorem jacobian [IsRegularLocalRing Λ] (so : Surjective (algebraMap O Λ)) {n} (π : PS n Λ →+* U) (s : Surjective π) (𝔭 : Ideal U) [pr : 𝔭.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime 𝔭)] (p0 : (p : U) ∉ 𝔭) : Jacobian (π.comp MvPowerSeries.C) 𝔭 := by
  obtain ⟨𝔮, q, hq⟩ : ∃ 𝔮 : Ideal _, 𝔮.IsPrime ∧ 𝔮 = 𝔭.comap π := ⟨_, pr.comap π, rfl⟩
  have := RegularLocalRings.isRegularRing (PS n Λ)
  have := IsRegularLocalRing.of_ringEquiv (loc_equiv π s hq le_rfl fun x m => sat_iff.2 ⟨1, q.one_notMem, by rwa [one_mul]⟩).some.symm
  obtain ⟨c, x, ind, sp⟩ := RegularLocalRings.exists_indep ((RingHom.ker π).map (algebraMap _ (Localization.AtPrime 𝔮)))
  have ex (i) : ∃ e u, π e = 0 ∧ IsUnit u ∧ algebraMap _ _ e = u * x i :=
    let ⟨⟨e, u⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff 𝔮.primeCompl _).1 (sp.ge (Ideal.subset_span ⟨i, rfl⟩))
    ⟨e, _, e.2, IsLocalization.map_units _ u, h.symm.trans (mul_comm ..)⟩
  choose e u z hu he using ex
  have m (i) : e i ∈ 𝔮 := by simp [hq, z]
  have res : Res O (PS n Λ) := fun r => (so r.constantCoeff).imp fun a e u => (u.map MvPowerSeries.constantCoeff).ne_zero (sub_eq_zero.2 e.symm)
  have := res.loc
  have cnl := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.mk_surjective (I := 𝔮))
  have : IsCNL (PS n Λ ⧸ RingHom.ker (Ideal.Quotient.mk 𝔮)) := by rwa [Ideal.mk_ker]
  have : CharZero (PS n Λ ⧸ 𝔮) := charZero_of_injective_algebraMap (R := O) ((RingHom.injective_iff_ker_eq_bot _).2 <| by_contra fun h => p0 (by
    simpa using hq.le (Ideal.Quotient.eq_zero_iff_mem.1 ((eq_maximalIdeal ((RingHom.ker_isPrime _).isMaximal h)).ge (IsScal.p_mem (O := O))))))
  have ex (i) : ∃ E : Derivation Λ (PS n Λ) (PS n Λ), Ideal.Quotient.mk 𝔮 (E (e i)) ≠ 0 ∧ ∀ k ≠ i, Ideal.Quotient.mk 𝔮 (E (e k)) = 0 := by
    obtain ⟨l, hl, a, b⟩ := exists_fn 𝔮 (fun k => ⟨e k, m k⟩) i fun a sq k =>
      (Ideal.mul_unit_mem_iff_mem _ (hu k)).1 (ind.indep (fun k => a k * u k) (by simpa only [he, mul_assoc] using sq) k)
    obtain ⟨v, hv, d, hd, c, r⟩ := res.normal p (Ideal.Quotient.mk 𝔮) (l := l) (by rwa [Ideal.mk_ker])
    obtain ⟨E, hE⟩ := hd.lift (X_mem Ideal.Quotient.mk_surjective) (so.forall.2 (by simpa only [MvPowerSeries.algebraMap_apply] using c)) Ideal.Quotient.mk_surjective
    replace hE (k) := (hE (e k)).trans (r _ (Ideal.Quotient.eq_zero_iff_mem.2 (m k)))
    exact ⟨E, by rw [hE]; exact mul_ne_zero hv a, fun k ne => (hE k).trans (mul_eq_zero_of_right _ (b k ne))⟩
  choose E a b using ex
  refine ⟨n, c, π, e, E, s, rfl, z, fun r k => ?_, ?_⟩
  · rw [← hq]
    refine sat_iff.2 ((IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔮.primeCompl (Localization.AtPrime 𝔮) _ _).1
      (span_range_le.2 (fun i => ?_) (sp.le (Ideal.mem_map_of_mem _ k))))
    rw [← Ideal.unit_mul_mem_iff_mem _ (hu i), ← he]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [← Ideal.mem_comap, ← hq, ← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det, Matrix.det_of_upperTriangular]
    exacts [Finset.prod_ne_zero_iff.2 fun i _ => a i, fun i k l => b i k (ne_of_lt l)]

theorem Res.vertical [IsCNL U] [Algebra O U] (h : Res O U) {f : Λ →+* U} {𝔭 : Ideal U} [𝔭.IsPrime] (jac : Jacobian f 𝔭) {Ω : Type} [Field Ω] [Algebra O Ω]
    [CharZero Ω] (φ : U →ₐ[O] Ω) (k : RingHom.ker φ ≤ 𝔭) (alg : ∀ x, IsAlgebraic O (φ (f x))) {a b}
    (H : ∀ d, Der (.id U) d → (∀ x, d (f x) = 0) → φ (b * d a - a * d b) = 0) : IsAlgebraic O (φ a / φ b) := by
  obtain ⟨C, _, _, g, ι, sg, inj, rfl⟩ : ∃ (C : Type) (_ : CommRing C) (_ : Algebra O C) (g : U →ₐ[O] C) (ι : C →ₐ[O] Ω), Surjective g ∧ Injective ι ∧ φ = ι.comp g :=
    ⟨φ.range, _, _, φ.rangeRestrict, φ.range.val, φ.rangeRestrict_surjective, Subtype.val_injective, rfl⟩
  have := inj.isDomain ι
  have := ι.toRingHom.charZero
  have := isCNL_of_surjective_of_nontrivial g.toRingHom sg
  suffices IsAlgebraic O (algebraMap C (FractionRing C) (g a) / algebraMap C _ (g b)) by simpa using this.algHom (IsFractionRing.liftAlgHom inj)
  refine (h.map g sg).algebraic p _ fun d hd c => ?_
  obtain ⟨n, π, E, u, s, hc, hu, mem, sq⟩ := split jac
  simp only [RingHom.mem_ker] at mem
  obtain ⟨F, hF : ∀ x, g (π (F x)) = d (g (π x))⟩ := (hd.comp (ψ := g.toRingHom.comp π) (g.toRingHom.comp π) fun _ => rfl).lift (X_mem (sg.comp s))
    (fun x => der_algebraic hd c (inj_scal p) (by simpa [hc] using (isAlgebraic_algHom_iff ι inj).1 (alg x))) (sg.comp s)
  have hD : Der π fun x => π (u * F x - F (E x)) := ⟨fun x y => by simp; ring, fun x y => by simp [mem]; ring⟩
  obtain ⟨D, hD, e⟩ := hD.desc (φ := .id U) π s (fun _ => rfl) fun x z => by
    have : π (F (E x - u * x)) = 0 := Submodule.mul_induction_on (sq x z) (by simp +contextual) (by simp +contextual)
    simp only [map_sub, map_mul, Derivation.leibniz, smul_eq_mul, map_add, z] at this ⊢
    linear_combination -this
  have gD : ∀ x, g (D x) = g (π u) * d (g x) := s.forall.2 fun x => by simp [e, hF, mem, der_zero hd]
  have := (map_eq_zero_iff ι inj).1 (H D hD fun x => by simp [← hc, e, MvPowerSeries.c_eq_algebraMap])
  change g _ = 0 at this
  simp only [map_sub, map_mul, gD] at this
  apply mul_left_cancel₀ (a := g (π u)) fun z => hu (k (by simp [z]))
  linear_combination this

open Polynomial in
theorem res_surj [IsDomain U] [CharZero U] [IsLocalRing U] [Algebra O U] [IsLocalHom (algebraMap O U)] [alg : Algebra.IsAlgebraic O U] :
    Surjective ((residue U).comp (algebraMap O U)) := residue_surjective.forall.2 fun v => by
  have := (faithfulSMul_iff_algebraMap_injective O U).2 (inj_scal p)
  obtain ⟨F, prim, z⟩ : ∃ F : O[X], F.IsPrimitive ∧ aeval v F = 0 :=
    let ⟨F, ne, z⟩ := alg.1 v; let _ : NormalizedGCDMonoid O := Classical.arbitrary _; ⟨_, F.isPrimitive_primPart, aeval_primPart_eq_zero ne z⟩
  obtain ⟨ϖ, i⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨⟨a⟩, e⟩ := (IsAlgClosed.splits (F.map (residue O))).mem_range_of_isRoot (i := ResidueField.map (algebraMap O U)) (x := residue U v)
    (fun e => i.1 (prim _ ((C_dvd_iff_dvd_coeff ..).2 fun k => by
      rw [← Ideal.mem_span_singleton, ← i.maximalIdeal_eq, ← residue_eq_zero_iff, ← coeff_map, e, coeff_zero])))
    (by rw [IsRoot, map_map, ResidueField.map_comp_residue, eval_map, ← hom_eval₂, ← aeval_def, z, map_zero])
  exact ⟨a, e⟩

variable [IsDomain Λ] [CharZero Λ] (h : Res O Λ) [Module.Flat Λ A] [q : ((maximalIdeal Λ).map (algebraMap Λ A)).IsPrime]
include h

variable (A) in
theorem Res.generic {z : Λ} (z0 : z ≠ 0) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra O Ω) (ψ : Λ →ₐ[O] Ω) (φ : A →+* Ω), CharZero Ω ∧ ψ z ≠ 0 ∧
    (∀ x, IsAlgebraic O (ψ x)) ∧ (∀ x, φ (algebraMap Λ A x) = ψ x) ∧ ∀ (ι : Type) [Fintype ι] (x : ι → A) (c : ι → Ω),
      Ind (⊥ : Submodule Λ A) x → (∀ i, IsAlgebraic O (c i)) → ∑ i, c i * φ (x i) = 0 → ∀ i, c i = 0 := by
  obtain ⟨K, _, _, ψ, _, _, alg, ne⟩ := h.exists_point p z0
  obtain ⟨V, j, loc, hj⟩ : ∃ (V : ValuationSubring K) (j : Λ →+* V), IsLocalHom j ∧ ∀ x, algebraMap V K (j x) = ψ x :=
    let ⟨V, _, l⟩ := exists_factor_valuationRing ψ.toRingHom; ⟨V, _, l, fun _ => rfl⟩
  have := h.loc
  algebraize [j, j.comp (algebraMap O Λ)]
  have : IsLocalHom (algebraMap Λ V) := loc
  have : IsLocalHom (algebraMap O V) := RingHom.isLocalHom_comp j _
  have : Algebra.IsAlgebraic O V := .of_injective ⟨algebraMap V K, fun a => (hj _).trans (ψ.commutes a)⟩ Subtype.val_injective
  obtain ⟨Ω, _, α, φ, e, H⟩ := exists_generic (Λ := Λ) (A := A) V K (.of_comp (g := algebraMap O Λ) (res_surj (O := O) p))
  algebraize [α, α.comp (algebraMap O K)]
  have : IsScalarTower O K Ω := .of_algebraMap_eq' rfl
  refine ⟨Ω, _, _, (IsScalarTower.toAlgHom O K Ω).comp ψ, φ, (RingHom.charZero_iff α.injective).1 ‹_›, by simpa, fun x => (alg.1 (ψ x)).algHom _,
    fun x => (e x).trans (congrArg α (hj x)), fun ι _ x c ind al z i => ?_⟩
  have ex (i) : ∃ k, α k = c i := let ⟨F, ne, z⟩ := (al i).extendScalars (inj_scal (B := K) p)
    (IsAlgClosed.splits F).mem_range_of_isRoot ne ((Polynomial.eval_map ..).trans z)
  choose k hk using ex
  rw [← hk, H ι x k ind (by simpa only [hk]), map_zero]

variable [IsNoetherianRing A] [IsLocalRing A]
variable (A) in
theorem Res.isDomain : IsDomain A := @NoZeroDivisors.to_isDomain A _ _ <| .mk fun {a b} z => by
  obtain ⟨ι, _, x, α, β, ind, rfl, rfl⟩ := exists_pair q.ne_top a b
  suffices (∀ i, α i = 0) ∨ ∀ i, β i = 0 from this.imp (by simp +contextual) (by simp +contextual)
  by_contra! c
  obtain ⟨⟨i, hi⟩, j, hj⟩ := c
  obtain ⟨Ω, _, _, ψ, φ, -, ne, al, e, H⟩ := h.generic A p (mul_ne_zero hi hj)
  replace z := congrArg φ z
  simp only [map_mul, map_sum, Algebra.smul_def, e, map_zero, Ne, mul_eq_zero] at z ne
  exact ne (z.imp (H ι x _ ind (fun _ => al _) · i) (H ι x _ ind (fun _ => al _) · j))

theorem Res.exists_rel {a b : A} (b0 : b ≠ 0) (K : ∀ (Ω : Type) [Field Ω] [Algebra O Ω] [CharZero Ω] (ψ : Λ →ₐ[O] Ω) (φ : A →+* Ω),
    (∀ x, IsAlgebraic O (ψ x)) → (∀ x, φ (algebraMap Λ A x) = ψ x) → IsAlgebraic O (φ a / φ b)) : ∃ a' b' : Λ, b' ≠ 0 ∧ b' • a = a' • b := by
  obtain ⟨ι, _, x, α, β, ind, rfl, rfl⟩ := exists_pair q.ne_top a b
  obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by contrapose! b0; simp [b0]
  suffices ∀ i, β j * α i = α j * β i from ⟨α j, β j, hj, by simp only [Finset.smul_sum, smul_smul, this]⟩
  refine fun i => by_contra fun hi => ?_
  obtain ⟨Ω, _, _, ψ, φ, _, ne, al, e, H⟩ := h.generic A p (mul_ne_zero (sub_ne_zero.2 hi) hj)
  specialize K Ω ψ φ al e
  simp only [map_mul, map_sum, map_sub, Algebra.smul_def, e, mul_ne_zero_iff] at K ne
  obtain ⟨c, hc, r⟩ : ∃ c, IsAlgebraic O c ∧ c * ∑ i, ψ (β i) * φ (x i) = ∑ i, ψ (α i) * φ (x i) :=
    ⟨_, K, div_mul_cancel₀ _ fun z => ne.2 (H ι x _ ind (fun _ => al _) z j)⟩
  have z := H ι x (fun i => ψ (α i) - c * ψ (β i)) ind (fun i => (al _).sub (hc.mul (al _))) (by simp [sub_mul, mul_assoc, ← Finset.mul_sum, r])
  exact ne.1 (by linear_combination ψ (β j) * z i - ψ (β i) * z j)

end ArtinAllFields.EF.VerticalConstants
