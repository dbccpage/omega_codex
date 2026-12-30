import Gln.AnabelianGeometry.CoveringTowers.Algebra.Burnside

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exponent

open Matrix

variable {H K R ι κ : Type} [Group H] [Field K] [CommRing R] [Fintype κ] [DecidableEq κ] {n : ℕ}

theorem exists_trace_eq_mul (r r' : H →* Matrix (Fin n) (Fin n) K) (C : Subgroup H) [C.Normal]
    (hspan : Submodule.span K (Set.range (r'.comp C.subtype)) = ⊤)
    (h : ∀ c ∈ C, (r c).trace = (r' c).trace) :
    ∃ ψ : H →* K, (∀ c ∈ C, ψ c = 1) ∧ ∀ e, (r e).trace = ψ e * (r' e).trace := by
  obtain ⟨u, hu⟩ := Burnside.exists_conj_of_trace_eq (r.comp C.subtype) (r'.comp C.subtype)
    (Burnside.span_eq_top_of_trace_eq _ _ hspan fun c => h c c.2) fun c => (h c c.2).symm
  obtain ⟨ψ, hC, hψ⟩ := Burnside.exists_twist C r'
    ((MulDistribMulAction.toMonoidHom _ (ConjAct.toConjAct u)).comp r)
    (by rw [Set.image_eq_range]; exact hspan) fun c hc => (hu ⟨c, hc⟩).symm
  exact ⟨ψ, hC, fun e =>
    (trace_units_conj u _).symm.trans ((congrArg trace (hψ e)).trans (trace_smul _ _))⟩

theorem adjugate_mulVec_dotProduct {x : κ → Matrix (Fin n) (Fin n) K}
    (hx : Submodule.span K (Set.range x) = ⊤) (y z : Matrix (Fin n) (Fin n) K) :
    ((of fun i j => (x i * x j).trace).adjugate *ᵥ fun i => (x i * z).trace) ⬝ᵥ
      (fun i => (y * x i).trace) = Burnside.discriminant x * (y * z).trace := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hx ▸ Submodule.mem_top (x := z))
  have : (fun i => (x i * ∑ j, t j • x j).trace) = (of fun i j => (x i * x j).trace) *ᵥ t := by
    ext i
    simp [mulVec, dotProduct, Finset.mul_sum, mul_comm]
  rw [this, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_dotProduct]
  simp [Burnside.discriminant, dotProduct, Finset.mul_sum]

theorem dvd_of_forall_pow_dvd_mul_pow [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    {a b d : R} (hd : d ≠ 0) (h : ∀ j : ℕ, b ^ j ∣ d * a ^ j) : b ∣ a := by
  obtain rfl | hb := eq_or_ne b 0
  · simpa [hd] using h 1
  let f := algebraMap R (FractionRing R)
  have hb' : f b ≠ 0 := by simpa [f] using hb
  have : IsAlmostIntegral R (f a / f b) := ⟨d, mem_nonZeroDivisors_of_ne_zero hd, fun j => by
    obtain ⟨c, hc⟩ := h j
    refine ⟨c, ?_⟩
    rw [Algebra.smul_def, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ hb'), mul_comm]
    simpa using congrArg f hc.symm⟩
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 this.isIntegral
  exact ⟨c, IsFractionRing.injective R (FractionRing R) (by rw [map_mul, hc, mul_div_cancel₀ _ hb'])⟩

def IsTraceAt (φ : ι → R →+* K) (n : ℕ) (a : H → R) : Prop :=
  ∀ i, ∃ r : H →* Matrix (Fin n) (Fin n) K, ∀ e, φ i (a e) = (r e).trace

theorem span_eq_top_of_map_det_ne_zero (hκ : Fintype.card κ = n ^ 2) {f : R →+* K} {b : H → R}
    {r : H →* Matrix (Fin n) (Fin n) K} (hr : ∀ e, f (b e) = (r e).trace) {c : κ → H}
    (h : f (of fun i j => b (c i * c j)).det ≠ 0) :
    Submodule.span K (Set.range fun i => r (c i)) = ⊤ := by
  rw [← Burnside.isUnit_discriminant_iff (by simpa using hκ), isUnit_iff_ne_zero,
    Burnside.discriminant]
  rw [f.map_det] at h
  convert h
  ext i j
  simp [hr]

variable [NeZero n] {φ : ι → R →+* K} {a b : H → R} {c : κ → H}

theorem IsTraceAt.exists_ne_zero (hb : IsTraceAt φ n b) (hφ : ∀ x, (∀ i, φ i x = 0) → x = 0)
    (hκ : Fintype.card κ = n ^ 2) (hD : (of fun i j => b (c i * c j)).det ≠ 0) (e : H) :
    ∃ i, b (e * c i) ≠ 0 := by
  obtain ⟨i, hi⟩ := not_forall.1 (mt (hφ _) hD)
  obtain ⟨r, hr⟩ := hb i
  by_contra! h
  refine ((Group.isUnit e).map r).ne_zero
    (Burnside.eq_of_trace_mul_eq (span_eq_top_of_map_det_ne_zero hκ hr hi) fun j => ?_)
  rw [← map_mul, ← hr, h]
  simp

theorem IsTraceAt.dvd [CharZero K] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (ha : IsTraceAt φ n a) (hb : IsTraceAt φ n b) (hφ : ∀ x, (∀ i, φ i x = 0) → x = 0)
    {C : Subgroup H} [C.Normal] (hC : ∀ x ∈ C, a x = b x) (hκ : Fintype.card κ = n ^ 2)
    (hc : ∀ i, c i ∈ C) (hD : (of fun i j => b (c i * c j)).det ≠ 0) (e : H) : b e ∣ a e := by
  have : CharZero R := (φ (not_forall.1 (mt (hφ _) hD)).choose).charZero
  refine dvd_of_forall_pow_dvd_mul_pow (mul_ne_zero hD (NeZero.ne (n : R))) fun j =>
    ⟨((of fun i j => b (c i * c j)).adjugate *ᵥ fun i => b (c i * (e ^ j)⁻¹)) ⬝ᵥ
      fun i => a (e ^ j * c i), mul_left_cancel₀ hD (sub_eq_zero.1 (hφ _ fun i => ?_))⟩
  rw [← mul_sub, map_mul, mul_eq_zero, or_iff_not_imp_left, map_sub, sub_eq_zero]
  intro hi
  obtain ⟨r, hr⟩ := ha i
  obtain ⟨r', hr'⟩ := hb i
  have hs := span_eq_top_of_map_det_ne_zero hκ hr' hi
  obtain ⟨ψ, hψC, hψ⟩ := exists_trace_eq_mul r r' C
    (top_unique (hs ▸ Submodule.span_mono (Set.range_subset_iff.2 fun l => ⟨⟨c l, hc l⟩, rfl⟩)))
    fun x hx => by rw [← hr, ← hr', hC x hx]
  have hψc (l : κ) : ψ (c l) = 1 := hψC _ (hc l)
  have hG : (φ i).mapMatrix (of fun i j => b (c i * c j)) =
      of fun i j => (r' (c i) * r' (c j)).trace := by
    ext
    simp [hr']
  have key := adjugate_mulVec_dotProduct hs (ψ e ^ j • r' (e ^ j)) (r' (e ^ j)⁻¹)
  rw [smul_mul_assoc, ← map_mul, mul_inv_cancel, Burnside.discriminant, ← hG, ← RingHom.map_det,
    ← RingHom.map_adjugate] at key
  simp only [hψ] at hr
  simp only [dotProduct, mulVec, map_mul, map_sum, map_pow, hr, hr', hψc, mul_one, map_one,
    RingHom.mapMatrix_apply, map_apply, smul_mul_assoc, trace_smul, smul_eq_mul, trace_one,
    Fintype.card_fin, map_natCast] at key ⊢
  rw [key]
  ring

end MainClauses.AnabelianReciprocity.Tower.Exponent
