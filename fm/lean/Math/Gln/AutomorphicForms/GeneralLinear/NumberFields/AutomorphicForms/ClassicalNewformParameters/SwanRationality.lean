import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SwanLowerNumbering

open NumberField MeasureTheory Set Matrix Topology Filter
open QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Weil.Numbers QuaternionForms.Local.Fields
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace SwanExponentTraces

theorem sum_trace {H : Type} [Group H] [Fintype H] {d : ℕ} (ρ : H →* Matrix (Fin d) (Fin d) ℂ) {W : Submodule ℂ (Fin d → ℂ)} (hW : ∀ v, v ∈ W ↔ ∀ τ, ρ τ *ᵥ v = v)
    (A : Matrix (Fin d) (Fin d) ℂ) (h : ∀ w ∈ W, A.toLin' w ∈ W) : ∑ τ, (A * ρ τ).trace = Nat.card H * LinearMap.trace ℂ W (A.toLin'.restrict h) := by
  have m : ∀ x, (A * ∑ τ, ρ τ).toLin' x ∈ W := fun x => by
    rw [toLin'_mul_apply]
    refine h _ ((hW _).2 fun σ => ?_)
    rw [toLin'_apply, mulVec_mulVec, Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun x => by simp
  rw [← trace_sum, ← Finset.mul_sum, ← trace_toLin'_eq, ← LinearMap.trace_restrict_eq_of_forall_mem W _ m, ← smul_eq_mul (Nat.card H : ℂ), ← map_smul]
  congr 1
  refine LinearMap.ext fun v => Subtype.ext ?_
  change (A * ∑ τ, ρ τ).toLin' v = (Nat.card H : ℂ) • A.toLin' v
  rw [toLin'_mul_apply, ← map_smul, toLin'_apply (∑ τ, ρ τ), sum_mulVec]
  simp [(hW _).1 v.2, Nat.cast_smul_eq_nsmul]

theorem sum_trace_one {H : Type} [Group H] [Fintype H] {d : ℕ} (ρ : H →* Matrix (Fin d) (Fin d) ℂ) {W : Submodule ℂ (Fin d → ℂ)} (hW : ∀ v, v ∈ W ↔ ∀ τ, ρ τ *ᵥ v = v) :
    ∑ τ, ((d : ℂ) - (ρ τ).trace).re = Nat.card H * (d - Module.finrank ℂ W : ℝ) := by
  have := sum_trace ρ hW 1 (by simp)
  rw [show (toLin' (1 : Matrix (Fin d) (Fin d) ℂ)).restrict _ = LinearMap.id from LinearMap.ext fun v => Subtype.ext (by simp [LinearMap.restrict_apply]), LinearMap.trace_id] at this
  rw [← Complex.re_sum, Finset.sum_sub_distrib]
  simp only [one_mul] at this
  simp [this, mul_sub]

theorem exponents (S : Finset Nat.Primes) (a : Nat.Primes → ℚ) (N : ℕ) (h : ∏ p ∈ S, ((p : ℕ) : ℝ) ^ (a p : ℝ) = N) (p : Nat.Primes) (m : p ∈ S) : a p = N.factorization p := by
  obtain ⟨M, M0, hM⟩ : ∃ M : ℕ, M ≠ 0 ∧ ∀ q ∈ S, ∃ z : ℤ, a q * M = z := ⟨∏ q ∈ S, (a q).den, Finset.prod_ne_zero_iff.2 fun q _ => (a q).den_nz, fun q hq => by
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun q => (a q).den) hq
    exact ⟨(a q).num * c, by rw [e]; push_cast; rw [← mul_assoc, _root_.Rat.mul_den_eq_num]⟩⟩
  choose! z hz using hM
  have e : ∏ q ∈ S, ((q : ℕ) : ℚ) ^ z q = (N : ℚ) ^ M := by
    refine _root_.Rat.cast_injective (α := ℝ) ?_
    push_cast
    rw [← h, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_intCast]
    congr 1
    exact_mod_cast (hz q hq).symm
  have := Fact.mk p.2
  have ne : ∀ q : Nat.Primes, ((q : ℕ) : ℚ) ≠ 0 := fun q => Nat.cast_ne_zero.2 q.2.ne_zero
  have v := congrArg (padicNorm p) e
  have N0 : N ≠ 0 := by
    rintro rfl
    exact Finset.prod_ne_zero_iff.2 (fun q _ => zpow_ne_zero _ (ne q)) (e.trans (by simp [M0]))
  let f := IsAbsoluteValue.toAbsoluteValue (padicNorm p)
  change f _ = f _ at v
  rw [map_prod, map_pow, Finset.prod_eq_single_of_mem p m fun q _ n => by
    have := Fact.mk q.2
    rw [map_zpow₀, show f _ = 1 from padicNorm.padicNorm_of_prime_of_ne fun k => n (Subtype.ext k.symm), _root_.one_zpow], map_zpow₀,
    show f _ = _ from padicNorm.padicNorm_p p.2.one_lt, show f _ = _ from padicNorm.eq_zpow_of_nonzero (Nat.cast_ne_zero.2 N0), padicValRat.of_nat, ← Nat.factorization_def _ p.2,
    ← zpow_natCast, ← _root_.zpow_mul, _root_.inv_zpow', zpow_right_inj₀ (by exact_mod_cast p.2.pos) (by exact_mod_cast p.2.ne_one), neg_mul, neg_inj] at v
  refine mul_right_cancel₀ (Nat.cast_ne_zero.2 M0 : (M : ℚ) ≠ 0) ?_
  rw [hz p m, v]; simp

end SwanExponentTraces
open SwanExponentTraces Lower

theorem s_rat : St_rat := fun p d F hF => by
  let e : Qbar →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
  obtain ⟨ρ, cρ, eρ⟩ := Automorphic.isChar_iff.1 (hF.comp ((MonoidHom.inl _ _).comp (WeilGroup.inertia p).subtype) (continuous_subtype_val.prodMk continuous_const))
  obtain ⟨V, hV, sm⟩ := FiniteCoverTheory.Join.lie_unitary d
  have : CompactSpace (WeilGroup.inertia p) := isCompact_iff_compactSpace.1 isCompact_inertia
  have emb : IsClosedEmbedding fun τ : WeilGroup.inertia p => res e τ := ((continuous_res e).comp continuous_subtype_val).isClosedEmbedding fun σ τ k =>
    Subtype.ext (Subtype.ext (Prod.ext (Weil.restrict_injective e k) (σ.2.trans τ.2.symm)))
  have hU := cρ.continuousAt.preimage_mem_nhds (ρ.map_one ▸ hV)
  rw [emb.isInducing.nhds_eq_comap] at hU
  obtain ⟨U, hU, sub⟩ := hU
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ Qbar U).1 (by simpa using hU)
  have : NumberField E := NumberField.of_module_finite ℚ E
  have : IsGalois ℚ E := ⟨⟩
  let π := (wl e E).subgroupMap (WeilGroup.inertia p)
  have ker : π.ker ≤ ρ.ker := (Subgroup.map_eq_bot_iff _).1 (sm _ (by
    rintro _ ⟨τ, m, rfl⟩
    exact sub (hE ((IntermediateField.restrictNormalHom_ker E).le (congrArg Subtype.val m)))))
  obtain ⟨r, hr⟩ : ∃ r : (WeilGroup.inertia p).map (wl e E) →* unitaryGroup (Fin d) ℂ, ∀ σ, r (π σ) = ρ σ :=
    ⟨π.liftOfSurjective (MonoidHom.subgroupMap_surjective _ _) ⟨ρ, ker⟩, fun σ => π.liftOfRightInverse_comp_apply _ _ ⟨ρ, ker⟩ σ⟩
  rw [(s_lower p e E).2 d F (fun σ => if m : σ ∈ (WeilGroup.inertia p).map (wl e E) then (d - (r ⟨σ, m⟩).1.trace).re else 0) hF fun τ m => by
    rw [dite_eq_left ⟨τ, m, rfl⟩, hF.map_one]; exact congrArg (fun z : ℂ => (d - z).re) ((eρ ⟨τ, m⟩).symm.trans (by rw [← hr]; rfl))]
  refine finsum_induction (fun y : ℝ => ∃ x : ℚ, y = x) ⟨0, by simp⟩ (by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, by simp⟩) fun i => ?_
  have le : lower (place (e.comp E.val)) (i + 1) ≤ (WeilGroup.inertia p).map (wl e E) :=
    map_inertia e E ▸ fun σ k x => Ideal.pow_le_pow_right (by omega) (k x)
  let u := ((unitaryGroup (Fin d) ℂ).subtype.comp r).comp (Subgroup.inclusion le)
  rw [Finset.sum_congr rfl fun (σ : lower (place (e.comp E.val)) (i + 1)) _ => dite_eq_left (le σ.2)]
  refine ⟨Nat.card (lower (place (e.comp E.val)) (i + 1)) * (d - Module.finrank ℂ (⨅ τ, LinearMap.ker (u τ - 1).toLin' :)) / Nat.card (lower (place (e.comp E.val)) 0), ?_⟩
  push_cast
  exact congrArg (· / _) (sum_trace_one u fun v => by simp [sub_eq_zero])

theorem seven (B : Base) {d : ℕ} {φ : B.Z → ℂ} {β μ a ε} {N : ℕ} (hφ : IsChar d φ) (h : B.Data φ β μ a ε) (e : ∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ a p = N)
    (p : ℕ) (hp : p.Prime) : a p = N.factorization p := by
  have : ∀ q : Nat.Primes, ∃ x : ℚ, a q = x := fun q => by
    have c : IsChar d (φ ∘ B.j q) := hφ.comp (B.j q).toMonoidHom (B.j q).continuous
    obtain ⟨x, hx⟩ := s_rat q d _ c
    exact ⟨d - (β q).card + x, by rw [(h.2.2.2 q).2, EpsilonFactors₂.artin, hx, c.map_one]; simp⟩
  choose x hx using this
  have f : {q : Nat.Primes | ¬a q = 0}.Finite := h.1
  rw [finprod_eq_prod_of_mulSupport_subset (s := insert ⟨p, hp⟩ f.toFinset) _ fun q k =>
    Finset.mem_insert_of_mem (f.mem_toFinset.2 fun z => k (by simp [z]))] at e
  simp only [hx] at e
  rw [hx ⟨p, hp⟩, exponents _ x N e _ (Finset.mem_insert_self ..)]
  simp

end GeneralLinearForms.ClassicalNewforms
