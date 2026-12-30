import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GenericTwists.IntegralCoordinates
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Kurihara
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.FlatCompletion
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GenericTwists
open ArtinSoluble ArtinSoluble.CA RankInduction₂ Filter IsLocalRing
open MC (𝕆)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {O H : Type} [CommRing O] [IsScal p O] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {E : Scal O} {R : ArtinLocalAlgebra E.κ}
  {χ : H →* Oˣ} {ν ν' : Meas R H} {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [Algebra O Λ] [IsLocalHom (algebraMap O Λ)]

variable (O H) in
def generic : Filter (H →* Oˣ) := ⨅ e ≠ (0 : Iwasawa O H), 𝓟 {χ | Line.IsSmall χ ∧ ArtinAllFields.Pt.ofChr (.id O) χ e ≠ 0}

theorem generic_ne {e : Iwasawa O H} (h : e ≠ 0) : ∀ᶠ χ in generic O H, Line.IsSmall χ ∧ ArtinAllFields.Pt.ofChr (.id O) χ e ≠ 0 :=
  mem_iInf_of_mem e (mem_iInf_of_mem h (mem_principal_self _))
theorem generic_small : ∀ᶠ χ in generic O H, Line.IsSmall χ := (generic_ne one_ne_zero).mono fun _ h => h.1

theorem int_evAt (s : Line.IsSmall χ) (μ : MC.𝔸 Λ H) :
    int μ (fun g => algebraMap Λ _ (algebraMap O _ (χ g))) = MC.evAt ((Units.map (algebraMap O Λ).toMonoidHom).comp χ) μ :=
  int_char μ (χ := (Units.map (algebraMap Λ (𝕆 Λ)).toMonoidHom).comp ((Units.map (algebraMap O Λ).toMonoidHom).comp χ)) fun g => by
    have := MC.𝕆.maximalIdeal_eq.ge (Ideal.mem_map_of_mem (algebraMap Λ (𝕆 Λ)) (map_nonunit (algebraMap O Λ) _ (s g)))
    simp only [map_sub, map_one] at this; exact this

include p in
theorem isCont_twist (s : Line.IsSmall χ) : IsCont E.Λ fun g => algebraMap O R (χ g) := ((isCont_small s).localHom (algebraMap O E.Λ)).algebraMap R

theorem integ_evAt {ι : Type} [Fintype ι] {r : ι → R} {μ : ι → MC.𝔸 E.Λ H} (s : Line.IsSmall χ) (h : ∀ a, ν a = ∑ i, meas (μ i) a • r i) :
    integ ν (fun g => algebraMap O R (χ g)) = ∑ i, r i • inW R (MC.evAt ((Units.map (algebraMap O E.Λ).toMonoidHom).comp χ) (μ i)) :=
  (integ_sum' ((isCont_small s).localHom (algebraMap O E.Λ)) h).trans (by simp only [int_evAt s])

include p in
theorem integ_zero {K : H → R} (c : IsCont E.Λ K) : integ (0 : Meas R H) K = 0 := by
  obtain ⟨_, _, r, f, c, e⟩ := cont_coords c
  exact (integ_sum (s := Empty.elim) (μ := Empty.elim) c (by simp) e).trans (Finset.sum_of_isEmpty _)

include p in
theorem meas_mul (h : IsMeas ν) (h' : IsMeas ν') : ∃ θ : Meas R H, IsMeas θ ∧ ∀ ψ : H →* R, IsCont E.Λ ψ → integ θ ψ = integ ν ψ * integ ν' ψ := by
  let P (ν ν' : Meas R H) := ∃ θ : Meas R H, IsMeas θ ∧ ∀ ψ : H →* R, IsCont E.Λ ψ → integ θ ψ = integ ν ψ * integ ν' ψ
  have key {ν ν'} (h : IsMeas ν) (b : ∀ a : MC.𝔸 E.Λ H, P ν' (algebraMap E.Λ R ∘ meas a)) : P ν ν' := by
    obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 h
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => exact ⟨0, zero_mem _, fun ψ c => by rw [Finset.sum_empty, integ_zero c, zero_mul]⟩
    | cons i s _ ih =>
      obtain ⟨a, e⟩ := (g i).2
      obtain ⟨θ, m, k⟩ := b a
      obtain ⟨θ', m', k'⟩ := ih
      have G (i) : IsMeas (g i).1 := Submodule.subset_span (g i).2
      refine ⟨c i • θ + θ', add_mem (Submodule.smul_mem _ _ m) m', fun ψ d => ?_⟩
      rw [Finset.sum_cons, m.add_integ m' d, (G i).add_integ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (G i)) d, k ψ d, k' ψ d, ← e,
        add_mul, smul_mul_assoc, mul_comm]
  refine key h fun a => key h' fun b => ⟨_, Submodule.subset_span ⟨a * b, rfl⟩, fun ψ c => ?_⟩
  let y : Tay E E.Λ R := ⟨Algebra.algHom O E.Λ R, .id _ _, Lat.r_const, _, Submodule.fg_range (Algebra.linearMap E.Λ R), fun a => ⟨a, rfl⟩⟩
  have : IsLocalHom y.pt := ⟨fun _ => id⟩
  obtain ⟨φ, e, -⟩ := y.exists_ev c
  have := φ.map_mul a b
  simp only [← e] at this; exact this

include p in
theorem isUnit_congr (h : IsMeas ν) {K K' : H → R} (c : IsCont E.Λ K) (c' : IsCont E.Λ K') (e : ∀ g, R.r (K g) = R.r (K' g)) :
    IsUnit (integ ν K) ↔ IsUnit (integ ν K') := by
  let f : R →ₐ[E.κ] R := (Algebra.ofId _ _).comp R.r
  have key (W : Type) [CommRing W] [Algebra E.κ W] (v : R ⊗[E.κ] W) : IsUnit v ↔ IsUnit (f.toLinearMap.rTensor W v) := by
    suffices n : IsNilpotent (f.toLinearMap.rTensor W v - v) from
      ⟨fun u => by simpa using n.isUnit_add_right_of_commute u (.all _ _), fun u => by simpa using n.neg.isUnit_add_right_of_commute u (.all _ _)⟩
    induction v with
    | zero => simp
    | add _ _ a b => rw [map_add, add_sub_add_comm]; exact (Commute.all _ _).isNilpotent_add a b
    | tmul r w =>
      have := IsArtinianRing.of_finite E.κ R
      obtain ⟨n, e⟩ : IsNilpotent (f r - r) := Ring.KrullDimLE.isNilpotent_iff_mem_nonunits.2 fun u => by simpa [f] using u.map R.r
      exact ⟨n, by simp [← TensorProduct.sub_tmul, e]⟩
  rw [key E.W, key E.W (integ ν K'), ← h.integ_map c, ← h.integ_map c', show f ∘ K = f ∘ K' from funext fun g => congrArg (algebraMap E.κ R) (e g)]

theorem int_form {A : Type} [CommRing A] [IsCNL A] (i : O →+* A) (l : A →+ O) (lin : ∀ c a, l (i c * a) = c * l a) (μ : Iwasawa A H) {f : H → O} (c : IsCont O f)
    (d : IsCont A fun g => i (f g)) : int (Iwasawa.mapAdd H l μ) f = l (int μ fun g => i (f g)) := Has.eq fun e => (uniform c e).mono fun U h => by
  obtain ⟨x, (hx : _ = Ideal.span _)⟩ := IsPrincipalIdealRing.principal (maximalIdeal O ^ e)
  simp only [hx, Ideal.mem_span_singleton] at h ⊢
  let I := Ideal.span {i x}
  have : rs μ U (fun g => i (f g)) - int μ (fun g => i (f g)) ∈ I := (Submodule.Quotient.eq I).1 <| (IsHausdorff.eq_iff_smodEq (I := maximalIdeal A)).2 fun n => by
    obtain ⟨V, le, m⟩ := ((eventually_le_atBot U).and (has_int μ d n)).exists
    rw [(Submodule.Quotient.eq I).2 (riemannSum_sub_mem_of_le μ le fun g => Ideal.mem_span_singleton.2 (by simpa using map_dvd i (h g))), SModEq.sub_mem, ← Submodule.Quotient.mk_sub]
    exact IsCont.map_mem_smul I.mkQ (N := ⊤) (by simp) (by simpa using m)
  obtain ⟨a, e⟩ := Ideal.mem_span_singleton.1 this
  exact ⟨l a, by simpa [riemannSum_apply, lin] using congrArg l e⟩

include p in
theorem exists_form [IsDomain Λ] [CharZero Λ] {a : Λ} (h : a ≠ 0) : ∃ l : Λ →ₗ[O] O, l a ≠ 0 := by
  have : FaithfulSMul O Λ := (faithfulSMul_iff_algebraMap_injective _ _).2 <| (RingHom.injective_iff_ker_eq_bot _).2 <| by_contra fun n => by
    simpa [(Fact.out : p.Prime).ne_zero] using (eq_maximalIdeal ((RingHom.ker_isPrime (algebraMap O Λ)).isMaximal n)).ge (IsScal.p_mem (p := p))
  obtain ⟨ϖ, irr⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, b, nd, rfl⟩ := WfDvdMonoid.max_power_factor' h (mt (isUnit_of_map_unit (algebraMap O Λ) _) irr.1)
  obtain ⟨l, e⟩ := An.flat_retraction (Λ := O) (w := b) (by simpa [irr.maximalIdeal_eq, Ideal.map_span, Ideal.mem_span_singleton] using nd)
  exact ⟨l, by rw [← map_pow, ← Algebra.smul_def, l.map_smul, e]; simp [irr.ne_zero]⟩

theorem evAt_generic [IsDomain Λ] [CharZero Λ] (μ : MC.𝔸 Λ H) : ∀ᶠ χ in generic O H, MC.evAt ((Units.map (algebraMap O Λ).toMonoidHom).comp χ) μ = 0 → μ = 0 := by
  let L (l : Λ →ₗ[O] O) (k : ℤ) : 𝕆 Λ →+ O := .mk' (fun a => l (a.coeff k)) (by simp [(MC.𝕆.isLinear_coeff _).map_add])
  by_cases! h : ∀ l k, Iwasawa.mapAdd H (L l k) μ = 0
  · exact .of_forall fun _ _ => Iwasawa.eq_zero_of_forall_mapAdd (Function.uncurry L) (fun a z => MC.𝕆.ext fun k =>
      .trans (b := 0) (by_contra fun n => (exists_form (O := O) n).elim fun l n => n (z (l, k))) (MC.𝕆.isLinear_coeff _).map_zero.symm) fun _ => h _ _
  obtain ⟨l, k, h⟩ := h
  refine (generic_ne h).mono fun χ ⟨s, n⟩ z => absurd ?_ n
  rw [← int_char _ s, int_form ((algebraMap Λ _).comp (algebraMap O Λ)) (L l k) ?_ μ (isCont_small s) (isCont_𝕆 ((isCont_small s).localHom (algebraMap O Λ)))]
  · exact (congrArg _ ((int_evAt s μ).trans z)).trans (map_zero _)
  exact fun g a => (congrArg l ((coeff_mul _ a k).trans (Algebra.smul_def _ _).symm)).trans (l.map_smul _ _)

theorem meas_generic (h : IsMeas ν) : ∀ᶠ χ in generic O H, integ ν (fun g => algebraMap O R (χ g)) = 0 → ν = 0 := by
  have := (algebraMap E.Λ E.κ).charZero
  obtain ⟨ι, _, r, μ, li, e⟩ := meas_coords h
  filter_upwards [generic_small, eventually_all.2 fun i => evAt_generic (μ i)] with χ s h z
  rw [integ_evAt s e] at z
  ext a
  simp [e, fun i => h i (eq_zero_of_indep li z i), meas, MC.co, (MC.𝕆.isLinear_coeff _).map_zero]

theorem ratio_spread {a b a' b' : Meas R H} (ma : IsMeas a) (mb : IsMeas b) (ma' : IsMeas a') (mb' : IsMeas b') {η : H →* R} (c : IsCont E.Λ η)
    (one : ∀ g, R.r (η g) = 1) : ∀ᶠ χ in generic O H,
    letI P (K : H → R) := integ a K * Ring.inverse (integ b K) = integ a' K * Ring.inverse (integ b' K)
    IsUnit (integ b fun g => algebraMap O R (χ g)) → P (fun g => algebraMap O R (χ g)) → P fun g => algebraMap O R (χ g) * η g := by
  have key (V : Type) [CommRing V] [Algebra R V] (a b a' b' A B A' B' : V) (u : IsUnit b ↔ IsUnit B) (u' : IsUnit b' ↔ IsUnit B') (z : a = 0 → A = 0)
      (m : (-1 : R) • (a * b') + a' * b = 0 → (-1 : R) • (A * B') + A' * B = 0) (h : IsUnit b) (e : a * Ring.inverse b = a' * Ring.inverse b') :
      A * Ring.inverse B = A' * Ring.inverse B' := by
    have k {a a' b b' : V} (h : IsUnit b) (h' : IsUnit b') : a * Ring.inverse b = a' * Ring.inverse b' ↔ (-1 : R) • (a * b') + a' * b = 0 := by
      obtain ⟨b, rfl⟩ := h; obtain ⟨b', rfl⟩ := h'
      rw [neg_one_smul, neg_add_eq_zero, Ring.inverse_unit, Ring.inverse_unit]; exact divp_eq_divp_iff
    by_cases h' : IsUnit b'
    · exact (k (u.1 h) (u'.1 h')).2 (m ((k h h').1 e))
    rw [Ring.inverse_non_unit _ h', mul_zero, h.ringInverse.mul_left_eq_zero] at e
    rw [z e, Ring.inverse_non_unit _ (mt u'.2 h'), mul_zero, zero_mul]
  obtain ⟨θ, m, e⟩ := meas_mul ma mb'
  obtain ⟨θ', m', e'⟩ := meas_mul ma' mb
  filter_upwards [generic_small, meas_generic ma, meas_generic (ν := (-1 : R) • θ + θ') (add_mem (Submodule.smul_mem _ _ m) m')] with χ s z z'
  let ψ : H →* R := (algebraMap O R).toMonoidHom.comp ((Units.coeHom O).comp χ)
  have d := isCont_twist (R := R) s
  have r (g) : R.r (algebraMap O R (χ g)) = R.r (algebraMap O R (χ g) * η g) := by rw [map_mul, one, mul_one]
  have M (ψ : H →* R) (c : IsCont E.Λ ψ) := (m.add_integ m' c (-1)).trans (congrArg₂ ((-1 : R) • · + ·) (e ψ c) (e' ψ c))
  exact key _ _ _ _ _ _ _ _ _ (isUnit_congr mb d (d.mul c) r) (isUnit_congr mb' d (d.mul c) r) (fun h => by rw [z h, integ_zero (d.mul c)])
    fun h => (M (ψ * η) (d.mul c)).symm.trans (by rw [z' ((M ψ d).trans h)]; exact integ_zero (d.mul c))

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GenericTwists
