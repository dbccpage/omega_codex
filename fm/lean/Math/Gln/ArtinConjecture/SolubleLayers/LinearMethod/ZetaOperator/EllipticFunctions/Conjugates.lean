import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.TameSchwartz
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.ConjugateGerms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.Uniformisation
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Reciprocity.Idele
open NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.EllipticFunctions

namespace CMCurveConjugates
variable {k : Type} [Field k] [NumberField k] {σ : k →+* ℂ}

theorem exists_den (x : k) : ∃ (n : ℤ) (a : 𝓞 k), n ≠ 0 ∧ (a : k) = n * x :=
  let ⟨n, n0, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ k).2 (.of_finite ℚ x)).exists_integral_multiple
  ⟨n, ⟨_, h⟩, n0, zsmul_eq_mul x n⟩

theorem mem_of_forall_ringOfIntegers_mem (f : k →+ ℂ) (V : Submodule ℚ ℂ) (h : ∀ a : 𝓞 k, f a ∈ V) (x) : f x ∈ V := by
  obtain ⟨n, a, n0, e⟩ := exists_den x
  rw [← V.smul_mem_iff ((Int.cast_ne_zero (α := ℚ)).2 n0), Int.cast_smul_eq_zsmul, ← map_zsmul, zsmul_eq_mul, ← e]; exact h a

theorem exists_lattice (hk : Module.finrank ℚ k = 2) (hσ : ¬ ComplexEmbedding.IsReal σ) :
    ∃ L : PeriodPair, ∀ z, z ∈ L.lattice ↔ ∃ a : 𝓞 k, σ a = z := by
  have b := Module.finBasisOfFinrankEq ℤ (𝓞 k) ((RingOfIntegers.rank k).trans hk)
  have e (z) : z ∈ Submodule.span ℤ {σ (b 0), σ (b 1)} ↔ ∃ a : 𝓞 k, σ a = z := by
    rw [Submodule.mem_span_pair, b.equivFun.symm.surjective.exists]; simp [Fin.exists_fin_succ_pi]
  refine ⟨⟨σ (b 0), σ (b 1), linearIndependent_of_top_le_span_of_card_eq_finrank (fun z _ => ?_) (by simp)⟩, e⟩
  rw [Matrix.range_cons_cons_empty]
  set V := Submodule.span ℝ {σ (b 0), σ (b 1)}
  have m : ∀ x, σ x ∈ V := mem_of_forall_ringOfIntegers_mem σ (V.restrictScalars ℚ) fun a => Submodule.span_subset_span ℤ ℝ _ ((e _).2 ⟨a, rfl⟩)
  obtain ⟨x, h⟩ : ∃ x, (σ x).im ≠ 0 := not_forall.1 fun h => hσ (RingHom.ext fun x => Complex.conj_eq_iff_im.2 (h x))
  convert V.add_mem (V.smul_mem (z.im / (σ x).im) (m x)) (V.smul_mem (z.re - z.im / (σ x).im * (σ x).re) (m 1))
  apply Complex.ext <;> simp [h]

open Classical in
theorem hasSum_coset (f : k →+ ℂ) (i : Function.Injective f) {L : PeriodPair} (h : ∀ l : L.lattice, ∃ x, f x = l) (s : k) {r : ℕ} (hr : 3 ≤ r) (c : ℤ) :
    HasSum (fun x => ((if f (x - s) ∈ L.lattice then c else 0 : ℤ) : ℂ) / f x ^ r) (c * L.sumInvPow (f (0 - s)) r) := by
  choose g e using h
  rw [← Function.Injective.hasSum_iff (g := (g · + s)) (fun a b h => by simpa [e] using congrArg f h)]
  · simpa [Function.comp_def, e, div_eq_mul_inv] using (L.hasSum_sumInvPow (-f s) hr).mul_left (c : ℂ)
  · intro x n
    rw [if_neg fun m => n ⟨⟨_, m⟩, i (by simp [e])⟩]; simp

theorem near_idele {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] (i : k →+* A) {U : Set A} (h : U ∈ nhds 0) (b : A) (y : k) :
    ∀ᶠ t in (nhds b).comap i, b * i y - (1 : Aˣ)⁻¹.val * i (t * y) ∈ U := by
  simpa only [sub_mul, map_mul, inv_one, Units.val_one, one_mul] using
    ((Continuous.tendsto' (f := fun t => (b - t) * i y) (by fun_prop) b 0 (by simp)).eventually_mem h).comap i

set_option maxHeartbeats 600000 in
theorem exists_rel (hk : Module.finrank ℚ k = 2) (hσ : ¬ ComplexEmbedding.IsReal σ) (τ : ℂ ≃+* ℂ) :
    ∃ (b : (FiniteAdeleRing (𝓞 k) k)ˣ) (ω : ℂ) (θ : k → k), ω ≠ 0 ∧ (∀ y, ∀ᶠ t in (nhds b.val).comap (algebraMap k _), ∃ a : 𝓞 k, a = t * y - θ y) ∧
      ∀ r ≥ 3, ∀ (S : Finset k) (ψ : k → ℤ), ψ 0 = 0 → (∀ (a : 𝓞 k) x, ψ (x + a) = ψ x) → (∀ x, ψ x ≠ 0 → ∃ s ∈ S, ∃ a : 𝓞 k, a = x - s) →
        ∃ A, HasSum (fun x => (ψ x : ℂ) / σ x ^ (r : ℕ)) A ∧ HasSum (fun y => (ψ (θ y) : ℂ) / (τ (σ y) * ω) ^ r) (τ A) := by
  classical
  obtain ⟨L, hL⟩ := exists_lattice hk hσ
  obtain ⟨L', a, b⟩ := LatticeUniformisation.exists_pair (a := τ L.g₂) (b := τ L.g₃) (by simpa only [map_pow, map_mul, map_ofNat] using τ.injective.ne (LatticeUniformisation.disc_ne L))
  have P : Pair τ L L' := ⟨a.symm, b.symm⟩
  have ω0 : L'.ω₁ ≠ 0 := L'.indep.ne_zero 0
  obtain ⟨f, hf⟩ : ∃ f : k →+ ℂ, ∀ y, f y = τ (σ y) * L'.ω₁ := ⟨.mk' (fun y => τ (σ y) * L'.ω₁) (by simp [add_mul]), fun _ => rfl⟩
  have i : Function.Injective f := (injective_iff_map_eq_zero f).2 (by simp [hf, ω0])
  have mL (x) : σ x ∈ L.lattice ↔ ∃ a : 𝓞 k, a = x := by simp only [hL, σ.injective.eq_iff]
  have sm (a : 𝓞 k) {z z'} : Rel τ z z' L L' → Rel τ (σ a * z) (τ (σ a) * z') L L' := P.smul fun l h => by
    obtain ⟨b, rfl⟩ := (hL l).1 h
    exact (hL _).2 ⟨a * b, by simp⟩
  have iff {z z'} (r : Rel τ z z' L L') : z ∈ L.lattice ↔ z' ∈ L'.lattice := ⟨P.mem r, P.symm.mem (HasConjugateLaurentSeries.symm r)⟩
  have int (a : 𝓞 k) : f a ∈ L'.lattice := hf a ▸ (iff (sm a (P.of_mem (zero_mem _) L'.ω₁_mem_lattice))).1 (by simp)
  have rg (l : L'.lattice) : ∃ x, f x = l := by
    have := FiniteDimensional.span_of_finite ℚ (Set.toFinite {L'.ω₁, L'.ω₂})
    refine (Submodule.eq_of_le_of_finrank_le (S₁ := f.toRatLinearMap.range) (S₂ := .span ℚ {L'.ω₁, L'.ω₂}) ?_ ?_).ge (Submodule.span_subset_span ℤ ℚ _ l.2)
    · rintro _ ⟨x, rfl⟩; exact mem_of_forall_ringOfIntegers_mem f _ (fun a => Submodule.span_subset_span ℤ ℚ _ (int a)) x
    · rw [f.toRatLinearMap.finrank_range_of_inj i, hk]; exact (finrank_span_le_card _).trans (by simpa using Finset.card_le_two)
  let G (x y : k) := Rel τ (σ x) (f y) L L'
  have sub {x y x' y'} (a : G x y) (b : G x' y') : G (x - x') (y - y') := by simpa [G, sub_eq_add_neg] using P.add a (sm (-1) b)
  have ex (y) : ∃ x, G x y := by
    obtain ⟨z, r⟩ := P.symm.total (f y)
    have r : Rel τ z (f y) L L' := HasConjugateLaurentSeries.symm r
    obtain ⟨n, a, n0, e⟩ := exists_den y
    obtain ⟨x, h⟩ := (hL _).1 ((iff (sm n r)).2 (by simpa [hf, e, mul_assoc] using int a))
    exact ⟨x / n, by simpa [G, h, n0] using r⟩
  have ex' (x) : ∃ y, G x y := by
    obtain ⟨z, r⟩ := P.total (σ x)
    obtain ⟨n, a, n0, e⟩ := exists_den x
    obtain ⟨y, h⟩ := rg ⟨_, (iff (sm n r)).1 ((hL _).2 ⟨a, by simp [e]⟩)⟩
    rw [hf] at h
    exact ⟨y / n, by simpa [G, hf, div_mul_eq_mul_div, h, n0] using r⟩
  have bd (x) (h : G x 0) := (mL x).1 ((iff h).2 (by simp))
  obtain ⟨b, U, hU, h⟩ := Z.K.Recip.exists_idele G sub (fun a _ _ h => by simpa [G, hf, mul_assoc] using sm a h)
    (fun a b => P.of_mem ((mL _).2 ⟨a, rfl⟩) (int b)) ex' (by
      obtain ⟨w, hw⟩ := rg ⟨_, L'.ω₂_mem_lattice⟩
      obtain ⟨n, a, n0, e⟩ := exists_den w
      refine ⟨n, by simpa, fun y h => ?_⟩
      obtain ⟨u, v, h⟩ := PeriodPair.mem_lattice.1 ((iff h).1 (by simp))
      obtain rfl : u • 1 + v • w = y := i (by rw [map_add, map_zsmul, map_zsmul, hw, ← h]; simp [hf])
      exact ⟨n * u + v * a, by simp [e]; ring⟩) ex bd 1
  choose θ hθ using ex
  refine ⟨b⁻¹, _, θ, ω0, fun y => ?_, fun r hr S => ?_⟩
  · exact (near_idele (algebraMap k _) hU b⁻¹.val y).mono fun t m => bd _ (by simpa only [sub_self] using sub (h (t * y) y m) (hθ y))
  clear h hU U b
  simp only [← hf]
  induction S using Finset.induction with
  | empty => exact fun ψ _ _ h => ⟨0, by simp at h; simp [h]⟩
  | insert s S _ ih =>
  intro ψ z per h
  have k (x) (h : σ (x - s) ∈ L.lattice) : ψ s = ψ x := by obtain ⟨a, e⟩ := (mL _).1 h; rw [← per a s, e, add_sub_cancel]
  obtain ⟨A, u, v⟩ := ih (fun x => if σ (x - s) ∈ L.lattice then 0 else ψ x) (by simp [z])
    (fun a x => by simp only [per, add_sub_right_comm, map_add, add_mem_cancel_right ((mL _).2 ⟨a, rfl⟩)])
    fun x n => ((Finset.exists_mem_insert ..).1 (h x fun e => n (by simp [e]))).resolve_left fun e => n (if_pos ((mL _).2 e))
  have e (x) : ((if σ (x - s) ∈ L.lattice then 0 else ψ x) + if σ (x - s) ∈ L.lattice then ψ s else 0) = ψ x := by
    split_ifs with h; exacts [(zero_add _).trans (k x h), add_zero _]
  have u := u.add (hasSum_coset σ.toAddMonoidHom σ.injective (fun l => let ⟨a, h⟩ := (hL _).1 l.2; ⟨a, h⟩) s hr (ψ s))
  obtain ⟨s', g⟩ := ex' s
  have v := v.add (hasSum_coset f i rg s' hr (ψ s))
  simp only [← fun y => iff (sub (hθ y) g), RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, ← add_div, ← Int.cast_add, e] at u v
  refine ⟨_, u, ?_⟩
  by_cases m : σ (0 - s) ∈ L.lattice
  · simpa [k 0 m, z] using v
  · rwa [map_add, map_mul, map_intCast, P.sum (sub (show G 0 0 by simpa [G] using P.zero) g) m hr]

end CMCurveConjugates

theorem exists_conj {k : Type} [Field k] [NumberField k] (hk : Module.finrank ℚ k = 2) {σ : k →+* ℂ} (hσ : ¬ ComplexEmbedding.IsReal σ)
    (τ : ℂ ≃+* ℂ) : ∃ (b : (FiniteAdeleRing (𝓞 k) k)ˣ) (c : ℂ), c ≠ 0 ∧ ∀ ϕ : k → ℤ, IsTame 1 ϕ → ϕ 0 = 0 → ∀ r : ℕ, 3 ≤ r →
      Summable (fun l => (ϕ l : ℂ) / σ l ^ r) ∧ τ (∑' l, (ϕ l : ℂ) / σ l ^ r) = c ^ r * ∑' l, ((dil b.val ϕ l : ℤ) : ℂ) / τ (σ l) ^ r := by
  obtain ⟨b, ω, θ, ω0, hθ, H⟩ := CMCurveConjugates.exists_rel hk hσ τ
  refine ⟨b, ω⁻¹, inv_ne_zero ω0, fun ϕ t z r hr => ?_⟩
  obtain ⟨N, N0, per⟩ : ∃ N : k, N ≠ 0 ∧ ∀ (a : 𝓞 k) x, ϕ (N * (x + a)) = ϕ (N * x) := by
    obtain ⟨L, l, h⟩ := t.per
    choose n n0 m using fun i => l.full (RingOfIntegers.basis k i)
    refine ⟨(∏ i, n i : ℕ), Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => n0 i), fun a x => ?_⟩
    rw [mul_add]
    refine h _ ⟨0, ?_⟩ _
    rw [pow_zero, one_smul, ← nsmul_eq_mul, ← (RingOfIntegers.basis k).sum_repr a, RingOfIntegers.coe_eq_algebraMap, map_sum, Finset.smul_sum]
    refine sum_mem fun i hi => ?_
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem n hi
    rw [map_zsmul, smul_comm, e, mul_nsmul]; exact zsmul_mem (nsmul_mem (m i) _) _
  obtain ⟨S, hS⟩ : ∃ S : Finset k, ∀ x, ϕ (N * x) ≠ 0 → ∃ s ∈ S, ∃ a : 𝓞 k, a = x - s := by
    obtain ⟨L, l, h⟩ := t.supp
    have := (AddGroup.fg_iff_addSubgroup_fg L).2 l.fg
    let O := (algebraMap (𝓞 k) k).toAddMonoidHom.range
    let q := (QuotientAddGroup.mk' O).comp ((AddMonoidHom.mulLeft N⁻¹).comp L.subtype)
    have tor : AddMonoid.IsTorsion (k ⧸ O) := QuotientAddGroup.mk_surjective.forall.2 fun x =>
      let ⟨n, a, n0, e⟩ := CMCurveConjugates.exists_den x
      isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨n, n0, (QuotientAddGroup.eq_zero_iff (n • x)).2 ⟨a, e.trans (zsmul_eq_mul _ _).symm⟩⟩
    have f : (Set.range q).Finite := AddCommGroup.finite_of_fg_torsion q.range fun x => q.range.subtype_injective.isOfFinAddOrder_iff.1 (tor _)
    refine ⟨(f.image Quotient.out).toFinset, fun x n => ?_⟩
    obtain ⟨_, m⟩ := h _ n
    rw [one_pow, one_smul] at m
    exact ⟨(x : k ⧸ O).out, (Set.Finite.mem_toFinset _).2 ⟨_, ⟨⟨_, m⟩, by simp [q, N0]⟩, rfl⟩,
      QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' (x : k ⧸ O)).symm⟩
  obtain ⟨A, u, v⟩ := H r hr S (fun x => ϕ (N * x)) (by simpa) per hS
  refine ⟨(Equiv.mulLeft₀ N N0).summable_iff.1 ((u.summable.div_const (σ N ^ r)).congr fun l => by simp [mul_pow, div_mul_eq_div_div_swap]), ?_⟩
  have d (y) : dil b.val ϕ (N * y) = ϕ (N * θ y) := by
    obtain ⟨t, e, a, h⟩ := ((t.eventually_dil b.val (N * y)).and (hθ y)).exists
    rw [← e, ← per a, h, add_sub_cancel, smul_eq_mul, mul_left_comm]
  have e (F : k → ℂ) : ∑' l, F l = ∑' l, F (N * l) := ((Equiv.mulLeft₀ N N0).tsum_eq F).symm
  rw [e, e fun l => ((dil b.val ϕ l : ℤ) : ℂ) / _]
  simp only [d, map_mul, mul_pow, div_mul_eq_div_div_swap, tsum_div_const, u.tsum_eq]
  simp only [map_div₀, map_pow, ← v.tsum_eq, mul_pow, ← div_div, tsum_div_const]; ring

end ArtinSoluble.L.Op.EllipticFunctions
