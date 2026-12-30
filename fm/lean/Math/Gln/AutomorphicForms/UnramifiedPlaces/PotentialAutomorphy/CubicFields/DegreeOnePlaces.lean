import Mathlib

open NumberField IsDedekindDomain Polynomial Filter

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.DisjointCubicFields

theorem hom_card {R S κ : Type} [CommRing R] [CommRing S] [Field κ] (φ : R →+* S) (inj : Function.Injective φ) (N : ℤ)
    (h : ∀ y, ∃ x, φ x = N * y) (hN : (N : κ) ≠ 0) : Nat.card (S →+* κ) = Nat.card (R →+* κ) := by
  choose t ht using h
  refine Nat.card_congr (Equiv.ofBijective (fun ψ => ψ.comp φ) ⟨fun ψ ψ' e => RingHom.ext fun y => ?_, fun χ => ?_⟩)
  · have := RingHom.congr_fun e (t y)
    simp only [RingHom.comp_apply, ht, map_mul, map_intCast] at this
    exact mul_left_cancel₀ hN this
  · have t1 : t 1 = N := inj (by simp [ht])
    have ta : ∀ x y, t (x + y) = t x + t y := fun x y => inj (by simp [ht, mul_add])
    have tm : ∀ x y, N * t (x * y) = t x * t y := fun x y => inj (by simp only [map_mul, map_intCast, ht]; ring)
    have t0 : t 0 = 0 := inj (by simp [ht])
    have tφ : ∀ x, t (φ x) = N * x := fun x => inj (by simp [ht])
    have mu : ∀ x y, (N : κ)⁻¹ * χ (t (x * y)) = (N : κ)⁻¹ * χ (t x) * ((N : κ)⁻¹ * χ (t y)) := fun x y => by
      have := congrArg χ (tm x y)
      simp only [map_mul, map_intCast] at this
      field_simp
      linear_combination this
    exact ⟨⟨⟨⟨fun y => (N : κ)⁻¹ * χ (t y), by simp [t1, hN]⟩, mu⟩, by simp [t0], fun x y => by simp [ta, mul_add]⟩,
      RingHom.ext fun x => by simp [tφ, hN]⟩

def nr (g : ℤ[X]) (κ : Type) [Field κ] : ℕ := Nat.card {x : κ // aeval x g = 0}

theorem ev_map {O S : Type} [CommRing O] [CommRing S] (ψ : O →+* S) (x : S) (g : ℤ[X]) : (g.map (Int.castRingHom O)).eval₂ ψ x = aeval x g := by
  rw [eval₂_map, aeval_def]
  congr 1
  exact RingHom.ext_int _ _

theorem adj_card {O κ : Type} [CommRing O] [Field κ] (g : ℤ[X]) :
    Nat.card (AdjoinRoot (g.map (Int.castRingHom O)) →+* κ) = Nat.card (O →+* κ) * nr g κ := by
  rw [nr, ← Nat.card_prod]
  refine (Nat.card_congr (Equiv.ofBijective (fun z : (O →+* κ) × {x : κ // aeval x g = 0} =>
    AdjoinRoot.lift z.1 z.2.1 ((ev_map z.1 z.2.1 g).trans z.2.2)) ⟨fun z z' e => ?_, fun χ => ?_⟩)).symm
  · have a := congrArg (fun ψ => RingHom.comp ψ (AdjoinRoot.of _)) e
    have b := RingHom.congr_fun e (AdjoinRoot.root _)
    simp only [AdjoinRoot.lift_comp_of] at a
    simp only [AdjoinRoot.lift_root] at b
    exact Prod.ext a (Subtype.ext b)
  · refine ⟨⟨χ.comp (AdjoinRoot.of _), χ (AdjoinRoot.root _), ?_⟩, AdjoinRoot.ringHom_ext (AdjoinRoot.lift_comp_of _) (AdjoinRoot.lift_root _)⟩
    rw [← ev_map (χ.comp (AdjoinRoot.of _)), ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]

theorem step_aux {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] {g : ℤ[X]} (mo : g.Monic) {α : M} (hα : aeval α g = 0)
    (gen : Algebra.adjoin F {α} = ⊤) (irr : Irreducible (g.map (Int.castRingHom F))) :
    ∃ (φ : AdjoinRoot (g.map (Int.castRingHom (𝓞 F))) →+* 𝓞 M) (N : ℤ), Function.Injective φ ∧ N ≠ 0 ∧ ∀ y, ∃ x, φ x = N * y := by
  let a : 𝓞 M := ⟨α, g, mo, hα⟩
  have ea : algebraMap (𝓞 M) M a = α := rfl
  have ha : aeval a g = 0 := RingOfIntegers.coe_injective (by rw [← aeval_algebraMap_apply, ea, hα, map_zero])
  let φ := AdjoinRoot.lift (algebraMap (𝓞 F) (𝓞 M)) a ((ev_map _ a g).trans ha)
  have sq : (algebraMap (𝓞 M) M).comp (algebraMap (𝓞 F) (𝓞 M)) = (algebraMap F M).comp (algebraMap (𝓞 F) F) := RingHom.ext fun _ => rfl
  have mp : g.map (Int.castRingHom F) = minpoly F α := minpoly.eq_of_irreducible_of_monic irr (by rw [aeval_def, ev_map, hα]) (mo.map _)
  have loc : ∀ y : M, ∃ n : ℤ, n ≠ 0 ∧ ∃ x, algebraMap (𝓞 M) M (φ x) = n * y := fun y => by
    have hy : y ∈ Algebra.adjoin F {α} := gen ▸ Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl : x = α := hx
      exact ⟨1, one_ne_zero, AdjoinRoot.root _, by rw [AdjoinRoot.lift_root, ea, Int.cast_one, one_mul]⟩
    | algebraMap r =>
      obtain ⟨n, n0, hn⟩ := exists_integral_multiples ℤ ℚ ({r} : Finset F)
      refine ⟨n, n0, AdjoinRoot.of _ ⟨n • r, hn r (Finset.mem_singleton_self r)⟩, ?_⟩
      refine (congrArg _ (AdjoinRoot.lift_of _)).trans ?_
      show algebraMap F M (n • r) = _
      rw [zsmul_eq_mul, map_mul, map_intCast]
    | add x y _ _ hx hy =>
      obtain ⟨n, n0, u, hu⟩ := hx
      obtain ⟨m, m0, v, hv⟩ := hy
      refine ⟨n * m, mul_ne_zero n0 m0, m * u + n * v, ?_⟩
      simp only [map_add, map_mul, map_intCast, hu, hv, Int.cast_mul]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨n, n0, u, hu⟩ := hx
      obtain ⟨m, m0, v, hv⟩ := hy
      refine ⟨n * m, mul_ne_zero n0 m0, u * v, ?_⟩
      simp only [map_mul, hu, hv, Int.cast_mul]
      ring
  choose n n0 x hx using loc
  let b := RingOfIntegers.basis M
  refine ⟨φ, ∏ i, n (algebraMap (𝓞 M) M (b i)), (injective_iff_map_eq_zero φ).2 fun z hz => ?_, Finset.prod_ne_zero_iff.2 fun i _ => n0 _, fun y => ?_⟩
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [AdjoinRoot.lift_mk] at hz
    have e : aeval α (p.map (algebraMap (𝓞 F) F)) = 0 := by
      rw [aeval_def, eval₂_map, ← sq, ← ea, ← hom_eval₂, hz, map_zero]
    have d := minpoly.dvd F α e
    have c : Int.castRingHom F = (algebraMap (𝓞 F) F).comp (Int.castRingHom (𝓞 F)) := RingHom.ext_int _ _
    rw [← mp, c, ← Polynomial.map_map, map_dvd_map _ RingOfIntegers.coe_injective (mo.map _)] at d
    exact AdjoinRoot.mk_eq_zero.2 d
  · show _ ∈ φ.range
    rw [← b.sum_repr y, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => n (algebraMap (𝓞 M) M (b i))) (Finset.mem_univ i)
    have e : φ (x (algebraMap (𝓞 M) M (b i))) = n (algebraMap (𝓞 M) M (b i)) * b i :=
      RingOfIntegers.coe_injective (by rw [hx, map_mul, map_intCast])
    refine ⟨c * b.repr y i * x (algebraMap (𝓞 M) M (b i)), ?_⟩
    rw [hc, map_mul, map_mul, map_intCast, map_intCast, e, zsmul_eq_mul, Int.cast_mul]
    ring

abbrev RationalFinitePlace : Type := HeightOneSpectrum (𝓞 ℚ)
def Res (w : RationalFinitePlace) : Type := 𝓞 ℚ ⧸ w.asIdeal
instance (w : RationalFinitePlace) : Field (Res w) := Ideal.Quotient.field w.asIdeal
instance (w : RationalFinitePlace) : Finite (Res w) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
def mkR (w : RationalFinitePlace) : 𝓞 ℚ →+* Res w := Ideal.Quotient.mk w.asIdeal

def cnt (F : Type) [Field F] (w : RationalFinitePlace) : ℕ := Nat.card (𝓞 F →+* Res w)

theorem ev_ne {N : ℤ} (h : N ≠ 0) : ∀ᶠ w : RationalFinitePlace in cofinite, (N : Res w) ≠ 0 := by
  have f := Ideal.finite_factors (I := Ideal.span {(N : 𝓞 ℚ)}) (by simpa using h)
  refine f.subset fun w hw => ?_
  have e : Ideal.Quotient.mk w.asIdeal (N : 𝓞 ℚ) = 0 := by
    rw [map_intCast]
    exact not_not.1 hw
  exact Ideal.dvd_span_singleton.2 (Ideal.Quotient.eq_zero_iff_mem.1 e)

theorem step {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] {g : ℤ[X]} (mo : g.Monic) {α : M} (hα : aeval α g = 0)
    (gen : Algebra.adjoin F {α} = ⊤) (irr : Irreducible (g.map (Int.castRingHom F))) : ∀ᶠ w in cofinite, cnt M w = cnt F w * nr g (Res w) := by
  obtain ⟨φ, N, inj, N0, h⟩ := step_aux mo hα gen irr
  exact (ev_ne N0).mono fun w hw => (hom_card φ inj N h hw).trans (adj_card g)

theorem ext_q {S : Type} [Ring S] (f g : 𝓞 ℚ →+* S) : f = g := RingHom.ext fun x => by
  obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
  rw [eq_intCast Rat.ringOfIntegersEquiv.symm n, map_intCast, map_intCast]

theorem cnt_rat (w : RationalFinitePlace) : cnt ℚ w = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨⟨ext_q⟩, ⟨Ideal.Quotient.mk w.asIdeal⟩⟩

theorem cnt_eq (F : Type) [Field F] [NumberField F] (w : RationalFinitePlace) :
    cnt F w = Nat.card {v : HeightOneSpectrum (𝓞 F) // v.under (𝓞 ℚ) = w ∧ v.asIdeal.inertiaDeg (𝓞 ℚ) = 1} := by
  have c : ∀ (ψ : 𝓞 F →+* Res w) x, ψ (algebraMap (𝓞 ℚ) (𝓞 F) x) = mkR w x := fun ψ =>
    RingHom.congr_fun (ext_q (ψ.comp (algebraMap (𝓞 ℚ) (𝓞 F))) (mkR w))
  have u : ∀ ψ : 𝓞 F →+* Res w, (RingHom.ker ψ).LiesOver w.asIdeal := fun ψ => ⟨Ideal.ext fun x => by
    rw [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, c]
    exact Ideal.Quotient.eq_zero_iff_mem.symm⟩
  have s : ∀ (ψ : 𝓞 F →+* Res w) y, ∃ x, y - algebraMap (𝓞 ℚ) (𝓞 F) x ∈ RingHom.ker ψ := fun ψ y => by
    obtain ⟨x, hx⟩ : ∃ x, mkR w x = ψ y := Ideal.Quotient.mk_surjective (I := w.asIdeal) (ψ y)
    exact ⟨x, by rw [RingHom.mem_ker, map_sub, c, hx, sub_self]⟩
  let P : (𝓞 F →+* Res w) → HeightOneSpectrum (𝓞 F) := fun ψ =>
    ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ, have := u ψ; Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot _⟩
  letI : Field (𝓞 ℚ ⧸ w.asIdeal) := Ideal.Quotient.field _
  have d : ∀ ψ, (P ψ).asIdeal.inertiaDeg (𝓞 ℚ) = 1 := fun ψ => by
    have : (P ψ).asIdeal.LiesOver w.asIdeal := u ψ
    have := (P ψ).isMaximal
    have := w.isMaximal
    rw [Ideal.inertiaDeg_eq_of_isMaximal w.asIdeal, Algebra.finrank_eq_one_iff_bijective_algebraMap]
    refine ⟨RingHom.injective _, fun z => ?_⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, hx⟩ := s ψ y
    exact ⟨Ideal.Quotient.mk _ x, (Ideal.Quotient.eq.2 hx).symm⟩
  refine Nat.card_congr (Equiv.ofBijective (fun ψ => ⟨P ψ, HeightOneSpectrum.ext (u ψ).over.symm, d ψ⟩) ⟨fun ψ ψ' e => RingHom.ext fun y => ?_, ?_⟩)
  · have e' : RingHom.ker ψ = RingHom.ker ψ' := congrArg (fun z => z.1.asIdeal) e
    obtain ⟨x, hx⟩ := s ψ y
    have hx' := hx
    rw [e'] at hx'
    rw [RingHom.mem_ker, map_sub, c, sub_eq_zero] at hx hx'
    rw [hx, hx']
  · rintro ⟨v, h1, h2⟩
    have : v.asIdeal.LiesOver w.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal h1).symm⟩
    have := v.isMaximal
    have := w.isMaximal
    have h3 := h2
    rw [Ideal.inertiaDeg_eq_of_isMaximal w.asIdeal, Algebra.finrank_eq_one_iff_bijective_algebraMap] at h3
    let e := RingEquiv.ofBijective _ h3
    refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk v.asIdeal), Subtype.ext (HeightOneSpectrum.ext (Ideal.ext fun y => ?_))⟩
    show e.symm (Ideal.Quotient.mk v.asIdeal y) = 0 ↔ _
    rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

end UnramifiedPlaces.PotentialAutomorphy.DisjointCubicFields
