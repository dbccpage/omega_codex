import Gln.ArtinConjecture.AllFields.GaloisPoints.Special
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {J : Finset F.Prime} {v : F.Prime}
open Filter GenericPointOpenness

theorem GenericPointOpenness.exists_comb {Λ I σ : Type} [CommRing Λ] [Fintype σ] [DecidableEq σ] (𝔭 : Ideal Λ) [𝔭.IsPrime] (r : I → σ → Λ) (i : σ)
    (h : ∀ x, (∀ η, x ⬝ᵥ r η ∈ 𝔭) → x i ∈ 𝔭) :
    ∃ s ∉ 𝔭, ∃ t : Finset I, ∀ 𝔮, 𝔭 ≤ 𝔮 → ∀ x, (∀ η : t, x ⬝ᵥ r η ∈ 𝔮) → s * x i ∈ 𝔮 := by
  let f := algebraMap Λ 𝔭.ResidueField
  have k x : x ∈ 𝔭 ↔ f x = 0 := Ideal.algebraMap_residueField_eq_zero.symm
  have den {τ : Type} [Finite τ] (y : τ → 𝔭.ResidueField) : ∃ s ∉ 𝔭, ∃ x : τ → Λ, ∀ k, f (x k) = f s * y k := by
    obtain ⟨y, rfl⟩ := residue_surjective.comp_left y
    choose s x e using IsLocalization.exist_integer_multiples_of_finite 𝔭.primeCompl y
    exact ⟨s, s.2, x, fun k => congrArg (residue _) ((e k).trans (Algebra.smul_def _ _))⟩
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 <| FiniteDimensional.mem_span_of_iInf_ker_le_ker
    (L := fun η => Fintype.linearCombination 𝔭.ResidueField (f ∘ r η)) (K := .proj i) fun y hy => by
      obtain ⟨s, hs, x, e⟩ := den y
      have hy : ∀ η, ∑ j, y j * f (r η j) = 0 := (Submodule.mem_iInf _).1 hy
      have := h x fun η => by simp only [k, dotProduct, map_sum, _root_.map_mul, e, mul_assoc, ← Finset.mul_sum, hy, mul_zero]
      rw [k, e, mul_eq_zero, ← k] at this
      exact this.resolve_left hs
  obtain ⟨s, hs, u, hu⟩ := den fun η : c.support => c η
  refine ⟨s, hs, c.support, fun 𝔮 l x hx => ?_⟩
  have (j : σ) : (if i = j then s else 0) - ∑ η : c.support, u η * r η j ∈ 𝔭 := by
    have := congr($e (Pi.single j 1))
    rw [Finsupp.sum, ← Finset.sum_coe_sort] at this
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Fintype.linearCombination_apply_single, smul_eq_mul, one_mul, Function.comp] at this
    simp only [k, map_sub, map_sum, _root_.map_mul, hu, mul_assoc, ← Finset.mul_sum, this]
    by_cases a : i = j <;> simp [a]
  have := 𝔮.sum_mem (t := .univ) fun j _ => 𝔮.mul_mem_right (x j) (l (this j))
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Fintype.sum_ite_eq, Finset.sum_mul] at this
  rw [Finset.sum_comm] at this
  refine (𝔮.sub_mem_iff_left (sum_mem fun η _ => ?_)).1 this
  simpa only [dotProduct, Finset.mul_sum, mul_assoc, mul_comm (x _)] using 𝔮.mul_mem_left (u η) (hx η)

theorem GenericPointOpenness.eventually_link {X : Type} {U : Ultrafilter X} {𝔮 : X → Ideal S.Λ} {𝔭} (L : S.IsLink 𝔭) (h : ∀ s ∉ 𝔭, ∀ᶠ x in U, s ∉ 𝔮 x)
    (H : ∀ᶠ x in U, (𝔮 x).IsPrime ∧ 𝔭 ≤ 𝔮 x ∧ ∀ w ∈ S, ¬ S.Collides (𝔮 x) w) : ∀ᶠ x in U, S.IsLink (𝔮 x) := by
  have := L.prime
  let r (g : F.G) (η : S.homs ℤ_[p]) : Fin 3 → S.Λ := ![S.zetaMul η, S.zetaMul (F.dε * η.1), algebraMap _ _ (η.1 g)]
  suffices ∀ᶠ x in U, ∀ i : Fin 2, ∀ y : (Fin 3 → S.Λ) × F.G, (∀ η, y.1 ⬝ᵥ r y.2 η ∈ 𝔮 x) → y.1 i.castSucc ∈ 𝔮 x by
    filter_upwards [this, H] with x K ⟨pr, l, f⟩
    exact ⟨⟨pr, l L.p_mem, f, l L.zeta_mem⟩, l L.zeta'_mem, fun a b c g e =>
      Fin.forall_fin_two.1 fun i => K i (![a, b, c], g) fun η => by simpa [r, add_assoc] using e η η.2⟩
  refine eventually_all.2 fun i => by_contra fun c => ?_
  obtain ⟨y, hy⟩ := skolem.1 ((Ultrafilter.eventually_not.2 c).mono fun _ => not_forall.1)
  obtain ⟨g, -, hg⟩ := isCompact_univ.ultrafilter_le_nhds (U.map fun x => (y x).2) (by simp)
  obtain ⟨s, hs, t, K⟩ := exists_comb 𝔭 (r g) i.castSucc fun x e => (Fin.forall_fin_two (p := fun i => x i.castSucc ∈ 𝔭)).2
    (L.smooth (x 0) (x 1) (x 2) g fun η m => by simpa [r, dotProduct, Fin.sum_univ_three] using e ⟨η, m⟩) i
  have (η : t) : ∀ᶠ x in U, dist (η.1.1 (y x).2) (η.1.1 g) < 1 := hg (Metric.tendsto_nhds.1 ((S.mem_homs_padic.1 η.1.2).2.1.tendsto g) 1 one_pos)
  obtain ⟨x, ⟨⟨pr, l, -⟩, hs⟩, hy, d⟩ := ((H.and (h s hs)).and (hy.and (eventually_all.2 this))).exists
  refine hy fun e => (pr.2 (K _ l _ fun η => ?_)).resolve_left hs
  obtain ⟨u, hu⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 ((dist_eq_norm _ _).ge.trans_lt (d η))
  convert sub_mem (e η) ((𝔮 x).mul_mem_left ((y x).1 2 * algebraMap _ _ u) (l L.p_mem)) using 1
  simp [r, dotProduct, Fin.sum_univ_three, eq_add_of_sub_eq hu]; ring

theorem Seeded.seeds_open (h : Seeded n b S) : ∃ s ∉ I0 n b S, ∀ z : Point (Y n b S), I0 n b S ≤ z.ker → s ∉ z.ker → z.IsSeed := by
  obtain ⟨z, hz⟩ := exists_point h.isPrime_I0
  have sd := h.seed z hz
  choose y hy using fun P : {P : Ideal (Y n b S) // P.IsPrime ∧ I0 n b S ≤ P} => exists_point P.2.1
  have y0 P : I0 n b S ≤ (y P).ker := P.2.2.trans (hy P).ge
  suffices ∀ᶠ P in ⨅ s : z.ker.primeCompl, 𝓟 {P | s.1 ∉ (y P).ker}, (y P).IsSeed by
    obtain ⟨s, -, H⟩ := (hasBasis_iInf_principal fun s s' : z.ker.primeCompl =>
      ⟨s * s', fun _ => mt (Ideal.mul_mem_right _ _), fun _ => mt (Ideal.mul_mem_left _ _)⟩).eventually_iff.1 this
    exact ⟨s, fun a => s.2 (hz.ge a), fun x l a => (@H ⟨x.ker, inferInstance, l⟩ fun c => a ((hy _).le c)).of_le h.toOk l (hy ⟨x.ker, inferInstance, l⟩).ge⟩
  refine mem_iff_ultrafilter.2 fun U hU => ?_
  have u s (hs : s ∉ z.ker) : ∀ᶠ P in U, s ∉ (y P).ker := le_principal_iff.1 (le_iInf_iff.1 hU ⟨s, hs⟩)
  have u0 : ∀ s ∉ z.specialFibrePrime, ∀ᶠ P in U, s ∉ (y P).specialFibrePrime := Ideal.Quotient.mk_surjective.forall.2 fun s hs =>
    (u s (mt (Ideal.mem_map_of_mem _) hs)).mono fun P => mt (Ideal.mem_quotient_iff_mem (y0 P)).1
  have A : ∀ᶠ P in U, ∀ v : S.primes, (y P).pt.Apart v := by
    refine eventually_all.2 fun v => eventually_all.2 fun I => eventually_all.2 fun I' => eventually_all.2 fun c =>
      Ultrafilter.eventually_imp.2 fun H => .of_forall fun _ => sd.apart v v.2 I I' c fun g d e => ?_
    simp only [Point.pt, GPt.δ_map, ← _root_.map_prod, ← RingHom.sub_mem_ker_iff] at H ⊢
    exact by_contra fun c => let ⟨_, a, c⟩ := (H.and (u _ c)).exists; c (a g d e)
  have R : ∀ᶠ P in U, ∀ I, (y P).Contributes I → ∀ u v, I u = I v := eventually_all.2 fun I => Ultrafilter.eventually_imp.2 fun H =>
    .of_forall fun _ => sd.regular I ⟨H.exists.choose_spec.1, fun _ m => by_contra fun c => let ⟨_, a, c⟩ := (H.and (u0 _ c)).exists; c (a.2 m)⟩
  have Z : ∀ᶠ P in U, ∀ a c, Pos (y P) a c := eventually_all.2 fun a => eventually_all.2 fun c => by
    obtain ⟨L, N⟩ := seed_iff.1 ⟨sd.seed, sd.chain⟩ a c
    refine .and (eventually_all.2 fun e => ?_) (eventually_all.2 fun e => u0 _ (N e))
    refine eventually_link (L e) (fun s hs => u0 _ hs) (A.mono fun P A => ⟨(spots_prime (y0 P) a c).1, spots_mono (hz.trans_le (y0 P)) a c, fun w m C => ?_⟩)
    have := Finset.singleton_inj.1 (A ⟨_, S.prime_mem_primes.2 m⟩ {a} {c} rfl fun g d _ => by simpa [δ_eq_χ (y0 P)] using (collides_spots (y0 P) w).1 C g d)
    omega
  filter_upwards [A, R, Z] with P A R Z
  exact ⟨y0 P, (seed_iff.2 Z).1, (seed_iff.2 Z).2, fun v m => A ⟨v, m⟩, R⟩

end ArtinAllFields.Gal
