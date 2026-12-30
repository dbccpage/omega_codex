import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.CocycleValues.SimplePoles
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.CocycleValues.Jet
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Unfolding
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.Main
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder BigOperators
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.Val
open Z.K
variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ} {G G' : (J → ℂ) → ℂ} {x z : J → ℂ}
  {I Γ : Type} [Group Γ] [MulAction Γ I] {ρ : Γ →* GL J ℂ} {U : I → Set (J → ℂ)} {c : List I → (J → ℂ) → ℂ} {o : Fin d ≃ J}
  {L : Submodule ℤ (J → ℂ)} {χ φ : (J → ℂ) → ℂ} {v : Module.Basis (Fin d) ℂ (J → ℂ)} {m : ℕ}

variable (ρ U L χ φ) in
structure Setting : Prop where
  char : IsChar L χ
  ne : ∃ a ∈ L, χ a ≠ 1
  stable : ∀ γ, ∀ a ∈ L, (ρ γ).val *ᵥ a ∈ L ∧ χ ((ρ γ).val *ᵥ a) = χ a
  per : ∀ a ∈ L, ∀ z, φ (z + a) = χ a * φ z
  fin : ∃ s : Finset (J → ℂ), (∀ x ∈ s, x ∈ tors L ∧ φ x ≠ 0) ∧ ∀ z, φ z ≠ 0 → ∃ x ∈ s, z - x ∈ L
  inv : ∀ γ z, φ ((ρ γ).val *ᵥ z) = φ z
  zero : φ 0 = 0
  free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1
  aff : ∀ i, IsAff L (U i)
  mem : ∀ i, 0 ∈ U i
  smul : ∀ γ i, ∀ z ∈ U i, (ρ γ).val *ᵥ z ∈ U (γ • i)
  cover : ∀ z, (∃ i, z ∈ U i) ↔ φ z = 0

theorem polar_simple (r : ℂ) : Polar o (fun _ => r) (fun j z => (z - x) (o j)) x fun _ => r :=
  ⟨0, fun _ => r, fun i j _ => (1 : Matrix (Fin d) (Fin d) ℂ) i j, 0, fun _ _ => analyticAt_const, fun _ => analyticAt_const, by simp,
    .of_forall fun z => ⟨by simp [one_apply], (congrArg (r * ·) (det_one (n := Fin d))).trans (by simp)⟩⟩

theorem Simple.symbol [Finite I] {r} (h : Simple U o x c r) : ∃ W ∈ 𝓝 x,
    HasSymbol (fun s => {f | AnalyticOnNhd ℂ f (W ∩ meet U s)}) (fun s => W ∩ meet U s) c (fun _ => r) fun j z => (z - x) (o j) := by
  obtain ⟨t, ht, e, he, q⟩ := h
  have M {s f} (h : f ∈ hol x U s) : ∀ᶠ z in 𝓝 x, z ∈ meet U s → AnalyticAt ℂ f z := eventually_nhdsWithin_iff.1 h
  obtain ⟨W, hW, k⟩ := ((eventually_all.2 fun i => (eventually_all.2 fun j => M (ht.1 i j)).and (eventually_nhdsWithin_iff.1 (ht.2 i))).and
    (((List.finite_length_le I d).eventually_all.2 fun s _ => M (he s)).and
      (eventually_all.2 fun v : Fin d → I => eventually_nhdsWithin_iff.1 (q (.ofFn v) (by simp))))).exists_mem
  refine ⟨W, hW, t, e, fun i j z h => ((k z h.1).1 i).1 j h.2, fun i z h => ((k z h.1).1 i).2 h.2,
    fun s l z h => (k z h.1).2.1 s (Nat.le.intro l) h.2, fun v z h => ?_⟩
  rw [← (k z h.1).2.2 v h.2, ← cauchyFantappie_ofFn_eq_det fun i j => t i j z, ← cauchyFantappie_apply]; exact (add_sub_cancel _ _).symm

theorem Setting.atlas (S : Setting ρ U L χ φ) : ∃ A : Atlas ρ I, A.L = L ∧ A.U = U ∧ (∀ z, z ∈ A.Z ↔ φ z ≠ 0) ∧
    ∀ ν ∈ A.kill, ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (G : (J → ℂ) → M), (∀ a ∈ L, ∀ z, G (z + a) = χ a • G z) → conv ν G = 0 := by
  classical
  refine ⟨⟨L, fun γ a h => (S.stable γ a h).1, {z | φ z ≠ 0}, ?_, not_not.2 S.zero,
    (fun a => Finsupp.single 0 (1 - χ a)⁻¹ + .single a ((1 - χ a)⁻¹ * -χ a)) '' L, ?_, ?_, ?_, S.free, U, S.aff, S.mem, S.smul,
    by ext; simp [S.cover]⟩, rfl, rfl, fun _ => Iff.rfl, ?_⟩
  · obtain ⟨s, a, b⟩ := S.fin
    refine ⟨s, fun x h => (a x h).1, Set.Subset.antisymm b fun z ⟨x, h, l⟩ => ?_⟩
    rw [← add_sub_cancel x z]; exact (S.per _ l x).trans_ne (mul_ne_zero (S.char.ne _ l) (a x h).2)
  · rintro _ ⟨a, h, rfl⟩
    exact (Finsupp.supported ℂ ℂ (L : Set (J → ℂ))).add_mem (Finsupp.single_mem_supported ℂ _ L.zero_mem) (Finsupp.single_mem_supported ℂ _ h)
  · rintro γ _ ⟨a, h, rfl⟩
    exact ⟨_, (S.stable γ a h).1, by simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, (S.stable γ a h).2, mulVec_zero]⟩
  · obtain ⟨a, h, n⟩ := S.ne
    refine ⟨_, ⟨a, h, rfl⟩, ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    linear_combination inv_mul_cancel₀ (sub_ne_zero.2 n.symm)
  · rintro _ ⟨a, h, rfl⟩ M _ _ G e
    rw [conv, Finsupp.sum_add_index' (by simp) (by simp [add_smul]), Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    ext z; simp [mul_smul, ← e a h]

theorem Setting.frac {A : Atlas ρ I} (S : Setting ρ U A.L χ φ) (hZ : ∀ z, z ∈ A.Z ↔ φ z ≠ 0) (Q : MvPolynomial J ℂ)
    (k : ∀ ν ∈ A.kill, conv ν (fun l u => φ l * Q.eval u) = 0) : (fun l u => φ l * Q.eval u) ∈ A.fracs := by
  refine Submodule.mem_inf.2 ⟨?_, by simp only [Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]; exact fun ν h => ⟨1, by simpa using k ν h⟩⟩
  clear k
  induction Q using MvPolynomial.induction_on' with
  | add _ _ a b => simp only [map_add, mul_add]; exact add_mem a b
  | monomial e c =>
    obtain ⟨m, m0, h⟩ := S.char.per
    refine Submodule.subset_span ⟨fun l => φ l * c, m, e, 0, m0, fun l a ha => ?_, by simp +contextual [hZ], by simp [MvPolynomial.eval_monomial, mul_assoc]⟩
    have := h 0 a ha
    rw [S.char.add _ (nsmul_mem ha m), mul_eq_right₀ (S.char.ne 0 (zero_mem _))] at this
    simp only [S.per _ (nsmul_mem ha m), this, one_mul]

theorem Setting.push (S : Setting ρ U L χ φ) {γ} (diag : IsDiag v (ρ γ)) (det : (ρ γ).val.det ^ (m + 1) = 1) :
    push (ρ γ) (fun l u => φ l * (∏ σ, u ⬝ᵥ v σ) ^ m) = fun l u => φ l * (∏ σ, u ⬝ᵥ v σ) ^ m := by
  ext l u
  simp only [Z.K.push, LinearMap.coe_mk, AddHom.coe_mk, ← map_inv ρ, S.inv, ← dotProduct_mulVec, diag _, dotProduct_smul, smul_eq_mul,
    Finset.prod_mul_distrib, ← (Unfold.diag diag).1]
  linear_combination φ l * (∏ σ, u ⬝ᵥ v σ) ^ m * det

theorem Setting.compare (S : Setting ρ U L χ φ) (d0 : d ≠ 0) (ne : ∃ l, φ l ≠ 0) (h : IsSimple o ρ U φ c) (per : ∀ s, Per L (c s))
    (diag : ∀ γ, IsDiag v (ρ γ)) (det : ∀ γ, (ρ γ).val.det ^ (m + 1) = 1) {H : I → Matrix J J ℂ} (hH : IsMetric ρ H) :
    ∃ β : List I → ℂ, β [] = 0 ∧ (∀ (γ : Γ) s, β (s.map (γ • ·)) = β s) ∧
      ∀ t : Fin d → I, (∀ a ∈ L, ∀ z, c (.ofFn t) (z + a) = χ a * c (.ofFn t) z) → (-1) ^ d * jet v m (c (.ofFn t)) =
        gauss (fun j => H (t (o.symm j))) (fun l u => φ l * (∏ σ, u ⬝ᵥ v σ) ^ m) + cob β (.ofFn t) := by
  have h := h.av S.char S.stable S.aff S.per per
  obtain ⟨A, rfl, rfl, hZ, kill⟩ := S.atlas
  have fr := S.frac hZ ((∏ σ, ∑ j, .X j * .C (v σ j)) ^ m) fun ν h => kill ν h _ fun a ha z => by ext; simp [S.per a ha, mul_assoc]
  simp only [map_pow, map_prod, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] at fr
  have nb {s z} (h : z ∈ meet A.U s) : ∀ᶠ w in 𝓝 z, w ∈ meet A.U s := s.finite_toSet.eventually_all.2 fun i m => (S.aff i).isOpen.mem_nhds (h i m)
  let D (s) := der (dirs v m) (av A.L χ (c s))
  have cyc (l s z) (hz : z ∈ meet A.U s) : cob (fun t => der l (av A.L χ (c t))) s z = 0 := by
    rw [← (der_cob l fun t k => h.an t z (meet_anti k hz)).2, der_congr l (G' := 0) ((nb hz).mono (h.cyc s)), der_zero]; rfl
  have smul (γ : Γ) (s z) (hz : z ∈ meet A.U s) : D (s.map (γ • ·)) ((ρ γ).val *ᵥ z) = D s z :=
    (congrFun (der_pull (diag γ) (det γ)) z).symm.trans (der_congr _ ((nb hz).mono (h.smul γ s)))
  have add (s a) (ha : a ∈ A.L) : ∀ z, D s (z + a) = χ a • D s z :=
    congrFun ((der_shift _ a).symm.trans ((congrArg _ (funext (S.char.latticeMean_add_period (per s) ha))).trans (der_smul (G := av A.L χ (c s)) _ (χ a))))
  set α : Frac J := fun l u => φ l * (∏ σ, u ⬝ᵥ v σ) ^ m
  have pu (γ) : Z.K.push (ρ γ) α = α := S.push (diag γ) (det γ)
  obtain ⟨f, f1⟩ := Module.Projective.exists_dual_eq_one ℂ (x := α) fun e => by
    obtain ⟨l, ne⟩ := ne
    obtain ⟨u, hu⟩ := (dotProductEquiv ℂ J).surjective v.sumCoords
    have (σ : Fin d) : u ⬝ᵥ v σ = 1 := (LinearMap.congr_fun hu _).trans (v.sumCoords_self_apply σ)
    simpa [α, this, ne] using congrFun₂ e l u
  have hol (r : ℂ) (l) : DolbeaultComparison.IsHol A.U d fun s => der l (r • av A.L χ (c s)) :=
    ⟨fun s _ z hz => analyticAt_iteratedDer l (analyticAt_const.mul (h.an s z hz)), fun s _ z hz => by
      rw [← cob_apply]; simp only [der_smul, cob_smul, Pi.smul_apply, cyc l s z hz, smul_zero]⟩
  have e (r : ℂ) (s) : f.smulRight (D s) (r • α) = r • D s := by simp [f1]
  have all {P : Frac J → Prop} (h : ∀ r : ℂ, P (r • α)) : ∀ β ∈ ℂ ∙ α, P β := by simpa [Submodule.mem_span_singleton]
  have : DolbeaultComparison.IsHolCocycle A o (ℂ ∙ α) fun s => f.smulRight (D s) := by
    refine ⟨(Submodule.span_singleton_le_iff_mem _ _).2 fr, fun γ => all fun r => Submodule.mem_span_singleton.2 ⟨r, by rw [map_smul, pu]⟩,
      all fun r => by simpa only [e, der_smul] using hol r (dirs v m), all fun r s _ a ha => ?_,
      all fun r s _ ν hν => ⟨1, by simp [kill ν hν _ (add s)]⟩, all fun r s _ γ z hz => by simp [pu, smul γ s z hz], all fun r x hx K _ π => ?_⟩
    · obtain ⟨n, n0, one⟩ := S.char.per
      refine (eventually_ge_atTop n).mono fun j l => DolbeaultComparison.mem_nil.2 ⟨1, ?_⟩
      obtain ⟨b, hb⟩ := Nat.dvd_factorial n0.pos l
      have mem := nsmul_mem ha j.factorial
      have one := one 0 _ (nsmul_mem ha b)
      rw [smul_smul, ← hb, S.char.add _ mem, mul_eq_right₀ (S.char.ne 0 (zero_mem _))] at one
      rw [pow_one, LinearMap.sub_apply, sub_eq_zero, e, ← DolbeaultComparison.ind_sh]
      · exact congrArg (DolbeaultComparison.ind _) (funext fun z => congrArg (r • ·) (by simpa only [one, one_smul, sub_add_cancel] using (add s _ mem (z - j.factorial • a)).symm))
      · exact fun z => forall₂_congr fun i _ => (S.aff i).add_mem_iff (neg_mem mem)
    have (l : List (J → ℂ)) : DolbeaultComparison.Poly (fun u => (l.map (u ⬝ᵥ ·)).prod * (r * φ x)) ∧
        DolbeaultComparison.HasRes o (fun i => A.U (π i)) (fun s => der l (r • av A.L χ (c (s.map π)))) x fun u => (l.map (u ⬝ᵥ ·)).prod * (r * φ x) := by
      induction l with
      | cons w l ih => simp only [List.map_cons, List.prod_cons, mul_assoc]; exact ⟨ih.1.mul w, ih.2.deriv o ((hol r l).map π) ih.1 w⟩
      | nil =>
        simp only [List.map_nil, List.prod_nil, one_mul]
        obtain ⟨t, ht, k⟩ := h.pole x ((hZ x).1 hx) K π
        have k := Submodule.smul_mem _ r k; rw [smul_sub, smul_smul] at k
        obtain ⟨W, hW, sym⟩ := Simple.symbol ⟨t, ht, k⟩
        exact ⟨by simpa [Pi.smul_def] using (DolbeaultComparison.Poly.one (J := J)).smul (r * φ x),
          .of_polar o hW analyticAt_const (fun _ => analyticAt_sub_coord _ _) (polar_simple _) sym⟩
    convert (this (dirs v m)).2 using 1
    · simp only [e, der_smul]; rfl
    · ext u; rw [dirs, List.map_map, prod_map_flatten_replicate_finRange]; simp [α]; ring
  obtain ⟨β, hβ, q⟩ := this.compare d0 hH
  refine ⟨(β · α), by simp [hβ.nil], fun γ s => by simpa only [pu] using hβ.smul γ s α, fun t ht => ?_⟩
  rw [← q α (Submodule.mem_span_singleton_self α), LinearMap.smulRight_apply, f1, one_smul, jet_eq, ← S.char.latticeMean_eq_self (per _) ht]

end ArtinSoluble.C.Zeta.EisensteinKronecker.Val
