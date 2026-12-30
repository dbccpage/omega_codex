import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
set_option linter.unusedSectionVars false
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] {F : Model 𝔈 K}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}

theorem site_scale (S : Vec.Site K E) :
    ∃ c : ℚ_[p], ∀ v : Kˣ, ‖(v : K)‖ = 1 → (E.ℓ (S.π v)).toAdd = c * Vec.logNorm (v : K) := by
  obtain ⟨G₀, _, _, _, E₀, S₀, hS⟩ := Vec.exists_isUniv (p := p) K
  obtain ⟨φ, hφ, e⟩ := hS.exists_hom S
  have hD := hS.D_eq
  obtain ⟨s, hs1, hs⟩ := E₀.exists_γ_pow
  have key (a : ℤ_[p]) : (E.ℓ (φ (s (.ofAdd a)))).toAdd = a * (E.ℓ (φ E₀.γ)).toAdd := by
    obtain ⟨s', h1, h'⟩ : ∃ s' : Multiplicative ℤ_[p] →ₜ* Multiplicative ℚ_[p],
        s' (.ofAdd 1) = E.ℓ (φ E₀.γ) ∧ ∀ a : ℤ_[p], (s' (.ofAdd a)).toAdd = a * (E.ℓ (φ E₀.γ)).toAdd :=
      ⟨⟨.mk' (fun a => .ofAdd ((a.toAdd : ℚ_[p]) * (E.ℓ (φ E₀.γ)).toAdd)) fun a b => by simp [add_mul],
        continuous_ofAdd.comp ((continuous_subtype_val.comp continuous_toAdd).mul continuous_const)⟩,
        (one_mul (E.ℓ (φ E₀.γ)).toAdd), fun _ => rfl⟩
    rw [← h']
    exact congrArg Multiplicative.toAdd (Laurent.padicInt_continuousMonoidHom_ext ((E.ℓ.comp φ).comp s) s' ((congrArg (fun g => E.ℓ (φ g)) hs1).trans h1.symm) _)
  refine ⟨(E.ℓ (φ E₀.γ)).toAdd / (E₀.ℓ E₀.γ).toAdd, fun v hv => ?_⟩
  have h0 : (E₀.ℓ E₀.γ).toAdd ≠ 0 := fun h => E₀.ℓ_γ (toAdd_eq_zero.1 h)
  let a : ℤ_[p] := (E₀.ℓ₁ hD (S₀.π v)).toAdd
  have ea : (E₀.ℓ (S₀.π v * (s (.ofAdd a))⁻¹)) = 1 := by
    rw [← toAdd_eq_zero, map_mul, map_inv, toAdd_mul, toAdd_inv, hs, E₀.coe_ℓ₁, div_mul_cancel₀ _ h0, add_neg_cancel]
  have k := toAdd_eq_zero.2 ((hφ.ker _ (hD ▸ trivial)).2 ea)
  rw [map_mul, map_inv, map_mul, map_inv, toAdd_mul, toAdd_inv, add_neg_eq_zero, key, e v hv] at k
  rw [k, E₀.coe_ℓ₁, hS.ℓ_π v hv]
  ring

theorem isPoint_algebraMap_integers_padicComplex : IsPoint (algebraMap (NormalClosureIntegers K) ℂ_[p]) := by
  obtain ⟨ϖ, h⟩ := IsDiscreteValuationRing.exists_irreducible (NormalClosureIntegers K)
  refine ⟨1, ‖ϖ.1‖, norm_nonneg _, not_le.1 fun l => h.not_dvd_one (NormalClosureIntegers.dvd_iff.2 (by simpa using l)), fun k a m => ?_⟩
  rw [h.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, NormalClosureIntegers.dvd_iff] at m
  rw [CritCl.norm_algebraMap_OK]; simpa using m

theorem algebraMap_integers_padicComplex_injective : Function.Injective (algebraMap (NormalClosureIntegers K) ℂ_[p]) :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp Subtype.val_injective

theorem eq_of_eventually_val {x y : E.𝔸 (NormalClosureIntegers K)} (hx : x.IsOver) (hy : y.IsOver)
    (h : ∀ᶠ χ in E.near ℂ_[p], E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) x χ = E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) y χ) : x = y :=
  E.eq_of_val_eq (C := ℂ_[p]) isPoint_algebraMap_integers_padicComplex algebraMap_integers_padicComplex_injective hx hy 1 fun ξ _ =>
    haveI := E.along_neBot (C := ℂ_[p]) (1 * ξ)
    (h.filter_mono (E.along_le _)).frequently

theorem exists_over_ball {R : Type} [NormedCommRing R] (T : Rˣ) (hT : ‖T.1‖ < 1) (c : ℕ) (out : R → E.𝔸 (NormalClosureIntegers K))
    (nul : ∀ (α : Type) (B : α → R), Tendsto B cofinite (𝓝 0) → Bdry.Null c fun a => out (B a))
    (pts : ∀ᶠ χ in E.near ℂ_[p], ∃ φ : R →+* ℂ_[p], ∀ r, E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (out r) χ = φ r) (B : ℝ) :
    ∃ m, ∀ r, ‖r‖ ≤ B → (out r).Over c m := by
  classical
  have ov (r : R) : ∃ m, (out r).Over c m := (nul Unit (fun _ => r) (by simp)).bdd.imp fun m h => h ()
  have io (r : R) : (out r).IsOver := (ov r).elim fun m h => h.isOver
  have out_mul (x y : R) : out (x * y) = out x * out y := eq_of_eventually_val (io _) ((io x).mul (io y)) <| by
    filter_upwards [pts, E.val_mul isPoint_algebraMap_integers_padicComplex (io x) (io y)] with χ ⟨φ, hφ⟩ e
    rw [e, hφ, hφ, hφ, map_mul]
  have out_one : out 1 = 1 := eq_of_eventually_val (io _) (Bdry.over_one (c := 0) (m := 0)).isOver <| by
    filter_upwards [pts, E.val_one (C := ℂ_[p]) (A := ℂ_[p]) (isPoint_algebraMap_integers_padicComplex (K := K))] with χ ⟨φ, hφ⟩ e
    rw [e, hφ, map_one]
  let f : R →* E.𝔸 (NormalClosureIntegers K) := ⟨⟨out, out_one⟩, out_mul⟩
  obtain ⟨m₀, hm₀⟩ := ov T⁻¹.1
  by_contra hne
  push Not at hne
  choose x hx hxo using fun n : ℕ => hne (n * n)
  have lim : Tendsto (fun n => T.1 ^ n * x n) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg T.1) hT).mul_const B
    rw [zero_mul] at h0
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact norm_mul_le_of_le (norm_pow_le' _ hn) (hx n)
  obtain ⟨m, hm⟩ := (nul ℕ _ lim).bdd
  let n := m₀ + m + 1
  refine hxo n ?_
  have h1 := (hm₀.pow n).mul (hm n)
  rw [show out T⁻¹.1 ^ n * out (T.1 ^ n * x n) = out (x n) by
    rw [show out T⁻¹.1 ^ n = out (T⁻¹.1 ^ n) from (map_pow f _ n).symm, ← out_mul, ← mul_assoc, ← mul_pow,
      Units.inv_mul, one_pow, one_mul]] at h1
  refine h1.mono le_rfl ?_
  calc n * m₀ + m ≤ n * m₀ + n * (m + 1) := Nat.add_le_add_left ((Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) _
    _ = n * n := by rw [← mul_add]; rfl

theorem sums_bound {𝔉 : Vec.Frame N F} {j M : ℕ} {ε : ℝ} {u : Vec.Two N F → Kˣ}
    (hs : Vec.OverconvergentProduct.Small 𝔉 j ((p : ℝ)⁻¹ ^ (M * 2)) ε u)
    {R : Type} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [NormOneClass R]
    (ι : NormalClosureIntegers K →+* R) (hι : ∀ z, ‖ι z‖ ≤ 1) (ψ : G →* R) (hψ : ∀ g, ‖ψ g‖ ≤ 1) (T : R)
    (eT : T = ψ (S.π (u (.inl 𝔉.o))) - 1) {t : ℝ} (t0 : 0 < t) (t1 : t < 1)
    (hM : p ^ 3 * (Fintype.card (Vec.Two N F) + 1) < M) (hp : ‖(p : R)‖ ≤ t ^ (M * 2))
    (deep : ∀ g, ‖(E.ℓ g).toAdd‖ ≤ (p : ℝ)⁻¹ ^ (M * 2) * ‖(E.ℓ (S.π (u (.inl 𝔉.o)))).toAdd‖ → ‖ψ g - 1‖ ≤ t ^ (M * 2))
    (κ : (Vec.Two N F →₀ ℕ) → Pole p (Vec.Two N F) → R) (k0 : ∀ m, Loc.Null (κ m))
    (k1 : ∀ m a, ‖κ m a‖ ≤ (t ^ p ^ 3)⁻¹ ^ (Fintype.card (Vec.Two N F) + m.degree))
    {g : (Vec.Two N F →₀ ℕ) → NormalClosureIntegers K} (hg : MahlerCoeffDivisible F g) :
    let A := fun a => ∑' m, Vec.mahlerCoefficient (Vec.centre 𝔉.o T)
      (fun k => ι (g k) * ext0 (fun v => ψ (S.π v)) (Vec.latPt (𝔉.b j) k).det) m * κ m a
    Tendsto A cofinite (𝓝 0) ∧ ∀ a, ‖A a‖ ≤ max t ((t ^ p ^ 3)⁻¹ ^ Fintype.card (Vec.Two N F)) := by
  intro A
  have := Vec.CoefficientExtension₂.ultra K
  have one {v : Kˣ} (h : ‖(v : K) - 1‖ ≤ (p : ℝ)⁻¹) : ‖(v : K)‖ = 1 := Pow.norm_of_sub_one (h.trans_lt (Pow.inv_p_lt p))
  obtain ⟨c, hc⟩ := site_scale (S := S)
  have hm := hs.norm_mahler_centre_mul_le (ψ.comp S.π.toMonoidHom) T (pow_pos t0 M).le (pow_lt_one₀ t0.le t1 (by omega))
    (hp.trans_eq (pow_mul ..)) (fun v _ => hψ (S.π v))
    (fun v a b => (deep (S.π v) (by
      rw [hc v (one a), hc _ (one (hs.near (.inl 𝔉.o))), norm_mul, norm_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left b (norm_nonneg c))).trans_eq (pow_mul ..))
    (by rw [eT, add_sub_cancel]; simp only [MonoidHom.comp_apply, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_coe,
        sub_self, norm_zero]; positivity)
    (g := fun k => ι (g k)) fun m => by
      have e0 := Vec.OverconvergentProduct.map_mahler (algebraMap (NormalClosureIntegers K) ℂ_[p]) 1 g m
      simp only [Pi.one_apply, map_one] at e0
      obtain ⟨z, hz⟩ : (p : NormalClosureIntegers K) ^ m.degree ∣ Vec.mahlerCoefficient 1 g m := by
        rw [NormalClosureIntegers.dvd_iff, ← CritCl.norm_algebraMap_OK (Vec.mahlerCoefficient 1 g m), e0, ← CritCl.norm_algebraMap_OK ((p : NormalClosureIntegers K) ^ m.degree), map_pow, map_natCast,
          norm_pow, Pow.norm_p]
        exact hg m
      have e := Vec.OverconvergentProduct.map_mahler ι 1 g m
      simp only [hz, Pi.one_apply, map_one, map_mul, map_pow, map_natCast] at e
      refine (congrArg norm e).ge.trans ((norm_mul_le_of_le (norm_pow_le _ _) (hι z)).trans ?_)
      rw [mul_one]; gcongr; exact hp.trans (pow_le_pow_of_le_one t0.le t1.le (by omega))
  obtain ⟨A', a0, a1, a2⟩ := Vec.OverconvergentProduct.exists_sum t0 t1
    (x := fun m a => Vec.mahlerCoefficient (Vec.centre 𝔉.o T)
      (fun k => ι (g k) * ext0 (fun v => ψ (S.π v)) (Vec.latPt (𝔉.b j) k).det) m * κ m a)
    (fun m => by simpa only [mul_zero] using (k0 m).const_mul _) fun m e a => (norm_mul_le_of_le (hm m) (k1 m a)).trans <| by
      rw [inv_pow, ← pow_mul, ← pow_mul, mul_inv_le_iff₀ (by positivity), ← pow_add]
      refine pow_le_pow_of_le_one t0.le t1.le ?_
      nlinarith [Nat.mul_le_mul_right m.degree (Nat.add_one_le_iff.2 hM),
        Nat.le_mul_of_pos_right (p ^ 3 * Fintype.card (Vec.Two N F)) (Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff m).1 e))]
  have eA : A = A' := funext fun a => (a1 a).tsum_eq
  refine ⟨eA ▸ a0, fun a => eA ▸ Pow.add_le ((a2 a).trans (le_max_left _ _)) ((le_of_le_of_eq ?_ rfl).trans (le_max_right _ _)) (sub_add_cancel _ _).symm⟩
  refine (norm_mul_le_of_le (hm 0) (k1 0 a)).trans_eq ?_
  simp

end ArtinAllFieldsProofs.AnalyticPairing
