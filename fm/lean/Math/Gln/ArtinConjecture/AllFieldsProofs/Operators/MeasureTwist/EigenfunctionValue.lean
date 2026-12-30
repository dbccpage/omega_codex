import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.TwoMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.CentralActionTwist
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)


variable (N) in
theorem val_K (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [PComplete p O]
    [Algebra (Z2 p) O] [Module.Finite (Z2 p) O] (ι : O →+* ℂ_[p]) (hi : Function.Injective ι) (hι : IsPoint ι)
    (hz : ∀ z : Z2 p, ι (algebraMap _ O z) = ((z : PadicAlgCl p) : ℂ_[p])) (ϰ : (Z2 p)ˣ →* ℂ_[p]ˣ) {D : Type} [Fintype D]
    (h : D → GL (Fin N) K → O) (hh : ∀ d, IsCc (h d)) (hs : ∀ d, support (h d) ⊆ cpt K N) (w : D → ℂ_[p])
    (hw : ∀ d, ∃ n, 0 < n ∧ w d ^ n = 1) (Φ : GL (Fin N) K → (triv N).End K ℂ_[p]) (hΦ : IsCc Φ)
    (hneb : ∀ z k, (ϰ z : ℂ_[p]) • Φ (cen N F z * k) = Φ k) (hc : ∀ k, ∑ d, w d * ι (h d k) = coef (triv N) Φ k) :
    ∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn s (triv N) y.1.χ → ∀ α, dilate (y.1.n / 2 : ℕ) (tf F (triv N) s y.1.χ Φ) α =
      (vecs F N).u s ϰ y.1.n y.1.χ * ∑ d, w d * E.val ι (mu F s S O (fun g => algebraMap O (E.𝔸 O) (h d g)) α) y.2 := by
  classical
  have le1 : ∀ {R : Type} [CommRing R] [IsLocalRing R] (κ : R →+* ℂ_[p]), IsPoint κ → ∀ x, ‖κ x‖ ≤ 1 := by
    intro R _ _ κ hκ x
    obtain ⟨M, ρ, -, -, hM⟩ := hκ
    by_contra hx
    push Not at hx
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hx
    have := hM 0 (x ^ n) (by simp)
    simp only [map_pow, norm_pow, pow_zero, mul_one] at this
    exact absurd this (not_le.2 hn)
  have lt1 : ∀ x ∈ maximalIdeal O, ‖ι x‖ < 1 := by
    intro x hx
    obtain ⟨M, ρ, ρ0, ρ1, hM⟩ := hι
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (|M| + 1) by positivity) ρ1
    have k0 : k ≠ 0 := by
      rintro rfl
      simp only [pow_zero] at hk
      rw [lt_div_iff₀ (by positivity)] at hk
      linarith [abs_nonneg M]
    have a := hM k (x ^ k) (Ideal.pow_mem_pow hx k)
    simp only [map_pow, norm_pow] at a
    have b : M * ρ ^ k < 1 := by
      calc M * ρ ^ k ≤ |M| * ρ ^ k := mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)
        _ ≤ |M| * (1 / (|M| + 1)) := mul_le_mul_of_nonneg_left hk.le (abs_nonneg M)
        _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) k0).1 (a.trans_lt b)
  have alg : ∀ x : ℂ_[p], IsIntegral (PadicAlgCl p) x → ∃ y : PadicAlgCl p, algebraMap (PadicAlgCl p) ℂ_[p] y = x := fun x hx =>
    minpoly.mem_range_of_degree_eq_one (PadicAlgCl p) x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hx))
  have inO : ∀ x : O, ∃ y : PadicAlgCl p, algebraMap (PadicAlgCl p) ℂ_[p] y = ι x := by
    intro x
    obtain ⟨P, hP, hx⟩ := Algebra.IsIntegral.isIntegral (R := Z2 p) x
    refine alg _ ⟨P.map (Z2 p).subtype, hP.map _, ?_⟩
    have e : (algebraMap (PadicAlgCl p) ℂ_[p]).comp (Z2 p).subtype = ι.comp (algebraMap (Z2 p) O) := RingHom.ext fun z => (hz z).symm
    rw [Polynomial.eval₂_map, e, ← Polynomial.hom_eval₂, hx, map_zero]
  have inW : ∀ d, ∃ y : PadicAlgCl p, algebraMap (PadicAlgCl p) ℂ_[p] y = w d ∧ ‖y‖ ≤ 1 := by
    intro d
    obtain ⟨n, n0, hn⟩ := hw d
    obtain ⟨y, hy⟩ := alg (w d) ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 n0.ne', by simp [hn]⟩
    refine ⟨y, hy, le_of_eq ?_⟩
    have : y ^ n = 1 := (algebraMap (PadicAlgCl p) ℂ_[p]).injective (by rw [map_pow, hy, hn, map_one])
    exact (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, this⟩).norm_eq_one
  obtain ⟨s0, hs0⟩ := Module.Finite.fg_top (R := Z2 p) (M := O)
  choose yO hyO using inO
  choose yW hyW using inW
  obtain ⟨Λ, _, _, _, _, _, _, ι₁, hι₁, inj₁, z₁, mem₁⟩ := LocalMeasure.exists_ring (s0.image yO ∪ Finset.univ.image yW)
  have nO : ∀ x, ‖yO x‖ ≤ 1 := fun x => by rw [← norm_algebraMap' ℂ_[p] (yO x), hyO]; exact le1 ι hι x
  have rO : ∀ x : O, ι x ∈ ι₁.range := by
    let Msub : Submodule (Z2 p) O :=
      { carrier := {x | ι x ∈ ι₁.range}
        add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, map_add] at *; exact add_mem ha hb
        zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact zero_mem _
        smul_mem' := fun c x hx => by
          simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul] at *
          refine mul_mem ?_ hx
          rw [hz c]; exact ⟨algebraMap _ Λ c, z₁ c⟩ }
    have : Submodule.span (Z2 p) (s0 : Set O) ≤ Msub := Submodule.span_le.2 fun x hx => by
      show ι x ∈ ι₁.range
      rw [← hyO]; exact mem₁ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)) (nO x)
    intro x; exact this (hs0.symm ▸ Submodule.mem_top : x ∈ Submodule.span (Z2 p) (s0 : Set O))
  have rW : ∀ d, w d ∈ ι₁.range := fun d => by
    rw [← (hyW d).1]; exact mem₁ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ d))) (hyW d).2
  let e := RingEquiv.ofBijective ι₁.rangeRestrict ⟨fun a b h => inj₁ (congrArg Subtype.val h), ι₁.rangeRestrict_surjective⟩
  let j : O →+* Λ := e.symm.toRingHom.comp (ι.codRestrict ι₁.range rO)
  have hj1 : ∀ x, ι₁ (j x) = ι x := fun x => congrArg Subtype.val (e.apply_symm_apply (ι.codRestrict ι₁.range rO x))
  let w' : D → Λ := fun d => e.symm ⟨w d, rW d⟩
  have hw' : ∀ d, ι₁ (w' d) = w d := fun d => congrArg Subtype.val (e.apply_symm_apply ⟨w d, rW d⟩)
  have jloc : IsLocalHom j := ⟨fun a u => by
    by_contra na
    obtain ⟨b, hb⟩ := u.exists_right_inv
    have h1 : ι a * ι₁ b = 1 := by rw [← hj1, ← map_mul, hb, map_one]
    have := congrArg norm h1
    rw [norm_mul, norm_one] at this
    have a1 := lt1 a ((mem_maximalIdeal _).2 na)
    have b1 := le1 ι₁ hι₁ b
    nlinarith [norm_nonneg (ι a), norm_nonneg (ι₁ b)]⟩
  have hjz : ∀ z : Z2 p, j (algebraMap _ O z) = algebraMap _ Λ z := fun z => inj₁ (by rw [hj1, hz, z₁]; rfl)
  have hjι : ι₁.comp j = ι := RingHom.ext hj1
  have sd : ∀ d, ArtinAllFields.Cx.Lc.IsSch (cpt K N) (h d) := fun d => ⟨(hh d).smooth, (hh d).compact, hs d⟩
  have sj : ∀ d, ArtinAllFields.Cx.Lc.IsSch (cpt K N) fun k => j (h d k) := fun d => (sd d).comp j (map_zero j)
  let f' : GL (Fin N) K → Λ := fun k => ∑ d, w' d * j (h d k)
  have sf' : ArtinAllFields.Cx.Lc.IsSch (cpt K N) f' := ArtinAllFields.Cx.Lc.IsSch.sum fun d _ => (sd d).comp (fun v => w' d * j v) (by simp)
  have val := ((vecs F N).isVectors S Λ).value s ⟨f', LocalMeasure.mem_lat_triv.2 sf'⟩ ℂ_[p] ι₁ hι₁ (fun z => z₁ z) ϰ Unit (fun _ => 1) (fun _ => Φ) (fun _ => hΦ)
    (fun _ => hneb) (fun k => by
      simp only [f', map_sum, map_mul, hw', hj1, Finset.univ_unique, Finset.sum_singleton, smul_eq_mul, mul_one]; exact hc k)
  have meq : ∀ d α, mu F s S O (fun g => algebraMap O (E.𝔸 O) (h d g)) α = (vecs F N).a S O s ⟨h d, LocalMeasure.mem_lat_triv.2 (sd d)⟩ α := by
    intro d α
    rw [mu, ← (isMeas F s N S O).eq]
    exact adic_eq_integ ((isMeas F s N S O).dist α) (((sd d).mono (Set.subset_univ _)).comp (algebraMap O (E.𝔸 O)) (map_zero _))
  have lin : ∀ α, (vecs F N).a S Λ s ⟨f', LocalMeasure.mem_lat_triv.2 sf'⟩ α =
      ∑ d, algebraMap Λ (E.𝔸 Λ) (w' d) * Edge.map E.isHom_id j ((vecs F N).a S O s ⟨h d, LocalMeasure.mem_lat_triv.2 (sd d)⟩ α) := by
    intro α
    have ef : (⟨f', LocalMeasure.mem_lat_triv.2 sf'⟩ : lat K Λ (triv N)) = ∑ d, w' d • (⟨_, LocalMeasure.mem_lat_triv.2 (sj d)⟩ : lat K Λ (triv N)) := by
      ext k; simp [f', Finset.sum_apply]
    rw [ef, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_smul, Pi.smul_apply, Algebra.smul_def]
    congr 1
    exact ((vecs F N).map S S E.isHom_id (fun _ _ => rfl) j hjz s ⟨h d, LocalMeasure.mem_lat_triv.2 (sd d)⟩ _ (fun _ => rfl) α).symm
  have nul : ∀ d, ∃ c m, ∀ α, ((vecs F N).a S O s ⟨h d, LocalMeasure.mem_lat_triv.2 (sd d)⟩ α).Over c m := fun d =>
    (((vecs F N).isVectors S O).null s _).elim fun c hc => hc.bdd.elim fun m hm => ⟨c, m, hm⟩
  choose cd md hcm using nul
  have ov : ∀ d α, ((vecs F N).a S O s ⟨h d, LocalMeasure.mem_lat_triv.2 (sd d)⟩ α).Over (Finset.univ.sup cd) (Finset.univ.sup md) := fun d α =>
    (hcm d α).mono (Finset.le_sup (Finset.mem_univ d)) (Finset.le_sup (Finset.mem_univ d))
  obtain ⟨n, hn⟩ := Edge.over_map j E.isHom_id
  have ea : ∀ a : Λ, algebraMap Λ (E.𝔸 Λ) a = algebraMap (ArtinSoluble.Iwasawa Λ G) (E.𝔸 Λ) (algebraMap Λ (ArtinSoluble.Iwasawa Λ G) a) := fun a => by
    exact IsScalarTower.algebraMap_apply _ _ _ a
  filter_upwards [val, (CharacterCase.PluckerOverconvergence.far_snd S).eventually ((E.eventually_conv hι₁ (n * (Finset.univ.sup cd + 1))).and
    (E.val_map_uniform hι₁ E.isHom_id j (Finset.univ.sup cd)))] with y hv ⟨cv, vmap⟩ pos α
  have h1 := hv pos α
  simp only [Finset.univ_unique, Finset.sum_singleton, smul_eq_mul, mul_one] at h1
  rw [h1, lin α]
  congr 1
  have ovx : ∀ d, (algebraMap Λ (E.𝔸 Λ) (w' d) * Edge.map E.isHom_id j ((vecs F N).a S O s ⟨h d, LocalMeasure.mem_lat_triv.2 (sd d)⟩ α)).Over
      (n * (Finset.univ.sup cd + 1)) (0 + n * Finset.univ.sup md) := fun d => by
    rw [ea]; exact Bdry.Over.mul (Bdry.over_algebraMap _) (hn _ _ _ (ov d α))
  refine (Bdry.Conv.val_sum cv _ fun d _ => ovx d).trans (Finset.sum_congr rfl fun d _ => ?_)
  have hm := hn _ _ _ (ov d α)
  refine (Bdry.Conv.val_mul cv (m := 0) (by rw [ea]; exact Bdry.over_algebraMap _) hm).trans ?_
  rw [meq d α]
  congr 1
  · rw [ea]; exact (Bdry.Conv.val_algebraMap cv _).trans ((ev_algebraMap ι₁ (w' d) y.2).trans (hw' d))
  · refine (vmap _ _ (ov d α)).trans ?_
    rw [hjι]
    rfl

end ArtinAllFieldsProofs.CentralActionTwist
