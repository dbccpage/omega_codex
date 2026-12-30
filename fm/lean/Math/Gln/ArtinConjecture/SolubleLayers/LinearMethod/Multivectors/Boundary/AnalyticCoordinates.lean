import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HolomorphicPolynomials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Sections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.UniversalCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VectorBundleRank
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnits
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Multivectors.AnalyticCoordinates
open Chars Blk
open P (padicLogarithm)
variable {p : ℕ} [Fact p.Prime]

theorem card_cmType (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K] (t) : (cmType K t).card = Module.finrank ℚ_[p] K / 2 := by
  classical
  obtain ⟨w, hw⟩ := deg_surjective (p := p) 1
  have le (t) : (cmType K t).card ≤ (cmType K !t).card := Finset.card_le_card_of_injOn (gal w).toAlgHom.comp (fun σ h => by
    obtain ⟨v, hv⟩ := exists_weil_emb σ
    have := side_eq (σ := (gal w).toAlgHom.comp σ) (w := w * v) fun x => by rw [map_mul]; exact congrArg (gal w) (hv x)
    simpa [cmType, this, side_eq hv, hw] using h) fun σ _ τ _ h => AlgHom.ext fun x => (gal w).injective congr($h x)
  have e := (cmType K t).card_add_card_compl
  rw [show (cmType K t)ᶜ = cmType K !t by ext; simp [cmType, Bool.eq_not], AlgHom.card] at e
  have a := le t; have b := le !t
  rw [Bool.not_not] at b; omega

open Vec.CoefficientExtension₂ in
theorem exists_forms {V G : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [CommGroup G] [TopologicalSpace G]
    [IsFiniteZpModule p G] {loc : ∀ v, (K v)ˣ →ₜ* G} (full : Full loc) : ∃ c : (Σ v, Emb p (K v)) → G →₀ ℂ_[p],
    (LinearIndependent ℂ_[p] fun i => logForm (c i)) ∧ ∀ v σ χ, logForm (c ⟨v, σ⟩) χ = wt (χ.comp (loc v)) σ := by
  classical
  choose c c1 c2 using fun v (σ : Emb p (K v)) => exists_logForm_wt ℂ_[p] ((isOpen_U (K v)).mem_nhds (one_mem (U (K v)))) σ
  refine ⟨fun i => (c i.1 i.2).mapDomain (loc i.1), Fintype.linearIndependent_iff.2 fun a h ⟨v, τ⟩ => ?_, fun v σ χ => by rw [c2, logForm_comp]⟩
  suffices ∃ χ : Chars G ℂ_[p], ∀ i : Σ v, Emb p (K v), logForm (c i.1 i.2) (χ.comp (loc i.1)) = if i = ⟨v, τ⟩ then 1 else 0 from
    this.elim fun χ k => by simpa [← logForm_comp, k] using congrFun h χ
  have := zpFinite p (K v)
  obtain ⟨π, hπ⟩ := exists_retract p (K v)
  let b := Module.finBasis ℚ_[p] (K v)
  let l (j) : (K v)ˣ →ₜ* Multiplicative ℚ_[p] := .comp ⟨.mk' (fun u => .ofAdd (b.coord j (padicLogarithm (incl (K v) u : K v))))
    fun _ _ => by rw [padicLog_char_apply_mul p, map_add]; rfl,
    continuous_ofAdd.comp ((b.coord j).continuous_of_finiteDimensional.comp (continuous_padicLog_char p (incl (K v))))⟩ π
  choose L hL using fun j => full (Pi.mulSingle v (l j))
  let T : K v →ₐ[ℚ_[p]] ℂ_[p] := (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp τ
  have hT : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨χ, hχ⟩ := Chars.exists_char_padicLog_eq (p := p) (l := fun g => T (∑ j, (L j g).toAdd • b j))
    (hT.comp (continuous_finset_sum _ fun j _ => (continuous_toAdd.comp (L j).continuous).smul continuous_const))
    fun _ _ => by simp only [map_mul, toAdd_mul, add_smul, Finset.sum_add_distrib, map_add]
  refine ⟨χ, fun ⟨w, σ⟩ => ?_⟩
  obtain rfl | ne := eq_or_ne w v
  swap
  · simp [logForm, (hχ _).1, hL, ne]
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  rw [← wt_char, c2]
  refine Finsupp.sum_congr fun u m => congrArg _ ((hχ (loc w u)).1.trans
    (.trans (congrArg T ?_) ((HasLog.of_lt p (c1 w σ u m).1).padicLog_map T hT).symm))
  simp only [hL, Pi.mulSingle_eq_same]
  exact (b.sum_repr (padicLogarithm (incl (K w) (π u) : K w))).trans (by rw [hπ ⟨u, (c1 w σ u m).1⟩]; rfl)

theorem exists_res (C A : Type) [Field C] [IsAlgClosed C] [CommRing A] [Algebra C A] [FiniteDimensional C A] [IsLocalRing A] :
    ∃ (r : A →ₐ[C] C) (n : ℕ), ∀ a, (algebraMap C A (r a) - a) ^ n = 0 := by
  have := IsArtinianRing.of_finite C A
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hn
  have r : A →ₐ[C] C := (IsAlgClosed.lift (R := C)).comp (Ideal.Quotient.mkₐ C (IsLocalRing.maximalIdeal A))
  exact ⟨r, n, fun a => hn.le (Ideal.pow_mem_pow ((IsLocalRing.mem_maximalIdeal _).2 fun h => (h.map r).ne_zero (by simp)) n)⟩

theorem det_smul_mem {R N ι : Type} [CommRing R] [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι] {S : Submodule R N} {s : ι → N}
    (D : Matrix ι ι R) (h : ∀ i, ∑ j, D i j • s j ∈ S) (a : ι → R) : D.det • ∑ j, a j • s j ∈ S := by
  have e : Matrix.vecMul (Matrix.vecMul a D.adjugate) D = D.det • a := by simp [Matrix.adjugate_mul, Matrix.vecMul_smul]
  convert S.sum_smul_mem (t := .univ) (Matrix.vecMul a D.adjugate) fun i _ => h i
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_smul]; exact congr($e j • s j).symm

variable {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {X C A : Type}
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedAlgebra C A] [FiniteDimensional C A] [IsLocalRing A] {M : Submonoid (X → C)} {U : Set X} {δ : X → Kˣ →ₜ* Aˣ}

theorem exists_coords (hp : p ≠ 2) (h : IsFam M U δ) {x} (hx : x ∈ U) (o : Off (δ x)) : ∃ v : Emb p K → H (δ x),
    ∀ b : Emb p K → ∀ y, H (δ y), (∀ σ, IsSec M U (b σ)) → (∀ σ, b σ x = v σ) → ∃ g : X → C, UnifLim M U g ∧ g x ≠ 0 ∧
      ∀ s : ∀ y, H (δ y), IsSec M U s → ∃ a : Emb p K → X → A, (∀ σ, UnifLim M U (a σ)) ∧
        ∀ y ∈ U, algebraMap C A (g y) • s y = ∑ σ, a σ y • b σ y := by
  classical
  obtain ⟨R, η, u⟩ := h.exists_fn ⟨x, hx⟩
  obtain ⟨N, g, s, d, e, k⟩ := exists_charts hp η
  obtain ⟨k1, k2⟩ := k A _ _ (u x hx) (R.lin x)
  obtain ⟨i, hi⟩ : ∃ i, IsUnit (R.ev x (g i)) := not_forall_not.1 fun k => (IsLocalRing.maximalIdeal.isMaximal A).ne_top
    (top_unique ((k1.1 o).ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 k))))
  obtain ⟨v, hv⟩ := k2 i hi
  refine ⟨v, fun b hb bx => ?_⟩
  choose β hβ using fun σ => u.exists_cls (hb σ)
  let D := Matrix.of fun σ => d i (β σ)
  have hD : (R.ev x).mapMatrix D = .diagonal fun _ => R.ev x (g i) := Matrix.ext fun σ τ => by
    have := congrArg (u x hx).map (e i (β σ))
    simp only [map_sum, LinearMap.map_smulₛₗ, hβ _ x hx, bx, ← hv] at this
    have := congr(v.repr $this τ)
    rw [v.repr_sum_self, map_smul, v.repr_self, Finsupp.smul_single_one, Finsupp.single_apply] at this
    exact this.symm
  have un : IsUnit (R.ev x (D.det * g i)) := by
    rw [map_mul, RingHom.map_det, hD, Matrix.det_diagonal, Finset.prod_const]; exact (hi.pow _).mul hi
  obtain ⟨r, n, nil⟩ := exists_res C A
  have hg : UnifLim M U fun y => r (R.ev y (D.det * g i)) := (R.hol _).map r.toLinearMap.toContinuousLinearMap
  obtain ⟨γ, hγ⟩ : ∃ γ, ∀ y ∈ U, R.ev y γ = algebraMap C A (r (R.ev y (D.det * g i))) := R.surj (hg.map (algebraMapCLM C A))
  obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow γ (γ - D.det * g i) n
  rw [show (γ - D.det * g i) ^ n = 0 from R.ext fun y k => by rw [map_pow, map_sub, hγ y k, nil, map_zero], sub_zero, sub_sub_cancel] at hq
  refine ⟨_, hg.pow h.bdd n, pow_ne_zero _ (un.map r).ne_zero, fun t ht => ?_⟩
  obtain ⟨c, hc⟩ := u.exists_cls ht
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R.R (v := β) (x := γ ^ n • c)).1 (by
    rw [hq, mul_comm _ q, mul_smul, mul_smul, e]
    exact Submodule.smul_mem _ _ (det_smul_mem D (fun σ => Set.mem_of_eq_of_mem (e i (β σ)).symm
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self σ)))) _))
  exact ⟨_, fun σ => R.hol (a σ), fun y k => by
    simpa only [map_sum, LinearMap.map_smulₛₗ, hβ _ y k, hc y k, map_pow, hγ y k] using congrArg (u y k).map ha.symm⟩

end ArtinSoluble.L.Multivectors.AnalyticCoordinates
