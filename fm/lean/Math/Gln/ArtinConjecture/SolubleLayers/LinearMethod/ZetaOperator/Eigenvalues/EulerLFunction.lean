import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.DirichletSeries
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.SmallLevel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.CuspClasses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Tamagawa
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.ZetaEigenvalues
open Z.K (cob cob_add cob_smul cob_zero cob_apply map_cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  {R δ δ' : Type} [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {S : Set (RamanujanSelberg.Pl K)} {V : GL (Fin N) K →* Matrix δ δ ℂ} {θ : AdelicCochain K N ℂ δ} {f : Z.Form}
open AdelicRules
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

theorem eventually_cpt (a : FiniteAdelicGeneralLinear₂ K N) : ∀ᶠ w in cofinite, cpt w a ∈ RamanujanSelberg.KO w N := by
  have (a : FiniteAdelicGeneralLinear₂ K N) : ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, ∃ m : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers K), m.map (algebraMap _ _) = (cpt w a).val :=
    (eventually_all.2 fun i => eventually_all.2 fun j => (a.val i j).2).mono fun w h => ⟨.of fun i j => ⟨_, h i j⟩, rfl⟩
  filter_upwards [this a, this a⁻¹] with w ⟨m, e⟩ ⟨n, d⟩
  exact ⟨Units.mkOfMulEqOne m n (Matrix.map_injective (f := algebraMap _ (w.adicCompletion K)) Subtype.val_injective <| by
    dsimp only; rw [Matrix.map_mul, e, d, map_inv, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]), Units.ext e⟩

theorem class_sum {H} (hU : IsNeat U) (h : IsClass (IsComplexCochain V U) H θ) (s : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ U)) (st : ∀ u ∈ U, ∀ x, x ∈ s ↔ u • x ∈ s) :
    IsClass (IsComplexCochain V U) H (Cl.hop s Quotient.out 0 θ) := by
  have pres {θ} (h : IsComplexCochain V U θ) : IsComplexCochain V U (Cl.hop s Quotient.out 0 θ) := Cl.isComplexCochain_hop _ _ _ h fun u m t a => by
    simp only [Cl.heckeOperator_apply₂, zero_smul, sub_zero]
    refine Finset.sum_bijective _ (MulAction.bijective u) (st u m) fun x _ => ?_
    obtain ⟨v, e⟩ := QuotientGroup.mk_out_eq_mul U (u • x.out)
    rw [MulAction.Quotient.mk_smul_out] at e
    rw [e, ← mul_assoc, h.right _ v.2, mul_assoc, smul_eq_mul]
  refine ⟨pres h.mem, fun t l => by funext a; simp [Cl.heckeOperator_apply₂, h.deg t l], by rw [Cl.coboundary_hop_comm, h.closed, LinearMap.map_zero], ?_⟩
  filter_upwards [h.eig, Cl.eventually_jF_mem (hU.isOpen.mem_nhds U.one_mem), s.eventually_all.2 fun x _ => eventually_cpt x.out] with w a b c ϖ u j l
  obtain ⟨n, ζ, m, e⟩ := a ϖ u j l
  generalize (RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin N) _) = y, eigen w (H w) j = r at e
  have same {θ} (h : IsComplexCochain V U θ) : Cl.hop s Quotient.out 0 θ = Cl.hop s (fun x => part ({w}ᶜ : Set (RamanujanSelberg.Pl K)) x.out) 0 θ := by
    simp only [Cl.heckeOperator_apply₂, zero_smul, sub_zero]
    refine funext₂ fun t a => Finset.sum_congr rfl fun x m => .symm ?_
    rw [← h.right _ (b _ (c x m)), localEmbedding_cpt_eq_part, mul_assoc, part_comm disjoint_compl_left, part_mul_compl]
  refine ⟨n, _, pres m, ?_⟩
  rw [same m, same h.mem, Cl.coboundary_hop_comm, e]
  refine Function.Commute.iterate_right (fun θ => ?_) n θ
  simp only [Cl.sph_eq, Cl.heckeOperator_apply₂, zero_smul, sub_zero, Finset.sum_sub_distrib, Finset.smul_sum]
  funext t a
  rw [Finset.sum_comm]
  simp only [fun (x : FiniteAdelicGeneralLinear₂ K N) g => (Cl.commute_localEmbedding₃ (w := w) (a := part ({w}ᶜ : Set (RamanujanSelberg.Pl K)) x) (by simp) g).right_comm]

theorem exists_factor {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℂ A] [Module ℂ B] (C : Submodule ℂ A) (cl : A →ₗ[ℂ] B) (ξ : A →ₗ[ℂ] ℂ)
    (h : ∀ x ∈ C, cl x = 0 → ξ x = 0) : ∃ ξ' : B →ₗ[ℂ] ℂ, ∀ x ∈ C, ξ x = ξ' (cl x) := by
  obtain ⟨ξ', e⟩ : ξ ∘ₗ C.subtype ∈ LinearMap.range (cl ∘ₗ C.subtype).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]; exact fun x => h x x.2
  exact ⟨ξ', fun x m => (DFunLike.congr_fun e ⟨x, m⟩).symm⟩

theorem eq_of_half {F G : ℂ → ℂ} (a : Differentiable ℂ F) (b : Differentiable ℂ G) (r : ℝ) {T : Set ℂ} (c : T.Countable)
    (h : ∀ s ∉ T, r < s.re → F s = G s) : F = G := by
  have o : IsOpen {s : ℂ | r < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := r + 1) (fun s _ => a.analyticAt s) (fun s _ => b.analyticAt s) ?_
  filter_upwards [o.mem_nhds (show r < (r + 1 : ℂ).re by simp)] with s m
  exact Set.EqOn.closure (fun s m => h s m.2 m.1) a.continuous b.continuous ((c.dense_compl ℂ).open_subset_closure_inter o m)

theorem field_eq (h : f.G = K.fixingSubgroup) : K = f.K := by
  simpa only [Z.Form.G, InfiniteGalois.fixedField_fixingSubgroup] using congrArg IntermediateField.fixedField h.symm

theorem char_iff {v w} (u : ArtinGalois.Z.Under K v w) (n : ℕ) : (n : 𝓞 K) ∈ w.asIdeal ↔ v.char ∣ n := by
  rw [u, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact v.natCast_mem_iff n

theorem mem_above {v w} (u : ArtinGalois.Z.Under K v w) : v ∈ above p S ↔ w ∉ tame p K \ S := by
  have a : w ∈ tame p K ↔ v.char ≠ p := ((char_iff u p).trans (Nat.prime_dvd_prime_iff_eq v.char_prime Fact.out)).not
  have b (x) : ArtinGalois.Z.Under K v x ↔ x = w := by rw [HeightOneSpectrum.ext_iff, u]; rfl
  simp only [above, Set.mem_setOf, b, exists_eq_right, Set.mem_diff, a]; tauto

theorem isFinPl_above (h : f.G = K.fixingSubgroup) (fin : S.Finite) : Z.IsFinitePlaceSet f.G (above p S) := by
  obtain rfl := field_eq h
  refine ⟨fun g m v => ?_, ((fin.biUnion fun w _ => (Ideal.absNorm w.asIdeal).divisors.finite_toSet).insert p).subset ?_⟩
  · rw [mem_above (w := f.pl v) rfl, mem_above (v := g • v) (w := f.pl (g • v)) rfl, show f.pl (g • v) = f.pl v from (Z.PartialLFunctionIdentity.place_eq_iff_exists_smul₃.2 ⟨g, m, rfl⟩).symm]; exact id
  · rintro _ ⟨v, e | ⟨w, m, u⟩, rfl⟩
    exacts [.inl e, .inr (Set.mem_biUnion m (Nat.mem_divisors.2 ⟨(char_iff u _).1 (Ideal.absNorm_mem _), Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot⟩))]

theorem hasProd_bracket (h : f.G = K.fixingSubgroup) {G} (b : f.IsBracket (above p S) ∅ G) : ∃ c : ℝ, ∀ s : ℂ, c < s.re →
    HasProd (fun w : ↥(tame p K \ S) => ((eulerAt K f w).eval ((Ideal.absNorm w.1.asIdeal : ℂ) ^ (-s)))⁻¹) (G s) := by
  obtain rfl := field_eq h
  refine b.2.imp fun c k s l => ?_
  obtain ⟨L, a, e⟩ := k s l
  have onto : Function.Surjective f.pl := fun v => ⟨⟨_, (WeilDeligneTheory.ptV f.K v).max⟩, HeightOneSpectrum.ext (WeilDeligneTheory.ptV f.K v).ov⟩
  have : (f.pl '' above p S)ᶜ = tame p f.K \ S := by
    rw [show above p S = f.pl ⁻¹' (tame p f.K \ S)ᶜ from Set.ext fun v => mem_above (w := f.pl v) rfl, onto.image_preimage, compl_compl]
  rw [← this, e, Set.image_empty, finprod_mem_empty, mul_one, Cl.eulerAt_self]
  simp only [Z.PartialLFunctionIdentity.q_eq] at a
  exact a

theorem hasZeta_of_tendsto {H : Type} [AddCommGroup H] [Module ℂ H] {ρ : Representation ℂ (FiniteAdelicGeneralLinear₂ K N) H} {cl : AdelicCochain K N ℂ δ →ₗ[ℂ] H}
    (hU : IsNeat U) (le : ∀ u ∈ U, ∀ w, cpt w u ∈ RamanujanSelberg.KO w N) (ker : ∀ η, IsClass (IsComplexCochain V U) (eulerAt K f) η → (cl η = 0 ↔ Exact (IsComplexCochain V U) η))
    (hθ : IsClass (IsComplexCochain V U) (eulerAt K f) θ) (smul : ∀ x, cl (fun t a => θ t (a * x)) = ρ x (cl θ)) (hG : f.G = K.fixingSubgroup)
    {G} (br : f.IsBracket (above p S) ∅ G) {Ψ c : FiniteAdelicGeneralLinear₂ K N → ℂ} (kc : HasCompactSupport c) (sc : U ≤ stab c) (q : RamanujanSelberg.Pl K)
    (ne : cl θ ≠ 0 → ∀ w ∈ tame p K \ S, eulerAt K f w ≠ 0)
    (lim : cl θ ≠ 0 → ∀ (ξ : H →ₗ[ℂ] ℂ) (s z : ℂ), HasSum (fun d : DoubleCoset.Quotient (U : Set (FiniteAdelicGeneralLinear₂ K N)) U => (adet d.out : ℂ) ^ s * Ψ d.out *
        ξ (∑ᶠ (x : FiniteAdelicGeneralLinear₂ K N ⧸ U) (_ : DoubleCoset.mk U U x.out = d), ρ x.out (cl θ))) z →
      Tendsto (fun T : Finset ↥(tame p K \ S) => (∏ w ∈ T, (eulerAt K f w).eval ((Ideal.absNorm w.1.asIdeal : ℂ) ^ (-s))) * z) atTop
        (𝓝 ((eulerAt K f q).reverse.eval ((Ideal.absNorm q.asIdeal : ℂ) ^ (s - 1)) / (eulerAt K f q).leadingCoeff *
          ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ U, (adet x.out : ℂ) ^ s * c x.out * ξ (ρ x.out (cl θ))))) :
    HasZeta V U Ψ θ ((DualHeckeEulerFactor q (eulerAt K f q) * G 0) • fun t a => ∑ᶠ y : FiniteAdelicGeneralLinear₂ K N ⧸ U, c y.out • θ t (a * y.out)) := by
  classical
  intro ξ hξ F r dF sum
  obtain ⟨ξ', e⟩ := exists_factor (Cl.classes V (eulerAt K f) hU.isOpen le) cl ξ fun η m z => by
    obtain ⟨ζ, k, rfl⟩ := (ker η m).1 z; exact hξ ζ k
  have key (s : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ U)) (st : ∀ u ∈ U, ∀ x, x ∈ s ↔ u • x ∈ s) : ξ (fun t a => ∑ x ∈ s, θ t (a * x.out)) = ξ' (∑ x ∈ s, ρ x.out (cl θ)) := by
    have := e _ (class_sum hU hθ s st)
    simp only [Cl.heckeOperator_apply₂, zero_smul, sub_zero] at this
    simpa only [← smul, ← map_sum cl, Finset.sum_fn] using this
  have out (u : FiniteAdelicGeneralLinear₂ K N) (x : FiniteAdelicGeneralLinear₂ K N ⧸ U) : ∃ v : U, (u • x).out = u * x.out * v := by
    rw [← MulAction.Quotient.mk_smul_out]; exact QuotientGroup.mk_out_eq_mul U _
  have fin (d) : {x : FiniteAdelicGeneralLinear₂ K N ⧸ U | DoubleCoset.mk U U x.out = d}.Finite := by
    have := QuotientGroup.discreteTopology hU.isOpen
    refine (hU.compact.image ((QuotientGroup.continuous_mk (N := U)).comp (continuous_mul_const d.out))).finite_of_discrete.subset fun x e => ?_
    obtain ⟨u, m, v, n, e⟩ := (DoubleCoset.eq ..).1 (d.out_eq.trans e.symm)
    exact ⟨u, m, by rw [← x.out_eq', e]; exact (QuotientGroup.mk_mul_of_mem _ n).symm⟩
  have term (d) : ξ (fun t a => ∑ᶠ (x : FiniteAdelicGeneralLinear₂ K N ⧸ U) (_ : DoubleCoset.mk U U x.out = d), θ t (a * x.out)) =
      ξ' (∑ᶠ (x : FiniteAdelicGeneralLinear₂ K N ⧸ U) (_ : DoubleCoset.mk U U x.out = d), ρ x.out (cl θ)) := by
    have {A : Type} [AddCommMonoid A] (g : FiniteAdelicGeneralLinear₂ K N ⧸ U → A) : ∑ᶠ (x : FiniteAdelicGeneralLinear₂ K N ⧸ U) (_ : DoubleCoset.mk U U x.out = d), g x = _ := finsum_mem_eq_finite_toFinset_sum g (fin d)
    simp only [this]
    refine key _ fun u m x => ?_
    obtain ⟨v, e⟩ := out u x
    have : DoubleCoset.mk U U x.out = DoubleCoset.mk U U (u • x).out := (DoubleCoset.eq ..).2 ⟨u, m, v, v.2, e⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf, this]
  simp only [term] at sum
  obtain ⟨I, hI⟩ := (finite_out hU kc).exists_finset
  have sI {A : Type} [AddCommGroup A] [Module ℂ A] (g : FiniteAdelicGeneralLinear₂ K N ⧸ U → A) : ∑ᶠ y, c y.out • g y = ∑ y ∈ I, c y.out • g y :=
    finsum_eq_sum_of_support_subset _ fun y n => (hI y).2 (left_ne_zero_of_smul n)
  have rhs : ξ (fun t a => ∑ᶠ y : FiniteAdelicGeneralLinear₂ K N ⧸ U, c y.out • θ t (a * y.out)) = ∑ y ∈ I, c y.out • ξ' (ρ y.out (cl θ)) := by
    rw [show (fun t a => ∑ᶠ y : FiniteAdelicGeneralLinear₂ K N ⧸ U, c y.out • θ t (a * y.out)) = ∑ y ∈ I, c y.out • fun t a => θ t (a * y.out) by
      funext t a; simp only [sI, Finset.sum_apply, Pi.smul_apply], map_sum]
    have (g : FiniteAdelicGeneralLinear₂ K N ⧸ U → ℂ) : ∑ y ∈ I, c y.out • g y = ∑ z ∈ I.image (c ·.out), z • ∑ y ∈ I with c y.out = z, g y :=
      (Finset.sum_image' _ fun z _ => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun y m => by rw [(Finset.mem_filter.1 m).2]).symm
    simp only [ξ.map_smul, this, ← map_sum, Finset.sum_fn]
    simp only [Finset.sum_fn] at key
    refine Finset.sum_congr rfl fun z _ => congrArg _ (key _ fun u m x => ?_)
    obtain ⟨v, e⟩ := out u x
    simp only [Finset.mem_filter, hI, Set.mem_setOf, e, sc v.2 _, sc m _]
  rw [ξ.map_smul, rhs]
  by_cases z : cl θ = 0
  · simp only [z, map_zero, finsum_zero, mul_zero] at sum
    rw [eq_of_half dF (differentiable_const 0) r Set.countable_empty fun s _ l => (sum s l).unique hasSum_zero]; simp [z]
  obtain ⟨r', pr⟩ := hasProd_bracket hG br
  have q0 (w : RamanujanSelberg.Pl K) : (Ideal.absNorm w.asIdeal : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  have a0 (a : FiniteAdelicGeneralLinear₂ K N) : (adet a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 <|
    finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) fun w => norm_ne_zero_iff.2 (cpt w a).det.ne_zero
  have : Countable (RamanujanSelberg.Pl K) := Set.countable_univ_iff.1 <| (Set.countable_iUnion fun n => ((Ideal.finite_setOf_absNorm_eq (S := 𝓞 K) n).countable.preimage
    (f := HeightOneSpectrum.asIdeal) fun _ _ => HeightOneSpectrum.ext)).mono fun w _ => by exact Set.mem_iUnion.2 ⟨_, rfl⟩
  have cnt (w : ↥(tame p K \ S)) : {s : ℂ | (eulerAt K f w).eval ((Ideal.absNorm w.1.asIdeal : ℂ) ^ (-s)) = 0}.Countable := by
    simp only [Complex.cpow_def_of_ne_zero (q0 _)]
    refine (Polynomial.finite_setOf_isRoot (ne z w w.2)).countable.preimage_cexp.preimage ((mul_right_injective₀ fun e => ?_).comp neg_injective)
    have := Complex.exp_log (q0 w)
    rw [e, Complex.exp_zero] at this
    exact w.1.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 (mod_cast this.symm))
  rw [eq_of_half dF (br.1.fun_mul ((((eulerAt K f q).reverse.differentiable.comp ((differentiable_id.sub_const 1).const_cpow (.inl (q0 q)))).div_const
    (eulerAt K f q).leadingCoeff).fun_mul (Differentiable.fun_sum (u := I) fun x _ => ((differentiable_id.const_cpow (.inl (a0 x.out))).mul_const (c x.out)).mul_const
      (ξ' (ρ x.out (cl θ)))))) (max r r') (Set.countable_iUnion cnt) fun s n l => ?_]
  · simp only [Function.comp_apply, id, zero_sub, Complex.cpow_neg_one, Complex.cpow_zero, one_mul, smul_eq_mul, DualHeckeEulerFactor]; ring
  have := Tendsto.mul (pr s (max_lt_iff.1 l).2) (lim z ξ' s _ (sum s (max_lt_iff.1 l).1))
  rw [finsum_eq_sum_of_support_subset (s := I) _ fun y n => (hI y).2 (right_ne_zero_of_mul (left_ne_zero_of_mul n))] at this
  refine tendsto_const_nhds_iff.1 (this.congr fun T => ?_)
  rw [Finset.prod_inv_distrib]
  exact inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.2 fun w _ e => n (Set.mem_iUnion.2 ⟨w, e⟩)) _

variable {X : Frame Q K 𝒦} {𝒱 : Weight N} {s : Bool} {χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ} {f' : Z.Form}

theorem isBracket (crit : X.IsCrit s 𝒱 χ f f') (fin : S.Finite) : f'.IsBracket (above p S) ∅ (f'.bracket (above p S) ∅) :=
  isBracket_of_critical (fun g => by simp only [Set.mem_setOf, em_conj]; rw [em_conj, side_conjEmbedding]; cases s <;> simp)
    (critical (w := ws X χ) (fun σ => crit.crit σ.1 σ.2) crit.wt') (isFinPl_above crit.wt'.1 fin)

theorem hasZeta_std (crit : X.IsCrit s 𝒱 χ f f') (A : Aux p K) (hU : IsNeat U) (std : Level.IsStd p (⟨U, hU, 1⟩ : Level K N ℂ Unit) A.S 1)
    {θ} (hθ : IsClass (IsComplexCochain (complexTwistedRep X.emb 𝒱 (ws X χ)) U) (eulerAt K f') θ) {c : FiniteAdelicGeneralLinear₂ K N → ℂ} (kc : HasCompactSupport c) (sc : U ≤ stab c)
    (supp : ∀ x, c x ≠ 0 → part (tame p K \ A.S) x ∈ U) :
    HasZeta (complexTwistedRep X.emb 𝒱 (ws X χ)) U (fun a => c (part (tame p K \ A.S)ᶜ a) * outside p A.S A.q' a.val) θ
      ((DualHeckeEulerFactor A.q' (eulerAt K f' A.q') * f'.bracket (above p A.S) ∅ 0) • fun t a => ∑ᶠ y : FiniteAdelicGeneralLinear₂ K N ⧸ U, c y.out • θ t (a * y.out)) := by
  have : IsTotallyComplex K := ⟨fun w => InfinitePlace.isComplex_iff.2 fun e => by
    have := side_conjEmbedding X (X.emb.symm w.embedding)
    rw [cj, Equiv.apply_symm_apply, ComplexEmbedding.isReal_iff.1 e] at this
    simp at this⟩
  obtain rfl := field_eq crit.wt'.1
  obtain rfl : N = f'.f.n := crit.wt'.2.1.symm
  obtain ⟨C⟩ := cuspClasses f' _ X.emb 𝒱 (ws X χ) crit.wt'
  have h := hθ
  rw [Cl.eulerAt_self] at h
  have inv : ∀ u ∈ U, C.ρ u (C.cl θ) = C.cl θ := (C.image U hU).le ⟨θ, h, rfl⟩
  have sph (n w) (m : w ∈ tame p f'.K \ A.S) := C.sph w (C.cl θ) n fun g k => inv _ <| by
    obtain ⟨u, e, -⟩ := std.full _ (Cl.localEmbedding_mem_KO_iff.2 k)
    have := std.prod {w} _ u.2
    rwa [e, ← localEmbedding_cpt_eq_part, cpt_part, if_pos m, component_localEmbedding₃] at this
  refine hasZeta_of_tendsto hU std.le ?_ hθ (C.smul U hU θ h) rfl (isBracket crit A.finite) kc sc _ ?_ ?_ <;> rw [Cl.eulerAt_self]
  · exact C.ker U hU
  · exact fun n w m => Polynomial.ne_zero_of_natDegree_gt (f'.odd.pos.trans_eq (sph n w m).1.symm)
  · exact fun n ξ _ _ => tendsto_euler C.ρ A hU std inv _ (sph n) kc (fun _ m => sc m) supp ξ

end ArtinSoluble.L.Op.ZetaEigenvalues
