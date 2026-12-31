import Gln.Functoriality.SmallRank.Statements.SatoTate.SatakeClasses
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.GradedRingOfWords
import Gln.Functoriality.SmallRank.Lattices.LatticeTheorem.LevelInduction
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts.SatakeUnitModulus
variable {n : ℕ}

theorem exists_torusPoint_eq_of_norm_eq_one (x : Fin n → ℂˣ) (hx : ∀ i, ‖(x i : ℂ)‖ = 1) : ∃ t : T n, tc t = x := by
  refine ⟨fun i => ((Complex.arg (x i : ℂ) / (2 * Real.pi) : ℝ) : UnitAddCircle),
    funext fun i => Units.ext ?_⟩
  simp only [tc, Circle.toUnits_apply, Units.val_mk0, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have : (2 * Real.pi / 1 * (Complex.arg (x i : ℂ) / (2 * Real.pi)) : ℝ) = Complex.arg (x i) := by
    field_simp
  rw [this]
  have h := Complex.norm_mul_exp_arg_mul_I (x i : ℂ)
  rw [hx i] at h; simpa using h

section
variable {R B ι : Type} [CommRing R] {D : Dat R B} (L : Loc D n ι) (p : ι)

def HasUnitaryParameters (e : B) : Prop := ∀ z ∈ L.ψ p e, ‖z‖ = 1

theorem unitModulus_step {a c e : B} (h : D.b.repr (D.b a * D.b c) e ≠ 0) (ha : HasUnitaryParameters L p a) (hc : HasUnitaryParameters L p c) :
    HasUnitaryParameters L p e := by
  intro z hz
  have hm : z ∈ CyclicBaseChange.tn (L.ψ p a) (L.ψ p c) := by
    rw [L.mul p a c, Finsupp.sum]
    refine Multiset.mem_sum.2 ⟨e, Finsupp.mem_support_iff.2 h, ?_⟩
    have h0 : (D.b.repr (D.b a * D.b c) e).toNat ≠ 0 := by
      have := D.pos a c e; omega
    exact (Multiset.mem_nsmul_of_ne_zero h0).2 hz
  obtain ⟨x, hx, hxy⟩ := Multiset.mem_bind.1 hm
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hxy
  rw [norm_mul, ha x hx, hc y hy, one_mul]

def HasUnitaryParameterSupport (x : R) : Prop := ∀ e, D.b.repr x e ≠ 0 → HasUnitaryParameters L p e

theorem ss_mul_basis_of_hasUnitaryParameters {x : R} (hx : HasUnitaryParameterSupport L p x) {c : B} (hc : HasUnitaryParameters L p c) : HasUnitaryParameterSupport L p (x * D.b c) := by
  intro e he
  have hx' : x = ∑ a ∈ (D.b.repr x).support, D.b.repr x a • D.b a := by
    conv_lhs => rw [← D.b.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hx', Finset.sum_mul] at he
  simp only [smul_mul_assoc, map_sum, map_zsmul, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul] at he
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact unitModulus_step L p (right_ne_zero_of_mul hne) (hx a (Finsupp.mem_support_iff.1 ha)) hc

theorem parameterSupport_one : HasUnitaryParameterSupport L p 1 := by
  intro e he
  rw [← D.bo, D.b.repr_self, Finsupp.single_apply] at he
  split_ifs at he with h
  · subst h; intro z hz; rw [L.one p] at hz; simp at hz; simp [hz]
  · exact absurd rfl he

theorem unitModulus_pi : HasUnitaryParameters L p L.π := by
  intro z hz
  rw [L.ψπ p] at hz
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hz
  exact L.unit p i

theorem unitModulus_dpi : HasUnitaryParameters L p (D.d L.π) := by
  intro z hz
  rw [L.dual p] at hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [Complex.norm_conj]; exact unitModulus_pi L p y hy

theorem absSqSum_all (i j : ℕ) : HasUnitaryParameterSupport L p (D.π ^ i * D.θ D.π ^ j) := by
  have h1 : ∀ i, HasUnitaryParameterSupport L p (D.π ^ i) := by
    intro i
    induction i with
    | zero => simpa using parameterSupport_one L p
    | succ i ih => rw [pow_succ, L.hπ]; rw [L.hπ] at ih; exact ss_mul_basis_of_hasUnitaryParameters L p ih (unitModulus_pi L p)
  induction j with
  | zero => simpa using h1 i
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, L.hπ, D.θb]; rw [L.hπ, D.θb] at ih
    exact ss_mul_basis_of_hasUnitaryParameters L p ih (unitModulus_dpi L p)

theorem unitModulus_all (e : B) : HasUnitaryParameters L p e := by
  obtain ⟨i, j, h⟩ := D.gen e
  exact absSqSum_all L p i j e h.ne'

theorem norm_sum_le_card_of_norm_eq_one (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ = 1) : ‖s.sum‖ ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]; push_cast
    have h2 := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    have ha := h a (Multiset.mem_cons_self a s)
    linarith [norm_add_le a s.sum]

theorem norm_psi (ρ : B) : ‖(L.ψ p ρ).sum‖ ≤ L.rk ρ := by
  have := norm_sum_le_card_of_norm_eq_one _ (unitModulus_all L p ρ); rwa [L.card] at this

end
end SchurFunctorLifts.SatakeUnitModulus
end
end
section
open Filter Topology MeasureTheory Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.SatakeUnitModulus
open CyclicBaseChange.A

variable {n : ℕ} {R B ι : Type} [CommRing R] {D : Dat R B} {q : ι → ℝ}

theorem ev_sheet {f : IntLaurentPolynomialRing n} (hf : HasNonnegCoeffs f) (t : T n) (x : Fin n → ℂˣ) (ht : tc t = x) :
    ev t f = ((weightMultiset₂ f).map fun w => evC x (laurentMonomial₃ w)).sum := by
  rw [evalTorus_eq_evalUnits, ht]
  conv_lhs => rw [eq_sum_monomial_weights hf]
  rw [map_multiset_sum, Multiset.map_map]; rfl

theorem approx (hB : DirichletMeanRules₂) (hq : IsSummableNormSystem q) (h1 : Mean q (fun _ => 1) 1) [Nonempty ι]
    (L : Loc D n ι) (g : Gal D n) (hH : L.Hom g.k) (hA : L.A3 g.k (DirichletDensityOneFilter hB hq))
    (hm : ∀ ρ, L.deg ρ = 0 → Mean q (fun p => (L.ψ p ρ).sum) (if ρ = D.o then 1 else 0))
    (F : Finset B) (hF : ∀ ρ ∈ F, L.deg ρ = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ ν : ProbabilityMeasure (T n), ∀ ρ ∈ F,
      ‖∫ t, ev t (g.k (D.b ρ)) ∂(ν : Measure (T n)) - (if ρ = D.o then 1 else 0)‖ ≤ ε := by
  set G : Set ι := {p | ∃ s : Perm (Fin n), ∀ ρ ∈ F,
    L.ψ p ρ = (weightMultiset₂ (g.k (D.b ρ))).map fun w => evC (L.α p ∘ s) (laurentMonomial₃ w)} with hG
  have hGm : G ∈ DirichletDensityOneFilter hB hq := hA F
  have hun : ∀ p (s : Perm (Fin n)) i, ‖((L.α p ∘ s) i : ℂ)‖ = 1 := fun p s i => L.unit p (s i)
  choose tof htof using fun p (s : Perm (Fin n)) => exists_torusPoint_eq_of_norm_eq_one (L.α p ∘ s) (hun p s)
  let tp : ι → T n := fun p => if h : p ∈ G then tof p h.choose else tof p 1
  have hN : ∀ ρ, HasNonnegCoeffs (g.k (D.b ρ)) := fun ρ => (g.sh.1 ρ).1
  have hmass : ∀ ρ t, ‖ev t (g.k (D.b ρ))‖ ≤ L.rk ρ := fun ρ t => by
    have := norm_ev_le_mass (hN ρ) t; rw [(hH ρ).1] at this; exact_mod_cast this
  have hmean : ∀ ρ ∈ F, Mean q (fun p => ev (tp p) (g.k (D.b ρ))) (if ρ = D.o then 1 else 0) := by
    intro ρ hρ
    refine mean_congr hB hq ((mem_dirichletDensityOneFilter hB hq G).1 hGm) (fun p => norm_psi L p ρ) (fun p => hmass ρ _) ?_
      (hm ρ (hF ρ hρ))
    intro p hp
    have hp' : p ∈ G := Classical.not_not.1 hp
    simp only [tp, dif_pos hp']
    rw [ev_sheet (hN ρ) _ _ (htof p _), ← hp'.choose_spec ρ hρ]
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s ∧ ∀ ρ ∈ F,
      ‖(∑' v, ev (tp v) (g.k (D.b ρ)) * ((q v ^ (-s) : ℝ) : ℂ)) / ((∑' v, q v ^ (-s) : ℝ) : ℂ) -
        (if ρ = D.o then 1 else 0)‖ ≤ ε := by
    refine (eventually_mem_nhdsWithin.mono fun s (hs : s ∈ Set.Ioi (1:ℝ)) => (hs : 1 < s)).and ((Filter.eventually_all_finset F).2 fun ρ hρ => ?_)
    have := (avg h1 (hmean ρ hρ)).eventually (Metric.closedBall_mem_nhds _ hε)
    filter_upwards [this] with s hs
    rwa [dist_eq_norm] at hs
  obtain ⟨s, hs1, hs⟩ := hev.exists
  have hZ : 0 < ∑' v, q v ^ (-s) :=
    (hq.2 s hs1).tsum_pos (fun v => (qpos hq v s).le) (Classical.arbitrary ι) (qpos hq _ s)
  obtain ⟨ν, hν⟩ := dirac_sum tp (fun v => q v ^ (-s) / ∑' v, q v ^ (-s))
    (fun v => div_nonneg (qpos hq v s).le hZ.le)
    (by have := (hq.2 s hs1).hasSum.div_const (∑' v, q v ^ (-s)); rwa [div_self hZ.ne'] at this)
  refine ⟨ν, fun ρ hρ => ?_⟩
  have hi := (hν _ (continuous_ev (g.k (D.b ρ)))).tsum_eq
  rw [← hi]
  convert hs ρ hρ using 3
  rw [← tsum_div_const]
  refine tsum_congr fun v => ?_
  rw [Complex.ofReal_div]; ring

end SchurFunctorLifts.SatakeUnitModulus
end
end
section
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace SchurFunctorLifts

theorem mu : DensityFilterExists := by
  intro hB ι q hq h1
  haveI := SatakeUnitModulus.neBot_Fl_of_mean_one hB hq h1
  refine ⟨SatakeUnitModulus.DirichletDensityOneFilter hB hq, inferInstance, SatakeUnitModulus.mem_dirichletDensityOneFilter hB hq, ?_⟩
  intro n R B _ D L g hH hA hm
  have : Nonempty ι := Filter.NeBot.nonempty (SatakeUnitModulus.DirichletDensityOneFilter hB hq)
  obtain ⟨μ0, hμ0⟩ := SatakeUnitModulus.cluster (B := {ρ : B // L.deg ρ = 0})
    (fun ρ t => ev t (g.k (D.b ρ.1))) (fun ρ => continuous_ev _)
    (fun ρ => if ρ.1 = D.o then 1 else 0) (fun F ε hε => by
      obtain ⟨ν, hν⟩ := SatakeUnitModulus.approx hB hq h1 L g hH hA hm (F.map (Function.Embedding.subtype _))
        (fun ρ hρ => by obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hρ; exact x.2) ε hε
      exact ⟨ν, fun ρ hρ => hν ρ.1 (Finset.mem_map_of_mem _ hρ)⟩)
  obtain ⟨μ, hμp, hμ⟩ := SatakeUnitModulus.avg_circle μ0
  refine ⟨μ, hμp, ?_⟩
  have hint : ∀ x, Integrable (fun t => ev t (g.k x)) μ := fun x =>
    (continuous_ev _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbasis : ∀ ρ, (D.b.repr (D.b ρ) D.o : ℂ) = ∫ t, ev t (g.k (D.b ρ)) ∂μ := by
    intro ρ
    rw [hμ _ (continuous_ev _)]
    have hd := (hH ρ).2
    simp_rw [SatakeUnitModulus.ev_sh _ _ hd, integral_mul_const, SatakeUnitModulus.integral_fourier]
    rw [D.b.repr_self, Finsupp.single_apply]
    by_cases h0 : L.deg ρ = 0
    · simp only [h0, if_true, one_mul]
      rw [show (∫ t, ev t (g.k (D.b ρ)) ∂(μ0 : Measure (T n))) = _ from hμ0 ⟨ρ, h0⟩]
      split_ifs <;> simp
    · have hne : ρ ≠ D.o := fun h => h0 (h ▸ L.degOne₂)
      simp [h0, hne]
  intro x
  have hx : x ∈ Submodule.span ℤ (Set.range D.b) := D.b.span_eq ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨ρ, rfl⟩ := hy; exact hbasis ρ
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, Finsupp.add_apply]
    rw [integral_add (by simpa using hint x) (by simpa using hint y)]
    push_cast; rw [hx, hy]
  | smul c x _ hx =>
    have e1 : (fun t => ev t (g.k (c • x))) = fun t => (c : ℂ) * ev t (g.k x) := by
      funext t; rw [map_zsmul, map_zsmul, zsmul_eq_mul]
    rw [e1, integral_const_mul, ← hx, map_zsmul, Finsupp.smul_apply, smul_eq_mul]; push_cast; ring

end SchurFunctorLifts

end
end
section
open Filter Topology MeasureTheory Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts.TorusMeasureApproximation
open CyclicBaseChange.A

section
variable {n r : ℕ} {R B ι : Type} [CommRing R] {D : Dat R B} (L : BlockLocalParameterData D n r ι) (p : ι)

def HasUnitModulusParameters (e : B) : Prop := ∀ z ∈ L.ψ p e, ‖z‖ = 1

theorem unitModulus_step {a c e : B} (h : D.b.repr (D.b a * D.b c) e ≠ 0) (ha : HasUnitModulusParameters L p a) (hc : HasUnitModulusParameters L p c) :
    HasUnitModulusParameters L p e := by
  intro z hz
  have hm : z ∈ CyclicBaseChange.tn (L.ψ p a) (L.ψ p c) := by
    rw [L.mul p a c, Finsupp.sum]
    refine Multiset.mem_sum.2 ⟨e, Finsupp.mem_support_iff.2 h, ?_⟩
    have h0 : (D.b.repr (D.b a * D.b c) e).toNat ≠ 0 := by
      have := D.pos a c e; omega
    exact (Multiset.mem_nsmul_of_ne_zero h0).2 hz
  obtain ⟨x, hx, hxy⟩ := Multiset.mem_bind.1 hm
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hxy
  rw [norm_mul, ha x hx, hc y hy, one_mul]

def HasUnitModulusParameterSupport (x : R) : Prop := ∀ e, D.b.repr x e ≠ 0 → HasUnitModulusParameters L p e

theorem ss_mul_basis_of_hasUnitModulusParameters {x : R} (hx : HasUnitModulusParameterSupport L p x) {c : B} (hc : HasUnitModulusParameters L p c) : HasUnitModulusParameterSupport L p (x * D.b c) := by
  intro e he
  have hx' : x = ∑ a ∈ (D.b.repr x).support, D.b.repr x a • D.b a := by
    conv_lhs => rw [← D.b.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hx', Finset.sum_mul] at he
  simp only [smul_mul_assoc, map_sum, map_zsmul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul] at he
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact unitModulus_step L p (right_ne_zero_of_mul hne) (hx a (Finsupp.mem_support_iff.1 ha)) hc

theorem unitModulusParameterSupport_sum (f : Fin r → R) (h : ∀ i, HasUnitModulusParameterSupport L p (f i)) : HasUnitModulusParameterSupport L p (∑ i, f i) := by
  intro e he
  simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at he
  obtain ⟨i, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact h i e hne

theorem unitModulusParameterSupport_one : HasUnitModulusParameterSupport L p 1 := by
  intro e he
  rw [← D.bo, D.b.repr_self, Finsupp.single_apply] at he
  split_ifs at he with h
  · subst h; intro z hz; rw [L.one p] at hz; simp at hz; simp [hz]
  · exact absurd rfl he

theorem unitModulus_pi (i : Fin r) : HasUnitModulusParameters L p (L.π i) := by
  intro z hz
  rw [L.ψπ p] at hz
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hz
  exact L.unit p j

theorem unitModulus_dpi (i : Fin r) : HasUnitModulusParameters L p (D.d (L.π i)) := by
  intro z hz
  rw [L.dual p] at hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [Complex.norm_conj]; exact unitModulus_pi L p i y hy

theorem absSqSum_all (i j : ℕ) : HasUnitModulusParameterSupport L p (D.π ^ i * D.θ D.π ^ j) := by
  have h1 : ∀ i, HasUnitModulusParameterSupport L p (D.π ^ i) := by
    intro i
    induction i with
    | zero => simpa using unitModulusParameterSupport_one L p
    | succ i ih =>
      rw [pow_succ]; nth_rw 2 [L.hπ]; rw [Finset.mul_sum]
      exact unitModulusParameterSupport_sum L p _ fun a => ss_mul_basis_of_hasUnitModulusParameters L p ih (unitModulus_pi L p a)
  induction j with
  | zero => simpa using h1 i
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]; nth_rw 3 [L.hπ]
    rw [map_sum, Finset.mul_sum]
    refine unitModulusParameterSupport_sum L p _ fun a => ?_
    rw [D.θb]; exact ss_mul_basis_of_hasUnitModulusParameters L p ih (unitModulus_dpi L p a)

theorem unitModulus_all (e : B) : HasUnitModulusParameters L p e := by
  obtain ⟨i, j, h⟩ := D.gen e
  exact absSqSum_all L p i j e h.ne'

theorem norm_psi (ρ : B) : ‖(L.ψ p ρ).sum‖ ≤ L.rk ρ := by
  have := SatakeUnitModulus.norm_sum_le_card_of_norm_eq_one _ (unitModulus_all L p ρ); rwa [L.card] at this

end

variable {n r : ℕ}

def sh (bk : Fin n → Fin r) (u : T r) (t : T n) : T n := fun j => u (bk j) + t j

theorem continuous_sh (bk : Fin n → Fin r) : Continuous fun p : T n × T r => sh bk p.2 p.1 :=
  continuous_pi fun j => ((continuous_apply (bk j)).comp continuous_snd).add
    ((continuous_apply j).comp continuous_fst)

theorem avg_torus (bk : Fin n → Fin r) (μ0 : ProbabilityMeasure (T n)) :
    ∃ μ : Measure (T n), IsProbabilityMeasure μ ∧ ∀ f : T n → ℂ, Continuous f →
      ∫ x, f x ∂μ = ∫ t, ∫ u, f (sh bk u t) ∂dz r ∂(μ0 : Measure (T n)) := by
  have : IsProbabilityMeasure (dz r) := by unfold dz; infer_instance
  refine ⟨((μ0 : Measure (T n)).prod (dz r)).map (fun p => sh bk p.2 p.1), ?_, fun f hf => ?_⟩
  · exact Measure.isProbabilityMeasure_map (continuous_sh bk).measurable.aemeasurable
  · rw [integral_map (continuous_sh bk).measurable.aemeasurable hf.aestronglyMeasurable]
    exact integral_prod _ ((hf.comp (continuous_sh bk)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem mFourier_blockShift (bk : Fin n → Fin r) (w : W n) (u : T r) (t : T n) :
    UnitAddTorus.mFourier w (sh bk u t) =
      UnitAddTorus.mFourier (blockDegrees bk w) u * UnitAddTorus.mFourier w t := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, blockDegrees, ← SatakeUnitModulus.four_prod']
  have e : ∏ i, ∏ j with bk j = i, fourier (w j) (u i) = ∏ j, fourier (w j) (u (bk j)) := by
    rw [← Finset.prod_fiberwise (g := bk) (f := fun j => fourier (w j) (u (bk j)))]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
  rw [e, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [sh, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem ev_sh (bk : Fin n → Fin r) (f : IntLaurentPolynomialRing n) (d : Fin r → ℤ)
    (hd : ∀ w, f.coeff w ≠ 0 → blockDegrees bk w = d) (u : T r) (t : T n) :
    ev (sh bk u t) f = UnitAddTorus.mFourier d u * ev t f := by
  rw [SatakeUnitModulus.ev_sum, SatakeUnitModulus.ev_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [mFourier_blockShift, hd w (Finsupp.mem_support_iff.1 hw)]; ring

theorem integral_mFourier_eq_ite (d : Fin r → ℤ) :
    ∫ u, UnitAddTorus.mFourier d u ∂dz r = if d = 0 then 1 else 0 := by
  have : (fun u : T r => UnitAddTorus.mFourier d u) = fun u => ∏ i, fourier (d i) (u i) := rfl
  rw [this, dz, integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun i => fun x : UnitAddCircle => fourier (d i) x)]
  simp only [SatakeUnitModulus.integral_fourier]
  by_cases h : d = 0
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

end SchurFunctorLifts.TorusMeasureApproximation
end
end
section
open Filter Topology MeasureTheory Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.TorusMeasureApproximation
open CyclicBaseChange.A SatakeUnitModulus

variable {n r : ℕ} {R B ι : Type} [CommRing R] {D : Dat R B} {q : ι → ℝ}

theorem approx (hB : DirichletMeanRules₂) (hq : IsSummableNormSystem q) (h1 : Mean q (fun _ => 1) 1) [Nonempty ι]
    (𝓕 : Filter ι) (h𝓕 : ∀ A, A ∈ 𝓕 ↔ DirichletDensityZero q Aᶜ)
    (L : BlockLocalParameterData D n r ι) (g : Gal D n) (bk' : Fin n → Fin r) (hH : L.Hom g.k bk') (hA : L.A3 g.k bk' 𝓕)
    (hm : ∀ ρ, L.deg ρ = 0 → Mean q (fun p => (L.ψ p ρ).sum) (if ρ = D.o then 1 else 0))
    (F : Finset B) (hF : ∀ ρ ∈ F, L.deg ρ = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ ν : ProbabilityMeasure (T n), ∀ ρ ∈ F,
      ‖∫ t, ev t (g.k (D.b ρ)) ∂(ν : Measure (T n)) - (if ρ = D.o then 1 else 0)‖ ≤ ε := by
  set G : Set ι := {p | ∃ s : Perm (Fin n), (∀ j, L.bk (s j) = bk' j) ∧ ∀ ρ ∈ F,
    L.ψ p ρ = (weightMultiset₂ (g.k (D.b ρ))).map fun w => evC (L.α p ∘ s) (laurentMonomial₃ w)} with hG
  have hGm : G ∈ 𝓕 := hA F
  have hun : ∀ p (s : Perm (Fin n)) i, ‖((L.α p ∘ s) i : ℂ)‖ = 1 := fun p s i => L.unit p (s i)
  choose tof htof using fun p (s : Perm (Fin n)) => exists_torusPoint_eq_of_norm_eq_one (L.α p ∘ s) (hun p s)
  let tp : ι → T n := fun p => if h : p ∈ G then tof p h.choose else tof p 1
  have hN : ∀ ρ, HasNonnegCoeffs (g.k (D.b ρ)) := fun ρ => (g.sh.1 ρ).1
  have hmass : ∀ ρ t, ‖ev t (g.k (D.b ρ))‖ ≤ L.rk ρ := fun ρ t => by
    have := norm_ev_le_mass (hN ρ) t; rw [((hH.1) ρ).1] at this; exact_mod_cast this
  have hmean : ∀ ρ ∈ F, Mean q (fun p => ev (tp p) (g.k (D.b ρ))) (if ρ = D.o then 1 else 0) := by
    intro ρ hρ
    refine mean_congr hB hq ((h𝓕 G).1 hGm) (fun p => norm_psi L p ρ) (fun p => hmass ρ _) ?_
      (hm ρ (hF ρ hρ))
    intro p hp
    have hp' : p ∈ G := Classical.not_not.1 hp
    simp only [tp, dif_pos hp']
    rw [ev_sheet (hN ρ) _ _ (htof p _), ← hp'.choose_spec.2 ρ hρ]
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s ∧ ∀ ρ ∈ F,
      ‖(∑' v, ev (tp v) (g.k (D.b ρ)) * ((q v ^ (-s) : ℝ) : ℂ)) / ((∑' v, q v ^ (-s) : ℝ) : ℂ) -
        (if ρ = D.o then 1 else 0)‖ ≤ ε := by
    refine (eventually_mem_nhdsWithin.mono fun s (hs : s ∈ Set.Ioi (1:ℝ)) => (hs : 1 < s)).and ((Filter.eventually_all_finset F).2 fun ρ hρ => ?_)
    have := (avg h1 (hmean ρ hρ)).eventually (Metric.closedBall_mem_nhds _ hε)
    filter_upwards [this] with s hs
    rwa [dist_eq_norm] at hs
  obtain ⟨s, hs1, hs⟩ := hev.exists
  have hZ : 0 < ∑' v, q v ^ (-s) :=
    (hq.2 s hs1).tsum_pos (fun v => (qpos hq v s).le) (Classical.arbitrary ι) (qpos hq _ s)
  obtain ⟨ν, hν⟩ := dirac_sum tp (fun v => q v ^ (-s) / ∑' v, q v ^ (-s))
    (fun v => div_nonneg (qpos hq v s).le hZ.le)
    (by have := (hq.2 s hs1).hasSum.div_const (∑' v, q v ^ (-s)); rwa [div_self hZ.ne'] at this)
  refine ⟨ν, fun ρ hρ => ?_⟩
  have hi := (hν _ (continuous_ev (g.k (D.b ρ)))).tsum_eq
  rw [← hi]
  convert hs ρ hρ using 3
  rw [← tsum_div_const]
  refine tsum_congr fun v => ?_
  rw [Complex.ofReal_div]; ring

end SchurFunctorLifts.TorusMeasureApproximation
end
end
section
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace SchurFunctorLifts

theorem muM : MuM := by
  intro hB ι q hq h1 𝓕 h𝓕 n r R B _ D L g bk' hH hA hm
  have hnb := SatakeUnitModulus.neBot_Fl_of_mean_one hB hq h1
  have : Nonempty ι := Filter.NeBot.nonempty (SatakeUnitModulus.DirichletDensityOneFilter hB hq)
  obtain ⟨μ0, hμ0⟩ := SatakeUnitModulus.cluster (B := {ρ : B // L.deg ρ = 0})
    (fun ρ t => ev t (g.k (D.b ρ.1))) (fun ρ => continuous_ev _)
    (fun ρ => if ρ.1 = D.o then 1 else 0) (fun F ε hε => by
      obtain ⟨ν, hν⟩ := TorusMeasureApproximation.approx hB hq h1 𝓕 h𝓕 L g bk' hH hA hm (F.map (Function.Embedding.subtype _))
        (fun ρ hρ => by obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hρ; exact x.2) ε hε
      exact ⟨ν, fun ρ hρ => hν ρ.1 (Finset.mem_map_of_mem _ hρ)⟩)
  obtain ⟨μ, hμp, hμ⟩ := TorusMeasureApproximation.avg_torus bk' μ0
  refine ⟨μ, hμp, ?_⟩
  have hint : ∀ x, Integrable (fun t => ev t (g.k x)) μ := fun x =>
    (continuous_ev _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbasis : ∀ ρ, (D.b.repr (D.b ρ) D.o : ℂ) = ∫ t, ev t (g.k (D.b ρ)) ∂μ := by
    intro ρ
    rw [hμ _ (continuous_ev _)]
    have hd := (hH.1 ρ).2
    simp_rw [TorusMeasureApproximation.ev_sh bk' _ _ hd, integral_mul_const, TorusMeasureApproximation.integral_mFourier_eq_ite]
    rw [D.b.repr_self, Finsupp.single_apply]
    by_cases h0 : L.deg ρ = 0
    · simp only [h0, if_true, one_mul]
      rw [show (∫ t, ev t (g.k (D.b ρ)) ∂(μ0 : Measure (T n))) = _ from hμ0 ⟨ρ, h0⟩]
      split_ifs <;> simp
    · have hne : ρ ≠ D.o := fun h => h0 (h ▸ L.degOne₂)
      simp [h0, hne]
  intro x
  have hx : x ∈ Submodule.span ℤ (Set.range D.b) := D.b.span_eq ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨ρ, rfl⟩ := hy; exact hbasis ρ
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, Finsupp.add_apply]
    rw [integral_add (by simpa using hint x) (by simpa using hint y)]
    push_cast; rw [hx, hy]
  | smul c x _ hx =>
    have e1 : (fun t => ev t (g.k (c • x))) = fun t => (c : ℂ) * ev t (g.k x) := by
      funext t; rw [map_zsmul, map_zsmul, zsmul_eq_mul]
    rw [e1, integral_const_mul, ← hx, map_zsmul, Finsupp.smul_apply, smul_eq_mul]; push_cast; ring

end SchurFunctorLifts

end
end
