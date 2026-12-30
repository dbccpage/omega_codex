import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.LocalArtinTransport
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField MeasureTheory
noncomputable section
namespace ClassFieldsTheory
section
variable {K : Type} [Field K] [NumberField K]
abbrev RealInfinitePlace₂ (K : Type) [Field K] : Type := {w : InfinitePlace K // w.IsReal}
def Gam (p : Finset (RealInfinitePlace₂ K)) (s : ℂ) : ℂ :=
  Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K * ∏ w : RealInfinitePlace₂ K, Complex.Gammaℝ (s + if w ∈ p then 1 else 0)
def sgn (p : Finset (RealInfinitePlace₂ K)) (x : K) : ℂ := ∏ w ∈ p, (SignType.sign (InfinitePlace.embedding_of_isReal w.2 x) : ℂ)
def Lev (N : ℕ) (Φ : K → ℂ) : Prop := 0 < N ∧ (∀ x, Φ x ≠ 0 → ∃ a : 𝓞 K, (a : K) = N * x) ∧
  ∀ x (a : 𝓞 K), Φ (x + N * a) = Φ x
def FT (N : ℕ) (Φ : K → ℂ) (y : K) : ℂ := if ∀ a : 𝓞 K, eT (N * a * y) = 1 then
  ((√|(discr K : ℝ)| * (N : ℝ) ^ Module.finrank ℚ K)⁻¹ : ℝ) *
    ∑ᶠ x : 𝓞 K ⧸ Ideal.span {(N : 𝓞 K) ^ 2}, Φ (((Quotient.out x : 𝓞 K) : K) / N) *
      (eT (((Quotient.out x : 𝓞 K) : K) / N * y) : ℂ) else 0
def SignedDirichletSeriesTerm (V : Subgroup Kˣ) (p : Finset (RealInfinitePlace₂ K)) (Φ : K → ℂ) (s : ℂ) (q : Kˣ ⧸ V) : ℂ :=
  Φ (q.out : Kˣ) * sgn p ((q.out : Kˣ) : K) * ((|(Algebra.norm ℚ ((q.out : Kˣ) : K) : ℚ)| : ℝ) : ℂ) ^ (-s)
def IntegerUnitsSubgroup (K : Type) [Field K] [NumberField K] : Subgroup Kˣ := (Units.map (algebraMap (𝓞 K) K).toMonoidHom).range
def hc (ω : IdeleGroup₄ K →* ℂˣ) (v : Pl K) : ℂ := if UnrAt ω v then (ω (atI v (ex_pi v).choose) : ℂ) else 0
def lt (c : Pl K → ℂ) (s : ℂ) (x : Pl K × ℕ) : ℂ :=
  c x.1 ^ (x.2 + 1) * (Ideal.absNorm x.1.asIdeal : ℂ) ^ (-((x.2 + 1 : ℂ) * s)) / (x.2 + 1)
def EulerProductLFunction (c : Pl K → ℂ) (s : ℂ) : ℂ := Complex.exp (∑' x, lt c s x)
def odd (ω : IdeleGroup₄ K →* ℂˣ) : Finset (RealInfinitePlace₂ K) := Finset.univ.filter fun w => ω (atR w (-1)) ≠ 1
end
def heckeLocalEpsilon (k : Fld) [NumberField k] (ω : IdeleGroup₄ k →* ℂˣ) (s : ℂ) (v : Pl k) : ℂ :=
  tate (ptV k v) ((ω.comp (atI v) : (ptV k v).Kˣ →* ℂˣ) * E.om (ptV k v) s) (psi (ptV k v)) (sd (ptV k v) (psi (ptV k v)))
def Up (x y : Pt) (a : x.Kˣ) (b : y.Kˣ) : Prop := ∀ f, x.IsExt y f → (b : y.K) = f a
def IsLubinTateSeries (x : Pt) (π a : x.K) (c : PowerSeries x.K) : Prop := (∀ n, Valued.v (c.coeff n) ≤ 1) ∧
  c.coeff 0 = 0 ∧ c.coeff 1 = a ∧
  c.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ x.q : PowerSeries x.K) = PowerSeries.C π * c + c ^ x.q
def ev {l : ℕ} [Fact l.Prime] {x : Pt} (τ : x.K →+* Ql l) (c : PowerSeries x.K) (z : ℂ_[l]) : ℂ_[l] :=
  ∑' n, ((τ (c.coeff n) : Ql l) : ℂ_[l]) * z ^ n
def IsTow {l : ℕ} [Fact l.Prime] {x : Pt} (τ : x.K →+* Ql l) (π : x.K) (t : ℕ → Ql l) : Prop :=
  t 0 = 0 ∧ t 1 ≠ 0 ∧ ∀ n, τ π * t (n + 1) + t (n + 1) ^ x.q = t n

namespace T
def Theta : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ c : ℂ, c ≠ 0 ∧
  ∀ (N : ℕ) (Φ : K → ℂ) (p : Finset (RealInfinitePlace₂ K)) (V : Subgroup Kˣ), Lev N Φ → V ≤ IntegerUnitsSubgroup K → V.relIndex (IntegerUnitsSubgroup K) ≠ 0 →
  (∀ e ∈ V, ∀ x, Φ (e * x) * sgn p (e : K) = Φ x) → ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → Summable (SignedDirichletSeriesTerm V p Φ s) ∧ Summable (SignedDirichletSeriesTerm V p (FT N Φ) s) ∧
      f s = s * (1 - s) * Gam p s * ∑' q, SignedDirichletSeriesTerm V p Φ s q ∧ g s = s * (1 - s) * Gam p s * ∑' q, SignedDirichletSeriesTerm V p (FT N Φ) s q) ∧
    (∀ s, f s = Complex.I ^ p.card * g (1 - s)) ∧
    f 1 = if p = ∅ then c * V.relIndex (IntegerUnitsSubgroup K) * FT N Φ 0 else 0
def LogEulerTermsSummable : Prop := ∀ (K : Type) [Field K] [NumberField K] (c : Pl K → ℂ) (s : ℂ), (∀ v, ‖c v‖ ≤ 1) → 1 < s.re →
  Summable fun x => ‖lt c s x‖
def HeckeFunctionalEquation₃ : Prop := ∀ (k : Fld) [NumberField k] (ω : IdeleGroup₄ k →* ℂˣ), IsOpenKernelHeckeCharacter₃ ω → ∃ f g : ℂ → ℂ,
  Differentiable ℂ f ∧ Differentiable ℂ g ∧
  (∀ s : ℂ, 1 < s.re → f s = s * (1 - s) * Gam (odd ω) s * EulerProductLFunction (hc ω) s ∧
    g s = s * (1 - s) * Gam (odd ω) s * EulerProductLFunction (hc ω⁻¹) s) ∧
  (∀ᶠ S : Finset (Pl k) in Filter.atTop, ∀ s, f s = Complex.I ^ (odd ω).card * (∏ v ∈ S, heckeLocalEpsilon k ω s v) * g (1 - s)) ∧
  (ω ≠ 1 → f 1 = 0) ∧ (ω = 1 → f 1 ≠ 0)
def Brauer0 : Prop := ∀ (Γ : Type) [Group Γ] [Finite Γ] (n : ℕ) (ρ : Γ →* Mat n ℂ),
  ∃ (I : Type) (_ : Fintype I) (m : I → ℤ) (H : I → Subgroup Γ) (χ : ∀ i, H i →* ℂˣ),
    ∀ g, ∑ i, (m i : ℂ) * (SymmetricPowerDeduction.indChar (H i) (χ i) g - SymmetricPowerDeduction.indChar (H i) 1 g) = (ρ g).trace - n
def GlobalTransferIdeles : Prop := ∀ (k L : Fld) [NumberField k] [NumberField L] (h : k ≤ L) (N : Fld), FiniteDimensional ℚ N →
  ∀ (χ : Gal L →* ℂˣ) (χ' : (Gal L).subgroupOf (Gal k) →* ℂˣ) [((Gal L).subgroupOf (Gal k)).FiniteIndex],
  (∀ g : Gal L, (g : G) ∈ Gal N → χ g = 1) → (∀ (g : (Gal L).subgroupOf (Gal k)) (g' : Gal L), ((g : Gal k) : G) = g' → χ' g = χ g') →
  ∀ v (a : (ptV k v).Kˣ) (b : ∀ w, (ptV L w).Kˣ), (∀ w ∈ placesOver₅ h v, Up (ptV k v) (ptV L w) a (b w)) →
    hecke k (MonoidHom.transfer χ') (atI v a) = ∏ w ∈ placesOver₅ h v, hecke L χ (atI w (b w))
def LocalTransferRelation : Prop := ∀ (x : Pt) (I : Type) [Fintype I] (m : I → ℤ) (y : I → Pt) (χ χ' : ∀ i, (y i).Kˣ →* ℂˣ),
  (∀ i, x.IsLocalExtension (y i) ∧ Continuous (χ i) ∧ Continuous (χ' i)) →
  ∑ i, (m i : ℂ) • (induceCharacter x.W (y i).W (chQ (y i) (χ i)) - induceCharacter x.W (y i).W (chQ (y i) (χ' i))) = 0 →
  ∀ (a : x.Kˣ) (b : ∀ i, (y i).Kˣ), (∀ i, Up x (y i) a (b i)) → ∏ i, (χ i (b i) / χ' i (b i)) ^ m i = 1
def Stab : Prop := ∀ (x : Pt) (ψ) (dx : Measure x.K) (α : x.Kˣ →* ℂˣ), GoodPsi x ψ → dx.IsAddHaarMeasure →
  Continuous α → 2 ≤ cond x α →
  (∃ γ : x.Kˣ, ∀ u : x.Kˣ, Valued.v ((u : x.K) - 1) ^ 2 ≤ WithZero.exp (-(cond x α : ℤ)) →
    (α u : ℂ) = ψ (((u : x.K) - 1) / γ)) ∧
  ∀ γ : x.Kˣ, (∀ u : x.Kˣ, Valued.v ((u : x.K) - 1) ^ 2 ≤ WithZero.exp (-(cond x α : ℤ)) →
    (α u : ℂ) = ψ (((u : x.K) - 1) / γ)) → od γ = cond x α + nPsi x ψ ∧
    ∀ χ : x.Kˣ →* ℂˣ, Continuous χ → 2 * cond x χ < cond x α →
      cond x (χ * α) = cond x α ∧ tate x (χ * α) ψ dx = χ γ * tate x α ψ dx
def DelFin : Prop := ∀ (x : Pt) (N : Fld), FiniteDimensional ℚ N → ∃ lam : Pt → ℂ, (∀ y, lam y ≠ 0) ∧
  ∀ (I : Type) [Fintype I] (m : I → ℤ) (y : I → Pt) (χ : ∀ i, (y i).Kˣ →* ℂˣ),
  (∀ i, x.IsLocalExtension (y i) ∧ x.D ⊓ Gal N ≤ (y i).D ∧ ∀ w : (y i).W, (w : G) ∈ Gal N → χ i (weilReciprocityMap (y i) w) = 1) →
  ∑ i, (m i : ℂ) • induceCharacter x.W (y i).W (chQ (y i) (χ i)) = 0 → ∀ s : ℂ,
  ∏ i, (lam (y i) * tate (y i) (χ i * E.om (y i) s) (psi (y i)) (sd (y i) (psi (y i)))) ^ m i = 1
def DelRel : Prop := ∀ (x : Pt) (ψ) (I : Type) [Fintype I] (m : I → ℤ) (y : I → Pt) (χ χ' : ∀ i, (y i).Kˣ →* ℂˣ)
  (ψ' : ∀ i, AddChar (y i).K Circle) (dy : ∀ i, Measure (y i).K), GoodPsi x ψ →
  (∀ i, x.IsLocalExtension (y i) ∧ Continuous (χ i) ∧ Continuous (χ' i) ∧ (∀ b, ψ' i b = ψ (x.tr (y i) b)) ∧
    (dy i).IsAddHaarMeasure) →
  ∑ i, (m i : ℂ) • (induceCharacter x.W (y i).W (chQ (y i) (χ i)) - induceCharacter x.W (y i).W (chQ (y i) (χ' i))) = 0 →
  ∏ i, (tate (y i) (χ i) (ψ' i) (dy i) / tate (y i) (χ' i) (ψ' i) (dy i)) ^ m i = 1
def TateNe : Prop := ∀ (x : Pt) (ψ) (dx : Measure x.K) (χ : x.Kˣ →* ℂˣ), GoodPsi x ψ → dx.IsAddHaarMeasure →
  Continuous χ → tate x χ ψ dx ≠ 0
def LubinTateSeriesExistsUnique : Prop := ∀ (x : Pt) (π a : x.K), x.Unif π → Valued.v a ≤ 1 → ∃! c, IsLubinTateSeries x π a c
def LubinTateSeriesEval : Prop := ∀ (l : ℕ) [Fact l.Prime] (x : Pt) (τ : x.K →+* Ql l) (π a : x.K) (c) (z : ℂ_[l]), Continuous τ →
  x.Unif π → IsLubinTateSeries x π a c → ‖z‖ < 1 → (Summable fun n => ((τ (c.coeff n) : Ql l) : ℂ_[l]) * z ^ n) ∧
    ev τ c ((τ π : Ql l) * z + z ^ x.q) = (τ π : Ql l) * ev τ c z + ev τ c z ^ x.q ∧
    ∀ b d e, IsLubinTateSeries x π b d → IsLubinTateSeries x π (a * b) e → ev τ e z = ev τ c (ev τ d z)
def LubinTateTorsionPoints : Prop := ∀ (l : ℕ) [Fact l.Prime] (x : Pt) (τ : x.K →+* Ql l) (π a b : x.K) (c d) (t : ℕ → Ql l) (n : ℕ),
  Continuous τ → x.Unif π → IsTow τ π t → IsLubinTateSeries x π a c → IsLubinTateSeries x π b d → Valued.v a = 1 → Valued.v b = 1 →
  (ev τ c (t n) = ev τ d (t n) ↔ Valued.v (a - b) ≤ WithZero.exp (-(n : ℤ)))
def Emb {l : ℕ} [Fact l.Prime] (x : Pt) (j : Qb →+* Ql l) (e : x.K →+* Ql l) : Prop :=
  PadicHodge.Ind j x.P ∧ Continuous e ∧ ∀ a : x.k, e (algebraMap x.k x.K a) = j a
def LubinTateAbelian : Prop := ∀ (l : ℕ) [Fact l.Prime] (x : Pt) (j) (e : x.K →+* Ql l) (π : x.Kˣ) (t : ℕ → Ql l) (n : ℕ),
  Emb x j e → x.Unif π → IsTow e π t → ∃ y, x.Ab y ∧ π ∈ x.LocalNormGroup y ∧
    (∀ γ ∈ PadicHodge.localGaloisComap j x.k x.P, PadicHodge.res j γ ∈ y.D ↔ γ (t n) = t n) ∧
    ∀ a c, Valued.v a = 1 → IsLubinTateSeries x π a c → ∃ γ ∈ PadicHodge.localGaloisComap j x.k x.P, ev e c (t n) = (γ (t n) : Ql l)
def LubinTateReciprocity : Prop := ∀ (l : ℕ) [Fact l.Prime] (x : Pt) (j) (e : x.K →+* Ql l) (π : x.K) (t : ℕ → Ql l),
  Emb x j e → x.Unif π → IsTow e π t → ∀ (γ : PadicHodge.Γ l) (w : x.W) (c), (w : G) = PadicHodge.res j γ → (w : G) ∈ LocalInertiaGroup x.k x.P →
    IsLubinTateSeries x π (weilReciprocityMap x w) c → ∀ n, ((γ (t n) : Ql l) : ℂ_[l]) = ev e c (t n)
end T
end ClassFieldsTheory
end
end
section
open scoped NumberField Classical
open WeilDeligneTheory IsDedekindDomain NumberField Filter Topology
noncomputable section
namespace ClassFieldsTheory.A
def el (s : ℝ) : ℝ := -Real.log (s - 1)
lemma densityNormaliser_tendsto_atTop : Tendsto el (𝓝[>] 1) atTop := by
  refine tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ?_)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_sub_right (1 : ℝ)).tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs using sub_pos.2 (show 1 < s from hs)
lemma tendsto_bounded_div_zero_nhdsGT_one {u : ℝ → ℂ} {C : ℝ} (h : ∀ᶠ s in 𝓝[>] (1 : ℝ), ‖u s‖ ≤ C) :
    Tendsto (fun s => u s / (el s : ℂ)) (𝓝[>] 1) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (densityNormaliser_tendsto_atTop.const_div_atTop C)
  filter_upwards [h, densityNormaliser_tendsto_atTop.eventually_gt_atTop 0] with s h1 h2
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h2.le]
  gcongr
lemma log_bdd {u : ℝ → ℂ} {L : ℂ} (hu : ContinuousOn u (Set.Ioi 1)) (hL : L ≠ 0)
    (h : Tendsto (fun s => Complex.exp (u s)) (𝓝[>] 1) (𝓝 L)) : ∃ C, ∀ᶠ s in 𝓝[>] (1 : ℝ), ‖u s‖ ≤ C := by
  have h1 : Tendsto (fun s => Complex.exp (u s) / L) (𝓝[>] 1) (𝓝 1) := by
    simpa [div_self hL] using h.div_const L
  have h2 := (continuousAt_clog (x := 1) (by simp)).tendsto.comp h1
  have h3 := h2.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨b, hb, h4⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (h1.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp)))
  let r : ℝ → ℂ := fun s => u s - Complex.log (Complex.exp (u s) / L)
  have hu' : ContinuousOn u (Set.Ioo 1 b) := hu.mono Set.Ioo_subset_Ioi_self
  have hr : ContinuousOn r (Set.Ioo 1 b) := hu'.sub ((hu'.cexp.div_const L).clog h4)
  have e : ∀ s, Complex.exp (r s) = L := fun s => by
    simp only [r]
    rw [Complex.exp_sub, Complex.exp_log (div_ne_zero (Complex.exp_ne_zero _) hL)]
    field_simp [Complex.exp_ne_zero]
  obtain ⟨s0, h0⟩ := Set.nonempty_Ioo.2 (show 1 < b from hb)
  refine ⟨‖r s0‖ + (‖Complex.log 1‖ + 1), ?_⟩
  filter_upwards [h3, Ioo_mem_nhdsGT hb] with s h5 h6
  rw [Complex.isCoveringMap_exp.constOn_of_comp isPreconnected_Ioo hr
    (fun a _ a' _ => Subtype.ext ((e a).trans (e a').symm)) h0 h6]
  calc ‖u s‖ = ‖r s + Complex.log (Complex.exp (u s) / L)‖ := by simp [r]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl h5.le)

variable {K : Type} [Field K] [NumberField K]
def PrimeNormSeriesSummable (K : Type) [Field K] [NumberField K] : Prop := ∀ s : ℝ, 1 < s → Summable (wtN (K := K) s)
lemma two_le (v : Pl K) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by simp [Ideal.absNorm_eq_zero_iff, v.ne_bot]
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by simp [Ideal.absNorm_eq_one_iff, v.isPrime.ne_top]
  omega
lemma two_le' (v : Pl K) : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast two_le v
lemma wt_anti {s t : ℝ} (h : s ≤ t) (v : Pl K) : wtN t v ≤ wtN s v :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [two_le' v]) (neg_le_neg h)
def Bd (c : Pl K → ℂ) : Prop := ∃ C, ∀ v, ‖c v‖ ≤ C
def PS (c : Pl K → ℂ) (s : ℝ) : ℂ := ∑' v, c v * wtN s v
def Dn (c : Pl K → ℂ) (δ : ℂ) : Prop := Bd c ∧ Tendsto (fun s => PS c s / (el s : ℂ)) (𝓝[>] 1) (𝓝 δ)
variable {c c' : Pl K → ℂ} {δ δ' : ℂ}
lemma nrm_wt (c : Pl K → ℂ) (s v) : ‖c v * wtN s v‖ = ‖c v‖ * wtN s v := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (primeWeight_nonneg₃ s v)]
lemma Bd.sm (h : Bd c) (hS : PrimeNormSeriesSummable K) {s : ℝ} (hs : 1 < s) : Summable fun v => c v * wtN s v := by
  obtain ⟨C, h⟩ := h
  exact .of_norm_bounded ((hS s hs).mul_left C) fun v => by
    rw [nrm_wt]; exact mul_le_mul_of_nonneg_right (h v) (primeWeight_nonneg₃ s v)
lemma Bd.add (h : Bd c) (h' : Bd c') : Bd (c + c') := by
  obtain ⟨C, h⟩ := h; obtain ⟨C', h'⟩ := h'
  exact ⟨C + C', fun v => (norm_add_le _ _).trans (add_le_add (h v) (h' v))⟩
lemma Bd.mul (h : Bd c) (a : ℂ) : Bd fun v => a * c v := by
  obtain ⟨C, h⟩ := h
  exact ⟨‖a‖ * C, fun v => by rw [norm_mul]; gcongr; exact h v⟩
lemma Dn.add (hS : PrimeNormSeriesSummable K) (h : Dn c δ) (h' : Dn c' δ') : Dn (c + c') (δ + δ') := by
  refine ⟨h.1.add h'.1, (h.2.add h'.2).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [PS, Pi.add_apply, add_mul]
  rw [(h.1.sm hS hs).tsum_add (h'.1.sm hS hs), add_div]
lemma Dn.mul (h : Dn c δ) (a : ℂ) : Dn (fun v => a * c v) (a * δ) :=
  ⟨h.1.mul a, (h.2.const_mul a).congr fun s => by simp only [PS, mul_assoc, tsum_mul_left, mul_div_assoc]⟩
lemma dn_small (h : Bd c) (h1 : Summable fun v => ‖c v‖ * wtN 1 v) : Dn c 0 := by
  refine ⟨h, tendsto_bounded_div_zero_nhdsGT_one (C := ∑' v, ‖c v‖ * wtN 1 v) ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine tsum_of_norm_bounded h1.hasSum fun v => ?_
  rw [nrm_wt]; exact mul_le_mul_of_nonneg_left (wt_anti (le_of_lt hs) v) (norm_nonneg _)
lemma dn_zero : Dn (0 : Pl K → ℂ) 0 := dn_small ⟨0, by simp⟩ (by simp [summable_zero])
lemma dn_sum (hS : PrimeNormSeriesSummable K) {I : Type} (T : Finset I) {f : I → Pl K → ℂ} {d : I → ℂ} (h : ∀ i ∈ T, Dn (f i) (d i)) :
    Dn (fun v => ∑ i ∈ T, f i v) (∑ i ∈ T, d i) := by
  induction T using Finset.induction_on with
  | empty => exact dn_zero
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add hS (ih fun j hj => h j (by simp [hj]))
lemma Dn.congr (hS : PrimeNormSeriesSummable K) (h : Dn c δ) (h' : Bd c') (e : ∀ᶠ v in cofinite, c v = c' v) : Dn c' δ := by
  have := h.add hS (dn_small (h'.add (h.1.mul (-1))) (summable_of_hasFiniteSupport
    ((eventually_cofinite.1 e).subset fun v hv e' => hv (by simp [e']))))
  convert this using 1
  · funext v; simp
  · simp
lemma Dn.nonneg (hS : PrimeNormSeriesSummable K) (h : Dn c δ) (h0 : ∀ v, 0 ≤ (c v).re) : 0 ≤ δ.re := by
  refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp h.2) ?_
  filter_upwards [self_mem_nhdsWithin, densityNormaliser_tendsto_atTop.eventually_gt_atTop 0] with s hs h2
  simp only [Function.comp, Complex.div_ofReal_re, PS]
  rw [Complex.re_tsum (h.1.sm hS hs)]
  refine div_nonneg (tsum_nonneg fun v => ?_) h2.le
  simpa using mul_nonneg (h0 v) (primeWeight_nonneg₃ s v)
lemma Dn.le (hS : PrimeNormSeriesSummable K) (h : Dn c δ) (h' : Dn c' δ') (h0 : ∀ᶠ v in cofinite, (c v).re ≤ (c' v).re) :
    δ.re ≤ δ'.re := by
  have h1 := h'.add hS (h.mul (-1))
  have h2 := (h1.congr hS (c' := fun v => if (c v).re ≤ (c' v).re then c' v - c v else 0) ?_
    (h0.mono fun v hv => by simp [hv, sub_eq_add_neg])).nonneg hS fun v => by
      split_ifs with h <;> simp [h]
  · simpa using h2
  · obtain ⟨C, hC⟩ := h1.1
    refine ⟨C, fun v => ?_⟩
    have := hC v
    dsimp only
    split_ifs
    · simpa [sub_eq_add_neg] using this
    · simpa using (norm_nonneg _).trans this
lemma Dn.den (h1 : Dn (fun _ : Pl K => 1) 1) {S : Set (Pl K)} {d : ℝ}
    (h : Dn (fun v => if v ∈ S then 1 else 0) d) : NumberField.Set.HasDirichletDensity S d := by
  have := (Complex.continuous_re.tendsto _).comp (h.2.div h1.2 one_ne_zero)
  simp only [div_one, Complex.ofReal_re] at this
  refine this.congr' ?_
  filter_upwards [densityNormaliser_tendsto_atTop.eventually_gt_atTop 0] with s h2
  have e : (el s : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  simp only [Function.comp, Pi.div_apply, div_div_div_cancel_right₀ e, PS, primeIdealZetaSum_eq_tsum_indicator₂, Set.indicator_univ, one_mul]
  rw [← Complex.ofReal_re (_ / _), Complex.ofReal_div, Complex.ofReal_tsum, Complex.ofReal_tsum]
  congr 3
  funext v
  by_cases hv : v ∈ S <;> simp [hv]
lemma Dn.push {k : Type} [Field k] [NumberField k] (hS : PrimeNormSeriesSummable K) (hk : PrimeNormSeriesSummable k) (h : Dn c δ) (T : Pl k → Finset (Pl K))
    (b : Pl K → Pl k) (hT : ∀ v w, w ∈ T v ↔ b w = v) {n : ℕ} (hn : ∀ v, (T v).card ≤ n)
    (hb : ∀ w, ∃ f, 0 < f ∧ Ideal.absNorm w.asIdeal = Ideal.absNorm (b w).asIdeal ^ f) :
    Dn (fun v => ∑ w ∈ T v with Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal, c w) δ := by
  obtain ⟨C, hC⟩ := h.1
  have C0 : ∀ w, ‖c w‖ ≤ |C| := fun w => (hC w).trans (le_abs_self C)
  let p : Pl K → Prop := fun w => Ideal.absNorm w.asIdeal = Ideal.absNorm (b w).asIdeal
  have fin : ∀ v, Finite (b ⁻¹' {v}) := fun v => ((T v).finite_toSet.subset fun w hw => (hT v w).2 hw).to_subtype
  have ts : ∀ {M : Type} [AddCommMonoid M] [TopologicalSpace M] (g : Pl K → M) v,
      ∑' w : b ⁻¹' {v}, g w = ∑ w ∈ T v, g w := fun g v => by
    rw [show b ⁻¹' {v} = T v from Set.ext fun w => (hT v w).symm, Finset.tsum_subtype']
  have h1 : Dn (fun w => if p w then 0 else c w) 0 := by
    refine dn_small ⟨|C|, fun w => by dsimp only; split_ifs <;> simp [C0]⟩ ?_
    have : Summable fun w => |C| * wtN 2 (b w) := by
      refine .mul_left _ ?_
      rw [← (Equiv.sigmaFiberEquiv b).summable_iff]
      refine (summable_sigma_of_nonneg fun _ => primeWeight_nonneg₃ _ _).2 ⟨fun v => (have : Finite {x // b x = v} := fin v; .of_finite), ?_⟩
      refine .of_nonneg_of_le (fun v => tsum_nonneg fun _ => primeWeight_nonneg₃ _ _) (fun v => ?_)
        ((hk 2 one_lt_two).mul_left (n : ℝ))
      refine (ts (fun w => wtN 2 (b w)) v).trans_le ?_
      rw [Finset.sum_congr rfl fun w hw => congrArg (wtN 2) ((hT v w).1 hw), Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn v) (primeWeight_nonneg₃ _ _)
    refine .of_nonneg_of_le (fun w => mul_nonneg (norm_nonneg _) (primeWeight_nonneg₃ _ _)) (fun w => ?_) this
    split_ifs with hp
    · simpa using mul_nonneg (abs_nonneg C) (primeWeight_nonneg₃ _ _)
    refine mul_le_mul (C0 w) ?_ (primeWeight_nonneg₃ _ _) (abs_nonneg C)
    obtain ⟨f, h0, e⟩ := hb w
    have : 2 ≤ f := by
      by_contra; obtain rfl : f = 1 := by omega
      exact hp (by simpa using e)
    have h2 := two_le' (b w)
    simp only [wtN, e, Nat.cast_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simpa using by exact_mod_cast this)
  have h2 := h.add hS (h1.mul (-1))
  refine ⟨⟨n * |C|, fun v => (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun w _ => C0 w).trans ?_)⟩, ?_⟩
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_filter_le _ _).trans (hn v)) (abs_nonneg C)
  simp only [mul_zero, add_zero] at h2
  refine h2.2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  congr 1
  rw [PS, PS, ← (h2.1.sm hS hs).hasSum.tsum_fiberwise b |>.tsum_eq]
  refine tsum_congr fun v => (ts (fun w => (c w + -1 * if p w then 0 else c w) * (wtN s w : ℂ)) v).trans ?_
  rw [Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain rfl := (hT v w).1 hw
  by_cases hp : p w
  · have : wtN s w = wtN s (b w) := by simp only [wtN]; rw [hp]
    simp [hp, show _ = _ from hp, this]
  · simp [hp, show ¬ _ = _ from hp]
end ClassFieldsTheory.A
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory IsDedekindDomain NumberField Filter Topology
noncomputable section
namespace ClassFieldsTheory.A
variable {K : Type} [Field K] [NumberField K] {c : Pl K → ℂ}
lemma nrm_lt (c : Pl K → ℂ) (s : ℝ) (x : Pl K × ℕ) :
    ‖lt c s x‖ = ‖c x.1‖ ^ (x.2 + 1) * wtN ((x.2 + 1) * s) x.1 / (x.2 + 1) := by
  rw [lt, norm_div, norm_mul, norm_pow, Complex.norm_natCast_cpow_of_pos (by linarith [two_le x.1])]
  congr 1
  · simp [wtN]
  · exact_mod_cast Complex.norm_natCast (x.2 + 1)
lemma lt_zero (c : Pl K → ℂ) (s : ℝ) (v) : lt c s (v, 0) = c v * wtN s v := by
  simp [lt, wtN, Complex.ofReal_cpow]
lemma primeNormSeriesSummable_of_summable_logSeries (h : T.LogEulerTermsSummable) (K : Type) [Field K] [NumberField K] : PrimeNormSeriesSummable K := fun s hs => by
  have := (h K (fun _ => 1) s (by simp) (by simpa using hs)).comp_injective (Prod.mk_left_injective 0)
  refine this.congr fun v => ?_
  simp [nrm_lt]
lemma lt_le (hc : ∀ v, ‖c v‖ ≤ 1) {s t : ℝ} (h : t ≤ s) (x) :
    ‖lt c s x‖ ≤ wtN ((x.2 + 1) * t) x.1 / (x.2 + 1) := by
  rw [nrm_lt]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (mul_le_of_le_one_left (primeWeight_nonneg₃ _ _) (pow_le_one₀ (norm_nonneg _) (hc _))).trans
    (wt_anti (by gcongr) _)
lemma cont_F (h : T.LogEulerTermsSummable) (hc : ∀ v, ‖c v‖ ≤ 1) : ContinuousOn (fun s : ℝ => ∑' x, lt c s x) (Set.Ioi 1) := by
  intro s hs
  obtain ⟨t, h1, h2⟩ := exists_between (show 1 < s from hs)
  refine ContinuousAt.continuousWithinAt (ContinuousOn.continuousAt (s := Set.Ici t) ?_ (Ici_mem_nhds h2))
  refine continuousOn_tsum (fun x => Continuous.continuousOn ?_) (h K (fun _ => 1) t (by simp) (by simpa using h1))
    fun x s hs => (lt_le hc hs x).trans_eq (by simp [nrm_lt])
  have : (Ideal.absNorm x.1.asIdeal : ℂ) ≠ 0 := by have := two_le x.1; norm_cast; omega
  unfold lt
  refine (continuous_const.mul (Continuous.const_cpow (by fun_prop) (.inl this))).div_const _
lemma F_sub (h : T.LogEulerTermsSummable) (hc : ∀ v, ‖c v‖ ≤ 1) : ∃ C, ∀ s : ℝ, 1 < s → ‖∑' x, lt c s x - PS c s‖ ≤ C := by
  have S := summable_mul_of_summable_norm ((primeNormSeriesSummable_of_summable_logSeries h K 2 one_lt_two).norm)
    (summable_geometric_two.mul_left 2).norm
  refine ⟨_, fun s hs => le_of_eq_of_le ?_ (tsum_of_norm_bounded
    (f := fun x => if x.2 = 0 then 0 else lt c s x) S.hasSum ?_)⟩
  · have S1 := (h K c s hc (by simpa using hs)).of_norm
    have e : PS c s = ∑' x, if x.2 = 0 then lt c s x else 0 := by
      rw [← (Prod.mk_left_injective 0).tsum_eq]
      · simp [lt_zero, PS]
      · rintro ⟨v, j⟩ hx
        obtain rfl : j = 0 := by_contra fun hj => hx (by simp [hj])
        exact ⟨v, rfl⟩
    rw [e, ← S1.tsum_sub (S1.norm.of_norm_bounded fun x => by split_ifs <;> simp)]
    congr 2; funext x; split_ifs <;> simp
  · rintro ⟨v, _ | j⟩
    · simpa using primeWeight_nonneg₃ 2 v
    simp only [Nat.succ_ne_zero, if_false]
    refine (lt_le hc hs.le _).trans ((div_le_self (primeWeight_nonneg₃ _ _) (by simp; positivity)).trans ?_)
    have h2 := two_le' v
    simp only [wtN]
    rw [show -((((j + 1 : ℕ) : ℝ) + 1) * 1) = -2 + -(j : ℝ) by push_cast; ring, Real.rpow_add (by linarith),
      Real.rpow_neg (by linarith) j, Real.rpow_natCast, ← inv_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [pow_succ, show ∀ a : ℝ, 2 * (a * (1 / 2)) = a from fun a => by ring, one_div]
    gcongr
lemma continuousAt_gammaReal_of_re_pos {s : ℂ} (hs : 0 < s.re) : ContinuousAt Complex.Gammaℝ s := by
  have := (Complex.differentiable_Gammaℝ_inv.continuous.continuousAt (x := s)).fun_inv₀
    (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs))
  simpa only [inv_inv] using this
lemma gam_one (p : Finset (RealInfinitePlace₂ K)) : ContinuousAt (Gam p) 1 ∧ Gam p 1 ≠ 0 := by
  have e : Complex.Gammaℂ = fun s => Complex.Gammaℝ s * Complex.Gammaℝ (s + 1) :=
    funext fun s => (Complex.Gammaℝ_mul_Gammaℝ_add_one s).symm
  have h : ∀ w, 0 < (1 + if w ∈ p then 1 else 0 : ℂ).re := fun w => by split_ifs <;> simp
  unfold Gam
  rw [e]
  refine ⟨(((continuousAt_gammaReal_of_re_pos (by simp)).mul (ContinuousAt.comp (g := Complex.Gammaℝ) (continuousAt_gammaReal_of_re_pos (by simp)) (by fun_prop))).pow _).mul
    (tendsto_finsetProd _ fun w _ => ContinuousAt.comp (g := Complex.Gammaℝ) (f := fun s => s + _) (continuousAt_gammaReal_of_re_pos (h w))
      (by fun_prop)), mul_ne_zero (pow_ne_zero _ (mul_ne_zero ?_ ?_)) (Finset.prod_ne_zero_iff.2 fun w _ => ?_)⟩ <;>
    apply Complex.Gammaℝ_ne_zero_of_re_pos
  exacts [by simp, by simp, h w]
lemma dn_of (h : T.LogEulerTermsSummable) (hc : ∀ v, ‖c v‖ ≤ 1) {f Γ : ℂ → ℂ} (hf : Differentiable ℂ f) (h1 : ContinuousAt Γ 1)
    (h0 : Γ 1 ≠ 0) (e : ∀ s : ℂ, 1 < s.re → f s = s * (1 - s) * Γ s * EulerProductLFunction c s) :
    ∃ n : ℕ, Dn c (1 - n) ∧ (n = 0 ↔ f 1 ≠ 0) := by
  have T1 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝 1) :=
    (Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds
  have E : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s ∧ Γ s ≠ 0 := Eventually.and self_mem_nhdsWithin (T1.eventually (h1.eventually_ne h0))
  have ne : ∀ s : ℝ, 1 < s → (s : ℂ) ≠ 0 ∧ (s : ℂ) - 1 ≠ 0 := fun s hs =>
    ⟨by norm_cast; linarith, by norm_cast; linarith⟩
  obtain ⟨n, g, ha, g0, hg⟩ := (hf.analyticAt 1).exists_eventuallyEq_pow_smul_nonzero_iff.2 fun hz => by
    obtain ⟨s, ⟨a, b⟩, d⟩ := (E.and (T1.eventually hz)).exists
    rw [e s (by simpa using a)] at d
    have := ne s a
    simp [EulerProductLFunction, b, this.1, sub_eq_zero] at d
    norm_cast at d; linarith
  refine ⟨n, ⟨⟨1, hc⟩, ?_⟩, by rw [hg.self_of_nhds]; simp [g0]⟩
  have cE : ContinuousOn (fun s => (el s : ℂ)) (Set.Ioi 1) := Complex.continuous_ofReal.comp_continuousOn
    (((continuousOn_id.sub continuousOn_const).log fun s hs => (sub_pos.2 (show 1 < s from hs)).ne').neg)
  obtain ⟨C, hC⟩ := log_bdd (u := fun s => ∑' x, lt c s x - (1 - n) * el s) (L := -g 1 / (1 * Γ 1))
    ((cont_F h hc).sub (continuousOn_const.mul cE)) (by simp [g0, h0]) (by
      refine ((ha.continuousAt.tendsto.comp T1).neg.div (T1.mul (h1.tendsto.comp T1)) (by simpa)).congr' ?_
      filter_upwards [E, T1.eventually hg] with s ⟨a, b⟩ d
      rw [e s (by simpa using a), EulerProductLFunction, smul_eq_mul] at d
      have := ne s a
      have x : Complex.exp (el s) = ((s : ℂ) - 1)⁻¹ := by
        rw [← Complex.ofReal_exp, el, Real.exp_neg, Real.exp_log (sub_pos.2 a)]; simp
      simp only [Function.comp, Pi.div_apply]
      rw [sub_mul, one_mul, Complex.exp_sub, Complex.exp_sub, Complex.exp_nat_mul, x, inv_pow]
      have p := pow_ne_zero n this.2
      have := this.1
      field_simp
      linear_combination d)
  obtain ⟨C', hC'⟩ := F_sub h hc
  have := (tendsto_bounded_div_zero_nhdsGT_one (u := fun s => PS c s - (1 - n) * el s) (C := C + C') (by
    filter_upwards [hC, self_mem_nhdsWithin] with s a b
    refine le_of_eq_of_le (by congr 1; ring) ((norm_sub_le _ _).trans (add_le_add a (hC' s b))))).add_const (1 - n : ℂ)
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [densityNormaliser_tendsto_atTop.eventually_gt_atTop 0] with s h2
  have e : (el s : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  field_simp; ring
lemma dn_hc (hF : T.HeckeFunctionalEquation₃) (h : T.LogEulerTermsSummable) (k : Fld) [NumberField k] (ω : IdeleGroup₄ k →* ℂˣ) (hω : IsOpenKernelHeckeCharacter₃ ω)
    (hc1 : ∀ v, ‖hc ω v‖ ≤ 1) : ∃ n : ℕ, Dn (hc ω) (1 - n) ∧ (n = 0 ↔ ω = 1) := by
  obtain ⟨f, g, h1, -, h2, -, h3, h4⟩ := hF k ω hω
  obtain ⟨n, a, b⟩ := dn_of h hc1 h1 (gam_one _).1 (gam_one _).2 fun s hs => (h2 s hs).1
  exact ⟨n, a, b.trans ⟨fun x => by_contra fun y => x (h3 y), h4⟩⟩
lemma hc_one : hc (1 : IdeleGroup₄ K →* ℂˣ) = fun _ => 1 := funext fun v => by simp [hc, UnrAt]
lemma dn_one (hF : T.HeckeFunctionalEquation₃) (h : T.LogEulerTermsSummable) (k : Fld) [NumberField k] : Dn (fun _ : Pl k => 1) 1 := by
  obtain ⟨n, a, b⟩ := dn_hc hF h k 1 ⟨by simp, fun _ => rfl⟩ (by simp [hc_one])
  simpa [b.2 rfl, hc_one] using a
end ClassFieldsTheory.A
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter Topology
noncomputable section
namespace ClassFieldsTheory.A
variable {A : Type} [CommGroup A] [Finite A]
lemma orth [Fintype (A →* ℂˣ)] (a : A) : ∑ ψ : A →* ℂˣ, (ψ a : ℂ) = if a = 1 then (Nat.card A : ℂ) else 0 := by
  have : NeZero ((Monoid.exponent A : ℕ) : ℂ) := ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
  split_ifs with h
  · simp [h, ← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ]
  · obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A ℂ h
    exact sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (MonoidHom.eval a)) fun e =>
      hψ (Units.ext (DFunLike.congr_fun e ψ))
lemma norm_character_eq_one₅ (ψ : A →* ℂˣ) (a : A) : ‖(ψ a : ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (n := Nat.card A) (by rw [← Units.val_pow_eq_pow_val, ← map_pow]; simp)
    Nat.card_pos.ne'
omit [Finite A] in
lemma unr_ae (hO : T.OpenSub) {k : Type} [Field k] [NumberField k] {ω : IdeleGroup₄ k →* A} (hω : IsOpenKernelHeckeCharacter₃ ω) :
    ∀ᶠ v in cofinite, UnrAt ω v := by
  obtain ⟨-, ⟨S, hS⟩, -⟩ := hO k ω.ker hω.1
  refine S.eventually_cofinite_notMem.mono fun v hv u hu => hS _ (isLocalIdeleAtFinitePlace_localIdele v u).1 (fun w => ?_) fun w hw =>
    (isLocalIdeleAtFinitePlace_localIdele v u).ne (ne_of_mem_of_not_mem hw hv)
  by_cases e : w = v
  · subst e; rwa [(isLocalIdeleAtFinitePlace_localIdele w u).self]
  · rw [(isLocalIdeleAtFinitePlace_localIdele v u).ne e]; exact one_mem _
def pv {k : Type} [Field k] [NumberField k] (ω : IdeleGroup₄ k →* A) (v : Pl k) : A := ω (atI v (ex_pi v).choose)
lemma dirichletDensity_character_frobenius (hF : T.HeckeFunctionalEquation₃) (h : T.LogEulerTermsSummable) (k : Fld) [NumberField k] {ω : IdeleGroup₄ k →* A} (hω : IsOpenKernelHeckeCharacter₃ ω)
    (hu : ∀ᶠ v in cofinite, UnrAt ω v) (hs : Function.Surjective ω) (ψ : A →* ℂˣ) :
    ∃ n : ℕ, Dn (fun v => (ψ (pv ω v) : ℂ)) (1 - n) ∧ (n = 0 ↔ ψ = 1) := by
  obtain ⟨n, a, b⟩ := dn_hc hF h k (ψ.comp ω) ⟨Subgroup.isOpen_mono (H₁ := ω.ker)
    (fun a ha => by simp [MonoidHom.mem_ker.1 ha]) hω.1, fun u => by simp [hω.2]⟩ fun v => by
      unfold hc; split_ifs <;> simp [norm_character_eq_one₅]
  refine ⟨n, a.congr (primeNormSeriesSummable_of_summable_logSeries h k) ⟨1, fun v => (norm_character_eq_one₅ _ _).le⟩ (hu.mono fun v hv => ?_), b.trans
    ⟨fun e => (MonoidHom.cancel_right hs).1 (e.trans (MonoidHom.one_comp ω).symm), fun e => by simp [e]⟩⟩
  rw [hc, if_pos (show UnrAt _ v from fun u hu => by simp [hv u hu])]; rfl
lemma main (hF : T.HeckeFunctionalEquation₃) (h : T.LogEulerTermsSummable) (k : Fld) [NumberField k] {ω : IdeleGroup₄ k →* A} (hω : IsOpenKernelHeckeCharacter₃ ω)
    (hu : ∀ᶠ v in cofinite, UnrAt ω v) (hs : Function.Surjective ω) {c : Pl k → ℂ} {n : ℕ} (hc : Dn c 1)
    (hn : ∀ᶠ v in cofinite, (c v).re ≤ if pv ω v = 1 then (n : ℝ) else 0) :
    Nat.card A ≤ n ∧ (Nat.card A = n → (∀ ψ : A →* ℂˣ, ψ ≠ 1 → Dn (fun v => (ψ (pv ω v) : ℂ)) 0) ∧
      ∀ σ, Dn (fun v => if pv ω v = σ then 1 else 0) (1 / n)) := by
  have : NeZero ((Monoid.exponent A : ℕ) : ℂ) := ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
  let _ := Fintype.ofFinite (A →* ℂˣ)
  have hS := primeNormSeriesSummable_of_summable_logSeries h k
  choose m h1 h2 using dirichletDensity_character_frobenius hF h k hω hu hs
  have h3 := (hc.mul (Nat.card A)).le hS ((dn_sum hS Finset.univ fun ψ _ => h1 ψ).mul n) (hn.mono fun v hv => by
    rw [orth]
    split_ifs at hv ⊢
    · simpa [mul_comm] using mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (Nat.card A))
    · simpa using mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (Nat.card A)) hv)
  have h4 : (Nat.card A : ℝ) ≤ n * (1 - ∑ ψ ∈ Finset.univ.erase 1, ((m ψ : ℝ) - 1)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), (h2 1).2 rfl] at h3
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.add_re, Complex.re_sum, Complex.sub_re,
      Complex.one_re, zero_mul, Finset.sum_sub_distrib] at h3 ⊢
    push_cast at h3
    linarith
  have h5 : ∀ ψ ∈ Finset.univ.erase 1, 0 ≤ (m ψ : ℝ) - 1 := fun ψ hψ => by
    have : m ψ ≠ 0 := mt (h2 ψ).1 (Finset.ne_of_mem_erase hψ)
    rw [sub_nonneg]; norm_cast; omega
  have h6 := Finset.sum_nonneg h5
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨by exact_mod_cast h4.trans (show _ ≤ (n : ℝ) by nlinarith), fun e => ?_⟩
  have np : (0 : ℝ) < n := by exact_mod_cast e ▸ Nat.card_pos
  rw [e] at h4
  have h7 := (Finset.sum_eq_zero_iff_of_nonneg h5).1 (le_antisymm (by nlinarith) h6)
  have h8 : ∀ ψ : A →* ℂˣ, ψ ≠ 1 → Dn (fun v => (ψ (pv ω v) : ℂ)) 0 := fun ψ hψ => by
    have : m ψ = 1 := by exact_mod_cast sub_eq_zero.1 (h7 ψ (by simp [hψ]))
    simpa [this] using h1 ψ
  refine ⟨h8, fun σ => ?_⟩
  have := (dn_sum hS Finset.univ (d := fun ψ : A →* ℂˣ => ψ σ⁻¹ * if ψ = 1 then 1 else 0) fun ψ _ => Dn.mul (by
    split_ifs with a
    · simpa [(h2 ψ).2 a] using h1 ψ
    · exact h8 ψ a) _).mul (1 / n)
  convert this using 1
  · funext v
    simp only [← Units.val_mul, ← map_mul, orth, inv_mul_eq_one, e, eq_comm (a := σ)]
    have : (n : ℂ) ≠ 0 := by exact_mod_cast np.ne'
    split_ifs <;> simp [this]
  · simp
end ClassFieldsTheory.A
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter Topology
noncomputable section
namespace ClassFieldsTheory.A
variable {k E L : Fld} [NumberField k] [NumberField E]
def cnt (h : k ≤ E) (c : Pl E → ℂ) (v : Pl k) : ℂ :=
  ∑ w ∈ placesOver₅ h v with Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal, c w
lemma card_le (h : k ≤ E) (v) : (placesOver₅ h v).card ≤ (Gal E).relIndex (Gal k) := by
  rw [index_Gal h, ← finrank_sum v, ← Fintype.card_coe, Fintype.card_eq_sum_ones]
  refine Finset.sum_le_sum fun w _ => ?_
  let _ := (exT w).toAlgebra
  have := (isContinuousExtension_placesOverHom w).fin
  exact Module.finrank_pos
def bel (k : Fld) [NumberField k] (w : Pl E) : Pt := ptP k inferInstance (ptV E w).P (ptV E w).max
lemma mem_placesOver_iff_below_eq (h : k ≤ E) (v) (w) : w ∈ placesOver₅ h v ↔ (bel k w).v = v := by
  have : PlaceLiesOverAlong₂ _ (bel k w).v w := liesOver_inclusion_of_le (x := bel k w) (y := ptV E w) ⟨h, rfl⟩
  exact (mem_plOver h v).trans ⟨fun e => HeightOneSpectrum.ext (this.symm.trans e),
    fun e => this.trans (congrArg _ e)⟩
lemma Dn.cnt (hS : T.LogEulerTermsSummable) (h : k ≤ E) {c : Pl E → ℂ} {δ} (hc : Dn c δ) : Dn (cnt h c) δ :=
  hc.push (primeNormSeriesSummable_of_summable_logSeries hS _) (primeNormSeriesSummable_of_summable_logSeries hS _) _ (fun w => (bel k w).v) (mem_placesOver_iff_below_eq h) (card_le h) fun w => by
    obtain ⟨-, f, h0, e, -⟩ := weil.sub (bel k w) (ptV E w) ⟨h, rfl⟩
    rw [(weil.phi _).2.2.2, (weil.phi _).2.2.2] at e
    exact ⟨f, h0, e⟩
lemma ram_ae (k L : Fld) [NumberField k] [FiniteDimensional ℚ L] : ∀ᶠ v : Pl k in cofinite,
    ∀ P : Ideal Zb, P.under (𝓞 k) = v.asIdeal → Ine P ≤ Gal L := by
  obtain ⟨n, h0, h⟩ := ram_finite L
  refine eventually_cofinite.2 ((Ideal.finite_factors (I := Ideal.span {(n : 𝓞 k)}) (by simpa using h0)).subset
    fun v hv => ?_)
  by_contra hn
  exact hv fun P hP => h P fun a => hn (by
    rw [Set.mem_ofPred, Ideal.dvd_span_singleton, ← hP]; exact (nat_mem_under k P n).2 a)
omit [NumberField k] in
lemma frob_conj {P : Ideal Zb} {φ g : G} (h : IsFrob k P φ) (hg : g ∈ Gal k) : IsFrob k (g⁻¹ • P) (g⁻¹ * φ * g) := by
  refine ⟨mul_mem (mul_mem (inv_mem hg) h.1) hg, fun x => ?_⟩
  rw [← Same.under ⟨g⁻¹, inv_mem hg, rfl⟩, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  simpa [mul_smul, smul_sub] using h.2 (g • x)
lemma frob_eq {P : Ideal Zb} [P.IsMaximal] {φ ψ : G} (h : IsFrob k P φ) (h' : IsFrob k P ψ) : φ⁻¹ * ψ ∈ Ine P := by
  simpa using ((isDeg_iff h).1 (frob_iff.1 h')).1
lemma deg_one {x y : Pt} (h : x.IsLocalExtension y) (hI : Ine x.P ≤ Gal y.k) {φ} (hφ : IsFrob x.k x.P φ) :
    y.q = x.q ↔ φ ∈ Gal y.k := by
  have := x.max
  have := y.max
  constructor
  · intro e
    obtain ⟨ψ, hψ⟩ := exists_frob y.k y.P
    have : IsFrob x.k x.P ψ := ⟨Gal_anti h.1 hψ.1, fun z => by
      have := hψ.2 z; rwa [show Nat.card _ = _ from e, ← h.2] at this⟩
    simpa using mul_mem hψ.1 (hI (frob_eq this hφ))
  · intro e
    obtain ⟨a, f, -, b, c, -⟩ := weil.sub x y h
    have := c φ (a.ge ⟨mem_weilGroup_of_isFrob hφ, e⟩)
    rw [deg_frob hφ] at this
    obtain rfl : f = 1 := by exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg f) this.symm
    simpa using b
lemma D_le {x : Pt} {E : Fld} [FiniteDimensional ℚ E] (h : x.k ≤ E) (hI : Ine x.P ≤ Gal E) {φ}
    (hφ : IsFrob x.k x.P φ) (e : φ ∈ Gal E) : x.D ≤ Gal E := fun g hg => by
  have := x.max
  obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc E h hφ hg.2 hg.1
  exact mul_mem (mul_mem (pow_mem e j) (hI hi.1)) hn
lemma cnt_le (h : GalOver k E) {p : Pl k → Prop}
    (hp : ∀ v, (∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → AutomorphyLiftingStatement.loc k P ≤ Gal E) → p v) :
    ∀ᶠ v in cofinite, (cnt h.1 (fun _ => 1) v).re ≤ if p v then ((Gal E).relIndex (Gal k) : ℝ) else 0 := by
  refine (ram_ae k E).mono fun v hv => ?_
  simp only [cnt, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.natCast_re]
  split_ifs with a
  · exact_mod_cast (Finset.card_filter_le _ _).trans (card_le h.1 v)
  rw [Finset.filter_eq_empty_iff.2 fun w hw e => a (hp v fun P _ hP g hg => ?_)]; · simp
  obtain rfl := (mem_placesOver_iff_below_eq h.1 v w).1 hw
  have := (bel k w).max
  obtain ⟨φ, hφ⟩ := exists_frob k (bel k w).P
  have hI := hv _ (bel k w).ov
  have := D_le (x := bel k w) h.1 hI hφ ((deg_one (x := bel k w) (y := ptV E w) ⟨h.1, rfl⟩ hI hφ).1 (by
    rw [(weil.phi _).2.2.2, (weil.phi _).2.2.2]; exact e))
  obtain ⟨t, ht, rfl⟩ := trans_primes k (bel k w).P P ((bel k w).ov.trans hP.symm)
  simpa [mul_assoc] using h.2 t ht _
    (this ⟨mem_Dec_smul.1 hg.1, (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem ht) hg.2) ht⟩)
lemma localIdele_mem_normIdeles_of_split₂ (hN : T.LocalNormSubgroupOpen) {v : Pl k}
    (h : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → AutomorphyLiftingStatement.loc k P ≤ Gal L) (a) :
    atI v a ∈ NmI k L := by
  refine ⟨fun w P hP ho y hy e => ?_, fun w c _ _ => by simp [(isLocalIdeleAtFinitePlace_localIdele v a).1]⟩
  by_cases hw : w = v
  · subst hw
    rw [(isLocalIdeleAtFinitePlace_localIdele w a).2.1]
    exact ((hN _ y hy).2.2.1 (by rw [ab_D hy, e]; exact inf_eq_left.2 (h P hP ho))).ge (Set.mem_univ a)
  · obtain ⟨n, hn⟩ := exists_localNorm_hom hy
    exact ⟨1, by rw [(isLocalIdeleAtFinitePlace_localIdele v a).2.2 w hw, ← hn]; simp⟩
end ClassFieldsTheory.A
namespace ClassFieldsTheory
open A
theorem secondInequality_and_nonvanishing (hF : T.HeckeFunctionalEquation₃) (hS : T.LogEulerTermsSummable) (hG : T.NormGroupProperties) (hO : T.OpenSub) (hN : T.LocalNormSubgroupOpen) (k L : Fld)
    [NumberField k] (fd : FiniteDimensional ℚ L) (h : GalOver k L) :
    (IdeleNormGroup k L).index ≤ (Gal L).relIndex (Gal k) ∧ ((IdeleNormGroup k L).index = (Gal L).relIndex (Gal k) →
      ∀ ψ : IdeleGroup₄ k ⧸ IdeleNormGroup k L →* ℂˣ, ψ ≠ 1 → Dn (fun v => (ψ (pv (QuotientGroup.mk' _) v) : ℂ)) 0) := by
  have := nf L
  have o := (hG k L fd h).1
  have := (hO k _ o).2.2.1 le_sup_right
  have hω : IsOpenKernelHeckeCharacter₃ (A := IdeleGroup₄ k ⧸ IdeleNormGroup k L) (QuotientGroup.mk' (IdeleNormGroup k L)) := ⟨by rwa [QuotientGroup.ker_mk'], fun u =>
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_right (MonoidHom.mem_range.2 ⟨u, rfl⟩))⟩
  exact (main hF hS k hω (unr_ae hO hω) (QuotientGroup.mk'_surjective _) ((dn_one hF hS L).cnt hS h.1)
    (cnt_le h fun v hv => (QuotientGroup.eq_one_iff _).2
      (Subgroup.mem_sup_left (Subgroup.subset_closure (localIdele_mem_normIdeles_of_split₂ hN hv _))))).imp_right fun a b => (a b).1
theorem secondInequality_of_functionalEquation (hF : T.HeckeFunctionalEquation₃) (hS : T.LogEulerTermsSummable) (hG : T.NormGroupProperties) (hO : T.OpenSub) (hN : T.LocalNormSubgroupOpen) : T.SecondInequality :=
  fun k L _ fd h => (secondInequality_and_nonvanishing hF hS hG hO hN k L fd h).1
end ClassFieldsTheory
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter Topology
noncomputable section
namespace ClassFieldsTheory.A
lemma ab_cheb (hR : T.Recip) (hF : T.HeckeFunctionalEquation₃) (hS : T.LogEulerTermsSummable) {E L : Fld} [NumberField E] (h : AbG E L) {A : Type}
    [CommGroup A] [Finite A] (χ : Gal E →* A) (hk : ∀ g, χ g = 1 ↔ (g : G) ∈ Gal L) (hs : Function.Surjective χ)
    (σ : A) : ∃ c : Pl E → ℂ, Dn c (1 / Nat.card A) ∧ ∀ (w : Pl E) (P : Ideal Zb), P.IsMaximal →
      P.under (𝓞 E) = w.asIdeal → Ine P ≤ Gal L → ∀ φ : Gal E, IsFrob E P φ → c w = if χ φ = σ then 1 else 0 := by
  have := h.2.1
  have := nf L
  obtain ⟨ω, ⟨h1, h2⟩, -, h3⟩ := hR E L h A χ hk
  have hg : GalOver E L := ⟨h.1, fun g hg t ht => by
    simpa using mul_mem (h.2.2 g hg t (Gal_anti h.1 ht)) ht⟩
  have e : Nat.card A = (Gal L).relIndex (Gal E) := by
    rw [Subgroup.relIndex, show (Gal L).subgroupOf (Gal E) = χ.ker from Subgroup.ext fun g => (hk g).symm,
      Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top]
  have fr : ∀ v : Pl E, ∃ φ : Gal E, IsFrob E (ptV E v).P φ := fun v => by
    have := (ptV E v).max
    obtain ⟨φ, hφ⟩ := exists_frob E (ptV E v).P
    exact ⟨⟨φ, hφ.1⟩, hφ⟩
  have := ((main hF hS E h1 ((ram_ae E L).mono fun v hv u hu => by
      obtain ⟨φ, hφ⟩ := fr v
      rw [h2 v _ (ptV E v).max (ptV E v).ov (fun g a => (hk g).2 (hv _ (ptV E v).ov a)) φ hφ, mem_completionUnits_iff_ord.1 hu, zpow_zero])
    (MonoidHom.range_eq_top.1 (h3.trans (MonoidHom.range_eq_top.2 hs))) ((dn_one hF hS L).cnt hS h.1)
    (cnt_le hg fun v hv => by
      obtain ⟨φ, hφ⟩ := fr v
      have hv := hv _ (ptV E v).max (ptV E v).ov
      have := (ptV E v).max
      rw [pv, h2 v _ (ptV E v).max (ptV E v).ov (fun g a => (hk g).2 (hv ⟨Ine_le_Dec _ a, g.2⟩)) φ hφ,
        (hk φ).2 (hv (frob_loc hφ)), one_zpow])).2 e).2 σ
  refine ⟨_, e ▸ this, fun w P a b c φ hφ => ?_⟩
  rw [pv, h2 w P a b (fun g a => (hk g).2 (c a)) φ hφ, (ex_pi w).choose_spec, zpow_one]

lemma count {k E L : Fld} [NumberField k] [NumberField E] (h : k ≤ E) {Q : Type} [Group Q] [Fintype Q]
    (π : Gal k →* Q) (hs : Function.Surjective π) (hL : Gal L ≤ Gal E) {σ : Q}
    (hE : ∀ g : Gal k, (g : G) ∈ Gal E ↔ π g ∈ Subgroup.zpowers σ) {c : Pl E → ℂ}
    (hc : ∀ (w : Pl E) (P : Ideal Zb), P.IsMaximal → P.under (𝓞 E) = w.asIdeal → Ine P ≤ Gal L →
      ∀ φ : Gal k, IsFrob E P φ → c w = if π φ = σ then 1 else 0)
    {v : Pl k} (hI : ∀ P : Ideal Zb, P.under (𝓞 k) = v.asIdeal → Ine P ≤ Gal L) (φ : Gal k)
    (hφ : IsFrob k (ptV k v).P φ) :
    Nat.card (Subgroup.zpowers σ) * cnt h c v = (Finset.univ.filter fun q => q⁻¹ * π φ * q = σ).card := by
  choose s hs using hs
  let x := ptV k v
  let y := ptP E inferInstance x.P x.max
  have hy : x.IsLocalExtension y := ⟨h, rfl⟩
  let pl : Gal k → Pl E := fun g => (conjugatePlace₅ y g).v
  have ov : ∀ g : Gal k, ((g : G)⁻¹ • x.P).under (𝓞 k) = v.asIdeal := fun g =>
    (Same.under ⟨_, inv_mem g.2, rfl⟩).symm.trans x.ov
  let z := fun g : Gal k => mvP x ((g : G)⁻¹ • x.P) (conjugatePlace₅ y g).max (ov g)
  have fz : ∀ g : Gal k, IsFrob k (z g).P (g⁻¹ * φ * g : Gal k) := fun g => frob_conj hφ g.2
  have Iz : ∀ g : Gal k, Ine (z g).P ≤ Gal E := fun g => (hI _ (ov g)).trans hL
  have k0 : ∀ g : Gal k, (conjugatePlace₅ y g).q = (z g).q ↔ π (g⁻¹ * φ * g) ∈ Subgroup.zpowers σ := fun g =>
    (deg_one (x := z g) (y := conjugatePlace₅ y g) ⟨h, rfl⟩ (Iz g) (fz g)).trans (hE _)
  have k1 : ∀ g : Gal k, Ideal.absNorm (pl g).asIdeal = Ideal.absNorm v.asIdeal ↔
      π (g⁻¹ * φ * g) ∈ Subgroup.zpowers σ := fun g => by
    rw [← k0, (weil.phi _).2.2.2, (weil.phi _).2.2.2]; rfl
  have k2 : ∀ g : Gal k, π (g⁻¹ * φ * g) ∈ Subgroup.zpowers σ →
      c (pl g) = if π (g⁻¹ * φ * g) = σ then 1 else 0 := fun g a =>
    hc _ _ (conjugatePlace₅ y g).max (conjugatePlace₅ y g).ov (hI _ (ov g)) _ ⟨(hE _).2 a, fun u => by
      have := (fz g).2 u
      rwa [← show Nat.card (𝓞 E ⧸ (conjugatePlace₅ y g).P.under (𝓞 E)) = Nat.card (𝓞 k ⧸ (z g).P.under (𝓞 k)) from
        (k0 g).2 a] at this⟩
  have k3 : ∀ g g0 : Gal k, π (g0⁻¹ * φ * g0) ∈ Subgroup.zpowers σ →
      (pl g = pl g0 ↔ (π g)⁻¹ * π g0 ∈ Subgroup.zpowers σ) := fun g g0 a => by
    rw [show pl g = pl g0 ↔ _ from conjPlace_eq_iff₂, ← map_inv, ← map_mul, ← hE]
    refine ⟨fun ⟨t, ht, e⟩ => (mul_mem_cancel_left ht).1 (D_le (x := z g0) h (Iz g0) (fz g0) ((hE _).2 a)
      ⟨mem_Dec.2 ?_, mul_mem (Gal_anti h ht) (g⁻¹ * g0).2⟩), fun b => ⟨_, inv_mem b, by simp [mul_smul]⟩⟩
    change (t * ((g : G)⁻¹ * g0)) • (g0 : G)⁻¹ • y.P = (g0 : G)⁻¹ • y.P
    rw [mul_smul, mul_smul, smul_inv_smul, ← e]
  have cj : ∀ q, π ((s q)⁻¹ * φ * s q) = q⁻¹ * π φ * q := fun q => by simp [hs]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q => pl (s q)) (t := placesOver₅ h v)
    fun q _ => mem_placesOverHom.2 (liesOver_conjPlace₂ hy (s q).2), cnt, Finset.sum_filter, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨g0, rfl⟩ : ∃ g : Gal k, pl g = w := by
    have := x.max
    have := (ptV E w).max
    obtain ⟨t, ht, e⟩ := trans_primes k x.P (ptV E w).P
      (x.ov.trans ((bel k w).ov.trans (congrArg _ ((mem_placesOver_iff_below_eq h v w).1 hw))).symm)
    refine ⟨⟨t⁻¹, inv_mem ht⟩, HeightOneSpectrum.ext (Eq.trans ?_ (ptV E w).ov)⟩
    rw [e]; exact congrArg (Ideal.under (𝓞 E)) (show t⁻¹⁻¹ • x.P = _ by simp)
  by_cases a : π (g0⁻¹ * φ * g0) = σ
  · have b : π (g0⁻¹ * φ * g0) ∈ Subgroup.zpowers σ := a ▸ Subgroup.mem_zpowers _
    rw [if_pos ((k1 g0).2 b), k2 g0 b, if_pos a, mul_one, Nat.cast_inj, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr ⟨fun t => ⟨π g0 * t⁻¹, ?_⟩, fun q => ⟨q.1⁻¹ * π g0, ?_⟩, fun t => by simp, fun q => by simp⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, (k3 _ _ b).2 (by simp [hs])⟩
      obtain ⟨_, i, rfl⟩ := t
      simp only [map_mul, map_inv] at a
      rw [show ∀ u, (π g0 * u)⁻¹ * π φ * (π g0 * u) = u⁻¹ * ((π g0)⁻¹ * π φ * π g0) * u from fun u => by group, a]
      simp only [Subgroup.coe_inv]; group
    · simpa [hs] using (k3 _ _ b).1 (Finset.mem_filter.1 q.2).2
  · rw [Finset.filter_eq_empty_iff.2 fun q hq e => a ?_]
    · split_ifs with b
      · rw [k2 g0 ((k1 g0).1 b), if_neg a]; simp
      · simp
    have d := (cj q).trans (Finset.mem_filter.1 hq).2
    have b : π ((s q)⁻¹ * φ * s q) ∈ Subgroup.zpowers σ := d ▸ Subgroup.mem_zpowers _
    have := k2 _ b
    rw [if_pos d, e, k2 g0 ((k1 g0).1 (e ▸ (k1 _).2 b))] at this
    exact (zero_ne_one ((if_neg a).symm.trans this)).elim

lemma ex_E {k L : Fld} [FiniteDimensional ℚ L] (h : k ≤ L) {Q : Type} [Group Q] (π : Gal k →* Q)
    (hπ : ∀ g, π g = 1 ↔ (g : G) ∈ Gal L) (Z : Subgroup Q) : ∃ E : Fld, FiniteDimensional ℚ E ∧ k ≤ E ∧ E ≤ L ∧
      ∀ g : Gal k, (g : G) ∈ Gal E ↔ π g ∈ Z := by
  obtain ⟨E, fd, e⟩ := fld_of_sub ((Z.comap π).map (Gal k).subtype) (N := L) inferInstance
    fun g hg => ⟨⟨g, Gal_anti h hg⟩, by
      change π _ ∈ Z
      rw [(hπ _).2 hg]; exact one_mem _, rfl⟩
  have l1 : Gal E ≤ Gal k := e.trans_le (Subgroup.map_subtype_le _)
  have hE : ∀ g : Gal k, (g : G) ∈ Gal E ↔ π g ∈ Z := fun g => by simp [e]
  have l2 : Gal L ≤ Gal E := fun g hg => (hE ⟨g, Gal_anti h hg⟩).2 (by rw [(hπ _).2 hg]; exact one_mem _)
  have le : ∀ {a b : Fld}, Gal b ≤ Gal a → a ≤ b := fun l x hx => mem_of_fixed fun g hg => mem_Gal.1 (l hg) x hx
  exact ⟨E, fd, le l1, le l2, hE⟩
lemma cyc_cheb (hR : T.Recip) (hF : T.HeckeFunctionalEquation₃) (hS : T.LogEulerTermsSummable) {k E L : Fld} [NumberField E] [FiniteDimensional ℚ L]
    (h1 : k ≤ E) (h2 : E ≤ L) {Q : Type} [Group Q] [Finite Q] (π : Gal k →* Q) (hs : Function.Surjective π)
    (hπ : ∀ g, π g = 1 ↔ (g : G) ∈ Gal L) {σ : Q} (hE : ∀ g : Gal k, (g : G) ∈ Gal E ↔ π g ∈ Subgroup.zpowers σ) :
    ∃ c : Pl E → ℂ, Dn c (1 / Nat.card (Subgroup.zpowers σ)) ∧ ∀ (w : Pl E) (P : Ideal Zb), P.IsMaximal →
      P.under (𝓞 E) = w.asIdeal → Ine P ≤ Gal L → ∀ φ : Gal k, IsFrob E P φ → c w = if π φ = σ then 1 else 0 := by
  have l1 := Gal_anti h1
  let _ : CommGroup (Subgroup.zpowers σ) := IsCyclic.commGroup
  obtain ⟨χ, hχ⟩ : ∃ χ : Gal E →* Subgroup.zpowers σ, ∀ g, (χ g : Q) = π ⟨g, l1 g.2⟩ :=
    ⟨(π.comp (Subgroup.inclusion l1)).codRestrict _ fun g => (hE ⟨g, l1 g.2⟩).1 g.2, fun _ => rfl⟩
  have hk : ∀ g, χ g = 1 ↔ (g : G) ∈ Gal L := fun g => by rw [Subtype.ext_iff, hχ]; exact hπ _
  have ab : AbG E L := ⟨h2, inferInstance, fun a ha b hb => by
    have := (hk (⟨a, ha⟩ * ⟨b, hb⟩ * (⟨a, ha⟩ : Gal E)⁻¹ * (⟨b, hb⟩ : Gal E)⁻¹)).1 (by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel])
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using this⟩
  have su : Function.Surjective χ := fun t => by
    obtain ⟨g, hg⟩ := hs t
    exact ⟨⟨g, (hE g).2 (hg ▸ t.2)⟩, Subtype.ext ((hχ _).trans hg)⟩
  obtain ⟨c, h1, h2⟩ := ab_cheb hR hF hS ab χ hk su ⟨σ, Subgroup.mem_zpowers σ⟩
  refine ⟨c, h1, fun w P a b d ψ hψ => ?_⟩
  rw [h2 w P a b d ⟨ψ, hψ.1⟩ hψ]
  have : χ ⟨ψ, hψ.1⟩ = ⟨σ, Subgroup.mem_zpowers σ⟩ ↔ π ψ = σ := by rw [Subtype.ext_iff, hχ]
  by_cases e : π ψ = σ
  · rw [if_pos e, if_pos (this.2 e)]
  · rw [if_neg e, if_neg (mt this.1 e)]
lemma dn_theta (hR : T.Recip) (hF : T.HeckeFunctionalEquation₃) (hS : T.LogEulerTermsSummable) {k L : Fld} [NumberField k] [FiniteDimensional ℚ L]
    (h : k ≤ L) {Q : Type} [Group Q] [Fintype Q] (π : Gal k →* Q) (hs : Function.Surjective π)
    (hπ : ∀ g, π g = 1 ↔ (g : G) ∈ Gal L) (φ : Pl k → Gal k) (hφ : ∀ v, IsFrob k (ptV k v).P (φ v)) (σ : Q) :
    Dn (fun v => ((Finset.univ.filter fun q => q⁻¹ * π (φ v) * q = σ).card : ℂ)) 1 := by
  obtain ⟨E, fd, l1, l2, hE⟩ := ex_E h π hπ (Subgroup.zpowers σ)
  have := nf E
  obtain ⟨c, h1, h3⟩ := cyc_cheb hR hF hS l1 l2 π hs hπ hE
  have := ((h1.cnt hS l1).mul (Nat.card (Subgroup.zpowers σ))).congr (primeNormSeriesSummable_of_summable_logSeries hS k)
    (c' := fun v => ((Finset.univ.filter fun q => q⁻¹ * π (φ v) * q = σ).card : ℂ))
    ⟨Fintype.card Q, fun v => by simpa using Finset.card_le_univ _⟩
    ((ram_ae k L).mono fun v hv => count l1 π hs (Gal_anti l2) hE h3 hv _ (hφ v))
  rwa [mul_one_div_cancel (by exact_mod_cast Nat.card_pos.ne')] at this
lemma dn_C (hR : T.Recip) (hF : T.HeckeFunctionalEquation₃) (hS : T.LogEulerTermsSummable) {k L : Fld} [NumberField k] [FiniteDimensional ℚ L]
    (h : k ≤ L) {Q : Type} [Group Q] [Finite Q] (π : Gal k →* Q) (hs : Function.Surjective π)
    (hπ : ∀ g, π g = 1 ↔ (g : G) ∈ Gal L) (φ : Pl k → Gal k) (hφ : ∀ v, IsFrob k (ptV k v).P (φ v)) {C : Set Q}
    (cj : ∀ a q, q⁻¹ * a * q ∈ C ↔ a ∈ C) :
    Dn (fun v => if π (φ v) ∈ C then 1 else 0) ((C.ncard : ℝ) / Nat.card Q : ℝ) := by
  let _ := Fintype.ofFinite Q
  convert (dn_sum (primeNormSeriesSummable_of_summable_logSeries hS k) C.toFinset fun σ _ => dn_theta hR hF hS h π hs hπ φ hφ σ).mul (1 / Nat.card Q) using 1
  · funext v
    rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter _ _ fun q => q⁻¹ * π (φ v) * q]
    simp only [Set.mem_toFinset, cj]
    split_ifs with a <;> simp [a]
  · simp [Set.ncard_eq_toFinset_card', div_eq_inv_mul]
end ClassFieldsTheory.A
namespace ClassFieldsTheory
open A
theorem cheb (hR : T.Recip) (hF : T.HeckeFunctionalEquation₃) (hS : T.LogEulerTermsSummable) : Cheb := fun k L _ fd h C hC => by
  have : ((Gal L).subgroupOf (Gal k)).Normal := ⟨fun n hn g => h.2 g g.2 n hn⟩
  have := finiteIndex_gal_of_finiteDimensional L
  let π := QuotientGroup.mk' ((Gal L).subgroupOf (Gal k))
  have hs : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hπ : ∀ g, π g = 1 ↔ (g : G) ∈ Gal L := fun g => QuotientGroup.eq_one_iff _
  have fr : ∀ v : Pl k, ∃ φ : Gal k, IsFrob k (ptV k v).P φ := fun v => by
    have := (ptV k v).max
    obtain ⟨φ, hφ⟩ := exists_frob k (ptV k v).P
    exact ⟨⟨φ, hφ.1⟩, hφ⟩
  choose φ hφ using fr
  have cj : ∀ a q, q⁻¹ * a * q ∈ C ↔ a ∈ C := fun a q => by
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨q, rfl⟩ := hs q
    exact ⟨fun b => by simpa [mul_assoc, π] using hC (q⁻¹ * a * q) q b, fun b => by simpa [π] using hC a q⁻¹ b⟩
  refine Dn.den (dn_one hF hS k) ((dn_C hR hF hS h.1 π hs hπ φ hφ cj).congr (primeNormSeriesSummable_of_summable_logSeries hS k)
    ⟨1, fun v => by dsimp only; split_ifs <;> simp⟩ ((ram_ae k L).mono fun v hv => ?_))
  have := (ptV k v).max
  refine if_congr ⟨fun a P _ hP => ⟨inf_le_left.trans (hv P hP), fun ψ hψ => ?_⟩,
    fun a => (a _ (ptV k v).max (ptV k v).ov).2 _ (hφ v)⟩ rfl rfl
  obtain ⟨t, ht, e⟩ := trans_primes k P (ptV k v).P (hP.trans (ptV k v).ov.symm)
  have b := frob_conj (hφ v) ht
  rw [e, inv_smul_smul] at b
  have := (hπ (((⟨t, ht⟩ : Gal k)⁻¹ * φ v * ⟨t, ht⟩)⁻¹ * ψ)).2 (hv P hP (frob_eq b hψ))
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  change π ψ ∈ C
  rw [← this, map_mul, map_mul, map_inv, cj]; exact a
end ClassFieldsTheory
end
end
section
open scoped Classical
open SymmetricPowerDeduction SymmetricPowerDeduction.GlobalParameters₂ MulAction WeilDeligneTheory WeilDeligneTheory.Br
noncomputable section
namespace ClassFieldsTheory.B
attribute [local instance] act
variable {Γ : Type} [Group Γ]
def R0 (Γ : Type) [Group Γ] : AddSubgroup (Γ → ℂ) :=
  AddSubgroup.closure {f | ∃ H χ χ', f = indChar H χ - indChar H χ'}
def M0 (Γ : Type) [Group Γ] : AddSubgroup (Γ → ℂ) :=
  (R0 Γ).comap (AddMonoidHom.mk' (fun f g => f g - f 1) fun a b => by funext g; simp; ring)
lemma mem_M0 {f : Γ → ℂ} : f ∈ M0 Γ ↔ (fun g => f g - f 1) ∈ R0 Γ := Iff.rfl
lemma R0_le {f : Γ → ℂ} (h : f ∈ R0 Γ) : f ∈ M0 Γ := by
  have : f 1 = 0 := by
    induction h using AddSubgroup.closure_induction with
    | mem f hf =>
      obtain ⟨H, χ, χ', rfl⟩ := hf
      have : ∀ χ : H →* ℂˣ, GlobalParameters₂.extendCharacterByZero H χ 1 = 1 := fun χ => by
        rw [GlobalParameters₂.extendCharacterByZero, dif_pos H.one_mem]; exact congrArg Units.val χ.map_one
      simp [indChar_eq, this]
    | zero => rfl
    | add a b _ _ ha hb => simp [ha, hb]
    | neg a _ ha => simp [ha]
  simpa [mem_M0, this] using h
lemma comapM {Γ' : Type} [Group Γ'] (π : Γ →* Γ') (hπ : Function.Surjective π) {f : Γ' → ℂ}
    (h : f ∈ M0 Γ') : f ∘ π ∈ M0 Γ := by
  let Φ : (Γ' → ℂ) →+ (Γ → ℂ) := AddMonoidHom.mk' (fun f => f ∘ π) fun a b => rfl
  have h1 : R0 Γ' ≤ (R0 Γ).comap Φ := (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨K, χ, χ', rfl⟩
    exact AddSubgroup.subset_closure ⟨K.comap π, χ.comp (π.subgroupComap K), χ'.comp (π.subgroupComap K),
      funext fun g => congrArg₂ (· - ·) (indChar_comap π hπ K _ (fun _ => Iff.rfl) χ _ (fun _ _ => rfl) g).symm
        (indChar_comap π hπ K _ (fun _ => Iff.rfl) χ' _ (fun _ _ => rfl) g).symm⟩)
  rw [mem_M0, Function.comp_apply (f := f) (x := 1), π.map_one]
  exact h1 h
variable [Finite Γ]
lemma ind0 (H : Subgroup Γ) (F : Γ → ℂ) (h0 : ∀ g ∉ H, F g = 0)
    (h : (fun g : H => F g) ∈ R0 H) : cs H F ∈ R0 Γ := by
  have := Fintype.ofFinite Γ
  let Φ : (H → ℂ) →+ (Γ → ℂ) := AddMonoidHom.mk' (fun f => cs H (ex H f)) fun a b => by
    funext g
    simp only [cs, finsum_eq_sum_of_fintype, Pi.add_apply, ← Finset.sum_add_distrib, ex]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  have h1 : R0 H ≤ (R0 Γ).comap Φ := (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨K, χ, ψ, rfl⟩
    obtain ⟨χ', e⟩ := ind_trans H K χ
    obtain ⟨ψ', e'⟩ := ind_trans H K ψ
    exact AddSubgroup.subset_closure ⟨_, χ', ψ', (Φ.map_sub _ _).trans (congrArg₂ (· - ·) e e')⟩)
  have : F = ex H fun g : H => F g := funext fun g => by
    by_cases hg : g ∈ H <;> simp [ex, hg, h0]
  rw [this]; exact h1 h
lemma indM (H : Subgroup Γ) (F : Γ → ℂ) (h0 : ∀ g ∉ H, F g = 0) (h : (fun g : H => F g) ∈ M0 H) {r : ℕ}
    (hr : F 1 = r) (hp : indChar H 1 ∈ M0 Γ) : cs H F ∈ M0 Γ := by
  have := Fintype.ofFinite Γ
  convert (M0 Γ).add_mem (R0_le (ind0 H (fun g => if g ∈ H then F g - F 1 else 0) (fun g hg => if_neg hg)
    (by simpa [mem_M0] using h))) ((M0 Γ).nsmul_mem hp r) using 1
  funext g
  simp only [cs, indChar, finsum_eq_sum_of_fintype, Pi.add_apply, Pi.smul_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with a <;> simp [hr, h0, a]
def Cl (Γ : Type) [Group Γ] : Prop := ∀ (d : ℕ) (σ : Γ → Matrix (Fin d) (Fin d) ℂ),
  (∀ a b, σ (a * b) = σ a * σ b) → (fun g => (σ g).trace) ∈ M0 Γ
lemma perm (h : Cl Γ) (S : Subgroup Γ) : indChar S 1 ∈ M0 Γ := by
  have := Fintype.ofFinite (Γ ⧸ S)
  let e := (Fintype.equivFin (Γ ⧸ S)).symm
  convert h _ (fun g => Matrix.of fun i j => if g • e j = e i then 1 else 0) fun a b => ?_ using 1
  · funext g
    rw [indChar, finsum_eq_sum_of_fintype, ← e.sum_comp, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (e i).out⁻¹ * g * (e i).out ∈ S ↔ g • e i = e i := by
      rw [← Quotient.mk_smul_out, mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm, smul_eq_mul]
    simp [this]
  · ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm (b • e j)) (fun k _ hk => by
      simp [show ¬ b • e j = e k from fun x => hk (by simp [x])]) (by simp)]
    simp [mul_smul]
omit [Finite Γ] in
lemma top_mem (l : (⊤ : Subgroup Γ) →* ℂˣ) : indChar ⊤ l ∈ M0 Γ := by
  have := QuotientGroup.subsingleton_quotient_top (G := Γ)
  have e : indChar (⊤ : Subgroup Γ) 1 = fun _ => 1 := funext fun g => by
    rw [indChar_eq, finsum_eq_single _ 1 fun x hx => (hx (Subsingleton.elim _ _)).elim]; simp [GlobalParameters₂.extendCharacterByZero]
  have h1 : indChar (⊤ : Subgroup Γ) 1 ∈ M0 Γ := by
    rw [e, mem_M0]; simp only [sub_self]; exact (R0 Γ).zero_mem
  simpa using (M0 Γ).add_mem (R0_le (AddSubgroup.subset_closure ⟨⊤, l, 1, rfl⟩)) h1

theorem cl (n : ℕ) : ∀ (Γ : Type) [Group Γ] [Finite Γ], Nat.card Γ = n → Cl Γ := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro Γ _ _ hn d σ hσ
  have lt : ∀ H : Subgroup Γ, H ≠ ⊤ → Nat.card H < n := fun H hH => hn ▸
    lt_of_le_of_ne H.card_le_card_group fun e => hH (H.eq_top_of_card_eq e)
  have lq : ∀ (N : Subgroup Γ) [N.Normal], N ≠ ⊥ → Cl (Γ ⧸ N) := fun N _ hN => ih (Nat.card (Γ ⧸ N)) (by
    rw [← hn, N.card_eq_card_quotient_mul_card_subgroup]
    exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.2 hN)) _ rfl
  by_cases hQ : IsAbelianByPGroup (⊤ : Subgroup Γ)
  swap
  · refine mem_M0.2 <| solomon (R0 Γ) _ (fun x g => ?_) fun H hH => ind0 H _ (fun g hg => if_neg hg) ?_
    · rw [hσ, Matrix.trace_mul_comm, ← hσ]; simp
    · simpa [mem_M0] using ih _ (lt H fun e => hQ (e ▸ hH)) H rfl d (fun g => σ g) fun a b => hσ a b
  obtain ⟨A, hA, hc, hor⟩ := exists_A hQ
  have := Fintype.ofFinite A
  obtain ⟨hf, hs⟩ := finsum_isotypicProjector (σ := σ) hc
  have := Fintype.ofFinite (A →* ℂˣ)
  have hm : ∀ l : A →* ℂˣ, ∀ a, ∀ b ∈ stabilizer Γ l,
      σ (a * b) * pr A σ l = σ a * pr A σ l * (σ b * pr A σ l) := fun l a b hb => by
    have := isotypicProjector_conj hσ l b
    rw [mem_stabilizer_iff.1 hb] at this
    rw [mul_assoc, ← mul_assoc (pr A σ l), ← this, mul_assoc, isotypicProjector_mul_isotypicProjector hσ, if_pos rfl, hσ, mul_assoc]
  have := orbit_mem (M0 Γ) (fun (l : A →* ℂˣ) g => (σ g * pr A σ l).trace) (fun x l g => by
    rw [← tr_conj hσ, isotypicProjector_conj hσ l x, mul_assoc (pr _ _ _), ← hσ, mul_inv_cancel, isotypicProjector_mul_one hσ]) fun l => ?_
  · convert this using 1
    funext g
    rw [finsum_eq_sum_of_fintype] at hs ⊢
    rw [← Matrix.trace_sum, ← Finset.mul_sum, hs, ← hσ, mul_one]
  have hee : pr A σ l * pr A σ l = pr A σ l := by rw [isotypicProjector_mul_isotypicProjector hσ, if_pos rfl]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (pr A σ l).trace = r := by
    by_cases h0 : Matrix.toLin' (pr A σ l) = 0
    · exact ⟨0, by rw [← Matrix.trace_toLin'_eq, h0]; simp⟩
    obtain ⟨r, -, -, e⟩ := idem_trace (Matrix.toLin' (pr A σ l))
      (by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hee]) h0
    exact ⟨r, by rw [← e, Matrix.trace_toLin'_eq]⟩
  have hAl : A ≤ stabilizer Γ l := fun a ha => MonoidHom.ext fun b => by
    rw [act_apply]; congr 1; ext; simp [mul_assoc, ← hc _ ha _ b.2]
  refine indM _ _ (fun g hg => ?_) ?_ (r := r) (by rw [Matrix.trace_mul_comm, isotypicProjector_mul_one hσ, hr]) ?_
  · rw [← hee, ← mul_assoc, isotypicProjector_conj hσ, mul_assoc, Matrix.trace_mul_comm, mul_assoc, isotypicProjector_mul_isotypicProjector hσ,
      if_neg fun e => hg e.symm]; simp
  swap
  · rcases hor with rfl | ⟨g, a, ha, hne⟩
    · rw [top_le_iff.1 hAl]; exact top_mem 1
    have := comapM (QuotientGroup.mk' A) (QuotientGroup.mk'_surjective A) (perm (lq A fun e => hne (by
      rw [e, Subgroup.mem_bot] at ha; simp [ha])) ((stabilizer Γ l).map (QuotientGroup.mk' A)))
    convert this using 1
    exact funext (indChar_comap _ (QuotientGroup.mk'_surjective A) _ _ (fun g => by
      rw [← Subgroup.mem_comap, Subgroup.comap_map_eq_self (by simpa using hAl)]) 1 1 fun _ _ => rfl)
  by_cases hl : stabilizer Γ l = ⊤
  swap
  · exact ih _ (lt _ hl) _ rfl d (fun g => σ g * pr A σ l) fun a b => hm l a b b.2
  have hall : ∀ g, g ∈ stabilizer Γ l := fun g => hl ▸ Subgroup.mem_top g
  refine comapM (f := fun g => (σ g * pr A σ l).trace) (stabilizer Γ l).subtype
    (fun g => ⟨⟨g, hall g⟩, rfl⟩) ?_
  rcases hor with rfl | ⟨g, a, ha, hne⟩
  · convert (M0 Γ).nsmul_mem (top_mem l) r using 1
    funext g
    have := QuotientGroup.subsingleton_quotient_top (G := Γ)
    rw [mul_isotypicProjector hσ l ⟨g, trivial⟩, Matrix.trace_smul, hr, Pi.smul_apply, indChar_eq,
      finsum_eq_single _ 1 fun x hx => (hx (Subsingleton.elim _ _)).elim, extendCharacterByZero_conj l trivial]
    simp [GlobalParameters₂.extendCharacterByZero, mul_comm]
  · let N := l.ker.map A.subtype
    have hinv : ∀ g (b : A), l (MulAut.conjNormal g b) = l b := fun g b => by
      have := act_apply g⁻¹ l b
      rw [inv_inv, mem_stabilizer_iff.1 (hall _)] at this; exact this.symm
    have : N.Normal := ⟨by
      rintro _ ⟨b, hb, rfl⟩ g
      exact ⟨MulAut.conjNormal g b, (hinv g b).trans hb, by simp⟩⟩
    have hN : N ≠ ⊥ := fun e => hne (by
      have : g * a * g⁻¹ * a⁻¹ ∈ N := ⟨MulAut.conjNormal g ⟨a, ha⟩ * (⟨a, ha⟩ : A)⁻¹, by
        show l _ = 1
        rw [map_mul, hinv, map_inv, mul_inv_cancel], by simp⟩
      rw [e, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
      exact this)
    have hq : ∀ x : Γ, σ (x : Γ ⧸ N).out * pr A σ l = σ x * pr A σ l := fun x => by
      obtain ⟨⟨_, b, hb, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul N x
      rw [e, hσ, mul_assoc]
      simp only [Subgroup.coe_subtype]
      rw [mul_isotypicProjector hσ, show l b = 1 from hb]; simp
    have := comapM (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
      (lq N hN d (fun q => σ q.out * pr A σ l) fun a b => by
          obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
          obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
          rw [← QuotientGroup.mk_mul, hq, hq, hq, hm l a b (hall b)])
    convert this using 1
    funext x; simp [hq]
omit [Finite Γ] in
lemma unpack {f : Γ → ℂ} (h : f ∈ R0 Γ) :
    ∃ (I : Type) (_ : Fintype I) (m : I → ℤ) (H : I → Subgroup Γ) (χ : ∀ i, H i →* ℂˣ),
      ∀ g, ∑ i, (m i : ℂ) * (indChar (H i) (χ i) g - indChar (H i) 1 g) = f g := by
  induction h using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨H, χ, χ', rfl⟩ := hf
    exact ⟨Bool, inferInstance, fun b => cond b 1 (-1), fun _ => H, fun b => cond b χ χ', by simp⟩
  | zero => exact ⟨Empty, inferInstance, fun _ => 1, fun _ => ⊥, fun _ => 1, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨I, _, m, H, χ, e⟩ := ha
    obtain ⟨I', _, m', H', χ', e'⟩ := hb
    exact ⟨I ⊕ I', inferInstance, Sum.elim m m', Sum.elim H H', fun i => Sum.rec χ χ' i,
      fun g => by rw [Fintype.sum_sum_type, Pi.add_apply, ← e, ← e']; rfl⟩
  | neg a _ ha =>
    obtain ⟨I, _, m, H, χ, e⟩ := ha
    exact ⟨I, inferInstance, -m, H, χ, fun g => by simp [← e]⟩
end ClassFieldsTheory.B
namespace ClassFieldsTheory
theorem brauer0 : T.Brauer0 := fun Γ _ _ n ρ => by
  simpa using B.unpack (B.cl _ Γ rfl n ρ ρ.map_mul)
end ClassFieldsTheory
end
end
section
example : ClassFieldsTheory.T.HeckeFunctionalEquation₃ → ClassFieldsTheory.T.LogEulerTermsSummable → ClassFieldsTheory.T.NormGroupProperties → ClassFieldsTheory.T.OpenSub → ClassFieldsTheory.T.LocalNormSubgroupOpen → ClassFieldsTheory.T.SecondInequality := ClassFieldsTheory.secondInequality_of_functionalEquation
example : ClassFieldsTheory.T.Recip → ClassFieldsTheory.T.HeckeFunctionalEquation₃ → ClassFieldsTheory.T.LogEulerTermsSummable → WeilDeligneTheory.Cheb := ClassFieldsTheory.cheb
example : ClassFieldsTheory.T.Brauer0 := ClassFieldsTheory.brauer0
end
section
open scoped NumberField Classical Topology
open IsDedekindDomain NumberField Filter Finset
noncomputable section
namespace ClassFieldsTheory.H
section euler
variable {P : Type} {z : P → ℂ}
def mon (z : P → ℂ) (e : P →₀ ℕ) : ℂ := e.prod fun p k => z p ^ k
lemma mon_sum (h1 : ∀ p, ‖z p‖ ≤ 1 / 2) (hs : Summable fun p => ‖z p‖) : Summable fun e => ‖mon z e‖ :=
  (DirichletSeriesPositivity.summable_finsupp_prod _ (fun _ => norm_nonneg _) h1 hs).congr fun e => by
    simp [mon, Finsupp.prod]
def monomialSupportedOn (z : P → ℂ) (F : Finset P) (e : P →₀ ℕ) : ℂ := if e.support ⊆ F then mon z e else 0
lemma norm_monomialSupportedOn_le (F e) : ‖monomialSupportedOn z F e‖ ≤ ‖mon z e‖ := by unfold monomialSupportedOn; split_ifs <;> simp
lemma prod_one_sub_mul_tsum_monomialSupportedOn (hs : Summable fun e => ‖mon z e‖) (F : Finset P) :
    (∏ p ∈ F, (1 - z p)) * ∑' e, monomialSupportedOn z F e = 1 := by
  have S : ∀ F, Summable (monomialSupportedOn z F) := fun F => hs.of_norm_bounded (norm_monomialSupportedOn_le F)
  induction F using Finset.induction_on with
  | empty =>
    rw [tsum_eq_single 0 fun e he => by simp [monomialSupportedOn, he]]; simp [monomialSupportedOn, mon]
  | insert p F hp ih =>
    have inj : Function.Injective fun e : P →₀ ℕ => e + Finsupp.single p 1 := add_left_injective _
    have key : ∑' e, (monomialSupportedOn z (insert p F) e - monomialSupportedOn z F e) = z p * ∑' e, monomialSupportedOn z (insert p F) e := by
      rw [← inj.tsum_eq, ← tsum_mul_left]
      · refine tsum_congr fun e => ?_
        have h1 : ¬ (e + Finsupp.single p 1).support ⊆ F := fun h => hp (h (by simp))
        have h2 : (e + Finsupp.single p 1).support ⊆ insert p F ↔ e.support ⊆ insert p F := by
          simp only [subset_iff, Finsupp.mem_support_iff, mem_insert, Finsupp.add_apply]
          refine forall_congr' fun a => ?_
          by_cases h : a = p <;> simp [h, eq_comm]
        simp only [monomialSupportedOn, h1, h2, if_false, sub_zero]
        split_ifs
        · rw [mon, Finsupp.prod_add_index' (by simp) (by simp [pow_add])]; simp [mon, mul_comm]
        · simp
      · intro e he
        by_cases h : e p = 0
        · refine absurd ?_ he
          have : e.support ⊆ insert p F ↔ e.support ⊆ F := subset_insert_iff_of_notMem (by simpa using h)
          simp [monomialSupportedOn, this]
        · refine ⟨e - Finsupp.single p 1, ?_⟩
          ext a
          by_cases h' : a = p
          · subst h'; simp; omega
          · simp [Finsupp.single_eq_of_ne h']
    rw [(S _).tsum_sub (S _)] at key
    rw [prod_insert hp]; linear_combination (∏ p ∈ F, (1 - z p)) * key + ih
lemma euler (h1 : ∀ p, ‖z p‖ ≤ 1 / 2) (hs : Summable fun p => ‖z p‖)
    (hl : Summable fun x : P × ℕ => z x.1 ^ (x.2 + 1) / (x.2 + 1)) :
    Complex.exp (∑' x : P × ℕ, z x.1 ^ (x.2 + 1) / (x.2 + 1)) = ∑' e, mon z e := by
  have hm := mon_sum h1 hs
  have lt : ∀ p, ‖z p‖ < 1 := fun p => (h1 p).trans_lt (by norm_num)
  have ne : ∀ p, 1 - z p ≠ 0 := fun p e => by have := lt p; rw [← sub_eq_zero.1 e] at this; simp at this
  have a : ∀ p, HasSum (fun n : ℕ => z p ^ (n + 1) / (n + 1)) (-Complex.log (1 - z p)) := fun p => by
    have := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_neg_log (lt p))
    simpa using this
  have b := (hl.hasSum.prod_fiberwise a).cexp
  refine tendsto_nhds_unique b ?_
  have c := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := monomialSupportedOn z) (g := mon z) hm
    (fun e => tendsto_const_nhds.congr' ((eventually_ge_atTop e.support).mono fun F h => (if_pos h).symm))
    (Eventually.of_forall norm_monomialSupportedOn_le)
  refine c.congr fun F => ?_
  simp only [Function.comp, Complex.exp_neg, Complex.exp_log (ne _), prod_inv_distrib]
  exact eq_inv_of_mul_eq_one_right (prod_one_sub_mul_tsum_monomialSupportedOn hm F)
def nonnegMonomial (z : P → ℂ) (e : P →₀ ℤ) : ℂ := e.prod fun p k => if 0 ≤ k then z p ^ k.toNat else 0
lemma hasSum_nonnegMonomial (hs : Summable fun e => ‖mon z e‖) : HasSum (nonnegMonomial z) (∑' e, mon z e) := by
  have inj : Function.Injective fun e : P →₀ ℕ => e.mapRange (Nat.cast : ℕ → ℤ) rfl :=
    Finsupp.mapRange_injective _ _ Nat.cast_injective
  refine (inj.hasSum_iff fun e he => ?_).1 (hs.of_norm.hasSum.congr_fun fun e => ?_)
  · by_contra h
    refine he ⟨e.mapRange Int.toNat rfl, ?_⟩
    ext p
    by_cases hp : p ∈ e.support
    · have := prod_ne_zero_iff.1 h p hp
      simp only [Finsupp.mapRange_apply]
      exact Int.toNat_of_nonneg (by_contra fun l => this (if_neg l))
    · simp [Finsupp.notMem_support_iff.1 hp]
  · simp only [Function.comp, nonnegMonomial]
    rw [Finsupp.prod_mapRange_index (by simp)]; simp [mon]
end euler
variable {K : Type} [Field K] [NumberField K]
lemma q_two (v : Pl K) : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast DirichletSeriesPositivity.two_le_norm K v
def eulerFactorTerm (c : Pl K → ℂ) (s : ℂ) (v : Pl K) : ℂ := c v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
variable {c : Pl K → ℂ} {s : ℂ}
lemma norm_eulerTerm_le_absNorm_rpow₂ (hc : ∀ v, ‖c v‖ ≤ 1) (v) : ‖eulerFactorTerm c s v‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by
  have := q_two v
  rw [eulerFactorTerm, norm_mul, Complex.norm_natCast_cpow_of_pos (two_pos.trans_le (DirichletSeriesPositivity.two_le_norm K v))]
  exact mul_le_of_le_one_left (by positivity) (hc v)
lemma norm_eulerTerm_le_half₂ (hc : ∀ v, ‖c v‖ ≤ 1) (hs : 1 < s.re) (v) : ‖eulerFactorTerm c s v‖ ≤ 1 / 2 := by
  have := q_two v
  refine (norm_eulerTerm_le_absNorm_rpow₂ hc v).trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : -s.re ≤ -1)).trans ?_)
  rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ two_pos this
lemma summable_norm_eulerTerm₂ (hc : ∀ v, ‖c v‖ ≤ 1) (hs : 1 < s.re) : Summable fun v => ‖eulerFactorTerm c s v‖ :=
  ((DirichletSeriesPositivity.ideal_summable K hs).comp_injective (i := fun v : Pl K => v.asIdeal)
    fun _ _ h => HeightOneSpectrum.ext h).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_eulerTerm_le_absNorm_rpow₂ hc)
lemma lt_eq (x) : lt c s x = eulerFactorTerm c s x.1 ^ (x.2 + 1) / (x.2 + 1) := by
  rw [lt, eulerFactorTerm, mul_pow, ← Complex.cpow_nat_mul]; congr 3; push_cast; ring
end ClassFieldsTheory.H
namespace ClassFieldsTheory
theorem sumL : T.LogEulerTermsSummable := fun K _ _ c s hc hs => by
  refine ((H.summable_norm_eulerTerm₂ hc hs).mul_of_nonneg summable_geometric_two (fun _ => norm_nonneg _)
    fun _ => by positivity).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
  rw [H.lt_eq, norm_div, norm_pow, pow_succ']
  refine (div_le_self (by positivity) ?_).trans (by gcongr; exact H.norm_eulerTerm_le_half₂ hc hs _)
  rw [← Nat.cast_succ, Complex.norm_natCast]; simp
lemma H.hasSum_nonnegMonomial_lFunction {K : Type} [Field K] [NumberField K] {c : Pl K → ℂ} {s : ℂ} (hc : ∀ v, ‖c v‖ ≤ 1) (hs : 1 < s.re) :
    HasSum (H.nonnegMonomial (H.eulerFactorTerm c s)) (EulerProductLFunction c s) := by
  have := (sumL K c s hc hs).of_norm
  rw [funext H.lt_eq] at this
  rw [EulerProductLFunction, funext H.lt_eq, H.euler (H.norm_eulerTerm_le_half₂ hc hs) (H.summable_norm_eulerTerm₂ hc hs) this]
  exact H.hasSum_nonnegMonomial (H.mon_sum (H.norm_eulerTerm_le_half₂ hc hs) (H.summable_norm_eulerTerm₂ hc hs))
end ClassFieldsTheory
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.H
variable {x : Pt} {ψ : AddChar x.K Circle} {dx : Measure x.K}
lemma q_eq (x : Pt) : x.q = Ideal.absNorm x.v.asIdeal := by
  rw [Pt.q, GaloisComparison.qq, x.ov, Ideal.absNorm_apply, Submodule.cardQuot_apply]
lemma residueCard_cast_eq (x : Pt) : (x.q : ℝ) = SymplecticTransfer.qv x.v := by rw [q_eq]; rfl
lemma q_pos (x : Pt) : (0 : ℝ) < x.q := residueCard_cast_eq x ▸ SymplecticTransfer.residueCard_pos₃ _
lemma q_ne (x : Pt) : (x.q : ℂ) ≠ 0 := by exact_mod_cast (q_pos x).ne'
lemma le_exp_iff {a : x.K} (h : a ≠ 0) {m : ℤ} : Valued.v a ≤ exp m ↔ log (Valued.v a) ≤ m := by
  conv_lhs => rw [← exp_log ((Valuation.ne_zero_iff Valued.v).2 h), exp_le_exp]
lemma ex_val (x : Pt) (m : ℤ) : ∃ a : x.Kˣ, Valued.v (a : x.K) = exp m := by
  obtain ⟨π, h⟩ := ex_pi x.v
  exact ⟨π ^ (-m), by rw [completion_valued_eq_exp_neg_ord₂, completion_ord_zpow, h]; simp⟩
lemma mul_le_exp {a b : x.K} {m n k : ℤ} (ha : Valued.v a ≤ exp m) (hb : Valued.v b ≤ exp n) (h : m + n ≤ k) :
    Valued.v (a * b) ≤ exp k := by
  rw [map_mul]; exact (mul_le_mul' ha hb).trans (by rw [← exp_add, exp_le_exp]; exact h)
lemma mul_le_iff {a b : x.K} {m n : ℤ} (ha : Valued.v a = exp m) :
    Valued.v (a * b) ≤ exp n ↔ Valued.v b ≤ exp (n - m) := by
  rw [map_mul, ha, exp_sub, le_div_iff₀ (zero_lt_iff.2 exp_ne_zero), mul_comm]
lemma mul_eq_iff {a b : x.K} {m n : ℤ} (ha : Valued.v a = exp m) :
    Valued.v (a * b) = exp n ↔ Valued.v b = exp (n - m) := by
  rw [map_mul, ha, exp_sub, eq_div_iff exp_ne_zero, mul_comm]
lemma add_le_iff {a h : x.K} {m : ℤᵐ⁰} (hh : Valued.v h ≤ m) : Valued.v (a + h) ≤ m ↔ Valued.v a ≤ m :=
  ⟨fun e => by simpa using Valuation.map_sub_le _ e hh, fun e => Valuation.map_add_le _ e hh⟩
lemma add_eq_iff {a h : x.K} {m : ℤᵐ⁰} (hh : Valued.v h < m) : Valued.v (a + h) = m ↔ Valued.v a = m :=
  ⟨fun e => by
    rw [← add_sub_cancel_right a h, Valuation.map_sub_eq_of_lt_left _ (e ▸ hh), e],
    fun e => by rw [Valuation.map_add_eq_of_lt_left _ (e ▸ hh), e]⟩
def ind (m : ℤ) (y : x.K) : ℂ := if Valued.v y ≤ exp m then 1 else 0
def HasSupportAndPeriodLevel (m : ℤ) (f : x.K → ℂ) : Prop :=
  (∀ y h, Valued.v h ≤ exp (-m) → f (y + h) = f y) ∧ ∀ y, f y ≠ 0 → Valued.v y ≤ exp m
lemma HasSupportAndPeriodLevel.mono {m n f} (h : HasSupportAndPeriodLevel (x := x) m f) (l : m ≤ n) : HasSupportAndPeriodLevel n f :=
  ⟨fun y a ha => h.1 y a (ha.trans (exp_le_exp.2 (neg_le_neg l))), fun y hy => (h.2 y hy).trans (exp_le_exp.2 l)⟩
lemma hasLevel_indicator₂ (m : ℤ) : HasSupportAndPeriodLevel (x := x) |m| (ind m) :=
  ⟨fun y h hh => by simp only [ind, add_le_iff (hh.trans (exp_le_exp.2 (neg_abs_le m)))],
    fun y hy => (by_contra fun e => hy (if_neg e) : Valued.v y ≤ exp m).trans (exp_le_exp.2 (le_abs_self m))⟩
lemma HasSupportAndPeriodLevel.scale {m f} (h : HasSupportAndPeriodLevel (x := x) m f) (a : x.Kˣ) : HasSupportAndPeriodLevel (m + |od a|) fun y : x.K => f (a * y) :=
  ⟨fun y b hb => by
    simp only [mul_add]
    exact h.1 _ _ (mul_le_exp (completion_valued_eq_exp_neg_ord₂ a).le hb (by have := neg_abs_le (od a); omega)),
  fun y hy => ((mul_le_iff (completion_valued_eq_exp_neg_ord₂ a)).1 (h.2 _ hy)).trans (exp_le_exp.2 (by have := le_abs_self (od a); omega))⟩
lemma HasSupportAndPeriodLevel.cont {m f} (h : HasSupportAndPeriodLevel (x := x) m f) : Continuous f := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_)
  filter_upwards [((open_le x.v (-m)).preimage (continuous_sub_right y)).mem_nhds (x := y) (by simp)] with z hz
  rw [← add_sub_cancel y z, h.1 _ _ hz]
lemma cpt_le (x : Pt) (m : ℤ) : IsCompact {y : x.K | Valued.v y ≤ exp m} := by
  obtain ⟨a, ha⟩ := ex_val x m
  refine ((compact_O x.v).image (continuous_const_mul (a : x.K))).of_isClosed_subset (closed_le _ _) fun y hy =>
    ⟨(a : x.K)⁻¹ * y, ?_, by simp⟩
  exact mul_le_exp (m := -m) (k := 0) (by rw [map_inv₀, ha, exp_neg]) hy (by simp)
lemma continuous_additiveCharacter₃ (h : GoodPsi x ψ) : Continuous fun y => (ψ y : ℂ) := continuous_subtype_val.comp h.1
lemma psi_one (h : GoodPsi x ψ) {y : x.K} (hy : Valued.v y ≤ exp (nPsi x ψ)) : ψ y = 1 :=
  (trivial_iff_le_conductor x h _).2 le_rfl y hy
lemma psi_ne (h : GoodPsi x ψ) : ∃ y : x.K, Valued.v y ≤ exp (nPsi x ψ + 1) ∧ (ψ y : ℂ) ≠ 1 := by
  by_contra! e
  have := (trivial_iff_le_conductor x h _).1 fun y hy => Circle.ext (e y hy)
  omega
variable [dx.IsAddHaarMeasure]
lemma HasSupportAndPeriodLevel.int {m f} (h : HasSupportAndPeriodLevel (x := x) m f) : Integrable f dx :=
  h.cont.integrable_of_hasCompactSupport (.intro' (cpt_le x m) (closed_le _ _) fun y hy =>
    by_contra fun e => hy (h.2 y e))
lemma int_psi (h : GoodPsi x ψ) {f : x.K → ℂ} (hf : Integrable f dx) {g : x.K → x.K} (hg : Continuous g) :
    Integrable (fun y => f y * ψ (g y)) dx :=
  hf.mul_bdd (c := 1) ((continuous_additiveCharacter₃ h).comp hg).aestronglyMeasurable (Eventually.of_forall fun _ => (Circle.norm_coe _).le)
lemma int_mul (a : x.Kˣ) (f : x.K → ℂ) : ∫ y, f (a * y) ∂dx = (x.q : ℂ) ^ od a * ∫ y, f y ∂dx := by
  rw [SymplecticTransfer.integral_comp_mul_left_local dx a.ne_zero, SymplecticTransfer.norm_of_val _ (completion_valued_eq_exp_neg_ord₂ a), ← residueCard_cast_eq]; simp
lemma int_tr {f : x.K → ℂ} {z : x.K} {c : ℂ} (h : ∀ y, f (y + z) = c * f y) (hc : c ≠ 1) : ∫ y, f y ∂dx = 0 := by
  have := integral_add_right_eq_self (μ := dx) f z
  simp only [h, integral_const_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left (sub_ne_zero.2 hc)
lemma integral_eq_zero_of_unit_equivariant {f : x.K → ℂ} {u : x.Kˣ} {c : ℂ} (hu : Valued.v (u : x.K) = 1) (h : ∀ y, f (u * y) = c * f y)
    (hc : c ≠ 1) : ∫ y, f y ∂dx = 0 := by
  have := int_mul (dx := dx) u f
  simp only [h, integral_const_mul, mem_completionUnits_iff_ord.1 (mem_completionUnits_iff_valued.2 hu), zpow_zero, one_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left (sub_ne_zero.2 hc)
lemma vol_pos : 0 < dx.real x.O :=
  ENNReal.toReal_pos ((open_le x.v 0).measure_ne_zero dx ⟨0, by simp⟩) (compact_O x.v).measure_lt_top.ne
lemma vol_ne : ((dx.real x.O : ℝ) : ℂ) ≠ 0 := by exact_mod_cast vol_pos.ne'
lemma int_ind' (m : ℤ) : ∫ y, ind m y ∂dx = (dx.real {y : x.K | Valued.v y ≤ exp m} : ℝ) := by
  have := integral_indicator_const (μ := dx) (1 : ℂ) (closed_le x.v (exp m)).measurableSet
  rw [Complex.real_smul, mul_one] at this
  rw [← this]; congr 1; funext y; simp [ind, Set.indicator_apply]
lemma int_ind (m : ℤ) : ∫ y, ind m y ∂dx = (x.q : ℂ) ^ m * (dx.real x.O : ℝ) := by
  obtain ⟨a, ha⟩ := ex_val x (-m)
  have := int_mul (dx := dx) a (ind 0)
  rw [int_ind', completion_ord_eq_iff.2 ha] at this
  refine Eq.trans ?_ this
  simp only [ind, mul_le_iff ha]; simp
lemma int_ind_psi (h : GoodPsi x ψ) (m : ℤ) (y : x.K) : ∫ z, ind m z * ψ (z * y) ∂dx =
    (x.q : ℂ) ^ m * (dx.real x.O : ℝ) * ind (nPsi x ψ - m) y := by
  by_cases hy : Valued.v y ≤ exp (nPsi x ψ - m)
  · rw [ind, if_pos hy, mul_one, ← int_ind]
    congr 1; funext z; unfold ind; split_ifs with hz
    · rw [psi_one h (mul_le_exp hz hy (by omega))]; simp
    · simp
  · rw [ind, if_neg hy, mul_zero]
    obtain ⟨w, hw, h1⟩ := psi_ne h
    have y0 : y ≠ 0 := by rintro rfl; simp at hy
    rw [le_exp_iff y0] at hy
    have : Valued.v (w * y⁻¹) ≤ exp m := mul_le_exp (n := -log (Valued.v y)) hw
      (by rw [map_inv₀, exp_neg, exp_log ((Valuation.ne_zero_iff _).2 y0)]) (by omega)
    refine int_tr (z := w * y⁻¹) (fun z => ?_) h1
    simp only [ind, add_le_iff this, add_mul, inv_mul_cancel_right₀ y0, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
lemma fourierInversion_fubini (h : GoodPsi x ψ) {f : x.K → ℂ} (hf : Integrable f dx) (m : ℤ) (y₀ : x.K) :
    ∫ z, ind m z * ∫ y, f y * ψ (z * (y - y₀)) ∂dx ∂dx =
      (x.q : ℂ) ^ m * (dx.real x.O : ℝ) * ∫ y, f y * ind (nPsi x ψ - m) (y - y₀) ∂dx := by
  simp only [← integral_const_mul, ← mul_assoc]
  rw [integral_integral_swap]
  · congr 1; funext y
    simp only [mul_right_comm _ (f y), integral_mul_const, int_ind_psi h]
  · exact ((hasLevel_indicator₂ m).int.mul_prod hf).mul_bdd (c := 1) ((continuous_additiveCharacter₃ h).comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun _ => (Circle.norm_coe _).le)
lemma HasSupportAndPeriodLevel.inv (h : GoodPsi x ψ) {m f} (hf : HasSupportAndPeriodLevel (x := x) m f) (H : ∀ z, ∫ y, f y * ψ (y * z) ∂dx = 0) (y₀) :
    f y₀ = 0 := by
  have := fourierInversion_fubini (dx := dx) h hf.int (nPsi x ψ + m) y₀
  have e : ∀ z, ∫ y, f y * ψ (z * (y - y₀)) ∂dx = 0 := fun z => by
    simp only [mul_comm z, sub_eq_add_neg, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul, ← mul_assoc,
      integral_mul_const, H, zero_mul]
  have e2 : ∀ y, f y * ind (nPsi x ψ - (nPsi x ψ + m)) (y - y₀) = f y₀ * ind (-m) (y - y₀) := fun y => by
    rw [sub_add_cancel_left]; unfold ind; split_ifs with hy
    · rw [← hf.1 y₀ _ hy, add_sub_cancel]
    · simp
  simp only [e, e2, mul_zero, integral_zero, integral_const_mul, integral_sub_right_eq_self (ind (-m)),
    int_ind] at this
  simpa [zpow_ne_zero _ (q_ne x), vol_pos.ne'] using this
end ClassFieldsTheory.H
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.H
variable {x : Pt} {ψ : AddChar x.K Circle} {dx : Measure x.K} {χ : x.Kˣ →* ℂˣ}
def cz (χ : x.Kˣ →* ℂˣ) (y : x.K) : ℂ := if h : y = 0 then 0 else ((χ (Units.mk0 y h))⁻¹ : ℂˣ)
lemma invCharacterExtendZero_coe (a : x.Kˣ) : cz χ a = (χ a : ℂ)⁻¹ := by simp [cz]
lemma invCharacterExtendZero_mul (a : x.Kˣ) (y : x.K) : cz χ (a * y) = (χ a : ℂ)⁻¹ * cz χ y := by
  by_cases h : y = 0
  · simp [h, cz]
  · lift y to x.Kˣ using Ne.isUnit h
    rw [← Units.val_mul, invCharacterExtendZero_coe, invCharacterExtendZero_coe, map_mul, Units.val_mul, mul_inv]
def Tr (χ : x.Kˣ →* ℂˣ) (m : ℤ) : Prop :=
  ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 → Valued.v ((u : x.K) - 1) ≤ exp (-m) → χ u = 1
lemma Tr.mono {m n} (h : Tr χ m) (l : m ≤ n) : Tr χ n := fun u a b => h u a (b.trans (exp_le_exp.2 (neg_le_neg l)))
lemma tr_zero : Tr χ 0 ↔ ∀ u ∈ CompletionUnits x.v, χ u = 1 :=
  ⟨fun h u hu => h u (mem_completionUnits_iff_valued.1 hu) (Valuation.map_sub_le _ (mem_completionUnits_iff_valued.1 hu).le (by simp)),
    fun h u hu _ => h u (mem_completionUnits_iff_valued.2 hu)⟩
lemma tr_cond (hχ : Continuous χ) : Tr χ (cond x χ) := by
  have h' : Continuous fun a => (χ a : ℂ) := Units.continuous_val.comp hχ
  obtain ⟨n, hn⟩ := exists_principalUnits_subset ((h'.tendsto' 1 1 (by simp))
    (Metric.ball_mem_nhds (1 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine Nat.sInf_mem (s := {m : ℕ | Tr χ m}) ⟨n.natAbs, fun u a b => Units.ext (no_small fun k => ?_)⟩
  have := hn (pow_mem (show u ∈ PrincipalUnits₅ x.v n from ⟨a, b.trans (exp_le_exp.2 (by omega))⟩) k)
  simpa [dist_eq_norm] using this
lemma cond_le {m : ℕ} (h : Tr χ m) : cond x χ ≤ m := Nat.sInf_le h
lemma tr_iff (hχ : Continuous χ) {m : ℕ} : Tr χ m ↔ cond x χ ≤ m :=
  ⟨cond_le, fun h => (tr_cond hχ).mono (by exact_mod_cast h)⟩
lemma not_tr (h : cond x χ ≠ 0) : ¬ Tr χ (cond x χ - 1) := fun e => by
  have := cond_le (χ := χ) (m := cond x χ - 1) (e.mono (by omega)); omega
lemma cond_zero (hχ : Continuous χ) : cond x χ = 0 ↔ ∀ u ∈ CompletionUnits x.v, χ u = 1 := by
  rw [← tr_zero, ← Nat.le_zero, ← tr_iff hχ]; rfl
lemma cond_inv : cond x χ⁻¹ = cond x χ := by simp [WeilDeligneTheory.cond]
lemma exp_lt {a : ℤᵐ⁰} {m n : ℤ} (h : a ≤ exp m) (l : m < n) : a < exp n := h.trans_lt (exp_lt_exp.2 l)
lemma ex_unit {z : x.K} (h : Valued.v z < 1) : ∃ u : x.Kˣ, (u : x.K) = 1 + z ∧ Valued.v (u : x.K) = 1 := by
  have : Valued.v (1 + z) = 1 := (add_eq_iff h).2 (map_one _)
  exact ⟨Units.mk0 (1 + z) fun e => by simp [e] at this, rfl, this⟩
lemma val_div {y h : x.K} {k m : ℤ} (hy : Valued.v y = exp k) (hh : Valued.v h ≤ exp m) :
    Valued.v (h / y) ≤ exp (m - k) := by
  rw [map_div₀, hy, exp_sub]; gcongr; exact zero_le
lemma ne_of_val {y : x.K} {k : ℤ} (hy : Valued.v y = exp k) : y ≠ 0 := by
  rintro rfl; exact exp_ne_zero (hy.symm.trans (map_zero _))
lemma invCharacterExtendZero_add {m k : ℤ} (H : Tr χ m) (m0 : 0 < m) {y h : x.K} (hy : Valued.v y = exp k)
    (hh : Valued.v h ≤ exp (k - m)) : cz χ (y + h) = cz χ y := by
  have h1 := val_div hy hh
  obtain ⟨u, e, hu⟩ := ex_unit (exp_lt h1 (n := 0) (by omega))
  have := invCharacterExtendZero_mul (χ := χ) u y
  rw [H u hu (by simpa [e] using h1), e, add_mul, div_mul_cancel₀ _ (ne_of_val hy)] at this
  simpa using this
def sh (χ : x.Kˣ →* ℂˣ) (m : ℤ) (y : x.K) : ℂ := if Valued.v y = exp m then cz χ y else 0
lemma sh_add {m k : ℤ} (H : Tr χ m) (m0 : 0 < m) (y : x.K) {h : x.K} (hh : Valued.v h ≤ exp (k - m)) :
    sh χ k (y + h) = sh χ k y := by
  simp only [sh, add_eq_iff (exp_lt hh (show k - m < k by omega))]
  split_ifs with hy
  · exact invCharacterExtendZero_add H m0 hy hh
  · rfl
lemma sh_mul (a : x.Kˣ) (k : ℤ) (y : x.K) : sh χ k (a * y) = (χ a : ℂ)⁻¹ * sh χ (k + od a) y := by
  simp only [sh, mul_eq_iff (completion_valued_eq_exp_neg_ord₂ a), sub_neg_eq_add, invCharacterExtendZero_mul]; split_ifs <;> simp
lemma hasSupportAndPeriodLevel_characterFunction_int (hχ : Continuous χ) (k : ℤ) : HasSupportAndPeriodLevel (|k| + cond x χ + 1) (sh χ k) :=
  ⟨fun y h hh => sh_add ((tr_cond hχ).mono (n := cond x χ + 1) (by omega)) (by omega) y
      (hh.trans (exp_le_exp.2 (by have := neg_abs_le k; omega))),
    fun y hy => (by_contra fun e => hy (if_neg e) : Valued.v y = exp k).le.trans
      (exp_le_exp.2 (by have := le_abs_self k; omega))⟩
lemma tate_ram (h : cond x χ ≠ 0) : tate x χ ψ dx = ∫ y, sh χ (cond x χ + nPsi x ψ) y * ψ y ∂dx := by
  rw [tate, if_neg h, ← integral_indicator (isClosed_eq (cont_val x.v) continuous_const).measurableSet]
  congr 1; funext y
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, sh, cz]
  split_ifs <;> simp
lemma order_chosen_uniformizer_eq_one (x : Pt) : od (Classical.epsilon fun π : x.Kˣ => x.Unif π) = 1 := completion_ord_eq_iff.2
  (Classical.epsilon_spec (p := fun π : x.Kˣ => x.Unif π) ((ex_pi x.v).imp fun _ h => completion_ord_eq_iff.1 h))
lemma unr_eq (h : ∀ u ∈ CompletionUnits x.v, χ u = 1) {π : x.Kˣ} (hπ : od π = 1) (a : x.Kˣ) : χ a = χ π ^ od a := by
  have := h _ (split hπ a)
  rwa [map_mul, map_zpow, zpow_neg, mul_inv_eq_one] at this
lemma tate_unr (hχ : Continuous χ) (h : cond x χ = 0) {γ : x.Kˣ} (hγ : od γ = nPsi x ψ) :
    tate x χ ψ dx = χ γ * (x.q : ℂ) ^ nPsi x ψ * (dx.real x.O : ℝ) := by
  rw [tate, if_pos h, unr_eq ((cond_zero hχ).1 h) (order_chosen_uniformizer_eq_one x) γ, hγ, mul_zpow, Units.val_zpow_eq_zpow_val]
variable [dx.IsAddHaarMeasure]
lemma shell_zero (g : GoodPsi x ψ) (hχ : Continuous χ) (h : cond x χ ≠ 0) {m : ℤ} (hm : m ≠ cond x χ + nPsi x ψ) :
    ∫ y, sh χ m y * ψ y ∂dx = 0 := by
  rcases hm.lt_or_gt with l | l
  · obtain ⟨u, h1, h2, h3⟩ := by simpa only [Tr, not_forall] using not_tr h
    refine integral_eq_zero_of_unit_equivariant h1 (c := (χ u : ℂ)⁻¹) (fun y => ?_) (by simpa using h3)
    rw [sh_mul, mem_completionUnits_iff_ord.1 (mem_completionUnits_iff_valued.2 h1), add_zero, mul_assoc]
    unfold sh; split_ifs with hy
    · rw [show u * y = y + (u - 1) * y by ring, AddChar.map_add_eq_mul,
        psi_one g (mul_le_exp h2 hy.le (by omega)), mul_one]
    · simp
  · obtain ⟨z, h1, h2⟩ := psi_ne g
    refine int_tr (z := z) (fun y => ?_) h2
    rw [sh_add (tr_cond hχ) (by omega) y (h1.trans (exp_le_exp.2 (by omega))), AddChar.map_add_eq_mul,
      Circle.coe_mul]; ring
def phi (χ : x.Kˣ →* ℂˣ) : x.K → ℂ := if cond x χ = 0 then ind 0 else sh χ 0
lemma hasSupportAndPeriodLevel_characterTestFunction (hχ : Continuous χ) : HasSupportAndPeriodLevel (cond x χ + 1) (phi χ) := by
  unfold phi; split_ifs
  · exact (hasLevel_indicator₂ 0).mono (by simp only [abs_zero]; omega)
  · simpa using hasSupportAndPeriodLevel_characterFunction_int hχ 0
lemma phi_one : phi χ 1 = 1 := by
  have := invCharacterExtendZero_coe (χ := χ) 1
  unfold phi; split_ifs <;> simp_all [ind, sh]
lemma phi_hat (g : GoodPsi x ψ) (hχ : Continuous χ) {γ : x.Kˣ} (hγ : od γ = cond x χ + nPsi x ψ) (y : x.K) :
    ∫ z, phi χ z * ψ (z * y) ∂dx = (x.q : ℂ) ^ (-od γ) * (χ γ : ℂ)⁻¹ * tate x χ ψ dx * phi χ⁻¹ (γ * y) := by
  have q := q_ne x
  unfold phi
  rw [cond_inv]
  split_ifs with h
  · rw [h, Nat.cast_zero, zero_add] at hγ
    rw [int_ind_psi g, tate_unr hχ h hγ, hγ]
    simp only [ind, mul_le_iff (completion_valued_eq_exp_neg_ord₂ γ), hγ, zpow_neg]
    simp; split_ifs
    · field_simp
    · rfl
  by_cases y0 : y = 0
  · obtain ⟨u, h1, h3⟩ := by simpa only [not_forall] using mt (cond_zero hχ).2 h
    have : sh χ⁻¹ 0 0 = 0 := by simp [sh]
    simp only [y0, mul_zero, this, AddChar.map_zero_eq_one, Circle.coe_one, mul_one]
    refine integral_eq_zero_of_unit_equivariant (mem_completionUnits_iff_valued.1 h1) (c := (χ u : ℂ)⁻¹) (fun y => ?_) (by simpa using h3)
    rw [sh_mul, mem_completionUnits_iff_ord.1 h1, add_zero]
  lift y to x.Kˣ using Ne.isUnit y0
  have e := int_mul (dx := dx) y fun z => sh χ (-od y) z * ψ z
  simp only [sh_mul, neg_add_cancel, mul_assoc, integral_const_mul] at e
  simp only [mul_comm (y : x.K)] at e
  rw [inv_mul_eq_iff_eq_mul₀ (by simp)] at e
  rw [e, sh, ← Units.val_mul]
  split_ifs with k <;> rw [← neg_zero, ← completion_ord_eq_iff, completion_ord_mul] at k
  · rw [tate_ram h, ← hγ, show -od y = od γ by omega, show od y = -od γ by omega, invCharacterExtendZero_coe]
    simp; field_simp
  · rw [shell_zero g hχ h (by omega)]; simp
end ClassFieldsTheory.H
namespace ClassFieldsTheory
theorem tateNe : T.TateNe := fun x ψ dx χ g _ hχ h => by
  obtain ⟨γ, hγ⟩ := H.ex_val x (-(cond x χ + nPsi x ψ))
  have := (H.hasSupportAndPeriodLevel_characterTestFunction hχ).inv (dx := dx) g (fun z => by rw [H.phi_hat g hχ (completion_ord_eq_iff.2 hγ), h]; simp) 1
  rw [H.phi_one] at this
  exact one_ne_zero this
end ClassFieldsTheory
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.H
variable {x : Pt} {ψ : AddChar x.K Circle} {dx : Measure x.K} {χ α : x.Kˣ →* ℂˣ}
lemma sq_le {w : ℤᵐ⁰} {a : ℤ} : w ^ 2 ≤ exp (-a) ↔ w ≤ exp (-((a + 1) / 2)) := by
  by_cases h : w = 0
  · simp [h]
  · rw [← exp_log h, ← WithZero.exp_nsmul, exp_le_exp, exp_le_exp, nsmul_eq_mul]; push_cast; omega
lemma cz_mul_eq_inv_mul_cz (y : x.K) (h : y ≠ 0) : cz (χ * α) y = (χ (Units.mk0 y h) : ℂ)⁻¹ * cz α y := by
  simp [cz, h, mul_comm]
variable [dx.IsAddHaarMeasure]
include dx in
lemma stab_ex (g : GoodPsi x ψ) (hα : Continuous α) (h2 : 2 ≤ cond x α) : ∃ γ : x.Kˣ, ∀ u : x.Kˣ,
    Valued.v ((u : x.K) - 1) ≤ exp (-((cond x α + 1 : ℤ) / 2)) → (α u : ℂ) = ψ (((u : x.K) - 1) / γ) := by
  set b : ℤ := (cond x α + 1 : ℤ) / 2 with hb
  let θ : x.K → ℂ := fun z => ind (-b) z * cz α (1 + z)
  have key : ∀ (u : x.Kˣ) z, Valued.v ((u : x.K) - 1) ≤ exp (-b) → θ (z + (u - 1)) = (α u : ℂ)⁻¹ * θ z :=
    fun u z hu => by
      simp only [θ, ind, add_le_iff hu]
      split_ifs with hz
      · rw [one_mul, one_mul, ← invCharacterExtendZero_mul, show u * (1 + z) = (1 + (z + (u - 1))) + z * (u - 1) by ring,
          invCharacterExtendZero_add (k := 0) (tr_cond hα) (by omega) ((add_eq_iff (exp_lt ((add_le_iff hu).2 hz) (by omega))).2
            (map_one _)) (mul_le_exp hz hu (by omega))]
      · simp
  have lv : HasSupportAndPeriodLevel (cond x α) θ := ⟨fun z h hh => by
    obtain ⟨u, e, hu⟩ := ex_unit (exp_lt hh (n := 0) (by omega))
    have e' : (u : x.K) - 1 = h := by rw [e]; ring
    have := key u z (e' ▸ hh.trans (exp_le_exp.2 (by omega)))
    rw [tr_cond hα u hu (e' ▸ hh), e'] at this
    simpa using this, fun z hz => (by_contra fun e => hz (by simp only [θ, ind, if_neg e, zero_mul]) : Valued.v z ≤ exp (-b)).trans
      (exp_le_exp.2 (by omega))⟩
  have t0 : θ 0 ≠ 0 := by have := invCharacterExtendZero_coe (χ := α) 1; simp_all [θ, ind]
  obtain ⟨y, hy⟩ := not_forall.1 fun H => t0 (lv.inv (dx := dx) g H 0)
  have H : ∀ u : x.Kˣ, Valued.v ((u : x.K) - 1) ≤ exp (-b) → (α u : ℂ) = ψ (((u : x.K) - 1) * y) := fun u hu => by
    by_contra e
    refine hy (int_tr (z := u - 1) (c := (α u : ℂ)⁻¹ * ψ ((u - 1) * y)) (fun z => ?_) fun e' => e ?_)
    · rw [key u z hu, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul]; ring
    · exact (inv_mul_eq_one₀ (by simp)).1 e'
  have y0 : y ≠ 0 := by
    rintro rfl
    exact not_tr (χ := α) (by omega) fun u _ hu => Units.ext (by
      simpa using H u (hu.trans (exp_le_exp.2 (by omega))))
  exact ⟨(Units.mk0 y y0)⁻¹, by simpa using H⟩
omit [dx.IsAddHaarMeasure] in
lemma order_eq_conductor_add_level (g : GoodPsi x ψ) (hα : Continuous α) (h2 : 2 ≤ cond x α) {γ : x.Kˣ} (H : ∀ u : x.Kˣ,
    Valued.v ((u : x.K) - 1) ≤ exp (-((cond x α + 1 : ℤ) / 2)) → (α u : ℂ) = ψ (((u : x.K) - 1) / γ)) :
    od γ = cond x α + nPsi x ψ := by
  refine le_antisymm ?_ (not_lt.1 fun l => not_tr (χ := α) (by omega) fun u _ hu => Units.ext ?_)
  · have := (trivial_iff_le_conductor x g (od γ - cond x α)).1 fun w hw => Circle.ext (by
      have h1 := mul_le_exp (k := -cond x α) (completion_valued_eq_exp_neg_ord₂ γ).le hw (by omega)
      obtain ⟨u, e, hu⟩ := ex_unit (exp_lt h1 (n := 0) (by omega))
      have e' : (u : x.K) - 1 = γ * w := by rw [e]; ring
      have := H u (e' ▸ h1.trans (exp_le_exp.2 (by omega)))
      rw [tr_cond hα u hu (e' ▸ h1), e'] at this
      simpa using this.symm)
    omega
  · rw [H u (hu.trans (exp_le_exp.2 (by omega))),
      psi_one g ((val_div (completion_valued_eq_exp_neg_ord₂ γ) hu).trans (exp_le_exp.2 (by omega)))]; simp
omit [dx.IsAddHaarMeasure] in
lemma cond_mul (hα : Continuous α) (hχ : Continuous χ) (h : cond x χ < cond x α) : cond x (χ * α) = cond x α := by
  have t : Tr χ (cond x α - 1) := (tr_cond hχ).mono (by omega)
  refine le_antisymm (cond_le fun u a b => by
    rw [MonoidHom.mul_apply, t.mono (n := cond x α) (by omega) u a b, tr_cond hα u a b, mul_one])
    (not_lt.1 fun l => not_tr (χ := α) (by omega) fun u a b => ?_)
  have := (tr_cond (χ := χ * α) (hχ.mul hα)).mono (n := cond x α - 1) (by omega) u a b
  rwa [MonoidHom.mul_apply, t u a b, one_mul] at this
lemma stab_tate (g : GoodPsi x ψ) (hα : Continuous α) (h2 : 2 ≤ cond x α) {γ : x.Kˣ} (H : ∀ u : x.Kˣ,
    Valued.v ((u : x.K) - 1) ≤ exp (-((cond x α + 1 : ℤ) / 2)) → (α u : ℂ) = ψ (((u : x.K) - 1) / γ))
    (hχ : Continuous χ) (h : 2 * cond x χ < cond x α) : tate x (χ * α) ψ dx = χ γ * tate x α ψ dx := by
  have hγ := order_eq_conductor_add_level g hα h2 H
  have hc := cond_mul hα hχ (by omega)
  set b : ℤ := (cond x α + 1 : ℤ) / 2 with hb
  rw [tate_ram (by omega), tate_ram (by omega), hc, ← hγ, ← integral_const_mul, ← sub_eq_zero]
  have i1 := int_psi (dx := dx) g (hasSupportAndPeriodLevel_characterFunction_int (χ := χ * α) (hχ.mul hα) (od γ)).int continuous_id
  have i2 := (int_psi (dx := dx) g (hasSupportAndPeriodLevel_characterFunction_int hα (od γ)).int continuous_id).const_mul (χ γ : ℂ)
  simp only [id] at i1 i2
  rw [← integral_sub i1 i2]
  have := fourierInversion_fubini g (i1.sub i2) (-b) (γ : x.K)⁻¹
  set f : x.K → ℂ := fun y => sh (χ * α) (od γ) y * ψ y - χ γ * (sh α (od γ) y * ψ y) with hf
  change ∫ z, ind (-b) z * ∫ y, f y * _ ∂dx ∂dx = _ * ∫ y, f y * _ ∂dx at this
  have e1 : ∀ z, ind (-b) z * ∫ y, f y * ψ (z * (y - (γ : x.K)⁻¹)) ∂dx = ind (-b) z * ∫ y, f y ∂dx := fun z => by
    unfold ind; split_ifs with hz
    swap; · simp
    obtain ⟨u, e, hu⟩ := ex_unit (exp_lt hz (n := 0) (by omega))
    have e' : (u : x.K) - 1 = z := by rw [e]; ring
    have k := int_mul (dx := dx) u f
    rw [mem_completionUnits_iff_ord.1 (mem_completionUnits_iff_valued.2 hu), zpow_zero, one_mul] at k
    rw [← k]; congr 2; funext y
    simp only [hf, sh_mul, mem_completionUnits_iff_ord.1 (mem_completionUnits_iff_valued.2 hu), add_zero, MonoidHom.mul_apply,
      (tr_cond hχ).mono (n := b) (by omega) u hu (e' ▸ hz), one_mul, H u (e' ▸ hz), e']
    rw [e, add_mul, one_mul, mul_sub, AddChar.map_add_eq_mul, AddChar.map_sub_eq_div, div_eq_mul_inv z]
    push_cast; ring
  have e2 : ∀ y, f y * ind (nPsi x ψ - -b) (y - (γ : x.K)⁻¹) = 0 := fun y => by
    unfold ind; split_ifs with hy
    swap; · simp
    simp only [hf, sh]; split_ifs with hs
    swap; · simp
    have y0 := ne_of_val hs
    have : χ (γ * Units.mk0 y y0) = 1 := tr_cond hχ _ (by
      rw [Units.val_mul, ← exp_zero, mul_eq_iff (completion_valued_eq_exp_neg_ord₂ γ)]; simpa using hs) (by
      rw [show ((γ * Units.mk0 y y0 : x.Kˣ) : x.K) - 1 = γ * (y - (γ : x.K)⁻¹) by simp [mul_sub]]
      exact mul_le_exp (completion_valued_eq_exp_neg_ord₂ γ).le hy (by omega))
    rw [map_mul, mul_eq_one_iff_eq_inv] at this
    rw [cz_mul_eq_inv_mul_cz y y0, this]; simp [mul_assoc]
  simp only [e1, e2, integral_mul_const, int_ind, integral_zero, mul_zero] at this
  simpa [zpow_ne_zero _ (q_ne x), vol_pos.ne'] using this
end ClassFieldsTheory.H
namespace ClassFieldsTheory
theorem stab : T.Stab := fun x ψ dx α g _ hα h2 => by
  simp only [H.sq_le]
  exact ⟨H.stab_ex (dx := dx) g hα h2, fun γ hγ => ⟨H.order_eq_conductor_add_level g hα h2 hγ, fun χ hχ h =>
    ⟨H.cond_mul hα hχ (by omega), H.stab_tate g hα h2 hγ hχ h⟩⟩⟩
end ClassFieldsTheory
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.H
lemma int_avg {G Q : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G}
    [μ.IsAddRightInvariant] [Fintype Q] (H : G → Prop) (Hs : ∀ a b, H a → H b → H (a - b)) (r : Q → G) {F η : G → ℂ}
    (hη : ∀ g, η g = if H g then 1 else 0) (iη : Integrable η μ) (h1 : ∀ g h, H h → F (g + h) = F g)
    (h2 : ∀ g, F g ≠ 0 → ∃ q, H (g - r q)) (h3 : ∀ q q', H (r q - r q') → q = q') :
    ∫ g, F g ∂μ = (∫ g, η g ∂μ) * ∑ q, F (r q) := by
  have : F = fun g => ∑ q, η (g - r q) * F (r q) := by
    funext g
    have e : ∀ q, H (g - r q) → F (r q) = F g := fun q hq => by rw [← h1 _ _ hq, add_sub_cancel]
    by_cases h : F g = 0
    · rw [h, Finset.sum_eq_zero fun q _ => ?_]
      rw [hη]; split_ifs with hq
      · rw [e q hq, h, mul_zero]
      · simp
    · obtain ⟨q, hq⟩ := h2 g h
      rw [Finset.sum_eq_single q (fun q' _ n => ?_) (by simp), hη, if_pos hq, one_mul, e q hq]
      rw [hη, if_neg fun hq' => n (h3 _ _ (by simpa using Hs _ _ hq hq')), zero_mul]
  conv_lhs => rw [this]
  rw [integral_finsetSum _ fun q _ => (iη.comp_sub_right _).mul_const _, Finset.mul_sum]
  simp only [integral_mul_const, integral_sub_right_eq_self η]
variable {k : Fld} [NumberField k]
def al (v : Pl k) : k →+* (ptV k v).K := algebraMap k (FinitePlaceCompletion v)
lemma valuation_toCompletion (v : Pl k) (a : k) : Valued.v (al v a) = v.valuation k a := val_alg v a
lemma valuation_toCompletion_integer_le_one (v : Pl k) (a : 𝓞 k) : Valued.v (al v a) ≤ 1 := (valuation_toCompletion v a).trans_le (v.valuation_le_one a)
lemma valuation_toCompletion_natCast_le_one (v : Pl k) (n : ℕ) : Valued.v (al v n) ≤ 1 := by simpa using valuation_toCompletion_integer_le_one v n
lemma int_of {q : k} (h : ∀ v, Valued.v (al v q) ≤ 1) : ∃ a : 𝓞 k, (a : k) = q :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one k q fun v => (valuation_toCompletion v q).symm.trans_le (h v)
lemma valuation_toCompletion_eventually_le_one (q : k) : ∀ᶠ v in cofinite, Valued.v (al v q) ≤ 1 := by
  by_cases h : q = 0
  · simp [h]
  · exact (val_one_ae h).mono fun v e => ((valuation_toCompletion v q).trans e).le
lemma al_ne (v : Pl k) {q : k} (h : q ≠ 0) : Valued.v (al v q) ≠ 0 := by simpa using h
lemma approx (z : ∀ v, (ptV k v).K) (hz : ∀ᶠ v in cofinite, Valued.v (z v) ≤ 1) {N : k} (hN : N ≠ 0) :
    ∃ q : k, ∀ v, Valued.v (z v - al v q) ≤ Valued.v (al v N) := by
  obtain ⟨q, -, h⟩ := SymplecticTransfer.IteratedFiniteDifferences.strong_approx (F := k) (fun v => (z v * al v N⁻¹ : (ptV k v).K))
    ((hz.and (valuation_toCompletion_eventually_le_one N⁻¹)).mono fun v h => (SymplecticTransfer.mem_int_iff _).1 (show Valued.v (z v * al v N⁻¹) ≤ 1 by
      rw [map_mul]; exact mul_le_one' h.1 h.2)) ∅ one_pos
  refine ⟨N * q, fun v => ?_⟩
  have : Valued.v (z v * al v N⁻¹ - al v q) ≤ 1 := (SymplecticTransfer.mem_int_iff _).2 (h v (by simp))
  rw [show z v - al v (N * q) = al v N * (z v * al v N⁻¹ - al v q) by
    rw [mul_sub, mul_left_comm, ← map_mul, mul_inv_cancel₀ hN, map_one, mul_one, map_mul], map_mul]
  exact mul_le_of_le_one_right' this
abbrev ps (v : Pl k) : AddChar (ptV k v).K Circle := psi (ptV k v)
lemma ps_int {v : Pl k} {y} (h : Valued.v y ≤ 1) : ps v y = 1 := (psi_std (ptV k v)).1 y h
lemma ps_ap {v : Pl k} {y : (ptV k v).K} {q : k} (h1 : Valued.v (y - al v q) ≤ 1)
    (h2 : ∀ w ≠ v, Valued.v (al w q) ≤ 1) : ps v y = eT q :=
  (psi_std (ptV k v)).eq (q := q) ⟨h1, fun w hw => (valuation_toCompletion w q).symm.trans_le (h2 w hw)⟩
lemma single_ae (v : Pl k) (y : (ptV k v).K) :
    ∀ᶠ w in cofinite, Valued.v (Pi.single (M := fun v => (ptV k v).K) v y w) ≤ 1 :=
  (eventually_cofinite_ne v).mono fun w hw => by rw [Pi.single_eq_of_ne hw]; simp
lemma eT_prod (T : Finset (Pl k)) : ∀ q : k, (∀ v ∉ T, Valued.v (al v q) ≤ 1) → eT q = ∏ v ∈ T, ps v (al v q) := by
  induction T using Finset.induction_on with
  | empty => intro q h; obtain ⟨a, rfl⟩ := int_of fun v => h v (by simp); simp [eT_int]
  | insert v T hv ih =>
    intro q h
    obtain ⟨r, hr⟩ := approx _ (single_ae v (al v q)) one_ne_zero
    simp only [map_one] at hr
    have h1 : Valued.v (al v q - al v r) ≤ 1 := by simpa using hr v
    have h2 : ∀ w ≠ v, Valued.v (al w r) ≤ 1 := fun w hw => by simpa [hw] using hr w
    rw [Finset.prod_insert hv, ps_ap h1 h2, ← add_sub_cancel r q, AddChar.map_add_eq_mul, ih (q - r) fun w hw => ?_]
    · congr 1
      refine Finset.prod_congr rfl fun w hw => ?_
      rw [map_add (al w), AddChar.map_add_eq_mul, ps_int (h2 w (by rintro rfl; exact hv hw)), one_mul]
    · rw [map_sub]
      by_cases e : w = v
      · rwa [e]
      · exact Valuation.map_sub_le _ (h w (by simp [e, hw])) (h2 w e)
lemma dual_loc {y : k} (h : ∀ a : 𝓞 k, eT (a * y) = 1) (v : Pl k) {z} (hz : Valued.v z ≤ 1) :
    ps v (z * al v y) = 1 := by
  obtain ⟨⟨D, D0⟩, b, hb⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors (𝓞 k)) y
  have hD : ∀ w (t : (ptV k w).K), Valued.v t ≤ Valued.v (al w D) → Valued.v (t * al w y) ≤ 1 := fun w t ht => by
    have := valuation_toCompletion_integer_le_one w b
    rw [RingOfIntegers.coe_eq_algebraMap, hb, Algebra.smul_def, map_mul, map_mul] at this
    rw [map_mul]; exact (mul_le_mul_left ht _).trans this
  obtain ⟨q, hq⟩ := approx _ (single_ae v z) (N := D) (by simpa using nonZeroDivisors.ne_zero D0)
  have h1 : Valued.v (z - al v q) ≤ Valued.v (al v D) := by simpa using hq v
  have h2 : ∀ w ≠ v, Valued.v (al w q) ≤ Valued.v (al w D) := fun w hw => by simpa [hw] using hq w
  obtain ⟨a, rfl⟩ := int_of (q := q) fun w => by
    by_cases e : w = v
    · subst e; simpa using Valuation.map_sub_le _ hz (h1.trans (valuation_toCompletion_integer_le_one _ _))
    · exact (h2 w e).trans (valuation_toCompletion_integer_le_one _ _)
  rw [← h a]
  exact ps_ap (by rw [map_mul, ← sub_mul]; exact hD _ _ h1) fun w hw => by rw [map_mul]; exact hD _ _ (h2 w hw)
def lu (v : Pl k) : kˣ →* (ptV k v).Kˣ := Units.map (al v).toMonoidHom
lemma coe_localUnit_eq_toCompletion (v : Pl k) (u : kˣ) : (lu v u : (ptV k v).K) = al v u := rfl
lemma prod_formula (u : kˣ) (T : Finset (Pl k)) (h : ∀ v ∉ T, od (lu v u) = 0) :
    ∏ v ∈ T, ((ptV k v).q : ℝ) ^ od (lu v u) = |(Algebra.norm ℚ (u : k) : ℚ)| := by
  have := FinitePlace.prod_eq_inv_abs_norm u.ne_zero
  simp only [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm,
    FinitePlace.equivHeightOneSpectrum_symm_apply] at this
  have e : ∀ v : Pl k, ‖FinitePlace.embedding v (u : k)‖ = (((ptV k v).q : ℝ) ^ od (lu v u))⁻¹ := fun v => by
    rw [← zpow_neg, residueCard_cast_eq]; exact SymplecticTransfer.norm_of_val _ (completion_valued_eq_exp_neg_ord₂ (lu v u))
  simp only [e] at this
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ fun v hv => by_contra fun n => hv (by simp [h v n]),
    Finset.prod_inv_distrib] at this
  exact inv_injective (by rw [this]; simp)
lemma exists_level (S : Finset (Pl k)) (m : Pl k → ℤ) : ∃ N : ℕ, 0 < N ∧ ∀ v ∈ S, Valued.v (al v N) ≤ exp (-m v) := by
  have h : ∀ v : Pl k, Valued.v (al v (Ideal.absNorm v.asIdeal ^ (m v).natAbs : ℕ)) ≤ exp (-m v) := fun v => by
    have : Valued.v (al v (Ideal.absNorm v.asIdeal : ℕ)) ≤ exp (-1) := by
      have := (v.valuation_lt_one_iff_mem (K := k) _).2 (Ideal.absNorm_mem v.asIdeal)
      rw [← lt_mul_exp_iff_le exp_ne_zero, ← exp_add, valuation_toCompletion]
      simpa using this
    rw [Nat.cast_pow, map_pow, map_pow]
    refine (pow_le_pow_left' this _).trans ?_
    rw [← WithZero.exp_nsmul, exp_le_exp]; simp [le_abs_self]
  refine ⟨∏ v ∈ S, Ideal.absNorm v.asIdeal ^ (m v).natAbs, Finset.prod_pos fun v _ => pow_pos
    (Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot)) _, fun v hv => ?_⟩
  rw [← Finset.mul_prod_erase _ _ hv, Nat.cast_mul, map_mul, map_mul]
  exact (mul_le_of_le_one_right' (valuation_toCompletion_natCast_le_one v _)).trans (h v)
end ClassFieldsTheory.H
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.H IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.X
variable {x : Pt} {ψ ψ' : AddChar x.K Circle} {dx dy : Measure x.K} {χ : x.Kˣ →* ℂˣ}
lemma dual_fin (g : GoodPsi x ψ) (g' : GoodPsi x ψ') (m : ℤ) :
    ∃ y : x.K, ∀ u, Valued.v u ≤ exp m → ψ' u = ψ (u * y) := by
  obtain ⟨dx, _, -⟩ := exists_haar x one_pos
  let θ : x.K → ℂ := fun z => H.ind m z * (ψ' z : ℂ)⁻¹
  have key : ∀ u z, Valued.v u ≤ exp m → θ (z + u) = (ψ' u : ℂ)⁻¹ * θ z := fun u z hu => by
    simp only [θ, H.ind, add_le_iff hu, AddChar.map_add_eq_mul, Circle.coe_mul]; ring
  have lv : HasSupportAndPeriodLevel (|m| + |nPsi x ψ'|) θ := ⟨fun z h hh => by
    have a := neg_abs_le m; have b := neg_abs_le (nPsi x ψ'); have c := abs_nonneg m
    have d := abs_nonneg (nPsi x ψ')
    rw [key h z (hh.trans (exp_le_exp.2 (by omega))), psi_one g' (hh.trans (exp_le_exp.2 (by omega)))]; simp,
    fun z hz => (by_contra fun e => hz (by simp only [θ, H.ind, if_neg e, zero_mul]) : Valued.v z ≤ exp m).trans
      (exp_le_exp.2 (by have := le_abs_self m; have := abs_nonneg (nPsi x ψ'); omega))⟩
  have t0 : θ 0 ≠ 0 := by simp [θ, H.ind]
  obtain ⟨y, hy⟩ := not_forall.1 fun H => t0 (lv.inv (dx := dx) g H 0)
  refine ⟨y, fun u hu => Circle.ext (by_contra fun e => ?_)⟩
  refine hy (int_tr (z := u) (c := (ψ' u : ℂ)⁻¹ * ψ (u * y)) (fun z => ?_) fun e' => e ?_)
  · rw [key u z hu, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul]; ring
  · exact (inv_mul_eq_one₀ (by simp)).1 e'
lemma dual (g : GoodPsi x ψ) (g' : GoodPsi x ψ') : ∃ a : x.Kˣ, ∀ u, ψ' u = ψ (a * u) := by
  let S : ℕ → Set x.K := fun k => {y | ∀ u, Valued.v u ≤ exp (nPsi x ψ' + k) → ψ' u = ψ (u * y)}
  have cl : ∀ k, IsClosed (S k) := fun k => by
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_eq continuous_const (g.1.comp (by fun_prop))
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun k y hy u hu => hy u (hu.trans (exp_le_exp.2 (by push_cast; omega)))) (fun k => dual_fin g g' _)
    ((cpt_le x (nPsi x ψ - nPsi x ψ')).of_isClosed_subset (cl 0) fun y hy => by
      by_cases y0 : y = 0
      · simp [y0]
      lift y to x.Kˣ using Ne.isUnit y0
      have := (trivial_iff_le_conductor x g (nPsi x ψ' - od y)).1 fun w hw => by
        have h1 : Valued.v (((y⁻¹ : x.Kˣ) : x.K) * w) ≤ exp (nPsi x ψ') :=
          mul_le_exp (completion_valued_eq_exp_neg_ord₂ _).le hw (by rw [← zpow_neg_one, completion_ord_zpow]; omega)
        have := hy _ (h1.trans (exp_le_exp.2 (by simp)))
        rw [psi_one g' h1, mul_right_comm] at this
        simpa using this.symm
      exact (completion_valued_eq_exp_neg_ord₂ y).le.trans (exp_le_exp.2 (by omega))) cl
  have H : ∀ u, ψ' u = ψ (y * u) := fun u => by
    rw [mul_comm]
    by_cases u0 : u = 0
    · simp [u0]
    exact Set.mem_iInter.1 hy (log (Valued.v u) - nPsi x ψ').toNat u ((le_exp_iff u0).2 (by omega))
  exact ⟨Units.mk0 y (by rintro rfl; exact g'.2 (DFunLike.ext _ _ fun u => by simpa using H u)), H⟩
lemma nPsi_eq_nPsi_add_od (g : GoodPsi x ψ) (g' : GoodPsi x ψ') {a : x.Kˣ} (h : ∀ u, ψ' u = ψ (a * u)) :
    nPsi x ψ' = nPsi x ψ + od a := by
  refine eq_of_forall_le_iff fun n => ?_
  rw [← trivial_iff_le_conductor x g', ← sub_le_iff_le_add, ← trivial_iff_le_conductor x g]
  refine ⟨fun H u hu => ?_, fun H u hu => (h u).trans (H _ (mul_le_exp (completion_valued_eq_exp_neg_ord₂ a).le hu (by omega)))⟩
  have := H (((a⁻¹ : x.Kˣ) : x.K) * u) (mul_le_exp (completion_valued_eq_exp_neg_ord₂ _).le hu (by rw [← zpow_neg_one, completion_ord_zpow]; omega))
  simpa [h] using this
lemma tate_psi [dx.IsAddHaarMeasure] (g : GoodPsi x ψ) (g' : GoodPsi x ψ') {a : x.Kˣ} (h : ∀ u, ψ' u = ψ (a * u))
    (hχ : Continuous χ) : tate x χ ψ' dx = χ a * ((x.q : ℂ) ^ od a * tate x χ ψ dx) := by
  have e := nPsi_eq_nPsi_add_od g g' h
  by_cases c : cond x χ = 0
  · obtain ⟨γ, hγ⟩ := ex_val x (-nPsi x ψ)
    rw [← completion_ord_eq_iff] at hγ
    rw [tate_unr hχ c hγ, tate_unr hχ c (γ := γ * a) (by rw [completion_ord_mul, hγ, e]), e, zpow_add₀ (q_ne x)]
    simp; ring
  · rw [tate_ram c, tate_ram c, ← int_mul a, ← integral_const_mul, e]
    congr 1; funext y
    rw [sh_mul, h, add_assoc]; field_simp
lemma tate_smul (c : NNReal) : tate x χ ψ (c • dx) = (c : ℝ) * tate x χ ψ dx := by
  unfold tate; split_ifs
  · simp; ring
  · rw [Measure.restrict_smul, integral_smul_nnreal_measure]; simp [NNReal.smul_def]
lemma tate_meas (dx dy : Measure x.K) [dx.IsAddHaarMeasure] [dy.IsAddHaarMeasure] :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ χ ψ, tate x χ ψ dy = c * tate x χ ψ dx :=
  ⟨((dy.addHaarScalarFactor dx : ℝ) : ℂ), by
    exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure dy dx).ne', fun χ ψ => by
    rw [← tate_smul, ← Measure.isAddLeftInvariant_eq_smul]⟩
lemma tate_transport {x' : Pt} (F : x.K ≃+* x'.K) (hF : Continuous F) (hF' : Continuous F.symm)
    (hv : ∀ a, Valued.v (F a) = Valued.v a) (hq : x.q = x'.q) {χ' : x'.Kˣ →* ℂˣ} {ψ' : AddChar x'.K Circle}
    (hχ : Continuous χ) (hχ' : Continuous χ') (e : ∀ a, χ' (A.un F.toRingHom a) = χ a) (e' : ∀ a, ψ' (F a) = ψ a) :
    tate x' χ' ψ' (dx.map F) = tate x χ ψ dx := by
  have su : ∀ a', ∃ a, A.un F.toRingHom a = a' := fun a' => ⟨A.un F.symm.toRingHom a', Units.ext (by simp)⟩
  have uv : ∀ a, (A.un F.toRingHom a : x'.K) = F a := fun _ => rfl
  have c : cond x' χ' = cond x χ := by
    unfold WeilDeligneTheory.cond; congr 1; ext m
    simp only [Set.mem_ofPred_eq]
    rw [Function.Surjective.forall su]
    simp only [uv, e, hv]
    refine forall_congr' fun a => ?_
    rw [← map_one F, ← map_sub, hv]
  have n : nPsi x' ψ' = nPsi x ψ := by
    unfold nPsi; congr 1; ext m
    simp only [Set.mem_ofPred_eq]
    rw [F.surjective.forall]
    simp only [hv, e']
  let E : x.K ≃ᵐ x'.K := (Homeomorph.mk F.toEquiv hF hF').toMeasurableEquiv
  change tate x' χ' ψ' (dx.map E) = _
  by_cases h : cond x χ = 0
  · obtain ⟨γ, hγ⟩ := ex_val x (-nPsi x ψ)
    rw [tate_unr hχ h (completion_ord_eq_iff.2 hγ), tate_unr hχ' (c ▸ h) (γ := A.un F.toRingHom γ)
      (completion_ord_eq_iff.2 (by rw [uv, hv, hγ, n])), e, n, hq, measureReal_def, measureReal_def, E.map_apply]
    congr 4; ext a; exact Iff.of_eq (congrArg (· ≤ 1) (hv a))
  · rw [tate_ram h, tate_ram (c ▸ h), integral_map_equiv, c, n]
    congr 1; funext y
    change sh _ _ (F y) * ψ' (F y) = _
    rw [e', sh, sh, hv]
    by_cases y0 : y = 0
    · simp [y0]
    lift y to x.Kˣ using Ne.isUnit y0
    rw [← uv, invCharacterExtendZero_coe, invCharacterExtendZero_coe, e]
end ClassFieldsTheory.X
end
end
