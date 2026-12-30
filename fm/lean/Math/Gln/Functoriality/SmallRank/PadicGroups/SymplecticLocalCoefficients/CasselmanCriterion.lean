import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.LeviSubgroups
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalStatement
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
import Gln.Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.WhittakerHeredity
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.WhittakerFunctional
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.GindikinKarpelevichPositivity
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.WhittakerCompatibility
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.Symplectic
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.CompactIntegration
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.MajorantBound
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SurjectivitySpectrum
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WeakCasselmanCriterion
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.Jac.JD LocalHarmonicAnalysis.SquareIntegrableExponents
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : JD v ι G) {μ ν x κ : ι → ℤ} {m : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {z : ℂ} (w : ι → ι → ℝ)
theorem lim_le {a c A C : ℝ} {N : ℕ} (N0 : 0 < N) (c0 : 0 ≤ c) (A0 : 0 < A) (h : ∀ k : ℕ, a ^ (N * k) * A ≤ c ^ (N * k) * C) :
    a ≤ c := not_lt.1 fun lt => by
  have l0 : 0 < a := c0.trans_lt lt
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (c / a) ^ N) (by positivity)
    (pow_lt_one₀ (by positivity) ((div_lt_one l0).2 lt) N0.ne')).mul_const C
  rw [zero_mul] at this
  refine absurd (ge_of_tendsto' this fun k => (?_ : A ≤ _)) (not_le.2 A0)
  rw [← pow_mul, div_pow, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]; exact h k
theorem unit_norm {ip} (hp : IsInvariantInnerProduct π ip) [Nontrivial V] {g} {d : ℂ} (hd : π g = d • 1) : ‖d‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have xn : ip x x ≠ 0 := fun e => by simpa [e] using hp.1 x hx
  have := congrArg norm (hp.2.2 g x x)
  simp only [hd, LinearMap.smul_apply, Module.End.one_apply, map_smulₛₗ, smul_eq_mul, norm_mul, RingHom.id_apply,
    Complex.norm_conj, ← mul_assoc] at this
  have := mul_right_cancel₀ (norm_ne_zero_iff.2 xn) (this.trans (one_mul _).symm)
  nlinarith [norm_nonneg d]
open Classical in
def NegModulusExponent (κ x : ι → ℤ) : ℝ := ∑ a, ∑ b, if D.r a b ∧ κ b < κ a then w a b * (x a - x b) else 0
theorem Sw_add_right (κ x y : ι → ℤ) : NegModulusExponent D w κ (x + y) = NegModulusExponent D w κ x + NegModulusExponent D w κ y := by
  simp only [NegModulusExponent, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> push_cast <;> ring
def SwH (κ : ι → ℤ) : (ι → ℤ) →+ ℝ := AddMonoidHom.mk' (NegModulusExponent D w κ) (Sw_add_right D w κ)
theorem Sw_eq_of_refines {κ'} (h : ∀ a b, D.r a b → κ a < κ b → κ' a < κ' b) (c : ∀ a b, D.r a b → κ a = κ b → x a = x b) :
    NegModulusExponent D w κ' x = NegModulusExponent D w κ x := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
  classical
  by_cases r : D.r a b
  · rcases lt_trichotomy (κ b) (κ a) with e | e | e
    · simp [e, h _ _ (D.r.symm r) e]
    · simp [c _ _ r e.symm]
    · simp [e.not_gt, (h _ _ r e).not_gt]
  · simp [r]
theorem Sw_eq_add_Sw_levi (h : κ ∈ D.Λ) {κ'} (h1 : ∀ a b, κ a < κ b → κ' a < κ' b)
    (h2 : ∀ a b, κ a = κ b → (κ' a ≤ κ' b ↔ ν a ≤ ν b)) : NegModulusExponent D w κ' x = NegModulusExponent D w κ x + NegModulusExponent (D.levi κ h) w ν x := by
  classical
  simp only [NegModulusExponent, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e0 : (D.levi κ h).r a b ↔ D.r a b ∧ κ a = κ b := Iff.rfl
  rw [e0]
  rcases lt_trichotomy (κ b) (κ a) with e | e | e
  · simp [e, h1 _ _ e, e.ne']
  · simp [e, lt_iff_lt_of_le_iff_le (h2 _ _ e.symm)]
  · simp [e.not_gt, (h1 _ _ e).not_gt, e.ne]
theorem Sw_neg_neg_of_symm (hw : ∀ a b, w a b = w b a) : NegModulusExponent D w (-x) (-x) = NegModulusExponent D w x x := by
  classical
  rw [NegModulusExponent, NegModulusExponent, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have : D.r b a ↔ D.r a b := ⟨D.r.symm, D.r.symm⟩
  simp only [this, Pi.neg_apply, neg_lt_neg_iff, hw b a]
  split_ifs <;> simp; left; ring
def Wall (π : Representation ℂ G V) (κ : ι → ℤ) : Prop := ∃ l : V →ₗ[ℂ] ℂ, l ≠ 0 ∧ (∀ u ∈ D.U κ, ∀ y, l (π u y) = l y) ∧
  ∀ x ∈ D.Λ, (∀ a b, D.r a b → κ a = κ b → x a = x b) →
    ∃ c : ℂ, ‖c‖ ^ 2 = qv v ^ (-NegModulusExponent D w κ x) ∧ ∀ y, l (π (D.t x) y) = c * l y
theorem wall_zero_of_unitary_central (hi : Irred π) (hu : D.HasUnitaryCentralScalars π) : Wall D w π 0 := by
  have := hi.1
  obtain ⟨y, hy⟩ := exists_ne (0 : V)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hy
  refine ⟨l, fun e => by simp [e] at hl, fun u hu y => by simp_all [D.U_zero], fun x hx c => ?_⟩
  obtain ⟨d, d1, hd⟩ := hu x hx fun a b r => c a b r rfl
  exact ⟨d, by simp [d1, NegModulusExponent], fun y => by simp [hd]⟩
theorem quot (hs : Smooth π) (hi : Irred π) (h : κ ∈ D.Λ) {l : V →ₗ[ℂ] ℂ} (l0 : l ≠ 0)
    (hl : ∀ u ∈ D.U κ, ∀ y, l (π u y) = l y) : ∃ (σ : AutomorphicComparison.Rp (D.L κ)) (q : V →ₗ[ℂ] σ.Y), σ.Good ∧ IsParabolicModuleMap π (D.U κ) σ.π q ∧
      Function.Surjective q ∧ ∀ x ∈ D.Λ, (D.levi κ h).Cen x → ∀ c : ℂ, (∀ y, l (π (D.t x) y) = c * l y) →
        ∀ y, q (π (D.t x) y) = c • q y := by
  let S : Set (V ⧸ cv π (D.U κ)) := {s | ∃ x ∈ D.Λ, (D.levi κ h).Cen x ∧ ∃ c : ℂ, (∀ y, l (π (D.t x) y) = c * l y) ∧
    ∃ y, s = Submodule.Quotient.mk (π (D.t x) y - c • y)}
  let A := Submodule.span ℂ S
  have hA : Jac.Inv (D.jac π κ) A := fun g s hs => by
    refine (Submodule.span_le (p := A.comap (D.jac π κ g))).2 ?_ hs
    rintro _ ⟨x, hx, c, d, hd, y, rfl⟩
    refine Submodule.subset_span ⟨x, hx, c, d, hd, π g y, ?_⟩
    have := congrArg Subtype.val ((D.levi κ h).t_cen hx c g)
    simp only [Subgroup.coe_mul, D.levi_t h hx] at this
    rw [jac_mk, map_sub, map_smul, ← pi_mul, ← pi_mul, this]
  let l' := (cv π (D.U κ)).liftQ l fun y => map_eq_zero_of_mem_coinvariantKernel hl
  have : Nontrivial (_ ⧸ A) := Submodule.Quotient.nontrivial_iff.2 fun e => l0 (LinearMap.ext fun y => by
    refine (Submodule.span_le (p := LinearMap.ker l')).2 ?_ (e.ge (Submodule.mem_top (x := Submodule.Quotient.mk y)))
    rintro _ ⟨x, hx, c, d, hd, y, rfl⟩
    simp [l', hd, -Submodule.Quotient.mk_sub])
  obtain ⟨B, hB, hi'⟩ := exists_max (π := quo _ A hA) (by
    classical
    obtain ⟨T, hT⟩ := D.jac_fg h hs (irr_fg hi)
    exact ⟨T.image A.mkQ, by rw [Finset.coe_image, ← (eqOn_mkQ hA).gen, hT]; simp⟩)
  refine ⟨⟨_, quo _ B hB⟩, B.mkQ ∘ₗ A.mkQ ∘ₗ (cv π (D.U κ)).mkQ, ⟨smooth_quo (smooth_quo (D.jac_smooth hs) hA) hB, hi'⟩,
    ⟨fun _ _ => rfl, fun u hu x => congrArg (B.mkQ ∘ₗ A.mkQ) (D.jac_pmap.2 u hu x)⟩,
    B.mkQ_surjective.comp (A.mkQ_surjective.comp (Submodule.mkQ_surjective _)), fun x hx c d hd y => ?_⟩
  rw [← map_smul, ← sub_eq_zero, ← map_sub]
  exact (congrArg B.mkQ ((Submodule.Quotient.mk_eq_zero A).2 (Submodule.subset_span ⟨x, hx, c, d, hd, y, rfl⟩))).trans
    (map_zero _)
theorem U_mono {κ'} (h : ∀ a b, D.r a b → κ a < κ b → κ' a < κ' b) : D.U κ ≤ D.U κ' := fun u hu =>
  mem_unipotentRadicalGL.2 fun a b e => by
    by_cases r : D.r a b
    · exact mem_unipotentRadicalGL.1 hu a b (not_lt.1 fun e' => (h _ _ (D.r.symm r) e').not_ge e)
    · rw [D.blk u a b r, one_apply_ne (by rintro rfl; exact r (D.r.refl _))]
theorem rk_lt (h : κ ∈ D.Λ) {κ'} (h' : κ' ∈ D.Λ) (hν : ν ∈ D.Λ) (h1 : ∀ a b, κ a < κ b → κ' a < κ' b)
    (h2 : ∀ a b, κ a = κ b → (κ' a ≤ κ' b ↔ ν a ≤ ν b)) (c : ¬ (D.levi κ h).Cen ν) :
    (D.levi κ' h').rk < (D.levi κ h).rk := by
  classical
  refine ((D.levi κ h).rk_levi hν c).trans_le' (Finset.card_le_card fun x hx => ?_)
  simp only [Finset.mem_filter] at hx ⊢
  have e : κ x.1 = κ x.2 := by
    rcases lt_trichotomy (κ x.1) (κ x.2) with e | e | e
    exacts [absurd hx.2.2 (h1 _ _ e).ne, e, absurd hx.2.2 (h1 _ _ e).ne']
  exact ⟨hx.1, ⟨hx.2.1, e⟩, le_antisymm ((h2 _ _ e).1 hx.2.2.le) ((h2 _ _ e.symm).1 hx.2.2.ge)⟩
def ExponentsInClosedCone (π : Representation ℂ G V) : Prop := ∀ x ∈ D.Λ, ∀ z, HasInvariantEigenfunctional π (D.U x) (D.t x) z → ‖z‖ ^ 2 ≤ qv v ^ (-NegModulusExponent D w x x)
theorem step (hs : Smooth π) (hi : Irred π) (H : ExponentsInClosedCone D w π) (h : κ ∈ D.Λ) {σ : Representation ℂ (D.L κ) W} {q}
    (pm : IsParabolicModuleMap π (D.U κ) σ q) (sq : Function.Surjective q)
    (cen : ∀ x ∈ D.Λ, (D.levi κ h).Cen x → ∃ c : ℂ, ‖c‖ ^ 2 = qv v ^ (-NegModulusExponent D w κ x) ∧ ∀ y, q (π (D.t x) y) = c • q y)
    (hν : ν ∈ D.Λ) (e : HasInvariantEigenfunctional σ ((D.levi κ h).U ν) ((D.levi κ h).t ν) z)
    (le : qv v ^ (-(NegModulusExponent D w κ ν + NegModulusExponent (D.levi κ h) w ν ν)) ≤ ‖z‖ ^ 2) {N : ℕ} (h1 : ∀ a b, κ a < κ b → (N • κ + ν) a < (N • κ + ν) b) :
    Wall D w π (N • κ + ν) := by
  set κ' := N • κ + ν with hκ
  have h' : κ' ∈ D.Λ := add_mem (nsmul_mem h N) hν
  have h2 : ∀ a b, κ a = κ b → (κ' a ≤ κ' b ↔ ν a ≤ ν b) := fun a b e => by simp [κ', e]
  have ee : ∀ a b, κ' a = κ' b → κ a = κ b := fun a b e => by
    rcases lt_trichotomy (κ a) (κ b) with e' | e' | e'
    exacts [absurd e (h1 _ _ e').ne, e', absurd e (h1 _ _ e').ne']
  obtain ⟨l, l0, a, b⟩ := e
  have hl : ∀ u ∈ D.U κ', ∀ y, (l ∘ₗ q) (π u y) = (l ∘ₗ q) y := fun u hu y => by
    have := (D.trans h h1 h2 _).1 (action_sub_mem_coinvariantsKer (π := π) hu y)
    have := map_eq_zero_of_mem_coinvariantKernel a (EqOn.cv (π := D.jac π κ) (τ := σ) (T := (cv π (D.U κ)).liftQ q fun y => map_eq_zero_of_mem_coinvariantKernel pm.2)
      (fun g y _ => by obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y; exact pm.1 g y) _ this)
    simpa [sub_eq_zero, -Submodule.Quotient.mk_sub] using this
  obtain ⟨τ, p, gτ, pm', sp, hp⟩ := quot D hs hi h' (l := l ∘ₗ q) (fun e => l0 (LinearMap.ext fun y => by
    obtain ⟨y, rfl⟩ := sq y; exact LinearMap.congr_fun e y)) hl
  have := gτ.2.1
  obtain ⟨y0, hy0⟩ := exists_ne (0 : τ.Y)
  obtain ⟨l1, hl1⟩ := Module.Projective.exists_dual_eq_one ℂ hy0
  obtain ⟨y0, rfl⟩ := sp y0
  let C : AddSubgroup (ι → ℤ) := D.Λ ⊓ ⟨⟨⟨{x | (D.levi κ' h').Cen x}, fun a b i j r => by simp [a i j r, b i j r]⟩,
    fun _ _ _ => rfl⟩, fun a i j r => by simp [a i j r]⟩
  have ex : ∀ x : C, ∃ c : ℂ, ∀ y, p (π (D.t x) y) = c • p y := fun x => by
    obtain ⟨c, hc⟩ := (D.levi κ' h').cen_scalar gτ.1 gτ.2 x x.2.1 x.2.2
    exact ⟨c, fun y => by rw [← D.levi_t h' x.2.1, pm'.1, hc]; rfl⟩
  choose c hc using ex
  have un : ∀ (x : C) d, (∀ y, p (π (D.t x) y) = d • p y) → c x = d := fun x d hd =>
    smul_left_injective ℂ hy0 ((hc x y0).symm.trans (hd y0))
  have ad : ∀ x y, c (x + y) = c x * c y := fun x y => un _ _ fun u => by
    rw [AddSubgroup.coe_add, D.t_add x.2.1 y.2.1, pi_mul, hc, hc, smul_smul]
  have c0 : ∀ x, c x ≠ 0 := fun x => left_ne_zero_of_mul_eq_one ((ad x (-x)).symm.trans (un _ _ fun y => by
    simp [D.t_zero]))
  have q1 : 0 < Real.log (qv v) := Real.log_pos (one_lt_residueCard₇ v)
  let f : C →+ ℝ := AddMonoidHom.mk' (fun x => Real.log (‖c x‖ ^ 2) + NegModulusExponent D w κ' x * Real.log (qv v)) fun x y => by
    simp only [ad, norm_mul, mul_pow, AddSubgroup.coe_add, Sw_add_right]
    rw [Real.log_mul (by simpa using c0 x) (by simpa using c0 y)]; ring
  have cmp : ∀ x : C, ‖c x‖ ^ 2 = qv v ^ (-NegModulusExponent D w κ' x) * Real.exp (f x) := fun x => by
    rw [Real.rpow_def_of_pos (residueCard_pos₃ v), ← Real.exp_add, ← Real.exp_log (x := ‖c x‖ ^ 2) (by have := c0 x; positivity)]
    congr 1; simp only [f, AddMonoidHom.mk'_apply]; ring
  have qp : ∀ s : ℝ, 0 < qv v ^ s := Real.rpow_pos_of_pos (residueCard_pos₃ v)
  have f1 : ∀ x : C, (∀ a b, D.r a b → x.1 a < x.1 b → κ' a < κ' b) → f x ≤ 0 := fun x hx => by
    have := H x x.2.1 (c x) (HasInvariantEigenfunctional.of (q := p) (fun e => hy0 (by simp [e]))
      (fun u hu => pm'.2 u (U_mono D hx hu)) (hc x))
    rwa [cmp, Sw_eq_of_refines D w hx fun _ _ _ => id, mul_le_iff_le_one_right (qp _), Real.exp_le_one_iff] at this
  let k0 : C := ⟨κ, h, fun a b r => ee a b r.2⟩
  let n0 : C := ⟨ν, hν, fun a b r => le_antisymm ((h2 _ _ (ee a b r.2)).1 r.2.le) ((h2 _ _ (ee a b r.2).symm).1 r.2.ge)⟩
  have f2 : f k0 = 0 := by
    obtain ⟨d, d1, hd⟩ := cen κ h fun a b r => r.2
    have := cmp k0
    rw [un k0 d (hp κ h k0.2.2 d fun y => by simp [hd]), d1, Sw_eq_of_refines D w (κ := κ) (fun a b _ => h1 a b) fun _ _ _ => id] at this
    simpa [(qp _).ne'] using this
  have f3 : 0 ≤ f n0 := by
    have := cmp n0
    rw [un n0 z (hp ν hν n0.2.2 z fun y => by rw [← D.levi_t h hν]; simp [pm.1, b]), Sw_eq_add_Sw_levi D w h h1 h2] at this
    rwa [this, le_mul_iff_one_le_right (qp _), Real.one_le_exp_iff] at le
  have f4 : ∀ x : C, f x ≤ 0 := fun x => by
    obtain ⟨M, hM⟩ := exists_big x.1
    have := f1 (M • (N • k0 + n0) + x) fun a b r e => by
      replace e : (M • κ' + x.1) a < (M • κ' + x.1) b := e
      rcases lt_trichotomy (κ' a) (κ' b) with e' | e' | e'
      · exact e'
      · simp [e', x.2.2 a b ⟨r, e'⟩] at e
      · exact absurd (hM _ _ _ e') e.not_gt
    simp only [map_add, map_nsmul, f2, nsmul_eq_mul] at this
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  refine ⟨l1 ∘ₗ p, fun e => by simpa [hl1] using LinearMap.congr_fun e y0, fun u hu y => congrArg l1 (pm'.2 u hu y),
    fun x hx cx => ?_⟩
  let x' : C := ⟨x, hx, fun a b r => cx a b r.1 r.2⟩
  have : f x' = 0 := le_antisymm (f4 _) (by simpa using f4 (-x'))
  exact ⟨c x', by rw [cmp, this]; simp [x'], fun y => (congrArg l1 (hc x' y)).trans (map_smul _ _ _)⟩
variable [MeasurableSpace G] [BorelSpace G]
def ModulusExponentFormula : Prop := ∀ x ∈ D.Λ, ∃ c : ℝ≥0, IsMod (D.U x) (D.t x) c ∧ (c : ℝ) = qv v ^ (-NegModulusExponent D w x x)
theorem weak_casselman_criterion_of_integrable_pow (μ0 : Measure G) [μ0.IsHaarMeasure] (hs : Smooth π) (hi : Irred π) {ip} (hp : IsInvariantInnerProduct π ip) {S : Set G}
    (hS : (D.G0 : Set G) ⊆ S) (sq : ∀ p : ℝ, 2 < p → ∀ x, ∫⁻ g in S, ‖ip x (π g x)‖ₑ ^ p ∂μ0 < ⊤) (H : ModulusExponentFormula D w) :
    ExponentsInClosedCone D w π := fun μ h lam e => by
  obtain ⟨c, hc, ec⟩ := H μ h
  have := hi.1
  obtain ⟨m, hm, ev⟩ := e.eig D hs hi h
  obtain ⟨x, ex⟩ := ev.exists_hasEigenvector
  have xn : ip x.1 x.1 ≠ 0 := fun e => by simpa [e] using hp.1 x.1 fun e => ex.2 (Subtype.ext e)
  have orth : ∀ y, ip x.1 (ej hs (D.J_cpt m) y) = ip x.1 y := fun y => by
    rw [← sub_eq_zero, ← map_sub]; exact hp.orth x.2 (ej_sub_mem_cv _ _ y)
  have ha := D.avg_mem h
  obtain ⟨d, hd⟩ := D.cen_scalar hs hi _ ha (D.avg_cen μ)
  have d1 := unit_norm hp hd
  obtain ⟨w, hw⟩ : ∃ w : NNReal, μ0 (D.J m) = w := ⟨_, (ENNReal.coe_toNNReal (D.J_cpt m).measure_lt_top.ne).symm⟩
  have w0 : 0 < w := by exact_mod_cast hw ▸ (D.J_open m).measure_pos μ0 ⟨1, one_mem _⟩
  have main : ∀ p : ℝ, 2 < p → ‖lam‖ ^ p ≤ c := fun p p2 => by
    obtain ⟨C, hC⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (sq p p2 x.1)
    refine lim_le (NN_pos (ι := ι)) c.2 (A := ‖ip x.1 x.1‖ ^ p * w) (C := C) (by positivity) fun k => ?_
    let g := D.t μ ^ (NN ι * k) * (D.t (D.avg μ) ^ k)⁻¹
    have cm : ∀ y, Commute (D.t (D.avg μ) ^ k) y := fun y => Commute.pow_left (D.t_cen ha (D.avg_cen μ) y) k
    have g0 : g ∈ D.G0 := by
      have : ∀ (a : G) (k : ℕ), D.hc (a ^ k) = k • D.hc a := fun a k => by
        induction k with
        | zero => simpa using D.hc_K (one_mem _)
        | succ k ih => rw [pow_succ, hc_mul, ih, succ_nsmul]
      rw [mem_G0, hc_mul, hc_inv, this, this, D.hc_t h, D.hc_t ha, D.avg_of_cen (D.avg_cen μ), smul_smul, mul_comm,
        add_neg_cancel]
    have v1 := D.vol_bd μ0 hm h hc (NN ι * k) (g := g) fun y => by
      simp only [g, _root_.mul_inv_rev, inv_inv]; rw [(cm _).eq, mul_assoc _ _ y, (cm y).eq, ((cm _).inv_left.eq).symm]; group
    have c1 : ‖ip x.1 (π g x.1)‖ₑ = ‖lam‖ₑ ^ (NN ι * k) * ‖ip x.1 x.1‖ₑ := by
      have e1 : ip x.1 (π (D.t μ ^ (NN ι * k)) x.1) = lam ^ (NN ι * k) * ip x.1 x.1 := by
        rw [← orth, ← D.t_nsmul h, ← Uop_val, D.Uop_pow hs hm h, ex.pow_apply]; simp
      have e2 : π (D.t μ ^ (NN ι * k)) x.1 = d ^ k • π g x.1 := by
        rw [← inv_mul_cancel_right (D.t μ ^ (NN ι * k)) (D.t (D.avg μ) ^ k), pi_mul, map_pow π (D.t (D.avg μ)), hd]
        simp [g, _root_.smul_pow]
      rw [e2, map_smul, smul_eq_mul] at e1
      have := congrArg enorm e1
      rwa [enorm_mul, enorm_mul, enorm_pow, enorm_pow, ← ofReal_norm d, d1, ENNReal.ofReal_one, one_pow,
        one_mul] at this
    set Ω := (D.J m : Set G) * {g} * (D.J m : Set G)
    have c2 : ∀ y ∈ Ω, y ∈ S ∧ ‖ip x.1 (π y x.1)‖ₑ ^ p = (‖lam‖ₑ ^ (NN ι * k) * ‖ip x.1 x.1‖ₑ) ^ p := by
      rintro _ ⟨_, ⟨a, ha, _, rfl, rfl⟩, b, hb, rfl⟩
      refine ⟨hS (mul_mem (mul_mem (D.K_le_G0 (D.J_le m ha)) g0) (D.K_le_G0 (D.J_le m hb))), ?_⟩
      rw [← c1]; simp only [pi_mul _ b, pi_mul a, x.2 b hb]
      rw [← hp.2.2 a x.1 (π g x.1), x.2 a ha]
    have c3 : (‖lam‖ₑ ^ (NN ι * k) * ‖ip x.1 x.1‖ₑ) ^ p * μ0 Ω ≤ C := by
      rw [← setLIntegral_const, ← setLIntegral_congr_fun (D.J_open m).mul_left.measurableSet fun y hy => (c2 y hy).2]
      exact (lintegral_mono_set fun y hy => (c2 y hy).1).trans hC.1.le
    have : (‖lam‖ₑ ^ (NN ι * k) * ‖ip x.1 x.1‖ₑ) ^ p * w ≤ c ^ (NN ι * k) * C :=
      calc _ ≤ (‖lam‖ₑ ^ (NN ι * k) * ‖ip x.1 x.1‖ₑ) ^ p * (c ^ (NN ι * k) * μ0 Ω) := by rw [← hw]; gcongr
        _ = c ^ (NN ι * k) * ((‖lam‖ₑ ^ (NN ι * k) * ‖ip x.1 x.1‖ₑ) ^ p * μ0 Ω) := by ring
        _ ≤ _ := by gcongr
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_pow, ← ENNReal.coe_mul,
      ← ENNReal.coe_rpow_of_nonneg _ (by linarith)] at this
    have : (‖lam‖ ^ (NN ι * k) * ‖ip x.1 x.1‖) ^ p * w ≤ (c : ℝ) ^ (NN ι * k) * C := by exact_mod_cast this
    rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_pow_comm (norm_nonneg _), mul_assoc] at this
  rw [← ec, ← Real.rpow_two]
  exact le_of_tendsto ((Real.continuousAt_const_rpow' (a := ‖lam‖) two_ne_zero).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 2))) (eventually_nhdsWithin_of_forall main)
end LocalHarmonicAnalysis.WeakCasselmanCriterion
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WeakCasselmanCriterion
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.Jac.JD LocalHarmonicAnalysis.SquareIntegrableExponents
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : JD v ι G) {μ ν x κ : ι → ℤ} {m : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {z : ℂ} (w : ι → ι → ℝ)
def ExponentsInOpenCone (p : ℝ) (π : Representation ℂ G V) : Prop := ∀ x ∈ D.Λ, ¬ D.Cen x → ∀ z, HasInvariantEigenfunctional π (D.U x) (D.t x) z →
  ‖z‖ ^ p < qv v ^ (-NegModulusExponent D w x x)
theorem tsum_rpow {t : ℕ → ℝ≥0∞} (h : ∑' k, t k ≠ ⊤) {s : ℝ} (hs : 1 ≤ s) : ∑' k, t k ^ s ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (g := fun k => (∑' k, t k) ^ (s - 1) * t k) fun k => ?_)
  · rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) h) h
  · nth_rw 1 [show s = s - 1 + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
    gcongr; exact ENNReal.le_tsum k
theorem psi_p {p : ℝ} (p2 : 2 ≤ p) {N : ℕ → ℝ≥0∞} {c : ℝ≥0} (h : ∑' k : ℕ, N k ^ 2 * (((c ^ (2 / p))⁻¹ : ℝ≥0) : ℝ≥0∞) ^ k ≠ ⊤) :
    ∑' k : ℕ, N k ^ p * ((c⁻¹ : ℝ≥0) : ℝ≥0∞) ^ k ≠ ⊤ := by
  convert tsum_rpow h (s := p / 2) (by linarith) using 3 with k
  have : 0 ≤ p / 2 := by linarith
  rw [ENNReal.mul_rpow_of_nonneg _ _ this, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.coe_pow, ← ENNReal.coe_pow,
    ← ENNReal.coe_rpow_of_nonneg _ this, ← NNReal.rpow_natCast (_ ^ _)⁻¹ k, ← NNReal.rpow_mul,
    mul_comm (k : ℝ), NNReal.rpow_mul, NNReal.rpow_natCast, NNReal.inv_rpow, ← NNReal.rpow_mul]
  congr 2
  · ring
  · rw [show 2 / p * (p / 2) = 1 by field_simp, NNReal.rpow_one]
abbrev SmallNoncentralCocharacter : Type := {e : ι → ℤ // e ∈ D.Λ ∧ ¬ D.Cen e ∧ e ∈ Set.Icc (fun _ => -1) fun _ => 1}
instance : Fintype (SmallNoncentralCocharacter D) := @Fintype.ofFinite _ ((Set.finite_Icc _ _).subset fun _ h => h.2.2).to_subtype
def st (j : ℕ) (y : ℤ) : ℤ := (if (j : ℤ) + 1 ≤ y then 1 else 0) - if (j : ℤ) + 1 ≤ -y then 1 else 0
theorem st_sum (B : ℕ) (y : ℤ) : ∑ j ∈ Finset.range B, st j y = max (-B : ℤ) (min B y) := by
  induction B with
  | zero => simp
  | succ B ih => rw [Finset.sum_range_succ, ih, st]; push_cast; split_ifs <;> omega
theorem cone_dec (h : μ ∈ D.Λ) (h0 : D.avg μ = 0) : ∃ k : SmallNoncentralCocharacter D → ℕ, μ = ∑ e, k e • e.1 ∧
    ∀ e, k e ≠ 0 → ∀ a b, μ b ≤ μ a → e.1 b ≤ e.1 a := by
  classical
  have : ∀ B : ℕ, ∃ k : SmallNoncentralCocharacter D → ℕ, ∑ j ∈ Finset.range B, st j ∘ μ = ∑ e, k e • e.1 ∧
      ∀ e, k e ≠ 0 → ∀ a b, μ b ≤ μ a → e.1 b ≤ e.1 a := fun B => by
    induction B with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨k, a, b⟩ := ih
      rw [Finset.sum_range_succ, a]
      by_cases c : D.Cen (st j ∘ μ)
      · refine ⟨k, add_eq_left.2 (funext fun x => by_contra fun e => ?_), b⟩
        have z := congrFun h0 x
        simp only [avg, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero, D.co_ne x, false_or] at z
        have k : ∀ y : {b // D.r x b}, st j (μ x) = st j (μ y) := fun y => c x y y.2
        have : Nonempty {b // D.r x b} := ⟨⟨x, D.r.refl x⟩⟩
        simp only [st, Function.comp, Pi.zero_apply] at k e
        by_cases p : 0 < μ x
        · exact (Finset.sum_pos (fun y _ => by have := k y; split_ifs at this e <;> omega) Finset.univ_nonempty).ne' z
        · exact (Finset.sum_neg (fun y _ => by have := k y; split_ifs at this e <;> omega) Finset.univ_nonempty).ne z
      · let e : SmallNoncentralCocharacter D := ⟨st j ∘ μ, D.odd _ (fun y => by simp [st]) μ h, c,
          fun x => by simp only [st, Function.comp]; split_ifs <;> omega,
          fun x => by simp only [st, Function.comp]; split_ifs <;> omega⟩
        refine ⟨k + Pi.single e 1, by simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, e], fun e' he x y l => ?_⟩
        by_cases d : e' = e
        · simp only [d, e, st, Function.comp]; split_ifs <;> omega
        · exact b e' (by simpa [d] using he) x y l
  obtain ⟨B, hB⟩ := (Set.finite_range fun a => (μ a).natAbs).bddAbove
  obtain ⟨k, a, b⟩ := this B
  refine ⟨k, Eq.trans (funext fun x => ?_) a, b⟩
  have : (μ x).natAbs ≤ B := hB ⟨x, rfl⟩
  rw [Finset.sum_apply]; simp only [Function.comp, st_sum]; omega
def cf (x : ι → ℤ) : ℝ≥0 := ⟨qv v ^ (-NegModulusExponent D w x x), (Real.rpow_pos_of_pos (residueCard_pos₃ v) _).le⟩
theorem cf_eq_qv_rpow (x) : (cf D w x : ℝ) = qv v ^ (-NegModulusExponent D w x x) := rfl
theorem casselman_auxFactor_pos (x) : 0 < cf D w x := Real.rpow_pos_of_pos (residueCard_pos₃ v) _
abbrev L0 := {μ : ι → ℤ // μ ∈ D.Λ ∧ D.avg μ = 0}
theorem core {p : ℝ} (p2 : 2 ≤ p) (hs : Smooth π) (hi : Irred π) (H : ExponentsInOpenCone D w p π) (hm : 0 < m) (l : V →ₗ[ℂ] ℂ)
    (hl : ∀ j ∈ D.J m, ∀ y, l (π j y) = l y) {y} (hy : y ∈ fx π (D.J m)) :
    ∑' μ : L0 D, ‖l (π (D.t μ) y)‖ₑ ^ p * ((cf D w μ)⁻¹ : ℝ≥0) < ⊤ := by
  classical
  have p0 : 0 ≤ p := by linarith
  have := fd_adm (D.irr_adm hs hi) (D.J_open m)
  obtain ⟨N, C, N1, N2, N3, N4⟩ := exists_psi _ (l ∘ₗ (fx π (D.J m)).subtype) ⟨y, hy⟩
  choose k hk hk' using fun μ : L0 D => cone_dec D μ.2.1 μ.2.2
  let g : (SmallNoncentralCocharacter D → ℕ) → ℝ≥0∞ := fun k => C ^ p *
    ∏ a, N (D.Uop hs m a.1 ^ k a) ^ p * (((cf D w a.1)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ k a
  refine lt_of_le_of_lt ((ENNReal.tsum_le_tsum (g := fun μ => g (k μ)) fun μ => ?_).trans
    (ENNReal.tsum_comp_le_tsum_of_injective (fun a b e => Subtype.ext (by rw [hk a, hk b, e])) g)) ?_
  · have an : ∀ (s : Finset (SmallNoncentralCocharacter D)) a b, (∑ c ∈ s, k μ c • c.1) a < (∑ c ∈ s, k μ c • c.1) b → μ.1 a < μ.1 b :=
      fun s a b => lt_imp_lt_of_le_imp_le fun h => by
        simp only [Finset.sum_apply]
        refine Finset.sum_le_sum fun c _ => ?_
        by_cases e : k μ c = 0
        · simp [e]
        · exact nsmul_le_nsmul_right (hk' μ c e _ _ h) _
    have mem : ∀ s : Finset (SmallNoncentralCocharacter D), ∑ c ∈ s, k μ c • c.1 ∈ D.Λ := fun s => sum_mem fun c _ => nsmul_mem c.2.1 _
    have bd : ∀ s : Finset (SmallNoncentralCocharacter D), N (D.Uop hs m (∑ c ∈ s, k μ c • c.1)) ≤ ∏ c ∈ s, N (D.Uop hs m c.1 ^ k μ c) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa [D.Uop_zero] using N1
      | insert c s hc ih =>
        rw [Finset.sum_insert hc, Finset.prod_insert hc, D.Uop_add hs hm (nsmul_mem c.2.1 _) (mem s) μ.2.1
          (fun p hp a b e => hp a b (neg_lt_neg (an s _ _ (neg_lt_neg_iff.1 e))))
          (fun p hp a b e => D.U_le _ hp a b (an {c} _ _ (by simpa using e))), D.Uop_pow hs hm c.2.1]
        exact (N2 _ _).trans (by gcongr)
    have c1 : ‖l (π (D.t μ) y)‖ₑ ≤ C * N (D.Uop hs m μ) := by
      have := map_eq_zero_of_mem_coinvariantKernel hl (ej_sub_mem_cv hs (D.J_cpt m) (π (D.t μ) y))
      rw [map_sub, sub_eq_zero] at this
      rw [← this]; exact N3 (D.Uop hs m μ)
    have c2 : (cf D w μ)⁻¹ = ∏ a, (cf D w a.1)⁻¹ ^ k μ a := NNReal.eq (by
      have e1 : NegModulusExponent D w μ μ = ∑ a, k μ a * NegModulusExponent D w a.1 a.1 := by
        refine (congrArg _ (hk μ)).trans ((map_sum (SwH D w μ) _ _).trans (Finset.sum_congr rfl fun a _ => ?_))
        rw [map_nsmul, nsmul_eq_mul]
        by_cases e : k μ a = 0
        · simp [e]
        · exact congrArg _ (Sw_eq_of_refines D w (fun x y _ => lt_imp_lt_of_le_imp_le (hk' μ a e _ _)) fun _ _ _ => id)
      simp only [NNReal.coe_prod, NNReal.coe_pow, NNReal.coe_inv, cf_eq_qv_rpow, e1, ← Real.rpow_neg (residueCard_pos₃ v).le,
        neg_neg, ← Real.rpow_mul_natCast (residueCard_pos₃ v).le]
      rw [← Real.rpow_sum_of_pos (residueCard_pos₃ v)]; simp only [mul_comm])
    have := bd Finset.univ
    rw [← hk μ] at this
    calc _ ≤ (C * ∏ c, N (D.Uop hs m c.1 ^ k μ c)) ^ p * ((cf D w μ)⁻¹ : ℝ≥0) := by
          gcongr; exact c1.trans (by gcongr)
      _ = _ := by simp only [g]; rw [c2, Finset.prod_mul_distrib, ENNReal.mul_rpow_of_nonneg _ _ p0, ENNReal.prod_rpow_of_nonneg p0]; push_cast; ring
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg p0 ENNReal.coe_ne_top) ((tsum_pi fun (a : SmallNoncentralCocharacter D) j =>
    N (D.Uop hs m a.1 ^ j) ^ p * (((cf D w a.1)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ j).trans_lt (ENNReal.prod_lt_top fun a _ => Ne.lt_top ?_))
  have cp := NNReal.rpow_pos (p := 2 / p) (casselman_auxFactor_pos D w a.1)
  refine psi_p p2 (N4 _ _ cp fun z hz => ?_)
  by_cases z0 : z = 0
  · simpa [z0] using NNReal.coe_pos.2 cp
  have := Real.rpow_lt_rpow (by positivity) (H _ a.2.1 a.2.2.1 z
    ((ex_of_eig D hs hm a.2.1 z0 hz).qe D hs hi a.2.1 a.2.1 fun _ _ r => r.2)) (z := 2 / p) (by positivity)
  rwa [← Real.rpow_mul (norm_nonneg _), show p * (2 / p) = 2 by field_simp, Real.rpow_two] at this
def CartanDoubleCoset (μ : ι → ℤ) : Set G := (D.K : Set G) * {D.t μ} * (D.K : Set G)
variable [MeasurableSpace G] [BorelSpace G]
def CartanCosetVolumeBound (ν : Measure G) : Prop := ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ μ ∈ D.Λ, ν (CartanDoubleCoset D μ) ≤ C * ((cf D w μ)⁻¹ : ℝ≥0)
theorem vb (H : ModulusExponentFormula D w) (μ0 : Measure G) [μ0.IsHaarMeasure] : CartanCosetVolumeBound D w μ0 := by
  obtain ⟨T, h1, h2⟩ := cover_cosets (D.J_open 1) D.K_cpt
  have := D.sc
  have := D.t2
  have := D.emb.locallyCompactSpace
  refine ⟨∑ a ∈ T, ∑ b ∈ T, μ0 (D.J 1), ENNReal.sum_lt_top.2 fun _ _ => ENNReal.sum_lt_top.2 fun _ _ =>
    (D.J_cpt 1).measure_lt_top,
    fun μ h => ?_⟩
  obtain ⟨c, hc, e⟩ := H μ h
  obtain rfl : c = cf D w μ := NNReal.eq e
  set Y := (D.J 1 : Set G) * {D.t μ} * (D.J 1 : Set G)
  have c3 : μ0 Y ≤ μ0 (D.J 1) * ((cf D w μ)⁻¹ : ℝ≥0) := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_right (vol_up D μ0 one_pos h hc) _).trans_eq (mul_comm _ _))
    rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ (casselman_auxFactor_pos D w μ).ne']; simp [Y]
  refine (measure_mono (t := ⋃ a ∈ T, ⋃ b ∈ T, (fun g => a⁻¹ * g) ⁻¹' ((fun g => g * b) ⁻¹' Y)) ?_).trans
    ((measure_biUnion_finset_le _ _).trans ?_)
  · rintro _ ⟨_, ⟨k, hk, _, rfl, rfl⟩, k', hk', rfl⟩
    obtain ⟨a, ha, ha'⟩ := h2 _ hk
    obtain ⟨b, hb, hb'⟩ := h2 _ (inv_mem hk')
    exact Set.mem_iUnion₂.2 ⟨a, ha, Set.mem_iUnion₂.2 ⟨b, hb, _, ⟨_, ha', _, rfl, rfl⟩, _, (D.J 1).inv_mem hb', by
      simp [mul_assoc]⟩⟩
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  rw [measure_preimage_mul, ← Measure.map_apply (by fun_prop) (D.J_open 1).mul_left.measurableSet,
    haar_right_of_mem μ0 D.K_cpt D.K_open (h1 b hb)]
  exact c3
theorem CartanCosetVolumeBound.inv (hw : ∀ a b, w a b = w b a) {ν : Measure G} (h : CartanCosetVolumeBound D w ν) : CartanCosetVolumeBound D w ν.inv :=
  let ⟨C, a, b⟩ := h; ⟨C, a, fun μ h => by
    have := b _ (neg_mem h)
    rw [show cf D w (-μ) = cf D w μ by simp only [cf, Sw_neg_neg_of_symm D w hw]] at this
    rwa [Measure.inv_apply, show (CartanDoubleCoset D μ)⁻¹ = CartanDoubleCoset D (-μ) by
      rw [CartanDoubleCoset, CartanDoubleCoset, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_coe_set, Set.inv_singleton, D.t_neg h, mul_assoc]]⟩
theorem est {p : ℝ} (p2 : 2 ≤ p) {ν : Measure G} (hν : CartanCosetVolumeBound D w ν) (hs : Smooth π) (hi : Irred π) (H : ExponentsInOpenCone D w p π) (l : V →ₗ[ℂ] ℂ)
    (hl : ∀ j ∈ D.J m, ∀ y, l (π j y) = l y) (y) : ∫⁻ g in D.G0, ‖l (π g y)‖ₑ ^ p ∂ν < ⊤ := by
  obtain ⟨C, C0, hC⟩ := hν
  obtain ⟨m', hm', hy⟩ := D.exists_mem_fixedVectors_congruence hs y
  replace hl : ∀ j ∈ D.J (m + m'), ∀ y, l (π j y) = l y := fun j hj => hl j (D.J_anti (by omega) hj)
  replace hy := D.fixedVectors_congruence_mono (m' := m + m') (by omega) hy
  have hm : 0 < m + m' := by omega
  generalize m + m' = m at *
  obtain ⟨T, h1, h2⟩ := cover_cosets (D.J_open m) D.K_cpt
  let Φ := fun a b μ => ‖l (π a (π (D.t μ) (π b⁻¹ y)))‖ₑ ^ p
  refine lt_of_le_of_lt ((lintegral_mono_set (t := ⋃ μ : L0 D, CartanDoubleCoset D μ) fun g hg => ?_).trans
    ((lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum
      (g := fun μ : L0 D => ∑ a ∈ T, ∑ b ∈ T, C * (Φ a b μ.1 * ((cf D w μ)⁻¹ : ℝ≥0))) fun μ => ?_))) ?_
  · obtain ⟨k, hk, μ, h, k', hk', rfl⟩ := D.cartan g
    exact Set.mem_iUnion.2 ⟨⟨μ, h, (D.hc_cartan hk hk' h).symm.trans hg⟩, _, ⟨_, hk, _, rfl, rfl⟩, _, hk', rfl⟩
  · refine (setLIntegral_mono' (g := fun _ => ∑ a ∈ T, ∑ b ∈ T, Φ a b μ.1) D.K_open.mul_left.measurableSet ?_).trans ?_
    · rintro _ ⟨_, ⟨k, hk, _, rfl, rfl⟩, k', hk', rfl⟩
      obtain ⟨a, ha, ha'⟩ := h2 _ hk
      obtain ⟨b, hb, hb'⟩ := h2 _ (inv_mem hk')
      refine le_trans (le_of_eq ?_) ((Finset.single_le_sum (f := fun b => Φ a b μ.1) (fun _ _ => zero_le) hb).trans
        (Finset.single_le_sum (f := fun a => ∑ b ∈ T, Φ a b μ.1) (fun _ _ => zero_le) ha))
      have e1 := D.compact_apply_mem_fixed (inv_mem (h1 b hb)) hy _ ((D.J m).inv_mem hb')
      have e3 := hl _ (D.J_conj (h1 a ha) ha') (π a (π (D.t μ) (π k' y)))
      simp only [Φ]
      rw [← e1]
      simp only [← pi_mul] at e3 ⊢
      rw [show (b⁻¹ * k'⁻¹)⁻¹ * b⁻¹ = k' by group, ← e3]; congr 4; group
    · rw [setLIntegral_const]
      refine (mul_le_mul_right (hC _ μ.2.1) _).trans_eq ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.sum_lt_top.2 fun a ha => ?_
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.sum_lt_top.2 fun b hb => ?_
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_lt_top C0 (core D w p2 hs hi H hm (l ∘ₗ π a) (fun j hj y => ?_) (D.compact_apply_mem_fixed (inv_mem (h1 b hb)) hy))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hl _ (D.J_conj (h1 a ha) hj) (π a y), ← pi_mul, ← pi_mul]; simp
end LocalHarmonicAnalysis.WeakCasselmanCriterion
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WeakCasselmanCriterion
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.Jac.JD LocalHarmonicAnalysis.SquareIntegrableExponents
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : JD v ι G) {μ ν x κ : ι → ℤ} {m : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {z : ℂ} (w : ι → ι → ℝ)
theorem exists_isInvariantInnerProduct (H : Subgroup G) [H.FiniteIndex] (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (h1 : ∀ x, 0 ≤ (B x x).re)
    (h2 : ∀ x, x ≠ 0 → ∃ g, 0 < (B (π g x) (π g x)).re) (h3 : ∀ x y, B y x = starRingEnd ℂ (B x y))
    (h4 : ∀ h ∈ H, ∀ x y, B (π h x) (π h y) = B x y) : ∃ ip, IsInvariantInnerProduct π ip := by
  have hf : ∀ φ, HasFiniteCosetSupport₃ H φ := fun φ => Set.toFinite _
  have hr : ∀ x y, IsRightInvariantUnder₃ H fun g => B (π g⁻¹ x) (π g⁻¹ y) := fun x y g h hh => by
    simp only [_root_.mul_inv_rev, pi_mul, h4 _ (H.inv_mem hh)]
  refine ⟨LinearMap.mk₂'ₛₗ _ _ (fun x y => CosetFinsum H fun g => B (π g⁻¹ x) (π g⁻¹ y))
    (fun x x' y => by simp only [map_add, LinearMap.add_apply]; exact cosetSum_add₂ (hf _) (hf _))
    (fun c x y => by simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]; exact cosetSum_const_mul _)
    (fun x y y' => by simp only [map_add]; exact cosetSum_add₂ (hf _) (hf _))
    (fun c x y => by simp only [map_smul, smul_eq_mul]; exact cosetSum_const_mul _), fun x hx => ?_, fun x y => ?_, fun g x y => ?_⟩
  · obtain ⟨g, hg⟩ := h2 x hx
    exact cosetSum_re_pos (hf _) (hr x x) (fun g => h1 _) (g := g⁻¹) (by simpa using hg)
  · simp only [LinearMap.mk₂'ₛₗ_apply]
    rw [← SS_map_conj (hf _)]; simp only [← h3]
  · simp only [LinearMap.mk₂'ₛₗ_apply]
    rw [← (hr x y).shift g⁻¹]; simp [pi_mul]
theorem G0_open : IsOpen (D.G0 : Set G) := Subgroup.isOpen_mono D.K_le_G0 D.K_open
theorem exponentsInOpenCone_twist {p} {χ : G →* ℂˣ} (h : ∀ g ∈ D.G0, χ g = 1) (e : ∀ x ∈ D.Λ, ¬ D.Cen x → ∀ z, HasInvariantEigenfunctional π (D.U x) (D.t x) z →
    ‖χ (D.t x) * z‖ ^ p < qv v ^ (-NegModulusExponent D w x x)) : ExponentsInOpenCone D w p (tw π χ) := fun x hx c z q => by
  have := e x hx c _ (q.comp (ρ := π) (U' := D.U x) (t' := D.t x) (c := (χ (D.t x))⁻¹) .id Function.surjective_id
    (fun u hu => ⟨u, hu, fun y => by simp [h u (D.U_le_G0 hx hu)]⟩) fun y => by simp [smul_smul])
  simpa using this
variable [MeasurableSpace G] [BorelSpace G]
theorem unit (HM : ModulusExponentFormula D w) (hw : ∀ a b, w a b = w b a) (hs : Smooth π) (hi : Irred π) (hu : D.HasUnitaryCentralScalars π) (H : ExponentsInOpenCone D w 2 π) :
    ∃ ip, IsInvariantInnerProduct π ip := by
  have := D.emb.locallyCompactSpace
  let μ0 : Measure G := Measure.haar.inv
  have := hi.1
  obtain ⟨x0, hx0⟩ := exists_ne (0 : V)
  obtain ⟨m, hm, hx⟩ := D.exists_mem_fixedVectors_congruence hs x0
  obtain ⟨l0, hl0⟩ := Module.Projective.exists_dual_eq_one ℂ hx0
  let l := l0 ∘ₗ ej hs (D.J_cpt m)
  let f : V → G → ℂ := fun x g => l (π g x)
  have cf : ∀ x, Continuous (f x) := coef_cont hs l
  have L2 : ∀ x, MemLp (f x) 2 (μ0.restrict D.G0) := fun x => memLp_iff.2 (by
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp) (by simp) (cf x).aestronglyMeasurable]
    simpa using est D w le_rfl ((vb D w HM _).inv D w hw) hs hi H l (fun j hj y => congrArg l0 (ej_apply_translate _ _ hj y)) x)
  have In : ∀ x y, IntegrableOn (fun g => starRingEnd ℂ (f x g) * f y g) D.G0 μ0 := fun x y =>
    (L2 x).star.integrable_mul (L2 y)
  let B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ _ _ (fun x y => ∫ g in D.G0, starRingEnd ℂ (f x g) * f y g ∂μ0)
    (fun x x' y => by simp only [f, map_add, add_mul]; exact integral_add (In x y) (In x' y))
    (fun c x y => by simp only [f, map_smul, smul_eq_mul, map_mul, mul_assoc]; exact integral_const_mul _ _)
    (fun x y y' => by simp only [f, map_add, mul_add]; exact integral_add (In x y) (In x y'))
    (fun c x y => by simp only [f, map_smul, smul_eq_mul, mul_left_comm _ c]; exact integral_const_mul _ _)
  have hB : ∀ x y, B x y = ∫ g in D.G0, starRingEnd ℂ (f x g) * f y g ∂μ0 := fun _ _ => rfl
  have B1 : ∀ h ∈ D.G0, ∀ x y, B (π h x) (π h y) = B x y := fun h hh x y => by
    rw [hB, hB, ← integral_indicator (G0_open D).measurableSet, ← integral_indicator (G0_open D).measurableSet,
      ← integral_mul_right_eq_self _ h⁻¹]
    refine congrArg _ (funext fun g => ?_)
    simp only [Set.indicator, f, ← pi_mul, inv_mul_cancel_right]
    congr 1; exact propext (D.G0.mul_mem_cancel_right (D.G0.inv_mem hh))
  have Br : ∀ x, (B x x).re = ∫ g in D.G0, ‖f x g‖ ^ 2 ∂μ0 := fun x => by
    simp only [hB, Complex.conj_mul']; norm_cast
  have : NeZero (NN ι) := ⟨NN_pos.ne'⟩
  let c : G →* Multiplicative (ι → ZMod (NN ι)) := MonoidHom.mk' (fun g => .ofAdd fun a => (D.hc g a : ZMod (NN ι)))
    fun a b => by rw [← ofAdd_add, hc_mul]; congr 1; ext; simp
  refine exists_isInvariantInnerProduct c.ker B (fun x => Br _ ▸ integral_nonneg fun _ => sq_nonneg _) (fun x hx' => ?_) (fun x y => ?_)
    fun h hh x y => ?_
  · have : ∃ g, f x g ≠ 0 := by
      by_contra h; push Not at h
      have : l x0 = 0 := gen_le' (π := π) (S := {x}) (A := LinearMap.ker l)
        (by rintro g _ rfl; simpa [f] using h g) (show x0 ∈ _ by simp [irr_gen hi hx'])
      simp [l, ej_eq_self_of_mem_fx _ _ hx, hl0] at this
    obtain ⟨g, hg⟩ := this
    refine ⟨g, ?_⟩
    rw [Br, setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      ((L2 _).integrable_norm_pow two_ne_zero)]
    exact ((isOpen_ne_fun ((cf _).norm.pow 2) continuous_const).inter (G0_open D)).measure_pos _
      ⟨1, by simpa [f] using hg, one_mem _⟩
  · simp only [hB, ← integral_conj, map_mul, Complex.conj_conj, mul_comm]
  · choose y hy using fun a => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun (congrArg Multiplicative.toAdd hh) a)
    have n0 : (NN ι : ℤ) ≠ 0 := by exact_mod_cast NN_pos.ne'
    have e : (fun a => a.tdiv (NN ι)) ∘ D.hc h = y := funext fun a => by
      simp only [Function.comp, hy]; exact Int.mul_tdiv_cancel_left _ n0
    have m1 : y ∈ D.Λ := e ▸ D.odd _ (fun x => Int.neg_tdiv ..) _ (D.hc_mem h).1
    have m2 : D.Cen y := fun a b r => mul_left_cancel₀ n0 (by rw [← hy, ← hy, (D.hc_mem h).2 a b r])
    obtain ⟨d, d1, hd⟩ := hu y m1 m2
    rw [← inv_mul_cancel_right h (D.t y), pi_mul _ (D.t y), pi_mul _ (D.t y), B1 _ (by
      rw [mem_G0, hc_mul, hc_inv, D.hc_t m1, D.avg_of_cen m2]; ext a; simp [hy]), hd]
    simp [← mul_assoc, Complex.mul_conj', d1]
theorem conv (HM : ModulusExponentFormula D w) (hw : ∀ a b, w a b = w b a) (hs : Smooth π) (hi : Irred π) (hu : D.HasUnitaryCentralScalars π) (H : ExponentsInOpenCone D w 2 π) :
    ∃ ip, IsInvariantInnerProduct π ip ∧ ∀ (μ0 : Measure G) [μ0.IsHaarMeasure] x y, ∫⁻ g in D.G0, ‖ip x (π g y)‖ₑ ^ 2 ∂μ0 < ⊤ := by
  obtain ⟨ip, h⟩ := unit D w HM hw hs hi hu H
  refine ⟨ip, h, fun μ0 _ x y => ?_⟩
  obtain ⟨m, -, hx⟩ := D.exists_mem_fixedVectors_congruence hs x
  simpa using est D w le_rfl (vb D w HM μ0) hs hi H (ip x) (fun j hj y => by rw [← h.2.2 j x y, hx j hj]) y
theorem JD_ext_of_fields_eq {D D' : JD v ι G} (h1 : D.φ = D'.φ) (h2 : D.Λ = D'.Λ) (h3 : D.r = D'.r) : D = D' := by
  cases D; cases D'; cases h1; cases h2; cases h3; rfl
theorem disc (hs : Smooth π) (hi : Irred π) (H : ExponentsInClosedCone D w π) (h : κ ∈ D.Λ) (hκ : Wall D w π κ)
    (mn : ∀ κ' (h' : κ' ∈ D.Λ), Wall D w π κ' → (D.levi κ h).rk ≤ (D.levi κ' h').rk)
    {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
    (j : M →* D.L κ) (he : IsClosedEmbedding j) (sj : Function.Surjective j) (D' : JD v ι M)
    (e : D' = (D.levi κ h).comap j he sj) (HM : ModulusExponentFormula D' w) (hw : ∀ a b, w a b = w b a) (χ : M →* ℂˣ)
    (h1 : ∀ g ∈ D'.G0, χ g = 1) (h2 : ∀ x ∈ D.Λ, ‖(χ (D'.t x) : ℂ)‖ ^ 2 = qv v ^ NegModulusExponent D w κ x) :
    ∃ (ω : AutomorphicComparison.Rp M) (ip : _) (q : V →ₗ[ℂ] ω.Y), ω.Good ∧ IsInvariantInnerProduct ω.π ip ∧
      (∀ (μ0 : Measure M) [μ0.IsHaarMeasure] x y, ∫⁻ g in D'.G0, ‖ip x (ω.π g y)‖ₑ ^ 2 ∂μ0 < ⊤) ∧ q ≠ 0 ∧
      (∀ u ∈ D.U κ, ∀ y, q (π u y) = q y) ∧ ∀ l y, q (π (j l) y) = ((χ l)⁻¹ : ℂ) • ω.π l (q y) := by
  obtain ⟨l, l0, a, b⟩ := hκ
  obtain ⟨σ, q, g, pm, sq, hq⟩ := quot D hs hi h l0 a
  have cen : ∀ x ∈ D.Λ, (D.levi κ h).Cen x → ∃ c : ℂ, ‖c‖ ^ 2 = qv v ^ (-NegModulusExponent D w κ x) ∧ ∀ y, q (π (D.t x) y) = c • q y :=
    fun x hx c => let ⟨d, d1, d2⟩ := b x hx fun a b r e => c a b ⟨r, e⟩; ⟨d, d1, hq x hx c d d2⟩
  have jt : ∀ x ∈ D.Λ, j (D'.t x) = (D.levi κ h).t x := fun x hx => (D.levi κ h).emb.injective (by
    subst e; exact (((D.levi κ h).comap j he sj).φ_t (μ := x) hx).trans ((D.levi κ h).φ_t hx).symm)
  let ρ : Representation ℂ M σ.Y := σ.π.comp j
  have s1 := D'.smooth_tw h1 (smooth_comp g.1 j he.continuous)
  have i1 : Irred (tw ρ χ) := irr_tw ⟨g.2.1, fun B hB => g.2.2 B fun x => by obtain ⟨x, rfl⟩ := sj x; exact hB x⟩
  have qp : ∀ s : ℝ, 0 < qv v ^ s := Real.rpow_pos_of_pos (residueCard_pos₃ v)
  obtain ⟨ip, p1, p2⟩ := conv D' w HM hw s1 i1 (fun x hx c => by
    subst e
    obtain ⟨d, d1, d2⟩ := cen x hx c
    refine ⟨χ (((D.levi κ h).comap j he sj).t x) * d, (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_, LinearMap.ext fun y => ?_⟩
    · rw [norm_mul, mul_pow, h2 x hx, d1, ← Real.rpow_add (residueCard_pos₃ v)]; simp
    · obtain ⟨y, rfl⟩ := sq y
      simp [ρ, jt x hx, ← pm.1, D.levi_t h hx, d2, smul_smul]) (exponentsInOpenCone_twist D' w h1 fun x hx c z E => by
    subst e
    obtain ⟨N, hN⟩ := exists_big x
    have := not_le.1 fun le => (mn _ (add_mem (nsmul_mem h N) hx) (step D w hs hi H h pm sq cen hx
      (by simpa using E.comp (ρ := σ.π) (c := 1) .id Function.surjective_id (fun u hu => by
        obtain ⟨u, rfl⟩ := sj u; exact ⟨u, hu, fun _ => rfl⟩) fun y => by simp [ρ, jt x hx]) le (hN κ))).not_gt
      (rk_lt D h _ hx (hN κ) (fun a b e => by simp [e]) c)
    rw [Real.rpow_two, norm_mul, mul_pow, h2 x hx]
    refine (mul_lt_mul_of_pos_left this (qp _)).trans_eq ?_
    rw [← Real.rpow_add (residueCard_pos₃ v)]; congr 1
    exact (fun a b => by ring : ∀ a b : ℝ, a + -(a + b) = -b) _ _)
  refine ⟨⟨_, tw ρ χ⟩, ip, q, ⟨s1, i1⟩, p1, p2, fun e => ?_, pm.2, fun l y => by simp [ρ, pm.1, smul_smul]⟩
  have := g.2.1
  obtain ⟨y, hy⟩ := exists_ne (0 : σ.Y)
  obtain ⟨y, rfl⟩ := sq y
  simp [e] at hy
omit D in
theorem restrict {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space G] (i : H →* G) (p : G →* H) (ci : Continuous i)
    (cp : Continuous p) (pi : ∀ h, p (i h) = h) {J : Subgroup G} (jo : IsOpen (J : Set G)) (jc : IsCompact (J : Set G))
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] {f : G → ℝ≥0∞} (mf : Measurable f)
    (hf : ∀ g, ∀ j ∈ J, f (g * j) = f g) {S : Set G} {T : Set H} (mT : MeasurableSet T)
    (ST : ∀ h ∈ T, ∀ j ∈ J, i h * j ∈ S) (fin : ∫⁻ g in S, f g ∂μ < ⊤) : ∫⁻ h in T, f (i h) ∂ν < ⊤ := by
  let A := {g | (i (p g))⁻¹ * g ∈ J}
  have oA : IsOpen A := jo.preimage (f := fun g => (i (p g))⁻¹ * g) (by fun_prop)
  let ν' := (μ.restrict A).map p
  have ap : ∀ s, MeasurableSet s → ν' s = μ (p ⁻¹' s ∩ A) := fun s hs => by
    rw [Measure.map_apply cp.measurable hs, Measure.restrict_apply (cp.measurable hs)]
  have : ν'.IsHaarMeasure :=
    { lt_top_of_isCompact := fun K hK => by
        rw [ap _ hK.measurableSet]
        refine (measure_mono fun g hg => ?_).trans_lt ((hK.image ci).mul jc).measure_lt_top
        exact ⟨_, ⟨_, hg.1, rfl⟩, _, hg.2, by simp⟩
      map_mul_left_eq_self := fun h => Measure.ext fun s hs => by
        rw [Measure.map_apply (by fun_prop) hs, ap _ hs, ap _ (measurable_const_mul h hs), ← measure_preimage_mul μ (i h) (p ⁻¹' s ∩ A)]
        congr 1; ext g; simp [A, pi, mul_assoc]
      open_pos := fun U hU ⟨h, hh⟩ => by
        rw [ap _ hU.measurableSet]
        exact (((hU.preimage cp).inter oA).measure_pos μ ⟨i h, by simpa [pi], by simp [A, pi]⟩).ne' }
  obtain ⟨c, -, rfl⟩ := haar_eq_smul ν ν'
  rw [Measure.restrict_smul, lintegral_smul_measure]
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_of_le_of_lt ?_ fin)
  rw [setLIntegral_map (f := fun h => f (i h)) mT (mf.comp ci.measurable) cp.measurable, Measure.restrict_restrict (cp.measurable mT),
    setLIntegral_congr_fun ((cp.measurable mT).inter oA.measurableSet) (g := f) fun g hg => by
      simpa using (hf (i (p g)) _ hg.2).symm]
  exact lintegral_mono_set fun g hg => by simpa using ST _ hg.1 _ hg.2
end LocalHarmonicAnalysis.WeakCasselmanCriterion
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WeakCasselmanCriterion
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents
open scoped TensorProduct
variable {A B W T : Type} [Group A] [Group B] [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T]
theorem bin (ρ : Representation ℂ (A × B) W) (hi : Irred ρ) (τ : Representation ℂ A T) (iτ : Irred τ)
    (sτ : ∀ S : Module.End ℂ T, (∀ h x, S (τ h x) = τ h (S x)) → ∃ c : ℂ, ∀ x, S x = c • x) (m : T →ₗ[ℂ] W) (m0 : m ≠ 0)
    (hm : ∀ a t, m (τ a t) = ρ (a, 1) (m t)) : ∃ (σ : AutomorphicComparison.Rp B) (ev : σ.Y →ₗ[ℂ] W) (E : W ≃ₗ[ℂ] T ⊗[ℂ] σ.Y), Irred σ.π ∧
      Function.Injective ev ∧ (∀ b y, ev (σ.π b y) = ρ (1, b) (ev y)) ∧
      ∀ a b y, E (ρ (a, b) y) = TensorProduct.map (τ a) (σ.π b) (E y) := by
  let H : Submodule ℂ (T →ₗ[ℂ] W) := ⟨⟨⟨{ψ | ∀ a t, ψ (τ a t) = ρ (a, 1) (ψ t)}, fun a b c t => by simp [a c, b c]⟩,
    by simp⟩, fun c ψ a b t => by simp [a b]⟩
  let σ : Representation ℂ B H :=
    { toFun := fun b => ((LinearMap.llcomp ℂ T W W (ρ (1, b))).restrict fun ψ h a t => by
        simp [h a t, ← pi_mul])
      map_one' := LinearMap.ext fun ψ => Subtype.ext (LinearMap.ext fun t => by simp [show ((1, 1) : A × B) = 1 from rfl])
      map_mul' := fun b c => LinearMap.ext fun ψ => Subtype.ext (LinearMap.ext fun t => by simp [← pi_mul]) }
  have := iτ.1
  obtain ⟨p, hp⟩ := exists_ne (0 : T)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hp
  have ev : ∀ ψ : H, ψ.1 p = 0 → ψ = 0 := fun ψ h => by_contra fun e => hp (EqOn.inj (τ := ρ.comp (MonoidHom.inl A B))
    (fun a t _ => ψ.2 a t) iτ (fun e' => e (Subtype.ext e')) (h.trans (map_zero _).symm))
  let M : T ⊗[ℂ] H →ₗ[ℂ] W := TensorProduct.lift (LinearMap.flip H.subtype)
  have eM : ∀ a b t, M (TensorProduct.map (τ a) (σ b) t) = ρ (a, b) (M t) := fun a b t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t ψ => exact (congrArg (ρ (1, b)) (ψ.2 a t)).trans (by simp [M, ← pi_mul])
  have inj : Function.Injective M := (injective_iff_map_eq_zero _).2 fun t ht => by_contra fun t0 => by
    obtain ⟨f, hf⟩ := AutomorphicRepresentationsGL.Lt.exists_contractRight_ne_zero (t := TensorProduct.comm ℂ _ _ t) (by simpa using t0)
    have loc : ∀ t : T ⊗[ℂ] H, ∃ S : Finset T, ∀ a b : Module.End ℂ T, (∀ x ∈ S, a x = b x) → a.rTensor H t = b.rTensor H t :=
      fun t => by
      classical
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        obtain ⟨S, hS⟩ := hx; obtain ⟨S', hS'⟩ := hy
        exact ⟨S ∪ S', fun a b h => by
          rw [map_add, map_add, hS a b fun x e => h x (by simp [e]), hS' a b fun x e => h x (by simp [e])]⟩
      | tmul t ψ => exact ⟨{t}, fun a b h => by simp [h t]⟩
    obtain ⟨S, hS⟩ := loc t
    obtain ⟨r, hr, e⟩ := GenericIrreducibility.dens τ iτ.1 iτ.2 sτ (f.smulRight p) S
    have k : M (r.rTensor H t) = 0 := Submodule.span_induction (p := fun r _ => M (r.rTensor H t) = 0)
      (by rintro _ ⟨a, rfl⟩; have := eM a 1 t; rw [map_one, ht, map_zero] at this; exact this) (by simp)
      (fun _ _ _ _ a b => by simp [a, b]) (fun c _ _ a => by simp [a]) hr
    have k2 : ∀ t, M ((f.smulRight p).rTensor H t) = (AutomorphicRepresentationsGL.Lt.cR f (TensorProduct.comm ℂ _ _ t)).1 p := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]; rfl
      | tmul t ψ => simp [M, AutomorphicRepresentationsGL.Lt.contractRight_tmul₂]
    exact hf (ev _ (by rw [← k2, hS _ _ e, k]))
  have sur : ∀ N : Submodule ℂ H, Jac.Inv σ N → N ≠ ⊥ → ∀ y, ∃ s, M (N.subtype.lTensor T s) = y := fun N hN n0 y => by
    obtain ⟨ψ, a, b⟩ := (Submodule.ne_bot_iff _).1 n0
    refine ((hi.2 (LinearMap.range (M ∘ₗ N.subtype.lTensor T)) ?_).resolve_left fun e => b (ev _ ?_)).ge
      (Submodule.mem_top (x := y))
    · rintro g _ ⟨s, rfl⟩
      refine ⟨TensorProduct.map (τ g.1) (sub σ N hN g.2) s, Eq.trans (congrArg M ?_) (eM g.1 g.2 _)⟩
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul t ψ => simp
    · simpa [M] using e.le ⟨p ⊗ₜ ⟨ψ, a⟩, rfl⟩
  have m1 : (⟨m, hm⟩ : H) ≠ 0 := fun e => m0 (congrArg Subtype.val e)
  let E := LinearEquiv.ofBijective M ⟨inj, fun y =>
    let ⟨s, e⟩ := sur ⊤ inv_top (fun e => m1 (e.le Submodule.mem_top)) y; ⟨_, e⟩⟩
  refine ⟨⟨H, σ⟩, LinearMap.applyₗ p ∘ₗ H.subtype, E.symm, ⟨⟨_, _, m1⟩, fun N hN => or_iff_not_imp_left.2 fun n0 =>
    eq_top_iff.2 fun ψ _ => ?_⟩, (injective_iff_map_eq_zero _).2 ev, fun _ _ => rfl, fun a b y => ?_⟩
  · obtain ⟨s, e⟩ := sur N hN n0 (M (p ⊗ₜ ψ))
    have k : ∀ s, AutomorphicRepresentationsGL.Lt.cR l (TensorProduct.comm ℂ _ _ (N.subtype.lTensor T s)) ∈ N := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simpa only [map_add] using add_mem hx hy
      | tmul t ψ => simpa [AutomorphicRepresentationsGL.Lt.contractRight_tmul₂] using N.smul_mem _ ψ.2
    simpa [inj e, AutomorphicRepresentationsGL.Lt.contractRight_tmul₂, hl] using k s
  · obtain ⟨t, rfl⟩ := E.surjective y
    rw [E.symm_apply_apply, E.symm_apply_eq]; exact (eM a b t).symm
theorem smooth_inj [TopologicalSpace A] [IsTopologicalGroup A] {π : Representation ℂ A T} {ρ : Representation ℂ A W}
    {f : T →ₗ[ℂ] W} (i : Function.Injective f) (e : ∀ a y, f (π a y) = ρ a (f y)) (hs : Smooth ρ) : Smooth π :=
  smooth_iff.2 fun x => (smooth_iff.1 hs (f x)).mono fun g hg => i (by rw [e, hg])
def gR (π : Representation ℂ A W) (x : W) : AutomorphicComparison.Rp A := ⟨_, sub π _ (gen_inv {x})⟩
theorem tens {κ : Type} [Fintype κ] [DecidableEq κ] {G : κ → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, SecondCountableTopology (G i)] (ρ : Representation ℂ ((∀ i, G i) × B) W)
    (hi : Irred ρ) (π : ∀ i, Representation ℂ (G i) W) (hπ : ∀ i g, π i g = ρ (Pi.mulSingle i g, 1)) (hs : ∀ i, Smooth (π i))
    (h : ∀ i (x : W), x ≠ 0 → ∃ y ∈ gen (π i) {x}, y ≠ 0 ∧ GeneratesIrreducible (π i) y) : ∃ x, x ≠ 0 ∧ (∀ i, GeneratesIrreducible (π i) x) ∧
      ∃ (σ : AutomorphicComparison.Rp B) (ev : σ.Y →ₗ[ℂ] W) (E : W ≃ₗ[ℂ] (⨂[ℂ] i, (gR (π i) x).Y) ⊗[ℂ] σ.Y), Irred σ.π ∧
      Function.Injective ev ∧ (∀ b y, ev (σ.π b y) = ρ (1, b) (ev y)) ∧ ∀ a b y, E (ρ (a, b) y) =
        TensorProduct.map (PiTensorProduct.map fun i => (gR (π i) x).π (a i)) (σ.π b) (E y) := by
  obtain rfl : π = fun i => res (ρ.comp (MonoidHom.inl _ _)) i := funext fun i => MonoidHom.ext (hπ i)
  have := hi.1
  obtain ⟨x, x0, hx⟩ := exists_generatesIrreducible_forall_factors h
  obtain ⟨m, m0, hm⟩ := exists_tensor (ρ := ρ.comp (MonoidHom.inl _ _)) x
  let δ := fun i => sub (res (ρ.comp (MonoidHom.inl _ _)) i) _ (gen_inv {x})
  have sδ : ∀ i, Smooth (δ i) := fun i => smooth_sub (hs i) _
  let τ : Representation ℂ (∀ i, G i) _ := ⟨⟨fun a => PiTensorProduct.map fun i => δ i (a i), by
    simp only [Pi.one_apply, map_one]; exact PiTensorProduct.map_one⟩, fun a b => by
    simp only [Pi.mul_apply, map_mul]; exact PiTensorProduct.map_mul _ _⟩
  have mn : m ≠ 0 := fun e => x0 (by rw [← m0, e]; rfl)
  have sc : ∀ {H X : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [AddCommGroup X]
      [Module ℂ X] (π : Representation ℂ H X), Smooth π → Irred π → ∀ S : Module.End ℂ X, (∀ h x, S (π h x) = π h (S x)) →
      ∃ c : ℂ, ∀ x, S x = c • x := fun π a b S hS =>
    let ⟨c, e⟩ := WhittakerFunctionals.schur_gen π a b S fun h => LinearMap.ext (hS h); ⟨c, fun x => by simp [e]⟩
  have iτ : Irred τ := ⟨nontrivial_of_ne _ 0 fun e => x0 (m0.symm.trans ((congrArg m e).trans (map_zero m))), fun N hN =>
    or_iff_not_imp_right.2 fun n0 => eq_bot_iff.2 fun p hp => AutomorphicRepresentationsGL.Lc.tensor_eq_zero_of_forall_map_eq_zero δ (fun i => (hx i).irr x0)
      (fun i => sc _ (sδ i) ((hx i).irr x0)) N.mkQ (fun e => n0 (by rw [← N.ker_mkQ, e]; simp))
      fun l => (Submodule.Quotient.mk_eq_zero _).2 (hN l p hp)⟩
  have sτ : Smooth τ := smooth_iff.2 fun y => by
    induction y using PiTensorProduct.induction_on with
    | add a b ha hb => filter_upwards [ha, hb] with g h h'; rw [map_add, h, h']
    | smul_tprod a y =>
      filter_upwards [eventually_all.2 fun c => smooth_iff.1
        (smooth_comp (sδ c) (Pi.evalMonoidHom G c) (continuous_apply c)) (y c)] with p hp
      rw [map_smul]
      exact congrArg (a • ·) ((PiTensorProduct.map_tprod _ _).trans (congrArg _ (funext hp)))
  exact ⟨x, x0, hx, bin ρ hi τ iτ (sc τ sτ iτ) m mn hm⟩
theorem adm_fac {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace A]
    [IsTopologicalGroup A] [TopologicalSpace B] [IsTopologicalGroup B] (D : JD v ι A) {π : Representation ℂ A W}
    (ha : Admis π) (i : B →* A) (p : A →* B) (ci : Continuous i) (cp : Continuous p) (pi : ∀ h, p (i h) = h)
    (cm : ∀ k, p k = 1 → ∀ h, Commute k (i h)) (x : W) :
    Admis (sub (π.comp i : Representation ℂ B W) _ (gen_inv {x})) := by
  refine ⟨smooth_sub (smooth_comp ha.1 i ci) _, fun J hJ => ?_⟩
  have t1 : Tendsto (fun l => (i (p l))⁻¹ * l) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have t2 : Tendsto p (𝓝 1) (𝓝 1) := cp.tendsto' _ _ (by simp)
  obtain ⟨m, -, hm⟩ := D.exists_J ((t1.eventually (smooth_iff.1 ha.1 x)).and (t2.eventually (hJ.mem_nhds J.one_mem)))
  have := fd_adm ha (D.J_open m)
  refine ⟨(fx π (D.J m)).comap (Submodule.subtype _), FiniteDimensional.of_injective
    ((Submodule.subtype _).restrict (q := fx π (D.J m)) fun _ h => h)
    fun a b e => Subtype.ext (Subtype.ext (congrArg (fun z : fx π (D.J m) => z.1) e)), fun y hy j hj => ?_⟩
  have := gen_le' (A := LinearMap.eqLocus (π ((i (p j))⁻¹ * j)) LinearMap.id) (by
    rintro g _ rfl
    show π _ (π (i g) _) = π (i g) _
    rw [← pi_mul, (cm _ (by simp [pi]) g).eq, pi_mul, (hm j hj).1]) y.2
  rw [← mul_inv_cancel_left (i (p j)) j, pi_mul]
  exact (congrArg _ this).trans (congrArg Subtype.val (hy _ (hm j hj).2))
end LocalHarmonicAnalysis.WeakCasselmanCriterion
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WeakCasselmanCriterion
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.Jac.JD LocalHarmonicAnalysis.SquareIntegrableExponents AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AutomorphicRepresentationsGL.Lt
open AutomorphicComparison (Rp GLv)
open scoped Classical TensorProduct
variable {F : Type} [Field F] [NumberField F] {n m : ℕ} {v : Pl F} {lam : Fin n → ℤ} (pos : ∀ a, 0 ≤ lam a)
  {e : Fin m ↪o Fin n} (he : ∀ a, lam a = 0 ↔ a ∈ Set.range e)
include he in
theorem lev_zero_ee : Lev lam 0 (ee e) := ⟨(ee e).injective, fun a => by rcases a with a | a <;> simp [wtL, ee, he]⟩
def pS : leviSp v lam →* Sp m (Fv F v) where
  toFun p := ⟨p.1.val.submatrix (ee e) (ee e), SymplecticGroup.mem_iff.2 (by
    have h := (lev_zero_ee he).inv (leviSp_le _ p.2)
    rw [show (p.1⁻¹).val.submatrix (ee e) (ee e) =
        -(Matrix.J _ _ * (p.1.val.submatrix (ee e) (ee e))ᵀ * Matrix.J _ _) from Matrix.ext fun a b => by
      rw [submatrix_apply, symplectic_inv_apply]
      rcases a with a | a <;> rcases b with b | b <;> simp [ee, Matrix.J, Matrix.mul_apply, sg, Matrix.one_apply]] at h
    simpa [Matrix.mul_assoc, J_squared] using congrArg (· * Matrix.J (Fin m) (Fv F v)) h)⟩
  map_one' := Subtype.ext (submatrix_one _ (ee e).injective)
  map_mul' p q := Subtype.ext ((lev_zero_ee he).mul (leviSp_le _ p.2) (leviSp_le _ q.2))
def pG (c : positiveWeightValues lam) : leviSp v lam →* GLv (Blk lam c) v := MonoidHom.mk' (fun p => bl lam p.1 c)
  fun p q => Units.ext (by
    have := (mem_positiveWeightValues.1 c.2).2
    rw [Units.val_mul, parabolicBlockComponent_val pos this (leviSp_le _ (p * q).2), parabolicBlockComponent_val pos this (leviSp_le _ p.2),
      parabolicBlockComponent_val pos this (leviSp_le _ q.2)]
    exact (lev_blk pos this).mul (leviSp_le _ p.2) (leviSp_le _ q.2))
theorem pG_val_eq_sb (c) (p : leviSp v lam) : (pG pos c p).val = sb lam c p.1 := parabolicBlockComponent_val pos (mem_positiveWeightValues.1 c.2).2 (leviSp_le _ p.2)
theorem continuous_pG (c) : Continuous (pG (v := v) pos c) := cont_gl
  (fun i j => by simp only [pG_val_eq_sb]; exact (continuous_symplectic_entry _ _).comp continuous_subtype_val) fun i j => by
    simp only [← map_inv, pG_val_eq_sb]; exact (continuous_symplectic_entry _ _).comp (continuous_subtype_val.comp continuous_inv)
theorem pS_cont : Continuous (pS (v := v) he) := continuous_symplectic_of_entries fun i j =>
  (continuous_symplectic_entry (ee e i) (ee e j)).comp continuous_subtype_val
variable (v lam) in
def iG (c : ℤ) : GLv (Blk lam c) v →* leviSp v lam := MonoidHom.mk' (fun a => ⟨mS (gB a), mS_gB_mem_leviSp a⟩)
  fun a b => Subtype.ext (by simp only [gB, map_mul, siegelLevi_mul]; rfl)
def iS : Sp m (Fv F v) →* leviSp v lam := MonoidHom.codRestrict
  (MonoidHom.mk' (symplecticBlockEmbedding e) fun a b => Subtype.ext (map_mul (Lt.ext (ee e)) a.val b.val)) _ fun h =>
    mem_leviSp.2 (jSp_zero (by simp) fun i j k =>
      absurd ((((lev_zero_ee he).2 _).2 ⟨i, rfl⟩).trans (((lev_zero_ee he).2 _).2 ⟨j, rfl⟩).symm) k)
theorem ext_cont {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (f : κ ↪ ι) :
    Continuous (Lt.ext (A := Fv F v) f) := ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add
  continuous_const
theorem continuous_iG_levi (c) : Continuous (iG v lam c) := (continuous_siegelLevi₂.comp (Units.continuous_map (ext_cont _))).subtype_mk _
theorem iS_cont : Continuous (iS (v := v) he) :=
  (((ext_cont _).comp continuous_subtype_val).subtype_mk _).subtype_mk _
def PP : leviSp v lam →* (∀ c : positiveWeightValues lam, GLv (Blk lam c) v) × Sp m (Fv F v) := (MonoidHom.pi (pG pos)).prod (pS he)
theorem PP_iG (c : positiveWeightValues lam) (a) : PP pos he (iG v lam c a) = (Pi.mulSingle c a, 1) := by
  refine Prod.ext (funext fun c' => Units.ext ((pG_val_eq_sb pos _ _).trans (Matrix.ext fun i j => ?_)))
    (Subtype.ext (Matrix.ext fun x y => ?_))
  · by_cases k : c' = c
    · subst k; simp only [Pi.mulSingle_eq_same]; exact gB_val_of_mem_block a i j
    · simp only [Pi.mulSingle_eq_of_ne k]
      exact (gB_val_of_not_mem_block a (.inl (i.2.trans_ne fun h => k (Subtype.ext h)))).trans (by simp [one_apply, Subtype.ext_iff])
  · refine (mS_gB_val_of_not_mem_block a (i := e (x.elim id id)) (j := e (y.elim id id)) _ _ (by cases x <;> simp [ee])
      (by cases y <;> simp [ee]) (((he _).2 ⟨_, rfl⟩).trans_ne (mem_positiveWeightValues.1 c.2).2.ne)).trans ?_
    simp [one_apply]
theorem PP_apply_symplectic_factor (h) : PP (v := v) pos he (iS he h) = (1, h) :=
  Prod.ext (funext fun c => Units.ext ((pG_val_eq_sb pos _ _).trans (Matrix.ext fun i j =>
    (jSp_out _ (fun h => by have := (he _).2 h; have := i.2; have := (mem_positiveWeightValues.1 c.2).2; omega) _).trans
      (by simp [one_apply, Subtype.ext_iff])))) (Subtype.ext (Matrix.ext (blockExtension_apply_embedding _ _)))
theorem bijective_PP : Function.Bijective (PP (v := v) pos he) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun l hl => Subtype.ext (Subtype.ext (Matrix.ext fun a b => ?_)), fun x => ?_⟩
  · have k : ∀ l, PP (v := v) pos he l = 1 → ∀ i j, 0 < lam i → lam i = lam j →
        l.1.val (.inl i) (.inl j) = (1 : Matrix _ _ (Fv F v)) i j := fun l hl i j p q => by
      have := pG_val_eq_sb pos ⟨_, mem_positiveWeightValues.2 ⟨⟨i, rfl⟩, p⟩⟩ l
      rw [show pG pos _ l = 1 from congrFun (congrArg Prod.fst hl) _] at this
      simpa [sb, one_apply] using (congrFun (congrFun this ⟨i, rfl⟩) ⟨j, q.symm⟩).symm
    by_cases q : wtL lam a = wtL lam b
    · by_cases z : wtL lam a = 0
      · obtain ⟨a, rfl⟩ := ((lev_zero_ee he).2 _).1 z
        obtain ⟨b, rfl⟩ := ((lev_zero_ee he).2 _).1 (q.symm.trans z)
        have k : (pS he l).val a b = (1 : Matrix _ _ (Fv F v)) a b := congrFun (congrFun (congrArg (·.2.val) hl) a) b
        exact k.trans (by simp [one_apply])
      rcases a with a | a <;> rcases b with b | b <;> have := pos a <;> have := pos b <;>
        simp only [wtL, Sum.elim_inl, Sum.elim_inr] at q z
      · exact (k l hl a b (by omega) q).trans (by simp [one_apply])
      · omega
      · omega
      · have := symplectic_inv_apply l.1⁻¹ (.inr a) (.inr b)
        rw [inv_inv] at this
        rw [this, Sum.swap_inr, Sum.swap_inr, show (l.1⁻¹).val (.inl b) (.inl a) = _ from
          k l⁻¹ (by rw [map_inv, hl, inv_one]) b a (by omega) (by omega)]
        simp [sg, one_apply, eq_comm]
    · exact (mem_leviSp.1 l.2 a b q).trans (one_apply_ne fun h => q (by rw [h])).symm
  · have h1 : x.1 ∈ (PP (v := v) pos he).range.comap (MonoidHom.inl _ _) :=
      Subgroup.pi_mem_of_mulSingle_mem _ fun c => ⟨_, PP_iG pos he c _⟩
    simpa using (PP (v := v) pos he).range.mul_mem h1 ⟨_, PP_apply_symplectic_factor pos he x.2⟩
theorem levD_bn_eq_blkAb (g : leviSp v lam) (a) : (symplecticLeviJacquetData v lam).bn ((symplecticLeviJacquetData v lam).r a) g = blkAb v lam (wtL lam a) g.1 := by
  rw [blkAb, ← det_submatrix_equiv_self (Equiv.subtypeEquivRight
    (p := (symplecticLeviJacquetData v lam).r a) (q := fun b => wtL lam b = wtL lam a) fun b => ⟨fun r => r.2.symm, fun e => ⟨trivial, e.symm⟩⟩)]
  unfold JD.bn; congr!
theorem G0_blk {g : leviSp v lam} : g ∈ (symplecticLeviJacquetData v lam).G0 ↔ ∀ c, blkAb v lam c g.1 = 1 :=
  ⟨fun hg c => (symplecticLeviJacquetData v lam).blockNorm_eq_one_of_mem (p := fun a => wtL lam a = c)
    (fun a b r => by simp only [show wtL lam a = wtL lam b from r.2]) hg,
  fun h => JD.mem_G0_of _ fun a => (levD_bn_eq_blkAb g a).trans (h _)⟩
theorem G0_of {g : leviSp v lam} (h : ∀ c, ‖(pG pos c g).val.det‖ = 1) : g ∈ (symplecticLeviJacquetData v lam).G0 := by
  have s : ∀ a, (symplecticLeviJacquetData v lam).hc g (Sum.swap a) = -(symplecticLeviJacquetData v lam).hc g a := ((symplecticLeviJacquetData v lam).hc_mem g).1
  have k : ∀ i, (symplecticLeviJacquetData v lam).hc g (.inl i) = 0 := fun i => by
    rcases (pos i).lt_or_eq with p | p
    · refine ((symplecticLeviJacquetData v lam).hc_eq (k := 0) ((levD_bn_eq_blkAb g _).trans ?_)).trans (mul_zero _)
      have := h ⟨_, mem_positiveWeightValues.2 ⟨⟨i, rfl⟩, p⟩⟩
      rw [pG_val_eq_sb, ← blkAb_eq pos p] at this
      exact this.trans (by simp)
    · have := ((symplecticLeviJacquetData v lam).hc_mem g).2 (.inl i) (.inr i) ⟨trivial, by simp [wtL, ← p]⟩
      have := s (.inl i)
      simp only [Sum.swap_inl] at this; omega
  refine funext fun a => ?_
  rcases a with a | a
  · exact k a
  · simpa [k] using s (.inl a)
theorem factor (anti : Antitone lam) (Y : Rp (leviSp v lam)) (g : Y.Good) : ∃ δ σ gδ gσ,
    (SymplecticLeviDatum.mk lam anti pos m e he δ σ gδ gσ).IsLeviTensorProduct Y ∧
    (∀ c, ∃ f : (δ c).Y →ₗ[ℂ] Y.Y, Function.Injective f ∧ ∀ a y, f ((δ c).π a y) = Y.π (iG v lam c a) (f y)) ∧
    ∃ f : σ.Y →ₗ[ℂ] Y.Y, Function.Injective f ∧ ∀ a y, f (σ.π a y) = Y.π (iS he a) (f y) := by
  let Q := MulEquiv.ofBijective _ (bijective_PP (v := v) pos he)
  let ρ : Representation ℂ _ Y.Y := Y.π.comp Q.symm.toMonoidHom
  have hρ : ∀ l, ρ (PP pos he l) = Y.π l := fun l => congrArg Y.π (Q.symm_apply_apply l)
  have sm : ∀ c, Smooth (Y.π.comp (iG v lam c) : Representation ℂ _ _) := fun c => smooth_comp g.1 _ (continuous_iG_levi c)
  obtain ⟨x, x0, hx, σ, ev, E, a1, a2, a3, a4⟩ := tens ρ ⟨g.2.1, fun B hB => g.2.2 B fun l => hρ l ▸ hB _⟩
    (fun c : positiveWeightValues lam => Y.π.comp (iG v lam c)) (fun c a => by rw [← PP_iG pos he, hρ]; rfl) (fun c => sm c) fun c x x0 =>
      (glD v _).exists_generatesIrreducible_of_admissible x0 (adm_fac (symplecticLeviJacquetData v lam) (admLev v lam _ g.1 g.2) _ (pG pos c) (continuous_iG_levi _) (continuous_pG pos c)
        (fun h => (congrFun (congrArg Prod.fst (PP_iG pos he c h)) c).trans (by simp)) (fun k hk h => (bijective_PP pos he).1 (by
          rw [map_mul, map_mul, PP_iG]
          refine Prod.ext (funext fun c' => ?_) (by simp)
          by_cases q : c' = c
          · subst q; simp [show (PP pos he k).1 c' = 1 from hk]
          · simp [q])) x)
  have a5 : ∀ b y, ev (σ.π b y) = Y.π (iS he b) (ev y) := fun b y => by rw [a3, ← PP_apply_symplectic_factor pos he, hρ]
  refine ⟨fun c => gR (Y.π.comp (iG v lam c)) x, σ,
    fun c hc => ⟨smooth_sub (sm c) (gen_inv _), (hx ⟨c, hc⟩).irr x0⟩, ⟨smooth_inj a2 a5 (smooth_comp g.1 _ (iS_cont he)), a1⟩,
    ⟨E, fun l a h k y => ?_⟩, fun c => ⟨Submodule.subtype _, Subtype.val_injective, fun _ _ => rfl⟩, ev, a2, a5⟩
  have : PP pos he l = (fun c : positiveWeightValues lam => a c, h) :=
    Prod.ext (funext fun c => Units.ext ((pG_val_eq_sb pos c l).trans (Matrix.ext (k.1 c.1 c.2)))) (Subtype.ext (Matrix.ext k.2))
  exact (congrArg (fun g => E (g y)) ((hρ l).symm.trans (congrArg ρ this))).trans (a4 _ _ y)
variable (v lam) in
theorem lev_haar : (normalizedHaar _ {g : leviSp v lam | g.1 ∈ Kv n v}).IsHaarMeasure :=
  have := locallyCompactSpace_closed_subgroup (leviSp_closed (v := v) lam)
  (normalizedHaar_spec_of_isCompact_isOpen (B := {g : leviSp v lam | g.1 ∈ Kv n v})
    ((leviSp_closed lam).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_integralSp)
    (isOpen_Kv.preimage continuous_subtype_val) ⟨1, one_mem (Kv n v)⟩).1
theorem sq_fac (ω : LeviSquareIntegrable v lam) {H X : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
    [BorelSpace H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [AddCommGroup X] [Module ℂ X]
    (i : H →* leviSp v lam) (p : leviSp v lam →* H) (ci : Continuous i) (cp : Continuous p) (pi : ∀ h, p (i h) = h)
    (ν : Measure H) [ν.IsHaarMeasure] {T : Set H} (mT : MeasurableSet T) (hT : ∀ h ∈ T, i h ∈ (symplecticLeviJacquetData v lam).G0)
    {π : Representation ℂ H X} {f : X →ₗ[ℂ] ω.V} (inj : Function.Injective f) (hf : ∀ a y, f (π a y) = ω.π (i a) (f y)) :
    ∃ ip, IsInvariantInnerProduct π ip ∧ ∀ x y, ∫⁻ g in T, ‖ip x (π g y)‖ₑ ^ 2 ∂ν < ⊤ := by
  refine ⟨(ω.ip.compl₂ f) ∘ₛₗ f, ⟨fun x hx => ω.ip_pos _ fun e => hx (inj (e.trans (map_zero _).symm)),
    fun x y => ω.ip_symm _ _, fun g x y => by simp [hf, ω.ip_inv]⟩, fun x y => ?_⟩
  obtain ⟨k, -, hk⟩ := (symplecticLeviJacquetData v lam).exists_mem_fixedVectors_congruence ω.smooth (f y)
  have := lev_haar v lam
  simpa [hf] using restrict i p ci cp pi ((symplecticLeviJacquetData v lam).J_open k) ((symplecticLeviJacquetData v lam).J_cpt k) _ ν
    ((coef_cont ω.smooth (ω.ip (f x)) (f y)).enorm.measurable.pow_const 2) (fun g j hj => by rw [pi_mul, hk j hj]) mT (S := {g | ∀ c, blkAb v lam c g.1 = 1})
    (fun h a j b => G0_blk.1 (mul_mem (hT h a) ((symplecticLeviJacquetData v lam).K_le_G0 ((symplecticLeviJacquetData v lam).J_le k b)))) (ω.sq (f x) (f y))
theorem sq_factor (anti : Antitone lam) (ω : LeviSquareIntegrable v lam) : ∃ δ σ gδ gσ,
    (SymplecticLeviDatum.mk lam anti pos m e he δ σ gδ gσ).IsLeviTensorProduct (sqL ω) ∧ (SymplecticLeviDatum.mk lam anti pos m e he δ σ gδ gσ).SqG ∧ IsSymplecticDiscreteSeries σ := by
  obtain ⟨δ, σ, gδ, gσ, a, b, f, f1, f2⟩ := factor pos he anti (sqL ω) ⟨ω.smooth, ω.irr⟩
  refine ⟨δ, σ, gδ, gσ, a, fun c hc => ?_, ?_⟩
  · obtain ⟨f, f1, f2⟩ := b c
    have k := fun h c' => congrFun (congrArg Prod.fst (PP_iG (v := v) pos he ⟨c, hc⟩ h)) c'
    obtain ⟨ip, p1, p2⟩ := sq_fac ω _ (pG pos ⟨c, hc⟩) (continuous_iG_levi _) (continuous_pG pos _) (fun h => (k h _).trans (by simp))
      (normalizedHaar _ (IntegralGLSubgroup v (Blk lam c))) ((isClosed_eq gl_det_cont.norm continuous_const).measurableSet)
      (fun h (hh : ‖h.val.det‖ = 1) => G0_of pos fun c' => by
        rw [show pG pos c' _ = _ from k h c']
        by_cases q : c' = ⟨c, hc⟩
        · subst q; simpa using hh
        · simp [q]) f1 f2
    exact ⟨⟨_, (δ c).π, (gδ c hc).1, (gδ c hc).2, ip, p1.1, p1.2.1, p1.2.2, p2⟩, Lc.RIso.refl⟩
  · have all : ∀ g, g ∈ leviSp v (0 : Fin m → ℤ) := fun g => mem_leviSp.2 fun a b h => absurd (by simp) h
    have := locallyCompactSpace_closed_subgroup (leviSp_closed (v := v) (0 : Fin m → ℤ))
    have := lev_haar v (0 : Fin m → ℤ)
    obtain ⟨ip, p1, p2⟩ := sq_fac ω ((iS he).comp (leviSp v 0).subtype) ((pS he).codRestrict _ fun _ => all _)
      ((iS_cont he).comp continuous_subtype_val) ((pS_cont he).subtype_mk _)
      (fun h => Subtype.ext (congrArg Prod.snd (PP_apply_symplectic_factor pos he h.1))) (normalizedHaar _ {g : leviSp v 0 | g.1 ∈ Kv m v}) MeasurableSet.univ
      (fun h _ => G0_of pos fun c => by
        rw [show pG pos c (((iS he).comp (leviSp v 0).subtype) h) = 1 from congrFun (congrArg Prod.fst (PP_apply_symplectic_factor pos he h.1)) c]
        simp)
      (π := σ.π.comp (leviSp v 0).subtype) f1 fun a => f2 a.1
    exact ⟨⟨_, σ.π.comp (leviSp v 0).subtype, smooth_comp gσ.1 _ continuous_subtype_val,
      ⟨gσ.2.1, fun B hB => gσ.2.2 B fun g => hB ⟨g, all g⟩⟩, ip, p1.1, p1.2.1, p1.2.2,
      fun x y => (lintegral_mono_set (Set.subset_univ _)).trans_lt (p2 x y)⟩, .refl _ _, fun _ _ => rfl⟩
end LocalHarmonicAnalysis.WeakCasselmanCriterion
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ}
def eG (m n : ℕ) (i : Fin m) : SymplecticIndex₂ (m + n) := .inl (i.castAdd n)
def eS (m n : ℕ) : SymplecticIndex₂ n → SymplecticIndex₂ (m + n) := Sum.map (Fin.natAdd m) (Fin.natAdd m)
theorem lev_lamQ_one_eG : G4.Lev (maximalParabolicCocharacter m n) 1 (eG m n) := ⟨fun a b e => by simpa [eG] using e, fun a => by
  rcases a with a | a <;> induction a using Fin.addCases <;> simp [wtL, maximalParabolicCocharacter, eG, Fin.ext_iff]
  omega⟩
theorem levi_neg_one_swap : G4.Lev (maximalParabolicCocharacter m n) (-1) (fun i => (eG m n i).swap) := ⟨fun a b e => by simpa [eG] using e, fun a => by
  rcases a with a | a <;> induction a using Fin.addCases <;> simp [wtL, maximalParabolicCocharacter, eG, Fin.ext_iff]
  omega⟩
theorem lev_lamQ_zero_eS : G4.Lev (maximalParabolicCocharacter m n) 0 (eS m n) := ⟨Sum.map_injective.2 ⟨Fin.natAdd_injective _ _, Fin.natAdd_injective _ _⟩,
  fun a => by
  rcases a with a | a <;> induction a using Fin.addCases <;> simp [wtL, maximalParabolicCocharacter, eS, Fin.ext_iff] <;> omega⟩
abbrev SymplecticParabolicOfBlocks (v : Pl F) (m n : ℕ) := parabolicSp v (maximalParabolicCocharacter m n)
def pa : SymplecticParabolicOfBlocks v m n →* GLv (Fin m) v := MonoidHom.mk' (fun p => ⟨p.1.val.submatrix (eG m n) (eG m n),
  (p.1⁻¹).val.submatrix (eG m n) (eG m n), lev_lamQ_one_eG.inv p.2, mul_eq_one_comm.1 (lev_lamQ_one_eG.inv p.2)⟩)
  fun p q => Units.ext (lev_lamQ_one_eG.mul p.2 q.2)
def ph : SymplecticParabolicOfBlocks v m n →* Sp n (Fv F v) := MonoidHom.mk' (fun p => ⟨p.1.val.submatrix (eS m n) (eS m n),
  SymplecticGroup.mem_iff.2 (by
    have h := lev_lamQ_zero_eS.inv p.2
    rw [show (p.1⁻¹).val.submatrix (eS m n) (eS m n) =
        -(J _ _ * (p.1.val.submatrix (eS m n) (eS m n))ᵀ * J _ _) from Matrix.ext fun a b => by
      rw [submatrix_apply, symplectic_inv_apply]
      rcases a with a | a <;> rcases b with b | b <;> simp [eS, Matrix.J, Matrix.mul_apply, sg, Matrix.one_apply]] at h
    simpa [Matrix.mul_assoc, J_squared] using congrArg (· * J (Fin n) (Fv F v)) h)⟩)
  fun p q => Subtype.ext (lev_lamQ_zero_eS.mul p.2 q.2)
variable {a a' : GLv (Fin m) v} {h h' : Sp n (Fv F v)} {l l' : Sp (m + n) (Fv F v)}
theorem lev_iff : AutomorphicRepresentationsGL.Sp.Lev a h l ↔ ∃ k : l ∈ MaximalParabolicLevi v m n, pa ⟨l, leviSp_le _ k⟩ = a ∧ ph ⟨l, leviSp_le _ k⟩ = h :=
  ⟨fun k => ⟨k.1, Units.ext (Matrix.ext k.2.1), Subtype.ext (Matrix.ext k.2.2)⟩, fun ⟨k, e, e'⟩ =>
    ⟨k, fun i j => e ▸ rfl, fun i j => e' ▸ rfl⟩⟩
theorem lev_of (k : l ∈ MaximalParabolicLevi v m n) : AutomorphicRepresentationsGL.Sp.Lev (pa ⟨l, leviSp_le _ k⟩) (ph ⟨l, leviSp_le _ k⟩) l := lev_iff.2 ⟨k, rfl, rfl⟩
theorem lev_mul (k : AutomorphicRepresentationsGL.Sp.Lev a h l) (k' : AutomorphicRepresentationsGL.Sp.Lev a' h' l') : AutomorphicRepresentationsGL.Sp.Lev (a * a') (h * h') (l * l') := by
  obtain ⟨s, rfl, rfl⟩ := lev_iff.1 k
  obtain ⟨s', rfl, rfl⟩ := lev_iff.1 k'
  exact lev_iff.2 ⟨mul_mem s s', by rw [← map_mul]; rfl, by rw [← map_mul]; rfl⟩
theorem lev_inv (k : AutomorphicRepresentationsGL.Sp.Lev a h l) : AutomorphicRepresentationsGL.Sp.Lev a⁻¹ h⁻¹ l⁻¹ := by
  obtain ⟨s, rfl, rfl⟩ := lev_iff.1 k
  exact lev_iff.2 ⟨inv_mem s, by rw [← map_inv]; rfl, by rw [← map_inv]; rfl⟩
theorem lev_m (k : AutomorphicRepresentationsGL.Sp.Lev a h l) (i j) : l.val (eG m n i).swap (eG m n j).swap = (a⁻¹).val j i := by
  rw [← (lev_inv k).2.1, symplectic_inv_apply]; simp [sg, eG]
theorem lev_uniq (k : AutomorphicRepresentationsGL.Sp.Lev a h l) (k' : AutomorphicRepresentationsGL.Sp.Lev a h l') : l = l' := Subtype.ext (Matrix.ext fun x y => by
  by_cases e : wq m n x = wq m n y
  · have := neg_one_le_wq_and_wq_le_one x
    rcases (by omega : wq m n x = 1 ∨ wq m n x = 0 ∨ wq m n x = -1) with c | c | c
    · obtain ⟨i, rfl⟩ := (lev_lamQ_one_eG.2 x).1 c
      obtain ⟨j, rfl⟩ := (lev_lamQ_one_eG.2 y).1 (e.symm.trans c)
      exact (k.2.1 i j).trans (k'.2.1 i j).symm
    · obtain ⟨i, rfl⟩ := (lev_lamQ_zero_eS.2 x).1 c
      obtain ⟨j, rfl⟩ := (lev_lamQ_zero_eS.2 y).1 (e.symm.trans c)
      exact (k.2.2 i j).trans (k'.2.2 i j).symm
    · obtain ⟨i, rfl⟩ := (levi_neg_one_swap.2 x).1 c
      obtain ⟨j, rfl⟩ := (levi_neg_one_swap.2 y).1 (e.symm.trans c)
      exact (lev_m k i j).trans (lev_m k' i j).symm
  · rw [mem_leviSp.1 k.1 x y e, mem_leviSp.1 k'.1 x y e])
variable (n) in
def iG (a : GLv (Fin m) v) : Sp (m + n) (Fv F v) := mS (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (Nat.le_add_right m n) a)
variable (m) in
def iS (h : Sp n (Fv F v)) : Sp (m + n) (Fv F v) := AutomorphicRepresentationsGL.Sp.symplecticBlockEmbedding (Fin.natAddOrderEmb m) h
theorem lev_one_iG : AutomorphicRepresentationsGL.Sp.Lev a 1 (iG n a) := by
  refine ⟨mem_leviSp.2 ?_, fun i j => ?_, ?_⟩
  · rintro (x | x) (y | y) e <;> simp only [iG, mS, ← map_inv, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, Matrix.zero_apply] <;>
      rw [dif_neg (fun c => by simp [wtL, maximalParabolicCocharacter, c] at e), one_apply_ne (by rintro rfl; simp at e)]
  · simp [iG, mS, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  · rintro (x | x) (y | y) <;> simp [iG, mS, ← map_inv, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, one_apply, eq_comm]
theorem lev_iS : AutomorphicRepresentationsGL.Sp.Lev 1 h (iS m h) := by
  refine ⟨mem_leviSp.2 (AutomorphicRepresentationsGL.Sp.jSp_zero (by simp) fun i j k => absurd
    (((lev_lamQ_zero_eS.2 _).2 ⟨i, rfl⟩).trans ((lev_lamQ_zero_eS.2 _).2 ⟨j, rfl⟩).symm) k), fun i j => ?_, fun i j => AutomorphicRepresentationsGL.Lt.blockExtension_apply_embedding _ _ i j⟩
  rw [iS, AutomorphicRepresentationsGL.Sp.jSp_out _ (by rintro ⟨x, e⟩; simp [Fin.ext_iff] at e; omega)]
  simp [one_apply]
def lv (a : GLv (Fin m) v) (h : Sp n (Fv F v)) : Sp (m + n) (Fv F v) := iG n a * iS m h
theorem isLevi_leviElement (a : GLv (Fin m) v) (h : Sp n (Fv F v)) : AutomorphicRepresentationsGL.Sp.Lev a h (lv a h) := by
  simpa [lv] using lev_mul (lev_one_iG (a := a)) (lev_iS (h := h))
theorem lv_mul_left_eq_mul_iG (a a' : GLv (Fin m) v) (h : Sp n (Fv F v)) : lv (a * a') h = lv a h * iG n a' :=
  lev_uniq (isLevi_leviElement _ _) (by simpa using lev_mul (isLevi_leviElement a h) (lev_one_iG (a := a')))
theorem lv_mul_right_eq_mul_iS (a : GLv (Fin m) v) (h h' : Sp n (Fv F v)) : lv a (h * h') = lv a h * iS m h' :=
  lev_uniq (isLevi_leviElement _ _) (by simpa using lev_mul (isLevi_leviElement a h) (lev_iS (h := h')))
theorem continuous_iG : Continuous (iG n : GLv (Fin m) v → Sp (m + n) (Fv F v)) := continuous_siegelLevi₂.comp (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_cont _)
theorem iS_cont : Continuous (iS m : Sp n (Fv F v) → Sp (m + n) (Fv F v)) :=
  ((LocalHarmonicAnalysis.WeakCasselmanCriterion.ext_cont _).comp continuous_subtype_val).subtype_mk _
theorem iG_map_one : iG n (1 : GLv (Fin m) v) = 1 := lev_uniq lev_one_iG (by simpa using lev_mul (lev_one_iG (n := n) (a := (1 : GLv (Fin m) v))) (lev_inv (lev_one_iG (a := 1))))
theorem iS_one : iS m (1 : Sp n (Fv F v)) = 1 := lev_uniq lev_iS (by simpa using lev_mul (lev_iS (m := m) (h := (1 : Sp n (Fv F v)))) (lev_inv (lev_iS (h := 1))))
def dt (p : Sp (m + n) (Fv F v)) : ℝ := ‖(p.val.submatrix (eG m n) (eG m n)).det‖
theorem dt_eq_norm_det_of_levi (k : AutomorphicRepresentationsGL.Sp.Lev a h l) : dt l = ‖a.val.det‖ := by
  rw [dt, show l.val.submatrix (eG m n) (eG m n) = a.val from Matrix.ext k.2.1]
theorem det_pos (a : GLv (Fin m) v) : 0 < ‖a.val.det‖ := norm_pos_iff.2 ((isUnit_iff_isUnit_det _).1 a.isUnit).ne_zero
theorem leviDet_mul (k : l ∈ SymplecticParabolicOfBlocks v m n) (k' : l' ∈ SymplecticParabolicOfBlocks v m n) : dt (l * l') = dt l * dt l' := by
  rw [dt, lev_lamQ_one_eG.mul k k', det_mul, norm_mul]; rfl
theorem dt_pos_of_mem_PQ (k : l ∈ SymplecticParabolicOfBlocks v m n) : 0 < dt l := det_pos (pa ⟨l, k⟩)
theorem leviDet_one : dt (1 : Sp (m + n) (Fv F v)) = 1 := by
  have := leviDet_mul (l := 1) (l' := 1) (one_mem (SymplecticParabolicOfBlocks v m n)) (one_mem _)
  rw [mul_one] at this; exact (mul_eq_left₀ (dt_pos_of_mem_PQ (one_mem _)).ne').1 this.symm
theorem dt_inv_of_mem_PQ (k : l ∈ SymplecticParabolicOfBlocks v m n) : dt l⁻¹ = (dt l)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← leviDet_mul (inv_mem k) k, inv_mul_cancel, leviDet_one])
theorem dt_tt_eq_qv_zpow (μ : Fin (m + n) → ℤ) : dt (tt v μ) = qv v ^ (-∑ i : Fin m, μ (i.castAdd n)) := by
  rw [dt, torusElement_val_eq_diagonal_unif_zpow, submatrix_diagonal _ _ lev_lamQ_one_eG.1, det_diagonal, norm_prod, ← Finset.sum_neg_distrib, ← q_prod]
  exact Finset.prod_congr rfl fun i _ => norm_unif_zpow _ _
theorem isCh_dt : IsCh (v := v) (maximalParabolicCocharacter m n) fun g => (dt g : ℂ) := by
  classical
  simpa [dt] using G4.Lev.ch (v := v) (lev_lamQ_one_eG (m := m) (n := n)) 1
theorem dt_eq_one_of_mem_Kv (k : l ∈ SymplecticParabolicOfBlocks v m n) (k' : l ∈ Kv _ v) : dt l = 1 := Complex.ofReal_eq_one.1 (isCh_dt.2 l k k')
theorem dt_eq_one_of_mem_uSp {μ} (k : l ∈ SymplecticParabolicOfBlocks v m n) (k' : l ∈ localUnipotentRadicalSp v μ) : dt l = 1 := by exact_mod_cast isCh_dt.u k k'
theorem N_iff (k : l ∈ SymplecticParabolicOfBlocks v m n) (x) : x ∈ MaximalParabolicRadical₂ v m n ↔ l * x * l⁻¹ ∈ MaximalParabolicRadical₂ v m n :=
  ⟨u_conj k, fun a => by simpa [mul_assoc] using u_conj (inv_mem k) a⟩
theorem exists_modulus_eq_dt_pow (k : l ∈ SymplecticParabolicOfBlocks v m n) : ∃ c : NNReal, IsMod (MaximalParabolicRadical₂ v m n) l c ∧ (c : ℝ) = dt l ^ (2 * n + m + 1) := by
  obtain ⟨u, hu, μ, x, hx, rfl⟩ := iwasawa_decomposition_of_injective_wtL (doubledWeight_refinement_injective (lam := maximalParabolicCocharacter m n)) l
  have a := mul_mem (radical_refinement_le_parabolicSp hu) (tt_par μ)
  have b : x ∈ SymplecticParabolicOfBlocks v m n := (Subgroup.mul_mem_cancel_left _ a).1 k
  obtain ⟨j, hj⟩ := ev_conj_K hu
  obtain ⟨c, h1, h2⟩ := G2.mod_eq (stMod _ v) (maximalParabolicCocharacter m n) 0 0 μ
  rw [show localUnipotentRadicalSp v (maximalParabolicCocharacter m n) ⊓ parabolicSp v 0 ⊓ leviSp v 0 = MaximalParabolicRadical₂ v m n by ext g; simp [mem_parabolicSp, mem_leviSp]] at h1
  refine ⟨_, isMod_mul isClosed_NQ (isMod_mul isClosed_NQ (isMod_cpt isClosed_NQ (N_iff (radical_refinement_le_parabolicSp hu)) (hj j le_rfl)) h1)
    (isMod_cpt isClosed_NQ (N_iff b) (τ := 1) (by simpa using hx)), ?_⟩
  rw [one_mul, mul_one, h2, leviDet_mul a b, leviDet_mul (radical_refinement_le_parabolicSp hu) (tt_par μ), dt_eq_one_of_mem_Kv b hx, dt_eq_one_of_mem_uSp (radical_refinement_le_parabolicSp hu) hu, dt_tt_eq_qv_zpow, one_mul,
    mul_one, ← zpow_natCast, ← _root_.zpow_mul, ← Real.rpow_intCast,
    SM_zero_zero_eq_sum_card fun a => by simp only [maximalParabolicCocharacter]; split_ifs <;> simp]
  congr 1
  have c1 : (Finset.univ.filter fun a => maximalParabolicCocharacter m n a < 1).card = n := by
    rw [Finset.card_filter, Fin.sum_univ_add]; simp [maximalParabolicCocharacter]
  have c2 : (Finset.univ.filter fun a => maximalParabolicCocharacter m n a = 1).card = m := by
    rw [Finset.card_filter, Fin.sum_univ_add]; simp [maximalParabolicCocharacter]
  have c3 : ∀ i : Fin m, maximalParabolicCocharacter m n (i.castAdd n) = 1 := fun i => by simp [maximalParabolicCocharacter]
  have c4 : ∀ i : Fin n, maximalParabolicCocharacter m n (i.natAdd m) = 0 := fun i => by simp [maximalParabolicCocharacter]
  rw [Fin.sum_univ_add]
  simp only [c3, c4, c1, c2]
  simp [← Finset.sum_mul]; ring
instance : (dN v m n).IsHaarMeasure := (explicit_unipotentHaarMeasure_holds F v m n).1
def unipotentConjugation (k : l ∈ SymplecticParabolicOfBlocks v m n) : MaximalParabolicRadical₂ v m n ≃ₜ* MaximalParabolicRadical₂ v m n :=
  cA _ l (fun x hx => by simpa using u_conj (inv_mem k) hx) fun x hx => u_conj k hx
theorem dN_map_cP (k : l ∈ SymplecticParabolicOfBlocks v m n) :
    (dN v m n).map (unipotentConjugation k) = (dt l ^ (2 * n + m + 1)).toNNReal • dN v m n := by
  obtain ⟨c, a, b⟩ := exists_modulus_eq_dt_pow k
  ext s hs
  have := isMod_any a (dN v m n) (isClosed_NQ.isClosedEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.2 hs)
  rw [Measure.map_apply (show Measurable (unipotentConjugation k) from (unipotentConjugation k).continuous.measurable) hs, ← b, Real.toNNReal_coe]
  convert this using 2
  · ext x; exact ⟨fun e => ⟨_, e, rfl⟩, fun ⟨y, e, e'⟩ => by rwa [Set.mem_preimage, show unipotentConjugation k x = y from Subtype.ext e'.symm]⟩
  · simp
theorem integral_conj_dN (k : l ∈ SymplecticParabolicOfBlocks v m n) (φ : Sp (m + n) (Fv F v) → ℂ) :
    ∫ u, φ (l⁻¹ * u.1 * l) ∂dN v m n = (dt l ^ (2 * n + m + 1) : ℝ) * ∫ u, φ u.1 ∂dN v m n := by
  have := (unipotentConjugation k).toHomeomorph.measurableEmbedding.integral_map (μ := dN v m n) fun u => φ u.1
  rw [show (dN v m n).map (unipotentConjugation k).toHomeomorph = _ from dN_map_cP k, integral_smul_nnreal_measure] at this
  refine this.symm.trans ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_pos (dt_pos_of_mem_PQ k) _).le, Complex.real_smul]
theorem integrable_conj_parabolic (k : l ∈ SymplecticParabolicOfBlocks v m n) {φ : Sp (m + n) (Fv F v) → ℂ} (i : Integrable (fun u => φ u.1) (dN v m n)) :
    Integrable (fun u => φ (l⁻¹ * u.1 * l)) (dN v m n) := by
  have := (unipotentConjugation k).toHomeomorph.measurableEmbedding.integrable_map_iff (μ := dN v m n) (g := fun u => φ u.1)
  rw [show (dN v m n).map (unipotentConjugation k).toHomeomorph = _ from dN_map_cP k] at this
  exact this.1 i.smul_measure_nnreal
end LocalCoefficients.SymplecticLocalCoefficient
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ}
open Polynomial LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.MirabolicRankinSelberg
variable {ψ : AddChar (Fv F v) Circle} {σ : Rp (GLv (Fin m) v)} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)}
def HasEntriesBoundedByPow {ι κ : Type} (N : ℕ) (g : Matrix ι κ (Fv F v)) : Prop := ∀ i j, ‖g i j‖ ≤ qv v ^ N
theorem HasEntriesBoundedByPow.mul {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {N N'} {g : Matrix ι κ (Fv F v)} {h : Matrix κ μ (Fv F v)} (a : HasEntriesBoundedByPow N g)
    (b : HasEntriesBoundedByPow N' h) : HasEntriesBoundedByPow (N + N') (g * h) := fun i j => by
  rw [pow_add]; exact norm_mul_entry_le_nonarchimedean (pow_pos (residueCard_pos₃ v) _).le (pow_pos (residueCard_pos₃ v) _).le a b i j
theorem HasEntriesBoundedByPow.mono {ι κ : Type} {N N'} {g : Matrix ι κ (Fv F v)} (a : HasEntriesBoundedByPow N g) (l : N ≤ N') : HasEntriesBoundedByPow N' g := fun i j =>
  (a i j).trans (pow_le_pow_right₀ (one_lt_residueCard₇ v).le l)
theorem ht0 {ι κ : Type} {g : Matrix ι κ (Fv F v)} : HasEntriesBoundedByPow 0 g ↔ IsIntegralMatrix₃ v g := by simp [HasEntriesBoundedByPow, IsIntegralMatrix₃]
theorem ht_ex {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix ι κ (Fv F v)) : ∃ N, HasEntriesBoundedByPow N g := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ i, ∑ j, ‖g i j‖) (one_lt_residueCard₇ v)
  exact ⟨N, fun i j => ((Finset.single_le_sum (f := fun j => ‖g i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖g i j‖) (fun _ _ => by positivity) (Finset.mem_univ i))).trans hN.le⟩
theorem HasEntriesBoundedByPow.inv {k N} {g : Sp k (Fv F v)} (a : HasEntriesBoundedByPow N g.val) : HasEntriesBoundedByPow N (g⁻¹).val := fun i j => by
  rw [symplectic_inv_apply]; rcases i with i | i <;> rcases j with j | j <;> simpa [G1.sg] using a _ _
theorem q_le {z : ℤ} {N : ℕ} (h : qv v ^ z ≤ qv v ^ N) : z ≤ N := by
  rwa [← zpow_natCast, zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ v)] at h
theorem exists_monic_aeval_mem_jacquet_ker_sp {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Sp n (Fv F v)) V} (hs : Smooth π)
    (hi : Irred π) (μ : Fin n → ℤ) : ∃ Q : ℂ[X], Q.Monic ∧ ∀ y, aeval (π (tt v μ)) Q y ∈ LB.cv π (localUnipotentRadicalSp v μ) := by
  let D := spD v n
  have hμ : wtL μ ∈ D.Λ := doubledWeight_swap _
  have et : D.t (wtL μ) = tt v μ := D.emb.injective ((D.φ_t hμ).trans (symplecticToGL_t _).symm)
  obtain ⟨Q, a, b⟩ := cen_poly (D.jac_adm (LocalHarmonicAnalysis.admissible_of_irreducible_symplectic v π hs hi) hμ) (D.jac_fg hμ hs (irr_fg hi))
    (z := ⟨D.t _, D.t_L hμ _⟩) fun g => Subtype.ext (D.t_comm hμ g.2)
  refine ⟨Q, a, fun y => LB.cv_mono (A := D.U (wtL μ)) (fun u hu => mem_unipotentRadicalSp.2 (mem_unipotentRadicalGL.1 hu))
    ((Submodule.Quotient.mk_eq_zero _).1 ?_)⟩
  have := map_aeval_of_intertwining (LB.cv π (D.U (wtL μ))).mkQ (a := π (D.t (wtL μ))) (b := D.jac π _ ⟨D.t _, D.t_L hμ _⟩)
    (fun _ => rfl) Q y
  rwa [b, et] at this
theorem exists_expG_of_whittakerModel (hW : IsWhittakerModel₂ ψ 𝒲) : ∃ θ : ℕ, JacquetExponentBoundSp 𝒲 θ := by
  have k : ∀ i : ℕ, ∃ B : ℝ, ∀ c, JacEig 𝒲 (unipotentRadicalSp (maximalParabolicWeight n i) _) (mS (tμ n v (om n i))) c → ‖c‖ ≤ B := fun i => by
    have e : maximalParabolicWeight n i = wtL (om n i) := funext fun a => by
      rcases a with a | a <;> simp only [maximalParabolicWeight, wtL, om, Sum.elim_inl, Sum.elim_inr] ; split_ifs <;> simp
    obtain ⟨Q, a, b⟩ := exists_monic_aeval_mem_jacquet_ker_sp (rep_smooth hW.1.1 hW.1.2.2.1) (rep_irr hW.1.1 hW.1.2.1 hW.1.2.2.2.1) (om n i)
    obtain ⟨B, hB⟩ := (Q.roots.toFinset.finite_toSet.image norm).bddAbove
    rw [e]
    refine ⟨B, fun c hc => hB ⟨c, Multiset.mem_toFinset.2 ((mem_roots a.ne_zero).2
      (jacEig_root hW.1.1 (fun u hu => u_conj (tt_par _) hu) (fun f hf => ?_) hc)), rfl⟩⟩
    have k := map_aeval_of_intertwining 𝒲.subtype (a := hW.1.1.rep (tt v (om n i))) (b := SymplecticTransfer.rtL (tt v (om n i))) (fun _ => rfl) Q ⟨f, hf⟩
    have k' := LB.coinvariantsKer_le₂ (S := (JacquetKernel₂ (𝒲 : Set _) (localUnipotentRadicalSp v (om n i))).comap 𝒲.subtype) (fun u hu ξ => Submodule.subset_span
      ⟨u, hu, ξ.1, ξ.2, rfl⟩) (b ⟨f, hf⟩)
    rwa [Submodule.mem_comap, k] at k'
  choose B hB using k
  obtain ⟨M, hM⟩ := ((Set.finite_Iic n).image fun i => B i / δBh n v (om n i)).bddAbove
  obtain ⟨θ, hθ⟩ := pow_unbounded_of_one_lt M (one_lt_residueCard₇ v)
  refine ⟨θ, fun i c i1 i2 hc => (hB i c hc).trans ?_⟩
  have p : 0 < δBh n v (om n i) := by rw [sqrtModulusBorel_fundamentalWeight]; exact Real.rpow_pos_of_pos (residueCard_pos₃ v) _
  rw [← div_le_iff₀' p, ← Nat.cast_mul, Real.rpow_natCast]
  exact ((hM ⟨i, i2, rfl⟩).trans hθ.le).trans (pow_le_pow_right₀ (one_lt_residueCard₇ v).le (Nat.le_mul_of_pos_left _ i1))
theorem whittaker_growth_bound_sp (hc : Continuous ψ) (h1 : ψ ≠ 1) (hW : IsWhittakerModel₂ ψ 𝒲) : ∃ A : ℝ, 1 ≤ A ∧ ∀ W ∈ 𝒲, ∃ C, ∀ N h,
    HasEntriesBoundedByPow N h.val → ‖W h‖ ≤ C * A ^ N := by
  obtain ⟨θ, hθ⟩ := exists_expG_of_whittakerModel hW
  have q1 := (one_lt_residueCard₇ v).le
  have q0 := residueCard_pos₃ v
  refine ⟨qv v ^ (n * n + θ * n + 2 * n), one_le_pow₀ q1, fun W hw => ?_⟩
  obtain ⟨C, c, D, h⟩ := LB.whittakerBoundSp_of_ne_one 𝒲 hc h1 θ hW hθ W hw
  obtain ⟨C', C0, h'⟩ := IntertwiningOperatorMajorants.poly_le (v := v) D
  refine ⟨|C| * C', fun N g hg => ?_⟩
  obtain ⟨x, hx, μ, k, hk, rfl⟩ := iwasawa_decomposition_symplectic_local g
  have b : ∀ a, -wtL μ a ≤ N := fun a => q_le (v := v) (by
    have := hg.mul (ht0.2 (mem_integralSp_iff.1 (inv_mem hk))) a a
    rwa [← mul_val, mul_inv_cancel_right, mul_val, torusElement_val_eq_diagonal_unif_zpow, mul_diagonal, mem_unipotentRadicalSp.1 hx a a le_rfl, one_apply_eq,
      one_mul, norm_unif_zpow] at this)
  have b' : ∀ i, |(μ i : ℝ)| ≤ N := fun i => by
    have := b (.inl i); have := b (.inr i); simp only [wtL, Sum.elim_inl, Sum.elim_inr] at *
    exact_mod_cast abs_le.2 ⟨by omega, by omega⟩
  have s : ∑ i, |(μ i : ℝ)| ≤ n * N := (Finset.sum_le_sum fun i _ => b' i).trans (by simp)
  rw [mul_assoc, hW.2 W hw x hx, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
  refine (h μ k hk).2.trans ?_
  have e1 : δBh n v μ ≤ qv v ^ (n * n * N : ℝ) := by
    rw [LC.δBh_eq, ← Finset.sum_neg_distrib]
    refine Real.rpow_le_rpow_of_exponent_le q1 ((Finset.sum_le_sum (g := fun _ => (n * N : ℝ)) fun i _ => ?_).trans
      (by simp [mul_assoc]))
    have : (i : ℝ) ≤ n := by exact_mod_cast i.2.le
    have : (0 : ℝ) ≤ i := by positivity
    have := abs_le.1 (b' i)
    nlinarith
  have e2 : qv v ^ ((θ : ℝ) * ∑ i, (μ i : ℝ)) ≤ qv v ^ (θ * n * N : ℝ) := Real.rpow_le_rpow_of_exponent_le q1 (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => le_abs_self _).trans s) (by positivity))
  have e3 := (h' _ (Finset.sum_nonneg fun i _ => abs_nonneg (μ i : ℝ))).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le q1 (show _ ≤ (2 * n * N : ℝ) by linarith)) C0)
  have e0 : 0 ≤ δBh n v μ := by rw [LC.δBh_eq]; positivity
  calc _ ≤ |C| * qv v ^ (n * n * N : ℝ) * qv v ^ (θ * n * N : ℝ) * (C' * qv v ^ (2 * n * N : ℝ)) := by
        gcongr; exact le_abs_self C
    _ = |C| * C' * (qv v ^ (n * n * N : ℝ) * qv v ^ (θ * n * N : ℝ) * qv v ^ (2 * n * N : ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add q0, ← Real.rpow_add q0, ← pow_mul, ← Real.rpow_natCast]; push_cast; ring_nf
theorem whittaker_exponential_growth_GL (hc : Continuous ψ) (h1 : ψ ≠ 1) (g : σ.Good) : ∃ A : ℝ, 1 ≤ A ∧ ∀ W ∈ Wh σ ψ, ∃ C, ∀ N a,
    HasEntriesBoundedByPow N a.val → HasEntriesBoundedByPow N (a⁻¹).val → ‖W a‖ ≤ C * A ^ N := by
  by_cases z : ∀ W ∈ Wh σ ψ, W = 0
  · exact ⟨1, le_rfl, fun W hw => ⟨0, by simp [z W hw]⟩⟩
  push Not at z
  obtain ⟨_, ⟨l, hl, y, rfl⟩, n0⟩ := z
  have l0 : l ≠ 0 := by rintro rfl; exact n0 rfl
  have y0 : y ≠ 0 := by rintro rfl; exact n0 (by ext; simp)
  obtain ⟨c, hcd⟩ := exists_conductor ψ hc h1
  obtain ⟨_, C, A, A1, h⟩ := gauge hcd (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v _ g.1 g.2) hl y
  let S : Submodule ℂ σ.Y :=
    { carrier := {x | ∃ C, ∀ N a, HasEntriesBoundedByPow N a.val → HasEntriesBoundedByPow N (a⁻¹).val → ‖l (σ.π a x)‖ ≤ C * (A ^ m) ^ N}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨C, a⟩ ⟨C', b⟩ => ⟨C + C', fun N x s t => by
        rw [map_add, map_add, add_mul]; exact norm_add_le_of_le (a N x s t) (b N x s t)⟩
      smul_mem' := fun r _ ⟨C, a⟩ => ⟨‖r‖ * C, fun N x s t => by
        rw [map_smul, map_smul, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (a N x s t) (norm_nonneg _)⟩ }
  have yS : y ∈ S := ⟨|C|, fun N a s t => by
    obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL a
    have b : ∀ i, (μ i).natAbs ≤ N := fun i => by
      have e1 := s.mul (ht0.2 (mem_integralGLSubgroup.1 hk).2) i i
      have e2 := (ht0.2 (mem_integralGLSubgroup.1 hk).1).mul t i i
      rw [← Units.val_mul, mul_inv_cancel_right, Units.val_mul, tμ, diagonalGL_val, mul_diagonal, hu i i le_rfl, one_apply_eq,
        one_mul, norm_unif_zpow] at e1
      rw [← Units.val_mul, _root_.mul_inv_rev, mul_inv_cancel_left, _root_.mul_inv_rev, ← tμ_neg, Units.val_mul, tμ, diagonalGL_val,
        diagonal_mul, hu.inv i i le_rfl, one_apply_eq, mul_one, norm_unif_zpow] at e2
      have := q_le e1; have := q_le e2; simp only [Pi.neg_apply] at *; omega
    rw [mul_assoc, LB.pi_mul, hl u hu, norm_mul, Circle.norm_coe, one_mul, ← pow_mul]
    refine (h μ k hk).2.trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ A1 ?_) (by positivity) (abs_nonneg _))
    exact (Finset.sum_le_sum fun i _ => b i).trans (by simp)⟩
  have St : S = ⊤ := (g.2.2 S fun a x ⟨C, b⟩ => by
    obtain ⟨N1, s1⟩ := ht_ex a.val
    obtain ⟨N2, s2⟩ := ht_ex (a⁻¹).val
    refine ⟨C * (A ^ m) ^ (N1 + N2), fun N e s t => ?_⟩
    rw [← LB.pi_mul, mul_assoc, ← pow_add, add_comm]
    exact b _ _ ((s.mul s1).mono (by omega)) (by rw [_root_.mul_inv_rev]; exact (s2.mul t).mono (by omega))).resolve_left
      fun e => y0 (by simpa [e] using yS)
  refine ⟨A ^ m, one_le_pow₀ A1, ?_⟩
  rintro _ ⟨l', hl', x, rfl⟩
  obtain ⟨r, rfl⟩ := whittaker_functional_unique hc h1 g.1 g.2 hl hl' l0
  obtain ⟨C, b⟩ : r • x ∈ S := St ▸ trivial
  exact ⟨C, by simpa using b⟩
end LocalCoefficients.SymplecticLocalCoefficient
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ}
variable {ψ : AddChar (Fv F v) Circle} {σ : Rp (GLv (Fin m) v)} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)}
  {f : Sp (m + n) (Fv F v) → ℂ} {p u k w : Sp (m + n) (Fv F v)} {z : ℂ}
variable (ψ σ 𝒲) in
abbrev ProductWhittakerSpan := Submodule.span ℂ
  {W : GLv (Fin m) v × Sp n (Fv F v) → ℂ | ∃ W₁ ∈ Wh σ ψ⁻¹, ∃ W₂ ∈ 𝒲, W = fun p => W₁ p.1 * W₂ p.2}
theorem inv_cont (hc : Continuous ψ) : Continuous (ψ⁻¹ : AddChar (Fv F v) Circle) := hc.comp continuous_neg
theorem grY (D : LcDat ψ σ 𝒲) : ∃ A : ℝ, 1 ≤ A ∧ ∀ W ∈ ProductWhittakerSpan ψ σ 𝒲, ∃ C, ∀ N a h,
    HasEntriesBoundedByPow N a.val → HasEntriesBoundedByPow N (a⁻¹).val → HasEntriesBoundedByPow N h.val → ‖W (a, h)‖ ≤ C * A ^ N := by
  obtain ⟨A, a1, a⟩ := whittaker_exponential_growth_GL (inv_cont D.cont) (inv_ne_one.2 D.ne) D.good
  obtain ⟨B, b1, b⟩ := whittaker_growth_bound_sp D.cont D.ne D.wm
  refine ⟨A * B, one_le_mul_of_one_le_of_one_le a1 b1, fun W hW => ?_⟩
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W, h, W', h', rfl⟩ := hx
    obtain ⟨C, c⟩ := a W h
    obtain ⟨C', c'⟩ := b W' h'
    refine ⟨C * C', fun N x y r s t => ?_⟩
    rw [norm_mul, mul_pow, mul_mul_mul_comm]
    exact mul_le_mul (c N x r s) (c' N y t) (norm_nonneg _) ((norm_nonneg _).trans (c N x r s))
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ c c' =>
    obtain ⟨C, c⟩ := c
    obtain ⟨C', c'⟩ := c'
    exact ⟨C + C', fun N x y r s t => by rw [add_mul]; exact norm_add_le_of_le (c N x y r s t) (c' N x y r s t)⟩
  | smul r x _ c =>
    obtain ⟨C, c⟩ := c
    exact ⟨‖r‖ * C, fun N x y r s t => by
      rw [Pi.smul_apply, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (c N x y r s t) (norm_nonneg _)⟩
theorem rightTranslate_mem_sec (hf : f ∈ Sec ψ σ 𝒲 w z) (g) : rt g f ∈ Sec ψ σ 𝒲 w z :=
  ⟨hf.1.rt g, fun u hu x => by simp only [rt, mul_assoc, hf.2.1 u hu], fun x =>
    let ⟨W, a, b⟩ := hf.2.2 (x * g); ⟨W, a, fun s t l e => by rw [← b s t l e, rt, mul_assoc _ x]⟩⟩
theorem bdP {A : ℝ} (A1 : 1 ≤ A) (hA : ∀ W ∈ ProductWhittakerSpan ψ σ 𝒲, ∃ C, ∀ N a h, HasEntriesBoundedByPow N a.val → HasEntriesBoundedByPow N (a⁻¹).val → HasEntriesBoundedByPow N h.val →
    ‖W (a, h)‖ ≤ C * A ^ N) (hf : f ∈ Sec ψ σ 𝒲 1 z) : ∃ C, 0 ≤ C ∧ ∀ p ∈ SymplecticParabolicOfBlocks v m n, ∀ k ∈ Kv _ v, ∀ N, HasEntriesBoundedByPow N p.val →
      ‖f (p * k)‖ ≤ C * (dt p ^ z.re * A ^ N) := by
  have : CompactSpace (Kv (m + n) v) := isCompact_iff_compactSpace.1 isCompact_integralSp
  have fin := ((GeometricLemmaDoubleCoset.isLocallyConstant_rt_of_fSmooth hf.1).comp_continuous (continuous_subtype_val (p := (· ∈ Kv (m + n) v)))).range_finite
  obtain ⟨C, C0, h⟩ := IntertwiningOperatorMajorants.fin_bd fin (g := fun φ (x : Sp (m + n) (Fv F v) × ℕ) => ‖φ x.1‖)
    (w := fun x => dt x.1 ^ z.re * A ^ x.2) (p := fun x => x.1 ∈ SymplecticParabolicOfBlocks v m n ∧ HasEntriesBoundedByPow x.2 x.1.val)
    (fun x => by have : 0 ≤ dt x.1 := norm_nonneg _; positivity) (by
      rintro _ ⟨k, rfl⟩
      obtain ⟨W, a, b⟩ := hf.2.2 k.1
      obtain ⟨C, c⟩ := hA W a
      refine ⟨C, fun ⟨p, N⟩ ⟨hp, hH⟩ => ?_⟩
      have L := lev_of (leviProjection_mem_leviSp hp)
      have e := b _ _ _ L
      have ht' : HasEntriesBoundedByPow N (pj (maximalParabolicCocharacter m n) p).val := fun i j => by
        rw [leviProjection_apply hp]; split_ifs
        · exact hH i j
        · simpa using (pow_pos (residueCard_pos₃ v) N).le
      have e1 : p = p * (pj (maximalParabolicCocharacter m n) p)⁻¹ * pj (maximalParabolicCocharacter m n) p := by simp
      have e2 : dt p = dt (pj (maximalParabolicCocharacter m n) p) := by
        rw [e1, leviDet_mul (uSp_le _ (mul_leviProjection_inv_mem_radical hp)) (pj_mem_parabolicSp hp), dt_eq_one_of_mem_uSp (uSp_le _ (mul_leviProjection_inv_mem_radical hp)) (mul_leviProjection_inv_mem_radical hp), ← e1, one_mul]
      show ‖f (p * k.1)‖ ≤ C * (dt p ^ z.re * A ^ N)
      have e3 : f (p * k.1) = f (pj (maximalParabolicCocharacter m n) p * k.1) :=
        (congrArg (fun x => f (x * k.1)) e1).trans (by rw [mul_assoc]; exact hf.2.1 _ (mul_leviProjection_inv_mem_radical hp) _)
      rw [e2, dt_eq_norm_det_of_levi L, e3]
      simp only [one_mul, inv_one, mul_one] at e
      rw [e, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (det_pos _), mul_left_comm]
      exact mul_le_mul_of_nonneg_left (c N _ _ (fun i j => ht' _ _) (fun i j => ht'.inv _ _) fun i j => ht' _ _)
        (Real.rpow_nonneg (norm_nonneg _) _))
  exact ⟨C, C0, fun p hp k hk N hH => h _ ⟨⟨k, hk⟩, rfl⟩ (p, N) ⟨hp, hH⟩⟩
theorem mul_parabolic_column_eG (hp : p ∈ SymplecticParabolicOfBlocks v m n) (g : Sp (m + n) (Fv F v)) (x j) :
    (g * p).val x (eG m n j) = ∑ i, g.val x (eG m n i) * (pa ⟨p, hp⟩).val i j := by
  rw [mul_val, mul_apply]
  refine (Fintype.sum_of_injective _ lev_lamQ_one_eG.1 _ _ (fun c hc => ?_) fun _ => rfl).symm
  have := (lev_lamQ_one_eG.2 c).not.2 hc
  have := neg_one_le_wq_and_wq_le_one c
  rw [mem_parabolicSp.1 hp c _ (by rw [(lev_lamQ_one_eG.2 _).2 ⟨j, rfl⟩]; simp only [wq] at *; omega), mul_zero]
theorem norm_mul_rs_inv_entry (g : Sp (m + n) (Fv F v)) (x y) : ‖(g * (rs v m n)⁻¹).val x y‖ = ‖g.val x (ω m n y)‖ := by
  have s := Mo_rs (v := v) (m := m) (n := n)
  have a := mem_integralSp_iff.1 (rs_mem_Kv (v := v)) y (ω m n y)
  have b := mem_integralSp_iff.1 (inv_mem (rs_mem_Kv (v := v))) (ω m n y) y
  have c := congrArg norm (s y).one
  rw [norm_mul, norm_one] at c
  rw [mul_val, mul_apply, Finset.sum_eq_single (ω m n y) (fun c _ e => by
    rw [s.inv c y (by rintro rfl; exact e (ω_ω _).symm), mul_zero]) (by simp), norm_mul,
    show ‖((rs v m n)⁻¹).val (ω m n y) y‖ = 1 by nlinarith [norm_nonneg (((rs v m n)⁻¹).val (ω m n y) y)], mul_one]
theorem w1 (i) : wq m n (ω m n (eG m n i)) = -1 := by rw [wq_omega_eq_neg]; exact congrArg _ ((lev_lamQ_one_eG.2 _).2 ⟨i, rfl⟩)
theorem cell_a (hu : u ∈ MaximalParabolicRadical₂ v m n) (hp : p ∈ SymplecticParabolicOfBlocks v m n) (hk : k ∈ Kv _ v) (e : rs v m n * u = p * k) :
    IsIntegralMatrix₃ v (pa ⟨p, hp⟩).val := fun i j => by
  have := mem_integralSp_iff.1 (inv_mem hk) (ω m n (eG m n i)) (eG m n j)
  have z : ∀ c, ‖(u⁻¹ * (rs v m n)⁻¹).val (ω m n (eG m n i)) (eG m n c)‖ = if i = c then 1 else 0 := fun c => by
    rw [norm_mul_rs_inv_entry, mem_uSp.1 (inv_mem hu) _ _ ((w1 i).trans (w1 c).symm).le, one_apply]
    simp only [Equiv.apply_eq_iff_eq, lev_lamQ_one_eG.1.eq_iff]; split_ifs <;> simp
  rw [show k⁻¹ = u⁻¹ * (rs v m n)⁻¹ * p by rw [← _root_.mul_inv_rev, e]; simp, mul_parabolic_column_eG hp, Finset.sum_eq_single i
    (fun c _ d => by rw [norm_eq_zero.1 ((z c).trans (if_neg d.symm)), zero_mul]) (by simp), norm_mul, z] at this
  simpa using this
theorem inv_le {a : GLv (Fin m) v} (ia : IsIntegralMatrix₃ v a.val) (i j) : ‖(a⁻¹).val i j‖ ≤ ‖a.val.det‖⁻¹ := by
  have := ia.adjugate i j
  rw [← Matrix.one_mul (adjugate _), ← a.inv_mul, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, norm_mul] at this
  exact (mul_one ‖a.val.det‖⁻¹) ▸ (le_inv_mul_iff₀ (det_pos a)).2 this
theorem cell_c (hu : u ∈ MaximalParabolicRadical₂ v m n) (hp : p ∈ SymplecticParabolicOfBlocks v m n) (hk : k ∈ Kv _ v) (e : rs v m n * u = p * k) (x y)
    (hy : wq m n y = -1) : ‖(u⁻¹).val x y‖ ≤ (dt p)⁻¹ := by
  obtain ⟨j, hj⟩ := (lev_lamQ_one_eG.2 (ω m n y)).1 ((wq_omega_eq_neg y).trans (by omega))
  obtain rfl : y = ω m n (eG m n j) := by rw [hj, ω_ω]
  rw [← norm_mul_rs_inv_entry, ← _root_.mul_inv_rev, e, _root_.mul_inv_rev, mul_parabolic_column_eG (inv_mem hp)]
  refine norm_sum_le_of_le_local _ _ (inv_pos.2 (dt_pos_of_mem_PQ hp)).le fun i _ => ?_
  rw [norm_mul, show pa ⟨p⁻¹, inv_mem hp⟩ = (pa ⟨p, hp⟩)⁻¹ from Units.ext rfl]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mem_integralSp_iff.1 (inv_mem hk) _ _)).trans (inv_le (cell_a hu hp hk e) i j)
theorem N_neg (hu : u ∈ MaximalParabolicRadical₂ v m n) {x y} (hx : wq m n x = 0) (hy : wq m n y = -1) : u.val x y = -(u⁻¹).val x y := by
  have s : (u⁻¹ * u).val x y = 0 := by rw [inv_mul_cancel]; exact one_apply_ne (by rintro rfl; omega)
  have h1 : ∀ a b, wq m n a ≤ wq m n b → u.val a b = (1 : Matrix _ _ _) a b := mem_uSp.1 hu
  have h2 : ∀ a b, wq m n a ≤ wq m n b → (u⁻¹).val a b = (1 : Matrix _ _ _) a b := mem_uSp.1 (inv_mem hu)
  rw [mul_val, mul_apply, Finset.sum_congr rfl
    (g := fun b => (if b = x then u.val x y else 0) + if b = y then (u⁻¹).val x y else 0) fun b _ => ?_] at s
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at s
    exact eq_neg_of_add_eq_zero_left s
  · have := neg_one_le_wq_and_wq_le_one b
    by_cases d : wq m n x ≤ wq m n b
    · rw [h2 x b d, if_neg (show b ≠ y by rintro rfl; omega), one_apply]
      by_cases t : b = x
      · simp [t]
      · simp [t, Ne.symm t]
    · rw [h1 b y (by omega), if_neg (show b ≠ x by rintro rfl; omega), one_apply]
      by_cases t : b = y <;> simp [t]
theorem cell (hu : u ∈ MaximalParabolicRadical₂ v m n) (hp : p ∈ SymplecticParabolicOfBlocks v m n) (hk : k ∈ Kv _ v) (e : rs v m n * u = p * k) :
    dt p ≤ 1 ∧ ∀ x y, ‖u.val x y‖ * dt p ≤ 1 := by
  have d1 : dt p ≤ 1 := (cell_a hu hp hk e).det
  have d0 := dt_pos_of_mem_PQ hp
  have c := cell_c hu hp hk e
  refine ⟨d1, fun x y => (le_mul_inv_iff₀ d0).1 ?_⟩
  rw [one_mul]
  have := neg_one_le_wq_and_wq_le_one x; have := neg_one_le_wq_and_wq_le_one y
  by_cases a : wq m n x ≤ wq m n y
  · rw [mem_uSp.1 hu x y a]; exact (IsIntegralMatrix₃.one x y).trans ((one_le_inv₀ d0).2 d1)
  by_cases b : wq m n x = 1
  · have := c y.swap x.swap (by rw [show wq m n x.swap = -wq m n x from doubledWeight_swap _ x, b])
    rw [symplectic_inv_apply] at this
    rcases x with x | x <;> rcases y with y | y <;> simpa [sg] using this
  · rw [N_neg hu (by omega) (by omega), norm_neg]; exact c x y (by omega)
theorem dN_height_ball_le (N : ℕ) : dN v m n {u | HasEntriesBoundedByPow N u.1.val} ≤ ENNReal.ofReal ((qv v ^ (m * (2 * n + m + 1))) ^ N) := by
  have hl : tt v (-((N : ℤ) • maximalParabolicCocharacter m n)) ∈ SymplecticParabolicOfBlocks v m n := tt_par _
  have e := congrArg (· {u | u.1 ∈ Kv _ v}) (dN_map_cP hl)
  simp only [Measure.smul_apply, (explicit_unipotentHaarMeasure_holds F v m n).2] at e
  rw [Measure.map_apply (show Measurable (unipotentConjugation hl) from (unipotentConjugation hl).continuous.measurable)
    (s := {u | u.1 ∈ Kv _ v}) (isOpen_Kv.preimage continuous_subtype_val).measurableSet, dt_tt_eq_qv_zpow] at e
  refine (measure_mono fun u hu => ?_).trans (e.trans ?_).le
  · show (tt v _)⁻¹ * u.1 * tt v _ ∈ Kv _ v
    rw [tt_neg, inv_inv]
    refine mem_integralSp_iff.2 fun a b => ?_
    have w : ∀ a, wtL ((N : ℤ) • maximalParabolicCocharacter m n) a = N * wq m n a := fun a => by cases a <;> simp [wtL]
    rw [tt_conj, norm_mul, norm_unif_zpow, w, w]
    by_cases c : wq m n a ≤ wq m n b
    · rw [mem_uSp.1 u.2 a b c, one_apply]; split_ifs with d <;> simp [d]
    · refine (mul_le_mul_of_nonneg_left (hu a b) (zpow_pos (residueCard_pos₃ v) _).le).trans ?_
      rw [← zpow_natCast, ← zpow_add₀ (residueCard_ne_zero₄ v)]
      exact zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ v).le (by nlinarith [Int.natCast_nonneg N])
  · rw [show -∑ i : Fin m, (-((N : ℤ) • maximalParabolicCocharacter m n)) (i.castAdd n) = (m * N : ℕ) by simp [maximalParabolicCocharacter], zpow_natCast, ← pow_mul,
      ← pow_mul, mul_right_comm, ENNReal.smul_def, smul_eq_mul, mul_one]; rfl
theorem key {A : ℝ} (A1 : 1 ≤ A) (hA : ∀ W ∈ ProductWhittakerSpan ψ σ 𝒲, ∃ C, ∀ N a h, HasEntriesBoundedByPow N a.val → HasEntriesBoundedByPow N (a⁻¹).val → HasEntriesBoundedByPow N h.val →
    ‖W (a, h)‖ ≤ C * A ^ N) (hf : f ∈ Sec ψ σ 𝒲 1 z) : ∃ C, 0 ≤ C ∧ ∀ u : MaximalParabolicRadical₂ v m n, ∃ d, 0 < d ∧ d ≤ 1 ∧
    (∀ a b, ‖u.1.val a b‖ * d ≤ 1) ∧ ∀ N, HasEntriesBoundedByPow N u.1.val → ‖f ((w0 v m n)⁻¹ * u.1)‖ ≤ C * (d ^ z.re * A ^ N) := by
  obtain ⟨C, C0, h⟩ := bdP A1 hA hf
  obtain ⟨x, hx0, ex⟩ : ∃ x ∈ SymplecticParabolicOfBlocks v m n, (w0 v m n)⁻¹ = x * rs v m n :=
    ⟨_, leviSp_le _ (inv_mem (LongWeylElementProperties.lev (explicit_longWeylElement_holds F v m n))), by simp⟩
  obtain ⟨N0, h0⟩ := ht_ex x.val
  have x0 := dt_pos_of_mem_PQ hx0
  refine ⟨C * dt x ^ z.re * A ^ N0, by positivity, fun u => ?_⟩
  obtain ⟨p, hp, k, hk, e⟩ := G4.iwasawa_decomposition_parabolicSp₂ (maximalParabolicCocharacter m n) (rs v m n * u.1)
  obtain ⟨a, b⟩ := cell u.2 hp hk e
  refine ⟨_, dt_pos_of_mem_PQ hp, a, b, fun N hH => ?_⟩
  have t : HasEntriesBoundedByPow N p.val := by
    rw [← mul_inv_eq_iff_eq_mul.2 e, mul_val, mul_val]
    simpa using ((ht0.2 (mem_integralSp_iff.1 rs_mem_Kv)).mul hH).mul (ht0.2 (mem_integralSp_iff.1 (inv_mem hk)))
  have := h _ (mul_mem hx0 hp) k hk _ (h0.mul t)
  rw [mul_assoc x, ← e, leviDet_mul hx0 hp, Real.mul_rpow x0.le (dt_pos_of_mem_PQ hp).le, pow_add] at this
  rw [ex, mul_assoc x]
  exact this.trans (le_of_eq (by ring))
theorem dec {C A x y : ℝ} (A1 : 1 ≤ A) (C0 : 0 ≤ C) (z0 : 0 ≤ x) (r1 : A * qv v ^ (-x) ≤ 1) {d : ℝ} (d0 : 0 < d)
    {g : Matrix (SymplecticIndex₂ n) (SymplecticIndex₂ n) (Fv F v)} (a : ∀ a b, ‖g a b‖ * d ≤ 1) (b : ∀ N, HasEntriesBoundedByPow N g → y ≤ C * (d ^ x * A ^ N)) (N)
    (hN : ¬ HasEntriesBoundedByPow N g) : y ≤ C * A * (A * qv v ^ (-x)) ^ N := by
  classical
  have q0 := residueCard_pos₃ v
  obtain ⟨j, hj, l⟩ : ∃ j, Nat.find (ht_ex g) = j + 1 ∧ N ≤ j := by
    have := (Nat.lt_find_iff (ht_ex g) N).2 fun j l c => hN (c.mono l)
    exact ⟨Nat.find (ht_ex g) - 1, by omega, by omega⟩
  have n1 := Nat.find_min (ht_ex g) (m := j) (by omega)
  simp only [HasEntriesBoundedByPow, not_forall, not_le] at n1
  obtain ⟨s, t, n1⟩ := n1
  have e : d ^ x ≤ (qv v ^ (-x)) ^ j := by
    rw [← Real.rpow_mul_natCast q0.le, neg_mul, mul_comm, ← neg_mul, Real.rpow_mul q0.le]
    refine Real.rpow_le_rpow d0.le ?_ z0
    rw [Real.rpow_neg q0.le, Real.rpow_natCast, inv_eq_one_div, le_div_iff₀' (pow_pos q0 _)]
    exact (mul_le_mul_of_nonneg_right n1.le d0.le).trans (a s t)
  refine (b _ (hj ▸ Nat.find_spec (ht_ex g))).trans ?_
  rw [mul_assoc _ A]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) r1 l) (by positivity))) C0
  rw [mul_pow, pow_succ', ← mul_assoc A, mul_comm]; gcongr
theorem conv (D : LcDat ψ σ 𝒲) : ∃ x₀ : ℝ, ∀ z : ℂ, x₀ < z.re → ∀ f ∈ Sec ψ σ 𝒲 1 z, ∀ g,
    Integrable (fun u : MaximalParabolicRadical₂ v m n => f ((w0 v m n)⁻¹ * u.1 * g)) (dN v m n) := by
  obtain ⟨A, A1, hA⟩ := grY D
  have q1 := one_lt_residueCard₇ v
  have q0 := residueCard_pos₃ v
  have Q1 : 1 ≤ qv v ^ (m * (2 * n + m + 1)) := one_le_pow₀ q1.le
  obtain ⟨x₀, hx⟩ := pow_unbounded_of_one_lt (qv v ^ (m * (2 * n + m + 1)) * A) q1
  refine ⟨x₀, fun z hz f hf g => ?_⟩
  have z0 : 0 ≤ z.re := (Nat.cast_nonneg _).trans hz.le
  obtain ⟨C, C0, h⟩ := key A1 hA (rightTranslate_mem_sec hf g)
  have r0 : 0 < qv v ^ (-z.re) := Real.rpow_pos_of_pos q0 _
  have r : qv v ^ (m * (2 * n + m + 1)) * (A * qv v ^ (-z.re)) < 1 := by
    rw [← mul_assoc, Real.rpow_neg q0.le, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos q0 _), one_mul]
    exact hx.trans (by rw [← Real.rpow_natCast]; exact Real.rpow_lt_rpow_of_exponent_lt q1 hz)
  have r1 : A * qv v ^ (-z.re) ≤ 1 := (le_mul_of_one_le_left (by positivity) Q1).trans r.le
  have b : ∀ (u : MaximalParabolicRadical₂ v m n) N, u ∉ {u : MaximalParabolicRadical₂ v m n | HasEntriesBoundedByPow N u.1.val} →
      ‖f ((w0 v m n)⁻¹ * u.1 * g)‖ ≤ C * A * (A * qv v ^ (-z.re)) ^ N := fun u N hN =>
    let ⟨d, d0, _, a, b⟩ := h u; dec A1 C0 z0 r1 d0 a b N hN
  have ms : ∀ N, MeasurableSet {u : MaximalParabolicRadical₂ v m n | HasEntriesBoundedByPow N u.1.val} := fun N => IsClosed.measurableSet (by
    simp only [HasEntriesBoundedByPow, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le ((continuous_symplectic_entry i j).comp continuous_subtype_val).norm continuous_const)
  have ct : Continuous fun u : MaximalParabolicRadical₂ v m n => f ((w0 v m n)⁻¹ * u.1 * g) :=
    hf.1.isLocallyConstant.continuous.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  refine IntertwiningOperatorMajorants.integrable_dec _ _ ms (fun u => ht_ex _) (zero_le_one.trans Q1) (by positivity) r1 r dN_height_ball_le (C := C * A)
    ct.aestronglyMeasurable (fun u => ?_) b
  by_cases c : HasEntriesBoundedByPow 0 u.1.val
  · obtain ⟨d, d0, d1, -, b⟩ := h u
    refine (b 0 c).trans (mul_le_mul_of_nonneg_left ?_ C0)
    rw [pow_zero, mul_one]; exact (Real.rpow_le_one d0.le d1 z0).trans A1
  · simpa using b u 0 c
end LocalCoefficients.SymplecticLocalCoefficient
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ}
theorem fd_pts {H : Type} (Z : Submodule ℂ (H → ℂ)) [FiniteDimensional ℂ Z] : ∃ (s : Finset H) (z : H → H → ℂ),
    (∀ h, z h ∈ Z) ∧ ∀ φ ∈ Z, φ = ∑ h ∈ s, φ h • z h := by
  classical
  let R : ∀ s : Finset H, Z →ₗ[ℂ] (s → ℂ) := fun s => LinearMap.funLeft ℂ ℂ Subtype.val ∘ₗ Z.subtype
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (wellFounded_lt (α := Submodule ℂ Z)).has_min
    (Set.range fun s => LinearMap.ker (R s)) ⟨_, ∅, rfl⟩
  have k : LinearMap.ker (R s) = ⊥ := (Submodule.eq_bot_iff _).2 fun φ hφ => Subtype.ext (funext fun h => by
    have l : LinearMap.ker (R (insert h s)) ≤ LinearMap.ker (R s) := fun x hx =>
      funext fun a => congrFun hx ⟨a.1, Finset.mem_insert_of_mem a.2⟩
    have e := (l.lt_or_eq).resolve_left (hs _ ⟨_, rfl⟩)
    exact congrFun (show φ ∈ LinearMap.ker (R (insert h s)) from e ▸ hφ) ⟨h, Finset.mem_insert_self _ _⟩)
  obtain ⟨g, hg⟩ := (R s).exists_leftInverse_of_injective k
  refine ⟨s, fun h => g fun a => if a.1 = h then 1 else 0, fun h => (g _).2, fun φ hφ => ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hg ⟨φ, hφ⟩)
  rw [LinearMap.comp_apply, show R s ⟨φ, hφ⟩ = ∑ h ∈ s, φ h • fun a => if a.1 = h then 1 else 0 from funext fun a => by
    simp [R, Finset.sum_apply], map_sum] at this
  simpa using this.symm
theorem avg {H X : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SFinite μ] {𝒱 Z : Submodule ℂ (H → ℂ)} (ri : IsRightInvariantSpace 𝒱)
    (sm : ∀ f ∈ 𝒱, FSmooth f) {J : Subgroup H} (cJ : IsCompact (J : Set H)) [FiniteDimensional ℂ Z]
    (hZ : ∀ f ∈ 𝒱, (∀ j ∈ J, rt j f = f) → f ∈ Z) {G : X → H → ℂ} (hG : ∀ x, G x ∈ 𝒱)
    (ct : ∀ h, Continuous fun p : J × X => G p.2 (h * p.1)) (hi : ∀ h, Integrable (G · h) μ)
    (he : ∀ (θ : ℂ → ℂ) h, ∀ j ∈ J, ∫ x, θ (G x (h * j)) ∂μ = ∫ x, θ (G x h) ∂μ) : (fun h => ∫ x, G x h ∂μ) ∈ Z := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 cJ
  obtain ⟨s, z, a, b⟩ := fd_pts Z
  have i : ∀ h, Integrable (fun p : J × X => G p.2 (h * p.1)) ((normalizedHaar J Set.univ).prod μ) := fun h =>
    (integrable_prod_iff (ct h).aestronglyMeasurable).2 ⟨.of_forall fun j => hi (h * j.1), by
      rw [show (fun j : J => ∫ x, ‖G x (h * j)‖ ∂μ) = fun _ => ∫ x, ‖G x h‖ ∂μ from funext fun j => by
        have := he (fun c => (‖c‖ : ℝ)) h j j.2
        rw [integral_complex_ofReal, integral_complex_ofReal] at this
        exact_mod_cast this]
      exact integrable_const _⟩
  have e : ∀ h, ∫ x, G x h ∂μ = ∫ x, eK J (G x) h ∂μ := fun h => by
    rw [show ∫ x, eK J (G x) h ∂μ = _ from (integral_integral_swap (f := fun (j : J) x => G x (h * j)) (i h)).symm]
    simp [fun j : J => he (fun c => c) h j j.2]
  have m : ∀ x, eK J (G x) ∈ Z := fun x => hZ _ (compactAverage_mem_of_smooth ri (hG x) (sm _ (hG x))) fun j hj => translate_eK_of_mem _ hj
  rw [show (fun h => ∫ x, G x h ∂μ) = ∑ p ∈ s, (∫ x, eK J (G x) p ∂μ) • z p from funext fun h => by
    rw [e, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, ← integral_mul_const]
    rw [← integral_finsetSum _ fun p _ => Integrable.mul_const
      (show Integrable (fun x => eK J (G x) p) μ from (i p).integral_prod_right) _]
    exact integral_congr_ae (.of_forall fun x => by simpa [Finset.sum_apply] using congrFun (b _ (m x)) h)]
  exact Z.sum_mem fun p _ => Z.smul_mem _ (a p)
variable {ψ : AddChar (Fv F v) Circle} {σ : Rp (GLv (Fin m) v)} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)}
  {f : Sp (m + n) (Fv F v) → ℂ} {l w : Sp (m + n) (Fv F v)} {z : ℂ}
theorem ex_V (D : LcDat ψ σ 𝒲) : ∃ 𝒱 : Submodule ℂ (GLv (Fin m) v → ℂ), (𝒱 : Set _) = Wh σ ψ⁻¹ ∧ IsRightInvariantSpace 𝒱 ∧
    (∀ f ∈ 𝒱, FSmooth f) ∧ ∀ J : Subgroup (GLv (Fin m) v), IsOpen (J : Set (GLv (Fin m) v)) →
      ∃ Z ≤ 𝒱, FiniteDimensional ℂ Z ∧ ∀ f ∈ 𝒱, (∀ j ∈ J, rt j f = f) → f ∈ Z := by
  obtain ⟨_, ⟨l, hl, y0, rfl⟩, n0⟩ := D.gen
  have l0 : l ≠ 0 := by rintro rfl; exact n0 rfl
  let T : σ.Y →ₗ[ℂ] (GLv (Fin m) v → ℂ) := LinearMap.pi fun g => l ∘ₗ σ.π g
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun y e => irr_zero D.good.2 l0 (congrFun e)
  have e : ∀ g y, T (σ.π g y) = rt g (T y) := fun g y => funext fun a => by simp [T, rt]
  refine ⟨LinearMap.range T, Set.ext fun W => ⟨?_, ?_⟩, ?_, ?_, fun J hJ => ?_⟩
  · rintro ⟨y, rfl⟩; exact ⟨l, hl, y, rfl⟩
  · rintro ⟨l', hl', y, rfl⟩
    obtain ⟨r, rfl⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.whittaker_functional_unique (inv_cont D.cont) (inv_ne_one.2 D.ne) D.good.1 D.good.2 hl hl' l0
    exact ⟨r • y, funext fun a => by simp [T]⟩
  · rintro g _ ⟨y, rfl⟩; exact ⟨_, e g y⟩
  · rintro _ ⟨y, rfl⟩
    exact smooth_of_eventually_rightTranslate_eq ((LocalHarmonicAnalysis.Jac.smooth_iff.1 D.good.1 y).mono fun a h => by rw [← e, h])
  · obtain ⟨W, a, b⟩ := (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v σ.π D.good.1 D.good.2).2 J hJ
    refine ⟨W.map T, LinearMap.map_le_range, inferInstance, ?_⟩
    rintro _ ⟨y, rfl⟩ h
    exact ⟨y, b y fun j hj => inj (by rw [e, h j hj]), rfl⟩
theorem slices {𝒱 : Submodule ℂ (GLv (Fin m) v → ℂ)} (e : (𝒱 : Set _) = Wh σ ψ⁻¹) {W} (hW : W ∈ ProductWhittakerSpan ψ σ 𝒲) :
    (∀ h, (fun a => W (a, h)) ∈ 𝒱) ∧ ∀ a, (fun h => W (a, h)) ∈ 𝒲 := by
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W, h, W', h', rfl⟩ := hx
    exact ⟨fun y => by
      convert 𝒱.smul_mem (W' y) (show W ∈ (𝒱 : Set _) from e ▸ h) using 1; exact funext fun _ => mul_comm _ _,
      fun a => 𝒲.smul_mem (W a) h'⟩
  | zero => exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
  | add x y _ _ c c' => exact ⟨fun h => add_mem (c.1 h) (c'.1 h), fun h => add_mem (c.2 h) (c'.2 h)⟩
  | smul r x _ c => exact ⟨fun h => 𝒱.smul_mem r (c.1 h), fun h => 𝒲.smul_mem r (c.2 h)⟩
theorem w0M (hl : l ∈ MaximalParabolicLevi v m n) : w0 v m n * l * (w0 v m n)⁻¹ ∈ SymplecticParabolicOfBlocks v m n := leviSp_le _ (LongWeylElementProperties.M' (explicit_longWeylElement_holds F v m n) hl)
theorem IsMonomialWithLongPerm.dt {r} (h : IsMonomialWithLongPerm r) (hl : l ∈ MaximalParabolicLevi v m n) : dt (r * l * r⁻¹) = (dt l)⁻¹ := by
  have L := lev_of hl
  have e : ∀ i, ω m n (eG m n i) = (eG m n i.rev).swap := fun i => ρ_ext (by
    have := i.2; simp only [ρ_ω, eG, ρ_l, ρ_r, Sum.swap_inl, Fin.val_castAdd, Fin.val_rev]; split_ifs; omega)
  rw [dt_eq_norm_det_of_levi L, SymplecticLocalCoefficient.dt, show (r * l * r⁻¹).val.submatrix (eG m n) (eG m n) = diagonal (fun i => r.val (eG m n i) (ω m n (eG m n i))) *
      (((pa ⟨l, leviSp_le _ hl⟩)⁻¹).valᵀ.submatrix Fin.revPerm Fin.revPerm) * diagonal fun i => (r.val (eG m n i) (ω m n (eG m n i)))⁻¹ from
    Matrix.ext fun i j => by
      rw [mul_diagonal, diagonal_mul, submatrix_apply, monomial_conj_val h]; congr 2; rw [e, e]; exact lev_m L _ _,
    det_mul, det_mul, det_submatrix_equiv_self, det_transpose, mul_right_comm, ← det_mul, diagonal_mul_diagonal,
    show (fun i => r.val (eG m n i) (ω m n (eG m n i)) * (r.val (eG m n i) (ω m n (eG m n i)))⁻¹) = fun _ => 1 from
      funext fun i => mul_inv_cancel₀ (h _).ne, diagonal_one, det_one, one_mul, ← norm_inv, coe_units_inv, det_nonsing_inv,
    Ring.inverse_eq_inv']
theorem dt_w0_conj_eq_inv (hl : l ∈ MaximalParabolicLevi v m n) : dt (w0 v m n * l * (w0 v m n)⁻¹) = (dt l)⁻¹ := by
  have hx := LongWeylElementProperties.lev (explicit_longWeylElement_holds F v m n)
  have := Mo_rs.inv.dt (mul_mem (mul_mem hx hl) (inv_mem hx))
  rw [leviDet_mul (leviSp_le _ (mul_mem hx hl)) (leviSp_le _ (inv_mem hx)), leviDet_mul (leviSp_le _ hx) (leviSp_le _ hl),
    dt_inv_of_mem_PQ (leviSp_le _ hx), mul_right_comm, mul_inv_cancel₀ (dt_pos_of_mem_PQ (leviSp_le _ hx)).ne', one_mul] at this
  rw [← this]; congr 1; group
theorem intw_w0_conj_levi_mul (hl : l ∈ MaximalParabolicLevi v m n) (f : Sp (m + n) (Fv F v) → ℂ) (g) : intertwiningIntegral f (w0 v m n * l * (w0 v m n)⁻¹ * g) =
    ((dt l)⁻¹ ^ (2 * n + m + 1) : ℝ) * ∫ u, f (l * ((w0 v m n)⁻¹ * u.1 * g)) ∂dN v m n := by
  rw [← dt_w0_conj_eq_inv hl, ← integral_conj_dN (w0M hl) fun x => f (l * ((w0 v m n)⁻¹ * x * g))]
  simp [intertwiningIntegral, mul_assoc]
theorem small (hs : FSmooth f) (g) : ∀ᶠ j in 𝓝 (1 : Sp (m + n) (Fv F v)), j ∈ Kv _ v ∧ (j ∈ MaximalParabolicLevi v m n → ∀ (θ : ℂ → ℂ) l,
    ∫ u, θ (f (l * j * ((w0 v m n)⁻¹ * u.1 * g))) ∂dN v m n = ∫ u, θ (f (l * ((w0 v m n)⁻¹ * u.1 * g))) ∂dN v m n) := by
  have t : Tendsto (fun j => g⁻¹ * (w0 v m n * j * (w0 v m n)⁻¹) * g) (𝓝 1) (𝓝 1) :=
    ((continuous_const.mul ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const).tendsto' _ _
      (by simp)
  filter_upwards [isOpen_Kv.mem_nhds (one_mem _), t.eventually (hs.mem_nhds (rightTranslate_one₃ f))] with j a b
  refine ⟨a, fun c θ l => ?_⟩
  have := integral_conj_dN (inv_mem (w0M c)) fun x => θ (f (l * ((w0 v m n)⁻¹ * x * g)))
  rw [dt_inv_of_mem_PQ (w0M c), dt_w0_conj_eq_inv c, dt_eq_one_of_mem_Kv (leviSp_le _ c) a] at this
  simp only [inv_one, one_pow, Complex.ofReal_one, one_mul] at this
  rw [← this]
  refine integral_congr_ae (.of_forall fun u => congrArg θ ?_)
  rw [← congrFun b (l * (_ * (_ * _ * _) * g))]
  simp [rt, mul_assoc]
theorem integrable_levi_mul_w0_inv (hi : ∀ g, Integrable (fun u : MaximalParabolicRadical₂ v m n => f ((w0 v m n)⁻¹ * u.1 * g)) (dN v m n)) (hl : l ∈ MaximalParabolicLevi v m n) (g) :
    Integrable (fun u : MaximalParabolicRadical₂ v m n => f (l * ((w0 v m n)⁻¹ * u.1 * g))) (dN v m n) := by
  simpa [mul_assoc] using integrable_conj_parabolic (inv_mem (w0M hl)) (φ := fun x => f ((w0 v m n)⁻¹ * x * (w0 v m n * l * (w0 v m n)⁻¹ * g))) (hi _)
theorem norm_det_cpow_ne_zero₂ (a : GLv (Fin m) v) (z : ℂ) : (‖a.val.det‖ : ℂ) ^ z ≠ 0 := by simp [(det_pos a).ne']
theorem ct1 (hs : FSmooth f) {X : Type} [TopologicalSpace X] {c : X → Sp (m + n) (Fv F v)} (hc : Continuous c) (κ : ℂ) (l g) :
    Continuous fun p : X × MaximalParabolicRadical₂ v m n => κ * f (l * c p.1 * ((w0 v m n)⁻¹ * p.2.1 * g)) :=
  continuous_const.mul (hs.isLocallyConstant.continuous.comp ((continuous_const.mul (hc.comp continuous_fst)).mul
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_const)))
def GG (z : ℂ) (f : Sp (m + n) (Fv F v) → ℂ) (g : Sp (m + n) (Fv F v)) (u : MaximalParabolicRadical₂ v m n) (a : GLv (Fin m) v)
    (h : Sp n (Fv F v)) : ℂ := ((‖a.val.det‖ : ℂ) ^ z)⁻¹ * f (lv a h * ((w0 v m n)⁻¹ * u.1 * g))
theorem sl {𝒱 : Submodule ℂ (GLv (Fin m) v → ℂ)} (e : (𝒱 : Set _) = Wh σ ψ⁻¹) (hf : f ∈ Sec ψ σ 𝒲 1 z) (g u) :
    (∀ h, (fun a => GG z f g u a h) ∈ 𝒱) ∧ ∀ a, GG z f g u a ∈ 𝒲 := by
  obtain ⟨W, a, b⟩ := hf.2.2 ((w0 v m n)⁻¹ * u.1 * g)
  have : GG z f g u = fun a h => W (a, h) := funext₂ fun a h => by
    rw [GG, inv_mul_eq_iff_eq_mul₀ (norm_det_cpow_ne_zero₂ a z), ← b a h _ (isLevi_leviElement a h)]; simp
  rw [this]; exact slices e a
theorem sl1 (D : LcDat ψ σ 𝒲) (hf : f ∈ Sec ψ σ 𝒲 1 z)
    (hi : ∀ g, Integrable (fun u : MaximalParabolicRadical₂ v m n => f ((w0 v m n)⁻¹ * u.1 * g)) (dN v m n)) (g) :
    ∃ Z : Submodule ℂ (GLv (Fin m) v → ℂ), FiniteDimensional ℂ Z ∧ (∀ W ∈ Z, W ∈ Wh σ ψ⁻¹) ∧
      ∀ h, (fun a => ∫ u, GG z f g u a h ∂dN v m n) ∈ Z := by
  obtain ⟨𝒱, e, ri, sm, ad⟩ := ex_V D
  obtain ⟨j1, h1⟩ := exists_principalCongruenceSubgroupGL ((continuous_iG.tendsto' 1 1 iG_map_one).eventually (small hf.1 g))
  obtain ⟨Z, zl, zf, hZ⟩ := ad _ (principalCongruenceSubgroupGL_open j1)
  have d1 : ∀ a h u, ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin m) j1, GG z f g u (a * j) h =
      ((‖a.val.det‖ : ℂ) ^ z)⁻¹ * f (lv a h * iG n j * ((w0 v m n)⁻¹ * u.1 * g)) := fun a h u j hj => by
    rw [GG, lv_mul_left_eq_mul_iG, Units.val_mul, det_mul, norm_mul, ← dt_eq_norm_det_of_levi (lev_one_iG (n := n) (a := j)),
      dt_eq_one_of_mem_Kv (leviSp_le _ lev_one_iG.1) (h1 j hj).1, mul_one]
  refine ⟨Z, zf, fun W hW => e ▸ zl hW, fun h => ?_⟩
  refine avg (G := fun u a => GG z f g u a h) (dN v m n) ri sm (principalCongruenceSubgroupGL_compact j1) hZ (fun u => (sl e hf g u).1 h)
    (fun a => ?_) (fun a => (integrable_levi_mul_w0_inv hi (isLevi_leviElement a h).1 g).const_mul _) fun θ a j hj => ?_
  · exact (ct1 hf.1 (continuous_iG.comp continuous_subtype_val) _ _ _).congr fun p => (d1 a h p.2 p.1.1 p.1.2).symm
  · simp only [d1 a h _ j hj]; exact (h1 j hj).2 lev_one_iG.1 (fun c => θ (_ * c)) _
theorem sl2 (D : LcDat ψ σ 𝒲) (hf : f ∈ Sec ψ σ 𝒲 1 z)
    (hi : ∀ g, Integrable (fun u : MaximalParabolicRadical₂ v m n => f ((w0 v m n)⁻¹ * u.1 * g)) (dN v m n)) (g a) :
    (fun h => ∫ u, GG z f g u a h ∂dN v m n) ∈ 𝒲 := by
  obtain ⟨𝒱, e, -⟩ := ex_V D
  obtain ⟨j2, h2⟩ := exists_Kvc ((iS_cont.tendsto' 1 1 iS_one).eventually (small hf.1 g))
  obtain ⟨Z', zf', hZ'⟩ := D.wm.1.2.2.2.2 _ (Kvc_open j2)
  have d1 : ∀ h u j, GG z f g u a (h * j) =
      ((‖a.val.det‖ : ℂ) ^ z)⁻¹ * f (lv a h * iS m j * ((w0 v m n)⁻¹ * u.1 * g)) := fun h u j => by rw [GG, lv_mul_right_eq_mul_iS]
  refine (avg (G := fun u => GG z f g u a) (Z := Z' ⊓ 𝒲) (dN v m n) D.wm.1.1 D.wm.1.2.2.1 (Kvc_compact j2)
    (fun f a b => ⟨hZ' f a b, a⟩) (fun u => (sl e hf g u).2 a) (fun h => ?_)
    (fun h => (integrable_levi_mul_w0_inv hi (isLevi_leviElement a h).1 g).const_mul _) fun θ h j hj => ?_).2
  · exact (ct1 hf.1 (iS_cont.comp continuous_subtype_val) _ _ _).congr fun p => (d1 h p.2 p.1.1).symm
  · simp only [d1 h _ j]; exact (h2 j hj).2 lev_iS.1 (fun c => θ (_ * c)) _
theorem phi_mem (D : LcDat ψ σ 𝒲) (hf : f ∈ Sec ψ σ 𝒲 1 z)
    (hi : ∀ g, Integrable (fun u : MaximalParabolicRadical₂ v m n => f ((w0 v m n)⁻¹ * u.1 * g)) (dN v m n)) (g) :
    (fun p : GLv (Fin m) v × Sp n (Fv F v) => ∫ u, GG z f g u p.1 p.2 ∂dN v m n) ∈ ProductWhittakerSpan ψ σ 𝒲 := by
  obtain ⟨Z, zf, zl, s1⟩ := sl1 D hf hi g
  obtain ⟨s, y, a, b⟩ := fd_pts Z
  have := Submodule.sum_mem (ProductWhittakerSpan ψ σ 𝒲) (t := s)
    (f := fun p q => y p q.1 * ∫ u, GG z f g u p q.2 ∂dN v m n) fun p _ => Submodule.subset_span
    ⟨y p, zl _ (a p), _, sl2 D hf hi g p, rfl⟩
  convert this using 1
  funext q
  simpa [Finset.sum_apply, mul_comm] using congrFun (b _ (s1 q.2)) q.1
theorem intw_mem_Sec2 (D : LcDat ψ σ 𝒲) {s : ℂ} (hf : f ∈ InducedSectionsIdentity ψ σ 𝒲 s)
    (hi : ∀ g, Integrable (fun u : MaximalParabolicRadical₂ v m n => f ((w0 v m n)⁻¹ * u.1 * g)) (dN v m n)) : intertwiningIntegral f ∈ InducedSectionsLongWeyl ψ σ 𝒲 s := by
  refine ⟨smooth_of_eventually_rightTranslate_eq (Filter.mem_of_superset (hf.1.mem_nhds (rightTranslate_one₃ f)) fun h e => funext fun g => ?_),
    fun u hu g => ?_, fun g => ⟨_, phi_mem D hf hi g, fun a h l L => ?_⟩⟩
  · conv_rhs => rw [← show rt h f = f from e]
    simp [intertwiningIntegral, rt, mul_assoc]
  · have := integral_conj_dN (uSp_le _ hu) fun x => f ((w0 v m n)⁻¹ * (u * x) * g)
    rw [dt_eq_one_of_mem_uSp (uSp_le _ hu) hu] at this
    simp only [intertwiningIntegral, one_pow, Complex.ofReal_one, one_mul] at this ⊢
    rw [← integral_mul_left_eq_self (fun x : MaximalParabolicRadical₂ v m n => f ((w0 v m n)⁻¹ * x.1 * g)) ⟨u, hu⟩]
    simpa [mul_assoc] using this
  · simp only [GG]
    rw [intw_w0_conj_levi_mul L.1, integral_const_mul, ← lev_uniq L (isLevi_leviElement a h), ← mul_assoc, dt_eq_norm_det_of_levi L]
    congr 1
    have n0 : (‖a.val.det‖ : ℂ) ≠ 0 := by simp [(det_pos a).ne']
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ n0, inv_pow, Complex.ofReal_inv, Complex.ofReal_pow,
      ← Complex.cpow_natCast, ← Complex.cpow_neg]
    congr 1; push_cast; ring
end LocalCoefficients.SymplecticLocalCoefficient
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ}
variable {ψ : AddChar (Fv F v) Circle} {σ : Rp (GLv (Fin m) v)} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)}
  {f : Sp (m + n) (Fv F v) → ℂ} {l w : Sp (m + n) (Fv F v)} {z s : ℂ}
variable (ψ σ 𝒲 w z) in
def SectionSubmodule₂ : Submodule ℂ (Sp (m + n) (Fv F v) → ℂ) where
  carrier := Sec ψ σ 𝒲 w z
  zero_mem' := ⟨smooth_of_eventually_rightTranslate_eq (.of_forall fun _ => rfl), fun _ _ _ => rfl, fun _ => ⟨0, zero_mem _, by simp⟩⟩
  add_mem' := fun {f f'} a b => ⟨a.1.add b.1, fun u hu g => by simp [a.2.1 u hu, b.2.1 u hu], fun g =>
    let ⟨W, c, d⟩ := a.2.2 g; let ⟨W', c', d'⟩ := b.2.2 g
    ⟨W + W', add_mem c c', fun x y l L => by simp [d x y l L, d' x y l L, mul_add]⟩⟩
  smul_mem' := fun r f a => ⟨a.1.comp (r • ·), fun u hu g => by simp [a.2.1 u hu], fun g =>
    let ⟨W, c, d⟩ := a.2.2 g
    ⟨r • W, Submodule.smul_mem _ r c, fun x y l L => by simp [d x y l L, mul_left_comm]⟩⟩
theorem adm_sectionSubmodule_one (D : LcDat ψ σ 𝒲) : InducedWhittakerFunctional.Adm ψ (SectionSubmodule₂ ψ σ 𝒲 1 z) := ⟨fun g f hf => rightTranslate_mem_sec hf g, fun f hf => hf.1,
  fun f hf l a b g => by
    have h := explicit_longWeylElement_holds F v m n
    obtain ⟨W, c, d⟩ := hf.2.2 g
    have k := (LongWeylElementProperties.M h).1 b
    obtain ⟨k1, k2⟩ := h.2.2 l a b
    let q : InducedWhittakerFunctional.SymplecticParabolicBlock v m n := ⟨_, leviSp_le _ k⟩
    have L : AutomorphicRepresentationsGL.Sp.Lev (InducedWhittakerFunctional.pr q).1 (InducedWhittakerFunctional.pr q).2 q.1 := InducedWhittakerFunctional.lev_iff.2 ⟨k, rfl⟩
    have e := d _ _ _ L
    have e1 := d 1 1 1 (iG_map_one (v := v) (m := m) (n := n) ▸ lev_one_iG)
    have t := InducedWhittakerFunctional.pr_unipotent_of_mem_NS (l := q) k1
    have := InducedWhittakerFunctional.ch2_mul_apply_eq_of_mem_Y0 D c t.1 t.2
    simp only [one_mul, inv_one, mul_one, t.1.det, Units.val_one, det_one, norm_one, Complex.ofReal_one,
      Complex.one_cpow] at e e1
    rw [e, e1, show W (1, 1) = _ from this.symm, InducedWhittakerFunctional.ee, ← k2, InducedWhittakerFunctional.arg_lev (l := q) k, AddChar.map_add_eq_mul,
      Circle.coe_mul]; rfl⟩
theorem intw_rt_comm (f : Sp (m + n) (Fv F v) → ℂ) (g) : intertwiningIntegral (rt g f) = rt g (intertwiningIntegral f) :=
  funext fun x => by simp [intertwiningIntegral, rt, mul_assoc]
theorem intwAt (D : LcDat ψ σ 𝒲) (hi : ∀ f ∈ InducedSectionsIdentity ψ σ 𝒲 s, ∀ g,
    Integrable (fun u : MaximalParabolicRadical₂ v m n => f ((w0 v m n)⁻¹ * u.1 * g)) (dN v m n)) : IntertwiningAndJacquetConvergeAt ψ σ 𝒲 s := fun f hf => by
  refine ⟨hi f hf, intw_mem_Sec2 D hf (hi f hf), intw_rt_comm f, fun Λ hΛ => ?_⟩
  have i : ∀ f ∈ InducedSectionsIdentity ψ σ 𝒲 s, Integrable (fun u : MaximalParabolicRadical₂ v m n => f ((w0 v m n)⁻¹ * u.1) * InducedWhittakerFunctional.ee ψ u.1) (dN v m n) :=
    fun f hf => Integrable.mul_bdd (c := 1) (by simpa using hi f hf 1)
      ((InducedWhittakerFunctional.isLocallyConstant_ee₂ D.cont).continuous.comp continuous_subtype_val).aestronglyMeasurable (.of_forall fun u => (Circle.norm_coe _).le)
  let l : SectionSubmodule₂ ψ σ 𝒲 1 (s + (n + (m + 1) / 2)) →ₗ[ℂ] ℂ :=
    { toFun := fun f => InducedWhittakerFunctional.JacquetIntegral₂ ψ f.1
      map_add' := fun f g => by
        rw [InducedWhittakerFunctional.JacquetIntegral₂, InducedWhittakerFunctional.JacquetIntegral₂, InducedWhittakerFunctional.JacquetIntegral₂, ← integral_add (i _ f.2) (i _ g.2)]; simp [add_mul]
      map_smul' := fun z f => by
        rw [InducedWhittakerFunctional.JacquetIntegral₂, InducedWhittakerFunctional.JacquetIntegral₂, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]; simp [mul_assoc] }
  obtain ⟨L, hL⟩ := LinearMap.exists_extend l
  have e : ∀ f ∈ InducedSectionsIdentity ψ σ 𝒲 s, L f = InducedWhittakerFunctional.JacquetIntegral₂ ψ f := fun f hf => LinearMap.congr_fun hL ⟨f, hf⟩
  have k : IsWF ψ (InducedSectionsIdentity ψ σ 𝒲 s) L := InducedWhittakerFunctional.isWF_iff.2 fun f hf =>
    ⟨fun u hu => by rw [e _ (rightTranslate_mem_sec hf u), e f hf]; exact InducedWhittakerFunctional.ee_mul_JJ_rt (adm_sectionSubmodule_one D) hf hu, fun _ => e f hf⟩
  exact (((induced_whittaker_functional_unique F v m n ψ σ 𝒲 D _).1.2 L k).2.1 Λ hΛ f hf).trans (e f hf)
theorem intw_holds₂ : LocalCoefficients.IntertwiningOperatorSpecification := fun F _ _ v m n ψ σ 𝒲 D => by
  obtain ⟨x, h⟩ := conv D
  refine ⟨x, fun s hs => intwAt D (h _ ?_)⟩
  have : (0 : ℝ) ≤ n + (m + 1) / 2 := by positivity
  have e : (s + (n + (m + 1) / 2)).re = s.re + (n + (m + 1) / 2) := by simp
  linarith
theorem intw_add_of_integrable {f f' : Sp (m + n) (Fv F v) → ℂ}
    (a : ∀ g, Integrable (fun u : MaximalParabolicRadical₂ v m n => f ((w0 v m n)⁻¹ * u.1 * g)) (dN v m n))
    (b : ∀ g, Integrable (fun u : MaximalParabolicRadical₂ v m n => f' ((w0 v m n)⁻¹ * u.1 * g)) (dN v m n)) : intertwiningIntegral (f + f') = intertwiningIntegral f + intertwiningIntegral f' :=
  funext fun x => by simp only [intertwiningIntegral, Pi.add_apply]; exact integral_add (a x) (b x)
theorem intw_const_smul (c : ℂ) (f : Sp (m + n) (Fv F v) → ℂ) : intertwiningIntegral (c • f) = c • intertwiningIntegral f :=
  funext fun x => by simp only [intertwiningIntegral, Pi.smul_apply, smul_eq_mul]; exact integral_const_mul _ _
theorem ex_c (D : LcDat ψ σ 𝒲) (I : IntertwiningAndJacquetConvergeAt ψ σ 𝒲 s) : ∃ c : ℂ, ∀ Λ Λ', IsWF ψ (InducedSectionsIdentity ψ σ 𝒲 s) Λ →
    IsWF ψ (InducedSectionsLongWeyl ψ σ 𝒲 s) Λ' → ∀ f ∈ InducedSectionsIdentity ψ σ 𝒲 s, Λ' (intertwiningIntegral f) = c * Λ f := by
  obtain ⟨⟨Λ, h⟩, a⟩ := (induced_whittaker_functional_unique F v m n ψ σ 𝒲 D (s + (n + (m + 1) / 2))).1
  obtain ⟨⟨Λ', h'⟩, a'⟩ := (induced_whittaker_functional_unique F v m n ψ σ 𝒲 D (s - (n + (m + 1) / 2))).2
  let l : SectionSubmodule₂ ψ σ 𝒲 1 (s + (n + (m + 1) / 2)) →ₗ[ℂ] ℂ :=
    { toFun := fun f => Λ' (intertwiningIntegral f.1)
      map_add' := fun f g => (congrArg Λ' (intw_add_of_integrable (f := f.1) (f' := g.1) (I f.1 f.2).1 (I g.1 g.2).1)).trans (map_add _ _ _)
      map_smul' := fun z f => (congrArg Λ' (intw_const_smul z f.1)).trans (map_smul _ _ _) }
  obtain ⟨L, hL⟩ := LinearMap.exists_extend l
  have e : ∀ f ∈ InducedSectionsIdentity ψ σ 𝒲 s, L f = Λ' (intertwiningIntegral f) := fun f hf => LinearMap.congr_fun hL ⟨f, hf⟩
  obtain ⟨c, hc⟩ := (a Λ h).2.2 L fun f hf u hu => by
    rw [e _ (rightTranslate_mem_sec hf u), e f hf, intw_rt_comm]; exact (h' _ (I f hf).2.1).1 u hu
  exact ⟨c, fun M M' k k' f hf => by rw [(a' Λ' h').2.1 M' k' _ (I f hf).2.1, (a Λ h).2.1 M k f hf, ← e f hf, hc f hf]⟩
theorem lcAt (D : LcDat ψ σ 𝒲) (I : IntertwiningAndJacquetConvergeAt ψ σ 𝒲 s) :
    (WhittakerIntertwiningNonvanishing ψ σ 𝒲 s ↔ ∃ C, LcP ψ σ 𝒲 s C) ∧ (WhittakerIntertwiningNonvanishing ψ σ 𝒲 s → LcAt ψ σ 𝒲 s) := by
  obtain ⟨c, hc⟩ := ex_c D I
  obtain ⟨⟨Λ, h⟩, a⟩ := (induced_whittaker_functional_unique F v m n ψ σ 𝒲 D (s + (n + (m + 1) / 2))).1
  obtain ⟨⟨Λ', h'⟩, -⟩ := (induced_whittaker_functional_unique F v m n ψ σ 𝒲 D (s - (n + (m + 1) / 2))).2
  obtain ⟨f, hf, f0⟩ := (a Λ h).1
  have k : ∀ C, LcP ψ σ 𝒲 s C ↔ C * c = 1 := fun C => ⟨fun p => by
    have := p Λ Λ' h h' f hf
    rw [hc Λ Λ' h h' f hf, ← mul_assoc] at this
    exact (mul_eq_right₀ f0).1 this.symm, fun p M M' x y g hg => by rw [hc M M' x y g hg, ← mul_assoc, p, one_mul]⟩
  have nv : WhittakerIntertwiningNonvanishing ψ σ 𝒲 s ↔ c ≠ 0 := ⟨fun ⟨M, x, g, y, z⟩ => left_ne_zero_of_mul (hc Λ M h x g y ▸ z),
    fun p => ⟨Λ', h', f, hf, hc Λ Λ' h h' f hf ▸ mul_ne_zero p f0⟩⟩
  refine ⟨nv.trans ⟨fun p => ⟨c⁻¹, (k _).2 (inv_mul_cancel₀ p)⟩, fun ⟨C, p⟩ => right_ne_zero_of_mul_eq_one ((k C).1 p)⟩,
    fun p => ?_⟩
  have e := (k (lcoef ψ σ 𝒲 s)).1 (Classical.epsilon_spec (p := LcP ψ σ 𝒲 s) ⟨c⁻¹, (k _).2 (inv_mul_cancel₀ (nv.1 p))⟩)
  exact ⟨fun C => (k C).trans ⟨fun x => mul_right_cancel₀ (nv.1 p) (x.trans e.symm), fun x => x ▸ e⟩,
    left_ne_zero_of_mul_eq_one e⟩
theorem lcCond : LocalCoefficients.LcCond := fun F _ _ v m n ψ σ 𝒲 D =>
  let ⟨x, h⟩ := intw_holds₂ F v m n ψ σ 𝒲 D; ⟨x, fun s hs => lcAt D (h s hs)⟩
end LocalCoefficients.SymplecticLocalCoefficient
end
end
section
namespace LocalCoefficients
theorem longWeylElement_holds : W0 := SymplecticLocalCoefficient.explicit_longWeylElement_holds
theorem w0u : W0u := SymplecticLocalCoefficient.w0u
theorem unipotentHaarMeasure_holds : UnipotentHaarMeasure := SymplecticLocalCoefficient.explicit_unipotentHaarMeasure_holds
theorem intertwining_convergence : IntertwiningOperatorSpecification := SymplecticLocalCoefficient.intw_holds₂
theorem lcCond : LcCond := SymplecticLocalCoefficient.lcCond
end LocalCoefficients
end
