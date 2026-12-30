import Gln.GaussianModel.Arakelov.Digits.Charts
import Gln.GaussianModel.Arakelov.Digits.TaylorCoefficients
import Gln.GaussianModel.Arakelov.Digits.SerreWithDigits
import Gln.GaussianModel.Cohomology.Variety.Immersion

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Digit
open Finset Filter RamanujanBound RamanujanBound.Variety MvPolynomial Module TensorProduct
variable {k I : Type} {d : ℕ} {u : I → ℕ}

theorem smoothAt [CommRing k] {X : Variety k} [h : X.IsSmooth] (z : X.Point) : Algebra.IsSmoothAt k z.ideal := h.out z (bot_le (a := z.ideal))

theorem Base.of_field [Field k] (X : Variety k) [X.Projective] [X.IsSmooth] (h : X.PureDim d) (t : X.torsion X.A = ⊥) : Base X d := by
  refine ⟨.inl (Field.toIsField k), t, fun z => ?_⟩
  obtain ⟨s, d', y, n, c⟩ := z.exists_coordinates (smoothAt z)
  obtain ⟨w, -, m, hw⟩ := Point.exists_isMax_notMem n
  obtain rfl : d' = d := by simpa [c.height_eq hw m, Point.dim_eq_zero.2 m] using h.height_eq w
  exact ⟨s, y, n, c⟩

variable [CommRing k] {X : Variety k}

theorem Base.of_domain [IsDomain k] [IsPrincipalIdealRing k] (K : Type) [Field K] [NumberField K] [Algebra k K] [IsFractionRing k K] (X : Variety k) [X.Projective] [X.IsSmooth]
    [IsDomain X.A] [Module.IsTorsionFree k X.A] [Nonempty X.Point] : ∃ d, Base X d := by
  obtain ⟨z⟩ := ‹Nonempty X.Point›
  let η : X.Point := { z with ideal := ⊥, isPrime := inferInstance, homog := inferInstance, relevant := fun l => z.relevant (l.trans bot_le) }
  refine ⟨finrank η.Local Ω[η.Local⁄k], .inr (.of_ringEquiv K _ (FractionRing.algEquiv k K).symm), ?_, fun z => ?_⟩
  · obtain ⟨a, m, n⟩ := SetLike.not_le_iff_exists.1 η.relevant
    exact eq_bot_iff.2 fun b h => have ⟨_, e⟩ := h a m; (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ n)
  obtain ⟨s, d, y, n, c⟩ := z.exists_coordinates (smoothAt z)
  have ne : s.val ∉ η.ideal := fun m => n (bot_le (a := z.ideal) m)
  let P := MvPolynomial (Fin d) k
  let := (aeval (R := k) fun i => s.frac 1 (y i)).toRingHom.toAlgebra
  let := (η.germ ne).toAlgebra
  let φ := (η.germ ne).comp (aeval (R := k) fun i => s.frac 1 (y i))
  let := φ.toRingHom.toAlgebra
  have : Algebra.Etale P s.Chart := c.etale
  have := c.isChart.isAffine.isLocalization ne
  have : IsScalarTower k P η.Local := .of_algHom φ
  have : IsScalarTower P s.Chart η.Local := .of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyEtale s.Chart η.Local := .of_isLocalization (Form.prime ne).asIdeal.primeCompl
  have : Algebra.FormallyEtale P η.Local := .comp _ s.Chart _
  rw [finrank_eq_card_basis (((KaehlerDifferential.mvPolynomialBasis k (Fin d)).baseChange η.Local).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k P η.Local)),
    Fintype.card_fin]
  exact ⟨s, y, n, c⟩

namespace Standard
variable [e : Standard X] {g : X.G}

theorem mem_deg {a} : a ∈ X.deg g ↔ ∃ p ∈ homog k e.block (e.degree g), e.reduce p = a := by rw [e.deg_eq]; rfl

theorem reduce_mem {g p} (h : p ∈ homog k e.block g) : e.reduce p ∈ X.deg (e.degree.symm g) := mem_deg.2 ⟨p, by rwa [e.degree.apply_symm_apply], rfl⟩

theorem onto : Function.Surjective e.reduce := X.O.induction (fun _ _ h => (mem_deg.1 h).imp fun _ => And.right) fun _ _ => e.reduce.range.add_mem

theorem nonneg {a} (m : a ∈ X.deg g) (ne : a ≠ 0) : 0 ≤ e.degree g := by
  obtain ⟨p, h, rfl⟩ := mem_deg.1 m
  obtain ⟨m, z⟩ := ne_zero_iff.1 (ne_zero_of_map ne)
  rw [← h z]; exact sum_nonneg fun _ _ => nsmul_nonneg (by simp) _

def size (g : X.G) : ℕ := ∑ a, (e.degree g a).natAbs

theorem short_size {g : I → X.G} (h : ShortDeg u g) : Short u (size <| g ·) := .sum fun a => h ((Pi.evalAddMonoidHom _ a).comp e.degree.toAddMonoidHom)

theorem _root_.Arakelov.Digit.degree_le {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] {b : σ → ι} {m : σ →₀ ℕ} {g : ι → ℤ}
    (h : Finsupp.weight (fun s => Pi.single (b s) 1) m = g) : m.degree ≤ ∑ a, (g a).natAbs := by
  have : ∑ a, g a = m.degree := by simp only [← h, Finsupp.weight_eq_sum, Finset.sum_apply]; rw [sum_comm]; simp [Pi.single_apply, Finsupp.degree_eq_sum]
  simpa [this] using Int.natAbs_sum_le univ g

variable (g) in
abbrev Monomial := {m : e.σ →₀ ℕ // Finsupp.weight (fun s => Pi.single (e.block s) 1) m = e.degree g}

instance : Fintype e.σ := .ofFinite _

instance : Fintype (Monomial g) := ((Finsupp.finite_of_degree_le (size g)).subset fun _ => degree_le).fintype

def Monomial.form (m : Monomial g) : X.A := e.reduce (monomial m.1 1)

theorem Monomial.mem (m : Monomial g) : m.form ∈ X.deg g := mem_deg.2 ⟨_, isWeightedHomogeneous_monomial _ _ _ m.2, rfl⟩

theorem digits_form : Digits (I := Σ g : X.G, Monomial g) (size ·.1) (·.2.form) := (Digits.monomial (Short.refl.mono (degree_le ·.2.2)) (.const 1)).map e.reduce

theorem span_form : X.deg g ≤ .span k (.range (Monomial.form (g := g))) := fun a m => by
  obtain ⟨p, h, rfl⟩ := mem_deg.1 m
  rw [p.as_sum, map_sum]
  refine sum_mem fun m z => ?_
  rw [← mul_one (p.coeff m), ← smul_eq_mul, ← smul_monomial, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, h (mem_support_iff.1 z)⟩, rfl⟩)

end Standard

variable [e : Standard X] [base : Base X d]

variable (X d) in
structure Etale (h : X.G) extends Atlas X h where
  etale (α) : ∃ z : Fin d → (chart α).R, (aeval (R := k) z).toRingHom.Etale
  pos (α) : 0 ≤ e.degree (chart α).s.deg
  unit (α g) : 0 ≤ e.degree g → ∃ a ∈ X.deg g, IsUnit ((chart α).π a)

omit base in
theorem eventually_le {h : X.G} (pos : ∀ a, 0 < e.degree h a) (g : X.G) (c : ℤ) : ∀ᶠ m : ℕ in atTop, ∀ a, c ≤ e.degree (g + m • h) a :=
  eventually_all.2 fun a => (tendsto_natCast_atTop_atTop.eventually_ge_atTop (c - e.degree g a)).mono fun m l => by simp; nlinarith [pos a]

theorem nonempty_etale {h : X.G} (pos : ∀ a, 0 < e.degree h a) : Nonempty (Etale d X h) := by
  have := base.projective
  have key (z : X.Point) : ∃ χ : Chart X h, χ.s.val ∉ z.ideal ∧ (∃ z : Fin d → χ.R, (aeval (R := k) z).toRingHom.Etale) ∧
      ∀ g, 0 ≤ e.degree g → ∃ a ∈ X.deg g, IsUnit (χ.π a) := by
    obtain ⟨s, y, n, c⟩ := base.dim z
    have this a : ∃ j, e.block j = a ∧ e.reduce (.X j) ∉ z.ideal := by
      by_contra! all
      exact z.relevant (e.irr_eq.trans_le (Ideal.map_le_iff_le_comap.2 ((Ideal.prod_le_inf.trans (inf_le (mem_univ a))).trans (Ideal.span_le.2 (Set.image_subset_iff.2 all)))))
    choose j b out using this
    have mem a := Standard.reduce_mem (X := X) (isWeightedHomogeneous_X k _ (j a))
    let t : X.Form := ⟨_, _, SetLike.prod_mem_graded X.deg _ _ (F := univ) fun a _ => mem a⟩
    obtain ⟨r, loc⟩ := c.isChart.isLocalization_mul t
    obtain ⟨L, spec⟩ := (c.isChart.mul t).exists_laurent
    let ρ := (AddMonoidAlgebra.lift (s * t).Chart (s * t).Chart X.G 1).comp L.symm.toAlgHom
    let π := (ρ.restrictScalars k).comp (IsScalarTower.toAlgHom k X.A _)
    have unit : IsUnit (π (s * t).val) := (IsLocalization.Away.algebraMap_isUnit _).map ρ
    have units (g) (l : 0 ≤ e.degree g) : ∃ a ∈ X.deg g, IsUnit (π a) := by
      refine ⟨∏ a, e.reduce (.X (j a)) ^ (e.degree g a).toNat, ?_, ?_⟩
      · convert SetLike.prod_pow_mem_graded X.deg _ _ _ (F := univ) fun a _ => mem a
        exact e.degree.injective (funext fun a => by simpa [b, Pi.single_apply] using l a)
      · simp only [map_prod, map_pow]
        exact IsUnit.prod_iff.2 fun a m => (isUnit_of_dvd_unit (map_dvd π ((dvd_prod_of_mem _ m).mul_left _)) unit).pow _
    refine ⟨⟨s * t, _, π, unit, fun C _ _ p u => ?_, fun ⟨r, g, a, ha, b, hb, u, q⟩ => ⟨g, a, ha, b, hb, u.map ρ, ?_⟩, fun g => (eventually_le pos g 0).mono fun _ => units _⟩,
      z.isPrime.mul_notMem n (by simpa [t, Ideal.IsPrime.prod_mem_iff]), ⟨fun i => algebraMap s.Chart _ (s.frac 1 (y i)), ?_⟩, units⟩
    · let q := IsLocalization.Away.liftAlgHom (S := (s * t).Away) (s * t).val u
      refine ⟨q.comp (Subalgebra.val _), fun g => ⟨_, (((Group.isUnit (Multiplicative.ofAdd g)).map (AddMonoidAlgebra.of _ _)).map L).map q, fun a m => ?_⟩⟩
      obtain ⟨c, eq⟩ := spec g a m
      rw [show π a = c by simp [π, ρ, ← eq], show p a = q (algebraMap _ _ a) by simp [q], ← eq]
      exact .trans (by simp [← map_mul, -AlgEquiv.commutes]) (congrArg (_ * q ·) (L.commutes c))
    · exact (congrArg ρ q).symm.trans ((map_mul ..).trans ((mul_comm ..).trans (congrArg _ (ρ.commutes ⟨r, _⟩))))
    · convert RingHom.Etale.stableUnderComposition _ _ c.etale (RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway r (A := (s * t).Chart)))
      exact congrArg AlgHom.toRingHom (comp_aeval _ (IsScalarTower.toAlgHom k s.Chart (s * t).Chart)).symm
  choose χ out etale unit using key
  obtain ⟨S, span⟩ := IsCompactElement.exists_finset_of_le_iSup ((Submodule.fg_iff_compact _).1 (IsNoetherian.noetherian _)) (fun z => Ideal.span {(χ z).s.val}) le_rfl
  let := LinearOrder.lift' _ (Fintype.equivFin S).injective
  have nonneg (z) := Standard.nonneg (χ z).s.mem fun e => out z (e ▸ zero_mem _)
  refine ⟨{ι := S, chart := (χ ·), cover z := ?_, etale := (etale ·), pos := (nonneg ·), unit := (unit ·)}⟩
  by_contra! all
  exact out z (span.trans (iSup₂_le fun w m => (Ideal.span_singleton_le_iff_mem _).2 (all ⟨w, m⟩)) (Ideal.mem_iSup_of_mem z (by simp)))

omit e in
include base in
theorem Atlas.eq_zero {h g a} (𝒜 : Atlas X h) (m : a ∈ X.deg g) (z : ∀ α, (𝒜.chart α).π a = 0) : a = 0 := by
  have := base.projective
  obtain ⟨n, e⟩ := (eventually_all.2 fun α => (𝒜.chart α).exists_pow).exists
  exact base.torsion.le fun b h => (𝒜.irr_le n h).imp fun _ l =>
    (Ideal.span_le (I := (LinearMap.toSpanSingleton _ _ a).ker)).2 (Set.range_subset_iff.2 fun α => e α g a m (z α)) l

theorem _root_.Arakelov.Digits.repr {L ι : Type} [CommRing L] [Algebra k L] [Fintype ι] {f : I → L} (h : Digits u f) (b : Basis ι k L) (j) : Digits u fun i => b.repr (f i) j := by
  obtain ⟨S, n, fin, few, h⟩ := h.cost
  let T := Set.range (b.repr 1) ∪ ⋃ s ∈ S, .range fun p : ι × ι => b.repr (s * b p.1) p.2
  have key {f n} (h : HasGeneratedWeightLeCost S f n) : ∀ v m, (∀ j, HasGeneratedWeightLeCost T (b.repr v j) m) → ∀ j, HasGeneratedWeightLeCost T (b.repr (f * v) j) (n ^ (Fintype.card ι + 1) * m) := by
    induction h with intro v m h j
    | zero => simpa using HasGeneratedWeightLeCost.zero
    | one => simpa using h j
    | mem z =>
      rw [← b.sum_repr v]
      simp only [mul_sum, map_sum, Finsupp.finsetSum_apply, mul_smul_comm, map_smul]
      exact (HasGeneratedWeightLeCost.sum fun l _ => (h l).mul (.mem (.inr (Set.mem_biUnion z ⟨(l, j), rfl⟩)))).le (by simp [pow_succ]; nlinarith [(Fintype.card ι).lt_two_pow_self])
    | neg _ a => simpa using (a v m h j).neg
    | add _ _ a b => simpa [add_mul] using ((a v m h j).add (b v m h j)).le (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (pow_add_pow_le (by simp) (by simp) (by simp)))
    | mul _ _ a b => simpa only [mul_pow, mul_assoc] using a _ _ (b v m h) j
    | le _ l a => exact (a v m h j).le (by gcongr)
  exact .cost_digits_of_hasFewDigits (S := T) ((Set.finite_range _).union (fin.biUnion fun _ _ => Set.finite_range _)) ((few.pow _).mul (.const 2))
    fun i => mul_one (f i) ▸ key (h i) 1 2 (fun j => .mem (.inl ⟨j, rfl⟩)) j

variable (X) in
theorem exists_finrank_le : ∃ C, ∀ g, finrank k (X.deg g) ≤ C * (Standard.size g + 1) ^ d := by
  classical
  have := base.domain
  obtain ⟨𝒜⟩ := nonempty_etale (h := e.degree.symm 1) (by simp)
  let P := MvPolynomial (Fin d) k
  let F := FractionRing P
  have this α : ∃ (r : ℕ) (φ : Fin r → X.A →ₗ[k] F), (∀ a, (∀ j, φ j a = 0) → (𝒜.chart α).π a = 0) ∧
      ∀ j, Digits (I := Σ g : X.G, Standard.Monomial g) (Standard.size ·.1) (φ j ·.2.form) := by
    obtain ⟨z, h⟩ := 𝒜.etale α
    let R := (𝒜.chart α).R
    let : Algebra P R := (aeval (R := k) z).toRingHom.toAlgebra
    have : Algebra.Etale P R := h
    have : IsScalarTower k P R := .of_algHom (aeval z)
    have := Algebra.FormallyUnramified.finite_of_free F (F ⊗[P] R)
    let b := finBasis F (F ⊗[P] R)
    let ι := ((Algebra.TensorProduct.includeRight : R →ₐ[P] F ⊗[P] R).restrictScalars k).comp (𝒜.chart α).π
    exact ⟨_, fun j => (b.coord j).restrictScalars k ∘ₗ ι.toLinearMap, fun a z =>
      Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective P F) ((b.forall_coord_eq_zero_iff.1 z).trans (map_zero _).symm), (Standard.digits_form.map ι).repr b⟩
  choose r φ inj digits using this
  let Λ := Σ α, Fin (r α)
  obtain ⟨D, ne, p, hp, eq⟩ := (Digits.cases (fun l : Λ => (digits l.1 l.2).comp Prod.fst) Prod.snd).clear (nonZeroDivisors P)
  obtain ⟨C, le⟩ := hp.degree.add (.const 1)
  refine ⟨Fintype.card Λ * C ^ d, fun g => ?_⟩
  let Φ : X.A →ₗ[k] Λ → F := .pi fun l => algebraMap P F D ^ (Standard.size g + 1) • φ l.1 l.2
  let M := Submodule.span k (.range fun q : Λ × Mono d (C * (Standard.size g + 1)) => (Pi.single q.1 (algebraMap P F (monomial q.2.1 1)) : Λ → F))
  have mem : X.deg g ≤ M.comap Φ := Standard.span_form.trans <| Submodule.span_le.2 <| Set.range_subset_iff.2 fun m => by
    rw [SetLike.mem_coe, Submodule.mem_comap, ← univ_sum_single (Φ _)]
    refine sum_mem fun l _ => ?_
    rw [show Φ m.form l = _ from (eq (⟨g, m⟩, l)).symm, as_sum (p _)]
    refine (M.comap (LinearMap.single k (fun _ => F) l ∘ₗ (IsScalarTower.toAlgHom k P F).toLinearMap)).sum_mem fun α z => ?_
    rw [← mul_one (AddMonoidAlgebra.coeff _ α), ← smul_eq_mul, ← smul_monomial]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, ⟨α, le ⟨_, α, z⟩⟩), rfl⟩)
  have : Module.Finite k M := .span_of_finite k (Set.finite_range _)
  refine ((Φ.restrict mem).finrank_le_finrank_of_injective ((injective_iff_map_eq_zero _).2 fun a z => Subtype.ext (𝒜.eq_zero a.2 fun α => inj α _ fun j => ?_))).trans
    ((finrank_range_le_card _).trans (by rw [Fintype.card_prod, mul_assoc, ← mul_pow]; gcongr; exact card_mono_le))
  simpa [Φ, nonZeroDivisors.ne_zero ne] using congr($z.1 ⟨α, j⟩)

end Arakelov.Digit
