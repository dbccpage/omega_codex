import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Identities
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.MatrixAlgebra
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity

namespace ArtinSoluble.Det

open Matrix

variable {G : Type} [Group G] {n : Type} [Fintype n] [DecidableEq n] {A R : Type} [CommRing A] [CommRing R]

theorem irreducibleAt_map {ρ : Det G n A} {f : A →+* R} {G₀ : Subgroup G} {𝔭 : Ideal R} :
    (ρ.map f).IrreducibleAt G₀ 𝔭 ↔ ρ.IrreducibleAt G₀ (𝔭.comap f) := by simp [IrreducibleAt, det_gram_map]

theorem IrreducibleAt.mono {ρ : Det G n A} {G₀ G₁ : Subgroup G} {𝔭 𝔮 : Ideal A} (h : ρ.IrreducibleAt G₀ 𝔭)
    (hG : G₀ ≤ G₁) (h𝔮 : 𝔮 ≤ 𝔭) : ρ.IrreducibleAt G₁ 𝔮 :=
  let ⟨e, he, h⟩ := h; ⟨e, fun i => hG (he i), fun h' => h (h𝔮 h')⟩

theorem irreducibleAt_of_span {κ : Type} [Field κ] {ρ : Det G n A} {f : A →+* κ} {r : G →* Matrix n n κ}
    (h : ρ.map f = of r) {G₀ : Subgroup G} (hs : Submodule.span κ (r '' G₀) = ⊤) : ρ.IrreducibleAt G₀ (RingHom.ker f) := by
  rw [Set.image_eq_range] at hs
  obtain ⟨e, he⟩ := Gram.exists_det_ne_zero _ hs
  exact ⟨fun i => e i, fun i => (e i).2, by rwa [RingHom.mem_ker, ← det_gram_map, h, gram_of]⟩

theorem trace_one (ρ : Det G n A) : ρ.trace 1 = Fintype.card n :=
  ρ.identity (fun ρ => ρ.trace 1) (fun _ => Fintype.card n) (by simp) (by simp)

theorem irreducible_iff [IsLocalRing R] {ρ : Det G n R} :
    ρ.Irreducible ↔ ρ.IrreducibleAt ⊤ (IsLocalRing.maximalIdeal R) :=
  ⟨fun h => h _ inferInstance, fun h _ h𝔪 => IsLocalRing.eq_maximalIdeal h𝔪 ▸ h⟩

namespace Irreducible

variable {ρ ρ' : Det G n R} {r r' : G →* Matrix n n R}

theorem congr (h : ρ.Irreducible) (e : ∀ g, ρ'.trace g = ρ.trace g) : ρ'.Irreducible := by
  simpa only [Irreducible, IrreducibleAt, gram, e] using h

theorem map (h : ρ.Irreducible) (f : R →+* A) : (ρ.map f).Irreducible := fun 𝔪 h𝔪 => by
  obtain ⟨𝔫, h𝔫, le⟩ := Ideal.exists_le_maximal (𝔪.comap f) (Ideal.comap_ne_top f h𝔪.ne_top)
  exact irreducibleAt_map.2 ((h 𝔫 h𝔫).mono le_rfl le)

theorem exists_sum (h : ρ.Irreducible) :
    ∃ (J : Type) (_ : Fintype J) (c : J → R) (e : J → n × n → G), ∑ j, c j * (ρ.gram (e j)).det = 1 := by
  have : 1 ∈ Ideal.span (Set.range fun e => (ρ.gram e).det) := by
    by_contra h1
    obtain ⟨𝔪, h𝔪, le⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).2 h1)
    obtain ⟨e, -, he⟩ := h 𝔪 h𝔪
    exact he (le (Ideal.subset_span ⟨e, rfl⟩))
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 this
  exact ⟨c.support, inferInstance, fun j => c j, fun j => j,
    (Finset.sum_coe_sort c.support fun j => c j * (ρ.gram j).det).trans hc⟩

theorem exists_expand (h : (of r).Irreducible) :
    ∃ (J : Type) (_ : Fintype J) (a : J → R) (u v : J → G), ∀ x, ∑ j, (a j * (x * r (u j)).trace) • r (v j) = x := by
  obtain ⟨J, _, c, e, h⟩ := h.exists_sum
  refine ⟨J × (n × n) × (n × n), inferInstance, fun j => c j.1 * ((of r).gram (e j.1)).adjugate j.2.1 j.2.2,
    fun j => e j.1 j.2.1, fun j => e j.1 j.2.2, fun x => ?_⟩
  conv_rhs => rw [← one_smul R x, ← h]
  simp only [Finset.sum_smul, mul_smul, gram_of, Gram.det_smul, Finset.smul_sum, Fintype.sum_prod_type]

theorem span_eq_top (h : (of r).Irreducible) : Submodule.span R (Set.range r) = ⊤ := by
  obtain ⟨J, _, a, u, v, h⟩ := h.exists_expand
  exact eq_top_iff.2 fun x _ => h x ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem ext (h : (of r).Irreducible) {x y : Matrix n n R} (e : ∀ g, (r g * x).trace = (r g * y).trace) : x = y := by
  obtain ⟨J, _, a, u, v, h⟩ := h.exists_expand
  refine (h x).symm.trans (Eq.trans ?_ (h y))
  simp only [Matrix.trace_mul_comm x, Matrix.trace_mul_comm y, e]

theorem cont [TopologicalSpace G] [IsTopologicalGroup G] [Algebra A R] (h : (of r).Irreducible)
    (ht : IsCont A fun g => (r g).trace) : MatRep.Cont A r := fun i k => by
  obtain ⟨J, _, a, u, v, h⟩ := h.exists_expand
  refine (IsCont.sum .univ fun j _ => ((IsCont.const (a j)).mul (ht.comp (f := (· * u j)) (by fun_prop))).mul
    (.const (r (v j) i k))).congr fun g => ?_
  simpa [Matrix.sum_apply] using congr_fun₂ (h (r g)) i k

theorem scalar (h : (of r).Irreducible) {x : Matrix n n R} (e : ∀ g, r g * x = x * r g) : ∃ a : R, x = a • 1 := by
  have : LinearMap.mulRight R x = LinearMap.mulLeft R x := LinearMap.ext_on_range h.span_eq_top e
  obtain ⟨a, rfl⟩ := mem_range_scalar_of_commute_single (M := x) fun i j _ => LinearMap.congr_fun this _
  exact ⟨a, by simp [smul_one_eq_diagonal]⟩

theorem _root_.ArtinSoluble.Det.inner [Finite (MaximalSpectrum R)] (φ : Matrix n n R →ₐ[R] Matrix n n R) :
    ∃ P, IsUnit P ∧ ∀ x, φ x * P = P * x := by
  rcases isEmpty_or_nonempty n with _ | ⟨⟨o⟩⟩
  · exact ⟨1, isUnit_one, fun _ => Subsingleton.elim _ _⟩
  have H (𝔪 : MaximalSpectrum R) : ∃ a b, φ (single o o 1) a b ∉ 𝔪.1 := by
    by_contra! h
    have : ∑ i, φ (single i o 1) * φ (single o o 1) * φ (single o i 1) = 1 := by
      simp [← _root_.map_mul, ← map_sum, sum_single_one]
    have := congr_fun₂ this o o
    simp only [one_apply_eq, Matrix.sum_apply, mul_apply] at this
    refine 𝔪.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    rw [← this]
    exact sum_mem fun _ _ => sum_mem fun _ _ => Ideal.mul_mem_right _ _ (sum_mem fun _ _ => Ideal.mul_mem_left _ _ (h _ _))
  choose a b H using H
  obtain ⟨v, hv⟩ := ArtinSoluble.R.Split.chinese_remainder_semilocal (R := R) (M := n → R) fun 𝔪 => Pi.single (b 𝔪) 1
  let P : Matrix n n R := Matrix.of fun i j => (φ (single j o 1) *ᵥ v) i
  have hP (x i j) : (φ x * P) i j = (φ (x * single j o 1) *ᵥ v) i := by rw [_root_.map_mul, ← mulVec_mulVec]; rfl
  refine ⟨P, (isUnit_iff_isUnit_det _).2 (by_contra fun h => ?_), fun x => Matrix.ext fun i j => ?_⟩
  · obtain ⟨𝔪, h⟩ : ∃ 𝔪 : MaximalSpectrum R, P.det ∈ 𝔪.1 :=
      let ⟨𝔪, h𝔪, h⟩ := exists_max_ideal_of_mem_nonunits h; ⟨⟨𝔪, h𝔪⟩, h⟩
    let Q : Matrix n n R := Matrix.of fun i k => φ (single o i 1) (a 𝔪) k
    have h1 : Q * P = (φ (single o o 1) *ᵥ v) (a 𝔪) • 1 := Matrix.ext fun i j =>
      (hP (single o i 1) (a 𝔪) j).trans (by by_cases e : i = j <;> simp [e, one_apply])
    have h2 := 𝔪.1.mul_mem_left Q.det h
    rw [← Matrix.det_mul, h1, det_smul, Matrix.det_one, mul_one] at h2
    have h3 := Submodule.smul_top_le_comap_smul_top 𝔪.1 (LinearMap.proj (a 𝔪) ∘ₗ (φ (single o o 1)).mulVecLin) (hv 𝔪)
    have h3 : (φ (single o o 1) *ᵥ v) (a 𝔪) - φ (single o o 1) (a 𝔪) (b 𝔪) ∈ 𝔪.1 := by simpa [mulVec_sub] using h3
    exact H 𝔪 (by simpa using sub_mem (𝔪.2.isPrime.mem_of_pow_mem _ h2) h3)
  · have : x * single j o 1 = ∑ k, x k j • single k o (1 : R) := by
      ext s t
      simp [mul_apply, Matrix.sum_apply, single, ite_and]
    rw [hP, this]
    simp only [map_sum, _root_.map_smul, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem conj [Finite (MaximalSpectrum R)] (h : (of r).Irreducible) (e : ∀ g, (r' g).trace = (r g).trace) :
    ∃ P, IsUnit P ∧ ∀ g, r' g * P = P * r g := by
  have h' : (of r').Irreducible := h.congr (by simpa using e)
  obtain ⟨J, _, a, u, v, hx⟩ := h.exists_expand
  let φ : Matrix n n R →ₗ[R] Matrix n n R :=
    ∑ j, (a j • (traceLinearMap n R R ∘ₗ LinearMap.mulRight R (r (u j)))).smulRight (r' (v j))
  have hφ (g) : φ (r g) = r' g := h'.ext fun k => by
    simpa [φ, Finset.mul_sum, ← _root_.map_mul, e] using congrArg (fun x => (r k * x).trace) (hx (r g))
  obtain ⟨P, hP, H⟩ := inner (.ofLinearMap φ (by simpa using hφ 1) (φ.map_mul_iff.2
    (LinearMap.ext_on_range h.span_eq_top fun g => LinearMap.ext_on_range h.span_eq_top fun k => by
      simp [← _root_.map_mul, hφ])))
  exact ⟨P, hP, fun g => hφ g ▸ H (r g)⟩

theorem _root_.ArtinSoluble.Det.exists_algebra (ρ : Det G n R) : ∃ (Y : Type) (_ : Ring Y) (_ : Algebra R Y) (π : G →* Y)
    (T : Y →ₗ[R] R), Submodule.span R (Set.range π) = ⊤ ∧ (∀ g, T (π g) = ρ.trace g) ∧ (∀ x y, T (x * y) = T (y * x)) ∧
      ∀ x, (∀ y, T (y * x) = 0) → x = 0 := by
  let b := MonoidAlgebra.basis G R
  obtain ⟨T, hT⟩ : ∃ T : MonoidAlgebra R G →ₗ[R] R, ∀ g, T (MonoidAlgebra.of R G g) = ρ.trace g :=
    ⟨b.constr R ρ.trace, fun g => b.constr_basis R _ g⟩
  have hc (x y) : T (x * y) = T (y * x) := by
    induction x using MonoidAlgebra.induction_on <;> [skip; simp [add_mul, mul_add, *]; simp [*]]
    induction y using MonoidAlgebra.induction_on
    · rw [← _root_.map_mul, ← _root_.map_mul, hT, hT, ρ.trace_mul_comm]
    · simp only [add_mul, mul_add, map_add, *]
    · simp only [smul_mul_assoc, mul_smul_comm, _root_.map_smul, *]
  let I : Ideal (MonoidAlgebra R G) :=
    { carrier := {x | ∀ y, T (y * x) = 0}
      zero_mem' := by simp
      add_mem' a b y := by simp [mul_add, a y, b y]
      smul_mem' z x h y := by simpa [mul_assoc] using h (y * z) }
  have : I.IsTwoSided := ⟨fun z h y => by rw [← mul_assoc, hc, ← mul_assoc]; exact h _⟩
  let q := Ideal.Quotient.mkₐ R I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  obtain ⟨T', hT'⟩ : ∃ T' : (MonoidAlgebra R G ⧸ I) →ₗ[R] R, ∀ x, T' (q x) = T x :=
    ⟨(I.restrictScalars R).liftQ T fun x hx => by simpa using hx 1, fun _ => rfl⟩
  refine ⟨_, _, _, q.toMonoidHom.comp (MonoidAlgebra.of R G), T', Submodule.eq_top_iff'.2 fun x => ?_, fun g => (hT' _).trans (hT g),
    ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hq x
    induction x using MonoidAlgebra.induction_on
    · exact Submodule.subset_span ⟨_, rfl⟩
    · rw [map_add]; exact add_mem ‹_› ‹_›
    · rw [_root_.map_smul]; exact Submodule.smul_mem _ _ ‹_›
  · simpa only [hq.forall, ← _root_.map_mul, hT'] using hc
  · simp only [hq.forall, ← _root_.map_mul, hT']
    exact fun x h => Ideal.Quotient.eq_zero_iff_mem.2 h

theorem exists_of [IsDomain R] [CharZero R] [Finite (MaximalSpectrum R)] [Nonempty n] (h : ρ.Irreducible)
    (h2 : IsUnit (2 : R)) {σ : G} (hσ : ∀ g, ρ.trace (g * (σ * σ)) = ρ.trace g) (h1 : ρ.trace σ = 1) :
    ∃ r, ρ = of r := by
  obtain ⟨J, _, a, u, v, f1, f2⟩ : ∃ (J : Type) (_ : Fintype J) (a : J → R) (u v : J → G),
      (∀ x y, ∑ j, a j * (ρ.trace (x * u j) * ρ.trace (y * v j)) = 1 * ρ.trace (x * y)) ∧
      ∀ x y, ∑ j, a j * ρ.trace (u j * x * v j * y) = 1 * (ρ.trace x * ρ.trace y) := by
    obtain ⟨J, _, c, e, h⟩ := h.exists_sum
    refine ⟨J × (n × n) × (n × n), inferInstance, fun j => c j.1 * (ρ.gram (e j.1)).adjugate j.2.1 j.2.2,
      fun j => e j.1 j.2.1, fun j => e j.1 j.2.2, fun x y => ?_, fun x y => ?_⟩ <;>
    simp only [← h, Finset.sum_mul, mul_assoc, det_mul_trace_mul, det_mul_trace_mul_trace, Finset.mul_sum,
      Fintype.sum_prod_type]
  obtain ⟨Y, _, _, π, T, hs, hT, hc, hn⟩ := ρ.exists_algebra
  have hext {x y : Y} (e : ∀ g, T (π g * x) = T (π g * y)) : x = y := by
    have : T ∘ₗ LinearMap.mulRight R (x - y) = 0 := LinearMap.ext_on_range hs fun g => by simp [mul_sub, e]
    exact sub_eq_zero.1 (hn _ (LinearMap.congr_fun this))
  have F : ArtinSoluble.R.Split.IsFrame T (fun j => a j • π (u j)) fun j => π (v j) := by
    refine ⟨hc, fun x => ?_, fun x => ?_⟩
    · have : ∑ j, (T ∘ₗ LinearMap.mulRight R (a j • π (u j))).smulRight (π (v j)) = .id :=
        LinearMap.ext_on_range hs fun g => hext fun k => by
          simpa [Finset.mul_sum, ← _root_.map_mul, hT, mul_assoc, ρ.trace_mul_comm g k] using f1 g k
      simpa using LinearMap.congr_fun this x
    · have : ∑ j, LinearMap.mulRight R (π (v j)) ∘ₗ LinearMap.mulLeft R (a j • π (u j)) = T.smulRight 1 :=
        LinearMap.ext_on_range hs fun g => hext fun k => by
          rw [hc]
          simpa [Finset.sum_mul, ← _root_.map_mul, hT] using f2 g k
      simpa using LinearMap.congr_fun this x
  have s2 : π σ * π σ = 1 := hext fun g => by simp [← _root_.map_mul, hT, hσ]
  obtain ⟨i, hi⟩ := h2.exists_left_inv
  have idem {s : Y} (hs : s * s = 1) : i • (1 + s) * i • (1 + s) = i • (1 + s) := by
    have : (1 + s) * (1 + s) = (2 : R) • (1 + s) := by simp only [mul_add, add_mul, hs, one_mul, mul_one]; module
    rw [smul_mul_smul_comm, this, smul_smul, mul_assoc, hi, mul_one]
  obtain ⟨r, hr⟩ := F.exists_rep (n := n) (by rw [← π.map_one, hT, ρ.trace_one]) (idem (s := -π σ) (by simpa using s2))
    (idem s2) (by simp only [_root_.map_smul, map_add, map_neg, hT, h1, smul_eq_mul]; linear_combination hi)
  exact ⟨r.toMonoidHom.comp π, ext_trace fun g => by rw [trace_of, ← hT, ← hr]; rfl⟩

theorem exists_of_map [IsDomain A] [CharZero A] [Finite (MaximalSpectrum R)] [Nonempty n] {ρ : Det G n A}
    {f : A →+* R} (h : (ρ.map f).Irreducible) (h2 : IsUnit (2 : A)) {σ : G}
    (hσ : ∀ g, ρ.trace (g * (σ * σ)) = ρ.trace g) (h1 : ρ.trace σ = 1) : ∃ r, ρ.map f = of r := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨1, Det.ext (Subsingleton.elim _ _)⟩
  let S := (IsUnit.submonoid R).comap f
  have hS : S ≤ nonZeroDivisors A := le_nonZeroDivisors_of_noZeroDivisors (by simp [S, IsUnit.mem_submonoid_iff])
  let L := Localization S
  have : IsDomain L := IsLocalization.isDomain_localization hS
  have : CharZero L := charZero_of_injective_algebraMap (IsLocalization.injective L hS)
  obtain ⟨φ, hφ⟩ : ∃ φ : L →+* R, φ.comp (algebraMap A L) = f :=
    ⟨IsLocalization.lift (M := S) (g := f) fun s => s.2, IsLocalization.lift_comp _⟩
  have hl (x : L) (hx : IsUnit (φ x)) : IsUnit x := by
    obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj S x
    have ha : IsUnit (f a) := by
      rw [← RingHom.congr_fun hφ, RingHom.comp_apply, ← e, _root_.map_mul]
      exact hx.mul ((IsLocalization.map_units L s).map φ)
    exact isUnit_of_mul_isUnit_left (e ▸ IsLocalization.map_units L (⟨a, ha⟩ : S))
  have H (𝔫 : MaximalSpectrum L) : ∃ 𝔪 : MaximalSpectrum R, 𝔫.1 = 𝔪.1.comap φ := by
    have := Fintype.ofFinite (MaximalSpectrum R)
    obtain ⟨o⟩ : Nonempty (MaximalSpectrum R) := inferInstance
    obtain ⟨𝔪, -, le⟩ := (Ideal.subset_union_prime (s := .univ) (f := fun 𝔪 : MaximalSpectrum R => 𝔪.1.comap φ) (I := 𝔫.1)
      o o fun _ _ _ _ => inferInstance).1 fun x hx => by
        obtain ⟨𝔪, h𝔪, h⟩ := exists_max_ideal_of_mem_nonunits fun h => 𝔫.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (hl x h))
        exact Set.mem_iUnion₂.2 ⟨⟨𝔪, h𝔪⟩, by simp, h⟩
    exact ⟨𝔪, 𝔫.2.eq_of_le Ideal.IsPrime.ne_top' le⟩
  choose m H using H
  have : Finite (MaximalSpectrum L) := .of_injective m fun a b e => MaximalSpectrum.ext (by rw [H, H, e])
  have e : (ρ.map (algebraMap A L)).map φ = ρ.map f := by rw [map_map, hφ]
  rw [← e] at h ⊢
  obtain ⟨r, hr⟩ := exists_of (ρ := ρ.map (algebraMap A L)) (σ := σ)
    (fun 𝔫 h𝔫 => (irreducibleAt_map.1 (h _ (m ⟨𝔫, h𝔫⟩).2)).mono le_rfl (H ⟨𝔫, h𝔫⟩).le)
    (by simpa only [map_ofNat] using h2.map (algebraMap A L)) (by simp [hσ]) (by simp [h1])
  exact ⟨_, by rw [hr, map_of]⟩

end Irreducible

end ArtinSoluble.Det
