import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.Characters
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.PolarParts
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GeneralisedFraction
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity.FourierTrigonometricPolynomials
noncomputable section
open Matrix NumberField Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Katz
open ResidueDiscFormalGroup (At Per Gd Den)
open WeilPairingLegendre (der etr)
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n] [DecidableEq n]

include X in
theorem frob_period (a : 𝓞 k) : ∃ᶠ N in atTop, (p : 𝓞 k) ∣ a - a ^ p ^ N := by
  have sq : Squarefree (Ideal.span {(p : 𝓞 k)}) := fun P h => by
    have d := Ideal.le_of_dvd (pow_sub_one_dvd_differentIdeal ℤ (p := .span {(p : ℤ)}) P 2 (by simp [hp.out.ne_zero])
      (by simpa only [Ideal.map_span, image_singleton, map_natCast, sq] using h)) (discr_mem_differentIdeal k (𝓞 k))
    obtain ⟨u, v, e⟩ := ((Nat.prime_iff_prime_int.1 hp.out).coprime_iff_not_dvd.2 X.unr).intCast (R := 𝓞 k)
    rw [Ideal.isUnit_iff, Ideal.eq_top_iff_one, ← e]
    exact add_mem (P.mul_mem_left _ (by simpa using dvd_of_mul_left_dvd h)) (P.mul_mem_left _ (by simpa using d))
  have := (Ideal.span {(p : 𝓞 k)}).finiteQuotientOfFreeOfNeBot (by simp [hp.out.ne_zero])
  refine frequently_atTop.2 fun N => ?_
  obtain ⟨i, j, lt, e⟩ := finite_univ.exists_lt_map_eq_of_forall_mem fun i : ℕ => mem_univ (Ideal.Quotient.mk (.span {(p : 𝓞 k)}) (a ^ p ^ (i * N)))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt lt
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out (a - a ^ p ^ (j * N + N)) (a ^ p ^ (j * N + N)) (i * N)
  refine ⟨j * N + N, le_add_self, Ideal.mem_span_singleton.1 (Ideal.dvd_span_singleton.1 (sq.isRadical (p ^ (i * N)) _ ?_))⟩
  rw [Ideal.span_singleton_pow, Ideal.dvd_span_singleton, Ideal.mem_span_singleton]
  exact ⟨c - (a - a ^ p ^ (j * N + N)) * a ^ p ^ (j * N + N) * r, by linear_combination hc - hr⟩

theorem emb_witt (σ : k →+* ℂ) (a : 𝓞 k) : X.ι (σ a) ∈ Witt p := by
  have (r : ℕ) : ∃ w ∈ Witt p, ‖X.ι (σ a) - w‖ ≤ (p : ℝ)⁻¹ ^ r := by
    induction r generalizing a with
    | zero => exact ⟨0, zero_mem _, by simpa using Ad.norm_int X.ι σ a⟩
    | succ r ih =>
      obtain ⟨t, per, lt⟩ := K.WittRigidity.exists_per (Ad.norm_int X.ι σ a)
      have w := (per.map (algebraMap _ ℂ_[p])).mem_witt
      have l := max_lt lt (WeilPairingLegendre.inv_p_lt (p := p))
      obtain ⟨N, ⟨b, e⟩, hN⟩ := ((frob_period X a).and_eventually ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) l).eventually_le_const
        (u := (p : ℝ)⁻¹ ^ (r + 1)) (by simp [hp.out.pos]))).exists
      obtain ⟨v, m, h⟩ := ih b
      refine ⟨_, add_mem (pow_mem w (p ^ N)) (mul_mem m (natCast_mem _ p)), (congrArg norm ?_).trans_le
        (ule ((pow_near l.le le_sup_right w le_sup_left N).trans ((mul_le_of_le_one_left (by positivity) l.le).trans hN))
          ((norm_mul_le_of_le h WeilPairingLegendre.norm_p.le).trans (pow_succ _ _).ge))⟩
      have := congrArg (fun a => X.ι (σ (algebraMap (𝓞 k) k a))) e
      simp only [map_sub, map_mul, map_pow, map_natCast] at this
      linear_combination this
  choose w m h using this
  exact K.WittRigidity.witt_closed.mem_of_tendsto (WeilPairingLegendre.tendsto_of_near ⟨1, fun r => by rw [norm_sub_rev, one_mul]; exact h r⟩) (.of_forall m)

theorem dual_basis : ∃ (β : (k →+* ℂ) → kˣ) (c : (k →+* ℂ) → (k →+* ℂ) → ℂ), (∀ m, IsIntegral ℤ (β m).1) ∧ (∀ σ m, X.ι (c σ m) ∈ Witt p) ∧
    ∀ σ τ, ∑ m, c σ m * τ (β m) = if σ = τ then 1 else 0 := by
  let R := (Witt p).comap X.ι
  let M : Matrix (k →+* ℂ) (k →+* ℂ) R := of fun m σ => ⟨_, emb_witt X σ (RingOfIntegers.basis k (equivReindex k m))⟩
  have e : (discr k : ℂ) = R.subtype M.det ^ 2 := by
    rw [discr_eq_basisMatrix_det_sq, RingHom.map_det]; congr; ext; simp [M]
  have i : (discr k : ℂ)⁻¹ ∈ R := by
    have : algebraMap ℚ_[p] ℂ_[p] (discr k : ℚ_[p])⁻¹ ∈ Witt p :=
      algebraMap_mem_wittSubring ⟨(discr k : ℚ_[p])⁻¹, norm_inv (discr k : ℚ_[p]) ▸ inv_le_one_of_one_le₀ (not_lt.1 (mt Padic.norm_intCast_lt_one_iff.1 X.unr))⟩
    simpa [R] using this
  have u : IsUnit M.det := isUnit_iff_exists_inv.2 ⟨M.det * ⟨_, i⟩, R.subtype_injective (by
    rw [map_mul, map_mul, ← mul_assoc, ← sq, ← e]; simp [discr_ne_zero])⟩
  refine ⟨fun m => .mk0 _ (RingOfIntegers.coe_ne_zero_iff.2 ((RingOfIntegers.basis k).ne_zero (equivReindex k m))), fun σ m => M⁻¹ σ m,
    fun _ => RingOfIntegers.isIntegral_coe _, fun σ m => (M⁻¹ σ m).2, fun σ τ => ?_⟩
  have := congrArg R.subtype.mapMatrix (M.nonsing_inv_mul u)
  rw [map_mul, map_one] at this
  exact congrFun₂ this σ τ

variable (Z : Set (n → Af k)) (δ : kˣ) (x : n → k)

def locus : Set (n × X.Φ → ℂ) := emb X.Φ '' cellSet δ.1⁻¹ x

def simple : ((n × X.Φ → ℂ) → ℂ) →ₗ[ℂ] Frac (n × X.Φ) := .pi fun l => .pi fun _ => ((locus X δ x).indicator 1 l : ℂ) • .proj l

structure IsCellPresentation (α : Frac (n × X.Φ)) (F : (n × X.Φ → ℂ) → ℂ) (a : n × X.Φ → (n × X.Φ → ℂ) → ℂ) : Prop where
  rg : ∀ j, a j ∈ SemilocalLevelRing X Z δ
  pres : ∀ᶠ N : ChartAround X Z in atBot, IsPres (X.ord n) (X.M n) (locus X δ x) α N.c.gen F fun i => a (X.ord n i)
  unit : ∀ᶠ N : ChartAround X Z in atBot, ∀ y, emb X.Φ y ∈ N.c.tube → (∀ j, ‖X.ι (a j (emb X.Φ y))‖ < 1) → X.co y ∈ Z

variable {X Z δ x} {u y : n → k} {α α' : Frac (n × X.Φ)} {F F' : (n × X.Φ → ℂ) → ℂ} {a : n × X.Φ → (n × X.Φ → ℂ) → ℂ} {d : ℂ}

theorem simple_apply (l w) : simple X δ x F l w = (locus X δ x).indicator 1 l * F l := rfl

variable (X) in
theorem mem_cell : y ∈ cellSet δ.1⁻¹ x ↔ emb X.Φ y - emb X.Φ x ∈ lat X n δ := by rw [← map_sub, emb_mem]; simp [cellSet, mul_comm]
theorem IsCell.mem {γ} (h : IsCell X Z γ x u) (m : y ∈ cellSet γ x) : X.co y ∈ Z := let ⟨_, s, _, _, e⟩ := h.supp; s (e.superset m)
theorem IsCell.self {γ} (h : IsCell X Z γ x u) : X.co x ∈ Z := h.disc x (by simp)

theorem IsCellPresentation.add (h : IsCellPresentation X Z δ x α F a) (h' : IsCellPresentation X Z δ x α' F' a) (c : ℂ) : IsCellPresentation X Z δ x (c • α + α') (c • F + F') a :=
  ⟨h.rg, (h.pres.and h'.pres).mono fun _ e => e.1.add e.2 c, h.unit⟩
theorem IsCellPresentation.of_eq (h : IsCellPresentation X Z δ x α F a) (e : ∀ l w, α l w = α' l w) (e' : ∀ l, F l = F' l) : IsCellPresentation X Z δ x α' F' a := by rwa [← funext₂ e, ← funext e']
theorem IsCellPresentation.smul (h : IsCellPresentation X Z δ x α F a) (c : ℂ) : IsCellPresentation X Z δ x (c • α) (c • F) a := by simpa [sub_smul] using h.add h (c - 1)
theorem IsCellPresentation.sq (h : IsCellPresentation X Z δ x α F a) : IsCellPresentation X Z δ x α (F * ∏ j, a j) (a ^ 2) :=
  ⟨fun j => pow_mem (h.rg j) 2, h.pres.mono fun _ e => by simpa [(X.ord n).prod_comp a] using e.pow 1, h.unit.mono fun _ e => by simpa using e⟩

variable [hZ : Fact (X.IsFin Z)] (hX : X.mixed = ∅)
include hX

theorem IsCellPresentation.deriv (h : IsCellPresentation X Z δ x α F a) (d0 : d ≠ 0) (f : Fits X d δ) (s : HasBoundedDerivatives X Z d F) (j) :
    IsCellPresentation X Z δ x (fun l w => w j * α l w) (der (Pi.single j 1) F * ∏ i, a i - F * der (Pi.single j 1) (∏ i, a i)) (a ^ 2) := by
  have P : HasBoundedDerivatives X Z d (∏ i, a i) := .rg f (prod_mem fun i _ => h.rg i)
  have nat {F} (s : HasBoundedDerivatives X Z d F) : ∀ᶠ N : ChartAround X Z in atBot, der (Pi.single j 1) F ∈ natAlg (X.M n) N.c.gen :=
    (s.deriv hX j).bd.mono fun N e => by simpa [d0] using Subalgebra.smul_mem _ e.1 d⁻¹
  refine ⟨h.sq.rg, ?_, h.sq.unit⟩
  filter_upwards [h.pres, h.sq.pres, nat s, nat P, eventually_all.2 fun i => bounded_of_mem_semilocalLevelRing (h.rg i)] with N e e' n1 n2 b
  exact ⟨e'.reg, sub_mem (mul_mem n1 (prod_mem fun i _ => (b i).1)) (mul_mem e.mem n2), e.subset, e'.zeros,
    fun z m => polar_der (N.an e.mem (e.subset m)) (fun i => N.an (b i).1 (e.subset m)) (e.polar z m) j, fun z m => by ext; simp [e.support z m]⟩

theorem Bd.stalk (b : Bd X F Z) : X.padicAvatar₂ F ∈ X.stalk ⊤ Z ∧ X.Near Z (‖X.padicAvatar₂ F ·‖ ≤ 1) :=
  let ⟨N, e⟩ := Eventually.exists b
  ⟨⟨_, N.isTube, N.sub, (core_eq hX (X.tube N.c)).symm ▸ CMTypeData.isLimit_tube_avatar N.tors _ e.1, fun _ _ => trivial⟩, _, N.isTube, N.sub, fun x m => e.2 x m.1⟩

theorem IsCellPresentation.param (h : IsCellPresentation X Z δ x α F a) : X.IsParam Z fun i => X.padicAvatar₂ (a (X.ord n i)) := by
  have cl : IsClosed Z := by
    obtain ⟨Z₀, c, -, rfl⟩ := hZ.out
    have z : IsClosed (zeroAt (n := n) X.connᶜ) := by
      simp only [zeroAt, setOf_forall]
      exact isClosed_iInter fun i => isClosed_biInter fun w _ => isClosed_eq ((RestrictedProduct.continuous_eval w).comp (continuous_apply i)) continuous_const
    refine (congrArg IsClosed (Set.ext fun y => ?_)).mp (z.add_left_of_isCompact c)
    simp [Set.mem_add, ← eq_sub_iff_add_eq']
  obtain ⟨N, un, e⟩ := (h.unit.and (eventually_all.2 fun j => (eventually_isReg_of_mem_boundedRing (h.rg j)).and (bounded_of_mem_semilocalLevelRing (h.rg j)))).exists
  refine ⟨fun i => ((bounded_of_mem_semilocalLevelRing (h.rg _)).stalk hX).1, _, N.isTube, N.sub, fun z m => ⟨fun i => (e _).2.2 z m.1, fun out => ?_⟩⟩
  obtain ⟨y, o, t, v⟩ := (Eventually.and (preimage_mem_comap (cl.compl_mem_nhds out)) (((CMTypeData.TowerAvatar.ev_tube N.tors).1 m.1).and
    (eventually_all.2 fun j => N.value (e j).1 m.1))).exists
  by_contra! ne
  exact o (un y t ((X.ord n).surjective.forall.2 fun i => (v _).2 ▸ ((e _).2.2 z m.1).lt_of_ne (ne i)))

theorem IsCellPresentation.value (h : IsCellPresentation X Z δ x α F a) (C : IsCell X Z δ.1⁻¹ x u) {μ t} (ht : X.HasValues Z μ t) :
    μ (X.padicAvatar₂ F) (fun i => X.padicAvatar₂ (a (X.ord n i))) = t α := by
  obtain ⟨S, s, c, o, e⟩ := C.supp
  obtain ⟨N, P⟩ := h.pres.exists
  rw [locus, ← e] at P
  exact ht S s c o _ _ _ ⟨h.param hX, _, N.tors, _, _, _, N.sub, P, rfl, rfl⟩

theorem IsCell.pres (C : IsCell X Z δ.1⁻¹ x u) (rg : ∀ j, a j ∈ SemilocalLevelRing X Z δ) (z : ∀ j, a j (emb X.Φ x) = 0) {Δ : ℂ}
    (hΔ : (of fun i j => der (Pi.single j 1) (a i) (emb X.Φ x)).det = Δ) (nm : ‖X.ι Δ‖ = ‖∏ j : n × X.Φ, X.Ω j.2 * X.ι (j.2.1 δ)‖)
    (un : ∀ y, X.co y ∈ Z → emb X.Φ y - emb X.Φ x ∉ ResidueDiscFormalGroup.conn X.ι (lat X n δ) → ∃ j, ‖X.ι (a j (emb X.Φ y))‖ = 1) (b : Bd X F Z) :
    IsCellPresentation X Z δ x (Δ⁻¹ • simple X δ x F) F a := by
  have vol : ResidueDiscFormalGroup.vol X.ι (lat X n δ) ≤ ‖X.ι Δ‖ := by
    rw [nm, ResidueDiscFormalGroup.vol, ResidueDiscFormalGroup.jac, det_apply']
    refine ResidueDiscFormalGroup.sum_le (norm_nonneg _) fun σ _ => (ResidueDiscFormalGroup.mul_le (intCast_mem (complexPadicIntegers X.ι) _)).trans ?_
    rw [map_prod, norm_prod, norm_prod]
    gcongr with j; exact der_le hX ((ResidueDiscFormalGroup.par _ _).reg _) j
  have T := (level X n δ).tors
  obtain ⟨c, c1, c2, c3⟩ := cuts (Model.isGood X T) (finMod hZ.out δ) (a := a) (fun j => forall_mem_image.2 (rg j)) ⟨x, C.self, rfl⟩ (emb_tors X x) z
    (by unfold ResidueDiscFormalGroup.jac ResidueDiscFormalGroup.dd; simp only [fderiv_comp_add_right, zero_add]; exact hΔ ▸ vol) (forall_mem_image.2 un)
  refine ⟨rg, ?_, (ev_chart c c1).mono fun N e y t s => C.disc y fun i => ?_⟩; swap
  · rw [div_inv_eq_mul, mul_comm]; exact conn_disc X (map_sub (emb X.Φ) y x ▸ c3 _ (e.2 y t) s) i
  filter_upwards [ev_chart c c1, b, eventually_all.2 fun j => eventually_isReg_of_mem_boundedRing (rg j)] with N e b r
  have l := N.c.pol.lat.inf (N.tors.trans T.symm)
  refine ⟨⟨_, CMTypeData.TowerAvatar.tors_inf' N.tors T, N.c.isAff.mono l inf_le_left, fun _ => (r _).mono l inf_le_right⟩, b.1,
    forall_mem_image.2 fun y m => N.gen (C.mem m), fun w g h => ?_, forall_mem_image.2 fun y m => ?_, fun l m => by ext; simp [simple_apply, m]⟩
  · have m := c2 w (e.1 g) ((X.ord n).surjective.forall.2 h)
    obtain ⟨y, e⟩ := lat_rat X m
    exact ⟨y + x, by simpa [mem_cell X, e] using m⟩
  have g := N.gen (C.mem m)
  have per (j) := (rg j x C.self).per
  rw [show (Δ⁻¹ • simple X δ x F) (emb X.Φ y) = fun _ => F (emb X.Φ y) / Δ by
    ext; simp [simple_apply, show emb X.Φ y ∈ locus X δ x from ⟨y, m, rfl⟩, div_eq_inv_mul]]
  rw [mem_cell X] at m
  exact polar_simple (N.an b.1 g) (fun j => N.an ((r j).mem_natAlg T) g) (fun j => ((per j).eq m).trans (z j)) (by simpa using ResidueDiscFormalGroup.vol_pos.trans_le vol)
    ((congrArg det (Matrix.ext fun i j => (per_der (per i) _).eq m)).trans hΔ)

theorem IsCell.params [Nonempty n] (C : IsCell X Z δ.1⁻¹ x u) : ∃ Δ : ℕ → ℂ, Tendsto (fun r => X.ι (Δ r)) atTop (𝓝 (∏ j : n × X.Φ, X.ι (j.2.1 δ.1⁻¹) / X.Ω j.2)) ∧
    ∀ᶠ r in atTop, ∃ a : _ → _, (∀ j, a j ∈ NearWittFunctions X Z δ (Etale X δ x) r) ∧ ∀ F, Bd X F Z → IsCellPresentation X Z δ x (Δ r • simple X δ x F) F a := by
  obtain ⟨β, c, int, w, dual⟩ := dual_basis X
  choose χ gr val using fun m => exists_chi Z hX (β m * δ) x
  replace val (m i) := val m i x (by simp)
  simp only [sub_self, mul_zero, AddChar.map_zero_eq_one, map_one, one_mul] at val
  obtain ⟨b, hb⟩ : ∃ b : ℕ → n × X.Φ → _, ∀ r j, b r j = ∑ m, c j.2 m • (χ m j.1 r - 1) := ⟨_, fun _ _ => rfl⟩
  have mem (r j) : b r j ∈ NearWittFunctions X Z δ (Etale X δ x) r := by
    rw [hb]
    refine sum_mem fun m _ => Subring.mul_mem _ (x := fun _ => c j.2 m) ⟨const_mem_semilocalLevelRing (witt_le (w _ _)), fun _ => .of_forall fun _ => ⟨_, w j.2 m, by simp⟩⟩
      (sub_mem ⟨semilocalLevelRing_mono (by simpa using int m) (gr m j.1 r).1, fun e => (gr m j.1 r).2 fun i σ h => ?_⟩ (one_mem _))
    simpa [mul_assoc] using umul (WeilPairingLegendre.norm_int X (int m) σ) (e i σ h)
  let M (r) : Matrix (n × X.Φ) (n × X.Φ) ℂ := of fun i j => der (Pi.single j 1) (b r i) (emb X.Φ x)
  have lim : Tendsto (fun r => X.ι (M r).det) atTop (𝓝 (∏ j : n × X.Φ, X.Ω j.2 * X.ι (j.2.1 δ))) := by
    simp only [RingHom.map_det]
    rw [← det_diagonal]
    refine (continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)
    refine ((tendsto_finset_sum .univ fun m _ => ((val m i.1).2 j).const_mul (X.ι (c i.2 m))).congr fun r => ?_).trans_eq (congrArg _ ?_)
    · have : HasFDerivAt (∑ m, c i.2 m • (χ m i.1 r - 1)) _ _ :=
        HasFDerivAt.sum fun m _ => (((gr m i.1 r).1 x C.self).diff.hasFDerivAt.sub_const 1).const_smul (c i.2 m)
      simp [M, der, hb, this.fderiv]
    by_cases e : i.1 = j.1
    · simp only [e, if_true, Units.val_mul, j.2.1.map_mul, ← mul_assoc, ← X.ι.map_mul, ← Finset.sum_mul, ← map_sum, dual]
      by_cases e' : i.2 = j.2 <;> simp [diagonal_apply, Prod.ext_iff, e, e', mul_comm]
    · simp [diagonal_apply, Prod.ext_iff, e]
  have ne : ∏ j : n × X.Φ, X.Ω j.2 * X.ι (j.2.1 δ) ≠ 0 := by simp [Finset.prod_eq_zero_iff, WeilPairingLegendre.Ω_ne_zero]
  refine ⟨fun r => (M r).det⁻¹, by simpa only [map_inv₀, ← Finset.prod_inv_distrib, _root_.mul_inv_rev, div_eq_mul_inv] using lim.inv₀ ne, ?_⟩
  filter_upwards [lim.eventually_mem ((IsUltrametricDist.isOpen_sphere (0 : ℂ_[p]) (norm_ne_zero_iff.2 ne)).mem_nhds (mem_sphere_zero_iff_norm.2 rfl)),
    eventually_all.2 fun m => eventually_all.2 fun i => (val m i).1] with r nm one
  obtain ⟨h, hg, h0, h1⟩ := exists_hole Z hX δ x (Etale X δ x) r
  have ma (j) := add_mem (mem r j) (mul_mem (sub_mem (one_mem _) (mem r j)) (mul_mem hg hg))
  refine ⟨_, ma, fun F => C.pres hX (fun j => (ma j).1) (by simp [h0, hb, one]) (congrArg det (Matrix.ext fun i j => ?_)) (mem_sphere_zero_iff_norm.1 nm) fun y m e => ?_⟩
  · have df {G} (g : G ∈ NearWittFunctions X Z δ (Etale X δ x) r) := (g.1 x C.self).diff.hasFDerivAt
    simp [M, der, ((df (mem r i)).add ((df (sub_mem (one_mem _) (mem r i))).mul ((df hg).mul (df hg)))).fderiv, h0]
  obtain ⟨σ⟩ : Nonempty (k →+* ℂ) := inferInstance
  have : Nonempty X.Φ := (em (σ ∈ X.Φ)).elim (⟨_, ·⟩) fun h => ⟨_, (X.type σ).2 h⟩
  obtain ⟨j⟩ : Nonempty (n × X.Φ) := inferInstance
  refine ⟨j, ResidueDiscFormalGroup.unit_of_sub (b := 1) ((congrArg (‖X.ι ·‖) ?_).trans_lt
    ((ResidueDiscFormalGroup.mul_le ((mul_mem (sub_mem (mem r j) (one_mem _)) (add_mem hg (one_mem _))).1 y m).le).trans_lt (h1 y m e))) (by simp)⟩
  simp; ring

omit hX hZ in
theorem tendsto_simple (T : Frac (n × X.Φ) →ₛₗ[X.ι] ℂ_[p]) {δ' : kˣ} (int : ∀ i, IsIntegral ℤ (u i / δ'.1)) {E : ℕ → (n × X.Φ → ℂ) → ℂ} {c : ℂ_[p]}
    (per : ∀ r, Per (lat X n δ') (E r)) (lim : ∀ y ∈ cellSet δ.1⁻¹ x, Tendsto (fun r => X.ι (E r (emb X.Φ y))) atTop (𝓝 (c * X.ι (etr (u ⬝ᵥ y))))) :
    Tendsto (fun r => T (simple X δ x (E r))) atTop (𝓝 (c * T (cell X δ.1⁻¹ x u 0 0))) := by
  classical
  obtain ⟨m, m0, hm⟩ := (level X n δ).lat.exists_nsmul ((level X n δ).tors.trans (level X n δ').tors.symm)
  have := WeilPairingLegendre.finite_quot (level X n δ').lat.fg m0 hm
  obtain ⟨Q, _, f, hf⟩ : ∃ (Q : Type) (_ : Fintype Q) (f : cellSet δ.1⁻¹ x → Q), ∀ a b, f a = f b ↔ emb X.Φ a.1 - emb X.Φ b.1 ∈ lat X n δ' :=
    ⟨_, @Fintype.ofFinite _ this, fun a => Submodule.Quotient.mk ⟨_, (mem_cell X).1 a.2⟩, by simp [Submodule.Quotient.eq]⟩
  choose g hg using fun q : range f => q.2
  have key (F : (n × X.Φ → ℂ) → ℂ) (h : ∀ a b, emb X.Φ a - emb X.Φ b ∈ lat X n δ' → F (emb X.Φ a) = F (emb X.Φ b)) :
      simple X δ x F = ∑ q, F (emb X.Φ (g q).1) • simple X δ x fun l => if l - emb X.Φ (g q).1 ∈ lat X n δ' then 1 else 0 := by
    ext l w
    simp only [Finset.sum_apply, Pi.smul_apply, simple_apply]
    by_cases e : l ∈ locus X δ x; swap; simp [e]
    obtain ⟨a, ha, rfl⟩ := id e
    simp only [← hf ⟨a, ha⟩, hg]
    rw [Fintype.sum_eq_single (rangeFactorization f ⟨a, ha⟩) fun q ne => by rw [if_neg fun e => ne (Subtype.ext e.symm)]; simp,
      h _ a ((hf _ ⟨a, ha⟩).1 (hg (rangeFactorization f ⟨a, ha⟩)))]
    simp [e]
  have inj := X.emb_injective (n := n)
  have e : cell X δ.1⁻¹ x u 0 0 = simple X δ x (Function.extend (emb X.Φ) (fun y => etr (u ⬝ᵥ y)) 0) := by
    ext l w
    obtain ⟨y, rfl⟩ | e := em (∃ y, emb X.Φ y = l)
    · simp [cell, simple_apply, inj.extend_apply, indicator_apply, locus, inj.eq_iff]
    · simp [cell, simple_apply, Function.extend_apply' _ _ _ e]
  rw [e, key _ fun a b h => ?_]
  · simp only [key (E _) fun _ _ => (per _).eq, map_sum, T.map_smulₛₗ, smul_eq_mul, Finset.mul_sum, ← mul_assoc, inj.extend_apply]
    exact tendsto_finset_sum _ fun q _ => (lim _ (g q).2).mul_const _
  rw [← map_sub, emb_mem] at h
  refine eq_of_div_eq_one ?_
  rw [inj.extend_apply, inj.extend_apply, ← AddChar.map_sub_eq_div, ← dotProduct_sub]
  exact WeilPairingLegendre.etr_eq_one_of_isIntegral (.sum _ fun i _ => by simpa [← mul_assoc] using (int i).mul (h i))

theorem IsCell.char (C : IsCell X Z δ.1⁻¹ x u) : ∃ (E : ℕ → (n × X.Φ → ℂ) → ℂ) (δ' : kˣ), (∀ r, E r ∈ NearWittFunctions X Z δ' True r) ∧
    (∀ d, Fits X d δ → (∀ j, ‖X.ι d * (X.Ω j.2 * X.ι (emb X.Φ u j))‖ ≤ 1) → ∀ r, HasBoundedDerivatives X Z d (E r)) ∧ ∀ T : Frac (n × X.Φ) →ₛₗ[X.ι] ℂ_[p],
      Tendsto (fun r => T (simple X δ x (E r))) atTop (𝓝 (T (cell X δ.1⁻¹ x u 0 0))) ∧ ∀ j,
      Tendsto (fun r => T (simple X δ x (der (Pi.single j 1) (E r)))) atTop (𝓝 (X.Ω j.2 * X.ι (emb X.Φ u j) * T (cell X δ.1⁻¹ x u 0 0))) := by
  classical
  obtain ⟨δ', int⟩ : ∃ δ' : kˣ, ∀ i, IsIntegral ℤ (u i / δ'.1) := by
    obtain ⟨m, ne, h⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image u)
    exact ⟨(Units.mk0 (m : k) (mod_cast ne))⁻¹, by simpa [mul_comm] using h⟩
  choose χ gr val using fun i => exists_chi Z hX (.mk0 _ (C.u_ne i)) 0 i
  simp only [Pi.zero_apply, sub_zero, Units.val_mk0] at val
  replace val (y m i) := val i y (C.conn y (C.mem m) i)
  have mem (r) : ∏ i, χ i r ∈ NearWittFunctions X Z δ' True r := prod_mem fun i _ => ⟨semilocalLevelRing_mono (δ := .mk0 _ (C.u_ne i)) (int i) (gr i r).1, fun _ => (gr i r).2 (by simp [Etale])⟩
  have per (r) := ((mem r).1 x C.self).per
  have lim (y) (m : y ∈ cellSet δ.1⁻¹ x) (s : Finset n) : Tendsto (fun r => ∏ i ∈ s, X.ι (χ i r (emb X.Φ y))) atTop (𝓝 (∏ i ∈ s, X.ι (etr (u i * y i)))) :=
    tendsto_finset_prod _ fun i _ => tendsto_nhds_of_eventually_eq ((val y m i).1.mono fun _ e => congrArg X.ι e)
  have e (y : n → k) : etr (u ⬝ᵥ y) = ∏ i, etr (u i * y i) := by
    generalize etr (k := k) = ψ
    exact map_prod ψ.toMonoidHom (fun i => .ofAdd (u i * y i)) _
  refine ⟨_, δ', mem, fun d f h r => Finset.prod_induction _ _ (fun _ _ => .mul) (.rg f (one_mem _))
    fun i _ => .rg (δ := .mk0 _ (C.u_ne i)) (fun σ => by simpa [emb_apply] using h (i, σ)) (gr i r).1, fun T => ⟨?_, fun j => tendsto_simple T int (fun r => per_der (per r) _) fun y m => ?_⟩⟩
  · rw [← one_mul (T (cell X _ x u 0 0))]
    exact tendsto_simple T int per fun y m => by simpa [e] using lim y m .univ
  refine ((tendsto_finset_sum .univ fun i _ => (lim y m (Finset.univ.erase i)).mul ((val y m i).2 j)).congr fun r => ?_).trans_eq (congrArg _ ?_)
  · rw [Finset.prod_fn, der, fderiv_finset_prod fun i _ => ((gr i r).1 y (C.mem m)).diff]; simp
  · rw [Fintype.sum_eq_single j.1 fun i e => by simp [e], e, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j.1), if_pos rfl, emb_apply]; ring

end ArtinSoluble.Z.K.Katz
