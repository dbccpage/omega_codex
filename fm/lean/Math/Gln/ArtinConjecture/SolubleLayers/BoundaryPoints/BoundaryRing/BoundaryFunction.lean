import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.FlatBasic
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Layers.Tori
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.BoundarySum

noncomputable section
namespace ArtinSoluble.D.BoundaryPointRing
open Lines Filter Topology
open PadicHodge (Qp)
open P (Chars ev coord)
variable {p : ℕ} [hp : Fact p.Prime] {D : Fields p} {Y : Data D} {L : D.TotallyRealLayer} {C σ ι : Type} [NormedField C] [NormedAlgebra (Qp p) C]
  [Fintype σ] {Z : Zeta Y C} {𝒯 𝒯' : Torus Y L} {η : L.G →* (Qp p)ˣ} {T : Set (Place p)} {F : L.G → ℤ_[p]}

theorem O_mono (B : P.Boundary p C) {s t : Set C} (h : s ⊆ Subring.closure (Set.range B.j ∪ t)) : B.O s ≤ B.O t :=
  Subring.closure_le.2 (Set.union_subset (fun _ h => Subring.subset_closure (.inl h)) (Set.image_subset_iff.2 (h.trans
    ((Subring.closure_le (t := (B.O t).comap (algebraMap C B.F))).2 (Set.union_subset
      (Set.range_subset_iff.2 fun w => Subring.subset_closure (.inl ⟨_, B.witt_map_eq_algebraMap w⟩)) fun c h => Subring.subset_closure (.inr ⟨c, h, rfl⟩))))))

theorem O_mono' (B : P.Boundary p C) {s t : Finset C} (h : s ⊆ t) : B.O s ≤ B.O t :=
  O_mono B fun _ k => Subring.subset_closure (.inr (h k))

theorem exists_subring [CompleteSpace C] [Nonempty ι] (A : ι → Subring C) (le : ∀ i, ∀ a ∈ A i, ‖a‖ ≤ 1) (dir : Directed (· ≤ ·) A) :
    ∃ S : Subring (Chars p σ → C), ∀ φ, φ ∈ S ↔ ∃ (i : ι) (a : MvPowerSeries σ C), (∀ m, a.coeff m ∈ A i) ∧ ev a = φ := by
  have H (i) : ∃ S : Subring (Chars p σ → C), ∀ φ, φ ∈ S ↔ ∃ a : MvPowerSeries σ C, (∀ m, a.coeff m ∈ A i) ∧ ev a = φ := by
    refine ⟨(RingHom.pi (P.Disc.evHom (A i).subtype fun a => le i _ a.2)).range, fun φ =>
      ⟨fun ⟨a, e⟩ => ⟨a.map (A i).subtype, fun m => (a.coeff m).2, by simpa [funext_iff] using e⟩, fun ⟨a, h, e⟩ => ?_⟩⟩
    obtain ⟨a, rfl⟩ : ∃ b : MvPowerSeries σ (A i), b.map (A i).subtype = a := ⟨fun m => ⟨_, h m⟩, rfl⟩
    exact ⟨a, by simpa [funext_iff] using e⟩
  choose S hS using H
  refine ⟨⨆ i, S i, fun φ => (Subring.mem_iSup_of_directed fun i j => (dir i j).imp fun k => And.imp ?_ ?_).trans (exists_congr (hS · φ))⟩ <;>
    exact fun l φ h => (hS _ _).2 (((hS _ _).1 h).imp fun _ h => ⟨fun m => l (h.1 m), h.2⟩)

variable (σ) in
theorem exists_boundarySubring (B : P.Boundary p C) :
    ∃ S : Subring (Chars p σ → B.F), ∀ φ, φ ∈ S ↔ ∃ a : MvPowerSeries σ B.F, B.MemBoundaryRing a ∧ ev a = φ := by
  classical
  have : Nonempty {s : Finset C // ∀ c ∈ s, B.j.IsIntegralElem c} := ⟨∅, by simp⟩
  obtain ⟨S, h⟩ := exists_subring (p := p) (σ := σ) (fun s : {s : Finset C // ∀ c ∈ s, B.j.IsIntegralElem c} => B.O s.1) (fun s _ => B.norm_O s.2)
    fun s t => ⟨⟨s ∪ t, Finset.forall_mem_union.2 ⟨s.2, t.2⟩⟩, O_mono' B Finset.subset_union_left, O_mono' B Finset.subset_union_right⟩
  exact ⟨S, fun φ => (h φ).trans ⟨fun ⟨s, a, h, e⟩ => ⟨a, ⟨s, s.2, h⟩, e⟩, fun ⟨a, ⟨s, hs, h⟩, e⟩ => ⟨⟨s, hs⟩, a, h, e⟩⟩⟩

variable (σ) in
def ringA (B : P.Boundary p C) : Subring (Chars p σ → B.F) := (exists_boundarySubring σ B).choose

theorem ev_mem_boundarySubring {B : P.Boundary p C} {a : MvPowerSeries σ B.F} (h : B.MemBoundaryRing a) : ev a ∈ ringA σ B :=
  ((exists_boundarySubring σ B).choose_spec _).2 ⟨a, h, rfl⟩

theorem boundarySubring_gauss_spec {B : P.Boundary p C} {φ} (h : φ ∈ ringA σ B) {ξ : ℕ → Chars p σ} (hξ : IsSteep ξ) :
    gauss φ ≤ 1 ∧ (∀ χ, ‖φ χ‖ ≤ gauss φ) ∧ Tendsto (fun i => ‖φ (ξ i)‖) atTop (𝓝 (gauss φ)) := by
  obtain ⟨a, ⟨s, hs, ha⟩, rfl⟩ := ((exists_boundarySubring σ B).choose_spec _).1 h
  have : IsNoetherianRing (B.O s) := by
    let _ := B.wit.toAlgebra
    rw [show B.O s = _ from (Algebra.adjoin_eq_ring_closure (R := WittVector p B.T) (algebraMap C B.F '' s)).symm]
    exact isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, s.finite_toSet.image _, rfl⟩)
  obtain ⟨m, h1, h2⟩ := hξ.tendsto_ev (B.O s).subtype (fun a => B.norm_O hs a.2) (a := a) fun k => ⟨⟨_, ha k⟩, rfl⟩
  rw [gauss_ev h1]
  exact ⟨B.norm_O hs (ha m), P.Disc.norm_ev_le h1, h2⟩

theorem padicIntEmbedding_eq (a : ℤ_[p]) : zq a = algebraMap ℚ_[p] (Qp p) (a : ℚ_[p]) := rfl

theorem padicIntEmbedding_injective₂ : Function.Injective (zq (p := p)) := (injective_iff_map_eq_zero _).2 fun a h => by
  rwa [← norm_eq_zero, norm_padicIntEmbedding₅, norm_eq_zero] at h

theorem le_gauss {B : P.Boundary p C} {φ} (h : φ ∈ ringA σ B) (χ) : ‖φ χ‖ ≤ gauss φ :=
  (boundarySubring_gauss_spec h (isSteep_xi B.toRoots (exists_injective_nat σ).choose_spec)).2.1 χ

theorem eq_one_of_pow (odd : p ≠ 2) {u : ℤ_[p]} (h : PadicInt.toZMod u = 1) (n : ℕ) : n ≠ 0 → u ^ n = 1 → u = 1 := by
  refine induction_on_primes (motive := fun n => n ≠ 0 → u ^ n = 1 → u = 1) (by simp) (by simp)
    (fun q a hq ih n0 e => ih (right_ne_zero_of_mul n0) (by_contra fun ne => ?_)) n
  rw [pow_mul', ← sub_eq_zero, ← geom_sum_mul, mul_eq_zero_iff_right (sub_ne_zero.2 ne)] at e
  obtain rfl : p = q := (Nat.prime_dvd_prime_iff_eq hp.out hq).1 ((ZMod.natCast_eq_zero_iff _ _).1 (by
    simpa [h] using congrArg PadicInt.toZMod e))
  obtain ⟨b, hb⟩ : (p : ℤ_[p]) ∣ u ^ a - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; simp [h]
  have : (p : ℤ_[p]) ^ 2 ∣ (p : ℤ_[p]) ^ 1 := by simpa [← hb, e] using odd_sq_dvd_geom_sum₂_sub 1 b (hq.odd_of_ne_two odd)
  have := (pow_dvd_pow_iff PadicInt.irreducible_p.ne_zero PadicInt.irreducible_p.1).1 this
  omega

theorem eps_of_homs (hT : IsLevel L.K T) {a b : L.G} (h : ∀ l ∈ Homs L.K T, l a = l b) : eps p (a⁻¹ * b : L.G) = 1 := by
  obtain ⟨m, hm, e⟩ := TorAux.exists_log L
  have z : m (a⁻¹ * b) = 0 := by rw [hm.1, Homs.inv hm, h m (Homs.mono hT.pPlaces_subset hm), neg_add_cancel]
  generalize a⁻¹ * b = g at z
  obtain ⟨n, n0, k⟩ := ((P.padicLogarithm_eq_zero_iff (x := zq (eps p g).1) (by simp)).1
    (by rw [padicIntEmbedding_eq, P.padicLog_algebraMap (by simp), ← e, z]; simp)).exists_pow_eq_one
  exact Units.ext (eq_one_of_pow D.p_ne_two (D.eps_K g g.2.1) n n0.ne' (padicIntEmbedding_injective₂ (by rw [map_pow, k, map_one])))

variable (T) in
structure Adm (w : L.G → Qp p) : Prop where
  cont : Continuous w
  inv : ∀ a b, (∀ l ∈ Homs L.K T, l a = l b) → w a = w b
  le : ∀ g, ‖w g‖ ≤ 1

variable {w w' : L.G → Qp p}

theorem Adm.mul (h : Adm T w) (k : Adm T w') : Adm T fun g => w g * w' g :=
  ⟨h.cont.mul k.cont, fun a b e => by rw [h.inv a b e, k.inv a b e], fun g => (norm_mul_le_of_le (h.le g) (k.le g)).trans (by simp)⟩

theorem continuous_padicIntEmbedding : Continuous (zq (p := p)) := (continuous_algebraMap ℚ_[p] _).comp continuous_subtype_val

theorem adm_tame (h : L.OnTame T F) : Adm T fun g => zq (F g) :=
  ⟨continuous_padicIntEmbedding.comp' h.1, fun a b e => by rw [h.2 a b fun l h => e l h.1], fun g => by simpa using (F g).norm_le_one⟩

theorem π_eq (le : 𝒯.S ⊆ T) {a b} (e : ∀ l ∈ Homs L.K T, l a = l b) : 𝒯.π a = 𝒯.π b :=
  congrArg Multiplicative.ofAdd (funext fun i => e _ (Homs.mono le (𝒯.coord i).hom))

theorem adm_cyc (hT : IsLevel L.K T) (hη : L.IsCyc η) (φ : (Qp p)ˣ → Qp p) (h : ∀ g, ‖φ (η g)‖ ≤ 1) : Adm T fun g => φ (η g) := by
  have lc : IsLocallyConstant η := IsLocallyConstant.iff_isOpen_fiber_apply.2 fun g => by
    convert hη.isOpen.preimage (continuous_mul_const g⁻¹) using 1
    ext; simp [mul_inv_eq_one]
  exact ⟨(lc.comp φ).continuous, fun a b e => congrArg φ (by simpa [inv_mul_eq_one] using hη.cyc _ (eps_of_homs hT e)), h⟩

theorem twist_apply (ξ g) : ((𝒯.twist ξ * η) g).1 = zq (D.sqrtEps (Subgroup.inclusion L.le g)).1 * (ξ (𝒯.π g)).1 * (η g).1 := rfl

theorem adm_twist (hT : IsLevel L.K T) (le : 𝒯.S ⊆ T) (hη : L.IsCyc η) (ξ) : Adm T fun g => ((𝒯.twist ξ * η) g).1 := by
  simp only [twist_apply]
  refine .mul (.mul ⟨continuous_padicIntEmbedding.comp' (D.sqrtEps_spec.2.2.comp' (f := Subgroup.inclusion L.le) (continuous_inclusion L.le)),
    fun a b e => ?_, by simp⟩ ⟨by fun_prop, fun a b e => by rw [π_eq le e], fun _ => (norm_char _ _).le⟩)
    (adm_cyc hT hη _ fun g => (hη.toIsReal.norm g).le)
  have := D.sqrtEps_eq_one (g := Subgroup.inclusion L.le (a⁻¹ * b)) (eps_of_homs hT e)
  rw [map_mul, map_mul, map_inv, map_inv, inv_mul_eq_one] at this
  rw [this]

variable (Z L) in
theorem null_e : IsNull (Z.e L) := fun n => Nat.cofinite_eq_atTop ▸ Z.e_null L n

variable (Z 𝒯 η T F) in
def mB (x : Y.Pt) (χ : Chars p (Fin 𝒯.k)) : Z.bd.F :=
  ∑' i, x (Z.e L i) • Z.θB L (𝒯.l 𝒯.ell) T i fun g => ((𝒯.twist χ * η) g).1 * zq (F g)

variable (Z 𝒯 T w) in
def meas (i : ℕ) : (Multiplicative (Fin 𝒯.k → ℤ_[p]) → Qp p) →ₗ[Qp p] Z.bd.F :=
  Z.θB L (𝒯.l 𝒯.ell) T i ∘ₗ LinearMap.mulLeft _ w ∘ₗ LinearMap.funLeft _ _ 𝒯.π

theorem meas_apply (i φ) : meas Z 𝒯 T w i φ = Z.θB L (𝒯.l 𝒯.ell) T i fun g => w g * φ (𝒯.π g) := rfl

theorem boundaryMoment_eq_tsum (x χ ξ) : mB Z 𝒯 η T F x (χ * ξ) =
    ∑' i, x (Z.e L i) • meas Z 𝒯 T (fun g => ((𝒯.twist χ * η) g).1 * zq (F g)) i fun g => (ξ g).1 := by
  simp only [meas_apply, mB, twist_apply, ContinuousMonoidHom.mul_apply, Units.val_mul]
  exact tsum_congr fun i => congrArg _ (congrArg _ (funext fun g => by ring))

variable (Z 𝒯 η) in
def fac (x : Y.Pt) (ξ : Chars p (Fin 𝒯.k)) (n : ℕ) : C :=
  Z.const L (𝒯.twist ξ * η) n * algebraMap _ C (((𝒯.twist (𝒯.θ Z.bd.toRoots n * ξ) * η) (Z.b L n)).1 * x (Z.z L n))

theorem norm_fac (hη : L.IsReal η) (x ξ n) : ‖fac Z 𝒯 η x ξ n‖ = ‖(Z.const L (𝒯.twist ξ * η) n).1‖ := by
  have := norm_mul_le_of_le (le_refl ‖x (Z.z L n)‖) (pt_norm_le x (Z.z L n)⁻¹.1)
  rw [← map_mul, Units.mul_inv, map_one, norm_one, mul_one] at this
  rw [fac, norm_mul, norm_algebraMap', norm_mul, norm_twist _ hη, (pt_norm_le x _).antisymm this, mul_one, mul_one]

theorem val_apply (τ y χ w) : Z.val L τ y χ T w = lsum fun i => y (Z.e L i) • Z.θ L τ T i fun g => (χ g).1 * w g := rfl

variable (I : Imports Z) (hT : IsLevel L.K T) (le : 𝒯.S ⊆ T)
include I hT le

theorem isMeasure_meas (h : Adm T w) (i) : IsMeasure (meas Z 𝒯 T w i) := fun φ hφ r hr => by
  rw [meas_apply]
  exact (I.bound L 𝒯 T hT le i (fun g => w g * φ (𝒯.π g)) (h.cont.mul (by fun_prop)) fun a b e => by rw [h.inv a b e, π_eq le e]).1 r
    fun g => (norm_mul_le_of_le (h.le g) (hr _)).trans (one_mul r).le

theorem meas_mem (h : Adm T fun g => zq (F g)) (i m) : meas Z 𝒯 T (fun g => ((𝒯.twist 1 * 1 : L.G →* _) g).1 * zq (F g)) i (mahler m) ∈
    Z.bd.O (Set.range fun a : Y.O => algebraMap (Qp p) C (algebraMap _ _ a)) := by
  have h := ((adm_twist hT le L.isCyc_one 1).mul h).mul (w' := fun g => mahler m (𝒯.π g))
    ⟨(continuous_mahler m).comp' (map_continuous 𝒯.π), fun a b e => by rw [π_eq le e], fun _ => norm_mahler _ _⟩
  rw [meas_apply]
  refine (I.bound L 𝒯 T hT le i _ h.cont h.inv).2
    ⟨fun g => D.sqrtEps (Subgroup.inclusion L.le g) * F g * m.prod fun s k => Ring.choose (𝒯.l s g) k, funext fun g => ?_⟩
  rw [up_apply, map_mul, twist_apply]
  exact congrArg₂ _ (by simp) rfl

variable (hη : L.IsCyc η) (hF : L.OnTame T F) (x : Y.Pt)
include hη hF

theorem exists_series (χ) : ∃ a : MvPowerSeries (Fin 𝒯.k) Z.bd.F, P.Bdd a ∧ (∀ ξ, mB Z 𝒯 η T F x (χ * ξ) = ev a ξ) ∧
    ∀ m, a.coeff m = ∑' i, x (Z.e L i) • meas Z 𝒯 T (fun g => ((𝒯.twist χ * η) g).1 * zq (F g)) i (mahler m) := by
  have h := isMeasure_meas I hT le ((adm_twist hT le hη χ).mul (adm_tame hF))
  simp only [boundaryMoment_eq_tsum, Algebra.smul_def]
  generalize meas Z 𝒯 T _ = μ at h ⊢
  obtain ⟨a, ha⟩ : ∃ a : MvPowerSeries (Fin 𝒯.k) Z.bd.F, ∀ m, HasSum (fun i => algebraMap _ _ (x (Z.e L i)) * (series (μ i)).coeff m) (a.coeff m) :=
    Classical.skolem.1 fun m => (lin_pt Z.bd.F x).summable (null_e L Z) fun i => (h i).norm_coeff m
  have b (i m) := norm_mul_le_of_le (norm_point_le_one (C := Z.bd.F) x (Z.e L i)) ((h i).norm_coeff m)
  refine ⟨a, ⟨1 * 1, fun m => P.Disc.norm_hasSum_le (ha m) (by simp) (b · m)⟩, fun ξ =>
    ((P.Disc.hasSum_ev_of_coeff (a := fun i => algebraMap _ Z.bd.F (x (Z.e L i)) • series (μ i)) (by simp) b ha ξ).congr_fun fun i => ?_).tsum_eq,
    fun m => (ha m).tsum_eq.symm⟩
  rw [P.Disc.ev_smul, (h i).ev_series]

theorem mB_mem_ringA : mB Z 𝒯 η T F x ∈ ringA _ Z.bd := by
  classical
  obtain ⟨a, -, e, ha⟩ := exists_series I hT le hη hF x 1
  simp only [one_mul] at e
  obtain ⟨s, s1, s2⟩ := pt_gen' Z.bd x
  obtain ⟨n, hn⟩ := hη.order
  obtain ⟨V, hV⟩ := (Set.Finite.subset (s := (rootsOfUnity (p ^ n) (Qp p) : Set (Qp p)ˣ))
    (inferInstance : Finite (rootsOfUnity (p ^ n) (Qp p))) (t := .range η) (Set.range_subset_iff.2 hn)).exists_finset
  have int : ∀ c ∈ s ∪ V.image fun v => algebraMap _ C v.1, Z.bd.j.IsIntegralElem c :=
    Finset.forall_mem_union.2 ⟨s1, Finset.forall_mem_image.2 fun v hv => by
      obtain ⟨g, rfl⟩ := (hV v).1 hv
      exact Z.bd.isIntegralElem_of_norm_le (hη.toIsReal.norm g).le⟩
  have sm {t : Set C} {c : Qp p} {z} (hc : algebraMap _ C c ∈ Subring.closure (Set.range Z.bd.j ∪ t)) (hz : z ∈ Z.bd.O t) : c • z ∈ Z.bd.O t := by
    rw [← algebraMap_smul C, Algebra.smul_def]
    exact mul_mem (O_mono _ subset_rfl (Subring.subset_closure (.inr ⟨_, hc, rfl⟩))) hz
  rw [funext e]
  refine ev_mem_boundarySubring ⟨_, int, fun m => ?_⟩
  rw [ha]
  refine tsum_mem (Z.bd.isClosed_O int) fun i => sm (Subring.closure_mono (Set.union_subset_union_right _ (by simp)) (s2 _)) ?_
  have dec : meas Z 𝒯 T (fun g => ((𝒯.twist 1 * η) g).1 * zq (F g)) i (mahler m) =
      ∑ v ∈ V, v.1 • meas Z 𝒯 T (fun g => ((𝒯.twist 1 * 1 : L.G →* _) g).1 * zq ((if η g = v then 1 else 0) * F g)) i (mahler m) := by
    simp only [meas_apply, ← LinearMap.map_smul, ← map_sum]
    exact congrArg _ (funext fun g => by simp [apply_ite zq, (hV _).2 ⟨g, rfl⟩]; ring)
  rw [dec]
  refine sum_mem fun v hv => sm (Subring.subset_closure (.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))))
    (O_mono' _ Finset.subset_union_left (O_mono _ (Set.range_subset_iff.2 fun o => ?_) (meas_mem I hT le ?_ i m)))
  · rw [← x.commutes]; exact s2 _
  · simp only [map_mul]
    exact (adm_cyc hT hη (fun u => zq (if u = v then 1 else 0)) fun _ => (norm_padicIntEmbedding₅ _).trans_le (PadicInt.norm_le_one _)).mul (adm_tame hF)

theorem norm_mB_choose_le_gauss (χ i n) : ‖mB Z 𝒯 η T (fun g => F g * Ring.choose (𝒯.l i g) n) x χ‖ ≤ gauss (mB Z 𝒯 η T F x) := by
  obtain ⟨a, b, e, ha⟩ := exists_series I hT le hη hF x χ
  have k (g) : mahler (.single i n) (𝒯.π g) = zq (Ring.choose (𝒯.l i g) n) := by rw [mahler, Finsupp.prod_single_index (by simp)]; rfl
  have := P.Disc.norm_coeff_le b (fun ξ => e ξ ▸ le_gauss (mB_mem_ringA I hT le hη hF x) _) (.single i n)
  rw [mB]
  simpa only [ha, meas_apply, k, map_mul, mul_assoc] using this

theorem takes_boundaryMoment {τ ξ} (hξ : ξ ∈ 𝒯.X τ) : Z.bd.Takes (P.ofType D.f Z.τ₀ τ) (mB Z 𝒯 η T F x ξ) fun n =>
    fac Z 𝒯 η x ξ n * (Z.sys L τ x (𝒯.twist (𝒯.θ Z.bd.toRoots n * ξ) * η)).m T fun g => up F (Z.b L n * g) := by
  obtain ⟨n₀, h⟩ := I.value L 𝒯 τ ξ hξ η hη
  obtain ⟨⟨c, M, c1, c2⟩, h⟩ := h T hT le
  obtain ⟨s, s1, s2⟩ := pt_gen' Z.bd x
  have t := Z.bd.takes_tsum s1 (y := fun i => algebraMap _ C (x (Z.e L i))) (fun _ => s2 _)
    (Nat.cofinite_eq_atTop ▸ (lin_pt C x).tendsto (null_e L Z)) ⟨c, M, c1, Set.range_subset_iff.2 fun i => c2 ⟨i, F, hF, rfl⟩⟩
  simp only [algebraMap_smul, ← Algebra.smul_def] at t
  refine ⟨t.1, eventually_inf_principal.2 ((t.2.and (eventually_ge_atTop n₀)).mono fun n k ty =>
    k.1.trans ((h n k.2 ty F hF x.toLinearMap (by simpa using (lin_pt C x).cont) _ rfl).trans ?_))⟩
  simp only [Zeta.sys, val_apply, AlgHom.toLinearMap_apply, map_mul x, mul_smul, up_apply]
  rw [← Pi.smul_def, LinearMap.map_smul_of_tower, smul_smul, Algebra.smul_def, ← mul_assoc, fac]

end ArtinSoluble.D.BoundaryPointRing
