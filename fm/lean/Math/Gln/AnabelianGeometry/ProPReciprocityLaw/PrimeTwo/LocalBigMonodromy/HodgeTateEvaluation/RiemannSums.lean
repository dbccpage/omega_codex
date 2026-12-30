import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.HodgeTateEvaluation.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LaplaceTransform

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Rows
open Filter Topology PowerSeries Laplace Descent
open scoped PowerSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime] {ε δ : ℝ}

theorem exists_equivariant (D : GaussPointField p) (hδ : 0 < δ) : ∃ ε > 0, ∃ φ : D.K → D.K, (∀ x, ‖x - φ x‖ ≤ δ) ∧
    ∀ g ∈ D.res.ker, ∀ x y, ‖g • x - y‖ ≤ ε → g • φ x = φ y := by
  obtain ⟨C, hC, ax⟩ := D.ax
  obtain ⟨ε, hε, le, le'⟩ : ∃ ε > 0, ε ≤ δ ∧ C * ε ≤ δ :=
    ⟨min δ (δ / C), by positivity, min_le_left .., (le_div_iff₀' hC).1 (min_le_right ..)⟩
  let Moves (g : D.G) (x y : D.K) := g ∈ D.res.ker ∧ ‖g • x - y‖ ≤ ε
  have one (x) : Moves 1 x x := ⟨one_mem _, by simpa using hε.le⟩
  have inv {g x y} (h : Moves g x y) : Moves g⁻¹ y x :=
    ⟨inv_mem h.1, by rw [← D.norm_smul g, smul_sub, smul_inv_smul, norm_sub_rev]; exact h.2⟩
  have mul {g k x y z} (h : Moves g y z) (h' : Moves k x y) : Moves (g * k) x z :=
    ⟨mul_mem h.1 h'.1, norm_sub_le_trans (by rw [mul_smul, ← smul_sub, D.norm_smul]; exact h'.2) h.2⟩
  let s : Setoid D.K := ⟨fun x y => ∃ g, Moves g x y, fun x => ⟨1, one x⟩, fun ⟨_, h⟩ => ⟨_, inv h⟩,
    fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, mul h' h⟩⟩
  choose b fixed near using fun x : D.K => ax
    { carrier := {g | Moves g x x}, one_mem' := one x, mul_mem' := mul, inv_mem' := inv }
    (fun _ h => h.1) x ε hε fun _ h => h.2
  choose k hk using fun x => show ∃ g, Moves g (Quotient.mk s x).out x from Quotient.mk_out (s := s) x
  refine ⟨ε, hε, fun x => k x • b (Quotient.mk s x).out, fun x => ?_, fun g hg x y h => ?_⟩
  · refine norm_sub_le_trans ((norm_sub_rev ..).trans_le ((hk x).2.trans le)) ?_
    rw [← smul_sub, D.norm_smul]
    exact (near _).trans le'
  · have eq : Quotient.mk s x = .mk s y := Quotient.sound ⟨g, hg, h⟩
    have := mul (inv (hk y)) (mul ⟨hg, h⟩ (hk x))
    rw [eq] at this
    simpa only [eq, mul_smul, inv_smul_eq_iff] using fixed _ _ this

variable {P : Type} [Group P] [TopologicalSpace P] {Y : Curve p (PadicAlgCl p) P} {r : ℕ} (L : Leaf Y r) (i : Fin r)

structure IsDomain (ψ : Character p P) (a : L.K) (U : OpenSubgroup L.G) : Prop where
  apply_κ : ∀ g ∈ L.level U, ψ (L.κ i g) = 1
  κ_mul : ∀ g ∈ L.level U, ∀ h ∈ L.level U, L.κ i (g * h) = L.κ i g * L.κ i h
  smul_eq : ∀ g ∈ L.level U, g • a = a + L.ω (L.κ i g)

structure IsEquivariant (U : OpenSubgroup L.G) (φ : P → L.K) : Prop where
  smooth : ∃ ε > 0, IsSmooth L.ω ε φ
  apply_mul : ∀ g ∈ L.level U, ∀ y, φ (L.κ i g * y) = g • φ y

def integralAlong (c : P → L.K⟦X⟧) (φ : P → L.K) (g : L.G) : L.K := integral L.ω φ (c (L.κ i g))

def HasImagesIn (c : P → L.K⟦X⟧) (S : Ideal L.K) : Prop :=
  ∀ θ, L.Contains θ → ∃ w ∈ S, L.HasImage (fun g => L.value θ (c (L.κ i g))) w

theorem ω_mem_algebraic (y : P) : L.ω y ∈ L.algebraic :=
  L.mem_algebraic.2 (L.eventually_res_eq_one.mono fun _ hg => smul_ω L hg y)

theorem eventually_norm_ω_le (hε : 0 < ε) : ∀ᶠ y in 𝓝 1, ‖L.ω y‖ ≤ ε :=
  ((continuous_ω L).norm.tendsto' 1 0 (by rw [apply_one_eq_zero (ω_mul L), norm_zero])).eventually_le_const hε

variable {L i} {ψ θ : Character p P} {a : L.K} {U : OpenSubgroup L.G} {φ : P → L.K} {c : P → L.K⟦X⟧} {S : Ideal L.K}

theorem eventually_isSmooth (h : L.Contains θ) : ∀ᶠ ε in 𝓝[>] 0, IsSmooth L.ω ε fun y => L.const (θ y) := by
  obtain ⟨δ, hδ, h⟩ := h
  filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε x y le
  have := h (x / y) (by rw [apply_div (ω_mul L)]; exact le.trans hε.2)
  rw [map_div, div_eq_one] at this
  simp only [this]

theorem IsPrimitive.exists_isDomain (ha : IsPrimitive L i a) (hψ : IsOpen (ψ.ker : Set P)) : ∃ U, IsDomain L i ψ a U := by
  obtain ⟨V, mul⟩ := L.cocycle
  obtain ⟨U, h⟩ := L.eventually_geometric.1 <|
    ((eventually_apply_κ L i hψ).filter_mono L.geometric_le_nhds).and ((L.eventually_mem_level V).and ha)
  refine ⟨U, fun g hg => (h g hg).1, fun g hg k hk => ?_, fun g hg => (h g hg).2.2⟩
  rw [(mul i).2 g (h g hg).2.1.1 k (h k hk).2.1.1, show L.res g = 1 from hg.2, localAut_one, MulAut.one_apply]

theorem IsDomain.exists_isEquivariant (hU : IsDomain L i ψ a U) (hδ : 0 < δ) :
    ∃ φ, IsEquivariant L i U φ ∧ ∀ y, ‖a + L.ω y - φ y‖ ≤ δ := by
  obtain ⟨ε, hε, φ, near, h⟩ := exists_equivariant L.toGaussPointField hδ
  refine ⟨fun y => φ (a + L.ω y), ⟨⟨ε, hε, fun x y le => ?_⟩, fun g hg y => (h g hg.2 _ _ ?_).symm⟩, fun y => near _⟩
  · simpa using h 1 (one_mem _) (a + L.ω x) (a + L.ω y) (by simpa using le)
  · simp [hU.smul_eq g hg, smul_ω L hg.2, ω_mul, add_assoc, hε.le]

theorem IsEquivariant.pow (h : IsEquivariant L i U φ) (n : ℕ) : IsEquivariant L i U (φ · ^ n) :=
  ⟨h.smooth.imp fun _ h => ⟨h.1, fun x y le => congrArg (· ^ n) (h.2 x y le)⟩,
    fun g hg y => by rw [h.apply_mul g hg, smul_pow']⟩

theorem IsEquivariant.mem_algebraic (h : IsEquivariant L i U φ) (y : P) : φ y ∈ L.algebraic := by
  obtain ⟨ε, hε, smooth⟩ := h.smooth
  rw [L.mem_algebraic]
  filter_upwards [((tendsto_κ L i).mono_left L.geometric_le_nhds).eventually (eventually_norm_ω_le L hε),
    L.eventually_mem_level U] with g le hg
  exact (h.apply_mul g hg y).symm.trans (smooth _ _ (by rwa [ω_mul, add_sub_cancel_right]))

variable (facts : L.IwasawaImageIsCompactMeasureRing₂ ψ) (hc : L.IsRationalCocycle ψ c)
include facts hc

theorem integralAlong_mul (hU : IsDomain L i ψ a U) (hφ : IsEquivariant L i U φ) :
    ∀ g ∈ L.level U, ∀ h ∈ L.level U,
      integralAlong L i c φ (g * h) = integralAlong L i c φ g + g • integralAlong L i c φ h := by
  intro g hg h hh
  obtain ⟨ε, hε, smooth⟩ := hφ.smooth
  obtain ⟨F, hF⟩ := facts.hasBound (hc.mem (L.κ i h)) hε
  have moved : L.character ψ (L.κ i g) * c (L.κ i h) =
      ∑ y ∈ F.support, expSeries (L.ω (L.κ i g * y)) * PowerSeries.map (MulSemiringAction.toRingHom _ _ g) (F y) := by
    rw [← map_eq_self L hg.2 (hc.mem _), ← hF.sum_eq, character_eq L (hU.apply_κ g hg)]
    simp [Finsupp.sum, Finset.mul_sum, map_expSeries_eq_expSeries_apply, smul_ω L hg.2, ω_mul, expSeries_add_eq_mul, mul_assoc]
  unfold integralAlong
  rw [hU.κ_mul g hg h hh, hc.map_mul, (facts.hasBound (hc.mem _) hε).integral_add
    (facts.hasBound (mul_mem (character_mem L _) (hc.mem _)) hε) hε smooth, moved, hF.integral_eq hε smooth,
    integral_sum_expSeries_mul (B := 1) hε smooth _ fun y _ n => by simpa [moment, L.norm_smul] using hF.norm_le y n]
  simp only [Finsupp.sum, Finset.smul_sum, smul_mul', hφ.apply_mul g hg]
  rfl

theorem hasImage_sum {ι : Type} (s : Finset ι) {k w : ι → L.K} {f : ι → P → L.K} (hε : 0 < ε)
    (hk : ∀ j, k j ∈ L.algebraic) (smooth : ∀ j, IsSmooth L.ω ε (f j))
    (h : ∀ j, L.HasImage (integralAlong L i c (f j)) (w j)) (eq : ∀ y, ∑ j ∈ s, k j * f j y = φ y) :
    L.HasImage (integralAlong L i c φ) (∑ j ∈ s, k j * w j) := by
  obtain rfl : _ = φ := funext eq
  exact .congr (.sum fun j _ => (h j).mul_left (hk j)) <| .of_forall fun g =>
    ((facts.hasBound (hc.mem _) hε).integral_sum_left hε s k fun j _ => smooth j).symm

theorem HasImagesIn.exists_hasImage (hS : HasImagesIn L i c S) (hε : 0 < ε) (smooth : IsSmooth L.ω ε φ)
    (alg : ∀ y, φ y ∈ L.algebraic) : ∃ w ∈ S, L.HasImage (integralAlong L i c φ) w := by
  obtain ⟨T, hT, k, eq⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 (facts.mem_span hε smooth)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one L.algebraic (one_ne_zero (α := L.K))
  have linear (x) {y} (hy : y ∈ L.algebraic) : (l (x * y) : L.K) = l x * y := by
    rw [mul_comm, mul_comm _ y]
    exact congrArg Subtype.val (l.map_smul ⟨y, hy⟩ x)
  choose w mem image using fun θ : T => hS θ (hT θ.2)
  obtain ⟨δ, hδ, h⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun θ : T => eventually_isSmooth (hT θ.2))).exists
  refine ⟨_, sum_mem fun θ _ => S.mul_mem_left _ (mem θ),
    hasImage_sum facts hc .univ hδ (fun θ => (l (k θ)).2) h image fun y => ?_⟩
  have := congrArg (fun x => (l x : L.K)) ((congrFun eq y).trans (one_mul _).symm)
  rw [linear 1 (alg y), hl] at this
  simpa [linear _ (L.const_mem_algebraic _)] using this

theorem HasImagesIn.exists_hasImageOn (hS : HasImagesIn L i c S) (hU : IsDomain L i ψ a U) (hφ : IsEquivariant L i U φ) :
    ∃ w ∈ S, L.HasImageOn U (integralAlong L i c φ) w := by
  obtain ⟨ε, hε, smooth⟩ := hφ.smooth
  obtain ⟨w, hw, h⟩ := hS.exists_hasImage facts hc hε smooth hφ.mem_algebraic
  exact ⟨w, hw, h.hasImageOn (integralAlong_mul facts hc hU hφ)⟩

theorem hasImagesIn_top [IsTopologicalGroup P] (hψ : IsOpen (ψ.ker : Set P)) : HasImagesIn L i c ⊤ := by
  intro θ hθ
  obtain ⟨v, cont, hv⟩ := facts.exists_value hθ
  have isOpen : IsOpen ((ψ * θ).ker : Set P) := Subgroup.isOpen_of_mem_nhds (g := 1) _ <| by
    obtain ⟨ε, hε, h⟩ := hθ
    filter_upwards [hψ.mem_nhds ψ.ker.one_mem, eventually_norm_ω_le L hε] with y (one : ψ y = 1) le
    simp [one, h y le]
  obtain ⟨w, h, -⟩ := L.exists_image i ⟨⟨_, isOpen⟩, (ψ * θ).normal_ker⟩ (fun y => algebraMap _ ℂ_[p] (v ⟨c y, hc.mem y⟩))
    ⟨((continuous_algebraMap _ _).comp (cont.comp (hc.continuous.subtype_mk _))).continuousOn,
      fun x (hx : (ψ * θ) x = 1) y _ => by
        have one : v ⟨_, character_mem L x⟩ = 1 := L.const.injective (by rw [hv, facts.value_character x hθ, hx]; rfl)
        rw [← map_add, ← one_mul (v ⟨c y, _⟩), ← one, ← map_mul, ← map_add]
        exact congrArg _ (congrArg v (Subtype.ext (hc.map_mul x y)))⟩
  exact ⟨w, trivial, h.congr (.of_forall fun g => hv _)⟩

variable (i U a) in
theorem eventually_near_moment [CompactSpace P] (n : ℕ) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ φ, IsEquivariant L i U φ → (∀ y, ‖a + L.ω y - φ y‖ ≤ δ) →
      ∀ g, ‖integralAlong L i c (φ · ^ n) g - moment n (expSeries a * c (L.κ i g))‖ ≤ ε := by
  obtain ⟨η, hη, h⟩ := Metric.mem_uniformity_dist.1 <|
    (isCompact_range ((continuous_ω L).const_add a)).uniformContinuousAt_of_continuousAt (· ^ n)
      (fun x _ => continuousAt_pow x n) (Metric.dist_mem_uniformity hε)
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ φ hφ near g
  obtain ⟨ε', hε', smooth⟩ := (hφ.pow n).smooth
  rw [norm_sub_rev, ← one_mul ε]
  refine norm_moment_sub_integral_le (continuous_ω L) (fun _ => facts.hasBound (hc.mem _)) hε' smooth hε fun y => ?_
  rw [← dist_eq_norm]
  exact le_of_lt (h ((dist_eq_norm ..).trans_lt ((near y).trans_lt hδ.2)) ⟨y, rfl⟩)

end MainClauses.AnabelianReciprocity.ProP.Two.Rows
