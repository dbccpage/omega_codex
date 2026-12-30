import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.HolomorphicFunctions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.PrincipalUnitPowers
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.ZpModules
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscCharacters
open Filter Topology
noncomputable section
namespace ArtinSoluble.L
open ArtinSoluble.L.Pow
variable {p : ℕ} [hp : Fact p.Prime] {ι G H C C' : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H]
  [TopologicalSpace H] [NormedField C] [NormedField C'] {r s ε : ℝ}
namespace Chars
variable {D D' : Set G} {χ ψ : Chars G C} {U : Set (Chars G C)}

theorem ext_val (h : ∀ g, (χ g : C) = ψ g) : χ = ψ := ContinuousMonoidHom.ext fun g => Units.ext (h g)
theorem continuous_val (χ : Chars G C) : Continuous fun g => (χ g : C) := Units.continuous_val.comp χ.continuous
def ofHom (f : G →* C) (h : Continuous f) : Chars G C := ⟨f.toHomUnits, Units.isEmbedding_val₀.continuous_iff.2 h⟩
@[simp] theorem ofHom_apply (f : G →* C) (h) (g : G) : (ofHom f h g : C) = f g := rfl
theorem norm_eq_one [CompactSpace G] (χ : Chars G C) (g : G) : ‖(χ g : C)‖ = 1 := by
  obtain ⟨M, hM⟩ := (isCompact_range (continuous_val χ).norm).bddAbove
  have le : ∀ g, ‖(χ g : C)‖ ≤ 1 := fun g => not_lt.1 fun h =>
    let ⟨n, hn⟩ := pow_unbounded_of_one_lt M h; hn.not_ge (hM ⟨g ^ n, by simp⟩)
  exact (le g).antisymm ((inv_le_one₀ (by simp)).1 (by simpa using le g⁻¹))

theorem mem_ball_univ : χ ∈ ball C .univ r ↔ ∀ g, ‖(χ g : C) - 1‖ ≤ r := by simp [ball]
theorem ball_mono (h : r ≤ s) : ball C D r ⊆ ball C D s := fun _ k d hd => (k d hd).trans h
theorem ball_anti (h : D ⊆ D') : ball C D' r ⊆ ball C D r := fun _ k d hd => k d (h hd)
theorem mem_ball_of_eq_one (h0 : 0 ≤ r) (h : ∀ d ∈ D, χ d = 1) : χ ∈ ball C D r := fun d hd => by simpa [h d hd]
theorem one_mem_ball (h0 : 0 ≤ r) : 1 ∈ ball C D r := mem_ball_of_eq_one h0 fun _ _ => rfl
theorem comp_mem_ball {D' : Set H} {φ : H →ₜ* G} (hφ : ∀ d ∈ D', φ d ∈ D) (h : χ ∈ ball C D r) : χ.comp φ ∈ ball C D' r :=
  fun d hd => h _ (hφ d hd)

theorem exists_descend [CompactSpace G] [T2Space H] {φ : G →ₜ* H} (hφ : Function.Surjective φ) (χ : Chars G C)
    (h : ∀ g, φ g = 1 → χ g = 1) : ∃ ψ : Chars H C, ψ.comp φ = χ := by
  let f := φ.toMonoidHom.liftOfSurjective hφ ⟨χ.toMonoidHom, h⟩
  have e (g) : f (φ g) = χ g := φ.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ g
  exact ⟨⟨f, ((map_continuous φ).isClosedMap.isQuotientMap φ.continuous hφ).continuous_iff.2
    (χ.continuous.congr fun g => (e g).symm)⟩, ContinuousMonoidHom.ext e⟩
theorem exists_extend_of_isOpenMap [IsAlgClosed C] [IsTopologicalGroup H] {φ : G →ₜ* H} (hφ : IsOpenMap φ) (χ : Chars G C)
    (h : ∀ g, φ g = 1 → χ g = 1) : ∃ ψ : Chars H C, ψ.comp φ = χ := by
  let _ : DivisibleBy (Additive Cˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn a => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a.toMul.1 (Nat.pos_of_ne_zero hn)
    obtain ⟨z, rfl⟩ : IsUnit z := (isUnit_pow_iff hn).1 (hz ▸ Units.isUnit _)
    exact ⟨.ofMul z, (Units.ext hz : z ^ n = a.toMul)⟩
  let _ := AddGroup.divisibleByIntOfDivisibleByNat (Additive Cˣ)
  obtain ⟨f, e⟩ : ∃ f : H →* Cˣ, ∀ g, f (φ g) = χ g := by
    obtain ⟨f, e⟩ := (Module.Baer.of_divisible (Additive Cˣ)).extension_property_addMonoidHom
      (QuotientGroup.kerLift φ.toMonoidHom).toAdditive (QuotientGroup.kerLift_injective φ.toMonoidHom)
      (QuotientGroup.lift φ.toMonoidHom.ker χ.toMonoidHom h).toAdditive
    exact ⟨MonoidHom.toAdditive.symm f, fun g => DFunLike.congr_fun e (.ofMul (QuotientGroup.mk g))⟩
  refine ⟨⟨f, continuous_of_continuousAt_one f ?_⟩, ContinuousMonoidHom.ext e⟩
  rw [← map_one φ]
  exact Tendsto.mono_left (by simpa only [tendsto_map'_iff, Function.comp_def, e] using (map_continuous χ).tendsto 1) (hφ.nhds_le 1)
variable (C) in
theorem exists_extend_pow [IsAlgClosed C] [IsFiniteZpModule p G] [IsFiniteZpModule p H] (φ : G →ₜ* H) : ∃ k : ℕ, ∀ χ : Chars G C,
    (∀ g, φ g = 1 → χ g = 1) → ∃ ψ : Chars H C, ψ.comp φ = χ ∧ ∀ h, ∃ g, ψ h ^ p ^ k = χ g := by
  let N := φ.toMonoidHom.range
  have : IsClosed (N : Set H) := (isCompact_range φ.continuous).isClosed
  let π : H →ₜ* H ⧸ N := ⟨QuotientGroup.mk' N, continuous_quot_mk⟩
  have hπ (h) : π h = 1 ↔ ∃ g, φ g = h := QuotientGroup.eq_one_iff h
  obtain ⟨n, q, s, hs, hq⟩ := IsFiniteZpModule.exists_torus (p := p) (H ⧸ N)
  obtain ⟨s, rfl⟩ : ∃ t, π.comp t = s := (IsFiniteZpModule.exists_lift (p := p) fun i => (s (.ofAdd (Pi.single i 1))).out).imp
    fun t ht => IsFiniteZpModule.pi_ext fun i => (congrArg π (ht i)).trans (Quotient.out_eq _)
  replace hs : ∀ x, q (π (s x)) = x := hs
  obtain ⟨k, hk⟩ := IsFiniteZpModule.exists_pow_mem (p := p) (G := CommGroup.torsion (H ⧸ N)) ⟨⊥, isOpen_discrete _⟩
  let Φ := φ.coprod s
  have hΦ (x) : Φ x = φ x.1 * s x.2 := rfl
  have key (h : H) : ∃ x, Φ x = h ^ p ^ k := by
    obtain ⟨g, hg⟩ := (hπ ((h / s (q (π h))) ^ p ^ k)).1
      ((map_pow ..).trans (congrArg Subtype.val (Subgroup.mem_bot.1 (hk ⟨π (h / s (q (π h))), (hq _).2 (by simp [hs])⟩))))
    exact ⟨(g, q (π h) ^ p ^ k), by simp [hΦ, hg, div_pow]⟩
  have ho : IsOpen (Φ.toMonoidHom.range : Set H) :=
    Subgroup.isOpen_mono (by rintro _ ⟨h, rfl⟩; exact key h) (IsFiniteZpModule.isOpen_range_pow (p := p) H k)
  have ho : IsOpenMap Φ := ho.isOpenMap_subtype_val.comp (IsFiniteZpModule.isOpenMap (p := p)
    ⟨Φ.toMonoidHom.rangeRestrict, Φ.continuous.subtype_mk _⟩ Φ.toMonoidHom.rangeRestrict_surjective)
  refine ⟨k, fun χ h => ?_⟩
  obtain ⟨ψ, e⟩ := exists_extend_of_isOpenMap ho (χ.comp (.fst _ _)) fun x hx => h x.1 <| by
    have : x.2 = 1 := by simpa [hΦ, (hπ _).2 ⟨x.1, rfl⟩, hs] using congrArg (fun h => q (π h)) hx
    simpa [hΦ, this] using hx
  replace e (x) : ψ (Φ x) = χ x.1 := DFunLike.congr_fun e x
  exact ⟨ψ, ContinuousMonoidHom.ext fun g => by simpa [hΦ] using e (g, 1),
    fun h => (key h).elim fun x hx => ⟨x.1, by rw [← e, hx, map_pow]⟩⟩
theorem exists_extend [IsAlgClosed C] [IsFiniteZpModule p G] [IsFiniteZpModule p H] (φ : G →ₜ* H) (χ : Chars G C)
    (h : ∀ g, φ g = 1 → χ g = 1) : ∃ ψ : Chars H C, ψ.comp φ = χ ∧ (IsOfFinOrder χ → IsOfFinOrder ψ) := by
  obtain ⟨k, hk⟩ := exists_extend_pow (p := p) C φ
  obtain ⟨ψ, e, hψ⟩ := hk χ h
  simp only [isOfFinOrder_iff_pow_eq_one]
  refine ⟨ψ, e, fun ⟨n, hn, e⟩ => ⟨p ^ k * n, mul_pos (pow_pos hp.out.pos k) hn, ContinuousMonoidHom.ext fun x => ?_⟩⟩
  obtain ⟨g, hg⟩ := hψ x
  rw [pow_apply, pow_mul, hg, ← pow_apply, e]; rfl
theorem exists_extend_of_injective [IsAlgClosed C] [IsFiniteZpModule p G] [IsFiniteZpModule p H] {φ : G →ₜ* H}
    (hφ : Function.Injective φ) (χ : Chars G C) : ∃ ψ : Chars H C, ψ.comp φ = χ ∧ (IsOfFinOrder χ → IsOfFinOrder ψ) :=
  exists_extend φ χ fun g h => by rw [(map_eq_one_iff φ hφ).1 h, map_one]
theorem exists_level (h : IsOfFinOrder χ) : ∃ V : OpenSubgroup G, ∀ g ∈ V, χ g = 1 := by
  obtain ⟨n, hn, e⟩ := h.exists_pow_eq_one
  have : NeZero n := ⟨hn.ne'⟩
  have c : Continuous fun g => (⟨χ g, by rw [mem_rootsOfUnity, ← pow_apply, e]; rfl⟩ : rootsOfUnity n C) := χ.continuous.subtype_mk _
  exact ⟨⟨χ.toMonoidHom.ker, (isOpen_discrete {x : rootsOfUnity n C | x.1 = 1}).preimage c⟩, fun _ h => h⟩
theorem isOfFinOrder_of_eventually [IsTopologicalGroup G] [CompactSpace G] (h : ∀ᶠ g in 𝓝 1, χ g = 1) : IsOfFinOrder χ := by
  have := Subgroup.quotient_finite_of_isOpen _ (χ.toMonoidHom.ker.isOpen_of_mem_nhds h)
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨χ.toMonoidHom.ker.index, Nat.card_pos, ContinuousMonoidHom.ext fun g => by
    rw [pow_apply, ← map_pow]; exact χ.toMonoidHom.ker.pow_index_mem g⟩
theorem isOfFinOrder_iff [IsFiniteZpModule p G] : IsOfFinOrder χ ↔ ∃ k : ℕ, χ ^ p ^ k = 1 := by
  refine ⟨fun h => ?_, fun ⟨k, h⟩ => isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos hp.out.pos k, h⟩⟩
  obtain ⟨V, hV⟩ := exists_level h
  exact (IsFiniteZpModule.exists_pow_mem (p := p) V).imp fun k hk => ContinuousMonoidHom.ext fun g => by simpa using hV _ (hk g)
theorem exists_separate [IsAlgClosed C] [IsFiniteZpModule p G] [NormedAlgebra ℚ_[p] C] {N : Subgroup G} (hN : IsClosed (N : Set G))
    {g : G} (hg : g ∉ N) : ∃ χ : Chars G C, IsOfFinOrder χ ∧ (∀ n ∈ N, χ n = 1) ∧ χ g ≠ 1 := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  obtain ⟨V, hV⟩ := not_forall.1 (mt (IsFiniteZpModule.eq_one (p := p) (G := G ⧸ N)) (mt (QuotientGroup.eq_one_iff g).1 hg))
  obtain ⟨f, hf⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity ((G ⧸ N) ⧸ V.toSubgroup) C
    (mt (QuotientGroup.eq_one_iff _).1 hV)
  let F := (f.comp (QuotientGroup.mk' V.toSubgroup)).comp (QuotientGroup.mk' N)
  have e : ∀ᶠ g in 𝓝 1, F g = 1 := eventually_of_mem (V.comap (QuotientGroup.mk' N) continuous_quot_mk).mem_nhds_one
    fun g h => (congrArg f ((QuotientGroup.eq_one_iff _).2 h)).trans f.map_one
  refine ⟨⟨F, continuous_of_continuousAt_one F (EventuallyEq.continuousAt e)⟩, isOfFinOrder_of_eventually e, fun n hn => ?_, hf⟩
  change f (QuotientGroup.mk (QuotientGroup.mk n)) = 1
  simp [(QuotientGroup.eq_one_iff n).2 hn]
variable (C) in
theorem exists_ne_one [IsAlgClosed C] [IsFiniteZpModule p G] [NormedAlgebra ℚ_[p] C] {g : G} (hg : g ≠ 1) :
    ∃ χ : Chars G C, IsOfFinOrder χ ∧ χ g ≠ 1 :=
  (exists_separate (N := ⊥) isClosed_singleton hg).imp fun _ h => ⟨h.1, h.2.2⟩

section Map
variable (f : C →+* C') (hf : ∀ x, ‖f x‖ = ‖x‖)
def map : Chars G C →* Chars G C' :=
  .mk' (fun χ => ofHom (f.toMonoidHom.comp ((Units.coeHom C).comp χ.toMonoidHom))
    ((AddMonoidHomClass.isometry_of_norm f hf).continuous.comp (continuous_val χ))) fun _ _ => ext_val fun _ => map_mul f _ _
@[simp] theorem map_apply (χ : Chars G C) (g : G) : (map f hf χ g : C') = f (χ g) := rfl
theorem map_comp (χ : Chars G C) (φ : H →ₜ* G) : map f hf (χ.comp φ) = (map f hf χ).comp φ := ext_val fun _ => rfl
theorem map_injective : Function.Injective (map (G := G) f hf) := fun χ ψ h => ext_val fun g =>
  f.injective (by rw [← map_apply f hf, h]; rfl)
theorem norm_map_sub_one (χ : Chars G C) (g : G) : ‖(map f hf χ g : C') - 1‖ = ‖(χ g : C) - 1‖ := by simp [← hf]
@[simp] theorem map_mem_ball : map f hf χ ∈ ball C' D r ↔ χ ∈ ball C D r :=
  forall₂_congr fun _ _ => by rw [norm_map_sub_one]
theorem Affinoid.map (h : Affinoid U) : Affinoid (Chars.map f hf '' U) :=
  ⟨by simpa [hf] using h.bdd, by simpa only [Set.forall_mem_image, norm_map_sub_one] using h.equi⟩
theorem exists_map_eq {χ : Chars G C'} (h : ∀ g, ∃ x, f x = χ g) : ∃ ψ, map f hf ψ = χ := by
  choose x hx using h
  exact ⟨ofHom ⟨⟨x, f.injective (by simp [hx])⟩, fun _ _ => f.injective (by simp [hx])⟩
    ((AddMonoidHomClass.isometry_of_norm f hf).comp_continuous_iff.1 ((continuous_val χ).congr fun g => (hx g).symm)), ext_val hx⟩
theorem exists_map_eq_of_finOrder [IsAlgClosed C] {χ : Chars G C'} (h : IsOfFinOrder χ) : ∃ ψ, IsOfFinOrder ψ ∧ map f hf ψ = χ := by
  obtain ⟨ψ, rfl⟩ := exists_map_eq f hf (χ := χ) fun g => by
    let _ := f.toAlgebra
    obtain ⟨n, hn, e⟩ := (((Units.coeHom C').comp (evalAt g)).isOfFinOrder h).exists_pow_eq_one
    have : IsIntegral C (χ g : C') := .of_pow hn (by convert isIntegral_one; exact e)
    exact minpoly.mem_range_of_degree_eq_one C _ (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible this))
  exact ⟨ψ, (map_injective f hf).isOfFinOrder_iff.1 h, rfl⟩
end Map

variable [IsUltrametricDist C]
theorem mul_mem_ball (hr : r < 1) (h : χ ∈ ball C D r) (k : ψ ∈ ball C D r) : χ * ψ ∈ ball C D r :=
  fun d hd => mul_sub_one_le hr.le (h d hd) (k d hd)
theorem zpow_mem_ball (hr : r < 1) (h : χ ∈ ball C D r) (n : ℤ) : χ ^ n ∈ ball C D r := fun d hd => by
  rw [zpow_apply]; exact (nearOne C ((norm_nonneg _).trans (h d hd)) hr).zpow_mem (h d hd) n
theorem pow_mem_ball (hr : r < 1) (h : χ ∈ ball C D r) (n : ℕ) : χ ^ n ∈ ball C D r := by simpa using zpow_mem_ball hr h n
theorem inv_mem_ball (hr : r < 1) (h : χ ∈ ball C D r) : χ⁻¹ ∈ ball C D r := by simpa using zpow_mem_ball hr h (-1)
theorem div_mem_ball (hr : r < 1) (h : χ ∈ ball C D r) (k : ψ ∈ ball C D r) : χ / ψ ∈ ball C D r := by
  rw [div_eq_mul_inv]; exact mul_mem_ball hr h (inv_mem_ball hr k)
variable (C D) in
def ballGroup (h0 : 0 ≤ r) (h1 : r < 1) : Subgroup (Chars G C) :=
  ⟨⟨⟨ball C D r, mul_mem_ball h1⟩, one_mem_ball h0⟩, inv_mem_ball h1⟩
theorem ball_closure (h0 : 0 ≤ r) (h1 : r < 1) : ball C (closure (Subgroup.closure D : Set G)) r = ball C D r :=
  (ball_anti (Subgroup.subset_closure.trans subset_closure)).antisymm fun χ h =>
    closure_minimal ((Subgroup.closure_le ((nearOne C h0 h1).comap χ.toMonoidHom)).2 h) ((isClosed_nearOne h0 h1).preimage χ.continuous)
theorem ball_of_dense (h0 : 0 ≤ r) (h1 : r < 1) (h : Dense (Subgroup.closure D : Set G)) : ball C D r = ball C .univ r := by
  rw [← ball_closure h0 h1, h.closure_eq]
theorem mem_ball_of_basis [Finite ι] [DecidableEq ι] {χ : Chars (Multiplicative (ι → ℤ_[p])) C} (h0 : 0 ≤ r) (h1 : r < 1)
    (h : ∀ i, ‖(χ (.ofAdd (Pi.single i 1)) : C) - 1‖ ≤ r) : χ ∈ ball C .univ r := fun g _ =>
  IsFiniteZpModule.apply_mem χ _ (isClosed_nearOne h0 h1) h g
variable (p C D) in
theorem eventually_pow_mem_ball [NormedAlgebra ℚ_[p] C] (hr : r < 1) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ χ ∈ ball C D r, χ ^ p ^ k ∈ ball C D ε :=
  (eventually_pow p C hr hε).mono fun k h χ hχ d hd => by simpa using h _ (hχ d hd)

section
variable [IsFiniteZpModule p G] [NormedAlgebra ℚ_[p] C]
include p
theorem Affinoid.subset_ball (h : Affinoid U) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ U ⊆ ball C .univ r := by
  obtain ⟨V, hV⟩ := IsFiniteZpModule.exists_openSubgroup (h.equi _ one_half_pos)
  obtain ⟨k, hk⟩ := IsFiniteZpModule.exists_pow_mem (p := p) V
  obtain ⟨r, h0, h1, hr⟩ := exists_of_pow p C k one_half_lt_one
  exact ⟨r, h0, h1, fun χ hχ g _ => hr _ (by simpa using hV (hk g) χ hχ)⟩
theorem affinoid_ball (hr : r < 1) : Affinoid (ball C (.univ : Set G) r) := by
  refine ⟨fun g => ⟨1, fun χ _ => (norm_eq_one χ g).le⟩, fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := (eventually_pow p C hr hε).exists
  filter_upwards [(IsFiniteZpModule.isOpen_range_pow (p := p) G k).mem_nhds (one_mem _)]
  rintro _ ⟨g, rfl⟩ χ hχ
  simpa using hk _ (hχ g trivial)
theorem affinoid_iff : Affinoid U ↔ ∃ r : ℝ, 0 < r ∧ r < 1 ∧ U ⊆ ball C .univ r :=
  ⟨Affinoid.subset_ball, fun ⟨_, _, h, k⟩ => (affinoid_ball h).mono k⟩
theorem hol_iff {V : Type} [NormedAddCommGroup V] [NormedSpace C V] {f : Chars G C → V} :
    Hol f ↔ ∀ r : ℝ, 0 < r → r < 1 → Approx (ball C .univ r) f :=
  ⟨fun h _ _ k => h _ (affinoid_ball k), fun h _ hU => let ⟨r, a, b, c⟩ := hU.subset_ball; (h r a b).mono c⟩
theorem exists_ball (χ : Chars G C) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ χ ∈ ball C .univ r := by
  simpa using (Affinoid.singleton χ).subset_ball
theorem norm_sub_one_lt (χ : Chars G C) (g : G) : ‖(χ g : C) - 1‖ < 1 :=
  let ⟨_, _, h, k⟩ := exists_ball χ; (k g trivial).trans_lt h
variable (C) in
theorem exists_extend_ball [IsAlgClosed C] [IsFiniteZpModule p H] (φ : G →ₜ* H) (hr : r < 1) : ∃ s : ℝ, 0 < s ∧ s < 1 ∧
    ∀ χ ∈ ball C .univ r, (∀ g, φ g = 1 → χ g = 1) → ∃ ψ ∈ ball C .univ s, ψ.comp φ = χ := by
  obtain ⟨k, hk⟩ := exists_extend_pow (p := p) C φ
  obtain ⟨s, h0, h1, hs⟩ := exists_of_pow p C k hr
  refine ⟨s, h0, h1, fun χ hχ h => (hk χ h).imp fun ψ e => ⟨fun x _ => hs _ ?_, e.1⟩⟩
  obtain ⟨g, hg⟩ := e.2 x
  simpa [← hg] using hχ g trivial
end
theorem Affinoid.subset_ball_on (h : Affinoid U) (D : Subgroup G) [IsFiniteZpModule p D] [NormedAlgebra ℚ_[p] C] :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ U ⊆ ball C D r :=
  (h.comp ⟨D.subtype, continuous_subtype_val⟩).subset_ball.imp fun _ k =>
    ⟨k.1, k.2.1, fun χ hχ d hd => k.2.2 ⟨χ, hχ, rfl⟩ ⟨d, hd⟩ trivial⟩
theorem exists_ball_on (χ : Chars G C) (D : Subgroup G) [IsFiniteZpModule p D] [NormedAlgebra ℚ_[p] C] :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ χ ∈ ball C D r := by simpa using (Affinoid.singleton χ).subset_ball_on D

theorem exists_of_free [NormedAlgebra ℚ_[p] C] [IndComplete p C] [Finite ι] {g : ι → G} (hg : IsFreeFamily p g) (b : ι → C)
    (hb : ∀ i, ‖b i - 1‖ < 1) : ∃ χ : Chars G C, (∀ i, (χ (g i) : C) = b i) ∧
      ∀ r : ℝ, 0 ≤ r → (∀ i, ‖b i - 1‖ ≤ r) → χ ∈ ball C .univ r := by
  have := Fintype.ofFinite ι
  choose π h1 h2 using hg
  choose κ hc hκ using fun i => exists_addChar p (hb i)
  let χ (i) : Chars G C := (ofHom (κ i).toMonoidHom (hc i)).comp (π i)
  have e (x) : ((∏ i, χ i) x : C) = ∏ i, κ i (π i x).toAdd := by rw [prod_apply, Units.coe_prod]; rfl
  refine ⟨∏ i, χ i, fun i => ?_, fun r h0 h x _ => le_trans ?_ (min_le_left r 1)⟩ <;> rw [e]
  · exact (Fintype.prod_eq_single i fun j h => by simp [h2 j i h.symm]).trans (by simp [h1, hκ])
  refine Finset.prod_induction _ (fun y : C => ‖y - 1‖ ≤ min r 1) (fun _ _ => mul_sub_one_le (min_le_right ..)) (by simpa) fun i _ => ?_
  refine PadicInt.denseRange_natCast.induction_on (π i x).toAdd (isClosed_le (by fun_prop) continuous_const) fun n => ?_
  rw [← nsmul_one, AddChar.map_nsmul_eq_pow, hκ]
  exact pow_sub_one_le (min_le_right ..) (le_min (h i) (hb i).le) n
end Chars

namespace Roots
theorem eventually_eq_one (z : Roots p C) : ∀ᶠ x in 𝓝 1, z.e x = 1 :=
  ((continuous_toAdd.norm.tendsto (1 : Multiplicative ℚ_[p])).eventually_le_const (u := 1) (by simp)).mono fun x => (z.ker x.toAdd).2
def map (z : Roots p C) (f : C →+* C') : Roots p C' where
  e := ⟨(Units.map f.toMonoidHom).comp z.e.toMonoidHom,
    continuous_of_continuousAt_one ((Units.map f.toMonoidHom).comp z.e.toMonoidHom) <|
      EventuallyEq.continuousAt (y := 1) (z.eventually_eq_one.mono fun x h => by simp [h])⟩
  ker x := (map_eq_one_iff _ (Units.map_injective (f := f.toMonoidHom) f.injective)).trans (z.ker x)
@[simp] theorem map_e (z : Roots p C) (f : C →+* C') (x) : ((z.map f).e x : C') = f (z.e x) := rfl
instance nonempty [NormedAlgebra ℚ_[p] C] [IsAlgClosed C] : Nonempty (Roots p C) :=
  (P.Disc.nonempty_roots (p := p)).map fun z => map ⟨z.e, z.ker⟩ (IsAlgClosed.lift : PadicAlgCl p →ₐ[ℚ_[p]] C).toRingHom
theorem pow_eq_one_iff (z : Roots p C) (x : ℚ_[p]) (m : ℕ) : (z.e (.ofAdd x) : C) ^ m = 1 ↔ ‖m * x‖ ≤ 1 := by
  rw [← z.ker, ← nsmul_eq_mul, ofAdd_nsmul, map_pow, ← Units.val_pow_eq_pow_val, Units.val_eq_one]
theorem exists_pow_eq_one (z : Roots p C) (x : ℚ_[p]) : ∃ k : ℕ, (z.e (.ofAdd x) : C) ^ p ^ k = 1 := by
  simpa only [pow_eq_one_iff, Nat.cast_pow] using (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (Padic.norm_p_lt_one (p := p))).mul_const x).norm.eventually_le_const (u := 1) (by simp)).exists
theorem isPrimitiveRoot (z : Roots p C) {x : ℚ_[p]} {n : ℕ} (h : ‖x‖ = (p : ℝ) ^ n) :
    IsPrimitiveRoot (z.e (.ofAdd x) : C) (p ^ n) := by
  have key (m : ℕ) : (z.e (.ofAdd x) : C) ^ m = 1 ↔ p ^ n ∣ m := by
    have := hp.out.pos
    rw [pow_eq_one_iff, norm_mul, h, ← le_div_iff₀ (by positivity), ← Int.natCast_dvd_natCast]
    simpa using Padic.norm_int_le_pow_iff_dvd (p := p) m n
  exact ⟨(key _).2 dvd_rfl, fun m => (key m).1⟩
end Roots
end ArtinSoluble.L
