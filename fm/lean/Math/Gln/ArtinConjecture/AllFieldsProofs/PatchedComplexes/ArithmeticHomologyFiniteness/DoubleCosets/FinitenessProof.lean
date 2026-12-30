import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DoubleCosets.IwasawaDecomposition
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DoubleCosets.ParabolicClassNumber
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits
open scoped Pointwise

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem integralAdelicGL_subset_compact :
    ∃ C : Set (GA K N), IsCompact C ∧ ((integralAdelicGL : Subgroup (GA K N)) : Set (GA K N)) ⊆ C := by
  refine ⟨{x | (x : Matrix (Fin N) (Fin N) (Af K)) ∈ (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (Af K)).matrix ∧
      ((x⁻¹ : GA K N) : Matrix (Fin N) (Fin N) (Af K)) ∈ (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (Af K)).matrix},
    Lc.isCompact_units (IsCompact.matrix ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles), ?_⟩
  rintro _ ⟨y, rfl⟩
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · simp [Matrix.GeneralLinearGroup.map]
  · rw [← map_inv]
    simp [Matrix.GeneralLinearGroup.map]

theorem compact_covered_by_finite_left_cosets {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {W : Subgroup G} (o : IsOpen (W : Set G)) {C : Set G} (c : IsCompact C) :
    ∃ R : Finset G, ∀ x ∈ C, ∃ r ∈ R, r⁻¹ * x ∈ W := by
  obtain ⟨R, hR⟩ := c.elim_finite_subcover (fun r : G => r • (W : Set G)) (fun r => o.smul r)
    (fun x _ => Set.mem_iUnion.2 ⟨x, Set.mem_smul_set.2 ⟨1, W.one_mem, mul_one x⟩⟩)
  refine ⟨R, fun x hx => ?_⟩
  obtain ⟨r, hr, hx⟩ := Set.mem_iUnion₂.1 (hR hx)
  exact ⟨r, hr, (mem_leftCoset_iff r).1 hx⟩

theorem exists_open_subgroup_conj_mem {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {W : Subgroup G} (o : IsOpen (W : Set G)) (R : Finset G) :
    ∃ L : Subgroup G, IsOpen (L : Set G) ∧ ∀ l ∈ L, ∀ r ∈ R, r⁻¹ * l * r ∈ W := by
  let L : Subgroup G := ⨅ r ∈ R, W.comap (MulAut.conj r⁻¹).toMonoidHom
  have mem : ∀ l, l ∈ L ↔ ∀ r ∈ R, r⁻¹ * l * r ∈ W := by
    intro l
    simp [L, Subgroup.mem_iInf]
  refine ⟨L, Subgroup.isOpen_of_mem_nhds L (g := 1) ?_, fun l hl => (mem l).1 hl⟩
  have nh : ∀ r ∈ R, (fun x : G => r⁻¹ * x * r) ⁻¹' (W : Set G) ∈ nhds (1 : G) := by
    intro r _
    refine (o.preimage (by fun_prop)).mem_nhds ?_
    simp [W.one_mem]
  filter_upwards [(Filter.biInter_finset_mem R).2 nh] with l hl
  exact (mem l).2 fun r hr => Set.mem_iInter₂.1 hl r hr

theorem finite_doubleCosets_flagStabilizer_open {σ : Set (CoordSubspace K N)}
    (iw : ∀ a : GA K N, ∃ q ∈ adelicFlagStabilizer σ, ∃ k ∈ integralAdelicGL, a = q * k)
    (fpc : ∀ L : Subgroup (GA K N), IsOpen (L : Set (GA K N)) → ∃ T : Finset (GA K N), (T : Set (GA K N)) ⊆ adelicFlagStabilizer σ ∧
      ∀ q ∈ adelicFlagStabilizer σ, ∃ t ∈ T, ∃ γ ∈ flagStabilizer σ, ∃ l ∈ L, q = rat γ * t * l)
    {W : Subgroup (GA K N)} (o : IsOpen (W : Set (GA K N))) :
    ∃ T : Finset (GA K N), ∀ a : GA K N, ∃ t ∈ T, ∃ γ ∈ flagStabilizer σ, ∃ w ∈ W, a = rat γ * t * w := by
  obtain ⟨C, cC, hC⟩ := integralAdelicGL_subset_compact (K := K) (N := N)
  obtain ⟨R, hR⟩ := compact_covered_by_finite_left_cosets o cC
  obtain ⟨L, oL, hL⟩ := exists_open_subgroup_conj_mem o R
  obtain ⟨T0, -, hT0⟩ := fpc L oL
  refine ⟨(T0 ×ˢ R).image (fun x => x.1 * x.2), fun a => ?_⟩
  obtain ⟨q, hq, k, hk, rfl⟩ := iw a
  obtain ⟨r, hr, hrk⟩ := hR k (hC hk)
  obtain ⟨t, ht, γ, hγ, l, hl, rfl⟩ := hT0 q hq
  refine ⟨t * r, Finset.mem_image.2 ⟨(t, r), Finset.mem_product.2 ⟨ht, hr⟩, rfl⟩, γ, hγ,
    (r⁻¹ * l * r) * (r⁻¹ * k), W.mul_mem (hL l hl r hr) hrk, ?_⟩
  group

theorem finite_doubleCosets_flagStabilizer_level (X : Side p K) {S : Set (Pl K)} {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt S J)
    {σ : Set (CoordSubspace K N)} (ch : IsChain (· ≤ ·) σ) :
    ∃ T : Finset (GA K N), ∀ a : GA K N, ∃ g ∈ T, ∃ γ ∈ flagStabilizer σ, ∃ j ∈ J, ∃ u ∈ cong p K N,
      a = X.emb γ * g * j * part Sᶜ u := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let V : Subgroup (GA K N) := J.comap (part S) ⊓ cong p K N
  have oV : IsOpen (V : Set (GA K N)) := by
    simpa [V, Subgroup.coe_inf, Subgroup.coe_comap] using h.isOpen.inter Lc.isOpen_cong
  let V' : Subgroup (GA K N) := V.comap X.nat
  have oV' : IsOpen (V' : Set (GA K N)) := oV.preimage (Lc.continuous_nat X)
  obtain ⟨T', hT'⟩ := finite_doubleCosets_flagStabilizer_open (fun a => iwasawa ch a) (fun L o => finite_par_cosets ch o) oV'
  refine ⟨T'.image X.nat, fun a => ?_⟩
  obtain ⟨t, ht, γ, hγ, w, hw, e⟩ := hT' (X.nat a)
  have hv : X.nat w ∈ V := hw
  obtain ⟨hj, hu⟩ := Subgroup.mem_inf.1 hv
  refine ⟨X.nat t, Finset.mem_image_of_mem _ ht, γ, hγ, part S (X.nat w), hj, X.nat w, hu, ?_⟩
  rw [mul_assoc (X.emb γ * X.nat t), part_mul_compl, ← Side.nat_nat X a, e]
  simp only [map_mul, Side.emb, MonoidHom.comp_apply]

end ArtinAllFieldsProofs.NeatLevelResolution
