import Gln.ForMathlib.NumberTheory.Buildings.Faces
import Gln.ForMathlib.NumberTheory.Buildings.AffineWeyl

open Module

namespace Science.Buildings

open _root_.Science.Buildings.Lattice AffineWeyl

variable {R K V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [NormedField K]
  [IsUltrametricDist K] [Algebra R K] [IsFractionRing R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V] [hR : Fact ((NormedField.valuation (K := K)).Integers R)]

section Model

variable {n : ℕ} {ϖ : K} (hϖ : Generates ϖ) (b : Basis (ZMod (n + 1)) K V) {F G : ℤ → ℤ}

variable (R) in
private noncomputable def latticeOf (F : ℤ → ℤ) : Lattice R K V :=
  ofBasis R (b.unitsSMul fun i => Units.mk0 ϖ hϖ.ne_zero ^ (-F i.val))

private noncomputable def ext (ϖ : K) (b : Basis (ZMod (n + 1)) K V) (k : ℤ) : V :=
  ϖ ^ (k / (n + 1)) • b k

private theorem isOrthogonal_latticeOf : (latticeOf R hϖ b F).gauge.IsOrthogonal b :=
  isOrthogonal_gauge_iff.2 ⟨_, rfl⟩

private theorem gauge_basis (i : ZMod (n + 1)) :
    (latticeOf R hϖ b F).gauge (b i) = ‖ϖ‖ ^ F i.val := by
  have := gauge_ofBasis_basis (R := R)
    (b.unitsSMul fun i => Units.mk0 ϖ hϖ.ne_zero ^ (-F i.val)) i
  rw [Basis.unitsSMul_apply, Units.smul_def, UltraNorm.map_smul, Units.val_zpow_eq_zpow_val,
    norm_zpow, zpow_neg, Units.val_mk0, inv_mul_eq_one₀ (zpow_pos hϖ.pos _).ne'] at this
  exact this.symm

private theorem gauge_ext (hF : ∀ k, F (k + (n + 1)) = F k + 1) (k : ℤ) :
    (latticeOf R hϖ b F).gauge (ext ϖ b k) = ‖ϖ‖ ^ F k := by
  rw [ext, UltraNorm.map_smul, gauge_basis, norm_zpow, ← zpow_add₀ hϖ.pos.ne', eq_val_add hF k,
    one_mul, add_comm]

private theorem exists_latticeOf {L : Lattice R K V} (h : L.gauge.IsOrthogonal b) :
    ∃ F, (∀ k, F (k + (n + 1)) = F k + 1) ∧ latticeOf R hϖ b F = L := by
  choose c hc using fun i => L.exists_gauge_eq (b.ne_zero i)
  choose m hm using fun i => hϖ.exists_zpow _ (c i).ne_zero
  refine ⟨fun k => m k + k / (n + 1), fun k => ?_,
    gauge_injective ((isOrthogonal_latticeOf hϖ b).ext h fun i => ?_)⟩
  · have := ZMod.natCast_self (n + 1)
    have h₁ := Int.add_mul_ediv_right k 1 (by omega : (n + 1 : ℤ) ≠ 0)
    push_cast at this ⊢
    rw [one_mul] at h₁
    rw [this, add_zero, h₁, add_assoc]
  · have : (i.val : ℤ) / (n + 1) = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast i.val_lt)
    rw [gauge_basis, this, hc, hm]
    simp

private theorem toClass_latticeOf_eq_iff (hF : ∀ k, F (k + (n + 1)) = F k + 1)
    (hG : ∀ k, G (k + (n + 1)) = G k + 1) :
    (latticeOf R hϖ b F).toClass = (latticeOf R hϖ b G).toClass ↔ ∃ c, ∀ k, F k = G k + c := by
  rw [toClass_eq_iff_gauge]
  refine ⟨fun ⟨c, h⟩ => ⟨F 0 - G 0, fun k => ?_⟩, fun ⟨c, h⟩ => ⟨‖ϖ‖ ^ c, fun v => ?_⟩⟩
  · have h₀ := h (ext ϖ b 0)
    have h₁ := h (ext ϖ b k)
    rw [gauge_ext hϖ b hF, gauge_ext hϖ b hG] at h₀ h₁
    have : ‖ϖ‖ ^ (F k + G 0) = ‖ϖ‖ ^ (F 0 + G k) := by
      rw [zpow_add₀ hϖ.pos.ne', zpow_add₀ hϖ.pos.ne', h₀, h₁]
      ring
    have := zpow_right_injective₀ hϖ.pos hϖ.lt_one.ne this
    omega
  · rw [isOrthogonal_latticeOf hϖ b v, isOrthogonal_latticeOf hϖ b v,
      Real.mul_iSup_of_nonneg (by positivity)]
    simp only [gauge_basis, h, zpow_add₀ hϖ.pos.ne']
    congr 1
    ext i
    ring

private theorem exists_gauge_eq_zpow (hF : ∀ k, F (k + (n + 1)) = F k + 1)
    (hG : ∀ k, G (k + (n + 1)) = G k + 1) {v : V} (hv : v ≠ 0) :
    ∃ k, (latticeOf R hϖ b F).gauge v = ‖ϖ‖ ^ F k ∧ ‖ϖ‖ ^ G k ≤ (latticeOf R hϖ b G).gauge v := by
  obtain ⟨i, hi⟩ := (isOrthogonal_latticeOf (R := R) (F := F) hϖ b).exists_eq v
  obtain ⟨m, hm⟩ := hϖ.exists_zpow (b.repr v i) fun h =>
    (UltraNorm.pos _ hv).ne' (by simpa [h] using hi)
  have := (isOrthogonal_latticeOf (R := R) (F := G) hϖ b).repr_le v i
  rw [hm, gauge_basis, ← zpow_add₀ hϖ.pos.ne'] at hi this
  have e {F : ℤ → ℤ} (hF : ∀ k, F (k + (n + 1)) = F k + 1) : F (i.val + m • (n + 1)) = m + F i.val := by
    simpa [add_comm m] using AddConstMapClass.map_add_zsmul (AddConstMap.mk F hF) (i.val : ℤ) m
  exact ⟨_, by rw [e hF, hi], by rwa [e hG]⟩

private theorem monovary_latticeOf_iff (hF : ∀ k, F (k + (n + 1)) = F k + 1)
    (hG : ∀ k, G (k + (n + 1)) = G k + 1) :
    Monovary (latticeOf R hϖ b F).gauge (latticeOf R hϖ b G).gauge ↔ Monovary F G := by
  refine ⟨fun h k l hkl => ?_, fun h v w hvw => ?_⟩
  · have := @h (ext ϖ b l) (ext ϖ b k)
    simp only [gauge_ext hϖ b hF, gauge_ext hϖ b hG,
      zpow_lt_zpow_iff_right_of_lt_one₀ hϖ.pos hϖ.lt_one,
      zpow_le_zpow_iff_right_of_lt_one₀ hϖ.pos hϖ.lt_one] at this
    exact this hkl
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    obtain ⟨k, h₁, h₂⟩ := exists_gauge_eq_zpow (R := R) hϖ b hF hG hv
    obtain ⟨l, h₃, h₄⟩ := exists_gauge_eq_zpow (R := R) hϖ b hG hF (v := w) fun hw => by
      simp [hw, (apply_nonneg _ _).not_gt] at hvw
    have := (zpow_lt_zpow_iff_right_of_lt_one₀ hϖ.pos hϖ.lt_one).1 (h₃ ▸ h₂.trans_lt hvw)
    exact h₁ ▸ (zpow_le_zpow_right_of_le_one₀ hϖ.pos hϖ.lt_one.le (h this)).trans h₄

variable (hn : 0 < n) {W : Type*} [Group W] (cs : CoxeterSystem (affineA n) W)

variable (R) in
private noncomputable def vtx (w : W) (i : ZMod (n + 1)) : Lattice R K V :=
  latticeOf R hϖ b fun k => base i (act hn cs w⁻¹ k)

private theorem vtx_period (w : W) (i : ZMod (n + 1)) (k : ℤ) :
    base i (act hn cs w⁻¹ (k + (n + 1))) = base i (act hn cs w⁻¹ k) + 1 := by
  rw [act_add_period, base_add_period]

private theorem toClass_vtx_eq_iff {w w' : W} {i j : ZMod (n + 1)} :
    (vtx R hϖ b hn cs w i).toClass = (vtx R hϖ b hn cs w' j).toClass ↔
      i = j ∧ w⁻¹ * w' ∈ maxParabolic cs j := by
  refine (toClass_latticeOf_eq_iff hϖ b (vtx_period hn cs w i) (vtx_period hn cs w' j)).trans
    ⟨fun ⟨c, h⟩ => mem_of_base_act_eq hn cs _ (c := c) fun k => ?_, ?_⟩
  · simpa using h (act hn cs w' k)
  · rintro ⟨rfl, h⟩
    exact ⟨0, fun k => by simpa using base_act_of_mem hn cs h (act hn cs w'⁻¹ k)⟩

open scoped Classical in
private theorem chamber_mem (w : W) :
    (Finset.univ.image fun i => (vtx R hϖ b hn cs w i).toClass) ∈ apartment R b := by
  refine ⟨mem_building_iff.2 ⟨by simp, fun L L' hL hL' => ?_⟩, fun Λ hΛ => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hL
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hL'
    exact (monovary_gauge_congr hi hj).1
      ((monovary_latticeOf_iff hϖ b (vtx_period hn cs w i) (vtx_period hn cs w j)).2
        (((monotone_base i).monovary (monotone_base j)).comp_right _))
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hΛ
    exact ⟨_, rfl⟩

private theorem exists_chamber_of_mem {s : Finset (LatticeClass R K V)} (hs : s ∈ apartment R b) :
    ∃ w : W, ∀ Λ ∈ s, ∃ i, (vtx R hϖ b hn cs w i).toClass = Λ := by
  obtain ⟨hs, h⟩ := mem_apartment_iff.1 hs
  obtain ⟨⟨Λ₀, h₀⟩, hm⟩ := mem_building_iff.1 hs
  have : Nonempty s := ⟨⟨Λ₀, h₀⟩⟩
  have H (Λ : s) : ∃ F, (∀ k, F (k + (n + 1)) = F k + 1) ∧ (latticeOf R hϖ b F).toClass = Λ := by
    obtain ⟨L, hL⟩ := toClass_surjective Λ.1
    obtain ⟨F, hF, rfl⟩ := exists_latticeOf hϖ b (h L (hL ▸ Λ.2))
    exact ⟨F, hF, hL⟩
  choose F hF hF' using H
  obtain ⟨w, hw⟩ := exists_chamber hn cs hF fun Λ Λ' =>
    (monovary_latticeOf_iff hϖ b (hF Λ) (hF Λ')).1 (hm _ _ (hF' Λ ▸ Λ.2) (hF' Λ' ▸ Λ'.2))
  refine ⟨w, fun Λ hΛ => ?_⟩
  obtain ⟨i, hi⟩ := hw ⟨Λ, hΛ⟩
  exact ⟨i, ((toClass_latticeOf_eq_iff hϖ b (hF _) (vtx_period hn cs w i)).2 hi).symm.trans
    (hF' ⟨Λ, hΛ⟩)⟩

include hn in
theorem exists_isSimplicialIso_coxeterComplex :
    ∃ φ, IsSimplicialIso (coxeterComplex cs) (apartment R b) φ := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ := generates_of_irreducible (K := K) hπ
  obtain ⟨φ, hφ⟩ : ∃ φ : (i : ZMod (n + 1)) × (W ⧸ maxParabolic cs i) → LatticeClass R K V,
      ∀ i (w : W), φ ⟨i, w⟩ = (vtx R hϖ b hn cs w i).toClass :=
    ⟨fun v => (vtx R hϖ b hn cs v.2.out v.1).toClass, fun i w =>
      (toClass_vtx_eq_iff hϖ b hn cs).2 ⟨rfl, QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩⟩
  refine ⟨φ, fun ⟨i, q⟩ _ ⟨j, q'⟩ _ h => ?_, SetLike.ext fun t => ⟨?_, fun ht => ?_⟩⟩
  · obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨w', rfl⟩ := QuotientGroup.mk_surjective q'
    rw [hφ, hφ] at h
    obtain ⟨rfl, h⟩ := (toClass_vtx_eq_iff hϖ b hn cs).1 h
    rw [QuotientGroup.eq.2 h]
  · rintro ⟨s, ⟨hs, w, hw⟩, rfl⟩
    refine ((apartment R b).isRelLowerSet_faces (chamber_mem hϖ b hn cs w)).2 (fun Λ hΛ => ?_)
      (hs.image _)
    obtain ⟨⟨i, q⟩, hv, rfl⟩ := Finset.mem_image.1 hΛ
    obtain rfl : q = w := hw _ hv
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, (hφ i w).symm⟩
  · obtain ⟨w, hw⟩ := exists_chamber_of_mem hϖ b hn cs ht
    choose i hi using hw
    refine ⟨t.attach.image fun Λ => ⟨i Λ.1 Λ.2, w⟩, ⟨(Finset.attach_nonempty_iff.2 ht.1.1).image _,
      w, fun v hv => ?_⟩, ?_⟩
    · obtain ⟨Λ, -, rfl⟩ := Finset.mem_image.1 hv
      rfl
    · beta_reduce
      rw [Finset.image_image]
      refine (Finset.image_congr (g := Subtype.val) fun Λ _ => ?_).trans Finset.attach_image_val
      exact (hφ _ _).trans (hi _ _)

end Model

omit [IsUltrametricDist K] in
private theorem exists_transvection {ι : Type*} [Finite ι] (b : Basis ι K V) {α β : ι}
    (h : α ≠ β) : ∃ u : V ≃ₗ[K] V, (∀ v, u v = v + b.repr v β • b α) ∧
      (∀ v, u.symm v = v - b.repr v β • b α) ∧
      ∀ x : UltraNorm K V, x.IsOrthogonal b → x (b α) ≤ x (b β) → u • x = x := by
  let u := LinearEquiv.transvection (f := b.coord β) (v := b α) (by simp [h])
  have h₁ (v) : u v = v + b.repr v β • b α := rfl
  have h₂ (v) : u.symm v = v - b.repr v β • b α := by
    rw [sub_eq_add_neg, ← smul_neg]
    rfl
  refine ⟨u, h₁, h₂, fun x hx hle => hx.smul_eq_of_le (fun i => ?_) fun i => ?_⟩ <;>
    rcases eq_or_ne i β with rfl | hi
  · simpa [h₁, hle] using x.map_add_le_max (b i) (b α)
  · simp [h₁, hi]
  · simpa [h₂, hle] using x.sub_le_max (b i) (b α)
  · simp [h₂, hi]



end Science.Buildings
