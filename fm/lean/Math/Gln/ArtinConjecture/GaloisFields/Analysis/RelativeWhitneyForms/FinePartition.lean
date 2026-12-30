import Gln.ArtinConjecture.GaloisFields.Analysis.RelativeWhitneyForms.PushedVertices
import Gln.ArtinConjecture.GaloisFields.Analysis.EquivariantPartitionOfUnity.Main
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix Topology Metric Function
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.RelativeWhitneyForms
open ArtinGalois.Z
open ArtinGaloisProofs.EquivariantPartitionOfUnity (Gam rho rep rep_spec)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

abbrev PartitionOfUnityIndex (K : Type) [Field K] (N : ℕ) := GL (Fin N) K × ℕ

def sh (γ : GL (Fin N) K) : PartitionOfUnityIndex K N ≃ PartitionOfUnityIndex K N := (Equiv.mulLeft γ).prodCongr (Equiv.refl ℕ)

structure Part (ε t : ℝ) (φ : PartitionOfUnityIndex K N → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ) (p : PartitionOfUnityIndex K N → FiniteAdelicGeneralLinear₂ K N → X.H) : Prop where
  smooth : ∀ i a, ContDiffOn ℝ ∞ (fun x => φ i x a) X.cone
  locfin : ∀ x ∈ X.cone, ∀ a, ∃ W ∈ 𝓝 x, {i | ∃ y ∈ W, φ i y a ≠ 0}.Finite
  sum : ∀ x ∈ X.cone, ∀ a, ∑ᶠ i, φ i x a = 1
  eqv : ∀ (γ : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N), ∀ u ∈ X.U, ∀ i x, φ (sh γ i) (X.act γ x) (iK K N γ * a * u) = φ i x a
  scale : ∀ i a, ∀ r : ℝ, 0 < r → ∀ x ∈ X.cone, φ i (r • x) a = φ i x a
  pcone : ∀ i a, p i a ∈ X.cone
  center_equivariant : ∀ (γ : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N), ∀ u ∈ X.U, ∀ i, p (sh γ i) (iK K N γ * a * u) = X.act γ (p i a)
  deep : ∀ i a, ∀ x ∈ X.cone, (∀ W ∈ 𝓝 x, ∃ y ∈ W, φ i y a ≠ 0) →
    LoewnerBetweenMultiples X (1 - ε) ((1 + ε) * (1 + t)) x (p i a) ∧
      ∀ v, Setup.InLat a v → X.scaleFreeLength (x, QuotientGroup.mk a) v < 1 / 2 → p i a ∈ Sh X ε t x v

theorem near_act {ε : ℝ} (g : GL (Fin N) K) {x y : X.H} (h : ArtinGalois.LoewnerFineOrderedFan.Near X ε x y) :
    ArtinGalois.LoewnerFineOrderedFan.Near X ε (X.act g x) (X.act g y) := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s, hs, fun σ => ?_⟩
  rw [StabilizerFiniteness.hermitianMatrix_act_eq₂, StabilizerFiniteness.hermitianMatrix_act_eq₂]
  have h1 := (h σ).1.mul_mul_conjTranspose_same (g.val.map σ.1)
  have h2 := (h σ).2.mul_mul_conjTranspose_same (g.val.map σ.1)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at h1 h2
  exact ⟨h1, h2⟩

theorem near_smul {ε r : ℝ} (hr : 0 < r) {x y : X.H} (h : ArtinGalois.LoewnerFineOrderedFan.Near X ε (r • x) y) : ArtinGalois.LoewnerFineOrderedFan.Near X ε x y := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s * r, mul_pos hs hr, fun σ => ?_⟩
  have e : ∀ q : ℝ, ((q * (s * r) : ℝ) : ℂ) • hm (x σ) = ((q * s : ℝ) : ℂ) • hm ((r • x) σ) := fun q => by
    rw [Pi.smul_apply, ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_smul, smul_smul, ← Complex.ofReal_mul, mul_assoc]
  rw [e, e]
  exact h σ

theorem near_ball {ε : ℝ} (hε : 0 < ε) {x : X.H} (hx : x ∈ X.cone) :
    ∃ δ > 0, closedBall x δ ⊆ X.cone ∧ ∀ y ∈ closedBall x δ, ArtinGalois.LoewnerFineOrderedFan.Near X ε y x := by
  have hc : ∀ σ : X.Φ, Continuous fun y : X.H => hm (y σ) := fun σ => StabilizerFiniteness.hm_continuous₂.comp (continuous_apply σ)
  have hh : ∀ (σ : X.Φ) (r : ℝ) (y : X.H), ((r : ℂ) • hm (y σ)).IsHermitian := fun σ r y => by
    rw [← ArtinGaloisProofs.FineTriangulationFan.hermitianMatrix_map_smul]; exact StabilizerFiniteness.hm_isHermitian _
  have h1 : ∀ σ : X.Φ, ∀ᶠ y in 𝓝 x, (hm (x σ) - ((1 - ε : ℝ) : ℂ) • hm (y σ)).PosDef := fun σ => by
    refine (StabilizerFiniteness.isOpen_setOf_posDef_of_isHermitian (fun y : X.H => hm (x σ) - ((1 - ε : ℝ) : ℂ) • hm (y σ))
      (continuous_const.sub ((hc σ).const_smul ((1 - ε : ℝ) : ℂ))) fun y => (StabilizerFiniteness.hm_isHermitian _).sub (hh σ _ y)).mem_nhds ?_
    show (hm (x σ) - _).PosDef
    rw [show hm (x σ) - ((1 - ε : ℝ) : ℂ) • hm (x σ) = (ε : ℂ) • hm (x σ) by
      rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul, sub_sub_cancel]]
    exact (hx σ).smul (by exact_mod_cast hε)
  have h2 : ∀ σ : X.Φ, ∀ᶠ y in 𝓝 x, (((1 + ε : ℝ) : ℂ) • hm (y σ) - hm (x σ)).PosDef := fun σ => by
    refine (StabilizerFiniteness.isOpen_setOf_posDef_of_isHermitian (fun y : X.H => ((1 + ε : ℝ) : ℂ) • hm (y σ) - hm (x σ))
      (((hc σ).const_smul ((1 + ε : ℝ) : ℂ)).sub continuous_const) fun y => (hh σ _ y).sub (StabilizerFiniteness.hm_isHermitian _)).mem_nhds ?_
    show (_ - hm (x σ)).PosDef
    rw [show ((1 + ε : ℝ) : ℂ) • hm (x σ) - hm (x σ) = (ε : ℂ) • hm (x σ) by
      rw [Complex.ofReal_add, add_smul, Complex.ofReal_one, one_smul, add_sub_cancel_left]]
    exact (hx σ).smul (by exact_mod_cast hε)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ((StabilizerFiniteness.cone_open X).mem_nhds hx)
    (Filter.inter_mem (Filter.eventually_all.2 h1) (Filter.eventually_all.2 h2)))
  refine ⟨δ / 2, by linarith, fun y hy => (hb (closedBall_subset_ball (by linarith) hy)).1,
    fun y hy => ⟨1, one_pos, fun σ => ?_⟩⟩
  obtain ⟨-, a1, a2⟩ := hb (closedBall_subset_ball (by linarith) hy)
  rw [mul_one, mul_one]
  exact ⟨(a1 σ).posSemidef, (a2 σ).posSemidef⟩

theorem cover' {ε : ℝ} (hε : 0 < ε) : ∃ (c : ℕ → X.H) (r : ℕ → ℝ), (∀ n, 0 < r n) ∧
    (∀ n, closedBall (c n) (3 * r n) ⊆ X.cone) ∧ X.cone ⊆ (⋃ n, ball (c n) (r n)) ∧
    ∀ n, ∀ y ∈ closedBall (c n) (3 * r n), ArtinGalois.LoewnerFineOrderedFan.Near X ε y (c n) := by
  choose! δ hδ hb hn using fun x (hx : x ∈ X.cone) => near_ball X hε hx
  obtain ⟨t, hts, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => ball x (δ x / 3)) (s := X.cone) fun x hx =>
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by linarith [hδ x hx]))
  have hne : t.Nonempty := by
    obtain ⟨x, hx⟩ := Set.mem_iUnion₂.1 (hcov (ArtinGaloisProofs.EquivariantPartitionOfUnity.x0_cone X))
    exact ⟨x, hx.1⟩
  obtain ⟨e, rfl⟩ := htc.exists_eq_range hne
  have he : ∀ n, e n ∈ X.cone := fun n => hts ⟨n, rfl⟩
  refine ⟨e, fun n => δ (e n) / 3, fun n => by linarith [hδ _ (he n)], fun n => ?_, fun x hx => ?_, fun n y hy => ?_⟩
  · rw [show 3 * (δ (e n) / 3) = δ (e n) by ring]; exact hb _ (he n)
  · obtain ⟨_, ⟨n, rfl⟩, hn'⟩ := Set.mem_iUnion₂.1 (hcov hx)
    exact Set.mem_iUnion.2 ⟨n, hn'⟩
  · rw [show 3 * (δ (e n) / 3) = δ (e n) by ring] at hy; exact hn _ (he n) y hy

theorem kill (hS : X.Std) {x : X.H} (hx : x ∈ X.cone) (b : FiniteAdelicGeneralLinear₂ K N) : ∃ l : Fin N → K, l ≠ 0 ∧
    ∀ v, Setup.InLat b v → X.scaleFreeLength (x, QuotientGroup.mk b) v < 1 → l ⬝ᵥ v = 0 := by
  set S : Set (Fin N → K) := {v | Setup.InLat b v ∧ X.scaleFreeLength (x, QuotientGroup.mk b) v < 1}
  obtain ⟨d, hd, hspan, hli⟩ := exists_linearIndependent K S
  have hfin : d.Finite := hli.setFinite
  let e := hfin.toFinset.equivFin.symm
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U b
  obtain ⟨l, hl, hl'⟩ := ArtinGaloisProofs.HadamardShortVectorsDependent.exists_kill X (z := (x, QuotientGroup.mk b)) hx (fun i => (e i : Fin N → K))
    (fun i => by
      show Setup.InLat (QuotientGroup.mk b : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out _
      rw [hu]; exact ArtinGaloisProofs.z4trunc.inLat_mul hS u.2 (hd (hfin.mem_toFinset.1 (e i).2)).1)
    (fun i => (hd (hfin.mem_toFinset.1 (e i).2)).2)
  refine ⟨l, hl, fun v h1 h2 => ?_⟩
  have hv : v ∈ Submodule.span K d := hspan ▸ Submodule.subset_span (show v ∈ S from ⟨h1, h2⟩)
  clear h1 h2
  induction hv using Submodule.span_induction with
  | mem w hw => simpa using hl' (e.symm ⟨w, hfin.mem_toFinset.2 hw⟩)
  | zero => exact dotProduct_zero _
  | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
  | smul r a _ ha => rw [dotProduct_smul, ha, smul_zero]

theorem pieces {ε : ℝ} (hε : 0 < ε) (b : FiniteAdelicGeneralLinear₂ K N) : ∃ (c : ℕ → X.H) (P : ℕ → X.H → ℝ), (∀ k, c k ∈ X.cone) ∧
    (∀ k, ContDiffOn ℝ ∞ (P k) X.cone) ∧
    (∀ z ∈ X.cone, ∃ W ∈ 𝓝 z, {i : PartitionOfUnityIndex K N | i.1 ∈ Gam X b ∧ ∃ y ∈ W, P i.2 (X.act i.1⁻¹ y) ≠ 0}.Finite) ∧
    (∀ z ∈ X.cone, ∑ᶠ i : PartitionOfUnityIndex K N, (if i.1 ∈ Gam X b then P i.2 (X.act i.1⁻¹ z) else 0) = 1) ∧
    ∀ k, ∃ C : Set X.H, IsClosed C ∧ support (P k) ⊆ C ∧ ∀ y ∈ C, ArtinGalois.LoewnerFineOrderedFan.Near X ε y (c k) := by
  obtain ⟨c, r, hr, hcl, hcov, hnear⟩ := cover' X hε
  have hf : ∀ k, ∃ f : X.H → ℝ, support f = ArtinGaloisProofs.EquivariantPartitionOfUnity.O X b c r k ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      Set.range f ⊆ Set.Icc 0 1 := fun k => (ArtinGaloisProofs.EquivariantPartitionOfUnity.O_open X b hr hcl k).exists_contDiff_support_eq
  choose f hfs hfd hfr using hf
  let tm : PartitionOfUnityIndex K N → X.H → ℝ := fun p z => if p.1 ∈ Gam X b then f p.2 (X.act p.1⁻¹ z) else 0
  let Fs : X.H → ℝ := fun z => ∑ᶠ p, tm p z
  have htm0 : ∀ p z, 0 ≤ tm p z := fun p z => by
    simp only [tm]; split_ifs
    · exact (hfr _ ⟨_, rfl⟩).1
    · exact le_rfl
  have hlocT : ∀ y ∈ X.cone, ∃ W ∈ 𝓝 y, {p | ∃ z ∈ W, tm p z ≠ 0}.Finite := fun y hy => by
    obtain ⟨W, hW, hfin⟩ := ArtinGaloisProofs.EquivariantPartitionOfUnity.O_locfin X b hr hcl hcov hy
    refine ⟨W, hW, hfin.subset ?_⟩
    rintro p ⟨z, hz, hp⟩
    simp only [tm] at hp
    split_ifs at hp with h1
    · exact ⟨h1, z, hz, by rw [← hfs]; exact hp⟩
    · exact absurd rfl hp
  have hFs : ContDiffOn ℝ ∞ Fs X.cone := ArtinGaloisProofs.EquivariantPartitionOfUnity.contDiffOn_finsum_cone X tm (fun p => by
    simp only [tm]; split_ifs
    · exact ((hfd p.2).comp (ArtinGaloisProofs.EquivariantPartitionOfUnity.act_contDiff X p.1⁻¹)).contDiffOn
    · exact contDiffOn_const) hlocT
  have hpos : ∀ y ∈ X.cone, 0 < Fs y := fun y hy => by
    obtain ⟨W, hW, hfin⟩ := hlocT y hy
    have hs := ArtinGaloisProofs.EquivariantPartitionOfUnity.finsum_fin X tm hfin (mem_of_mem_nhds hW)
    obtain ⟨k, g, hg, hk⟩ := ArtinGaloisProofs.EquivariantPartitionOfUnity.O_covers X b hr hcl hcov hy
    show 0 < ∑ᶠ p, tm p y
    rw [finsum_eq_sum_of_support_subset _ (hs.coe_toFinset.symm ▸ subset_rfl : support (fun p => tm p y) ⊆ hs.toFinset)]
    have hp : 0 < tm (g, k) y := by
      have h1 : f k (X.act g⁻¹ y) ≠ 0 := by rw [← mem_support, hfs]; exact hk
      simp only [tm, if_pos hg]
      exact lt_of_le_of_ne (hfr _ ⟨_, rfl⟩).1 (Ne.symm h1)
    exact Finset.sum_pos' (fun p _ => htm0 p y) ⟨(g, k), by simpa using hp.ne', hp⟩
  have hinv : ∀ h ∈ Gam X b, ∀ z, Fs (X.act h z) = Fs z := fun h hh z => by
    have ht : ∀ p, tm p (X.act h z) = tm (sh h⁻¹ p) z := fun p => by
      simp only [tm, sh, Equiv.prodCongr_apply, Prod.map, Equiv.coe_mulLeft, Equiv.refl_apply]
      rw [ArtinGaloisProofs.EquivariantPartitionOfUnity.mul_mem_iff X (ArtinGaloisProofs.EquivariantPartitionOfUnity.inv_mem X hh), ← StabilizerFiniteness.act_mul, _root_.mul_inv_rev, inv_inv]
    show ∑ᶠ p, tm p (X.act h z) = ∑ᶠ p, tm p z
    simp only [ht]
    exact finsum_comp_equiv (sh h⁻¹) (f := fun p => tm p z)
  refine ⟨c, fun k z => f k z / Fs z, fun k => hcl k (mem_closedBall_self (by linarith [hr k])),
    fun k => (hfd k).contDiffOn.div hFs fun y hy => (hpos y hy).ne', fun z hz => ?_, fun z hz => ?_,
    fun k => ⟨closedBall (c k) (3 * r k), isClosed_closedBall, ?_, hnear k⟩⟩
  · obtain ⟨W, hW, hfin⟩ := ArtinGaloisProofs.EquivariantPartitionOfUnity.O_locfin X b hr hcl hcov hz
    refine ⟨W, hW, hfin.subset ?_⟩
    rintro i ⟨hg, y, hy, hP⟩
    exact ⟨hg, y, hy, by rw [← hfs]; exact (div_ne_zero_iff.1 hP).1⟩
  · have e1 : ∀ i : PartitionOfUnityIndex K N, (if i.1 ∈ Gam X b then f i.2 (X.act i.1⁻¹ z) / Fs (X.act i.1⁻¹ z) else 0) =
        tm i z * (Fs z)⁻¹ := fun i => by
      by_cases hg : i.1 ∈ Gam X b
      · rw [if_pos hg, hinv _ (ArtinGaloisProofs.EquivariantPartitionOfUnity.inv_mem X hg), div_eq_mul_inv]
        simp only [tm, if_pos hg]
      · rw [if_neg hg]
        simp [tm, hg]
    simp only [e1]
    rw [← finsum_mul, mul_inv_cancel₀ (hpos z hz).ne']
  · intro y hy
    have : f k y ≠ 0 := (div_ne_zero_iff.1 hy).1
    rw [← mem_support, hfs] at this
    exact ball_subset_closedBall this.1

def Act (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) : Prop := ∃ u ∈ X.U, a = iK K N g * rep X a * u

theorem act_iff (γ g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) :
    Act X (γ * g) (iK K N γ * a * u) ↔ Act X g a := by
  unfold Act
  rw [ArtinGaloisProofs.EquivariantPartitionOfUnity.rep_eq X (a := a) (a' := iK K N γ * a * u) ⟨γ, u, hu, rfl⟩, map_mul]
  constructor
  · rintro ⟨w, hw, e⟩
    refine ⟨w * u⁻¹, X.U.mul_mem hw (X.U.inv_mem hu), ?_⟩
    calc a = (iK K N γ)⁻¹ * (iK K N γ * a * u) * u⁻¹ := by group
      _ = (iK K N γ)⁻¹ * (iK K N γ * iK K N g * rep X a * w) * u⁻¹ := by rw [e]
      _ = _ := by group
  · rintro ⟨w, hw, e⟩
    refine ⟨w * u, X.U.mul_mem hw hu, ?_⟩
    conv_lhs => rw [e]
    group

theorem act_gam {γ₁ : GL (Fin N) K} {a : FiniteAdelicGeneralLinear₂ K N} {u₁ : FiniteAdelicGeneralLinear₂ K N} (hu₁ : u₁ ∈ X.U)
    (h : a = iK K N γ₁ * rep X a * u₁) (g : GL (Fin N) K) : Act X g a ↔ γ₁⁻¹ * g ∈ Gam X (rep X a) := by
  unfold Act
  show _ ↔ (rep X a)⁻¹ * iK K N (γ₁⁻¹ * g) * rep X a ∈ X.U
  rw [map_mul, map_inv]
  constructor
  · rintro ⟨w, hw, e⟩
    have : (rep X a)⁻¹ * ((iK K N γ₁)⁻¹ * iK K N g) * rep X a = u₁ * w⁻¹ := by
      calc _ = (rep X a)⁻¹ * (iK K N γ₁)⁻¹ * (iK K N g * rep X a * w) * w⁻¹ := by group
        _ = (rep X a)⁻¹ * (iK K N γ₁)⁻¹ * (iK K N γ₁ * rep X a * u₁) * w⁻¹ := by rw [← e, ← h]
        _ = _ := by group
    rw [this]; exact X.U.mul_mem hu₁ (X.U.inv_mem hw)
  · intro hw
    refine ⟨_, X.U.mul_mem (X.U.inv_mem hw) hu₁, ?_⟩
    conv_lhs => rw [h]
    group

end ArtinGaloisProofs.RelativeWhitneyForms
