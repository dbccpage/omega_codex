import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Model
import Gln.AnabelianGeometry.CoveringTowers.First.Irreducible

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open Matrix First

open PowerSeries (X constantCoeff)
open PadicInt (toZMod)

variable {p g n : ℕ} [Fact p.Prime]

section Subtorus

variable {E : ProfiniteGrp.{0}} {T : Type} [CommGroup T] [TopologicalSpace T] [IsFree p T]
  (ρ : FullRepresentation p g E) {b : T ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p])} {α : E → T →ₜ* T}
  (hα : ∀ e x, (b (α e x)).toAdd = ρ.hom e *ᵥ (b x).toAdd)
include hα

theorem exists_point_ne_zero (hg : 0 < g) {a : Iwasawa p T} (ha : ¬(p : Iwasawa p T) ∣ a) :
    ∃ t, (∃ i, IsUnit (t i)) ∧ point (pairing b t) a ≠ 0 := by
  obtain ⟨I, hI⟩ : ∃ I : Ideal (Iwasawa p T), ∀ a, a ∈ I ↔ ∀ c x, c ⬝ᵥ x = 1 → point (linearForm b c) a = 0 :=
    ⟨⨅ (c) (x) (_ : c ⬝ᵥ x = 1), RingHom.ker (point (linearForm b c)), fun _ => by
      simp only [Ideal.mem_iInf, RingHom.mem_ker]⟩
  have hs : Iwasawa.IsVirtuallyStable b I := .of_full ρ hα fun e a ha => (hI _).2 fun c x hx => by
    rw [point_map, comp_linearForm ρ hα]
    refine (hI a).1 ha _ (ρ.hom e⁻¹ *ᵥ x) ?_
    rwa [← dotProduct_mulVec, mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
  by_contra! h
  have haI : a ∈ I := (hI a).2 fun c x hx => by
    obtain ⟨t, ht⟩ := Symplectic.exists_form_eq_dotProduct c
    have htc : pairing b t = linearForm b c :=
      ContinuousMonoidHom.ext fun y => Multiplicative.toAdd.injective ((toAdd_pairing b t y).trans (ht _))
    have hu : IsUnit (Symplectic.form t x) := by simp [ht, hx]
    rw [Symplectic.form, dotProduct] at hu
    obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum hu
    exact htc ▸ h t ⟨i, isUnit_of_mul_isUnit_left hi⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin g ⊕ Fin g → ℤ_[p], c ⬝ᵥ c = 1 := ⟨Pi.single (.inl ⟨0, hg⟩) 1, by simp⟩
  have := RingHom.ker_isPrime (point (linearForm b c))
  have hq : (RingHom.ker (point (linearForm b c))).IsMaximal := hs.isMaximal_of_le
    (fun e => ha (Ideal.mem_span_singleton.1 (e haI))) (point_p _) fun a ha => (hI a).1 ha c c hc
  have h0 := (Iwasawa.augmentationIdeal_lt_maximalIdeal p T).le (Iwasawa.of_sub_one_mem (b.symm (.ofAdd c)))
  obtain ⟨d, hd, hd1⟩ := exists_point_of_sub_one (linearForm b c) (b.symm (.ofAdd c))
  rw [← IsLocalRing.eq_maximalIdeal hq, RingHom.mem_ker, hd] at h0
  simp [(mul_eq_zero.1 h0).resolve_left PowerSeries.X_ne_zero, hc] at hd1

theorem exists_fibreLattice_smul {K : Crowell p T} (A : K.Action α) {t : Fin g ⊕ Fin g → ℤ_[p]}
    {w : Matrix (Fin g ⊕ Fin g) (Fin n ⊕ Fin n) ℤ_[p]} (hw : Symplectic.IsFrame t w) (m : ℤ_[p]ˣ) :
    ∃ V : FibreLattice A (point ((pairing b t).comp (IsFree.powerMap m.1))) X (pairingStabilizer ρ t) n,
      ∀ e, ∃ c : ZMod p, c ≠ 0 ∧
        ScalarLevel.reduce (V.rep e) = c • (Symplectic.coordinates w * ρ.hom e * w).map toZMod := by
  have hres (f f' : PowerSeries (ZMod p)) :
      IsLocalRing.residue _ f = IsLocalRing.residue _ f' ↔ constantCoeff f = constantCoeff f' := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ← PowerSeries.ker_coeff_eq_max_ideal,
      RingHom.mem_ker, map_sub, sub_eq_zero]
  have hw' : Symplectic.IsFrame (m.1 • t) w := ⟨hw.card, hw.primitive.imp fun _ => m.isUnit.mul, hw.gram,
    fun v => by rw [Symplectic.form_smul_left, hw.orthogonal, mul_zero]⟩
  set ξ := (pairing b t).comp (IsFree.powerMap m.1)
  have hξ (x : T) : (ξ x).toAdd = Symplectic.form (m.1 • t) (b x).toAdd := by
    rw [Symplectic.form_smul_left, ← toAdd_pairing]
    exact IsFree.isPowerMap m.1 (pairing b t) x
  obtain ⟨V, u, h⟩ := exists_fibreLattice ρ b A hα (point ξ) PowerSeries.X_ne_zero ((hres X 0).2 (by simp)) hw'
    (fun x => by
      simpa only [hres, point_algebraMap, PowerSeries.constantCoeff_C, hξ] using exists_point_of_sub_one ξ x)
    (pairingStabilizer ρ t) fun e he a => by
      rw [point_map]
      congr 2
      refine ContinuousMonoidHom.ext fun x => Multiplicative.toAdd.injective ((hξ (α e x)).trans ?_)
      rw [hξ, Symplectic.form_smul_left, Symplectic.form_smul_left, hα, he]
  refine ⟨V, fun e => ⟨toZMod (u e), (((Group.isUnit _).map u).map _).ne_zero, Matrix.ext fun i j => ?_⟩⟩
  refine ((hres _ _).1 (h e i j)).trans ?_
  rw [point_algebraMap, PowerSeries.constantCoeff_C, map_mul]
  rfl

end Subtorus

variable {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G} {Φ : Extension (SurfaceGroup p g) G}

structure Line (M : Model Φ) (φ : Iwasawa p (Layer Φ.kernel) →+* PowerSeries (ZMod p)) where
  group : Subgroup Φ.group
  isClosed : IsClosed (group : Set Φ.group)
  torelli_le : torelli Φ ≤ group
  rep (m : ℤ_[p]ˣ) :
    group →* Matrix (Fin (g - 1) ⊕ Fin (g - 1)) (Fin (g - 1) ⊕ Fin (g - 1)) (PowerSeries (ZMod p))
  full : ∀ v a, ∃ (e : group) (c : ZMod p), ScalarLevel.reduce (rep 1 e) = c • Symplectic.transvection v a
  reduce_rep : ∀ m e, ∃ c : ZMod p, ScalarLevel.reduce (rep m e) = c • ScalarLevel.reduce (rep 1 e)
  isOpen_level : ∀ a, IsOpen (ScalarLevel.level (F := ZMod p) (rep 1) a : Set group)
  mem_level : ∀ c, Subgroup.inclusion torelli_le c ∈ ScalarLevel.level (F := ZMod p) (rep 1) 1
  trace_rep : ∀ m c, (rep m (Subgroup.inclusion torelli_le c)).trace =
    φ (Iwasawa.map p (IsFree.powerMap m.1) (M.complex.trace (M.magnus c)))

theorem exists_line (h : Φ.LiesOver ρ) (M : Model Φ) {a : Iwasawa p (Layer Φ.kernel)}
    (ha : ¬(p : Iwasawa p (Layer Φ.kernel)) ∣ a) : ∃ φ, Nonempty (Line M φ) ∧ φ a ≠ 0 := by
  have hg := M.two_le
  let r := ρ.comap Φ.proj Φ.proj_surjective
  obtain ⟨t, ht, hta⟩ := exists_point_ne_zero r (layerEquiv_layerAction h) (by omega) ha
  obtain ⟨w, hw⟩ := Symplectic.exists_isFrame (l' := Fin (g - 1)) (by simp only [Fintype.card_fin]; omega) ht
  choose V u hu hV using exists_fibreLattice_smul r (layerEquiv_layerAction h) M.action hw
  have h1 {e : Φ.group} (he : e ∈ torelli Φ) : r.hom e = 1 := (mem_torelli_iff_hom_eq_one h).1 he
  have hle : torelli Φ ≤ pairingStabilizer r t := fun e he x => by rw [h1 he, one_mulVec]
  refine ⟨_, ⟨_, isClosed_pairingStabilizer r t, hle, fun m => (V m).rep, fun v a => ?_,
    fun m e => ⟨u m e / u 1 e, ?_⟩, fun a => ?_, fun c => ?_, fun m c => ?_⟩, hta⟩
  · have hs := ZMod.ringHom_surjective (toZMod (p := p))
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨v, rfl⟩ := hs.comp_left v
    obtain ⟨e, he⟩ := r.full _ (Symplectic.transvection_mem (w *ᵥ v) a)
    have := hV 1 ⟨e, mem_pairingStabilizer he (hw.orthogonal v)⟩
    rw [he, hw.coordinates_transvection, mulVec_mulVec, hw.coordinates_mul, one_mulVec,
      Symplectic.transvection_map] at this
    exact ⟨_, _, this⟩
  · rw [hV, hV, smul_smul, div_mul_cancel₀ _ (hu 1 e)]
  · refine ScalarLevel.isOpen_level (F := ZMod p) (σ := (V 1).rep) ((V 1).eventually _ ?_)
    rw [← pow_succ']
    exact eventually_pow_dvd_point _ _
  · have := hV 1 (Subgroup.inclusion hle c)
    rw [Subgroup.coe_inclusion, h1 c.2, Matrix.mul_one, hw.coordinates_mul,
      Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact ScalarLevel.mem_level_succ (F := ZMod p) (a := 0) (c := 0) (by simp) this
  · rw [point_map]
    exact (V m).trace_rep _ (M.magnus c) _ (M.magnus_apply c) (M.complex.hasTrace_trace _)

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
