import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Model
import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Fibre

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open Iwasawa IsFree

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

local notation "Λ" => Iwasawa p (Layer (Extension.kernel Φ))

section Mass

variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [IsFree p T]
  (N : OpenNormalSubgroup T)

theorem coeff_one_map_powerMap (m : ℤ_[p]ˣ) (a : Iwasawa p T) :
    (proj p N (Iwasawa.map p (powerMap (m : ℤ_[p])) a)).coeff 1 = (proj p N a).coeff 1 := by
  have hN : preimage (powerMap (m : ℤ_[p])) N = N := SetLike.ext fun t =>
    ⟨fun ht => by
      have := powerMap_mem (S := N.toSubgroup) N.isClosed (m⁻¹.val : ℤ_[p]) (t := powerMap (m : ℤ_[p]) t) ht
      rwa [← powerMap_mul, m.inv_mul, powerMap_one] at this, powerMap_mem (S := N.toSubgroup) N.isClosed _⟩
  rw [proj_map]
  refine .trans ?_ (congrArg (fun N => (proj p N a).coeff 1) hN)
  set f := QuotientGroup.map (preimage (powerMap (m : ℤ_[p])) N).toSubgroup N.toSubgroup _ le_rfl
  rw [← map_one f]
  exact Finsupp.mapDomain_apply_of_injective ((injective_iff_map_eq_one f).2 <| QuotientGroup.forall_mk.2 fun t ht =>
    (QuotientGroup.eq_one_iff t).2 ((QuotientGroup.eq_one_iff (N := N.toSubgroup) _).1 ht)) _ _

theorem dvd_coeff_sub {m : ℤ_[p]ˣ} {j : ℕ} (hj : (N.toSubgroup.index : ℤ_[p]) ∣ j - m) {a : Iwasawa p T}
    (ha : (p : Iwasawa p T) ∣ Iwasawa.map p (powerMap (m : ℤ_[p])) a - a) (t : T) :
    (p : ℤ_[p]) ∣ (proj p N (of p (t ^ j) * a)).coeff 1 - (proj p N (of p t * a)).coeff 1 := by
  obtain ⟨k, hk⟩ := hj
  obtain ⟨b, hb⟩ := ha
  have : proj p N (of p (t ^ j)) = proj p N (of p (powerMap (m : ℤ_[p]) t)) := by
    refine congrArg (MonoidAlgebra.of ℤ_[p] (T ⧸ N.toSubgroup)) (QuotientGroup.eq_iff_div_mem.2 ?_)
    rw [← powerMap_natCast (p := p), ← powerMap_sub, hk, powerMap_mul, powerMap_natCast]
    exact N.toSubgroup.pow_index_mem _
  rw [← coeff_one_map_powerMap N m (of p t * a), map_mul (Iwasawa.map p _), map_of, sub_eq_iff_eq_add.1 hb,
    ← nsmul_eq_mul, map_mul, map_mul, this, map_add, map_nsmul, mul_add, mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
  simp

end Mass

variable (M : Model Φ)

theorem continuous_trace_magnus : Continuous fun c => M.complex.trace (M.magnus c) := by
  obtain ⟨s, hs, ⟨D⟩⟩ := M.complex.exists_frame_ne_zero
  refine ((continuous_const_mul s).isClosedEmbedding (mul_right_injective₀ hs)).continuous_iff.2 ?_
  simp only [Function.comp_def, D.mul_trace, Matrix.trace, Matrix.diag, LinearMap.toMatrix'_apply,
    LinearMap.comp_apply]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp
    ((IsModuleTopology.continuous_of_linearMap D.toFree).comp (M.continuous_magnus _))

theorem homologyTrace_sub_eq {N : Subgroup Φ.group} [N.Normal] (hN : IsOpenIn N Φ.kernel)
    {W : OpenNormalSubgroup (Layer Φ.kernel)}
    (hW : W.toSubgroup.comap (Layer.mk Φ.kernel).toMonoidHom = N.subgroupOf Φ.kernel) (c : torelli Φ) :
    homologyTrace p N c - N.relIndex Φ.kernel * algebraMap ℤ_[p] _ ((proj p W (M.complex.trace (M.magnus c))).coeff 1) =
      homologyTrace p Φ.kernel c - eval p 1 (by simp) (M.complex.trace (M.magnus c)) := by
  classical
  have := hN.isTopologicallyFG Φ.isClosed_kernel
  have := finite_characters p (Layer Φ.kernel ⧸ W.toSubgroup)
  have := Fintype.ofFinite (Layer Φ.kernel ⧸ W.toSubgroup →* PadicAlgCl p)
  have := Subgroup.quotient_finite_of_isOpen _ hN.isOpen
  have := Fintype.ofFinite (Φ.kernel ⧸ N.subgroupOf Φ.kernel)
  have hi : W.toSubgroup.index = N.relIndex Φ.kernel := by
    rw [Subgroup.relIndex, ← hW, Subgroup.index_comap_of_surjective _ (Layer.mk_surjective _)]
  have h0 : N.relIndex Φ.kernel ≠ 0 := Subgroup.index_ne_zero_of_finite
  let q := (QuotientGroup.mk' W.toSubgroup).comp (Layer.mk Φ.kernel).toMonoidHom
  have hq (x : Φ.kernel) : q x = 1 ↔ x ∈ N.subgroupOf Φ.kernel := hW ▸ QuotientGroup.eq_one_iff (N := W.toSubgroup) _
  have hsum : ∑ χ : _ →* PadicAlgCl p, eigenspaceTrace (homologyTrace p N) N (χ.comp q) c = homologyTrace p N c := by
    have (u : Φ.kernel ⧸ N.subgroupOf Φ.kernel) :
        ∑ χ : _ →* PadicAlgCl p, χ (q u.out⁻¹) = if u = 1 then (N.relIndex Φ.kernel : PadicAlgCl p) else 0 := by
      rw [← finsum_eq_sum_of_fintype, finsum_characters, ← hi]
      exact if_congr (by rw [hq, inv_mem_iff, ← QuotientGroup.eq_one_iff, QuotientGroup.out_eq']) rfl rfl
    simp only [eigenspaceTrace, finsum_eq_sum_of_fintype, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, MonoidHom.comp_apply, this]
    simpa [h0] using homologyTrace_mul_of_mem (p := p) (N := N)
      ((QuotientGroup.eq_one_iff (N := N.subgroupOf Φ.kernel) _).1 (QuotientGroup.out_eq' 1)) c
  rw [← hsum, ← hi, ← finsum_mul_eval, finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib,
    homologyTrace_eq_eigenspaceTrace hN h0, Fintype.sum_eq_single 1 fun χ hχ => ?_]
  · simp
  have hne : χ.comp (QuotientGroup.mk' W.toSubgroup) ≠ 1 := fun h => hχ (QuotientGroup.monoidHom_ext _ h)
  have hfix (t) : χ.comp (QuotientGroup.mk' W.toSubgroup) (layerAction Φ c t) = χ t := by
    rw [mem_torelli.1 c.2]
    rfl
  rw [inv_one, map_one, one_mul, sub_eq_zero]
  exact (M.isAlexanderMap.hasFibreTrace (isOpen_ker_comp_mk W χ) Φ.isClosed_kernel hN hne
    (fun x hx => ⟨⟨x, hN.le hx⟩, (congrArg χ ((hq _).2 hx)).trans χ.map_one, rfl⟩)
    (mem_characterStabilizer_layer_iff.2 ⟨Subgroup.le_normalizer_of_normal (Subgroup.mem_top c.1), hfix⟩) hfix
    (M.action.isSemilinear c) fun x x' hx =>
      (Subtype.ext hx : x' = MulAut.conjNormal c.1 x) ▸ M.hom_conj c x).unique
    (Crowell.hasFibreTrace_trace (M.magnus c) _ hne) hne

theorem exists_not_dvd_trace (h : Setting ρ Φ) (M : Model Φ) {m : ℤ_[p]ˣ} (hm : m ≠ 1) :
    ∃ c ∈ commutator (torelli Φ), ¬(p : Λ) ∣
      Iwasawa.map p (powerMap (m : ℤ_[p])) (M.complex.trace (M.magnus c)) - M.complex.trace (M.magnus c) := by
  by_contra! hall
  obtain ⟨N, j, _, hN, hd, hj, x, hx, n, hn, hnorm⟩ := h.isAsymmetric m hm
  rw [← torelli_eq_ker h.liesOver] at hn
  lift n to torelli Φ using derived_le (isClosed_torelli Φ) 1 hn
  lift x to Φ.kernel using hx
  rw [← Subgroup.mem_subgroupOf, ← derived_subgroupOf (isClosed_torelli Φ) le_rfl, Subgroup.subgroupOf_self] at hn
  have hτ := closure_minimal hall (Rigidity.isClosed_dvd
    (((continuous_map _).comp (continuous_trace_magnus M)).sub (continuous_trace_magnus M))) hn
  let W : OpenNormalSubgroup (Layer Φ.kernel) := ⟨⟨(N.subgroupOf Φ.kernel).map (Layer.mk Φ.kernel).toMonoidHom,
    QuotientGroup.isOpenMap_coe (G := Φ.kernel) _ hN.isOpen⟩, inferInstance⟩
  have hW : W.toSubgroup.comap (Layer.mk Φ.kernel).toMonoidHom = N.subgroupOf Φ.kernel :=
    Subgroup.comap_map_eq_self fun y hy => hd (Layer.mk_eq_one_iff.1 hy)
  rw [Subgroup.relIndex, ← hW, Subgroup.index_comap_of_surjective _ (Layer.mk_surjective _)] at hj
  have key (y : Φ.kernel) := homologyTrace_sub_eq M hN hW (⟨y, kernel_le_torelli Φ y.2⟩ * n)
  simp only [map_mul M.magnus, M.magnus_kernel, ← Algebra.smul_def, M.complex.trace.map_smul, smul_eq_mul,
    Subgroup.coe_mul, homologyTrace_mul_of_mem (SetLike.coe_mem _), map_mul (eval p 1 _), eval_of,
    MonoidHom.one_apply, one_mul, sub_eq_iff_eq_add] at key
  rw [← Subgroup.coe_pow, key, key, add_sub_add_left_eq_sub, ← mul_sub, ← map_sub, map_pow (Layer.mk _),
    mul_div_cancel_left₀ _ fun h0 => by simp [h0] at hnorm,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p], norm_algebraMap'] at hnorm
  exact ((PadicInt.norm_lt_one_iff_dvd _).2 (dvd_coeff_sub W hj hτ _)).ne hnorm

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
