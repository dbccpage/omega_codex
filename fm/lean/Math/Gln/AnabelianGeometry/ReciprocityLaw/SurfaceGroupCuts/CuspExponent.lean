import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.CuspExponentMultiplier
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HodgeTateRepresentations
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingExists

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
open Filter Topology Weights AbsoluteGrothendieck Pointwise Multiplicative
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)

namespace CuspExponent
variable {p : ℕ} [Fact p.Prime]

section groups
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {g n : ℕ}
  {a b : Fin g → G} {c : Fin n → G} (type : IsSurfacePresentation a b c) {q : G →* H}
  (hq : CurveGroupType.Kill (Set.range c) q)
include type hq

theorem genus_pos {g' : ℕ} {a' b' : Fin g' → H} {c' : Fin 0 → H}
    (type' : IsSurfacePresentation a' b' c') (hg : 0 < g') : 0 < g := by
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  obtain ⟨f, ⟨hf, ha, -⟩, -⟩ :=
    type'.2 (Multiplicative (ZMod 2)) (fun _ => ofAdd 1) 1 1 (by simp [surfaceWord])
  obtain rfl : f = 1 := (MonoidHom.cancel_right hq.2.1).1 <|
    (type.2 _ 1 1 (fun _ => 1) (by simp [surfaceWord])).unique
      ⟨hf.comp_continuous hq.1, by simp [funext_iff, hq.2.2.1]⟩ ⟨.const 1, rfl, rfl, rfl⟩
  exact zero_ne_one (α := ZMod 2) (congrFun ha ⟨0, hg⟩)

theorem exists_exponent [IsTopologicalGroup G] [CompactSpace G] [T2Space H] (hg : 0 < g)
    {σ : padicAbsGaloisGroup p} (φ : G →* G) (hφ : Continuous φ) (ψ : H →* H) (hψ : Continuous ψ)
    (equivariant : ∀ x, q (φ x) = ψ (q x)) (multiplier : HasCyclotomicMultiplier σ ψ)
    (kept : ∀ i, ∃ d, d * φ (c i) * d⁻¹ ∈ procyclicClosure (c i)) (j : Fin n) {m u : ℕ} [NeZero m]
    (hu : IsExponent σ m u) : ∃ h : G → ZMod m, IsLocallyConstant h ∧ (∀ k : ℕ, h (c j ^ k) = k) ∧
      ∀ d, h (d * φ (c j) * d⁻¹) = u := by
  obtain ⟨hc, onto, killed, universal⟩ := hq
  rw [Set.forall_mem_range] at killed
  obtain ⟨f, ⟨hf, fa, fb, fc⟩, -⟩ := type.2 (Multiplicative (ZMod m × ZMod m)) (fun _ => ofAdd (0, 1))
    (fun i => ofAdd (if i = ⟨0, hg⟩ then 1 else 0, 0)) (fun _ => 1) (by simp [surfaceWord])
  obtain ⟨f', hf', rfl⟩ :=
    exists_factor hc onto hf (universal _ f hf (Set.forall_mem_range.2 (congrFun fc)))
  obtain ⟨B, one⟩ : ∃ B : CupProduct H (ZMod m),
      ∑ i, (B (q (a i)) (q (b i)) - B (q (b i)) (q (a i))) = -1 := by
    simp only [funext_iff, Function.comp_apply, MonoidHom.comp_apply] at fa fb
    exact ⟨.ofPair f' hf', by simp [fa, fb]⟩
  obtain ⟨h, hh, zero⟩ := (B.comap q hc).exists_isPrimitive type j
  have conj (i d) : h (d * φ (c i) * d⁻¹) = h (φ (c i)) := by simp [hh.map_conj, equivariant, killed]
  have zero' (i) (hi : i ≠ j) : h (φ (c i)) = 0 := by
    obtain ⟨d, hd⟩ := kept i
    exact (conj i d).symm.trans <| congrArg Heisenberg.centre <| MonoidHom.mem_ker.1 <|
      procyclicClosure_le (D := hh.lift.ker) (hh.isLocallyConstant_lift.isClosed_fiber 1)
        (Heisenberg.ext (by simp [killed]) (zero i hi)) hd
  have before := hh.residue type.1 (by simp [killed])
  have after := (hh.comap φ hφ).residue type.1 (by simp [equivariant, killed])
  have scale := multiplier.intersection hψ hu B
    ((Layers.Cusps.map_surfaceWord q).symm.trans ((congrArg q type.1).trans q.map_one)) killed
  simp only [MonoidHom.comp_apply, Function.comp_apply, equivariant, one, Fintype.sum_eq_single j zero,
    Fintype.sum_eq_single j zero'] at before after scale
  exact ⟨h, hh.1, by simp [hh.map_pow, killed, ← neg_add_eq_zero.1 before],
    fun d => by linear_combination conj j d + after - scale⟩

end groups

variable {K : Type} [Field K] {X : Extension K} {ι : AlgebraicClosure K →+* PadicAlgCl p}

theorem eventually_kept (hX : X.IsHyperbolic) (R : OpenSubgroup X.E) {x : X.Δ}
    (hx : x.1 ∈ X.cuspidal) : ∀ᶠ e in 𝓝 (1 : X.E), ∃ d : R.toSubgroup.subgroupOf X.Δ,
      d.1 * MulAut.conjNormal e x * d.1⁻¹ ∈ procyclicClosure x := by
  obtain ⟨_, _, -, _, _, c, -, hc⟩ := hX.type
  have isOpen := isOpen_classStabilizer (y := x) c fun e => by
    obtain ⟨I, hI, h⟩ := hX.conj_mem e _ hx
    obtain ⟨i, d, rfl⟩ := hc.le hI
    exact ⟨i, d, coe_mem_procyclicClosure.1 h⟩
  let N : Set X.E := lineNormalizer x
  have closed : IsClosed (X.Δ * (N \ ((N ∩ X.Δ) * R)) : Set X.E) :=
    ((isClosed_lineNormalizer x).sdiff R.isOpen.mul_left).mul_left_of_isCompact X.isClosed_Δ.isCompact
  filter_upwards [isOpen.mem_nhds (one_mem _), R.mem_nhds_one, closed.compl_mem_nhds (x := 1)
    fun ⟨d, hd, n, hn, h⟩ => hn.2 ⟨n, ⟨hn.1, eq_inv_of_mul_eq_one_right h ▸ X.Δ.inv_mem hd⟩, 1,
      R.one_mem, mul_one n⟩] with e he hR good
  obtain ⟨d, hd, n, hn, eq⟩ := Subgroup.mem_sup_of_normal_left.1 he
  obtain ⟨t, ht, r, hr, rfl⟩ : n ∈ (N ∩ X.Δ) * R := by_contra fun h => good ⟨d, hd, n, ⟨hn, h⟩, eq⟩
  refine ⟨⟨⟨r * e⁻¹, ?_⟩, R.mul_mem hr (R.inv_mem hR)⟩, coe_mem_procyclicClosure.1 ?_⟩
  · simp [← eq, MonoidHom.mem_ker.1 hd, MonoidHom.mem_ker.1 ht.2]
  · simpa [mul_assoc] using coe_mem_procyclicClosure.2 (((lineNormalizer x).mul_mem_cancel_left ht.1).1 hn)

variable {Y : X.Level} {X' : Extension Y.L} (F : Y.Filling X')

theorem exists_kill [CompactSpace (Y.R.toSubgroup.subgroupOf X.Δ)] {n : ℕ}
    {y : Fin n → Y.R.toSubgroup.subgroupOf X.Δ} (cuspidal : ∀ j, (y j).1.1 ∈ X.cuspidal)
    (hy : ∀ M : Subgroup (Y.R.toSubgroup.subgroupOf X.Δ), M.Normal → IsClosed M.carrier →
      (∀ j, y j ∈ M) → ∀ u, u.1.1 ∈ X.cuspidal → u ∈ M) :
    ∃ q : _ →* X'.Δ, CurveGroupType.Kill (Set.range y) q ∧ ∀ u, (q u).1 = F.map ⟨u.1.1, u.2⟩ := by
  have hΔ (r : Y.R) : F.map r ∈ X'.Δ ↔ r.1 ∈ X.Δ := (F.proj_map r).congr_left.trans (Y.mem_ker_proj r)
  let i := X.Δ.subtype.comp (Y.R.toSubgroup.subgroupOf X.Δ).subtype
  have hi : Continuous i := continuous_subtype_val.subtype_val
  refine ⟨(F.map.comp (i.codRestrict Y.R fun u => u.2)).codRestrict _ fun u => (hΔ _).2 u.1.2,
    ⟨(F.continuous.comp (hi.subtype_mk _)).subtype_mk _, fun ⟨x, hx⟩ => ?_,
      Set.forall_mem_range.2 fun j => Subtype.ext (Filling.map_cuspidal F _ (cuspidal j)),
      fun P _ _ t ht killed u hu => ?_⟩, fun _ => rfl⟩
  · obtain ⟨r, rfl⟩ := F.surjective x
    exact ⟨⟨⟨r, (hΔ r).1 hx⟩, r.2⟩, rfl⟩
  have mem := hy t.ker inferInstance (ht.isClosed_fiber 1) fun j => killed _ ⟨j, rfl⟩
  obtain ⟨v, hv, e⟩ := Filling.mem_of_map_eq_one F (t.ker.map i) (hi.isClosedMap _ (ht.isClosed_fiber 1))
    (fun r hr => ⟨⟨⟨r, (hΔ r).1 (Filling.map_cuspidal F r hr ▸ one_mem _)⟩, r.2⟩, mem _ hr, rfl⟩)
    ⟨i u, u.2⟩ (congrArg Subtype.val hu)
  obtain rfl : v = u := Subtype.ext (Subtype.ext e)
  exact hv

theorem hasCyclotomicCusps_of_filling (hX : X.IsHyperbolic) (hX' : X'.IsClosedSurface)
    (multiplier : ∀ᶠ z : localGroup X ι in 𝓝 1, ∃ r : Y.R, r.1 = z.1.1 ∧
      HasCyclotomicMultiplier z.1.2 (MulAut.conjNormal (H := X'.Δ) (F.map r))) :
    HasCyclotomicCusps X ι := by
  obtain ⟨g, n, -, a, b, c, type, hc⟩ := hX.type
  have cuspidal {x : X.Δ} : x.1 ∈ X.cuspidal ↔ ∃ i d, x ∈ procyclicClosure (d * c i * d⁻¹) := by
    refine ⟨fun ⟨I, hI, hx⟩ => ?_, fun ⟨i, d, hx⟩ => ⟨_, hc.ge ⟨i, d, rfl⟩, coe_mem_procyclicClosure.2 hx⟩⟩
    obtain ⟨i, d, rfl⟩ := hc.le hI
    exact ⟨i, d, coe_mem_procyclicClosure.1 hx⟩
  intro x₀ hx₀
  obtain ⟨i, d₀, hx₀⟩ := cuspidal.1 hx₀
  let U := Y.R.toSubgroup.subgroupOf X.Δ
  have hU : IsOpen (U : Set X.Δ) := Y.R.isOpen.preimage continuous_subtype_val
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  obtain ⟨n', base, t, list⟩ := ProfiniteSurfaceGroupLocal.ProPQuotientSignature.exists_lst_of_isOpen (x := c) hU
  obtain ⟨g', a', b', y, loops, type', -⟩ := CurveGroupType.openSubgroupHasType_holds X.Δ g n a b c U n' base t i.pos
    (preAll_of_isSurfacePresentation (.refl _) type) hU list
  replace type' := isSurfacePresentation_of_preAll type'
  have root (j) : ∃ (d : X.Δ) (e : ℕ), (y j).1 = (d * c (base j) * d⁻¹) ^ e := by
    obtain ⟨u, hu⟩ := loops j
    exact ⟨u * t j, _, hu.trans (conj_pow.symm.trans (congrArg (· ^ _) (by group)))⟩
  choose s e root using root
  have hy (j) : (y j).1.1 ∈ X.cuspidal :=
    cuspidal.2 ⟨base j, s j, root j ▸ pow_mem (mem_procyclicClosure_self _) _⟩
  obtain ⟨q, hq, q_apply⟩ := exists_kill F hy fun M _ hM h u hu =>
    (Filling.cuspElements_subset_iff hU list loops M hM).2 h (cuspidal.1 hu)
  obtain ⟨_, hg, _, _, _, closed, -⟩ := hX'
  obtain ⟨j, ⟨rfl, -⟩, -⟩ := list i 1
  refine .of_mem (x := s j * c (base j) * (s j)⁻¹) (t := d₀ * (s j)⁻¹) ?_ (by simpa [mul_assoc] using hx₀)
  have hx := cuspidal.2 ⟨base j, s j, mem_procyclicClosure_self _⟩
  specialize root j
  generalize s j * c (base j) * (s j)⁻¹ = x at hx root
  refine (multiplier.and ((continuous_subtype_val.fst.tendsto (1 : localGroup X ι)).eventually
    ((eventually_kept hX Y.R hx).and (eventually_all.2 fun i => eventually_kept hX Y.R (hy i))))).mono ?_
  rintro ⟨⟨_, σ⟩, _⟩ ⟨⟨r, rfl : r.1 = _, multiplier⟩, ⟨d, hd⟩, kept⟩
  refine ⟨d, fun m hm W hW => ?_⟩
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨u, hu⟩ := exists_isExponent σ hm
  let φ : U →* U := ((MulAut.conjNormal (H := X.Δ) r.1).toMonoidHom.comp U.subtype).codRestrict U
    fun w => Y.R.mul_mem (Y.R.mul_mem r.2 w.2) (Y.R.inv_mem r.2)
  obtain ⟨h, hh, powers, value⟩ := exists_exponent type' hq (genus_pos type' hq closed (by omega)) φ
    (((continuous_conjNormal _).comp continuous_subtype_val).subtype_mk _)
    (MulAut.conjNormal (H := X'.Δ) (F.map r)).toMonoidHom (continuous_conjNormal _)
    (fun w => Subtype.ext ((q_apply _).trans (show F.map (r * ⟨w.1.1, w.2⟩ * r⁻¹) = _ by simp [q_apply])))
    multiplier (fun i => (kept i).imp fun _ h => coe_mem_procyclicClosure.1 h) j hu
  rw [map_mul, MulAut.mul_apply, MulAut.conjNormal_val, MulAut.conj_apply] at hW
  have near := ((hU.isOpenMap_subtype_val _ (hh.isOpen_fiber u)).preimage (continuous_pow (e j))).mem_nhds
    (x := d.1 * MulAut.conjNormal r.1 x * d.1⁻¹) ⟨_, value d, by simp [φ, root]⟩
  obtain ⟨_, ⟨mem, w, hw, eq⟩, k, rfl⟩ :=
    mem_closure_iff_nhds.1 ((closure_range_zpow_eq_pow x).le hd) _ (inter_mem hW near)
  obtain rfl : w = y j ^ k := Subtype.ext (by simp [eq, root, pow_right_comm])
  exact ⟨k, fun ζ hζ => (hu ζ hζ).trans
    (pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff ..).1 (hw.symm.trans (powers k))) hζ), mem⟩

end CuspExponent

open CuspExponent in
theorem hasCyclotomicCusps_of_weightsAt {K : Type} [Field K] [NumberField K] {X : Extension K} {p : ℕ}
    [Fact p.Prime] {ι : AlgebraicClosure K →+* PadicAlgCl p} {v : Place K} (hX : X.IsHyperbolic)
    (hp : p ≠ 2) (hv : Induces ι v) (hW : X.WeightsAt v) : HasCyclotomicCusps X ι := by
  obtain ⟨Y, X', -, ⟨F⟩, hX'⟩ := fillingsExist K X hX ⊤
  obtain ⟨w, -, hw⟩ := Strong.exists_induces (ι.comp (Y.τ : AlgebraicClosure Y.L →+* _))
  have above : w.asIdeal.LiesOver v.asIdeal := ⟨Ideal.ext fun x => by
    rw [Ideal.mem_comap, hv.mem_iff, hw.mem_iff, ← Y.τ.commutes]
    rfl⟩
  obtain ⟨R, hR⟩ := (eventually_localGroup ..).1
    (eventually_multiplier hX' hp hw ((fillingsInherit K X hX Y X' F).weights w ⟨v, hW, above⟩))
  refine hasCyclotomicCusps_of_filling F hX hX' ?_
  filter_upwards [continuous_subtype_val.fst.tendsto (1 : localGroup X ι)
    ((Y.R.isOpen.isOpenMap_subtype_val _ (R.comap F.map F.continuous).isOpen).mem_nhds
      ⟨(1 : Y.R), (R.comap F.map F.continuous).one_mem, rfl⟩)]
  rintro z ⟨(r : Y.R), hr, eq⟩
  refine ⟨r, eq, hR ⟨(F.map r, z.1.2), fun y => ?_⟩ hr⟩
  change ι (Y.τ (X'.proj (F.map r) y)) = _
  rw [F.proj_map, Y.proj_apply]
  exact (congrArg (fun e => ι (X.proj e _)) eq).trans (z.2 _)

theorem cuspsCyclotomic : CuspsCyclotomic :=
  fun _ _ _ _ _ _ _ _ hX hp hv _ => hasCyclotomicCusps_of_weightsAt hX hp hv

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
