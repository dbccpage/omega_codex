import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Cocycles.Coordinate

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E}
theorem unipotent_map_of_equivariant {O O' : Type} [Group O] [TopologicalSpace O] [Group O'] [TopologicalSpace O'] {κ : E →* MulAut O} {κ' : E →* MulAut O'} (i : O' →ₜ* O) (α : E →* E) (c : Continuous α)
    (g : ∀ y ∈ W.G, α y ∈ W.G) (h : ∀ y x, i (κ' (α y) x) = κ y (i x)) {x : O'} : IsInUnipotentPart W κ' x → IsInUnipotentPart W κ (i x) := by
  rintro ⟨U, k, a⟩
  refine ⟨U.comap α c, k, fun u n m l => Eq.trans (congrArg l ?_) (a (u.map α) (by simpa) (by simpa using fun y b => ⟨(m y b).1, g y (m y b).2⟩) (l.comp i))⟩
  clear n m
  induction u with
  | nil => rfl
  | cons y u ih => simp only [List.foldr_cons, List.map_cons, map_mul, map_inv, ih]; exact congrArg (· * _) (h y _).symm
def kernelModPrimePow (L : ProfiniteLayer W) (n : ℕ) : OpenSubgroup L.O where
  carrier := {x | ∀ k, (p : ℤ_[p]) ^ n ∣ (L.l x).toAdd k}
  one_mem' := by simp
  mul_mem' a b k := by simpa using dvd_add (a k) (b k)
  inv_mem' a k := by simpa using a k
  isOpen' := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun k => ?_
    convert ((isLocallyConstant_toZModPow₉ n).comp_continuous (coordinateHom L.l k).continuous).isOpen_fiber 0 using 3
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]; rfl
theorem exists_Nx_of_normal [Pf E] (n : W.G.Normal) (L : ProfiniteLayer W) (c : ∀ e, Continuous (L.κ e)) (m : ℕ) : ∃ (L' : ProfiniteLayer W) (i : _), L.IsKernelModPrimePow L' i m := by
  have pw (x) : (L.l (x ^ p ^ m)).toAdd = (p : ℤ_[p]) ^ m • (L.l x).toAdd := by rw [map_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
  have st (e x) (h : x ∈ kernelModPrimePow L m) : L.κ e x ∈ kernelModPrimePow L m := by
    choose w hw using h
    obtain ⟨y, hy⟩ := L.onto (ofAdd w)
    have a : L.l ((y ^ p ^ m)⁻¹ * x) = 1 := by
      rw [map_mul, map_inv, inv_mul_eq_one]
      exact (pw y).trans (funext fun k => by rw [hy]; exact (hw k).symm)
    have b : L.l (L.κ e _) = 1 := (L.ker _).2 (unipotent_map_of_equivariant ⟨(L.κ e).toMonoidHom, c e⟩ (MulAut.conj e⁻¹).toMonoidHom (by fun_prop : Continuous fun y : E => e⁻¹ * y * e⁻¹⁻¹) (fun y a => n.conj_mem y a _)
      (fun y x => show L.κ e _ = L.κ y (L.κ e x) by simp) ((L.ker _).1 a))
    rw [map_mul, map_mul, map_inv, map_inv, inv_mul_eq_one, map_pow] at b
    exact fun k => ⟨_, by rw [← b, pw]; rfl⟩
  have pf : Pf (kernelModPrimePow L m) := (surfaceGroupBasicProperties_holds.2.2.2.1 p L.O L.S.pro (kernelModPrimePow L m).toSubgroup).2 (kernelModPrimePow L m).isClosed |>.1
  let κ : E →* MulAut (kernelModPrimePow L m) := .mk' (fun e => ⟨⟨fun x => ⟨L.κ e x, st e _ x.2⟩, fun x => ⟨L.κ e⁻¹ x, st _ _ x.2⟩, fun x => by simp, fun x => by simp⟩, fun x y => Subtype.ext (map_mul _ _ _)⟩)
    fun a b => MulEquiv.ext fun x => Subtype.ext (by simp)
  have kc (e) : Continuous (κ e) := ((c e).comp continuous_subtype_val).subtype_mk _
  let i : kernelModPrimePow L m →ₜ* L.O := ⟨(kernelModPrimePow L m).toSubgroup.subtype, continuous_subtype_val⟩
  obtain ⟨h, T, hT⟩ := finiteOrderExponent_OS_holds p L.h L.O L.S (kernelModPrimePow L m)
  obtain ⟨d, l, l1, l2, l3⟩ := exists_maximal_rank_killing_unipotent W T κ kc
  refine ⟨⟨kernelModPrimePow L m, h, d, T, L.j.comp i, κ, l, L.inj.comp Subtype.val_injective, fun e x => L.act e x, fun e => ?_, ⟨fun x => L.fib.1 x, ?_⟩, l1, l2, L.four.trans (l3 _ (L.l.comp i) (p ^ m) (by simp [(Fact.out : p.Prime).ne_zero])
    (fun x a => (L.ker _).2 (unipotent_map_of_equivariant i (.id E) continuous_id (fun _ a => a) (fun _ _ => rfl) a)) fun v => ?_)⟩, i, fun _ => rfl, fun x => Set.ext_iff.1 (Subtype.range_val (s := (kernelModPrimePow L m : Set L.O))) x⟩
  · obtain ⟨u, a⟩ := MU_holds p h _ T ⟨(κ e).toMonoidHom, kc e⟩
    obtain ⟨ab, -, b, -⟩ := additive_eq_sum_coord_mul_generators L.S
    have o : L.S.om (coordinateHom ab (.inl 0)) (coordinateHom ab (.inr 0)) = 1 := by
      have b1 (k) : ab (L.S.a k) = _ := b (.inl k)
      have b2 (k) : ab (L.S.b k) = _ := b (.inr k)
      show ∑ k, ((ab _).toAdd _ * (ab _).toAdd _ - (ab _).toAdd _ * (ab _).toAdd _) = 1
      simp [b1, b2, Pi.single_apply]
    generalize coordinateHom ab (.inl 0) = s, coordinateHom ab (.inr 0) = t at o
    have a1 : T.om (fun x => s (L.κ e x)) (fun x => t (L.κ e x)) = _ * L.S.om (s ∘ L.κ e) (t ∘ L.κ e) := hT (s.comp ⟨(L.κ e).toMonoidHom, c e⟩) (t.comp ⟨(L.κ e).toMonoidHom, c e⟩)
    have a2 : T.om (fun x => s (L.κ e x)) (fun x => t (L.κ e x)) = u * T.om (fun x => s x) fun x => t x := a.2 (s.comp i) (t.comp i) (·.elim0) (·.elim0)
    rw [a1, hT, (L.ex e).2 _ _ (·.elim0) (·.elim0), o, mul_one, mul_one, mul_comm] at a2
    exact mul_right_cancel₀ (Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite) a2 ▸ a
  · obtain ⟨V, a, b⟩ := (L.j.continuous.isClosedEmbedding L.inj).isInducing.isOpen_iff.1 (kernelModPrimePow L m).isOpen
    filter_upwards [L.fib.2, a.mem_nhds (map_one L.j ▸ b.ge (one_mem (kernelModPrimePow L m)))] with z s t r
    obtain ⟨x, rfl⟩ := s r
    exact ⟨⟨x, b.le t⟩, rfl⟩
  · obtain ⟨y, hy⟩ := L.onto (ofAdd v)
    exact ⟨⟨y ^ p ^ m, fun k => ⟨_, by rw [pw]; rfl⟩⟩, (pw y).trans (by rw [hy]; rfl)⟩
theorem mem_Zs_id_iff_cocycle {O K : Type} [Group O] [TopologicalSpace O] [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] (ψ : O →* K) (z : O → K) : z ∈ CocycleSpan ψ (RingHom.id K) ↔ IsContinuousCocycle₃ ψ z := by
  refine ⟨fun h => Submodule.span_induction (p := fun z _ => IsContinuousCocycle₃ ψ z) (by rintro _ ⟨z, a, rfl⟩; exact a) ⟨continuous_const, by simp⟩ (fun x y _ _ a b => ⟨a.1.add b.1, fun s t => ?_⟩)
    (fun c x _ a => ⟨continuous_const.mul a.1, fun s t => ?_⟩) h, fun h => Submodule.subset_span ⟨z, h, rfl⟩⟩
  · simp only [Pi.add_apply, a.2, b.2]; ring
  · simp only [Pi.smul_apply, a.2, smul_eq_mul]; ring
theorem cocycle_apply_eq_zero_of_invariant {O K M V : Type} [Group O] [TopologicalSpace O] [Field K] [TopologicalSpace K] [IsTopologicalRing K] [AddCommGroup V] [Module K V] {ψ : O →* K} (c : Continuous ψ) {κ : M → O → O}
    (s : SpansCohomologyEndomorphisms ψ (RingHom.id K) κ) (π : (O → K) →ₗ[K] V) (d : 1 < Module.finrank K V) (o : ∀ v, ∃ z, IsContinuousCocycle₃ ψ z ∧ π z = v) (k : ∀ z, IsContinuousCocycle₃ ψ z → (π z = 0 ↔ z ∈ CoboundarySpan ψ (RingHom.id _)))
    {x : O} (x1 : ψ x = 1) (h : ∀ u z, IsContinuousCocycle₃ ψ z → z (κ u x) = z x) (z : O → K) (a : IsContinuousCocycle₃ ψ z) : z x = 0 := by
  have b0 (w) (m : w ∈ CoboundarySpan ψ (RingHom.id K)) : w x = 0 ∧ π w = 0 := by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 m
    exact ⟨by simp [x1], by rw [map_smul, (k (fun x => RingHom.id K (ψ x) - 1) ⟨c.sub continuous_const, fun _ _ => by simp; ring⟩).2 (Submodule.subset_span rfl), smul_zero]⟩
  by_contra n
  obtain ⟨v, hv⟩ : ∃ v, ∀ t : K, t • π z ≠ v := by
    by_contra! H
    exact d.not_ge (finrank_le_one _ H)
  obtain ⟨w, b, rfl⟩ := o v
  obtain ⟨φ, e⟩ := Module.Projective.exists_dual_eq_one K (sub_ne_zero.2 (hv (w x / z x)))
  have m := sub_mem (Submodule.smul_mem _ (w x / z x) ((mem_Zs_id_iff_cocycle ψ z).2 a)) ((mem_Zs_id_iff_cocycle ψ w).2 b)
  obtain ⟨t, r⟩ := s ((φ ∘ₗ π).smulRight z) (fun _ _ => Submodule.smul_mem _ _ ((mem_Zs_id_iff_cocycle ψ z).2 a)) fun y m => by simp [(b0 y m).2]
  have := (b0 _ (r _ m)).1
  rw [← map_smul, ← map_sub] at e
  have z0 : ((w x / z x) • z - w) x = 0 := by simp [n]
  generalize (w x / z x) • z - w = y at *
  simp [e, Finsupp.sum, h _ y ((mem_Zs_id_iff_cocycle ψ y).1 m), z0, n] at this
theorem nextLayerExists_of_hypotheses (fe : UniversalCharacterExists) (hs : HS) (_bu : BU) : NextLayerExists := by
  intro p _ E _ _ _ W p2 ax L
  have c (e) : Continuous (L.κ e) := (fe p E W p2 ax L).1.comp (Continuous.prodMk_right e)
  refine ⟨exists_Nx_of_normal ax.1 L c, fun L' i le => ?_⟩
  have k (e x) : i (L'.κ e x) = L.κ e (i x) := L.inj (by rw [le, L'.act, L.act, le])
  let φ : ℤ_[p] →+* PadicAlgCl p := (algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom
  have φc : Continuous φ := (continuous_algebraMap ℚ_[p] _).comp continuous_subtype_val
  refine ⟨k, fun x a => (L.ker _).2 (unipotent_map_of_equivariant i (.id E) continuous_id (fun _ a => a) k ((L'.ker _).1 a)), fun N f u m z a => funext fun x => ?_, fun N ψ NG f ⟨n, ch⟩ n1 si i1 z a x xl => ?_⟩
  · have o : IsOpen (i.toMonoidHom.range : Set L.O) := Subgroup.isOpen_of_mem_nhds _ (g := 1) (by
      filter_upwards [(map_one L.j ▸ L.j.continuous.tendsto 1 : Tendsto L.j _ (nhds 1)).eventually L'.fib.2] with y b
      exact (b (L.fib.1 y)).imp fun w e => L.inj ((le w).trans e))
    have := Subgroup.quotient_finite_of_isOpen _ o
    obtain ⟨r, r0, -, y, e⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := i.toMonoidHom.range) Subgroup.index_ne_zero_of_finite x
    have pw (x) : z (x ^ r) = r • z x := map_pow (MonoidHom.mk' (fun x => ofAdd (z x)) fun x y => (show z _ = z x + z y by simpa using a.2 x y)) x r
    have e1 : z (i (L'.κ u y)) = z (i y) := congrFun (f u m (z ∘ i) ⟨a.1.comp i.continuous, fun x y => by simpa using a.2 (i x) (i y)⟩) y
    rw [k, show i y = _ from e, map_pow, pw, pw] at e1
    exact nsmul_right_injective r0.ne' e1
  have lc : IsLocallyConstant ψ := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [((kernelModPrimePow L n).isOpen.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp)] with y b
    rw [← mul_inv_cancel_left x y, map_mul, ch _ b, mul_one]
  obtain ⟨⟨U₀, V, _, _, ρ, π, H⟩, -, hs⟩ := hs p E W p2 ax L ψ lc
  have fx (u) (m : u ∈ N) (y) : ψ (L.κ u y) = ψ y := by
    rw [← inv_mul_cancel_right (L.κ u y) y, map_mul, ch, one_mul]
    intro t
    have : (L.l (L.κ u y)).toAdd t = (L.l y).toAdd t := Subtype.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective
      (congrFun (f u m (fun x => φ ((L.l x).toAdd t)) ⟨φc.comp (coordinateHom L.l t).continuous, by simp⟩) y))
    simp [this]
  have ad (z) (a : IsContinuousCocycle₃ ψ z) (x y) : z (i (x * y)) = z (i x) + z (i y) := by rw [map_mul, a.2, i1, one_mul]
  obtain ⟨U, r, un⟩ := (L'.ker x).1 xl
  obtain ⟨ab, -, -, h⟩ := additive_eq_sum_coord_mul_generators L'.S
  replace un (u : List E) (b : u.length = r) (m : ∀ y ∈ u, y ∈ N ⊓ U) (z) (a : IsContinuousCocycle₃ ψ z) : z (i (u.foldr (fun y z => L'.κ y z * z⁻¹) x)) = 0 :=
    (h _ φ (z ∘ i) φc (a.1.comp i.continuous) (ad z a) _).trans (Finset.sum_eq_zero fun t _ => by
      rw [show (ab _).toAdd t = 0 from un u b (fun y s => ⟨(m y s).2, NG (m y s).1⟩) (coordinateHom ab t), map_zero, zero_mul])
  induction r with
  | zero => exact un [] rfl (by simp) z a
  | succ r ih =>
    refine ih fun u b m => cocycle_apply_eq_zero_of_invariant lc.continuous (si U) π (by rw [(hs _ V ρ π H).2.1 n1]; omega) H.2.2.1 (fun z a => (H.2.2.2 z a).1) (i1 _) fun y z a => ?_
    have := un (y :: u) (by simp [b]) (List.forall_mem_cons.2 ⟨y.2, m⟩) z a
    rw [ProfiniteLayer.k, ← k, ← inv_mul_cancel_right (L'.κ y _) (u.foldr (fun y z => L'.κ y z * z⁻¹) x), ad z a]
    exact (congrArg (· + _) this).trans (zero_add _)
end ProPGrothendieck.MarkedExtensions₂.B
