import Gln.AnabelianGeometry.CoveringTowers.Action.Basic
import Gln.AnabelianGeometry.CoveringTowers.Action.GenericFibre
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Transition
import Gln.AnabelianGeometry.CoveringTowers.Surface.Layers

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

private theorem exists_notMem_smul_mem {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (N : Submodule R M) {q : Ideal R} (hq : q.IsPrime) {x : R} (hx : x ∈ q)
    (h : ∀ v, ∃ t ∉ q, ∃ w, t • v + x • w ∈ N) : ∃ t ∉ q, ∀ v, t • v ∈ N := by
  have hsupp : ⟨q, hq⟩ ∉ Module.support R (QuotSMulTop x (M ⧸ N)) := by
    refine Module.notMem_support_iff'.2 ((Submodule.mkQ_surjective _).forall.2
      (N.mkQ_surjective.forall.2 fun v => ?_))
    obtain ⟨t, ht, w, hw⟩ := h v
    refine ⟨t, ht, (Submodule.Quotient.mk_eq_zero _).2 ⟨N.mkQ (-w), trivial, ?_⟩⟩
    exact ((Submodule.Quotient.eq N).2 (by simpa using hw)).symm
  rw [Module.support_quotSMulTop] at hsupp
  obtain ⟨t, ht, htq⟩ := SetLike.not_le_iff_exists.1 fun h : Module.annihilator R (M ⧸ N) ≤ q =>
    hsupp ⟨Module.mem_support_iff_of_finite.2 h, Set.singleton_subset_iff.2 hx⟩
  exact ⟨t, htq, fun v => (Submodule.Quotient.mk_eq_zero N).1 (Module.mem_annihilator.1 ht (N.mkQ v))⟩

variable {p : ℕ} [Fact p.Prime] {T T₀ : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
  [CommGroup T₀] [TopologicalSpace T₀] [IsTopologicalGroup T₀] {K : Crowell p T} {K₀ : Crowell p T₀}
  {j : T →ₜ* T₀}

omit [IsTopologicalGroup T₀] in
theorem exists_pow_eq_map_add [IsFree p T] [IsFree p T₀] (hj : IsOpen (Set.range j)) :
    ∃ n : ℕ, ∀ a : Iwasawa p T₀, ∃ b c, a ^ p ^ n = Iwasawa.map p j b + p * c := by
  have := IsFree.compactSpace p T
  have := IsFree.compactSpace p T₀
  obtain ⟨n, hn⟩ := (IsFree.eventually_pow_mem (p := p) (hj.mem_nhds ⟨1, map_one j⟩)).exists
  refine ⟨n, fun a => ?_⟩
  induction a using Iwasawa.induction_on with
  | closed =>
    have h : Continuous fun x : Iwasawa p T × Iwasawa p T₀ => Iwasawa.map p j x.1 + p * x.2 := by
      fun_prop
    convert (isCompact_range h).isClosed.preimage (continuous_pow (p ^ n)) using 1
    ext
    simp [eq_comm]
  | of x =>
    obtain ⟨y, hy⟩ := hn x
    exact ⟨Iwasawa.of p y, 0, by simp [hy]⟩
  | add a a' h h' =>
    obtain ⟨b, c, h⟩ := h
    obtain ⟨b', c', h'⟩ := h'
    obtain ⟨d, hd⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) a a' n
    exact ⟨b + b', c + c' + a * a' * d, by rw [hd, h, h', map_add]; ring⟩

theorem exists_smul_mem_of_isGood [IsFree p T] (hj : IsOpen (Set.range j))
    {S : Set (Module.End (Iwasawa p T₀) K₀.module)} (hS : K₀.IsGood S)
    (N : AddSubmonoid (Module.End (Iwasawa p T₀) K₀.module)) (hSN : S ⊆ N)
    (hN : ∀ a, ∀ x ∈ N, Iwasawa.map p j a • x ∈ N) :
    ∃ a : Iwasawa p T₀, a ≠ 0 ∧ ∀ x, a • x ∈ N := by
  have := K₀.isFree
  obtain ⟨-, _, _⟩ := IsFree.profinite p T
  obtain ⟨-, _, _⟩ := IsFree.profinite p T₀
  obtain ⟨n, hn⟩ := exists_pow_eq_map_add (p := p) hj
  have hgood := hS (.span {(p : Iwasawa p T₀)}) inferInstance (Ideal.mem_span_singleton_self _)
    ((Ideal.height_span_singleton_le_one (Iwasawa.prime_p p T₀).not_isUnit).trans (by norm_num)) n
  let := (Iwasawa.map p j).toRingHom.toAlgebra
  let := Module.compHom (Module.End (Iwasawa p T₀) K₀.module) (Iwasawa.map p j).toRingHom
  have hsmul (a : Iwasawa p T) (x : Module.End (Iwasawa p T₀) K₀.module) :
    a • x = Iwasawa.map p j a • x := rfl
  have : IsScalarTower (Iwasawa p T) (Iwasawa p T₀) (Module.End (Iwasawa p T₀) K₀.module) :=
    .of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite (Iwasawa p T) (Iwasawa p T₀) := Iwasawa.finite_map j hj
  have := Module.Finite.trans (R := Iwasawa p T) (Iwasawa p T₀) (Module.End (Iwasawa p T₀) K₀.module)
  let N' : Submodule (Iwasawa p T) (Module.End (Iwasawa p T₀) K₀.module) := ⟨N, hN⟩
  have hle : AddSubgroup.closure {x | ∃ a : Iwasawa p T₀, ∃ y ∈ S, x = a ^ p ^ n • y} ≤
      N'.toAddSubgroup ⊔ (nsmulAddMonoidHom p).range := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨a, y, hy, rfl⟩
    obtain ⟨b, c, h⟩ := hn a
    rw [h, add_smul, mul_smul, Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.add_mem_sup (hN b y (hSN hy)) ⟨c • y, rfl⟩
  obtain ⟨a, ha, h⟩ := exists_notMem_smul_mem N' (x := p)
    (Ideal.comap_isPrime (Iwasawa.map p j) (.span {(p : Iwasawa p T₀)})) (by simp) fun x => by
      obtain ⟨s, hs, x', hx⟩ := hgood x
      obtain ⟨b, c, h⟩ := hn s
      obtain ⟨y, hy, _, ⟨z, rfl⟩, hz⟩ := AddSubgroup.mem_sup.1 (hle hx)
      refine ⟨b, fun hb => hs (Ideal.IsPrime.mem_of_pow_mem inferInstance (p ^ n) ?_),
        c • x + x' - z, ?_⟩
      · rw [h]
        exact add_mem hb (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
      · convert (show y ∈ N' from hy) using 1
        rw [eq_sub_of_add_eq hz, h, hsmul, hsmul, map_natCast, nsmulAddMonoidHom_apply]
        module
  exact ⟨Iwasawa.map p j a, fun h => ha (by simp [h]), h⟩

theorem exists_unit_smul_transition (hrank : K.rank - 2 = j.toMonoidHom.range.index * (K₀.rank - 2))
    {S : Set (Module.End (Iwasawa p T₀) K₀.module)} (hS : K₀.IsGood S) (f f' : K.Transition K₀ j)
    (hf : ∀ s ∈ S, ∀ v, ∃ w, f.hom w = s (f.hom v) ∧ f'.hom w = s (f'.hom v)) :
    ∃ u : Iwasawa p T₀, IsUnit u ∧ ∀ v, f'.hom v = u • f.hom v := by
  have := K.isFree
  have := K₀.isFree
  have := IsFree.compactSpace p T
  have := IsFree.t2Space p T₀
  have := IsFree.isMulTorsionFree p T₀
  have hindex : j.toMonoidHom.range.index ≠ 0 := fun h => by
    have := K.four_le
    rw [h] at hrank
    omega
  have : j.toMonoidHom.range.FiniteIndex := ⟨hindex⟩
  have := Fintype.ofFinite (T₀ ⧸ j.toMonoidHom.range)
  have hj : ∃ x, j x ≠ 1 := by
    obtain ⟨x, hx⟩ := j.toMonoidHom.range.pow_index_mem (K₀.basis ⟨3, K₀.four_le⟩)
    exact ⟨x, fun h => K₀.isBasis.ne_one _ ((pow_eq_one_iff_left hindex).1 (hx.symm.trans h))⟩
  have hker {w w'} (h : f.hom w = f.hom w') : f'.hom w = f'.hom w' :=
    eq_of_transition_eq hj f (t := fun i : T₀ ⧸ j.toMonoidHom.range => i.out)
      (fun i i' y h => by
        rw [← i'.out_eq', ← h, mul_comm]
        exact ((QuotientGroup.mk_mul_of_mem (s := j.toMonoidHom.range) _ ⟨y, rfl⟩).trans
          i.out_eq').symm)
      hrank (φ := (Iwasawa.map p j).toRingHom) (fun _ => .rfl) ⟨f'.hom.toAddHom, f'.semilinear⟩ h
  let N : AddSubmonoid (Module.End (Iwasawa p T₀) K₀.module) :=
    { carrier := {s | ∀ v, ∃ w, f.hom w = s (f.hom v) ∧ f'.hom w = s (f'.hom v)}
      zero_mem' := fun _ => ⟨0, by simp⟩
      add_mem' := fun h h' v => by
        obtain ⟨w, hw⟩ := h v
        obtain ⟨w', hw'⟩ := h' v
        exact ⟨w + w', by simp [hw, hw']⟩ }
  obtain ⟨a, ha, hN⟩ := exists_smul_mem_of_isGood (j := j)
    (j.toMonoidHom.range.isOpen_of_isClosed_of_finiteIndex (isCompact_range j.continuous).isClosed)
    hS N hf fun a s hs v => by
      obtain ⟨w, hw⟩ := hs v
      exact ⟨a • w, by simp [f.semilinear, f'.semilinear, hw]⟩
  obtain ⟨v₀, hv₀⟩ := f.exists_ne_zero
  obtain ⟨l, hl⟩ := DFunLike.ne_iff.1 ((Module.evalEquiv (Iwasawa p T₀) _).map_ne_zero_iff.2 hv₀)
  obtain ⟨u, hu⟩ := f.exists_unit f' (a := l (f.hom v₀)) (b := l (f'.hom v₀)) hl fun v => by
    obtain ⟨w, h₁, h₂⟩ := hN (l (f.hom v₀) • 1) v
    obtain ⟨w', h₁', h₂'⟩ := hN (l.smulRight (f.hom v)) v₀
    exact smul_right_injective _ ha (h₂.symm.trans ((hker (h₁.trans h₁'.symm)).trans h₂'))
  exact ⟨u, u.isUnit, hu⟩

theorem rank_eq_of_abelian {g k : ℕ} {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
    {X : Level p g k G} (h : Standing ρ X) {U U₀ : Cover X} {e : X.group}
    (he : Carries e U.subgroup U₀.subgroup) (hab : Carries e⁻¹ (derived U₀.subgroup 1) U.subgroup)
    (K : Crowell p (Layer U.subgroup)) (K₀ : Crowell p (Layer U₀.subgroup)) :
    K.rank - 2 = (move U.subgroup U₀.subgroup e).toMonoidHom.range.index * (K₀.rank - 2) := by
  have hrank (W : Cover X) (L : Crowell p (Layer W.subgroup)) :
      L.rank - 2 = (2 * g - 2) * W.subgroup.relIndex X.kernel := by
    obtain ⟨x, hx⟩ := W.exists_isBasis (one_le_two.trans h.genus) h.depth
    simp [L.rank_eq_card hx]
  let W := U.subgroup.map (MulAut.conj e).toMonoidHom
  have hW : W ≤ U₀.subgroup := Subgroup.map_le_iff_le_comap.2 he
  have hconj : W.relIndex X.kernel = U.subgroup.relIndex X.kernel := by
    rw [← U.subgroup.relIndex_map_map_of_injective (f := (MulAut.conj e).toMonoidHom) X.kernel
      (MulAut.conj e).injective]
    exact congrArg W.relIndex (Subgroup.Normal.conj_smul_eq_self e X.kernel).symm
  have hrange : (move U.subgroup U₀.subgroup e).toMonoidHom.range =
      (W.subgroupOf U₀.subgroup).map (Layer.mk U₀.subgroup).toMonoidHom := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := Layer.mk_surjective _ x
      exact ⟨⟨_, he x x.2⟩, ⟨x, x.2, rfl⟩, (move_mk he x).symm⟩
    · rintro _ ⟨y, ⟨x, hx, hy⟩, rfl⟩
      exact ⟨Layer.mk _ ⟨x, hx⟩, (move_mk he _).trans (congrArg _ (Subtype.ext hy))⟩
  have hindex : (move U.subgroup U₀.subgroup e).toMonoidHom.range.index = W.relIndex U₀.subgroup := by
    rw [hrange]
    exact Subgroup.index_map_eq _ (Layer.mk_surjective _) fun x hx =>
      ⟨_, hab x (Layer.mk_eq_one_iff.1 hx), by simp [mul_assoc]⟩
  rw [hrank U, hrank U₀, hindex, ← hconj, ← W.relIndex_mul_relIndex _ _ hW U₀.isOpenIn.le,
    mul_left_comm]

end MainClauses.AnabelianReciprocity.Tower.Action
