import Gln.AnabelianGeometry.CoveringTowers.Exponent.Divisor
import Gln.AnabelianGeometry.CoveringTowers.Exponent.Heisenberg
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.FreeModule
import Gln.AnabelianGeometry.CoveringTowers.Traces.Congruence

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exponent

open Matrix Module

variable {p g k : ℕ} [hp : Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

theorem isCyclicShape_of_basis {M T : Type} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup T]
    [Module ℤ_[p] T] {r : ℕ} (u : Basis (Fin 2 ⊕ Fin r × ZMod p) ℤ_[p] M)
    (d : Basis (Fin 2 ⊕ Fin r) ℤ_[p] T) {j : M →ₗ[ℤ_[p]] T} {σ : End ℤ_[p] M}
    (hl : ∀ i, σ (u (.inl i)) = u (.inl i)) (hr : ∀ l i, σ (u (.inr (l, i))) = u (.inr (l, i + 1)))
    (h0 : j (u (.inl 0)) = (p : ℤ_[p]) • d (.inl 0)) (h1 : j (u (.inl 1)) = d (.inl 1))
    (h2 : ∀ l i, j (u (.inr (l, i))) = d (.inr l)) : IsCyclicShape j (σ - 1) := by
  have hfix {x : M} (h : σ x = x) (n : ℕ) : (σ ^ n) x = x := by
    rw [End.pow_apply, Function.iterate_fixed h]
  have hpow (l i) (n : ℕ) : (σ ^ n) (u (.inr (l, i))) = u (.inr (l, i + n)) := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ', ih, hr, add_assoc]
  have hsum (l) (i : ZMod p) : ∑ n, u (.inr (l, i + n)) = ∑ n, u (.inr (l, n)) :=
    Equiv.sum_comp (.addLeft i) fun n => u (.inr (l, n))
  obtain ⟨t, ht⟩ : ∃ t : T →ₗ[ℤ_[p]] M, ∀ i, t (d i) =
      Sum.elim ![u (.inl 0), (p : ℤ_[p]) • u (.inl 1)] (fun l => ∑ i, u (.inr (l, i))) i :=
    ⟨_, d.constr_basis ℕ _⟩
  obtain ⟨s, hs⟩ : ∃ s : T →ₗ[ℤ_[p]] M, ∀ i, s (d i) =
      Sum.elim ![0, u (.inl 1)] (fun l => u (.inr (l, 0))) i := ⟨_, d.constr_basis ℕ _⟩
  have htj : t ∘ₗ j = ∑ n : ZMod p, σ ^ n.val :=
    u.ext (by simp [h0, h1, h2, ht, hfix (hl _), hpow, hsum, Nat.cast_smul_eq_nsmul])
  have hjt : j ∘ₗ t = (p : ℤ_[p]) • .id := d.ext (by simp [h0, h1, h2, ht, Nat.cast_smul_eq_nsmul])
  have hσt : σ ∘ₗ t = t := d.ext (by simp [ht, hl, hr, add_comm _ (1 : ZMod p), hsum])
  have := Free.of_basis u
  have hp0 : (p : ℤ_[p]) ≠ 0 := PadicInt.prime_p.ne_zero
  refine ⟨u.ext (by simp [hfix (hl _), hpow]), fun x hx => ?_, fun x hx hj => ?_,
    fun x => ⟨t x, sub_eq_zero.2 congr($hσt x), congr($hjt x)⟩,
    u (.inl 1), sub_eq_zero.2 (hl 1), fun x hx => ?_⟩
  · have hc : d.coord (.inl 0) ∘ₗ j = (p : ℤ_[p]) • u.coord (.inl 0) := u.ext (by simp [h0, h1, h2])
    have hx0 : u.repr x (.inl 0) = 0 := by simpa [hx, hp0] using congr($hc x)
    have : (LinearMap.range (σ - 1)).mkQ ∘ₗ
        (.id - s ∘ₗ j - (u.coord (.inl 0)).smulRight (u (.inl 0))) = 0 := by
      refine u.ext (Sum.forall.2 ⟨by simp [h0, h1, hs], fun ⟨l, i⟩ =>
        (Submodule.Quotient.mk_eq_zero _).2 ⟨(∑ n ∈ .range i.val, σ ^ n) (u (.inr (l, 0))), ?_⟩⟩)
      rw [← End.mul_apply, mul_geom_sum]
      simp [hpow, h2, hs]
    simpa [hx, hx0] using congr($this x)
  · have := congr($htj x)
    simp only [LinearMap.comp_apply, hj, map_zero, LinearMap.sum_apply, hfix (sub_eq_zero.1 hx),
      Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℤ_[p]] at this
    exact (smul_eq_zero.1 this.symm).resolve_left hp0
  · exact (PadicInt.prime_p (p := p)).not_dvd_one
      ⟨d.repr x (.inl 1), by simpa [h1] using congr(d.repr $hx (.inl 1))⟩

theorem exists_character {T : Type} [CommGroup T] [TopologicalSpace T] [IsFree p T]
    (l : PadicModule p T →ₗ[ℤ_[p]] ℤ_[p]) :
    ∃ χ : T →* PadicAlgCl p, IsOpen (χ.ker : Set T) ∧ (∀ x, χ x ^ p = 1) ∧
      (∀ x y, l (.of p x) = l (.of p y) → χ x = χ y) ∧ ∀ x, χ x = 1 ↔ (p : ℤ_[p]) ∣ l (.of p x) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p
  let χ : T →* PadicAlgCl p :=
    { toFun x := AddChar.zmodChar p hζ.pow_eq_one (l (.of p x)).toZMod
      map_one' := by simp
      map_mul' x y := by simp [AddChar.map_add_eq_mul] }
  have h (x : T) : χ x = 1 ↔ (p : ℤ_[p]) ∣ l (.of p x) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    exact (AddChar.zmodChar_primitive_of_primitive_root p hζ).zmod_char_eq_one_iff p _
  refine ⟨χ, ?_, fun x => ?_, fun x y hxy => by simp [χ, hxy], h⟩
  · have hl := IsModuleTopology.continuous_of_linearMap l
    convert isOpen_lt (hl.comp (PadicModule.of p).continuous).norm (continuous_const (y := 1))
    ext x
    exact (h x).trans (PadicInt.norm_lt_one_iff_dvd _).symm
  · rw [← map_pow, h]
    simp

theorem exists_cover (hk : 2 ≤ k) (l : PadicModule p (Layer X.kernel) →ₗ[ℤ_[p]] ℤ_[p])
    (hl : ∃ x, l x = 1) : ∃ U : Cover X, U.subgroup.relIndex X.kernel = p ∧
      ∀ x : X.kernel, x.1 ∈ U.subgroup ↔ (p : ℤ_[p]) ∣ l (.of p (Layer.mk _ x)) := by
  obtain ⟨χ, hχ, -, -, h⟩ := exists_character l
  let θ : X.kernel →* Multiplicative (ZMod p) :=
    .mk' (fun x => .ofAdd (l (.of p (Layer.mk _ x))).toZMod) (by simp)
  have hθ (x) : x ∈ θ.ker ↔ (p : ℤ_[p]) ∣ l (.of p (Layer.mk _ x)) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    rfl
  have hU : (θ.ker.map X.kernel.subtype).subgroupOf X.kernel = θ.ker :=
    Subgroup.comap_map_eq_self_of_injective X.kernel.subtype_injective _
  refine ⟨⟨θ.ker.map X.kernel.subtype, ⟨Subgroup.map_subtype_le _, ?_⟩, fun x hx => ?_⟩, ?_,
    fun x => (SetLike.ext_iff.1 hU x).trans (hθ x)⟩
  · rw [hU]
    convert hχ.preimage (Layer.mk _).continuous
    exact Set.ext fun x => (hθ x).trans (h _).symm
  · refine ⟨⟨x, (Cover.top X).derived_le hx⟩, (hθ _).2 ?_, rfl⟩
    rw [Layer.mk_eq_one_iff.2 (derived_antitone X.isClosed_kernel (by omega : 1 ≤ k - 1) hx)]
    simp
  · obtain ⟨x, hx⟩ := ((PadicModule.of p).surjective.comp (Layer.mk_surjective _)).exists.1 hl
    rw [Subgroup.relIndex, hU, Subgroup.index_ker, MonoidHom.range_eq_top.2]
    · simp
    · intro y
      refine ⟨x ^ y.toAdd.val, ?_⟩
      simp only [Function.comp_apply] at hx
      simp [θ, hx]

theorem exists_form (h : Standing ρ X) :
    ∃ (ω : LinearMap.BilinForm ℤ_[p] (PadicModule p (Layer X.kernel))) (w w' a b : _), ω.IsAlt ∧
      (∀ v, (∀ t, v ≠ (p : ℤ_[p]) • t) → ∃ a, IsUnit (ω a v)) ∧
      (ω w w' = 1 ∧ ω w a = 0 ∧ ω w' a = 0 ∧ ω w b = 0 ∧ ω a b = 1) ∧
      ∀ A : End ℤ_[p] _, (∀ x y, ω (A x) (A y) = ω x y) →
        ∃ e, PadicModule.map p (Layer.act X.kernel e) = A := by
  obtain ⟨f, hf⟩ := X.exists_layerEquiv h.liesOver
  let B := (IsBasis.of_equiv f).moduleBasis
  rw [← (IsBasis.of_equiv f).equiv_eq (e := f) (by simp)] at hf
  have hB (e x) : B.repr (PadicModule.map p (Layer.act X.kernel e) x) =
      ρ.hom (X.proj e) *ᵥ B.repr x := hf e (fun x => (e.2 x).1) x
  clear_value B
  have hω (x y) : toBilin B (J (Fin g) ℤ_[p]) x y = ∑ i, B.repr x (.inr i) * B.repr y (.inl i) -
      ∑ i, B.repr x (.inl i) * B.repr y (.inr i) := by
    simp [toBilin_apply, J, one_apply, neg_add_eq_sub]
  have := Fin.nontrivial_iff_two_le.2 h.genus
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin g)
  refine ⟨toBilin B (J _ _), B (.inr i), B (.inl i), B (.inr j), B (.inl j),
    fun x => by rw [hω]; simp [mul_comm], fun v hv => ?_,
    by simp only [hω]; simp [Finsupp.single_apply, hij], fun A hA => ?_⟩
  · by_contra! hn
    have (i : Fin g ⊕ Fin g) : (p : ℤ_[p]) ∣ B.repr v i := by
      rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff]
      have := hn (B i.swap)
      rw [hω] at this
      cases i <;> simpa [Finsupp.single_apply] using this
    choose t ht using this
    exact hv (B.equivFun.symm t) (B.equivFun.injective (by
      rw [map_smul, LinearEquiv.apply_symm_apply]; exact funext ht))
  · obtain ⟨γ, hγ⟩ := ρ.full (LinearMap.toMatrix B B A) (SymplecticGroup.mem_iff'.2 <|
      (toBilin B).injective <| by rw [← toBilin_comp B B, toLin_toMatrix]; exact LinearMap.ext₂ hA)
    obtain ⟨e, rfl⟩ := X.proj_surjective γ
    refine ⟨⟨e, Subgroup.subset_normalizer_of_normal (Set.mem_univ e)⟩,
      LinearMap.ext fun x => B.repr.injective (DFunLike.coe_injective ?_)⟩
    rw [hB, hγ, LinearMap.toMatrix_mulVec_repr]

variable (p) in
def layerRep {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (U : Subgroup E)
    [IsFree p (Layer U)] :
    Representation ℤ_[p] (Subgroup.normalizer (U : Set E)) (PadicModule p (Layer U)) where
  toFun e := PadicModule.map p (Layer.act U e)
  map_one' := by rw [Layer.act_one]; rfl
  map_mul' _ _ := by rw [Layer.act_mul]; rfl

variable (X) in
structure DehnTwist where
  cover : Cover X
  deck : cover.normalizer
  twist : cover.normalizer
  loop : Layer cover.subgroup
  base : Point p loop
  deck_loop : Layer.act _ deck loop = loop
  base_deck : ∀ x, base.char (Layer.act _ deck x) = base.char x
  char_twist : ∀ (χ : Point p loop) x, χ.char (Layer.act _ twist x) = χ.char x
  commutator : ∀ᶠ n in large p X.group, ∃ u : cover.subgroup,
    deck * (twist * n) * deck.1⁻¹ = u * (twist * n) ∧ IsPrimitiveRoot (base.char (Layer.mk _ u)) p

theorem nonempty_dehnTwist (h : Standing ρ X) (hk : 2 ≤ k) : Nonempty (DehnTwist X) := by
  obtain ⟨ω, w, w', a, b, hω, hperf, ⟨hw, ha, ha', hb, hab⟩, hfull⟩ := exists_form h
  obtain ⟨U, hidx, hU⟩ := exists_cover hk (ω w) ⟨w', hw⟩
  have hle := U.isOpenIn.le
  obtain ⟨ξ, hξ, r, c, hc⟩ : ∃ (ξ : X.kernel) (hξ : ξ.1 ∈ U.normalizer) (r : ℕ)
      (c : CyclicCover p r (Layer.inclusion hle) (Layer.act _ ⟨ξ, hξ⟩)), ξ.1 ∉ U.subgroup := by
    obtain ⟨ξ, hξ, c, hc⟩ := (X.layerStep (one_le_two.trans h.genus) h.depth).2 U (.top X) hle hidx
    exact ⟨ξ, hξ, _, c, c.notMem_of_down_eq hc⟩
  have hN (e : X.group) : e ∈ Subgroup.normalizer (X.kernel : Set X.group) :=
    Subgroup.subset_normalizer_of_normal (Set.mem_univ e)
  let R : Representation ℤ_[p] X.group _ := (layerRep p X.kernel).comp (.codRestrict (.id _) _ hN)
  have hR (e : X.group) (x : X.kernel) : PadicModule.of p (Layer.mk _ (MulAut.conjNormal e x)) =
      R e (.of p (Layer.mk _ x)) := rfl
  have hRc (x) : Continuous fun e => R e x :=
    (Layer.continuous_act_apply (U := X.kernel) x).comp (continuous_id.subtype_mk hN)
  let H : Subgroup X.group :=
    { carrier := {e | ∀ t, ω w (R e t) = ω w t}
      one_mem' := by simp
      mul_mem' := fun h h' t => by rw [map_mul, End.mul_apply, h, h']
      inv_mem' := fun h t => by rw [← h, R.self_inv_apply] }
  have : CompactSpace H := isCompact_iff_compactSpace.1 <| IsClosed.isCompact <| by
    change IsClosed {e | ∀ t, ω w (R e t) = ω w t}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun t =>
      isClosed_eq ((IsModuleTopology.continuous_of_linearMap (ω w)).comp (hRc t)) continuous_const
  have hcomm {e} (he : e ∈ H) (x : X.kernel) : (x / MulAut.conjNormal e x).1 ∈ U.subgroup := by
    rw [hU, map_div, PadicModule.of_div, hR, map_sub, he, sub_self]
    exact dvd_zero _
  have hH : H ≤ U.normalizer := Subgroup.le_normalizer_iff.2 fun e he x hx =>
    (hU (MulAut.conjNormal e ⟨x, hle hx⟩)).2 (by rw [hR, he]; exact (hU _).1 hx)
  let j := PadicModule.map p (Layer.inclusion hle)
  have hjw (x) : (p : ℤ_[p]) ∣ ω w (j x) := by
    obtain ⟨x, rfl⟩ := Layer.mk_surjective U.subgroup x
    exact (hU ⟨x, hle x.2⟩).1 x.2
  have hj : IsCyclicShape j (PadicModule.map p (Layer.act U.subgroup ⟨ξ, hξ⟩) - 1) := by
    apply isCyclicShape_of_basis c.isBasis_up.moduleBasis c.isBasis_down.moduleBasis <;>
      simp only [j, IsBasis.moduleBasis_apply, PadicModule.map_of, c.deck_inl, c.deck_inr, c.map_zero,
        c.map_one, c.map_inr, PadicModule.of_pow, Nat.cast_smul_eq_nsmul, implies_true]
  obtain ⟨e, z, s, hs, hz, hjz, hT, hM⟩ := exists_transvection (ρ := R.comp H.subtype)
    (α := (layerRep p U.subgroup).comp (Subgroup.inclusion hH)) h.odd hω hperf hw ha ha'
    hb hab hj hjw (IsModuleTopology.continuous_of_linearMap _)
    (fun x => (hRc x).comp continuous_subtype_val)
    (fun x => (Layer.continuous_act_apply (U := U.subgroup) x).comp (continuous_inclusion hH))
    (fun γ => .sub_right (by
      let u : U.normalizer := ⟨_, Subgroup.le_normalizer (hcomm γ.2 ξ)⟩
      have hu : layerRep p U.subgroup u = 1 :=
        congrArg (PadicModule.map p) (Layer.act_of_mem (e := u) (hcomm γ.2 ξ))
      have : u * (Subgroup.inclusion hH γ * ⟨ξ, hξ⟩) = ⟨ξ, hξ⟩ * Subgroup.inclusion hH γ :=
        Subtype.ext (by simp [u, div_eq_mul_inv, mul_assoc])
      have := congrArg (layerRep p U.subgroup) this
      rwa [map_mul, hu, one_mul, map_mul, map_mul] at this) (.one_right _))
    (fun γ x => Layer.inclusion_act hle (hH γ.2) (hN γ) x) fun A hA hAw => by
      obtain ⟨e, rfl⟩ := hfull A hA
      exact ⟨⟨e, fun t => by rw [← hA w t, hAw]; rfl⟩, rfl⟩
  obtain ⟨z, rfl⟩ := (PadicModule.of p).surjective z
  obtain ⟨χ, hχ, hχp, hχeq, hχ1⟩ := exists_character (ω.flip w' ∘ₗ j)
  have hprim (x) (t : ℤ_[p]) (ht : ¬(p : ℤ_[p]) ∣ t) (hx : j (.of p x) = t • w) :
      IsPrimitiveRoot (χ x) p :=
    IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime (hχp x) (by simpa [hχ1, hx, hw] using ht))
  refine ⟨U, ⟨ξ, hξ⟩, ⟨e, hH e.2⟩, z, ⟨χ, hχ, hprim z 1 PadicInt.prime_p.not_dvd_one (by simp [hjz])⟩,
    div_eq_one.1 hz, fun x => hχeq _ _ ?_, fun χ x => ?_, ?_⟩
  · simp only [LinearMap.comp_apply, j, PadicModule.map_of]
    rw [Layer.inclusion_act hle hξ (hN ξ), Layer.act_of_mem (U := X.kernel) (e := ⟨ξ, hN ξ⟩) ξ.2]
    rfl
  · rw [show Layer.act U.subgroup ⟨e, hH e.2⟩ x = x * IsFree.powerMap _ z from hM (.of p x), map_mul,
      χ.apply_powerMap_eq_one_iff.2 ((hjw _).mul_left s), mul_one]
  · filter_upwards [Large.eventually_rep_eq_one R hRc] with n hn
    refine ⟨⟨_, hcomm (mul_mem e.2 (show n ∈ H from fun t => by rw [hn]; rfl)) ξ⟩,
      by simp [div_eq_mul_inv, mul_assoc], hprim _ (-(s * ω w (.of p (Layer.mk _ ξ)))) ?_ ?_⟩
    · rwa [dvd_neg, hs.dvd_mul_left, ← hU]
    · change PadicModule.of p (Layer.mk _ (ξ / MulAut.conjNormal (e * n) ξ)) = _
      rw [map_div, PadicModule.of_div, hR, map_mul, hn, mul_one, show R e _ = _ from hT _]
      module

end MainClauses.AnabelianReciprocity.Tower.Exponent
