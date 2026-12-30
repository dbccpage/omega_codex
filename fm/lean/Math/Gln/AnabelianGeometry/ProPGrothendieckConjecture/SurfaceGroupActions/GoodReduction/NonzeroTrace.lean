import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.FaithfulCompactAction

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open scoped Classical
theorem exists_sum_mul_character_ne_zero {S L I : Type} [Monoid S] [Field L] [Fintype I] (φ : I → S →* L) (h : φ.Injective) (c : I → L) (i : I) (hc : c i ≠ 0) :
    ∃ z, ∑ j, c j * φ j z ≠ 0 := by
  by_contra! e
  refine hc (Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom S L).comp φ h) c (funext fun z => ?_) i)
  simpa using e z
theorem exists_resolvent₂ {L G : Type} [Field L] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {af : G →* RingAut L} (hi : Function.Injective af)
    (hO : ∀ z, IsOpen {f | af f z = z}) (χ : G →* Lˣ) (hV : IsOpen (χ.ker : Set G)) (hχ : ∀ d e, af d (χ e) = χ e) : ∃ r ≠ 0, ∀ d, af d r = χ d * r := by
  have : Finite (G ⧸ χ.ker) := Subgroup.quotient_finite_of_isOpen _ hV
  have := Fintype.ofFinite (G ⧸ χ.ker)
  let S : Submonoid L :=
    { carrier := {z | ∀ d ∈ χ.ker, af d z = z}
      mul_mem' := fun ha hb d hd => by rw [map_mul, ha d hd, hb d hd]
      one_mem' := fun d _ => map_one _ }
  obtain ⟨z, hz⟩ := exists_sum_mul_character_ne_zero (fun q : G ⧸ χ.ker => ((af q.out : L →* L)).comp S.subtype) (fun q q' h => by
    obtain ⟨d, hd, e⟩ := exists_mem_closed_subgroup_eq_of_fixes hO χ.ker (χ.ker.isClosed_of_isOpen hV) (af (q.out⁻¹ * q'.out)) fun z hz => by
      have h1 : af q.out z = af q'.out z := DFunLike.congr_fun h ⟨z, hz⟩
      rw [map_mul, RingAut.mul_apply, ← h1, ← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply]
    rw [← q.out_eq, ← q'.out_eq]
    exact QuotientGroup.eq.2 (hi e ▸ hd)) (fun q => (χ q.out⁻¹ : Lˣ)) 1 (Units.ne_zero _)
  refine ⟨_, hz, fun d => ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm d) _ _ fun q => ?_
  obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul χ.ker (d * q.out)
  have e : MulAction.toPerm d q = ((d * q.out : G) : G ⧸ χ.ker) := by
    conv_lhs => rw [← q.out_eq]
    rfl
  have h1 : χ v = 1 := v.2
  show af d (_ * af q.out z) = _ * (_ * af _ z)
  rw [e, hv, map_mul, hχ, map_mul af, map_mul af, RingAut.mul_apply, RingAut.mul_apply, z.2 _ v.2, ← mul_assoc, ← Units.val_mul]
  congr 2
  simp [h1, mul_comm]
theorem exists_trace_ne_zero₂ {L : Type} [Field L] (τ : RingAut L) {r w ζ : L} {n : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (h : (τ ^ n) r = r) (hw : w ≠ 0) (hζ : IsPrimitiveRoot ζ n) (h1 : τ w = ζ * w)
    (h2 : τ ζ = ζ) : ∃ m : ℕ, ∑ i ∈ Finset.range n, (τ ^ i) (w ^ m * r) ≠ 0 ∧ (τ ^ n) (w ^ m * r) = w ^ m * r := by
  have h3 : ∀ i : ℕ, (τ ^ i) w = ζ ^ i * w := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', RingAut.mul_apply, ih, map_mul, map_pow, h1, h2]; ring
  obtain ⟨m, hm⟩ := exists_sum_mul_character_ne_zero (fun i : Fin n => powersHom L (ζ ^ i.1)) (fun i j e => Fin.ext (hζ.pow_inj i.2 j.2 ((powersHom L).injective e)))
    (fun i => (τ ^ i.1) r) ⟨0, Nat.pos_of_ne_zero hn⟩ (by simpa using hr)
  refine ⟨m.toAdd, fun e => mul_ne_zero hm (pow_ne_zero m.toAdd hw) ?_, by rw [map_mul, map_pow, h3, h, hζ.pow_eq_one, one_mul]⟩
  rw [← e, Finset.sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [powersHom_apply, map_mul, map_pow, h3]; ring
theorem fixedResolvent_of_inertiaGeneratorPowers : InertiaGeneratorPowers → FixedResolvent := by
  intro dk p _ Y k _ _ _ T _ k₀ _ _ _ O π _ hπ _ σ ν τ N χ hD ho hl hχ
  have hk := (dk k k₀ O π hπ σ ν hD).2
  have : CompactSpace N.toSubgroup := isCompact_iff_compactSpace.1 N.isClosed.isCompact
  have : IsTopologicalGroup N := inferInstanceAs (IsTopologicalGroup N.toSubgroup)
  have : CompactSpace N := isCompact_iff_compactSpace.1 N.isClosed.isCompact
  have hV : IsOpen (χ.ker : Set N) := hχ.isOpen_fiber 1
  have : Finite (N ⧸ χ.ker) := Subgroup.quotient_finite_of_isOpen _ hV
  have hs : ∀ d, σ (χ d) = χ d := fun d => (hk χ.ker.index Subgroup.index_ne_zero_of_finite).1 _ (by
    have : χ (d ^ χ.ker.index) = 1 := χ.ker.pow_index_mem d
    rw [← Units.val_pow_eq_pow_val, ← map_pow, this, Units.val_one])
  obtain ⟨r, hr, e⟩ := exists_resolvent₂ (af := T.af.comp N.toSubgroup.subtype) (T.inj.comp Subtype.val_injective)
    (fun z => (T.lin.2 z).preimage continuous_subtype_val) ((Units.map (algebraMap k T.KK : k →* T.KK)).comp χ)
    (Subgroup.isOpen_mono (H₁ := χ.ker) (fun d hd => by
      have : χ d = 1 := hd
      show Units.map _ (χ d) = 1
      rw [this, map_one]) hV) fun d e => T.lin.1 _ _
  replace e : ∀ d : N, T.af d r = algebraMap k _ (χ d) * r := e
  obtain ⟨n, hn, h⟩ := hl r
  obtain ⟨h1, w, hw, hζ⟩ := hk n hn
  obtain ⟨m, hm, h2⟩ := exists_trace_ne_zero₂ τ hn hr h ((map_ne_zero (algebraMap k T.KK)).2 hw) (hζ.map_of_injective (algebraMap k T.KK).injective)
    (by rw [ho.1, ← map_mul, div_mul_cancel₀ _ hw]) (by rw [ho.1, h1 _ hζ.pow_eq_one])
  refine ⟨_, hm, ?_, fun d => ?_⟩
  · have h3 := Finset.sum_range_succ' (fun i => (τ ^ i) (algebraMap k T.KK w ^ m * r)) n
    rw [Finset.sum_range_succ, h2, pow_zero, RingAut.one_apply] at h3
    rw [map_sum, add_right_cancel h3]
    simp only [pow_succ', RingAut.mul_apply]
  · rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    clear hi
    induction i with
    | zero => rw [pow_zero, RingAut.one_apply, map_mul, map_pow, T.lin.1, e]; ring
    | succ i ih =>
      have h4 := ho.2.1 d ((τ ^ i) (algebraMap k T.KK w ^ m * r))
      rw [MulAut.one_apply] at h4
      rw [pow_succ', RingAut.mul_apply, ← h4, ih, map_mul, ho.1, hs]
end ProPGrothendieck.CurveFamilyReduction
