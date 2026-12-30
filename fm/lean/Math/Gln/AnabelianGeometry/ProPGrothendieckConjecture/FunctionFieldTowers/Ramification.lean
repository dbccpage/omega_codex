import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.PlaceOrbits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RiemannHurwitz.UnramifiedOutside

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField

theorem ram_count {G ι A : Type} [Group G] (V : Subgroup G) [V.Normal] [V.FiniteIndex] [Finite ι] (x : ι → G) (d : ℕ)
    (hx : ∀ i, ∀ j j' : Fin (d + 1), x i ^ (j' : ℕ) * (x i ^ (j : ℕ))⁻¹ ∈ V → j = j') (c : A → ι) (f : A → G)
    (h : ∀ (s t : A) (j j' : ℕ), c s = c t → f t * x (c s) ^ j' * (f s * x (c s) ^ j)⁻¹ ∈ V → s = t) :
    Nat.card A * (d + 1) ≤ Nat.card ι * V.index := by
  have hinj : Function.Injective (fun u : A × Fin (d + 1) =>
      ((c u.1, ((f u.1 * x (c u.1) ^ (u.2 : ℕ) : G) : G ⧸ V)) : ι × (G ⧸ V))) := by
    rintro ⟨s, j⟩ ⟨t, j'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    rw [QuotientGroup.eq, ← e1] at e2
    have e3 := (inferInstance : V.Normal).mem_comm e2
    obtain rfl := h s t j j' e1 e3
    have e4 := (inferInstance : V.Normal).conj_mem _ e3 (f s)⁻¹
    have : j = j' := hx (c s) j j' (by convert e4 using 1; group)
    rw [this]
  have := Nat.card_le_card_of_injective _ hinj
  simpa [Nat.card_prod, Subgroup.index] using this

theorem ram_open {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [Finite ι] (x : ι → G) (hx : ∀ i, ¬ IsOfFinOrder (x i)) (d : ℕ) (N : Subgroup G)
    (hN : IsOpen (N : Set G)) : ∃ V : Subgroup G, IsOpen (V : Set G) ∧ V.Normal ∧ V ≤ N ∧
      ∀ i, ∀ j j' : Fin (d + 1), x i ^ (j' : ℕ) * (x i ^ (j : ℕ))⁻¹ ∈ V → j = j' := by
  let B : Set G := Set.range (fun u : ι × Fin (d + 1) × Fin (d + 1) =>
    x u.1 ^ (u.2.2 : ℕ) * (x u.1 ^ (u.2.1 : ℕ))⁻¹) \ {1}
  have hB : B.Finite := (Set.finite_range _).sdiff
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (N : Set G) ∩ Bᶜ)
    (hN.inter hB.isClosed.isOpen_compl) ⟨N.one_mem, fun h => h.2 rfl⟩
  refine ⟨V.toSubgroup, V.isOpen, inferInstance, fun y hy => (hV hy).1, fun i j j' h => ?_⟩
  have h1 : x i ^ (j' : ℕ) * (x i ^ (j : ℕ))⁻¹ = 1 := by
    by_contra h2
    exact (hV h).2 ⟨⟨(i, j, j'), rfl⟩, h2⟩
  rw [mul_inv_eq_one] at h1
  exact Fin.ext ((injective_pow_iff_not_isOfFinOrder.2 (hx i)) h1).symm

section
variable {k G KK : Type} [Field k] [Group G] [Field KK] [Algebra k KK] {af : G →* RingAut KK}
theorem ram_mul {f f' : G} {O O' O'' : Place k KK} (h : ProfiniteSurfaceGroupLocal.MapsPlaceTo af f O O') (h' : ProfiniteSurfaceGroupLocal.MapsPlaceTo af f' O' O'') :
    ProfiniteSurfaceGroupLocal.MapsPlaceTo af (f' * f) O O'' := fun z => by
  rw [h z, h' _, map_mul]; rfl
theorem ram_inv {f : G} {O O' : Place k KK} (h : ProfiniteSurfaceGroupLocal.MapsPlaceTo af f O O') : ProfiniteSurfaceGroupLocal.MapsPlaceTo af f⁻¹ O' O := fun z => by
  have e : af f (af f⁻¹ z) = z := by
    have : af f * af f⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact congrArg (fun t : RingAut KK => t z) this
  rw [h (af f⁻¹ z), e]
theorem ram_pow {f : G} {O : Place k KK} (h : ProfiniteSurfaceGroupLocal.MapsPlaceTo af f O O) (n : ℕ) : ProfiniteSurfaceGroupLocal.MapsPlaceTo af (f ^ n) O O := by
  induction n with
  | zero => intro z; rw [pow_zero, map_one]; rfl
  | succ n ih => rw [pow_succ]; exact ram_mul h ih
end

theorem ram_arith {g g0 g' m d s : ℕ} (hg : 2 ≤ g) (hm : m ≠ 0) (h1 : g' ≤ m * (g - 1) + 1) (h2 : 2 * g ≤ 2 * g0 + (d - 1))
    (h3 : 2 * (g' : ℤ) - 2 + s = m * (2 * (g0 : ℤ) - 2 + d)) (h4 : s * (d + 1) ≤ d * m) : d = 0 ∧ g0 = g := by
  obtain ⟨g, rfl⟩ : ∃ g1, g = g1 + 1 := ⟨g - 1, by omega⟩
  have hm' : 0 < m := Nat.pos_of_ne_zero hm
  rw [Nat.add_sub_cancel] at h1
  have hs : s < m := by
    by_contra hc
    have := Nat.mul_le_mul_right (d + 1) (not_lt.1 hc)
    nlinarith
  have h5 : 2 * (g0 : ℤ) - 2 + d < 2 * g + 1 := by
    have h1' : (g' : ℤ) ≤ m * g + 1 := by exact_mod_cast h1
    have hs' : (s : ℤ) < m := by exact_mod_cast hs
    have hm'' : (0 : ℤ) < m := by exact_mod_cast hm'
    apply lt_of_mul_lt_mul_left _ hm''.le
    nlinarith
  omega

variable (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))

theorem ram_of (hGN : GenusBasicProperties k) (hGA : TowerGaloisCorrespondence k Q) (hTF : SurfaceGroupTorsionFree₂ p Q a b) (hRK : SurfaceTowerKummerProperty p k Q a b) : LowGenusTowerIsFull p k Q a b := by
  classical
  intro hS T ⟨N, hN, hlow⟩
  obtain ⟨g0, hg0⟩ := T.curveCondition
  obtain ⟨S0, hS0⟩ := T.ram
  have hfx := (hGA T).1
  let j : fx k T.af ⊤ →ₐ[k] T.KK := (fx k T.af ⊤).val
  have hj : ProfiniteSurfaceGroupLocal.Fix T.af j := fun z =>
    ⟨fun h => ⟨⟨z, (hfx ⊤ z).2 fun d _ => h d⟩, rfl⟩, by
      rintro ⟨m, rfl⟩ f
      exact (hfx ⊤ _).1 m.2 f trivial⟩
  obtain ⟨-, hdn, horb⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ Q T.KK T.af j T.lin hj
  choose dn hdn using hdn
  let R : Place k (fx k T.af ⊤) → Prop := fun W => ∃ (O : Place k T.KK) (x : Q),
    O.1.comap (j : _ →+* T.KK) = W.1 ∧ x ≠ 1 ∧ ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af x O O
  let S : Finset (Place k (fx k T.af ⊤)) := (S0.image dn).filter R
  have hSR : ∀ W, W ∈ S ↔ R W := fun W => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => by
    refine Finset.mem_filter.2 ⟨?_, h⟩
    obtain ⟨O, x, e, hx, hO⟩ := h
    obtain ⟨O0, h0, f, hf⟩ := hS0 O x hx hO
    refine Finset.mem_image.2 ⟨O0, h0, Subtype.ext ?_⟩
    rw [← hdn O0, ← e]
    exact (horb _ _).2 ⟨f, hf⟩⟩
  have hch : ∀ W : S, R W := fun W => (hSR _).1 W.2
  choose up x hup hx1 hxm using hch
  have hrk := hRK hS T g0 (Finset.univ.image up) hg0 (fun O d hd hO => by
    have hm : dn O ∈ S := (hSR _).2 ⟨O, d, hdn O, hd, hO⟩
    refine ⟨up ⟨_, hm⟩, Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, (horb _ _).1 ?_⟩
    rw [hup, hdn])
  have hcard : (Finset.univ.image up).card ≤ S.card := Finset.card_image_le.trans (by simp)
  obtain ⟨V, hVo, hVn, hVN, hVx⟩ := ram_open x (fun W h => hx1 W (hTF hS _ h)) S.card N hN
  obtain ⟨n, hn, hGn⟩ := hlow V hVo hVn hVN
  have : Finite (Q ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hVo).isCompact
  have key : S.card = 0 ∧ g0 = g := by
    obtain ⟨i1, i2, i3, e0⟩ := hg0
    obtain ⟨M', _, _, _, _, _, j', i, S', hj', hi, hS', hRH⟩ :=
      ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.riemannHurwitzOpenSubgroup_of_place_orbits ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ Q T.KK T.af j V ⊥ S T.lin hj hVo inferInstance bot_le
        (fun f hf => T.inj (hf.trans (map_one _).symm))
        (fun O W e hW f hf => by
          by_contra h1
          exact hW ((hSR W).2 ⟨O, f, e, h1, hf⟩))
    have hlin : ProfiniteSurfaceGroupLocal.Lin k (T.af.comp V.subtype) :=
      ⟨fun f c => T.lin.1 f c, fun z => (T.lin.2 z).preimage continuous_subtype_val⟩
    obtain ⟨hup', -, horb'⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k M' V T.KK _ j' hlin hj'
    choose up' hup' using hup'
    have hr : j'.fieldRange = fx k T.af V := by
      ext z
      rw [hfx, AlgHom.mem_fieldRange, ← hj' z]
      exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d d.2⟩
    let E : M' ≃ₐ[k] fx k T.af V := (AlgEquiv.ofInjectiveField j').trans (IntermediateField.equivOfEq hr)
    have hgen : n = FunctionFieldAdelesRiemannRoch.gen k M' :=
      ((hGN M' _ _ ⟨_, inferInstance, inferInstance, rfl⟩).1 (RingEquiv.refl k) E.toRingEquiv
        (fun c => E.commutes c) n).1 hGn
    have hc : ∀ s : S', ∃ (W : S) (f : Q), ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f (up W) (up' s) := fun s => by
      obtain ⟨W, hW, e⟩ := (hS' s).1 s.2
      refine ⟨⟨W, hW⟩, (horb _ _).1 ?_⟩
      rw [hup, ← e, ← hup']
      ext m
      simp only [ValuationSubring.mem_comap, RingHom.coe_coe, hi]
    choose c f hf using hc
    have hcnt := ram_count V x S.card hVx c f (fun s t u u' e hv => by
      have h2 := hf t
      rw [← e] at h2
      have h3 := ram_mul (ram_inv (ram_mul (ram_pow (hxm _) u) (hf s))) (ram_mul (ram_pow (hxm _) u') h2)
      have h4 := (horb' (up' s) (up' t)).2 ⟨⟨_, hv⟩, h3⟩
      rw [hup', hup'] at h4
      exact Subtype.ext (Subtype.ext h4))
    rw [Nat.card_eq_finsetCard, Nat.card_eq_finsetCard] at hcnt
    rw [← hgen, e0] at hRH
    exact ram_arith hS.2.2.1 Subgroup.FiniteIndex.index_ne_zero hn (by omega) hRH hcnt
  refine ⟨key.2 ▸ hg0, fun O d hO => ?_⟩
  by_contra hd
  have hm : dn O ∈ S := (hSR _).2 ⟨O, d, hdn O, hd, hO⟩
  rw [Finset.card_eq_zero.1 key.1] at hm
  exact absurd hm (Finset.notMem_empty _)

end ProPGrothendieck
