import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RiemannHurwitz.OpenSubgroupFixedField

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

variable {k : Type} [Field k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {KK : Type} [Field KK] [Algebra k KK] {af : G →* RingAut KK}

theorem action_inv_apply_action (g : G) (z : KK) : af g⁻¹ (af g z) = z := by
  rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

def translatePlace (hk : ∀ (f : G) (s : k), af f (algebraMap k KK s) = algebraMap k KK s) (g : G) (O : Place k KK) :
    Place k KK :=
  ⟨O.1.comap ((af g⁻¹ : KK ≃+* KK) : KK →+* KK), fun c => by
    rw [ValuationSubring.mem_comap]
    exact (congrArg (· ∈ O.1) (hk g⁻¹ c)).mpr (O.2.1 c), fun h => O.2.2 (by
      refine eq_top_iff.2 fun z _ => ?_
      have h1 : af g z ∈ O.1.comap ((af g⁻¹ : KK ≃+* KK) : KK →+* KK) := by
        rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at h1
      have h2 : af g⁻¹ (af g z) = z := action_inv_apply_action g z
      exact h2 ▸ h1)⟩

variable (hk : ∀ (f : G) (s : k), af f (algebraMap k KK s) = algebraMap k KK s)

theorem movesPlace_translatePlace (g : G) (O : Place k KK) : MapsPlaceTo af g O (translatePlace hk g O) := fun z => by
  show z ∈ O.1 ↔ af g⁻¹ (af g z) ∈ O.1
  rw [action_inv_apply_action]

theorem movesPlace_mul {f f' : G} {O O' O'' : Place k KK} (h : MapsPlaceTo af f O O') (h' : MapsPlaceTo af f' O' O'') :
    MapsPlaceTo af (f' * f) O O'' := fun z => by
  rw [map_mul, RingAut.mul_apply]
  exact (h z).trans (h' _)

theorem movesPlace_inv {f : G} {O O' : Place k KK} (h : MapsPlaceTo af f O O') : MapsPlaceTo af f⁻¹ O' O := fun z => by
  have := h (af f⁻¹ z)
  rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one] at this
  exact this.symm

variable {M : Type} [Field M] [Algebra k M]

theorem tr_over {j : M →ₐ[k] KK} (hfix : Fix af j) (g : G) (O : Place k KK) :
    (translatePlace hk g O).1.comap (j : M →+* KK) = O.1.comap (j : M →+* KK) := by
  ext m
  show af g⁻¹ (j m) ∈ O.1 ↔ j m ∈ O.1
  rw [(hfix (j m)).2 ⟨m, rfl⟩ g⁻¹]

variable [CompactSpace G]

theorem index_le_ncard_places_over (hOrb : Orb_Cut) {B : Type} [Field B] [Algebra k B] (j : M →ₐ[k] KK) (j' : B →ₐ[k] KK)
    (i : M →ₐ[k] B) (hlin : Lin k af) (hfix : Fix af j) (U N : Subgroup G) (hU : IsOpen (U : Set G))
    (hfix' : Fix (af.comp U.subtype) j') (hji : ∀ m : M, j' (i m) = j m) (hN : N.Normal) (hNU : N ≤ U)
    (V : Place k M) (hV : ∀ O : Place k KK, O.1.comap (j : M →+* KK) = V.1 → ∀ f : G, MapsPlaceTo af f O O → f ∈ N)
    (hfin : {V' : Place k B | V'.1.comap (i : M →+* B) = V.1}.Finite) :
    U.index ≤ {V' : Place k B | V'.1.comap (i : M →+* B) = V.1}.ncard := by
  classical
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen U hU).isCompact
  have hlinU : Lin k (af.comp U.subtype) :=
    ⟨fun f c => hlin.1 f c, fun z => (hlin.2 z).preimage continuous_subtype_val⟩
  obtain ⟨O, hO⟩ := (hOrb k M G KK af j hlin hfix).1 V
  obtain ⟨-, c2, c3⟩ := hOrb k B U KK (af.comp U.subtype) j' hlinU hfix'
  choose res hres using c2
  have hjj : (j' : B →+* KK).comp (i : M →+* B) = (j : M →+* KK) := RingHom.ext hji
  have hover : ∀ g : G, (res (translatePlace hlin.1 g O)).1.comap (i : M →+* B) = V.1 := fun g => by
    rw [← hres, ValuationSubring.comap_comap, hjj, tr_over hlin.1 hfix, hO]
  let Φ : G ⧸ U → {V' : Place k B | V'.1.comap (i : M →+* B) = V.1} := fun q =>
    ⟨res (translatePlace hlin.1 (q.out)⁻¹ O), hover _⟩
  have hinj : Function.Injective Φ := by
    intro q q' h
    have h1 : (res (translatePlace hlin.1 (q.out)⁻¹ O)).1 = (res (translatePlace hlin.1 (q'.out)⁻¹ O)).1 :=
      congrArg (fun x : {V' : Place k B | V'.1.comap (i : M →+* B) = V.1} => (x.1).1) h
    rw [← hres, ← hres] at h1
    obtain ⟨u, hu⟩ := (c3 _ _).1 h1
    have hu' : MapsPlaceTo af (u : G) (translatePlace hlin.1 (q.out)⁻¹ O) (translatePlace hlin.1 (q'.out)⁻¹ O) := hu
    have h2 := movesPlace_mul (movesPlace_mul (movesPlace_translatePlace hlin.1 (q.out)⁻¹ O) hu') (movesPlace_inv (movesPlace_translatePlace hlin.1 (q'.out)⁻¹ O))
    have h3 := hV O hO _ h2
    rw [inv_inv] at h3
    have h4 := hN.conj_mem _ h3 (q.out)⁻¹
    have h5 : (q.out)⁻¹ * q'.out = (q.out)⁻¹ * (q'.out * ((u : G) * (q.out)⁻¹)) * (q.out)⁻¹⁻¹ * (u : G)⁻¹ := by
      group
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    refine QuotientGroup.eq.2 ?_
    rw [h5]
    exact U.mul_mem (hNU h4) (U.inv_mem u.2)
  haveI := hfin.to_subtype
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective Φ hinj

end

end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
