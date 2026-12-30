import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorFiniteness
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part01
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Conductors
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalKummerFiniteness

open Topology NumberField

namespace ArtinSoluble.X.Fr.FinSub
open LocalCorrespondence LocalCorrespondence.LF MulAction

variable {x : LF}

theorem exists_root (Φ : x.W) (hΦ : deg Φ ≠ 0) {m : ℕ} (m0 : 0 < m) : ∃ ζ : x.Kb, ∀ w : x.W, w.1.1 ζ = ζ → (m : ℤ) ∣ deg w := by
  have q1 : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v
  have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F x.K).injective
  have : NeZero (x.q ^ m - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow m0.ne' q1)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot x.Kb (x.q ^ m - 1)
  have fix : ∀ d, ζ ^ x.q ^ d = ζ ↔ m ∣ d := fun d => by
    have one := fun d => Nat.one_le_pow d x.q (by omega)
    rw [← Nat.sub_add_cancel (one d), pow_succ, mul_eq_right₀ (hζ.ne_zero this.1), hζ.pow_eq_one_iff_dvd, ← Nat.gcd_eq_left_iff_dvd,
      Nat.pow_sub_one_gcd_pow_sub_one, tsub_left_inj (one _) (one _), Nat.pow_right_inj q1, Nat.gcd_eq_left_iff_dvd]
  obtain ⟨φ, hφ⟩ : ∃ φ : x.Kb ≃ₐ[x.K] x.Kb, ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → φ ζ = ζ ^ x.q := by
    by_contra n
    have : x.W ≤ (MonoidHom.snd _ _).ker := (Subgroup.closure_le _).2 fun w h => (n ⟨w.1, h.2⟩).elim
    exact hΦ (this Φ.2)
  have act : ∀ w ∈ x.W, ∀ z, z ^ x.q ^ m = z → w.1 z = (φ ^ w.2.toAdd) z := fun w h => by
    induction h using Subgroup.closure_induction with
    | mem w h => intro z e; simp [h.1, h.2 z m m0 e, hφ z m m0 e]
    | one => simp
    | mul a b _ _ ha hb => intro z e; simp [zpow_add, ← hb z e, ← ha (b.1 z) (by rw [← map_pow, e])]
    | inv a _ ha => intro z e; simpa [AlgEquiv.eq_symm_apply] using (ha (a.1⁻¹ z) (by rw [← map_pow, e])).symm
  have pow : ∀ d : ℕ, (φ ^ d) ζ = ζ ^ x.q ^ d := fun d => by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ, AlgEquiv.mul_apply, hφ ζ m m0 ((fix m).2 dvd_rfl), map_pow, ih, ← pow_mul, pow_succ]
  exact ⟨ζ, fun w e => (Int.natCast_dvd_natCast.2 ((fix _).1 ((pow _).symm.trans (pow_period_smul φ ζ)))).trans
    (zpow_smul_eq_iff_period_dvd.1 ((act w w.2 ζ ((fix m).2 dvd_rfl)).symm.trans e))⟩

noncomputable def toG (M : LocalFieldModel x) : x.W →* CharactersWithLocalConditions.G := M.pt.W.subtype.comp M.θ.toMonoidHom

theorem exists_open (M : LocalFieldModel x) (H : Subgroup x.W) (o : IsOpen (H : Set x.W)) (i : 0 < H.index) :
    ∃ U : Subgroup CharactersWithLocalConditions.G, IsOpen (U : Set CharactersWithLocalConditions.G) ∧ U.comap (toG M) = H := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : x.W, deg Φ = -1 := ⟨M.θ.symm ⟨_, (WeilDeligneTheory.weil.phi M.pt).1⟩, by rw [← M.deg, M.θ.apply_symm_apply]; exact (WeilDeligneTheory.weil.phi M.pt).2.1⟩
  have nb : ∀ s ∈ 𝓝 (1 : x.Kb ≃ₐ[x.K] x.Kb), ∃ N : OpenNormalSubgroup CharactersWithLocalConditions.G, ∀ w, toG M w ∈ N.toSubgroup → w.1.1 ∈ s := fun s h => by
    obtain ⟨L, fd, le⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h
    obtain ⟨β, rfl⟩ := (by first | exact LocalCorrespondence.cof | exact LocalCorrespondence.Fin0.cof : COF) x M.ι L fd
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := CharactersWithLocalConditions.G) (stabilizer_isOpen_of_isIntegral β) (one_mem _)
    refine ⟨N, fun w m => le ((IntermediateField.le_iff_le (stabilizer (x.Kb ≃ₐ[x.K] x.Kb) (M.ι β)) _).1
      ((IntermediateField.adjoin_simple_le_iff (α := M.ι β)).2 fun g => g.2) ?_)⟩
    exact (M.eq w β).symm.trans (congrArg M.ι (hN m))
  obtain ⟨t, ot, e⟩ := isOpen_induced_iff.1 o
  obtain ⟨N, hN⟩ := nb _ ((ot.preimage (Continuous.prodMk_left 1)).mem_nhds (e.ge H.one_mem))
  obtain ⟨a, a0, -, ha⟩ := Subgroup.exists_pow_mem_of_index_ne_zero i.ne' Φ
  obtain ⟨ζ, hζ⟩ := exists_root Φ (by omega) (Nat.mul_pos a0 (Nat.pos_of_ne_zero N.toSubgroup.index_ne_zero_of_finite))
  obtain ⟨N', hN'⟩ := nb _ ((stabilizer_isOpen_of_isIntegral (K := x.K) ζ).mem_nhds (one_mem _))
  have le : ∀ w, toG M w ∈ N.toSubgroup ⊓ N'.toSubgroup → w ∈ H := fun w m => by
    obtain ⟨k, hk⟩ := hζ w (hN' w m.2)
    refine (mul_mem_cancel_right (zpow_mem (pow_mem ha N.toSubgroup.index) k)).1 (e.le ?_)
    have := hN (w * ((Φ ^ a) ^ N.toSubgroup.index) ^ k) (by
      rw [map_mul, map_zpow, map_pow]; exact Subgroup.mul_mem _ m.1 (zpow_mem (N.toSubgroup.pow_index_mem _) _))
    have d : (w * ((Φ ^ a) ^ N.toSubgroup.index) ^ k).1.2 = 1 := Multiplicative.toAdd.injective (by
      unfold LF.deg at hk hΦ; simp [hk, hΦ]; ring)
    rwa [← d] at this
  refine ⟨H.map (toG M) ⊔ N.toSubgroup ⊓ N'.toSubgroup, Subgroup.isOpen_mono le_sup_right (N.isOpen.inter N'.isOpen),
    le_antisymm (fun w m => ?_) (Subgroup.map_le_iff_le_comap.1 le_sup_left)⟩
  obtain ⟨_, ⟨h, mh, rfl⟩, n, mn, e⟩ := Subgroup.mem_sup_of_normal_right.1 (Subgroup.mem_comap.1 m)
  exact (mul_mem_cancel_left (H.inv_mem mh)).1 (le _ (by rwa [map_mul, map_inv, ← e, inv_mul_cancel_left]))

theorem exists_field {U : Subgroup CharactersWithLocalConditions.G} (o : IsOpen (U : Set CharactersWithLocalConditions.G)) : ∃ N : CharactersWithLocalConditions.Fld, FiniteDimensional ℚ N ∧ N.fixingSubgroup = U :=
  have e := InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen o⟩
  ⟨_, (InfiniteGalois.isOpen_iff_finite _).1 (by rw [e]; exact o), e⟩

theorem exists_least (x : WeilDeligneTheory.Pt) (J : ℕ) : ∃ N : CharactersWithLocalConditions.Fld, FiniteDimensional ℚ N ∧
    ∀ U : Subgroup CharactersWithLocalConditions.G, IsOpen (U : Set CharactersWithLocalConditions.G) → U.relIndex x.W ≤ J → x.D ⊓ N.fixingSubgroup ≤ U := by
  classical
  obtain ⟨N, fd, H⟩ := Classicality.locFin_holds x.k x.P J.factorial x.max
  refine ⟨N, fd, fun U o le g m => ?_⟩
  have := U.quotient_finite_of_isOpen o
  have := U.finiteIndex_of_finite_quotient
  obtain ⟨L, fL, eL⟩ := exists_field (U.normalCore.isOpen_of_isClosed_of_finiteIndex (U.normalCore_isClosed (U.isClosed_of_isOpen o)))
  have card := Nat.card_le_card_of_surjective (Subgroup.quotientSubgroupOfEmbeddingOfLE U (WeilDeligneTheory.weil.le x).2) (QuotientGroup.forall_mk.2 fun d =>
    let ⟨w, a, b⟩ := WeilDeligneTheory.weil.dense x L fL d d.2; ⟨(⟨w, a⟩ : x.W), QuotientGroup.eq.2 (U.normalCore_le (eL.le b))⟩)
  obtain ⟨f, hf⟩ : ∃ f : CharactersWithLocalConditions.G → _, ∀ g (h : g ∈ x.D), f g = toPermHom x.D (x.D ⧸ U.subgroupOf x.D) ⟨g, h⟩ :=
    ⟨fun g => if h : g ∈ x.D then toPermHom x.D _ ⟨g, h⟩ else 1, fun _ h => dif_pos h⟩
  have := H _ f (Nat.card_perm.trans_le (Nat.factorial_le (card.trans le)))
    (fun a ma b mb => by rw [hf a ma, hf b mb, ← map_mul]; exact hf _ _)
    ⟨L, fL, fun a ma k => (hf a ma).trans (Equiv.ext (QuotientGroup.forall_mk.2 fun d => .symm (QuotientGroup.eq.2 (by
      simpa [Subgroup.mem_subgroupOf, mul_assoc] using eL.le k d.1⁻¹))))⟩ g m
  rw [hf g m.1, ← MonoidHom.mem_ker, ← Subgroup.normalCore_eq_ker] at this
  exact (U.subgroupOf x.D).normalCore_le this

end FinSub
open FinSub

theorem FinSub_holds : ArtinGalois.WeilRepBoundedConductorFiniteness.FinSub := fun x J => by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  have idx : ∀ U : Subgroup CharactersWithLocalConditions.G, (U.comap (toG M)).index = U.relIndex M.pt.W := fun U =>
    (U.subgroupOf M.pt.W).index_comap_of_surjective (f := M.θ.toMonoidHom) M.θ.surjective
  refine ⟨?_, fun H o i => ?_⟩
  · obtain ⟨N, _, h⟩ := exists_least M.pt J
    have := Subgroup.quotient_finite_of_isOpen _ N.fixingSubgroup_isOpen
    let q : x.W → CharactersWithLocalConditions.G ⧸ N.fixingSubgroup := fun w => toG M w
    refine ((Set.finite_range (Set.preimage q)).preimage SetLike.coe_injective.injOn).subset fun H ⟨o, i, le⟩ =>
      ⟨q '' H, (Set.subset_preimage_image _ _).antisymm' fun w ⟨v, m, e⟩ => (mul_mem_cancel_left (H.inv_mem m)).1 ?_⟩
    obtain ⟨U, oU, rfl⟩ := exists_open M H o i
    have e := QuotientGroup.eq.1 e
    rw [← map_inv, ← map_mul] at e
    exact h U oU (idx U ▸ le) ⟨(WeilDeligneTheory.weil.le _).2 (M.θ _).2, e⟩
  obtain ⟨U, oU, rfl⟩ := exists_open M H o i
  obtain ⟨N, _, rfl⟩ := exists_field oU
  have := M.pt.fd
  have := M.pt.max
  obtain ⟨z, le, k⟩ : ∃ z, M.pt.IsLocalExtension z ∧ z.k = M.pt.k ⊔ N := by
    have fd := IntermediateField.finiteDimensional_sup M.pt.k N
    have le : M.pt.k ≤ M.pt.k ⊔ N := le_sup_left
    generalize M.pt.k ⊔ N = L at fd le
    have : NumberField L := {}
    have mx : (M.pt.P.under (𝓞 L)).IsMaximal := inferInstance
    exact ⟨⟨L, fd, ⟨_, mx.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField mx (RingOfIntegers.not_isField L)⟩, M.pt.P, M.pt.max, rfl⟩, ⟨le, rfl⟩, rfl⟩
  have eW : z.W = M.pt.W ⊓ N.fixingSubgroup := by
    rw [(WeilDeligneTheory.weil.sub _ _ le).1, k, CharactersWithLocalConditions.Gal, IntermediateField.fixingSubgroup_sup, ← inf_assoc]
    exact congrArg (· ⊓ _) (WeilDeligneTheory.weil.sub M.pt M.pt ⟨le_rfl, rfl⟩).1.symm
  obtain ⟨e, pre⟩ := LocalCorrespondence.Fin0.up x M.pt M.c M.ι z M.pre le
  obtain ⟨-, d, -, im⟩ := LocalCorrespondence.Fin0.exc WeilDeligneDictionary.Fin1.ovFact x _ e M (pre.toModel₂ LocalCorrespondence.Fin0.dw3) le fun _ => rfl
  refine ⟨_, e, d.trans (by rw [idx, ← Subgroup.inf_relIndex_left _ N.fixingSubgroup, ← eW]; rfl), fun w => ?_⟩
  simp only [im]
  exact ⟨fun m => ((pre.toModel₂ LocalCorrespondence.Fin0.dw3).θ.surjective ⟨_, eW.ge ⟨(M.θ w).2, m⟩⟩).imp fun _ h => by rw [h],
    fun ⟨w', h⟩ => (eW.le (show (M.θ w).1 ∈ z.W from h ▸ Subtype.prop _)).2⟩

theorem NFinSub_holds : ArtinGalois.WeilRepBoundedConductorFiniteness.NFinSub := fun _ _ => FinSub_holds

end ArtinSoluble.X.Fr
