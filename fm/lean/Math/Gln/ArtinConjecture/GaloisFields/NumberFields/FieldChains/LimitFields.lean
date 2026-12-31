import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.ChainsOfFields
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.Global
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Ultra
open DworkFamily.St (Fld Gal AbsGaloisRat)
namespace ArtinGaloisProofs.CyclicChainLimitField

variable {p : ℕ} [Fact p.Prime]

theorem mem_gal {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff _ _

theorem isOpen_gal (k : Fld) [FiniteDimensional ℚ k] : IsOpen (Gal k : Set GQ) :=
  IntermediateField.fixingSubgroup_isOpen k

theorem mem_of_gal {k : Fld} {x : AlgebraicClosure ℚ} (h : ∀ g ∈ Gal k, g x = x) : x ∈ k := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup k]
  exact fun g => h g g.2

theorem le_of_gal {k k' : Fld} (h : Gal k' ≤ Gal k) : k ≤ k' := fun x hx =>
  mem_of_gal fun g hg => mem_gal.1 (h hg) x hx

theorem exists_fields (L : LimitField p) : ∃ F : ℕ → Fld, (∀ n, NumberField (F n)) ∧
    Z.IsFieldSeq L.toSubgroup fun n => Gal (F n) := by
  classical
  obtain ⟨V, hV, o⟩ := Cheb.exists_seq L
  let W : ℕ → Subgroup GQ := fun n => if IsOpen (V n : Set GQ) then V n else ⊤
  have hW : ∀ n, IsOpen (W n : Set GQ) := fun n => by
    dsimp only [W]
    split_ifs with h
    · exact h
    · exact isOpen_univ
  choose F hF e using fun n => GQ.exists_field (hW n)
  refine ⟨F, fun n => { to_charZero := inferInstance, to_finiteDimensional := hF n }, fun s => ?_⟩
  refine (hV s).trans (eventually_congr (o.mono fun n hn => ?_))
  show s n ∈ V n ↔ s n ∈ Gal (F n)
  have e' : Gal (F n) = W n := e n
  rw [e']; simp only [W, if_pos hn.1]

theorem group_step {G : Type} [Group G] {H H' : Subgroup G} {l : ℕ} (hl : l.Prime) (hle : H' ≤ H)
    (hn : ∀ a, a ∈ H → ∀ x, x ∈ H' → a * x * a⁻¹ ∈ H') {s : G} (hs : s ∈ H) (hs' : s ∉ H')
    (hp : s ^ l ∈ H') (cov : ∀ a, a ∈ H → ∃ j : Fin l, (s ^ (j : ℕ))⁻¹ * a ∈ H') :
    H'.relIndex H = l := by
  haveI : (H'.subgroupOf H).Normal := ⟨fun x hx a => hn a a.2 x hx⟩
  haveI := Fact.mk hl
  let q : H ⧸ H'.subgroupOf H := QuotientGroup.mk (⟨s, hs⟩ : H)
  have ho : orderOf q = l := by
    refine orderOf_eq_prime ?_ ?_
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hp
    · rw [Ne, QuotientGroup.eq_one_iff]; exact hs'
  have hall : ∀ x, x ∈ Subgroup.zpowers q := fun x => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨j, hj⟩ := cov a a.2
    refine ⟨(j : ℕ), ?_⟩
    show q ^ ((j : ℕ) : ℤ) = _
    rw [zpow_natCast]
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq]
    exact hj
  have := orderOf_eq_card_of_forall_mem_zpowers hall
  rw [ho] at this
  exact this.symm

theorem step_cyc {L L' : LimitField p} (h : Z.IsPrimeDegreeGaloisExt L L') {F F' : ℕ → Fld} [∀ n, NumberField (F n)]
    [∀ n, NumberField (F' n)] (hF : Z.IsFieldSeq L.toSubgroup fun n => Gal (F n))
    (hF' : Z.IsFieldSeq L'.toSubgroup fun n => Gal (F' n)) :
    ∀ᶠ n in NatHyperfilter, ArtinGalois.Data.CycExt (L'.toSubgroup.relIndex L) (F n) (F' n) := by
  obtain ⟨hg, hl⟩ := h
  set l := L'.toSubgroup.relIndex L with hl0
  haveI : (L'.toSubgroup.subgroupOf L).Normal := ⟨fun x hx a => hg.conj_mem a a.2 x hx⟩
  haveI := Fact.mk hl
  have hcard : Nat.card (L.toSubgroup ⧸ L'.toSubgroup.subgroupOf L) = l := rfl
  obtain ⟨g, gL, gL'⟩ : ∃ g, g ∈ L.toSubgroup ∧ g ∉ L'.toSubgroup := by
    by_contra hh
    simp only [not_exists, not_and, not_not] at hh
    exact hl.ne_one (Subgroup.relIndex_eq_one.2 hh)
  obtain ⟨s, hs⟩ := L'.exists_ofSeq g
  have sL : ofSeq p s ∈ L.toSubgroup := by simpa using mul_mem gL (hg.le hs)
  have sL' : ofSeq p s ∉ L'.toSubgroup := fun k => gL' (by
    simpa using mul_mem k (inv_mem (show g⁻¹ * ofSeq p s ∈ L'.toSubgroup from hs)))
  let q : L.toSubgroup ⧸ L'.toSubgroup.subgroupOf L := QuotientGroup.mk ⟨_, sL⟩
  have qne : q ≠ 1 := by rw [Ne, QuotientGroup.eq_one_iff]; exact sL'
  have spow : ofSeq p (s ^ l) ∈ L'.toSubgroup := by
    rw [map_pow]
    exact Subgroup.pow_index_mem (L'.toSubgroup.subgroupOf L) ⟨_, sL⟩
  have cov : ∀ t, ofSeq p t ∈ L.toSubgroup → ∃ j : Fin l, ofSeq p ((s ^ (j : ℕ))⁻¹ * t) ∈ L'.toSubgroup := by
    intro t ht
    obtain ⟨k, hk : q ^ k = QuotientGroup.mk ⟨_, ht⟩⟩ := mem_powers_of_prime_card hcard qne (g' := QuotientGroup.mk ⟨_, ht⟩)
    have ho : orderOf q = l := by
      refine orderOf_eq_prime ?_ qne
      rw [← hcard]; exact pow_card_eq_one'
    rw [← pow_mod_orderOf, ho, ← QuotientGroup.mk_pow, QuotientGroup.eq] at hk
    refine ⟨⟨k % l, Nat.mod_lt _ hl.pos⟩, ?_⟩
    rw [map_mul, map_inv, map_pow]
    exact hk
  have h1 : ∀ᶠ n in NatHyperfilter, Gal (F' n) ≤ Gal (F n) := Z.IsFieldSeq.le hF hF' hg.le
  have h2 : ∀ᶠ n in NatHyperfilter, ∀ a, a ∈ Gal (F n) → ∀ x, x ∈ Gal (F' n) → a * x * a⁻¹ ∈ Gal (F' n) :=
    Z.los_eventually_forall fun a ha => Z.los_eventually_forall fun x hx =>
      (hF' (a * x * a⁻¹)).1 (by
        rw [map_mul, map_mul, map_inv]
        exact hg.conj_mem _ ((hF a).2 ha) _ ((hF' x).2 hx))
  have h3 : ∀ᶠ n in NatHyperfilter, ∀ a, a ∈ Gal (F n) → ∃ j : Fin l, ((s n) ^ (j : ℕ))⁻¹ * a ∈ Gal (F' n) :=
    Z.los_eventually_forall fun t ht => Ultrafilter.eventually_exists_iff.2
      ((cov t ((hF t).2 ht)).imp fun j hj => (hF' _).1 hj)
  have h4 : ∀ᶠ n in NatHyperfilter, s n ∈ Gal (F n) := (hF s).1 sL
  have h5 : ∀ᶠ n in NatHyperfilter, s n ∉ Gal (F' n) :=
    Ultrafilter.eventually_not.2 fun k => sL' ((hF' s).2 k)
  have h6 : ∀ᶠ n in NatHyperfilter, s n ^ l ∈ Gal (F' n) := (hF' (s ^ l)).1 spow
  filter_upwards [h1, h2, h3, h4, h5, h6] with n le cj cv sF sF' sp
  have hr : (Gal (F' n)).relIndex (Gal (F n)) = l := group_step hl le cj sF sF' sp cv
  refine ⟨le_of_gal le, inferInstance, ?_, ?_, s n, sF, fun a ha => ?_⟩
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.finrank_eq_fixingSubgroup_index]
    show (Gal (F' n)).index = l * (Gal (F n)).index
    rw [← Subgroup.relIndex_mul_index le, hr]
  · intro a ha x hx
    refine mem_of_gal fun h hh => ?_
    have := cj a⁻¹ (inv_mem ha) h hh
    have e : (a⁻¹ * h * a⁻¹⁻¹) x = x := mem_gal.1 this x hx
    simpa [AlgEquiv.mul_apply] using congrArg a e
  · obtain ⟨j, hj⟩ := cv a ha
    refine ⟨(j : ℕ), fun x hx => ?_⟩
    have e := congrArg (s n ^ (j : ℕ)) (mem_gal.1 hj x hx)
    simpa [← AlgEquiv.mul_apply] using e

theorem limField (L : LimitField p) {F : ℕ → Fld} (hF : Z.IsFieldSeq L.toSubgroup fun n => Gal (F n)) :
    ArtinGalois.Fam.IsLimField p F := by
  classical
  obtain ⟨M, hM⟩ := GaloisSeq.exists_field_subset (V := (L : Set (𝔾 p))) L.mem_nhds_one
  have hle : ∀ᶠ n in NatHyperfilter, M.U n ≤ Gal (F n) :=
    Z.los_eventually_forall fun s hs => (hF s).1 (hM ((M.ofSeq_mem_field s).2 hs))
  obtain ⟨B, hB⟩ := M.bdd_index
  obtain ⟨B', hB'⟩ := M.bdd_ram
  obtain ⟨N₀, o₀, hN₀⟩ := M.pro_p
  haveI : Finite (GQ ⧸ N₀) := N₀.quotient_finite_of_isOpen o₀
  haveI : N₀.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have oc : IsOpen (N₀.normalCore : Set GQ) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ o₀))
  obtain ⟨N, fN, eN⟩ := GQ.exists_field oc
  have eN' : Gal N = N₀.normalCore := eN
  refine ⟨N, max B B', fN, hle.mono fun n hn => ?_⟩
  obtain ⟨K, fK, eK⟩ := GQ.exists_field (U := M.U n ⊓ N₀.normalCore) ((M.isOpen n).inter oc)
  have eK' : Gal K = M.U n ⊓ N₀.normalCore := eK
  haveI : Finite (GQ ⧸ M.U n) := (M.U n).quotient_finite_of_isOpen (M.isOpen n)
  haveI : (M.U n).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hP : IsPGroup p (N₀.normalCore ⧸ (M.U n).subgroupOf N₀.normalCore) := fun x => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨j, hj⟩ := hN₀ n a (Subgroup.normalCore_le _ a.2)
    exact ⟨j, (QuotientGroup.mk_pow _ _ _).symm.trans ((QuotientGroup.eq_one_iff _).2 hj)⟩
  haveI : Finite (N₀.normalCore ⧸ (M.U n).subgroupOf N₀.normalCore) := inferInstance
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hP
  have hk' : (M.U n).relIndex N₀.normalCore = p ^ k := hk
  obtain ⟨T, hT, hT'⟩ := hB' n
  refine ⟨K, k, le_of_gal (eK' ▸ eN' ▸ inf_le_right), le_of_gal (eK' ▸ inf_le_left.trans hn), ?_, ?_, ?_,
    T.filter Nat.Prime, (Finset.card_filter_le _ _).trans (hT.trans (le_max_right _ _)),
    fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
  · intro g _ x hx
    refine mem_of_gal fun h hh => ?_
    have : g⁻¹ * h * g⁻¹⁻¹ ∈ Gal K := by
      rw [eK'] at hh ⊢
      exact Subgroup.Normal.conj_mem inferInstance h hh _
    simpa [AlgEquiv.mul_apply] using congrArg g (mem_gal.1 this x hx)
  · rw [eK', eN', Subgroup.inf_relIndex_right, hk']
  · refine le_trans ?_ (le_max_left B B')
    calc k ≤ p ^ k := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
      _ = (M.U n).relIndex N₀.normalCore := hk'.symm
      _ ≤ (M.U n).relIndex ⊤ := Subgroup.relIndex_le_of_le_right le_top (by
            rw [Subgroup.relIndex_top_right]; exact Subgroup.FiniteIndex.index_ne_zero)
      _ ≤ B := by rw [Subgroup.relIndex_top_right]; exact hB n
  · intro P hP hl
    let v : QPlace := ⟨P, hP⟩
    have hv : v.char ∉ T := fun h =>
      hl v.char (Finset.mem_filter.2 ⟨h, v.char_prime⟩) v.char_mem
    rw [eK', eN']
    exact inf_le_inf_right _ (hT' v hv)

end ArtinGaloisProofs.CyclicChainLimitField
