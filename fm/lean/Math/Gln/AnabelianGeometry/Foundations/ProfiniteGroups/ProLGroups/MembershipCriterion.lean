import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.TrivialIntersection

noncomputable section

namespace PadicSections
namespace G

open scoped BigOperators Pointwise

namespace ProLMembershipCriterion

theorem sep_char {Q : Type} [CommGroup Q] [Finite Q] {l a : ℕ} (hl : l.Prime)
    (hc : Nat.card Q = l ^ a) (q : Q) (hq : q ≠ 1) :
    ∃ e : ℕ, ∃ χ : Q →* Multiplicative (ZMod (l ^ e)), χ q ≠ 1 := by
  obtain ⟨ι, hι, n, -, ⟨φ⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite Q
  have hφq : φ q ≠ 1 := fun h => hq (by rwa [MulEquiv.map_eq_one_iff] at h)
  obtain ⟨i, hi⟩ : ∃ i, φ q i ≠ 1 := by
    by_contra hcon
    push Not at hcon
    exact hφq (funext hcon)
  have hcard : Nat.card Q = ∏ k, n k := by
    rw [Nat.card_congr φ.toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hdvd : n i ∣ l ^ a := by
    rw [← hc, hcard]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hl).1 hdvd
  refine ⟨e, ?_⟩
  rw [← he]
  exact ⟨(Pi.evalMonoidHom (fun k => Multiplicative (ZMod (n k))) i).comp φ.toMonoidHom, hi⟩

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def tSub (H Z C : Subgroup F) (hC : C.Normal) : Subgroup F where
  carrier := {x | x ∈ H ∧ ∃ z ∈ Z, z ∈ H ∧ x * z⁻¹ ∈ C}
  mul_mem' := by
    rintro x y ⟨hx, z, hz, hzH, hxz⟩ ⟨hy, z', hz', hz'H, hyz⟩
    refine ⟨H.mul_mem hx hy, z * z', Z.mul_mem hz hz', H.mul_mem hzH hz'H, ?_⟩
    have : x * y * (z * z')⁻¹ = (x * z⁻¹) * (z * (y * z'⁻¹) * z⁻¹) := by group
    rw [this]; exact C.mul_mem hxz (hC.conj_mem _ hyz z)
  one_mem' := ⟨H.one_mem, 1, Z.one_mem, H.one_mem, by simp⟩
  inv_mem' := by
    rintro x ⟨hx, z, hz, hzH, hxz⟩
    refine ⟨H.inv_mem hx, z⁻¹, Z.inv_mem hz, H.inv_mem hzH, ?_⟩
    have : x⁻¹ * z⁻¹⁻¹ = x⁻¹ * (x * z⁻¹)⁻¹ * x⁻¹⁻¹ := by group
    rw [this]; exact hC.conj_mem _ (C.inv_mem hxz) x⁻¹

theorem tSub_closed [CompactSpace F] [T2Space F] (H Z C : Subgroup F) (hC : C.Normal)
    (hH : IsClosed (H : Set F)) (hZ : IsClosed (Z : Set F)) (hCc : IsClosed (C : Set F)) :
    IsClosed (tSub H Z C hC : Set F) := by
  have e : (tSub H Z C hC : Set F) = (H : Set F) ∩ ((C : Set F) * ((Z : Set F) ∩ (H : Set F))) := by
    ext x
    constructor
    · rintro ⟨hx, z, hz, hzH, hxz⟩
      exact ⟨hx, x * z⁻¹, hxz, z, ⟨hz, hzH⟩, by group⟩
    · rintro ⟨hx, c, hc, z, ⟨hz, hzH⟩, rfl⟩
      exact ⟨hx, z, hz, hzH, by simpa using hc⟩
  rw [e]
  exact hH.inter ((hCc.isCompact.mul (hZ.inter hH).isCompact).isClosed)

end ProLMembershipCriterion

namespace ProLMembershipCriterion

theorem perJ {l : ℕ} (hl : l.Prime) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hF : CgProL l F) (Z : Subgroup F)
    (hZ : IsClosed (Z : Set F)) (ι : Type) (H : ι → Subgroup F) (hHo : ∀ j, IsOpen (H j : Set F))
    (s : F) (hs : ∀ j, ∃ h ∈ H j, ∃ z ∈ Z, s = h * z)
    (hch : ∀ j (b : ℕ) (ch : H j →* Multiplicative (ZMod (l ^ b))), Continuous ch →
      (∀ x : H j, (x : F) ∈ Z → ch x = 1) →
      ∃ (t : Finset ι) (cf : ι → ZMod (l ^ b)) (chc : ι → (H j →* Multiplicative (ZMod (l ^ b)))),
        (∀ c ∈ t, H c ≤ H j ∧ (∀ x : H j, (x : F) ∈ H c → chc c x = 1) ∧
          ∀ x : H j, (x : F) ∈ Z → chc c x = 1) ∧
        ∀ x : H j, Multiplicative.toAdd (ch x) = ∑ c ∈ t, cf c * Multiplicative.toAdd (chc c x))
    (j : ι) : ∃ d, d ∈ H j ∧ d ∈ (commutator F).topologicalClosure ∧ ∃ z ∈ Z, s = d * z := by
  classical
  set C := (commutator F).topologicalClosure with hCdef
  have hCn : C.Normal := inferInstance
  obtain ⟨h, hh, z, hz, hsz⟩ := hs j
  have hT : h ∈ tSub (H j) Z C hCn := by
    by_contra hT
    let T : ClosedSubgroup F := ⟨tSub (H j) Z C hCn, tSub_closed _ _ _ hCn
      (Subgroup.isClosed_of_isOpen _ (hHo j)) hZ (Subgroup.isClosed_topologicalClosure _)⟩
    have e := ProfiniteGrp.closedSubgroup_eq_sInf_open T
    have hn : h ∉ sInf {N : Subgroup F | IsOpen (N : Set F) ∧ (T : Subgroup F) ≤ N} := by
      rw [← e]; exact hT
    rw [Subgroup.mem_sInf] at hn
    push Not at hn
    obtain ⟨N, ⟨hNo, hTN⟩, hhN⟩ := hn
    have hcomm : ∀ x ∈ H j, ∀ y ∈ H j, x * y * x⁻¹ * y⁻¹ ∈ N := by
      intro x hx y hy
      refine hTN ⟨?_, 1, Z.one_mem, (H j).one_mem, ?_⟩
      · exact (H j).mul_mem ((H j).mul_mem ((H j).mul_mem hx hy) ((H j).inv_mem hx)) ((H j).inv_mem hy)
      · rw [inv_one, mul_one]
        apply Subgroup.le_topologicalClosure
        have := Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
        rw [commutatorElement_def] at this
        exact this
    have hZN : ∀ x ∈ H j, x ∈ Z → x ∈ N := fun x hx hxZ => hTN ⟨hx, x, hxZ, hx, by simp⟩
    let V : Subgroup (H j) := (N ⊓ H j).subgroupOf (H j)
    have hVmem : ∀ x : H j, x ∈ V ↔ (x : F) ∈ N := fun x => by
      simp only [V, Subgroup.mem_subgroupOf, Subgroup.mem_inf, x.2, and_true]
    have hVn : V.Normal := ⟨fun n hn g => by
      rw [hVmem] at hn ⊢
      have : ((g * n * g⁻¹ : H j) : F) = ((g : F) * n * (g : F)⁻¹ * (n : F)⁻¹) * n := by
        push_cast; group
      rw [this]; exact N.mul_mem (hcomm _ g.2 _ n.2) hn⟩
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (U := ((N ⊓ H j : Subgroup F) : Set F)) (hNo.inter (hHo j)) (N ⊓ H j).one_mem
    obtain ⟨k, hk⟩ := hF U.toSubgroup U.isNormal' U.isOpen'
    have hUle : U.toSubgroup ≤ N ⊓ H j := hU
    have hdv : (N ⊓ H j).relIndex (H j) ∣ l ^ k := by
      rw [← hk]
      have := U.isNormal'
      exact (Subgroup.relIndex_dvd_of_le_left (H j) hUle).trans
        (Subgroup.relIndex_dvd_index_of_normal _ _)
    obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hl).1 hdv
    have hcardQ : Nat.card (H j ⧸ V) = l ^ a := ha
    have : Finite (H j ⧸ V) :=
      Nat.finite_of_card_ne_zero (by rw [hcardQ]; exact pow_ne_zero _ hl.ne_zero)
    let cQ : CommGroup (H j ⧸ V) := { (inferInstance : Group (H j ⧸ V)) with
      mul_comm := by
        intro a b
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, hVmem]
        have : (((a * b)⁻¹ * (b * a) : H j) : F) =
            (b : F)⁻¹ * (a : F)⁻¹ * ((b : F)⁻¹)⁻¹ * ((a : F)⁻¹)⁻¹ := by push_cast; group
        rw [this]; exact hcomm _ ((H j).inv_mem b.2) _ ((H j).inv_mem a.2) }
    have hh1 : (QuotientGroup.mk ⟨h, hh⟩ : H j ⧸ V) ≠ 1 := by
      rw [Ne, QuotientGroup.eq_one_iff, hVmem]; exact hhN
    obtain ⟨e, χ, hχ⟩ := sep_char hl hcardQ _ hh1
    let ch : H j →* Multiplicative (ZMod (l ^ e)) := χ.comp (QuotientGroup.mk' V)
    have hchV : ∀ x : H j, x ∈ V → ch x = 1 := fun x hx => by
      simp only [ch, MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx,
        map_one]
    have hopenV : IsOpen (V : Set (H j)) := by
      have : (V : Set (H j)) = Subtype.val ⁻¹' (N : Set F) := by
        ext x; simp only [SetLike.mem_coe, hVmem, Set.mem_preimage]
      rw [this]; exact hNo.preimage continuous_subtype_val
    have hker : IsOpen ((ch.ker : Subgroup (H j)) : Set (H j)) :=
      Subgroup.isOpen_mono (fun x hx => MonoidHom.mem_ker.2 (hchV x hx)) hopenV
    obtain ⟨t, cf, chc, hchc, hsum⟩ := hch j e ch (FoxDerivativeFiniteDegree.cont_of_open_ker ch hker)
      (fun x hx => hchV x (by rw [hVmem]; exact hZN _ x.2 hx))
    have hall : ∀ c ∈ t, chc c ⟨h, hh⟩ = 1 := by
      intro c hc
      obtain ⟨hle, hkill, hkZ⟩ := hchc c hc
      obtain ⟨h', hh', z', hz', he'⟩ := hs c
      have hu : h'⁻¹ * h ∈ H j := (H j).mul_mem ((H j).inv_mem (hle hh')) hh
      have huZ : h'⁻¹ * h ∈ Z := by
        have : h'⁻¹ * h = z' * z⁻¹ := by
          calc h'⁻¹ * h = h'⁻¹ * (h * z) * z⁻¹ := by group
            _ = h'⁻¹ * (h' * z') * z⁻¹ := by rw [← hsz, he']
            _ = z' * z⁻¹ := by group
        rw [this]; exact Z.mul_mem hz' (Z.inv_mem hz)
      have hsplit : (⟨h, hh⟩ : H j) = ⟨h', hle hh'⟩ * ⟨h'⁻¹ * h, hu⟩ := Subtype.ext (by simp)
      rw [hsplit, map_mul, hkill _ hh', hkZ _ huZ, one_mul]
    have h3 := hsum ⟨h, hh⟩
    rw [Finset.sum_eq_zero (fun c hc => by rw [hall c hc, toAdd_one, mul_zero])] at h3
    apply hχ
    have h4 : ch ⟨h, hh⟩ = 1 := by
      have := congrArg Multiplicative.ofAdd h3
      rwa [ofAdd_toAdd, ofAdd_zero] at this
    exact h4
  obtain ⟨-, z0, hz0, hz0H, hd⟩ := hT
  refine ⟨h * z0⁻¹, (H j).mul_mem hh ((H j).inv_mem hz0H), hd, z0 * z, Z.mul_mem hz0 hz, ?_⟩
  rw [hsz]; group

end ProLMembershipCriterion

open ProLMembershipCriterion in
theorem proLClosedSubgroupMembership_holds : ProLClosedSubgroupMembership := by
  intro l hl F _ _ _ _ _ _ hF Z hZ hZC ι H hHo hinf s hs hch
  by_cases hne : Nonempty ι
  · obtain ⟨j0⟩ := hne
    have B := fun j => perJ hl hF Z hZ ι H hHo s hs hch j
    choose d hdH hdC z hz hsd using B
    have hd : ∀ j, d j = d j0 := by
      intro j
      have h1 : (d j)⁻¹ * d j0 ∈ Z ⊓ (commutator F).topologicalClosure := by
        refine Subgroup.mem_inf.2 ⟨?_, Subgroup.mul_mem _ (Subgroup.inv_mem _ (hdC j)) (hdC j0)⟩
        have : (d j)⁻¹ * d j0 = z j * (z j0)⁻¹ := by
          calc (d j)⁻¹ * d j0 = (d j)⁻¹ * (d j0 * z j0) * (z j0)⁻¹ := by group
            _ = (d j)⁻¹ * (d j * z j) * (z j0)⁻¹ := by rw [← hsd j0, ← hsd j]
            _ = _ := by group
        rw [this]; exact Z.mul_mem (hz j) (Z.inv_mem (hz j0))
      rw [hZC, Subgroup.mem_bot] at h1
      exact inv_mul_eq_one.1 h1
    have h0 : d j0 ∈ ⨅ j, H j := Subgroup.mem_iInf.2 fun j => by rw [← hd j]; exact hdH j
    rw [hinf, Subgroup.mem_bot] at h0
    rw [hsd j0, h0, one_mul]; exact hz j0
  · have h0 : s ∈ ⨅ j, H j := Subgroup.mem_iInf.2 fun j => absurd ⟨j⟩ hne
    rw [hinf, Subgroup.mem_bot] at h0
    rw [h0]; exact Z.one_mem

end G
end PadicSections
