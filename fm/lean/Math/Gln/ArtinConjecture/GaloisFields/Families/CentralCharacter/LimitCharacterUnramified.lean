import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.LimitCharacter
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8c_lim
open DworkFamily.St (Ql AbsGaloisRat Zb)
open ArtinGalois.Fam

variable {B : Base} (D : Datum B)

theorem smul_mem_ramifiedPlaces {w : ArtinSoluble.Place B.p} (hw : w ∈ FamilyThroughAnchor.SR D) {k : ArtinSoluble.𝔾 B.p} (hk : k ∈ FamilyThroughAnchor.GaloisSubgroupOfK D) :
    k • w ∈ FamilyThroughAnchor.SR D := by
  obtain ⟨g, v, hg, rfl, h⟩ := hw
  exact ⟨k * g, v, (FamilyThroughAnchor.GaloisSubgroupOfK D).mul_mem hk hg, by rw [mul_smul], h⟩

theorem eventually_not_lies_of_notMem_ramifiedPlaces (u : ℕ → ArtinSoluble.QPlace) (hu : ArtinSoluble.Place.ofSeq B.p u ∉ FamilyThroughAnchor.SR D) :
    ∀ᶠ m in ArtinSoluble.NatHyperfilter, (∀ s ∈ D.S0, ¬ Lies (u m).ideal s) ∧ ∀ i, ¬ Lies (u m).ideal (D.q i m) := by
  refine Filter.Eventually.and ((Filter.eventually_all_finset _).2 fun s hs => ?_) (Filter.eventually_all.2 fun i => ?_)
  · refine ArtinSoluble.NatHyperfilter.eventually_not.2 fun h => hu ?_
    obtain ⟨m0, hm0⟩ := h.exists
    let u' : ℕ → ArtinSoluble.QPlace := fun m => if Lies (u m).ideal s then u m else u m0
    have e : ArtinSoluble.Place.ofSeq B.p u = ArtinSoluble.Place.ofSeq B.p u' :=
      ArtinSoluble.Place.ofSeq_congr (h.mono fun m hm => by simp [u', hm])
    refine ⟨1, u', (FamilyThroughAnchor.GaloisSubgroupOfK D).one_mem, by rw [one_smul, e], Or.inl ⟨s, hs, fun n => ?_⟩⟩
    by_cases hn : Lies (u n).ideal s
    · simp [u', hn]
    · simp [u', hn, hm0]
  · refine ArtinSoluble.NatHyperfilter.eventually_not.2 fun h => hu ⟨1, u, (FamilyThroughAnchor.GaloisSubgroupOfK D).one_mem, by rw [one_smul], Or.inr ⟨i, h⟩⟩


section core
variable {G N : Subgroup AbsGaloisRat} {M b : ℕ} {c : ℕ → AbsGaloisRat → Ql B.p} (hM : 0 < M)
  (hG : IsOpen (G : Set AbsGaloisRat)) (hN : N.Normal) (hNo : IsOpen (N : Set AbsGaloisRat)) (hNG : N ≤ G)
  (hE : ∀ᶠ n in ArtinSoluble.NatHyperfilter, Good G N M b (c n))
  (hGK : ∀ g, g ∈ (FamilyThroughAnchor.GaloisSubgroupOfK D : Subgroup (ArtinSoluble.𝔾 B.p)) ↔ ArtinSoluble.toAbsoluteGalois B.p g ∈ G)
  (hR : ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∀ v : ArtinSoluble.QPlace, (∀ s ∈ D.S0, ¬ Lies v.ideal s) → (∀ i, ¬ Lies v.ideal (D.q i m)) →
      ∀ g ∈ v.I, g ∈ G → c m g = 1)
include hM hG hN hNo hNG hE hGK hR

theorem L_inertia {w : ArtinSoluble.Place B.p} (hw : w ∉ FamilyThroughAnchor.SR D) {x : ArtinSoluble.𝔾 B.p} (hx : x ∈ w.I)
    (hxK : x ∈ (FamilyThroughAnchor.GaloisSubgroupOfK D : Subgroup (ArtinSoluble.𝔾 B.p))) : AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM x = 1 := by
  obtain ⟨a, v, rfl⟩ := w.exists_eq_smul_ofSeq
  set Wf := (kernelGaloisSeq G N M b c hM hG hN hNo hNG).field
  obtain ⟨t, ht⟩ := Wf.exists_ofSeq a
  set cc := a⁻¹ * ArtinSoluble.ofSeq B.p t
  have hy : a⁻¹ * x * a ∈ ArtinSoluble.limSub B.p fun m => (v m).I := by
    rw [← ArtinSoluble.Place.I_ofSeq]; exact ArtinSoluble.Place.Aux.mem_I_smul.1 hx
  set x' := ArtinSoluble.ofSeq B.p t * (a⁻¹ * x * a) * (ArtinSoluble.ofSeq B.p t)⁻¹
  have hx' : x' ∈ ArtinSoluble.limSub B.p fun m => (t m • v m).I :=
    ArtinSoluble.conj_mem_limSub (.of_forall fun m z hz => by rw [ArtinSoluble.QPlace.mem_I_smul]; simpa [mul_assoc] using hz) hy
  have hWn : Wf.toSubgroup.Normal := inferInstance
  have hWK : ∀ z ∈ Wf, z ∈ (FamilyThroughAnchor.GaloisSubgroupOfK D : Subgroup (ArtinSoluble.𝔾 B.p)) ∧ AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM z = 1 :=
    fun z hz => field_le hM hG hN hNo hNG hE hGK hz
  have hdiff : x⁻¹ * x' ∈ Wf := by
    have e : x⁻¹ * x' = a * ((a⁻¹ * x * a)⁻¹ * cc * (a⁻¹ * x * a) * cc⁻¹) * a⁻¹ := by
      simp only [x', cc]; group
    rw [e]
    refine hWn.conj_mem _ ?_ a
    refine Wf.mul_mem ?_ (Wf.inv_mem ht)
    simpa using hWn.conj_mem _ ht (a⁻¹ * x * a)⁻¹
  obtain ⟨hdK, hdL⟩ := hWK _ hdiff
  have hx'K : x' ∈ (FamilyThroughAnchor.GaloisSubgroupOfK D : Subgroup (ArtinSoluble.𝔾 B.p)) := by simpa using (FamilyThroughAnchor.GaloisSubgroupOfK D).mul_mem hxK hdK
  have hLx : AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM x' = AvatarLimitFunction (G := G) (N := N) (b := b) (c := c) hM x := by
    have := L_mul hM hG hN hNo hNG hE hGK hxK hdK
    rwa [mul_inv_cancel_left, hdL, mul_one] at this
  rw [← hLx]
  have hw' : ArtinSoluble.Place.ofSeq B.p (fun m => t m • v m) ∉ FamilyThroughAnchor.SR D := by
    intro h
    apply hw
    have hk : a * cc * a⁻¹ ∈ (FamilyThroughAnchor.GaloisSubgroupOfK D : Subgroup (ArtinSoluble.𝔾 B.p)) := (hWK _ (hWn.conj_mem _ ht a)).1
    have e : ArtinSoluble.Place.ofSeq B.p (fun m => t m • v m) = (a * cc * a⁻¹) • (a • ArtinSoluble.Place.ofSeq B.p v) := by
      rw [← ArtinSoluble.Place.ofSeq_smul, smul_smul]; simp only [cc]; group
    have := smul_mem_ramifiedPlaces D h ((FamilyThroughAnchor.GaloisSubgroupOfK D).inv_mem hk)
    rwa [e, smul_smul, inv_mul_cancel, one_smul] at this
  refine L_limSub hM hG hN hNo hNG hE hGK (U := fun m => (t m • v m).I) ?_ hx' hx'K
  filter_upwards [eventually_not_lies_of_notMem_ramifiedPlaces D _ hw', hR] with m h1 h2
  exact h2 _ h1.1 h1.2

end core


section rk
variable {G N : Subgroup AbsGaloisRat} {M b : ℕ} {c : ℕ → AbsGaloisRat → Ql B.p} (hM : 0 < M)
  (hG : IsOpen (G : Set AbsGaloisRat)) (hN : N.Normal) (hNo : IsOpen (N : Set AbsGaloisRat)) (hNG : N ≤ G)
  (hE : ∀ᶠ n in ArtinSoluble.NatHyperfilter, Good G N M b (c n))
  (hGK : ∀ g, g ∈ (FamilyThroughAnchor.GaloisSubgroupOfK D : Subgroup (ArtinSoluble.𝔾 B.p)) ↔ ArtinSoluble.toAbsoluteGalois B.p g ∈ G)
  (hR : ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∀ v : ArtinSoluble.QPlace, (∀ s ∈ D.S0, ¬ Lies v.ideal s) → (∀ i, ¬ Lies v.ideal (D.q i m)) →
      ∀ g ∈ v.I, g ∈ G → c m g = 1)
include hM hG hN hNo hNG hE hGK hR

theorem lchar_ramKer (g : FamilyThroughAnchor.GaloisSubgroupOfK D) (hg : g.1 ∈ ArtinSoluble.ramKer (FamilyThroughAnchor.GaloisSubgroupOfK D) (FamilyThroughAnchor.SR D)) :
    lchar hM hG hN hNo hNG hE hGK g = 1 := by
  rw [lchar_eq_one]
  have hle : ArtinSoluble.ramKer (FamilyThroughAnchor.GaloisSubgroupOfK D) (FamilyThroughAnchor.SR D) ≤ (Kf hM hG hN hNo hNG hE hGK).toSubgroup := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) (Kf hM hG hN hNo hNG hE hGK).isClosed
    rintro _ ⟨w, hw, k, hk, x, hx, rfl⟩
    have hxK : x ∈ (FamilyThroughAnchor.GaloisSubgroupOfK D : Subgroup (ArtinSoluble.𝔾 B.p)) := hx.2
    have hLx := L_inertia D hM hG hN hNo hNG hE hGK hR hw hx.1 hxK
    have hkK : k ∈ (FamilyThroughAnchor.GaloisSubgroupOfK D : Subgroup (ArtinSoluble.𝔾 B.p)) := hk
    refine ⟨(FamilyThroughAnchor.GaloisSubgroupOfK D : Subgroup (ArtinSoluble.𝔾 B.p)).mul_mem ((FamilyThroughAnchor.GaloisSubgroupOfK D : Subgroup (ArtinSoluble.𝔾 B.p)).mul_mem hkK hxK)
      ((FamilyThroughAnchor.GaloisSubgroupOfK D : Subgroup (ArtinSoluble.𝔾 B.p)).inv_mem hkK), ?_⟩
    rw [L_mul hM hG hN hNo hNG hE hGK ((FamilyThroughAnchor.GaloisSubgroupOfK D : Subgroup (ArtinSoluble.𝔾 B.p)).mul_mem hkK hxK)
      ((FamilyThroughAnchor.GaloisSubgroupOfK D : Subgroup (ArtinSoluble.𝔾 B.p)).inv_mem hkK), L_mul hM hG hN hNo hNG hE hGK hkK hxK, hLx, mul_one,
      ← L_mul hM hG hN hNo hNG hE hGK hkK ((FamilyThroughAnchor.GaloisSubgroupOfK D : Subgroup (ArtinSoluble.𝔾 B.p)).inv_mem hkK), mul_inv_cancel,
      L_one hM hG hN hNo hNG hE hGK]
  exact (hle hg).2

end rk

end ArtinGaloisProofs.F8c_lim
