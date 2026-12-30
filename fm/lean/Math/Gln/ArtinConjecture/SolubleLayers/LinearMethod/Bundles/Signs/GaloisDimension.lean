import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ResidualForms
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.SelmerBundles
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.OverField
namespace ArtinSoluble.L.LagrangianBundles.LagrangianSigns
open Function Module Lines Matrix R.Setting R.Moduli
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.SliceRing p D.d} {κ A : Type} [Field κ] [CommRing A] [CA.IsCNL A] [Algebra A κ]
  {Q : Finset D.Probe} {x : D.W} {𝓕 : Filter D.Probe}

theorem lower {ι ι' : Type} [Fintype ι] [DecidableEq ι] {K : LimitField p} {ρ : MatRep K.toSubgroup (ZMod p) κ} {E S Z ℓ h} {Q : ι → Marked p}
    (hL : ρ.Lined A E S Z Q ℓ) (hh : h ∈ ρ.cocycles A (S ∪ primes K Q)) (e : ι' → ι) (hs : ∀ i, (∃ j, e j = i) ∨ sf K Q ℓ h (.inl i) = 0) :
    h ∈ ρ.cocycles A (S ∪ primes K (Q ∘ e)) := by
  have a : IsContCocycle A ρ.lin _ h := hh
  refine ⟨a.mul, a.cont, fun x ⟨w, hw, hx⟩ => ?_⟩
  obtain hQ | hQ := em' (w ∈ primes K Q)
  · exact a.unr x ⟨w, fun b => b.elim (hw ∘ .inl) hQ, hx⟩
  obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 hQ
  obtain ⟨j, rfl⟩ | z := hs i
  · exact (hw (.inr (Set.mem_iUnion.2 ⟨j, g, hg, rfl⟩))).elim
  have hq := hL.new.deep i
  lift g to K.toSubgroup using hg
  have hI : ((g⁻¹ * x * g : K.toSubgroup) : 𝔾 p) ∈ (Q i).w.I := Place.mem_I_smul.1 hx
  obtain ⟨y, hy : h y = 0, e⟩ := open ArtinSoluble.Bundle in hq.isTau.I_le hq.moving (isClosed_map_subtype (H := a.zeros) a.cont.isClosed_zero)
    ⟨_, τ_eq_zero hL hh z, Lines.coe_τ hq⟩ ⟨hI, (g⁻¹ * x * g).2⟩
  have : x * g = g * y := by rw [(Subtype.ext e : y = g⁻¹ * x * g)]; group
  simpa [a.mul, hy, hL.rep.unr x ⟨_, hw ∘ .inl, hx⟩] using congrArg h this

theorem seen_aux (gen : D.Generic X x 𝓕) {ρ : MatRep D.GK (ZMod p) κ} (near : D.Near (⊥ : D.Pt X) ρ) (row : RowFixed ρ) {L : D.Layer}
    (top : D.Kω ≤ L.U) (hQ : L.Splits Q) (det : L.Detects A ρ (pPlaces p) Q)
    (lined : ∀ Q, L.Splits Q → (ρ.res (L := L.U.toSubgroup) L.le_K).Lined A D.E (pPlaces p) D.E.ConjugatePlaces (fun w : L.Places Q => L.marked w.1 w.2)
      fun w => ρ (L.lift w.2)⁻¹ 0) {u} (ne : u ≠ 0) :
    ∀ᶠ q in 𝓕, ∀ y ∈ (ρ.res (L := L.U.toSubgroup) L.le_K).lineSpace A (pPlaces p) ∅ (fun w : L.Places (insert q Q) => L.marked w.1 w.2)
      fun w => ρ (L.lift w.2)⁻¹ 0, (∀ z : L.Places _, z.1.1 = q → y (.inl z) = 0 ∧ y (.inr z) = 0) → y ∘ two (placesInclusion (Q.subset_insert q)) ≠ u := by
  have : ∀ᶠ q in 𝓕, ∀ k ∈ (ρ.res (L := L.U.toSubgroup) L.le_K).cocycles A (pPlaces p ∪ primes L.U fun w : L.Places Q => L.marked w.1 w.2),
      sf L.U (fun w : L.Places Q => L.marked w.1 w.2) (fun w => ρ (L.lift w.2)⁻¹ 0) k = u → ∀ hφ, k ⟨q.φ, hφ⟩ 0 ≠ 0 := by
    by_contra n
    obtain ⟨_, h⟩ := (Filter.not_eventually.1 n).exists
    push Not at h
    obtain ⟨h, m, e, -⟩ := h
    refine n ((gen.detect (A := A) memOpenSet_bot near (M := L.U.toSubgroup) L.le_K top ((isLevel_pPlaces _).1.union (isPrimeSet_primes _ _)) m
      fun ⟨v, hv⟩ => ne (by rw [← e, ← hv, (lined Q hQ).sf_coboundary_eq_zero])).mono fun q nz k m' e' hφ z => nz hφ ?_)
    obtain ⟨v, hv⟩ := ArtinSoluble.Bundle.point_inj (lined Q hQ) det (sub_mem m m') (by rw [map_sub, e, e', sub_self])
    have : (ρ q.φK *ᵥ v) 0 - v 0 = h ⟨q.φ, hφ⟩ 0 - k ⟨q.φ, hφ⟩ 0 := congrFun₂ hv ⟨q.φ, hφ⟩ 0
    rwa [row.mulVec {q} q (by simp), z, sub_self, sub_zero, eq_comm] at this
  filter_upwards [this, eventually_insert gen hQ] with q h sp
  rintro _ ⟨k, m, rfl⟩ z e
  have hφ := φ_mem sp q (by simp)
  refine h k (lower (lined _ sp) m.1 (placesInclusion (Q.subset_insert q)) fun i => (Finset.mem_insert.1 i.1.2).symm.imp
    (fun a => ⟨(⟨_, a⟩, i.2), rfl⟩) fun a => (z i a).1) (by rw [← e]; ext (i | i) <;> rfl) hφ ?_
  simpa using (Layer.mem_cochainsVanishingAbove (L := L) (row.mulVec {q}) (by simpa using hφ) (Submodule.mem_inf.1 m).1).2
    (fun i => (z (placesInclusion (by simp) i) (Finset.mem_singleton.1 i.1.2)).2) q (by simp) 1 ⟨q.φ, hφ⟩ (by simp)

attribute [local instance] isCompleteNoetherianLocal_iwasawa
variable [Algebra (Iwasawa X.Λbar D.Γ) κ] (inj : Injective (algebraMap (Iwasawa X.Λbar D.Γ) κ)) {L : D.Layer}
include inj

theorem lined (h : L.Splits Q) : (((D.VΓ X).base κ).res (L := L.U.toSubgroup) L.le_K).Lined (Iwasawa X.Λbar D.Γ) D.E (pPlaces p) D.E.ConjugatePlaces
    (fun w : L.Places Q => L.marked w.1 w.2) fun w => (D.VΓ X).base κ (L.lift w.2)⁻¹ 0 :=
  h.lined_VΓ κ D.K_le_E fun q _ j n => Ne.isUnit ((map_ne_zero_iff _ inj).2 (simple_iff.1 (simple_bot (X := X) q) j n))

theorem finrank_true (h : L.Sufficient (⊥ : D.Pt X) Q) : finrank κ (trueFlag X L Q κ true) = Fintype.card (L.Places Q) + L.r :=
  (ArtinSoluble.Bundle.point_Y (lined inj h.splits) (h.isBundlePoint_field κ ((injective_iff_map_eq_zero _).1 inj))).trans (by rw [ZMod.card, mul_comm]; rfl)

theorem seen_true (gen : D.Generic X x 𝓕) (h : (⊤ : D.Layer).Sufficient (⊥ : D.Pt X) Q) {u} (ne : u ≠ 0) :
    ∀ᶠ q in 𝓕, ∀ y ∈ trueFlag X ⊤ (insert q Q) κ true, (∀ z : Layer.Places ⊤ _, z.1.1 = q → y (.inl z) = 0 ∧ y (.inr z) = 0) →
      y ∘ two (placesInclusion (Q.subset_insert q)) ≠ u :=
  have k := (injective_iff_map_eq_zero _).1 inj
  seen_aux (A := Iwasawa X.Λbar D.Γ) (ρ := (D.VΓ X).base κ) (L := ⊤) gen (near_VΓ _ k) ((rowFixed_VΓ D X).map _) le_rfl h.splits
    (h.isBundlePoint_field κ k).detects (fun _ => lined inj) ne

end ArtinSoluble.L.LagrangianBundles.LagrangianSigns
