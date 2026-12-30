import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Germs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Relations.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ColumnsAndPeriodBound

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Forest
open Function ProP.Count ProP.Count.Relations

theorem exists_isProjOver_edge {g r n i k : ℕ} {S : Set ℂ} {Ω : Mat g ℂ} {τ : ℂ ≃+* ℂ} {f : ℕ → Mat (g + g) ℂ}
    {b : Mat (g + g) ℂ} (hf : AreFrames S Ω τ n f) (hi : i ≤ n) (hk : k ≤ n) (hb : CommutesWithEnd Ω b)
    (R : Summand Ω r) : ∃ T : Finset ℂ, T.card ≤ r ^ 2 - 1 ∧
      IsProjOver (hull (S ∪ T)) (f k * b * (R.incl * R.proj) * (f i)⁻¹) := by
  obtain ⟨m, hm⟩ := exists_isModel hf hk R
  obtain ⟨m', hm'⟩ := exists_isModel hf hi R
  obtain ⟨T, card, hT⟩ := exists_isProjOver (m * (R.proj * b * R.incl) * m'⁻¹)
  have commute : Commute b (R.incl * R.proj) := .span_right (Set.forall_mem_image.2 hb) _ R.mem_span
  have e : b * (R.incl * R.proj) = R.incl * R.proj * b * (R.incl * R.proj) := by
    rw [← commute.eq, mul_assoc, Matrix.mul_assoc R.incl, ← Matrix.mul_assoc R.proj, R.proj_mul_incl, Matrix.one_mul]
  have le : hull S ≤ hull (S ∪ T) := hull_mono Set.subset_union_left
  refine ⟨T, card, ?_⟩
  rw [mul_assoc (f k), e]
  simpa only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hm.isUnit,
    Matrix.nonsing_inv_mul_cancel_left _ _ hm'.isUnit] using
    ((hm.incl.mono le).isProjOver.mul (hT.mono (hull_mono Set.subset_union_right))).mul (hm'.proj.mono le).isProjOver

variable (ι : ℂ ≃+* ℂ_[2])

def LocalLinksAreShorterThan (r d K : ℕ) : Prop :=
  ∀ ⦃l : ℕ⦄ [Fact l.Prime] {κ : ℂ ≃+* ℂ_[l]} {g n m : ℕ} {Ω : Mat g ℂ} {M : Monodromy l Ω n}
    {f : ℕ → Mat (g + g) ℂ} {τ : ℂ ≃+* ℂ} {V : Type} [Finite V] {R : V → Summand Ω r}
    {i : V → Fin (n + 1)} (S : Finset ℂ), IsLocal ι τ → M.IsDenseOn κ R i → AreFrames S Ω τ n f →
    Compares ι Ω τ n f → HasColumns ι M f (S.card + 1) m → S.card ≤ d → Nat.card V ≤ m →
    ∃ c : ℂ ≃+* ℂ, ∀ (W W' : Summand Ω r) (j j' : ℕ) (v w : Fin K → V) (δ : Fin K → ℕ), Injective δ →
      (∀ x, R (v x) = W ∧ (i (v x)).val = j + δ x) → (∀ x, R (w x) = W' ∧ (i (w x)).val = j' + δ x) →
      (∀ x y, v x ≠ w y) → (∀ x, ∃ X, ¬(W'.conj c).Keeps (f (i (w x))) X) →
      IsFull (decomposition ι) (shift τ j' ((W'.conj c).rep ι)) →
      ¬IsLinked (decomposition ι) (shift τ j ((W.conj c).rep ι)) (shift τ j' ((W'.conj c).rep ι))

theorem exists_localLinksAreShorterThan (hE : ColumnsAreIndependent) {r : ℕ} (hr : 3 ≤ r) (d : ℕ) :
    ∃ K, LocalLinksAreShorterThan ι r d K := by
  classical
  have two : 2 ≤ r := by omega
  obtain ⟨C, hC⟩ := linksGiveRelations r two
  refine ⟨3 * d + C + 2, ?_⟩
  intro l _ κ g n m Ω M f τ V _ R i S hτ hdense hf hcomp hcolumns hS hm
  have := Fintype.ofFinite V
  obtain ⟨centre, hR, hc⟩ : ∃ centre : V → V, (∀ v, R (centre v) = R v) ∧
      ∀ v w, R v = R w → centre v = centre w :=
    ⟨fun v => Set.rangeSplitting R ⟨R v, v, rfl⟩, fun v => Set.apply_rangeSplitting R _,
      fun v w h => congrArg _ (Subtype.ext h)⟩
  have hcc (v) := hc _ _ (hR v)
  obtain ⟨P, b, entries, bound⟩ := hcolumns.2 {v // centre v ≠ v} (fun v => i (centre v)) (fun v => i v)
    ((Finite.card_subtype_le _).trans hm)
  obtain ⟨c, hlow⟩ := hE l κ g r n _ Ω M S τ f V R i centre P _ hr hcc hR hf hcolumns.1 (fun v => (entries v).1)
    bound hdense
  refine ⟨c, fun W W' j j' v w δ hδ hv hw hvw hproper hfull hlink => ?_⟩
  let full (v : V) := IsFull (decomposition ι) (((R v).conj c).rep ι)
  let centre' (v : Subtype full) : Subtype full := ⟨centre v, by simpa only [full, hR] using v.2⟩
  obtain ⟨u, hu⟩ := hcomp r _ _ j j' two hfull hlink
  obtain ⟨t, ⟨T, card, hT⟩, hup⟩ := hC g n _ S Ω τ f (Subtype full) (fun v => (R v).conj c) (fun v => i v) centre' u
    (fun x => ⟨v x, by simpa only [full, hv] using (hτ.normalises.isFull_shift j).1 (hlink.symm.isFull hfull)⟩)
    (fun x => ⟨w x, by simpa only [full, hw] using (hτ.normalises.isFull_shift j').1 hfull⟩)
    (fun v => Subtype.ext (hcc v)) (fun v => by simp only [centre', hR]) hf
    (fun x y h => hδ (Nat.add_left_cancel (n := j') (by rw [← (hw x).2, Subtype.mk.inj h, (hw y).2])))
    (fun x y => ⟨mt Subtype.mk.inj (hvw x y), Subtype.ext (hc _ _ (by simp only [hv])),
      Subtype.ext (hc _ _ (by simp only [hw]))⟩)
    (fun x => by
      simpa only [hv, hw] using hu (δ x) ((hv x).2.ge.trans (Fin.is_le _)) ((hw x).2.ge.trans (Fin.is_le _)))
    fun x => by simpa only [(hw x).1] using hproper x
  let rest : Finset {v // centre v ≠ v} := {v | ¬full v}
  choose U cardU hU using fun v : {v // centre v ≠ v} =>
    exists_isProjOver_edge hf (i (centre v)).is_le (i v).is_le (entries v).2.1 ((R v).conj c)
  have low := hlow (S ∪ T ∪ rest.biUnion U) (by grind) fun v => by
    by_cases h : full v
    · obtain ⟨z, hz, k⟩ := hT ⟨v, h⟩ (mt Subtype.mk.inj v.2)
      rw [mul_assoc (f _), ← Matrix.mul_assoc (b v), (entries v).2.2 r _ two h]
      exact ⟨z, hz, fun x y => mem_hull.1 (hull_mono (by grind) (mem_hull.2 (k x y)))⟩
    · obtain ⟨z, hz, k⟩ := hU v
      have : U v ⊆ rest.biUnion U := Finset.subset_biUnion_of_mem U (by simpa [rest])
      exact ⟨z, hz, fun x y => mem_hull.1 (hull_mono (by grind) (k x y))⟩
  have edges : Nat.card {v // centre v ≠ v} = Nat.card {v // centre' v ≠ v} + rest.card := by
    rw [← Nat.card_congr (Equiv.sumCompl fun v : {v // centre v ≠ v} => full v), Nat.card_sum]
    refine congrArg₂ _ (Nat.card_congr ?_) (by rw [Nat.card_eq_fintype_card, Fintype.card_subtype])
    exact ⟨fun v => ⟨⟨v.1, v.2⟩, mt Subtype.mk.inj v.1.2⟩, fun v => ⟨⟨v.1, fun h => v.2 (Subtype.ext h)⟩, v.1.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  grw [Finset.card_union_le, Finset.card_union_le, Finset.card_biUnion_le_card_mul rest U _ fun v _ => cardU v,
    edges, add_mul] at low
  omega

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Forest
