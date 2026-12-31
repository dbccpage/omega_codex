import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GeneralPosition.MultilinearForms
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.DeepPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.SelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints
namespace ArtinSoluble.GenPos
open Matrix Lines Charts Density MatRep
open scoped symmDiff

variable {p : ℕ} [Fact p.Prime] {A κ ι ι' : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Field κ] [Algebra A κ] {K : LimitField p}
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {ρ : MatRep K.toSubgroup Unit κ} {E : ImagQuad p}
  {S Z T : Set (Place p)} {Q : ι → Marked p} {Q' : ι' → Marked p} {h h' : K.toSubgroup → Unit → κ}

theorem dual_one (hL : ρ.Lined A E S Z Q 1) (i : ι) :
    (1 : ι → Unit → κ) i ⬝ᵥ (1 : ι → Unit → κ) i = 1 ∧ ρ (inK K (Q i).φ) *ᵥ (1 : ι → Unit → κ) i = (1 : ι → Unit → κ) i :=
  ⟨by simp, (vecMul_transpose _ _).symm.trans (Bundle.ℓ_φ hL i)⟩

theorem galVec_ne_iff (hL : ρ.Lined A E S Z Q' 1) (e : ι ↪ ι') (he : ∀ i, Q' (e i) = Q i) (J : Finset ι) :
    ρ.galVec A S Z Q 1 (sel J) ≠ 0 ↔ ρ.galVec A S Z Q' 1 (sel (J.map e)) ≠ 0 := by
  obtain rfl : Q' ∘ e = Q := funext he
  obtain ⟨u, hu⟩ := hL.galVec_comp_embedding e
  rw [show ρ.galVec A S Z (Q' ∘ e) 1 (sel J) = _ from hu J]; simp

theorem recip (hL : ρ.Lined A E S Z Q 1) (ψ : ℤ_[p] →+* A) (hh : h ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z)
    (hh' : h' ∈ (ρ.tate A).selmerCocyclesTrivialOn A (S ∪ primes K Q) (S \ Z))
    (hu : ∀ i, ¬ (Q i).w.I ≤ K → sf K Q 1 h (.inl i) = 0 ∧ (sf K Q 1 h (.inr i) = 0 ∨ sf K Q 1 h' (.inl i) = 0)) :
    ∑ i, algebraMap A κ (ψ (Ring.inverse ((Q i).w.tame (Q i).τ))) *
      (sf K Q 1 h (.inl i) * sf K Q 1 h' (.inr i) - sf K Q 1 h (.inr i) * sf K Q 1 h' (.inl i)) = 0 := by
  classical
  have : CA.IsCNL A := {}
  have hd := hL.new.deep
  let P := fun i => (Q i).w.I ≤ K ∨ sf K Q 1 h' (.inl i) ≠ 0
  let T := S ∪ primes K fun i : Subtype P => Q i
  have low : ∀ (π : MatRep K.toSubgroup Unit κ) k, π.IsRep A S → k ∈ π.cocycles A (S ∪ primes K Q) →
      (∀ i, ¬ P i → sf K Q 1 k (.inl i) = 0) → k ∈ π.cocycles A T := fun π k hπ hk h0 => by
    refine Lines.lower (S := T) hk (fun g hg x => by simp [(hπ.mono Set.subset_union_left).unr g hg]) fun w hw hT => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hw.resolve_left fun h => hT (.inl h))
    refine ⟨Q i, hd i, fun h => hT ?_, hi, funext fun ⟨⟩ => by simpa using h0 i fun h => hT (.inr (Set.mem_iUnion.2 ⟨⟨i, h⟩, hi⟩))⟩
    obtain ⟨g, hg, rfl⟩ := hi
    exact (Bundle.level hL.bal.level _).stable g hg _ h
  have := Selmer.reciprocity (S := T) (σ := {i // (Q i).w.I ≤ K}) (w := fun i => (Q i).w) (τ := fun i => inK K (Q i).τ)
    (φ := fun i => inK K (Q i).φ) hL.odd (E.complex.mono hL.bal.le) (Bundle.level hL.bal.level _)
    (hL.rep.mono Set.subset_union_left) (low _ h hL.rep hh.1 fun i hi => (hu i (not_or.1 hi).1).1)
    (low _ h' (hL.rep.tate hL.bal.level.pPlaces_subset) hh'.1 fun i hi => not_not.1 (not_or.1 hi).2)
    (hL.new.comp (Function.Embedding.subtype _)).isReps (fun i => by rw [coe_τ (hd i), coe_φ (hd i)]; exact hd i)
    (fun i => i.2) (by
      rintro v ⟨hv | hv, hn⟩
      · by_cases hz : v ∈ Z
        · exact .inl fun z e => hh.2 z (e ▸ hz)
        · exact .inr fun z e => hh'.2 z (e ▸ ⟨hv, hz⟩)
      obtain ⟨⟨i, hP⟩, hi⟩ := Set.mem_iUnion.1 hv
      have hI : ¬ (Q i).w.I ≤ K := fun h => hn (Set.mem_iUnion.2 ⟨⟨i, h⟩, hi⟩)
      refine .inl fun z e => (Bundle.trivialOn_primes_iff (hL.comp (Function.Embedding.punit i)) hh.1).2 ?_ z
        (Set.mem_iUnion.2 ⟨(), e ▸ hi⟩)
      ext (_ | _)
      exacts [(hu i hI).1, (hu i hI).2.resolve_right (hP.resolve_left hI)])
    ψ (fun i => Ring.inverse ((Q i).w.tame (Q i).τ)) 1 fun i => by
      obtain ⟨σ, hσ, e⟩ := Place.tame_surjOn (hd i).moving.not_mem_pPlaces 1
      rw [coe_τ (hd i), Ring.inverse_mul_cancel _ (isUnit_of_dvd_one (e ▸ (hd i).isTau.2 σ ⟨hσ, i.2 hσ⟩))]
  rw [← this, eq_comm]
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun i hi => ?_) fun i => ?_
  · obtain ⟨a, b | b⟩ := hu i fun h => hi ⟨⟨i, h⟩, rfl⟩ <;> rw [a, b] <;> ring
  · rw [← Bundle.pair_line hL (dual_one hL) hh.1 hh'.1, Algebra.smul_def]; rfl

variable (A) in
structure Nonzero (ρ : MatRep K.toSubgroup Unit κ) (T : Set (Place p)) (h : K.toSubgroup → Unit → κ) : Prop where
  mem : h ∈ ρ.cocycles A T
  ne : h ∉ LinearMap.range (cobd ρ.lin)

theorem exists_class (hL : ρ.Lined A E S Z Q 1) {J : Finset ι} {G : Matrix ι ι κ} (hG : ρ.lineSpace A S Z Q 1 = graph J G)
    (w : ι) : ∃ k ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z, ∀ a, sf K Q 1 k a = frame J G a w := by
  obtain ⟨k, hk, e⟩ := hG.ge (frame_mulVec_mem J G (Pi.single w 1))
  exact ⟨k, hk, fun a => by simpa using congrFun e a⟩

theorem exists_cross (hL : ρ.Lined A E S Z Q 1) (reg' : ∀ v ∈ S \ Z, localInv (ρ.tate A).lin v = ⊥)
    {J : Finset ι} (hJ : ρ.galVec A S Z Q 1 (sel J) ≠ 0) (hu : ∀ i ∈ J, (Q i).w.I ≤ K) (w : ι)
    (e : ι ↪ ι') (o : ι') (ho : ∀ i, e i ≠ o) (hs : ∀ a ≠ o, ∃ i, e i = a) :
    ∃ k k', Nonzero A ρ (S ∪ primes K Q) k ∧ Nonzero A (ρ.tate A) (S ∪ primes K Q) k' ∧
      ∀ Q' : ι' → Marked p, ρ.Lined A E S Z Q' 1 → (∀ i, Q' (e i) = Q i) → ∀ z, Q' o = z → z.w.I ≤ K → z.w.tame z.τ = 1 →
        k' (inK K z.φ) () ≠ 0 → ∃ t ≠ 0, ((Q w).w.I ≤ K → t = k' (inK K z.φ) ()) ∧
          cross (fun X => ρ.galVec A S Z Q' 1 (sel X)) (J.map e) (e w) o =
            ρ.galVec A S Z Q' 1 (sel (J.map e)) ^ 2 * (k (inK K z.φ) () * t) := by
  classical
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) hL.rep.p_mem
  obtain ⟨G₀, hG₀, -⟩ := hL.exists_chart hJ.isUnit
  obtain ⟨k, hk, ek⟩ := exists_class hL hG₀ w
  obtain ⟨k', hk', ek', nk'⟩ : ∃ k' ∈ (ρ.tate A).selmerCocyclesTrivialOn A (S ∪ primes K Q) (S \ Z),
      (∀ i ≠ w, sf K Q 1 k' (sel J i) = 0) ∧ k' ∉ LinearMap.range (cobd (ρ.tate A).lin) := by
    by_contra! H
    refine ((Bundle.lined_tate hL (dual_one hL)).form_ne_zero_iff reg' (fun i => if i ≠ w ∧ i ∈ J then 1 else 0)
      fun i => if i ≠ w ∧ i ∉ J then 1 else 0).2 (fun k hk h => H k hk fun i hi => ?_) (Finset.sum_eq_zero fun X _ => ?_)
    · by_cases hJ : i ∈ J <;> simpa [sel, hi, hJ] using h i
    · by_cases hw : w ∈ X
      · rw [Finset.prod_eq_zero hw (by simp)]; simp
      · rw [Finset.prod_eq_zero (Finset.mem_compl.2 hw) (by simp)]; simp
  obtain ⟨c, hc⟩ : ∃ c, c = algebraMap A κ (ψ (Ring.inverse ((Q w).w.tame (Q w).τ))) *
    if w ∈ J then -sf K Q 1 k' (.inr w) else sf K Q 1 k' (.inl w) := ⟨_, rfl⟩
  obtain ⟨d, d0, hd⟩ : ∃ d : κ, d ≠ 0 ∧ (c ≠ 0 → d * c = 1) :=
    (eq_or_ne c 0).elim (fun h => ⟨1, by simp [h]⟩) fun h => ⟨c⁻¹, by simp [h]⟩
  refine ⟨k, d • k', ⟨hk.1, ?_⟩, ⟨Submodule.smul_mem _ _ hk'.1, by rwa [Submodule.smul_mem_iff _ d0]⟩, ?_⟩
  · rintro ⟨v, rfl⟩
    simpa [hL.sf_coboundary_eq_zero] using ek (sel J w)
  rintro Q' hL' he _ rfl hI h1 hne
  have hsub : S ∪ primes K Q ⊆ S ∪ primes K Q' :=
    Set.union_subset_union_right _ (Set.iUnion_mono' fun i => ⟨e i, by rw [he]⟩)
  have hτ := τ_mem_inertiaOff (S := S ∪ primes K Q) (hL'.new.deep o) fun h => h.elim (hL'.new.not_mem o) fun h => by
    obtain ⟨i, g, hg, h⟩ := Set.mem_iUnion.1 h
    exact ho i (hL'.new.inj _ _ g hg (by rwa [he]))
  have kτ := IsContCocycle.unr hk.1 _ hτ
  have kτ' := IsContCocycle.unr hk'.1 _ hτ
  have hoJ : o ∉ J.map e := by simp [ho]
  obtain ⟨G, hG, hΔ⟩ := hL'.exists_chart ((galVec_ne_iff hL' e he J).1 hJ).isUnit
  have e1 : k (inK K (Q' o).φ) () = G o (e w) := by
    have h2 := mem_graph'.1 (hG.le ⟨k, ⟨cocycles_mono hsub hk.1, hk.2⟩, rfl⟩) o
    have h3 : ∀ a, sf K Q' 1 k (sel (J.map e) a) = if a = e w then 1 else 0 := fun a => by
      by_cases ha : a = o
      · simp [ha, sel, ho, kτ, (ho w).symm]
      obtain ⟨i, rfl⟩ := hs a ha
      have := (ek (sel J i)).trans (frame_chartCoordinate ..)
      by_cases hJ : i ∈ J <;> simpa [sel, hJ, he, Matrix.one_apply] using this
    simpa [h3, complementCoordinate, ho] using h2
  have e2 : (Q w).w.I ≤ K ∨ G (e w) o = 0 → k' (inK K (Q' o).φ) () = c * G (e w) o := fun hw => by
    obtain ⟨h, hh, eh⟩ := exists_class hL' hG o
    have := recip (h' := k') hL' ψ hh ⟨cocycles_mono hsub hk'.1, hk'.2⟩ fun a ha => by
      obtain ⟨i, rfl⟩ := hs a fun h => ha (h ▸ hI)
      rw [he] at ha
      have hi := mt (hu i) ha
      rw [eh, eh]
      refine ⟨by simp [frame, hi, ho], (eq_or_ne i w).imp ?_ fun h => by simpa [sel, hi, he] using ek' i h⟩
      rintro rfl
      simpa [frame, hi] using hw.resolve_left ha
    simp only [eh] at this
    rw [Fintype.sum_eq_add (e w) o (ho w) fun a ha => by
      obtain ⟨i, rfl⟩ := hs a ha.2
      have h0 := ek' i fun h => ha.1 (h ▸ rfl)
      by_cases hJ : i ∈ J <;> simp [sel, hJ] at h0 <;> simp [frame, hJ, ho, he, h0]] at this
    by_cases hJ : w ∈ J <;> simp [frame, hJ, ho, he, h1, kτ', hc] at this ⊢ <;> linear_combination this
  have hne' : k' (inK K (Q' o).φ) () ≠ 0 := right_ne_zero_of_mul hne
  refine ⟨G (e w) o, fun h => hne' (by rw [e2 (.inr h), h, mul_zero]), fun h => ?_, ?_⟩
  · change _ = d * _
    rw [e2 (.inl h), ← mul_assoc, hd (left_ne_zero_of_mul (e2 (.inl h) ▸ hne')), one_mul]
  · have h2 := fun X => congrFun hΔ (sel (J.map e ∆ X))
    simp only [cross, h2, Pi.smul_apply, pluckerVector₂_frame_symmDiff, principalMinor_singleton, e1]
    rw [principalMinor_eq_det_submatrix G ![e w, o] (by simp [ho]) (by simp [eq_comm]), det_fin_two]
    simp; ring

end ArtinSoluble.GenPos
