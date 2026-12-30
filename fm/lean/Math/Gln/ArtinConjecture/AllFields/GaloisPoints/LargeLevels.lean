import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
import Gln.ArtinConjecture.AllFields.GaloisPoints.ZariskiTangent
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.LargeLevels.Basic
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime} {S T : F.Lev} {𝒮 : Set F.Prime} {U : Set F.G} {Φ : F.Lev → Prop}

theorem isFrob_frob (v : F.Prime) : v.place.IsFrob F.G (frob v) :=
  let ⟨φ, h⟩ := Place.exists_isFrob F.K v.place
  Classical.epsilon_spec (p := fun g : F.G => v.place.IsFrob F.G g) ⟨⟨φ, h.mem⟩, h⟩
theorem isTau_tau (h : ¬ Wild v) : v.place.IsTau F.G (tau v) ∧ (v.place.I ≤ F.G → v.place.tame (tau v) = 1) := by
  refine Classical.epsilon_spec (p := fun g : F.G => v.place.IsTau F.G g ∧ (v.place.I ≤ F.G → v.place.tame g = 1)) ?_
  by_cases hI : v.place.I ≤ F.G
  · obtain ⟨τ, hτ, e⟩ := Place.tame_surjOn h 1
    exact ⟨⟨τ, hI hτ⟩, ⟨⟨hτ, hI hτ⟩, fun σ _ => by
      show v.place.tame τ ∣ v.place.tame σ
      rw [e]; exact one_dvd _⟩, fun _ => e⟩
  · obtain ⟨τ, hτ⟩ := Place.exists_isTau F.K h
    exact ⟨⟨τ, hτ.1.2⟩, hτ, fun hI' => absurd hI' hI⟩
theorem Deep.not_wild (h : Deep v) : ¬ Wild v := h.1.not_mem_pPlaces
theorem Deep.marked (h : Deep v) : Marked.IsDeep ⟨v.place, tau v, frob v⟩ F.G :=
  ⟨⟨h.1, (isTau_tau h.not_wild).1, isFrob_frob v⟩, h⟩
theorem frob_mem (v : F.Prime) : frob v ∈ Dec v := (isFrob_frob v).mem_D
theorem tau_mem (h : ¬ Wild v) : tau v ∈ Dec v := v.place.I_le_D (isTau_tau h).1.1.1
theorem Wild.mem (h : Wild v) (S : F.Lev) : v ∈ S.primes := S.mem_primes.2 (S.isLevel.2 h)
theorem mem_wildLev : v ∈ (wildLev F).primes ↔ Wild v := Fld.Lev.mem_primes _
theorem wildLev_le (S : F.Lev) : wildLev F ≤ S := S.isLevel.2
theorem wildLev_deep : (wildLev F).IsDeep := fun _ => .inl
theorem primes_subset : S.primes ⊆ T.primes ↔ S ≤ T := by
  refine ⟨fun h w hw => ?_, fun h v hv => T.mem_primes.2 (h (S.mem_primes.1 hv))⟩
  have hS : (F.prime w).place ∈ S := F.mover_smul w ▸ S.isLevel.stable _ (F.mover_mem w) w hw
  have hT : F.mover w • w ∈ T.set := (F.mover_smul w).symm ▸ T.mem_primes.1 (h (S.mem_primes.2 hS))
  exact (T.isLevel.stable.smul_mem_iff (F.mover_mem w)).1 hT
theorem isReps (S : F.Lev) : IsReps F.G S.set fun v : S.primes => v.1.place where
  mem v := S.mem_primes.1 v.2
  surj w hw := ⟨⟨F.prime w, S.mem_primes.2 (F.mover_smul w ▸ S.isLevel.stable _ (F.mover_mem w) w hw)⟩,
    (F.mover w)⁻¹, inv_mem (F.mover_mem w), inv_smul_eq_iff.2 (F.mover_smul w).symm⟩
  inj i j g hg e := Subtype.ext (((F.prime_place i.1).symm.trans (F.prime_eq_iff.2 ⟨g, hg, e⟩).symm).trans (F.prime_place j.1))
theorem sum_locDeg (F : Fld E) (s : Bool) : ∑ v ∈ (wildLev F).primes with up v = s, v.place.locDeg F.G = F.d := by
  classical
  have key : ∀ (E' : ImagQuad p), E'.E = E.E → ∀ J : Finset F.Prime, (∀ v, v ∈ J ↔ v.place ∈ E'.P) →
      ∑ v ∈ J, v.place.locDeg F.G = F.d := fun E' hE J hJ => by
    have hK : F.K ≤ E'.E := hE ▸ F.le
    have hr : IsReps F.G E'.P fun v : J => v.1.place := by
      have hst := (E'.isPrimeSet_P (K := F.G) hK).stable
      refine ⟨fun v => (hJ _).1 v.2, fun w hw => ?_, fun i j g hg e => ?_⟩
      · exact ⟨⟨F.prime w, (hJ _).2 (F.mover_smul w ▸ hst _ (F.mover_mem w) w hw)⟩,
          (F.mover w)⁻¹, inv_mem (F.mover_mem w), inv_smul_eq_iff.2 (F.mover_smul w).symm⟩
      · exact Subtype.ext (((F.prime_place i.1).symm.trans (F.prime_eq_iff.2 ⟨g, hg, e⟩).symm).trans (F.prime_place j.1))
    rw [← Finset.sum_coe_sort J fun v => v.place.locDeg F.G, E'.sum_locDeg hK hr, hE]
    rfl
  cases s
  · refine key E.star rfl _ fun v => ?_
    simp only [Finset.mem_filter, mem_wildLev, up, decide_eq_false_iff_not, ImagQuad.star_P]
    exact Iff.rfl
  · refine key E rfl _ fun v => ?_
    simp only [Finset.mem_filter, mem_wildLev, up, decide_eq_true_iff]
    exact ⟨And.right, fun h => ⟨E.P_subset h, h⟩⟩
theorem index_eq (F : Fld E) : F.G.index = 2 * F.d := by
  have h : F.G ≤ E.E.toSubgroup := F.le
  rw [← Subgroup.relIndex_mul_index h, E.index_eq, mul_comm]
  rfl

theorem isFrobeniusDense_univ : IsFrobeniusDense (Set.univ : Set F.Prime) := ArtinAllFieldsProofs.YLevel2.rich_univ F
theorem IsFrobeniusDense.mono (h : IsFrobeniusDense 𝒮) {𝒮'} (l : 𝒮 ⊆ 𝒮') : IsFrobeniusDense 𝒮' := fun S U t => (h S U t).imp fun _ a => ⟨l a.1, a.2⟩
theorem IsFrobeniusDense.fresh (h : IsFrobeniusDense 𝒮) (S : F.Lev) : IsFrobeniusDense {w ∈ 𝒮 | Fresh w S} := ArtinAllFieldsProofs.YLevel2.rich_sep_fresh h S
theorem IsFrobeniusDense.dense (h : IsFrobeniusDense 𝒮) (t : IsTest S U) (hd : {g | F.ε g = 1} ⊆ closure {g ∈ U | F.ε g = 1}) :
    IsFrobeniusDense {w ∈ 𝒮 | frob w ∈ U} := ArtinAllFieldsProofs.YLevel2.rich_sep_frob_mem_of_dense h t hd
theorem IsFrobeniusDense.ne_one (h : IsFrobeniusDense 𝒮) {M : Type} [CommMonoid M] (χ : F.G →* M) (hc : IsClosed {g | χ g = 1})
    (hu : ∀ g ∈ inertiaOff F.G S.set, χ g = 1) (hΓ : ∃ g, F.ε g = 1 ∧ ¬ IsOfFinOrder (χ g)) :
    IsFrobeniusDense {w ∈ 𝒮 | χ (frob w) ≠ 1} := ArtinAllFieldsProofs.YLevel2.rich_sep_char_frob_ne_one h χ hc hu hΓ

theorem eventually_deep : ∀ᶠ T in big F, T.IsDeep := fun _ _ => ⟨∅, by simp, fun _ h _ => h⟩
theorem IsTest.eventually (t : IsTest S U) : ∀ᶠ T in big F, ∃ w ∈ T.primes, Fresh w S ∧ frob w ∈ U := fun _ r =>
  let ⟨w, a, c, e⟩ := r S U t; ⟨{w}, by simp [a, c.deep], fun _ _ l => ⟨w, l (by simp), c, e⟩⟩
theorem IsFrobeniusDense.exists_level (h : IsFrobeniusDense 𝒮) (hS : S.IsDeep) (H : ∀ᶠ T in big F, Φ T) :
    ∃ T, S ≤ T ∧ T.IsDeep ∧ (∀ w ∈ T.primes, w ∉ S.primes → w ∈ 𝒮) ∧ ∀ T', T ≤ T' → T'.IsDeep → Φ T' := ArtinAllFieldsProofs.YLevel2.exists_level h hS H
theorem big_bind (H : ∀ᶠ T in big F, S ≤ T → ∀ᶠ T' in big F, T ≤ T' → Φ T') : ∀ᶠ T in big F, S ≤ T → Φ T := ArtinAllFieldsProofs.YLevel2.big_bind H
instance : (big F).NeBot := ArtinAllFieldsProofs.YLevel2.neBot F
theorem eventually_L1 : ∀ᶠ T in big F, T.L1 := ArtinAllFieldsProofs.YLevel2.eventually_L1 F

theorem eventually_detects {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (K : F.G → Submodule k V) (h : ∀ y : V, y ≠ 0 → ∃ U, IsTest S U ∧ ∀ g ∈ U, F.ε g = 1 → y ∉ K g) :
    ∀ᶠ T in big F, ∀ y, (∀ w ∈ T.primes, Fresh w S → y ∈ K (frob w)) → y = 0 := ArtinAllFieldsProofs.YLevel2.eventually_detects K h

end ArtinAllFields.Gal
