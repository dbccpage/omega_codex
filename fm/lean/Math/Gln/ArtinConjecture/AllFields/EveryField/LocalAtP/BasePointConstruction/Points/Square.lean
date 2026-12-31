import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.Tame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem tamePrimesSquareInput_of_frob_ne_zero (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) : TamePrimesSquareInput s A := by
  let S₀ := s.S.primes.filter (¬ Wild ·)
  let P := S₀.image (·.place.prime s.F')
  have hP : ∀ q : P, ∃ v ∈ S₀, v.place.prime s.F' = q.1 := fun q => Finset.mem_image.1 q.2
  choose f hf hfe using hP
  have hg : ∀ v : D.K.Prime, ∃ γv : 𝔾 p → ℤ_[p], v ∈ s.S.primes → ¬ Wild v →
      IsAnti D s.F' (v.place.prime s.F') γv ∧ γv (tau v) ≠ 0 := fun v => by
    by_cases e : v ∈ s.S.primes ∧ ¬ Wild v
    · exact (s.exists_anticyclotomic_tau_ne_zero e.1 e.2).imp fun _ h _ _ => h
    · exact ⟨0, fun a b => (e ⟨a, b⟩).elim⟩
  choose γ hγ using hg
  let T : Finset D.K.Prime := P.attach.image f
  have mem : ∀ w ∈ T, w ∈ s.S.primes ∧ ¬ Wild w := fun w hw => by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hw
    exact Finset.mem_filter.1 (hf q)
  have inj : (T : Set D.K.Prime).InjOn (·.place.prime s.F') := by
    intro a ha b hb e
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hb
    exact congrArg f (Subtype.ext ((hfe q).symm.trans (e.trans (hfe q'))))
  refine ⟨T, fun v hv t => ?_, fun w hw => ⟨(mem w hw).2, ?_, ?_⟩, inj, γ, fun v hv => ?_, ?_⟩
  · let q : P := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, t⟩)⟩
    exact ⟨f q, Finset.mem_image_of_mem f (Finset.mem_attach P q), hfe q⟩
  · rintro u ⟨g, hg, rfl⟩
    exact .inl (s.stable.stable g hg _ (s.S.mem_primes.1 (mem w hw).1))
  · rintro u ⟨g, hg, rfl⟩
    exact (s.level.mem _ (s.stable.stable g hg _ (s.S.mem_primes.1 (mem w hw).1))).resolve_left
      fun hu => (mem w hw).2 (Place.smul_mem_pPlaces.1 hu)
  · obtain ⟨hA, -⟩ := hγ v (mem v hv).1 (mem v hv).2
    exact ⟨hA.add, hA.cont, hA.anti,
      fun w hw => hA.unr w fun hu => hw (hu.imp_right fun hm => Set.mem_biUnion hv hm)⟩
  ·
    have hKK : D.K.G ≤ ((s.F' ⊓ D.E.E : LimitField p) : Subgroup (𝔾 p)) := fun g hg =>
      ⟨s.galois.le (D.K_le_F hg), D.K.le hg⟩
    have hd : (Matrix.of fun v w : T => γ v.1 (tau w.1)) = Matrix.diagonal fun v : T => γ v.1 (tau v.1) := by
      ext v w
      rcases eq_or_ne v w with rfl | ne
      · simp
      rw [Matrix.diagonal_apply_ne _ ne, Matrix.of_apply]
      have hτ := (isTau_tau (mem w.1 w.2).2).1.1
      refine (hγ v.1 (mem v.1 v.2).1 (mem v.1 v.2).2).1.unr w.1.place ?_ _ (hKK hτ.2) hτ.1
      rintro (hw | hw)
      · exact (mem w.1 w.2).2 hw
      · exact ne (Subtype.ext (inj w.2 v.2 (Place.prime_eq_of_mem hw)).symm)
    rw [hd, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun v _ => (hγ v.1 (mem v.1 v.2).1 (mem v.1 v.2).2).2

end ArtinAllFieldsProofs.GrowthAtP
