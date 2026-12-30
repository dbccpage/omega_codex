import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacter.InfinitesimalCharacterTrace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GLnCohomology.TwistHalfInteger
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftCharacter

theorem psi_sum {F : Type} [Field F] [NumberField F] [IsTotallyComplex F] {f : RamanujanSelberg.Form F}
    {c : (RamanujanSelberg.Ad F)ˣ →* ℂ} (h : CyclicBaseChange.CentralCharacterForm.IsCentralCharacter₃ f c) {τ : F →+* ℂ} {l : Multiset ℂ} (hl : RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l) :
    RamanujanSelberg.HasInfinitesimalCharacter τ (CyclicBaseChange.CentralCharacterForm.psi c) {l.sum} := by
  obtain ⟨d, hd⟩ := CyclicBaseChange.CentralCharacterForm.inf_psi_ex h hl
  have hc : (InfinitePlace.mk τ).IsComplex := IsTotallyComplex.isComplex _
  obtain ⟨e, h1, h2⟩ : ∃ e : (InfinitePlace.mk τ).Completion ≃+* ℂ,
      Continuous e ∧ ∀ x : F, e (algebraMap F _ x) = τ x := by
    rcases InfinitePlace.embedding_mk_eq τ with e | e
    · exact ⟨CyclicBaseChange.CentralCharacterForm.eE hc, CyclicBaseChange.CentralCharacterForm.continuous_complexCompletionEquiv hc, fun x => by rw [CyclicBaseChange.CentralCharacterForm.complexCompletionEquiv_algebraMap, e]⟩
    · refine ⟨CyclicBaseChange.CentralCharacterForm.eB hc, CyclicBaseChange.CentralCharacterForm.continuous_eB hc, fun x => ?_⟩
      rw [CyclicBaseChange.CentralCharacterForm.eB_algebraMap_eq_conjugate, e]; simp
  have hI := hl.2 e h1 h2
  have hJ := hd.2 e h1 h2
  obtain ⟨a, b, ha, hb, hs⟩ := ArtinGaloisProofs.CentralCharacterComplexPlace.inf_der f.pos e hI f.cusp.ne
    (fun x => c (CyclicBaseChange.CentralCharacterForm.uI (InfinitePlace.mk τ) e (CyclicBaseChange.CentralCharacterForm.eu x))) (fun x g => by
      rw [CyclicBaseChange.CentralCharacterForm.infinitePlaceEmbedding_scalarGL, ← CyclicBaseChange.CentralCharacterForm.scalarGL_comm₃, h.cen])
  obtain ⟨a', b', ha', hb', hs'⟩ := ArtinGaloisProofs.CentralCharacterComplexPlace.inf_der one_pos e hJ (CyclicBaseChange.CentralCharacterForm.psi_form h).ne
    (fun x => c (CyclicBaseChange.CentralCharacterForm.uI (InfinitePlace.mk τ) e (CyclicBaseChange.CentralCharacterForm.eu x))) (fun x g => by
      rw [CyclicBaseChange.CentralCharacterForm.infinitePlaceEmbedding_scalarGL, CyclicBaseChange.CentralCharacterForm.psi_mul]
      simp only [CyclicBaseChange.CentralCharacterForm.psi, CyclicBaseChange.CentralCharacterForm.det_diagonal_glOne]
      ring)
  rw [Multiset.sum_singleton, ha'.unique ha, hb'.unique hb, ← hs] at hs'
  rwa [← hs']

theorem half (L : ArtinGalois.ZCoh.NumberFieldOddRank) [IsTotallyComplex L.K] (f : RamanujanSelberg.Form L.K) (x : ℝ) (hn : f.n = L.N)
    (hs : ArtinGalois.Aut.Sph f.φ) (hR : ArtinGalois.ZCoh.RegAlgX L f x) {k : ℤ} (hx : x = k + 1 / 2) : ArtinGalois.ZCoh.HalfChar L := by
  obtain ⟨c, hc⟩ := CyclicBaseChange.CentralCharacterForm.exists_cc f
  refine ⟨CyclicBaseChange.CentralCharacterForm.centralCharacterForm₃ hc, rfl, hs.mono fun v hv => ?_, fun τ => ?_⟩
  · obtain ⟨a, ha⟩ := hv
    exact ⟨{a.prod}, CyclicBaseChange.CentralCharacterForm.sat_psi hc ha⟩
  obtain ⟨l, hl, -, hz⟩ := hR τ
  obtain ⟨a, ha⟩ := L.odd
  have hcard : l.card = 2 * a + 1 := (RamanujanSelberg.ParameterCardinality.inf_card hl).trans (hn.trans ha)
  have key : ∀ m : Multiset ℂ, (∀ z ∈ m, ∃ j : ℤ, z + (x : ℂ) = j + ((f.n : ℂ) - 1) / 2) →
      ∃ j : ℤ, m.sum + (m.card : ℂ) * x = j := fun m => by
    induction m using Multiset.induction with
    | empty => exact fun _ => ⟨0, by simp⟩
    | cons z m ih =>
      intro hm
      obtain ⟨j, hj⟩ := ih fun y hy => hm y (Multiset.mem_cons_of_mem hy)
      obtain ⟨i, hi⟩ := hm z (Multiset.mem_cons_self z m)
      refine ⟨i + a + j, ?_⟩
      rw [hn, ha] at hi
      rw [Multiset.sum_cons, Multiset.card_cons]
      push_cast at hi ⊢
      linear_combination hi + hj
  obtain ⟨j, hj⟩ := key l hz
  refine ⟨{l.sum}, psi_sum hc hl, Multiset.nodup_singleton _, fun z hz' => ?_⟩
  rw [Multiset.mem_singleton] at hz'
  subst hz'
  refine ⟨j - (2 * a + 1) * k - a, ?_⟩
  rw [hcard, hx] at hj
  show l.sum + ((1 / 2 : ℝ) : ℂ) = _ + (((1 : ℕ) : ℂ) - 1) / 2
  push_cast at hj ⊢
  linear_combination hj

end ArtinGaloisProofs.HalfIntegralShiftCharacter

theorem ArtinGalois.ZCoh.noHalfInt_holds : ArtinGalois.ZCoh.NoHalfInt := by
  unfold ArtinGalois.ZCoh.NoHalfInt
  intro L _ f x hn hs hR hH
  obtain ⟨m, hm⟩ := ArtinGaloisProofs.HalfIntegralShiftCharacter.exists_two_mul_twist_eq_int_of_regAlg L f x hn hR
  rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k, ?_⟩
    subst hk; push_cast at hm; linarith
  · refine absurd (ArtinGaloisProofs.HalfIntegralShiftCharacter.half L f x hn hs hR (k := k) ?_) hH
    subst hk; push_cast at hm; linarith
