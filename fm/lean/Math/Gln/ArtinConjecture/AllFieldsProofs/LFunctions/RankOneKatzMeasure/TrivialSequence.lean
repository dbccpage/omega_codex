import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.Lemmas
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.SequenceLimits
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsLemmas.TrivialRankOneSequence

open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Filter Iwasawa System MatRep Ultra

variable {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {K : LimitField p} {S : Set (Place p)} {π : ℕ → Form}
  {W : Type} [CommRing W] {x : W →+* Ultra ℂ_[p]} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}

theorem rankOneKatzSequence_of_trivial (h : Triv B K π) (z : ArtinAllFieldsProofs.C.RankOneKatzMeasure B) (hS : IsLevel K S) : RankOneKatzSequence B K π S :=
  ⟨z, h.le, h.field, hS, h.eventuallyIsPadicAvatar.mono fun _ a => a.rank⟩

theorem isMeas (h : Triv B K π) (z : ArtinAllFieldsProofs.C.RankOneKatzMeasure B) (c : IsCoeff x) (hS : IsLevel K S) (hω : UnrOut S ω) :
    B.IsMeas star π S x (fun g => ofZp p (ω g)) (toCl K.toSubgroup S) (theta B star π x ω S) := by
  have s := rankOneKatzSequence_of_trivial h z hS
  have key : ∀ f : K.toSubgroup → Ultra ℂ_[p], IsLimFn S f → (∀ g, ∃ a, f g = ofZp p a) →
      ∃ a, x a = B.lim star π S f := fun f hf r => by
    choose a ha using r
    obtain ⟨S', hS'⟩ := s.exists_set
    obtain ⟨F, F1, F2, F3⟩ := exists_closed_subfield_integers_eq p
    obtain ⟨f', f1, f2, f3⟩ := hf.exists_seq' h.field hS' (fun g _ => algebraMap ℚ_[p] ℂ_[p] (a g))
      fun g => ha g ▸ .const _
    have mem : ∀ m g, f' m g ∈ WittSubring p := fun m g => (f3 m g).elim fun _ e => e ▸ algebraMap_mem_wittSubring _
    have : ∀ᶠ m in NatHyperfilter, ∃ c : WittSubring p, ↑c = B.katz star (π m) (S' m) (f' m) := by
      filter_upwards [s.ae_le, s.modulus star hS', h.eventuallyIsPadicAvatar, h.H, f2] with m le md av H fn
      refine ⟨⟨_, F3 _ (z.rational _ _ _ av.rank le md F F1 F2
        (fun v _ => ⟨(trivial_euler av v).1, fun i => ?_⟩) _ fn fun g _ => mem m g) ?_⟩, rfl⟩
      · rw [H, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]; split_ifs <;> simp
      · apply (z.isKatz _ _ _ _ av.rank le md).1 <;> first | exact fn | exact fun g _ => wittSubring_le_integers (mem m g)
    obtain ⟨u, hu⟩ := this.choice
    exact (c.consts u).imp fun b hb => (hb.congr hu).unique (s.hasLim star hf.cont hS' f1 f2)
  obtain ⟨θ, hθ⟩ := s.exists_isMeas (star := star) (x := x) hω.isLimFn_padicInt_char unrOut_toCl c.inj fun U d =>
    key _ (hω.isLimFn_padicInt_char.ite unrOut_toCl U d) fun g => by split_ifs; exacts [⟨_, rfl⟩, ⟨0, by simp⟩]
  exact Classical.epsilon_spec ⟨θ, hθ⟩

theorem ev (h : Triv B K π) (z : ArtinAllFieldsProofs.C.RankOneKatzMeasure B) (c : IsCoeff x) (hS : IsLevel K S) (hω : UnrOut S ω) (ψ : FiniteOrderCharacter p _) :
    ψ.ev x (theta B star π x ω S) = B.lim star π S fun g => ofZp p (ω g) * ψ.u (toCl _ S g) :=
  ((rankOneKatzSequence_of_trivial h z hS).isMeas_iff hω.isLimFn_padicInt_char unrOut_toCl).1 (isMeas h z c hS hω) ψ

theorem norm [CA.IsCNL W] [PComplete p W] [Algebra ℤ_[p] W] (h : Triv B K π) (z : ArtinAllFieldsProofs.C.RankOneKatzMeasure B) (c : IsCoeff x)
    (hS : IsLevel K S) (hω : UnrOut S ω) {w : Place p} (hw : w ∉ S) {φ : K.toSubgroup} (hφ : w.IsFrob K φ)
    (sq : ω φ ^ 2 = 1) : lower K.toSubgroup W Set.subset_union_left (theta B star π x ω (S ∪ w.prime K)) =
      (1 - algebraMap W _ (algebraMap ℤ_[p] W (ω φ)) * of W (toCl _ S φ)) * theta B star π x ω S := c.ext fun ψ => by
  obtain ⟨v, hv⟩ := exists_ofSeq_mem_prime K w
  rw [FiniteOrderCharacter.ev_push, ev h z c (hS.union (w.isPrimeSet_prime _)) (hω.mono Set.subset_union_left), map_mul,
    ev h z c hS hω]
  simp only [FiniteOrderCharacter.comp_u, map_toCl, inclusion_self]
  rw [(rankOneKatzSequence_of_trivial h z hS).norm_eval hw hv (H := (1 - .X : Polynomial ℂ_[p]).map (algebraMap _ _))
    (fun i => by rw [Polynomial.coeff_map]; exact .congr (.const _) (h.H.mono fun m e => by rw [e])) hφ hω unrOut_toCl]
  rcases sign_cases sq with e | e <;> simp [e]

end ArtinAllFieldsLemmas.TrivialRankOneSequence

theorem ArtinAllFieldsProofs.C.trivMeas_holds : ArtinAllFieldsProofs.C.TrivMeas := by
  unfold ArtinAllFieldsProofs.C.TrivMeas
  intros
  apply ArtinAllFieldsLemmas.TrivialRankOneSequence.isMeas <;> assumption

theorem ArtinAllFieldsProofs.C.trivEv_holds : ArtinAllFieldsProofs.C.TrivEv := by
  unfold ArtinAllFieldsProofs.C.TrivEv
  intros
  apply ArtinAllFieldsLemmas.TrivialRankOneSequence.ev <;> assumption

theorem ArtinAllFieldsProofs.C.trivNorm_holds : ArtinAllFieldsProofs.C.TrivNorm := by
  unfold ArtinAllFieldsProofs.C.TrivNorm
  intros
  apply ArtinAllFieldsLemmas.TrivialRankOneSequence.norm <;> assumption
