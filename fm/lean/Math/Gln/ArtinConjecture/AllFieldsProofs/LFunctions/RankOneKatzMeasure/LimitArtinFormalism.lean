import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.Lemmas
set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.LimitArtinFormalism

open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Filter ArtinAllFieldsProofs.C Ultra Topology

variable {p : ℕ} [Fact p.Prime] {B : Base p} {L : LimitField p} {π : ℕ → Form} {S : Set (Place p)}
  {S' : ℕ → Set QPlace}

theorem exists_set (h : Seq1 B L π S) : ∃ S', IsSetSeq S S' := h.field.exists_setSeq h.level.toIsPrimeSet

theorem ae_le (h : Seq1 B L π S) : ∀ᶠ m in NatHyperfilter, (π m).G ≤ B.E :=
  los_eventually_forall fun s hs => (toGQ_ofSeq_mem_iff_eventually _ s).1 (h.le_E _ ((h.field s).2 hs))

theorem modulus (h : Seq1 B L π S) (star : Bool) (hS : IsSetSeq S S') :
    ∀ᶠ m in NatHyperfilter, B.IsModulus star (π m).G (S' m) (B.P star) := by
  have : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char = p → v ∈ S' m := los_eventually_forall fun v hv =>
    (hS v).1 (h.level.pPlaces_subset ((Place.char_ofSeq v).trans (Germ.coe_eq.2 hv)))
  filter_upwards [this, ae_le h, hS.isFinPl h.field h.level.toIsPrimeSet] with m a b c
  exact B.isModulus star b c a

theorem ae_bound (z : RankOneKatzMeasure B) (h : Seq1 B L π S) (star : Bool) {f : L.toSubgroup → Ultra ℂ_[p]}
    {f' : ℕ → GQ → ℂ_[p]} (hS : IsSetSeq S S') (e : IsFnSeq f f')
    (hf : ∀ᶠ m in NatHyperfilter, IsFn (π m).G (S' m) (f' m)) {r : ℝ} (hr : ∀ g, ‖f g‖ < r) :
    ∀ᶠ m in NatHyperfilter, ‖B.katz star (π m) (S' m) (f' m)‖ ≤ r := by
  have : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (π m).G, ‖f' m g‖ < r :=
    los_eventually_forall fun s hs => (e s ((h.field s).2 hs)).eventually_lt (hr _)
  filter_upwards [this, ae_le h, modulus h star hS, hf, h.rank] with m a b c d n
  exact (z.isKatz _ _ _ _ n b c).bound _ d r fun g hg => (a g hg).le

theorem hasLim (z : RankOneKatzMeasure B) (h : Seq1 B L π S) (star : Bool) {f : L.toSubgroup → Ultra ℂ_[p]}
    {f' : ℕ → GQ → ℂ_[p]} (hc : Continuous f) (hS : IsSetSeq S S') (e : IsFnSeq f f')
    (hf : ∀ᶠ m in NatHyperfilter, IsFn (π m).G (S' m) (f' m)) :
    HasLim (fun m => B.katz star (π m) (S' m) (f' m)) (B.lim star π S f) := by
  obtain ⟨r, -, hr⟩ := (isCompact_range hc).isBounded.exists_pos_norm_lt
  obtain ⟨y, hy⟩ := exists_hasLim (ae_bound z h star hS e hf fun g => hr _ ⟨g, rfl⟩)
  have hk : B.HasKatz star π S f (B.lim star π S f) :=
    Classical.epsilon_spec (p := B.HasKatz star π S f) ⟨y, S', f', hS, e, hf, hy⟩
  obtain ⟨T', k', hT, e', hk', hz⟩ := hk
  refine .of_approx fun r hr => ⟨_, _, hz, by simp [hr.le], ?_⟩
  have := ae_bound z h star (f := f - f) (f' := f' - k') hS (fun s hs => (e s hs).sub (e' s hs))
    (by filter_upwards [hf, hk', hT.unique hS] with m a b c; exact a.comp₂ (c ▸ b) _ continuous_sub)
    (r := r) (by simp [hr])
  filter_upwards [this, hT.unique hS] with m a c
  simpa [c] using a

theorem cont_up {χ : L.toSubgroup →* ℂ_[p]} (h : IsSeqChar S χ) : Continuous (up χ) :=
  (continuous_algebraMap ℂ_[p] _).comp h.cont

end ArtinAllFieldsLemmas.LimitArtinFormalism

namespace ArtinAllFieldsProofs.C

open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Filter Ultra Topology ArtinAllFieldsLemmas.LimitArtinFormalism

theorem ext1_holds : ArtinAllFieldsProofs.C.RankOneArtinFormalism := by
  unfold ArtinAllFieldsProofs.C.RankOneArtinFormalism
  intro p _ B L L₁ π π₁ T z h h₁ hL star
  have hle := h.field.le h₁.field hL
  obtain ⟨t, ht⟩ := (((ae_le h).and hle).mono fun m k => z.extension star _ _ k.1 k.2).choice
  obtain ⟨u, -, hu⟩ := (Ultrafilter.eventually_exists_mem_iff (f := NatHyperfilter) (P := fun u m => t m = u)
    (Polynomial.nthRootsFinset 4 (1 : ℂ_[p])).finite_toSet).1 (ht.mono fun m h => ⟨_, by simpa using h.1, rfl⟩)
  refine ⟨u, ?_, trivial, fun σ σ₁ S N χ k k₁ hχ => ⟨trivial, ?_⟩⟩
  · obtain ⟨m, a, rfl⟩ := (ht.and hu).exists; exact a.1
  intro hN hb I _ α hI hα h1 hinj
  obtain ⟨S', hS⟩ := exists_set k
  obtain ⟨χ', c, e⟩ := hχ.seq _ _ k.field hS
  have l := hasLim z k₁ star (f := fun g => up χ (incl hL g)) (f' := χ')
    ((cont_up hχ).comp (incl hL).continuous) hS
    (fun s hs => e s (hL hs)) ((c.and (k.field.le k₁.field hL)).mono fun m h => h.1.isFn.mono h.2 le_rfl)
  refine l.unique ?_
  choose α' c' e' using fun i => exists_charSeq (α i) (hα i).lc (hα i).unr k.field hS
  refine ((HasLim.const _).mul (HasLim.prod _ fun i _ => hasLim z k star (f' := χ' * α' i)
    ((cont_up hχ).mul (cont_up (hα i).isSeqChar)) hS (fun s hs => (e s hs).mul (IsFnSeq.of_exact (e' i) s hs))
    ((c.and (c' i)).mono fun _ h => (h.1.mul' h.2).isFn))).congr ?_
  have x : ∀ᶠ m in NatHyperfilter, ∀ i, IsChar (σ m).G (S' m) (α' i m) ∧ ∀ g ∈ (σ₁ m).G, α' i m g = 1 := eventually_all.2 fun i =>
    (c' i).and <| los_eventually_forall fun s hs => (e' i s (incl hL ⟨_, (k₁.field s).2 hs⟩) rfl).mono fun m h => h.trans (h1 _ _)
  have y : ∀ᶠ m in NatHyperfilter, ∀ i j, i ≠ j → ∃ g ∈ (σ m).G, α' i m g ≠ α' j m g := eventually_all.2 fun i =>
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun ne => by
      obtain ⟨s, g, hg, eg⟩ := (denseRange_ofSeq p).exists_mem_open
        (L.isOpen.isOpenMap_subtype_val _ (isOpen_ne_fun (hα i).lc.continuous (hα j).lc.continuous))
        (Set.Nonempty.image _ (DFunLike.ne_iff.1 (hinj.ne ne)))
      filter_upwards [e' i s g eg.symm, e' j s g eg.symm, (k.field s).1 (eg ▸ g.2)] with m a b c
      exact ⟨_, c, by rw [a, b]; exact hg⟩
  filter_upwards [ht, modulus k star hS, c, k.rank, k₁.rank, hN, hb, hu, x, y, k.field.relIndex k₁.field,
    h.field.unique k.field, h₁.field.unique k₁.field] with m a md hc n n₁ b bc d x y r eG eG₁
  subst b d
  rw [eG] at md hc x y r
  rw [eG₁] at x r
  exact (a.2 (σ m) (σ₁ m) (S' m) (χ' m) n n₁ eG eG₁ md hc bc I (α' · m) (hI.trans r.symm) x y).symm

end ArtinAllFieldsProofs.C
