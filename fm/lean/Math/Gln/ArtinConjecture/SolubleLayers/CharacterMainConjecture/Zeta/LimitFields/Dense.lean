import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.LimitDistribution
noncomputable section
namespace ArtinSoluble.C.Zeta.LimitFieldCharacters
open Z Filter Topology Ultra
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {K : LimitField p} {T : Set (Place p)} {N : ℕ}
  {G : ℕ → Subgroup GQ} {S : ℕ → Set QPlace} {f : K.toSubgroup → Ultra ℂ_[p]} {f' : ℕ → GQ → ℂ_[p]}

theorem span_chars (A : Type) [CommGroup A] [Finite A] :
    Submodule.span (Ultra ℂ_[p]) (Set.range fun χ : A →* ℂ_[p]ˣ => up fun a => (χ a : ℂ_[p])) = ⊤ := by
  have c := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ_[p]
  have := Fintype.ofFinite A
  have := Fintype.ofFinite (A →* ℂ_[p]ˣ)
  have li := (linearIndependent_monoidHom A (Ultra ℂ_[p])).comp (fun χ : A →* ℂ_[p]ˣ => (algebraMap ℂ_[p] (Ultra ℂ_[p])).toMonoidHom.comp ((Units.coeHom _).comp χ))
    fun _ _ e => MonoidHom.ext fun a => Units.ext ((algebraMap ℂ_[p] (Ultra ℂ_[p])).injective (DFunLike.congr_fun e a))
  exact li.span_eq_top_of_card_eq_finrank (by simpa using c)

theorem vanish {C : ℝ} (Θ : (K.toSubgroup → Ultra ℂ_[p]) → Ultra ℂ_[p]) (add : ∀ f k, IsLimFn T f → IsLimFn T k → Θ (f + k) = Θ f + Θ k)
    (smul : ∀ (z : Ultra ℂ_[p]) f, IsLimFn T f → Θ (z • f) = z * Θ f) (b : ∀ f, IsLimFn T f → t.Cond N f → ∀ r : ℝ, (∀ g, ‖f g‖ ≤ r) → ‖Θ f‖ ≤ C * r)
    (e : ∀ χ : K.toSubgroup →* ℂ_[p], IsFinChar T χ → t.Cond N χ → Θ (up χ) = 0) (hf : IsLimFn T f) (c : t.Cond N f) : Θ f = 0 := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 K.isClosed.isCompact
  have step : ∀ f, IsLimFn T f → t.Cond N f → IsLocallyConstant f → Θ f = 0 := by
    intro f hf c lc
    let H : Subgroup K.toSubgroup := {
      carrier := {x | ∀ g, f (g * x) = f g}
      one_mem' := by simp
      mul_mem' := fun a b g => by rw [← mul_assoc, b, a]
      inv_mem' := fun a g => by rw [← a, inv_mul_cancel_right] }
    have : H.Normal := ⟨fun x hx a g => by rw [hf.comm, inv_mul_cancel_left, hx]⟩
    have op : IsOpen (H : Set K.toSubgroup) := H.isOpen_of_mem_nhds (g := 1) <|
      (isCompact_univ.eventually_forall_of_forall_eventually (P := fun x g => f (g * x) = f g) fun g _ => by
        filter_upwards [(lc.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (1, g),
          (lc.comp_continuous continuous_snd).eventually_eq ((1 : K.toSubgroup), g)] with z a b
        exact a.trans ((congrArg f (mul_one g)).trans b.symm)).mono fun x h g => h g trivial
    have := H.quotient_finite_of_isOpen op
    have := QuotientGroup.discreteTopology op
    have cm : ∀ a b : _ ⧸ H, a * b = b * a := by
      rintro ⟨a⟩ ⟨b⟩
      exact QuotientGroup.eq.2 fun g => show f (g * ((a * b)⁻¹ * (b * a))) = _ by rw [← mul_assoc g, hf.comm, inv_mul_cancel_right]
    have lq : IsLocallyConstant (QuotientGroup.mk' H) := (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
    have un : UnrOut T (QuotientGroup.mk' H) := fun w n i m => (QuotientGroup.eq_one_iff i).2 fun g => hf.unr w n g i m
    have lim : ∀ k : _ ⧸ H → Ultra ℂ_[p], IsLimFn T (k ∘ QuotientGroup.mk' H) := fun k =>
      ⟨⟨fun g a b => congrArg (fun x => k (g * x)) (cm a b), fun w n g i m => congrArg k (by rw [map_mul, un w n i m, mul_one])⟩, (lq.comp k).continuous⟩
    suffices ∀ k : _ ⧸ H → Ultra ℂ_[p], Θ (k ∘ QuotientGroup.mk' H) = 0 from
      this (Quotient.lift f fun a b h => by rw [← QuotientGroup.leftRel_apply.1 h a, mul_inv_cancel_left])
    intro k
    let _ : CommGroup (_ ⧸ H) := { mul_comm := cm }
    have m := Submodule.eq_top_iff'.1 (span_chars (p := p) (_ ⧸ H)) k
    induction m using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨χ, rfl⟩ := h
      exact e (((Units.coeHom _).comp χ).comp (QuotientGroup.mk' H)) ⟨lq.comp ((Units.coeHom _).comp χ), fun w n i m => by rw [MonoidHom.comp_apply, un w n i m, map_one]⟩
        fun w n g i m => congrArg ((Units.coeHom _).comp χ) (QuotientGroup.mk_mul_of_mem g fun g => c w n g i m)
    | zero => have := smul 0 f hf; rwa [zero_smul, zero_mul] at this
    | add x y _ _ a b => exact (add _ _ (lim x) (lim y)).trans (by rw [a, b, add_zero])
    | smul z x _ a => exact (smul z _ (lim x)).trans (by rw [a, mul_zero])
  have key : ∀ r > 0, ‖Θ f‖ ≤ C * r := fun r pos => by
    let ρ := fun z : Ultra ℂ_[p] => Classical.epsilon (· ∈ Metric.ball z r)
    have lc : IsLocallyConstant ρ := (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
      filter_upwards [Metric.ball_mem_nhds z pos] with y hy
      simp only [ρ, IsUltrametricDist.ball_eq_of_mem hy]
    have h1 : IsLimFn T (ρ ∘ f) := hf.comp lc.continuous
    have h2 : IsLimFn T (f - ρ ∘ f) := hf.comp₂ h1 (· - ·) continuous_sub
    rw [← sub_add_cancel f (ρ ∘ f), add _ _ h2 h1, step _ h1 (fun w n g i m => congrArg ρ (c w n g i m)) (lc.comp_continuous hf.cont), add_zero]
    exact b _ h2 (fun w n g i m => congrArg (fun z => z - ρ z) (c w n g i m)) r fun g =>
      (mem_ball_iff_norm'.1 (Classical.epsilon_spec (p := (· ∈ Metric.ball (f g) r)) ⟨_, Metric.mem_ball_self pos⟩)).le
  simpa using ge_of_tendsto ((continuous_const.mul continuous_id).continuousWithinAt (s := .Ioi 0) (x := (0 : ℝ))) (eventually_nhdsWithin_of_forall key)

end ArtinSoluble.C.Zeta.LimitFieldCharacters
