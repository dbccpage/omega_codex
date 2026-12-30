import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Words
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Lift
noncomputable section
namespace ArtinAllFields.EisensteinLadder.SymbolTracePairing
open PowerSeries
variable {n : ℕ} {A Ω Γ : Type} [CommRing A] [Field Ω] [Monoid Γ]

theorem trace_comm {t : A} (a b : Cone n t) : (a * b).m.trace = (b * a).m.trace := by
  simp only [Matrix.trace, Matrix.diag, Cone.mul_m]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (a.m _ _)]
  congr 1
  exact if_congr (by unfold Same; tauto) rfl rfl

abbrev ev (Γ : Type) [Monoid Γ] : FreeMonoid Γ →* Γ := FreeMonoid.lift id

theorem exists_trace {x : ConeRepresentation n Γ Ω} {T : Γ → Ω⟦X⟧} (hT : IsTrace T) {m : ℕ} (hm : 2 ≤ m) {r} (h : LiftsBy x T m r) :
    ∃ e : FreeMonoid Γ → Ω, IsTrace e ∧
      ∀ g h, coeff (m + 2 * n) (gram T (ev Γ ∘ g) (ev Γ ∘ h)) = pairing (full (x.comp (ev Γ))) e g h := by
  have : ∀ w, ∃ e, T (ev Γ w) = (FreeMonoid.lift r w).m.trace + X ^ m * e := fun w =>
    (h.dvd w.toList).imp fun e he => by simp [← he, FreeMonoid.lift_apply]
  choose e he using this
  have hr : (red.toMonoidHom.comp (FreeMonoid.lift r)) = x.comp (ev Γ) := FreeMonoid.hom_eq fun g => by simp [h.red_eq]
  obtain ⟨ε, hε⟩ := gram_full (x.comp (ev Γ)) (FreeMonoid.lift r) (DFunLike.congr_fun hr) e hm
  refine ⟨fun w => (ε : ℤ) * constantCoeff (e w), fun g h => ?_, fun g h => ?_⟩
  · have := hT (ev Γ g) (ev Γ h)
    rw [← map_mul, ← map_mul, he, he, map_mul, map_mul, trace_comm, add_right_inj] at this
    simp only [mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) this]
  · obtain ⟨G, h1, h2⟩ := hε g h
    simp only [← he] at h1
    simp only [gram, map_mul] at h1
    rw [show gram T (ev Γ ∘ g) (ev Γ ∘ h) = _ from h1, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff, h2]
    simp only [pairing, onRel, Finset.mul_sum, mul_left_comm]

theorem of_trace [CharZero Ω] (ι : A →+* Ω) (hι : Function.Injective ι) (x : ConeRepresentation n Γ A) (hu : ∀ g, IsUnit (x g))
    {m : ℕ} (hm : 2 ≤ m) {s : (Option (Full n) → Γ) → (Option (Full n) → Γ) → A} {e : Γ → Ω} (he : IsTrace e)
    (hs : ∀ g h, ι (s g h) = pairing (full (x.push ι)) e g h)
    (𝒟 : Fields A) (heff : ∀ g h, Effaced 𝒟 x (Set.range g ∪ Set.range h) (m + 2 * n) (s g h))
    {ℓ : HighLetters n → Γ} {δ : A} (hℓ : Indep 𝒟 x ℓ δ) (hδ : δ ≠ 0) :
    s (highTuple ℓ false) (highTuple ℓ true) = 0 := by
  have : IsDomain A := hι.isDomain ι
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra A K), IsFractionRing A K :=
    ⟨FractionRing A, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨_, hj⟩ : ∃ _ : Algebra K Ω, ∀ a, algebraMap K Ω (algebraMap A K a) = ι a :=
    ⟨(IsFractionRing.lift hι).toAlgebra, IsFractionRing.lift_algebraMap hι⟩
  have : CharZero K := (algebraMap K Ω).charZero
  obtain ⟨π, hπ⟩ := (Algebra.linearMap K Ω).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap K Ω).injective)
  have hrel : ∀ g i, rel (full (x.push ι)) g i = algebraMap K Ω (rel (full (x.push (algebraMap A K))) g i) := by
    intro g i
    rw [DeterminantDerivatives.map_rel]
    congr 1
    ext g a
    exact (hj _).symm
  have H : ∀ g h, pairing (full (x.push (algebraMap A K))) (π ∘ e) g h = algebraMap A K (s g h) := fun g h => by
    refine Eq.trans ?_ (LinearMap.congr_fun hπ _)
    change _ = π (algebraMap K Ω (algebraMap A K (s g h)))
    rw [hj, hs]
    simp only [pairing, onRel, hrel, ← map_mul, ← Algebra.smul_def, map_sum, map_smul]
    rfl
  obtain ⟨𝒟', h1, h2⟩ := 𝒟.localise (nonZeroDivisors A) zero_notMem_nonZeroDivisors K x
  apply IsFractionRing.injective A K
  rw [← H, map_zero]
  exact words_high 𝒟' _ (fun g => (hu g).map (Cone.map _ (map_zero _))) (fun g h => congrArg π (he g h)) hm
    (fun g h => H g h ▸ h1 _ _ _ (heff g h)) (h2 _ ℓ δ (mem_nonZeroDivisors_of_ne_zero hδ) hℓ)

theorem main {Γ : Type} [Group Γ] [CharZero Ω] (hn : 0 < n) (ι : A →+* Ω) (hι : Function.Injective ι) (x : ConeRepresentation n Γ A)
    {T : Γ → Ω⟦X⟧} (hT : ∀ m, IsArc (x.push ι) T m) (h2 : ∃ r, LiftsBy (x.push ι) T 2 r) {m : ℕ} (hm : 2 ≤ m)
    {s : (Option (Full n) → Γ) → (Option (Full n) → Γ) → A}
    (hG : ∀ g h : Option (Full n) → Γ, X ^ (m + 2 * n) ∣ gram T g h)
    (hs : ∀ g h, ι (s g h) = coeff (m + 2 * n) (gram T g h))
    (𝒟 : Fields A) (heff : ∀ g h, Effaced 𝒟 x (Set.range g ∪ Set.range h) (m + 2 * n) (s g h))
    {ℓ : HighLetters n → Γ} {δ : A} (hℓ : Indep 𝒟 x ℓ δ) (hδ : δ ≠ 0) :
    s (highTuple ℓ false) (highTuple ℓ true) = 0 := by
  have : ∀ k, 2 ≤ k → k ≤ m → ∃ r, LiftsBy (x.push ι) T k r := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => h2
    | succ k hk ih =>
      intro hkm
      obtain ⟨r, hr⟩ := ih (by omega)
      exact (hr.succ hn hk (hT _) fun g h => (pow_dvd_pow _ (by omega)).trans (hG g h)).imp fun _ h => h.1
  obtain ⟨r, hr⟩ := this m hm le_rfl
  obtain ⟨e, he, H⟩ := exists_trace (hT 0).trace hm hr
  have hw : ∀ b, ev Γ ∘ highTuple (FreeMonoid.of ∘ ℓ) b = highTuple ℓ b := fun b => funext fun i => by
    simp [highTuple]
  rw [← hw, ← hw]
  refine of_trace ι hι (x.comp (ev Γ)) (fun g => (Group.isUnit _).map x) hm (s := fun g h => s (ev Γ ∘ g) (ev Γ ∘ h))
    he (fun g h => (hs _ _).trans (H g h)) 𝒟 (fun g h ξ hξ β γ hS => heff _ _ ξ hξ β γ ?_) (ℓ := FreeMonoid.of ∘ ℓ) hℓ hδ
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  exacts [hS _ (.inl ⟨i, rfl⟩), hS _ (.inr ⟨i, rfl⟩)]

end ArtinAllFields.EisensteinLadder.SymbolTracePairing
