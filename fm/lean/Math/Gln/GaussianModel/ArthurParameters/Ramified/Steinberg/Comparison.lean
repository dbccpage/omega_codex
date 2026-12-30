import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.MatchingPairs
import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.PeakPoint
import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.CountableCharacters

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Steinberg
open NumberField Matrix MeasureTheory Filter Topology Chevalley Module Arithmetic
open GaussianFoundations.Ideles (Place)
open KatoIdentity (step localRep)
open scoped AdeleRing Pointwise InnerProductSpace CompactlySupported
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {E F H J : Type} [Field E] [NumberField E]
  [Field F] [NumberField F] [Algebra E F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {v u : Place E} {w u' : Place F} {χ η : ι → ℂˣ}
  {c : Convenient v w} {θ : Gal(F/E)} {m : ℕ} {S : Splitting G θ m} {L : Subgroup (G.points 𝔸[E])} {L' : Subgroup (G.points 𝔸[F])} {b : below (algebraMap E F) u' = u}

theorem Focus.converges {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R] [MeasurableSpace R] [BorelSpace R] [LocallyCompactSpace R]
    [SecondCountableTopology R] {ρ : Measure R} [ρ.IsHaarMeasure] [ρ.IsMulRightInvariant] {S : Level (G.points 𝔸[E]) R} {ℓ : Tame v} {ℓ' T ψ}
    (f : Focus G ℓ' (localRep G u) η T) (h : Tamed G v S) (h' : Tamed G u S) (ne : v ≠ u) (d : Damps ρ ψ) (tight : ¬Escapes G ℓ χ) :
    ∀ᶠ P in peakingPolynomialFilter C χ, ∀ᶠ k : ℕ in atTop, ∃ B, Converges G ℓ (localRep G v) χ (T * S.smooth ρ (automorphic G E) ψ)
      ((T * S.smooth ρ (automorphic G E) ψ) ^ k * evalAt (shift G ℓ (localRep G v)) P) B := by
  obtain ⟨-, iso, key⟩ := f.isolated h h' ne d tight
  refine Steinberg.converges iso ((countable_joint G ℓ ℓ' η ne).mono ?_)
  rintro χ ⟨φ, e, a⟩
  obtain ⟨p, q⟩ := key e.1 a
  exact ⟨φ, Acts.isSmooth (S.conv_test_one (G.haar E) ρ (automorphic G E) ψ ▸ p) e.1, e, (f.acts e.1).1 q⟩

theorem bijOn_principal (h : Descends G θ) : Set.BijOn (fun p : Σ _ : Unit, _ ⧸ (principal G E F).Λ => (principal G E F).emb p.2) .univ {x | spin G θ x = x} :=
  ⟨Sigma.forall.2 fun _ => QuotientGroup.forall_mk.2 fun g _ => congrArg QuotientGroup.mk (twist_extend G θ g),
    Sigma.forall.2 fun _ => QuotientGroup.forall_mk.2 fun a _ => Sigma.forall.2 fun _ => QuotientGroup.forall_mk.2 fun b _ e =>
      congrArg _ (QuotientGroup.eq.2 ((extend_mem_rational G (F := F)).1 (by rw [map_mul, map_inv]; exact QuotientGroup.eq.1 e))),
    fun x e => let ⟨g, e⟩ := h x e; ⟨⟨(), g⟩, trivial, e⟩⟩

variable (h : Lifts₂ G c S b L L')

theorem pair_mul {B B' : Type} [Monoid B] [Monoid B'] {p t : B} {p' t' : B'} (c : Commute p t) (c' : Commute p' t') (a a') (k : ℕ) :
    (p' * (a' * t' ^ k) * p', fun _ : Unit => p * (a * t ^ k) * p) = (p' * a' * p', fun _ => p * a * p) * (t', fun _ => t) ^ k :=
  Prod.ext (by simp [mul_assoc, (c'.pow_right k).eq]) (funext (by simp [mul_assoc, (c.pow_right k).eq]))

set_option maxHeartbeats 400000 in
theorem Lifts₂.exists_test (η) : ∃ (ℓ : Tame u') (η' : ι → ℂˣ) (T : Operator (G.measure E)) (T' : Operator (G.measure F)), Focus G (bare u) (localRep G u) η T ∧
    Focus G ℓ (localRep G u') η' T' ∧ ∀ {Λ}, Λ ≤ contracting C → (∀ μ ∈ Λ, ∀ a b, G.wt a ⬝ᵥ μ = G.wt b ⬝ᵥ μ → G.wt a = G.wt b) → ∀ {P}, P ∈ polys Λ → ∀ k : ℕ,
    ∃ Z : Set (G.points 𝔸[E]), IsCompact Z ∧ ∀ N : ℕ,
      (proj (automorphic G F) h.toLifts.ascent.S'.K * (evalAt (shift G (.whole w) (localRep G w)) (P ^ N * P) * T' ^ (k * (N + 1))) * proj (automorphic G F) h.toLifts.ascent.S'.K,
        fun _ : Unit => proj (automorphic G E) h.toLifts.ascent.S.K * (evalAt (shift G c.tame (localRep G v)) (P ^ N * P) * T ^ (k * (N + 1))) * proj (automorphic G E) h.toLifts.ascent.S.K) ∈
      Submodule.span ℂ {p | ∃ a ∈ Z ^ (N + 1), ∃ a', Matched h.toLifts.ascent (spin G θ) (SameFlat G <| extend G E F ·) a a' ∧
        p = (coset (automorphic G F) h.toLifts.ascent.S'.K a', fun _ => coset (automorphic G E) h.toLifts.ascent.S.K a)} := by
  obtain ⟨ℓ, η', T, T', f, f', Y, cY, longer⟩ := h.exists_focus η
  refine ⟨ℓ, η', T, T', f, f', fun {Λ} sub generic P mem k => ?_⟩
  obtain ⟨Z, compact, span⟩ := exists_span h.toLifts (Rel := h.Rel) (V := fun _ : Unit => Lp ℂ 2 (G.measure E)) (fun μ z p q r y => by
      obtain ⟨index, M, good⟩ := h.matching y μ z p q r
      refine ⟨index, by rw [map_mul, h.toLifts.tamed.real, h.tamed.real, mul_one], by rw [map_mul, h.toLifts.tamed'.real, h.tamed'.real, mul_one], M, fun c => (good c).1, fun c g => ?_⟩
      simp only [map_mul (extend G E F), map_inv]; exact (good c).2.translate _)
    sub generic mem (automorphic G F) fun _ => automorphic G E
  refine ⟨_, isCompact_pow (compact.union cY) (1 + k), fun N => ?_⟩
  rw [pair_mul (f.commute (h.tamed.commute_level _ (automorphic G E))) (f'.commute (h.tamed'.commute_level _ (automorphic G F)))]
  have le : Z ^ (N + 1) * Y ^ (k * (N + 1)) ⊆ ((Z ∪ Y) ^ (1 + k)) ^ (N + 1) := by
    rw [← pow_mul, add_mul, one_mul, pow_add (Z ∪ Y) (N + 1)]
    gcongr <;> simp
  refine SetLike.le_def.1 (show h.pairs _ ≤ _ from Submodule.span_mono ?_) (longer _ _ (span N) (k * (N + 1)))
  exact fun _ ⟨a, m, a', r, e⟩ => ⟨a, le m, a', by simpa only [map_one, mul_one] using r 1, e⟩

set_option maxHeartbeats 800000 in
theorem Lifts₂.occurs (descends : Descends G θ) {ρ : Measure (RealGroup G E)} [ρ.IsHaarMeasure] [ρ.IsMulRightInvariant] {ψ φ} (d : Damps ρ ψ) (tight : ¬Escapes G c.tame χ)
    (first : IsEigen G c.tame (localRep G v) χ φ) (second : IsEigen G (bare u) (localRep G u) η φ) (acts : Acts φ (h.toLifts.ascent.S.smooth ρ (automorphic G E) ψ) 1) :
    Occurs G (.whole w) χ := by
  by_contra no
  obtain ⟨X⟩ := exists_truncation G θ S
  obtain ⟨ℓ, η', T, T', f, f', span⟩ := h.exists_test η
  have ne : w ≠ u' := fun e => h.ne (c.below_eq.symm.trans (e ▸ b))
  obtain ⟨comm, iso, key⟩ := f.isolated h.toLifts.tamed h.tamed h.ne d tight
  have tight' : ¬Escapes G (.whole w) χ := fun ⟨φ, a, b, _⟩ => no ⟨φ, a, b⟩
  obtain ⟨comm', iso', -⟩ := f'.isolated (χ := χ) (ℓ := .whole w) h.toLifts.tamed' h.tamed' ne (d.tensor _) tight'
  obtain ⟨Λ, sub, generic, often⟩ := frequently_peakingPolynomialFilter (C := C) χ (Finset.univ.image fun p : n × n => G.wt p.1 - G.wt p.2)
  obtain ⟨P, mem, p, q⟩ := (often.and_eventually ((f'.converges (χ := χ) (ℓ := .whole w) h.toLifts.tamed' h.tamed' ne (d.tensor _) tight').and
    (f.converges h.toLifts.tamed h.tamed h.ne d tight))).exists
  obtain ⟨k, ⟨B', lim'⟩, B, lim⟩ := (p.and q).exists
  obtain ⟨rank, ⟨_, x, y, hx, hy, trace⟩, zero⟩ := lim.hasTrace iso
  suffices rank = 0 by
    obtain ⟨x, ne, exact⟩ := exists_exact first.1 (iso.tight φ first (by simpa using ((f.acts first.1).2 second).mul acts))
    exact ne ((zero this).le ⟨by simpa using exact _ _ (((f.acts first.1).2 second).mul acts), fun μ p => exact _ _ (first.2 μ p)⟩)
  have fix {x} (e : (T * h.toLifts.ascent.S.smooth ρ (automorphic G E) ψ) x = x) : h.toLifts.ascent.S.smooth ρ (automorphic G E) ψ x = x := by
    simpa [Acts, sub_eq_zero] using (key (φ := fun _ => x) (fun _ => rfl) (by simp only [Acts, e]; simp)).1
  obtain ⟨Z, compact, span⟩ := span sub (fun μ m a b e => sub_eq_zero.1 (generic μ m _ (by simp) (by simp [e]))) mem k
  have r := lim.rapid iso (polys_mono sub mem)
  have r' := lim'.rapid iso' (polys_mono sub mem)
  simp only [comm.symm.mul_pow, comm'.symm.mul_pow, ← mul_assoc] at r r'
  have := Cutoff.count (U := h.toLifts.ascent) (σ := spin G θ) (Flat := (SameFlat G <| extend G E F ·)) (r' := 0) ρ ψ k
    ⟨X.height, X.measurable, fun k m x => X.level k x (S.toMulEquiv.map_eq_one_iff.1 m.2) (h.level'.integral k m.1), X.lipschitz, X.τ, X.smooth, X.compact, X.zero, X.mean⟩
    (G.measure F) (fun _ : Unit => Change.principal G E F) (h.toLifts.ascent.continuous_θ.quotient_map' _) (isHomeomorph_twist G θ).surjective (spin_smul G θ) (bijOn_principal descends)
    X.slim'.proper
    (fun _ => by convert X.slim.proper using 4 with x; exact congrArg (Change.principal G E F).emb x.out_eq'.symm) d compact span
    r' (fun _ => r) (fun x y => ?_) fun _ => ⟨_, x, y, (fix <| hx ·), (fix <| hy ·), trace⟩
  · simpa using this.symm
  rw [lim'.eq_rankOne (u := 0) ?_ (by simp)]
  · simp
  rw [Submodule.span_zero_singleton, Submodule.eq_bot_iff]
  exact fun y m => by_contra fun ne => no ⟨_, isSmooth_const _ _, fun _ => norm_smul_inv_norm (𝕜 := ℂ) ne, fun μ p =>
    tendsto_const_nhds_iff.2 (sub_eq_zero.2 ((Submodule.smul_mem _ _ m).2 μ p))⟩

end ArthurParameters.Change.Steinberg
