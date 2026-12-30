import Gln.GaussianModel.FiniteCovers.Companions.RamifiedPlaces.Defs
import Gln.GaussianModel.FiniteCovers.Companions.RamifiedPlaces.InertiaDepth
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Covers

namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.GaloisCurveConstruction GaussianFoundations.Places Filter MeasureTheory Set
open GaussianFoundations.Rules (IsOpenProfile mass mass_mono)
open GaussianFoundations.Integers (placesOver Cover Realisation)

variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z Z' : Flow} {p : Nat.Primes} {Δ : Finset Z'}

theorem ae_rules {c : GaussianFoundations.Curve L Z} [Crossings.Arith c] {D : PrimeDivisors L Nat.Primes} (e : D.ord p =ᵐ[volume] c.ord p) (q : Onto Z Z') :
    ∀ᵐ v ∂placesOver D p, (∀ u ∈ c.stab v, Z.pos u = 0 → q u ∈ Δ) → Parted (fun w ψ => c.kernel w (ψ ∘ q)) p v Δ ∧
      (2 * Δ.card ≤ (p : ℝ) → ∀ σ ∈ c.stab v, Z.pos σ = 0 → q σ ≠ 1 → Branches D (fun w ψ => c.kernel w (ψ ∘ q)) p v (q σ) (3 * Δ.card)⁻¹) := by
  filter_upwards [ae_liesOver D p, (withDensity_absolutelyContinuous ..).ae_le
    (e.and ((Crossings.ae_apart c p).and ((Crossings.ae_over c p).and (ae_depth c q p))))] with v o ⟨e, apart, loc, depth⟩ sub
  have pos := e ▸ o.pos
  refine ⟨fun w ξ φ ψ a b m i d => apart pos w ξ _ _ (q.isOpenProfile a) (q.isOpenProfile b) ((q.mass_comp (a.sup b).lsc.measurable).trans_lt m)
    (fun z k => q.pos_hom z ▸ i _ k) fun u k zero z => by simpa using d _ (sub u k zero) (q z), fun big σ s zero ne w ψ α a b _ m h ph l => ?_⟩
  have card : 0 < Δ.card := Finset.card_pos.2 ⟨_, sub σ s zero⟩
  have := Crossings.log_pos p
  have deep := depth pos Δ sub big σ⁻¹ (inv_mem s) (by simpa) (by simpa)
  rw [e]
  refine Crossings.redLE_of_excTo (by positivity) ((((Crossings.binomial c).vanishes (loc pos).1.1 (q.isOpenProfile b) (q.isOpenProfile a)
    (isCompact_fibre q (q σ⁻¹)) (by simpa using ne) ph.le fun z k y (i : _ = _) => ?_).of_le ?_).excessUpToDepth_kernel_eq_zero (q.isOpenProfile b).profile (q.isOpenProfile a).profile
    ((q.mass_comp b.lsc.measurable).trans_lt m))
  · simpa [i, Flow.exp, q.pos_hom] using l _ k
  · field_simp; linarith

theorem Parted.perm {K} {v : L.Place} (h : Parted K p v Δ) (g) : Parted (fun w ψ => perm g (K w ψ)) p v Δ := fun w ξ φ ψ a b c d e => by
  simp only [val_perm, ← Hom.map_sup, h w ξ φ ψ a b c d e, Lax.map_top]

theorem Branches.perm {D K} {v : L.Place} {σ : Z} {c} (h : Branches D K p v σ c) (g) : Branches D (fun w ψ => perm g (K w ψ)) p v σ c := by
  simpa [Branches, ReductionLE] using h

variable [Integers.Large L] [AllCrossings] {Θ : Integers.Theta L} {N : Cover Θ Z}

theorem exists_branched (s : Spread Θ Θ.primes) (R : Realisation N L') (θ : Choice Θ.primes N) (q : Onto Z Z') (lie : Z'.Lie) :
    ∃ C : FullCurve Θ.primes Z', Inside N.act q C ∧ C.frob = q ∘ θ ∧ (∀ ψ, C.energy ψ = R.curve.energy (ψ ∘ q)) ∧ C.Sharp ∧
      ∀ (p) (Δ : Finset Z'), (∀ᵐ x ∂placesOver (R.ext.weak.primes Θ.primes) p, ∀ u ∈ R.curve.stab x, Z.pos u = 0 → q u ∈ Δ) →
        (∀ᵐ v ∂placesOver Θ.primes p, Parted C.K p v Δ) ∧ (2 * Δ.card ≤ (p : ℝ) → ∀ σ ≠ 1,
          placesOver (R.ext.weak.primes Θ.primes) p {x | ∃ u ∈ R.curve.stab x, Z.pos u = 0 ∧ q u = σ} ≤
            placesOver Θ.primes p {v | Branches Θ.primes C.K p v σ (3 * Δ.card)⁻¹}) := by
  obtain ⟨M, K, energy, good, per⟩ := R.curve.exists_curve q (s.ord_eq R) lie
  have := Zeros.riemann Main.riemann; have := Crossings.arith (arithmetic R)
  have := SlidingFunctions.Curves.sharp_quotient q (s.ord_eq R) M K per
  obtain ⟨S, sep, mem, h⟩ := Motives.GaloisCurveConstruction.exists_copy M Θ.primes
  obtain ⟨t, div, dom, alg⟩ := exists_span R sep Θ.primes.div
  replace alg {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) := alg _ (mem o m) (K w ψ ▸ (R.curve.factor w).alg_K _)
  have act u {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : N.act u (t.j (t.inv (M.K w ψ))) = t.j (t.inv (M.K w (Z'.shift (q u) ψ))) := by
    rw [(alg o m).2, K, K]; congr 2
    exact ((R.curve.factor w).tr_K (q.isOpenProfile o).profile u).trans (congrArg _ (by ext; simp [Flow.shift]))
  obtain ⟨C, g, f, e, k⟩ := h t dom div (q ∘ θ) (q.hom.continuous.measurable.comp θ.measurable') (fun x => (q.pos_hom _).trans (θ.pos x))
    fun p => (θ.period p).mono fun v h w ψ o m => (congrArg (val v ·) (act _ o m).symm).trans (h _ _ (alg o m).1)
  have down {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : C.K w ψ = t.j (t.inv (M.K w ψ)) := by simp [k, o, m]
  have up {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) := (dom _ (mem o m)).trans (K w ψ)
  have inS {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : t.inv (M.K w ψ) ∈ (t.i ·) ⁻¹' S := by rw [mem_preimage, dom _ (mem o m)]; exact mem o m
  replace sep := t.i.isometry.isEmbedding.isSeparable_preimage sep
  refine ⟨C, ⟨fun w ψ => ?_, fun u w ψ o m => by simpa [k, o, m, o.shift] using act u o m⟩, f, e ▸ energy,
    (SlidingFunctions.Curves.sharp_copy t div M C g.le fun o m => ⟨_, dom _ (mem o m), (down o m).symm⟩).1, fun p Δ sub => ?_⟩
  · rw [k]; split_ifs with h; exacts [(alg h.1 h.2).1, by simp]
  have rules := sub.mp (ae_rules (s.ord_eq R p) q)
  refine ⟨(ae_approaches sep (div p) rules).mono fun v ⟨l, r, a⟩ w ξ φ ψ o o' m i d => ?_, fun big σ ne => ?_⟩
  · have m₁ := (mass_mono o.profile (o.sup o').profile le_sup_left).trans_lt m; have m₂ := (mass_mono o'.profile (o.sup o').profile le_sup_right).trans_lt m
    rw [down o m₁, down o' m₂]
    exact a.sup (inS o m₁) (inS o' m₂) (r.mono fun x r => by rw [up o m₁, up o' m₂]; exact r.1 w ξ φ ψ o o' m i d)
  obtain ⟨A, -, le, near⟩ := exists_approaches (D' := R.ext.weak.primes Θ.primes) sep (div p)
    {x | Branches (R.ext.weak.primes Θ.primes) (fun w ψ => R.curve.kernel w (ψ ∘ q)) p x σ (3 * Δ.card)⁻¹}
  refine (measure_mono_ae (rules.mono fun x r => ?_)).trans (le.trans (measure_mono fun v i w ψ α o o' m m' h ph k => ?_))
  · rintro ⟨u, m, zero, rfl⟩; exact r.2 big u m zero ne
  obtain ⟨l, r, a⟩ := near v i
  have card : 0 < Δ.card := let ⟨_, s⟩ := sub.exists; Finset.card_pos.2 ⟨_, s 1 (one_mem _) (by simp)⟩
  have := Crossings.log_pos p
  rw [down o m, down o' m']
  exact a.redLE (inS o m) (inS o' m') tendsto_const_nhds (by positivity) (mem_of_superset r fun x r => by
    rw [mem_ofPred_eq, up o m, up o' m']; exact r w ψ α o o' m m' h ph k)

end FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
