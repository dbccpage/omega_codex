import Gln.GaussianModel.FiniteCovers.Assembly.CoverTheorems
import Gln.GaussianModel.Foundations.MotivesFromCodes

noncomputable section
namespace FiniteCoverTheory.Join
open GaussianFoundations GaussianFoundations.Integers Filter LanglandsGroupTheory FiniteCoverTheory.Statement Polynomial GaussianFoundations.SlidingFunctions.Systems
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.SlidingFunctions (IsFrobAt System Motive)
open LanglandsGroupTheory.Forms (IsSpectrum)
open Maass.Legs (primesAbove eventually_primesAbove)

variable {F : Type} [Field F] [NumberField F] {k : IntermediateField ℚ Qbar} [NumberField k] {e : k ≃+* F} {α β : Ideles.Place F → Multiset ℂ}
  {v : Ideles.Place F} {a ℓ : ℕ} [Fact ℓ.Prime] {V : System k ℓ} {j : ℚ_[ℓ] →+* ℂ} (U : Motive V j) {x : GalQ → ℂ}

theorem sections : SlidingFunctions.Relations ∧ SlidingFunctions.Weights := by
  obtain ⟨_, _, _, ⟨Θ⟩, h⟩ := exists_equipped
  obtain ⟨_, _, abs⟩ := CountablyMany.exists_absolute Θ
  obtain ⟨_, _, _, _, S, -⟩ := exists_stage h abs
  exact S.ground.sections.2

scoped instance instRelations : SlidingFunctions.Relations := sections.1
scoped instance instWeights : SlidingFunctions.Weights := sections.2

def scale (a : ℕ) (v : Ideles.Place F) : ℂ := (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ a

theorem scale_ne_zero : scale a v ≠ 0 := by simp [scale, Ideal.absNorm_eq_zero_iff, v.ne_bot]

theorem rpow_half (n a : ℕ) : (n : ℝ) ^ (((a : ℤ) : ℝ) / 2) = √n ^ a := by
  rw [Real.rpow_div_two_eq_sqrt _ n.cast_nonneg]; simp

theorem roots_polynomial : (polynomial α a v).roots = (α v).map (scale a v * ·) := by
  rw [← roots_multiset_prod_X_sub_C (Multiset.map ..), Multiset.map_map]; rfl

variable (e x a α) in
def Matches : Prop := ∀ᶠ v in cofinite, ∀ σ, IsFrobAt (under e v) σ → eigen x σ.1 = (α v).map (scale a v * ·)

theorem Matches.unique (h : Matches e α a x) (k : Matches e β a x) : ∀ᶠ v in cofinite, α v = β v := (h.and k).mono fun _ h =>
  Multiset.map_injective (mul_right_injective₀ scale_ne_zero) ((h.1 _ (Ideals.isFrobAt_frobAt _)).symm.trans (h.2 _ (Ideals.isFrobAt_frobAt _)))

theorem matches_iff : Matches e α a U.char ↔ ∀ᶠ v in cofinite, ∀ σ, IsFrobAt (under e v) σ →
    α v = (U.ρ σ).charpoly.roots.map (· / (((v.asIdeal.absNorm : ℝ) ^ (((a : ℤ) : ℝ) / 2) : ℝ) : ℂ)) := by
  refine eventually_congr (.of_forall fun v => forall₂_congr fun σ _ => ?_)
  rw [eigen_char, rpow_half, Complex.ofReal_pow, ← scale]
  constructor <;> intro h <;> simp [h, scale_ne_zero, mul_div_cancel₀]

variable (e V) in
theorem eventually_goodAt : ∀ᶠ v in cofinite, V.GoodAt (under e v) := (under e).injective.tendsto_cofinite.eventually V.eventually_goodAt

variable {U} in
theorem weight_unique {w w' : ℤ} (h : U.HasWeight w)
    (k : ∀ᶠ v in cofinite, ∀ σ, IsFrobAt (under e v) σ → ∀ z ∈ eigen U.char σ.1, ‖z‖ = (v.asIdeal.absNorm : ℝ) ^ ((w' : ℝ) / 2)) : w = w' := by
  obtain ⟨v, k, good⟩ := (k.and (eventually_goodAt e V)).exists
  have f := Ideals.isFrobAt_frobAt (self := @ideals _ ‹_›) (under e v)
  obtain ⟨z, m⟩ := Multiset.card_pos_iff_exists_mem.1 (show 0 < (U.ρ (frobAt (under e v))).charpoly.roots.card by
    simpa [IsAlgClosed.card_roots_eq_natDegree] using U.irreducible.1)
  have l : (1 : ℝ) < v.asIdeal.absNorm := mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  simpa [normOf_under, Real.rpow_right_inj (one_pos.trans l) l.ne'] using (h _ _ good f z m).symm.trans (k _ f z (by rwa [eigen_char]))

variable {U} in
theorem Matches.isWeil (h : Matches e α a U.char) (w : U.HasWeight a) : IsWeil α a := by
  obtain ⟨E, n, mem⟩ := (V.relations j).field
  obtain ⟨-, -, pure⟩ := Fourth.purity k ℓ V j U
  refine ⟨E, n, (h.and (eventually_goodAt e V)).mono fun v ⟨h, good⟩ => ?_⟩
  have f := Ideals.isFrobAt_frobAt (self := @ideals _ ‹_›) (under e v)
  replace h := roots_polynomial.trans (h _ f).symm
  refine ⟨SlidingFunctions.Traces.coeff_mem (F := E.toSubring) (monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)
    (SlidingFunctions.Traces.esymm_mem (F := E) (s := (polynomial α a v).roots) fun r => ?_), fun z m => ?_⟩
  · rw [h, ← U.isMotive.isChar.apply_pow (frobAt _).2]
    exact mem _ U.char_mem _ (((V.relations j).frobPow good f).pow r)
  · rw [h, eigen_char] at m
    exact (pure _ _ good f z m).imp_right fun k y i => by rw [k y i, w _ _ good f z m, normOf_under, rpow_half]

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}

def Carried (Λ : Labels N F) (α : Ideles.Place F → Multiset ℂ) : Prop := ∃ d, ∃ ρ : Unitary Λ.group d, Still ρ ∧ HasEigenvalues Λ ρ α

theorem still_iff {H : Subgroup Z} {d} {ρ : Unitary H d} : Still ρ ↔ ∀ t (x : H), x.1 = Z.real t → ∀ z ∈ (ρ x).1.charpoly.roots, z = 1 := by
  refine forall₃_congr fun t x _ => ⟨fun h z m => ?_, fun h => eq_one_of_trace ?_⟩
  · have := isRoot_of_mem_roots m
    simp_all [Matrix.charpoly_one, sub_eq_zero]
  · rw [Matrix.trace_eq_sum_roots_charpoly, Multiset.eq_replicate_card.2 h]
    simp [IsAlgClosed.card_roots_eq_natDegree]

theorem carried_iff {Λ : Labels N F} : Carried Λ α ↔
    ∃ s, IsSpectrum s ∧ (∀ t (x : Λ.group), x.1 = Z.real t → ∀ z ∈ s x, z = 1) ∧ ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → s u = α v := by
  refine ⟨fun ⟨d, ρ, s, h⟩ => ⟨_, Forms.isSpectrum_iff.2 ⟨d, ρ, rfl⟩, still_iff.1 s, h⟩, fun ⟨_, i, s, h⟩ => ?_⟩
  obtain ⟨d, ρ, rfl⟩ := Forms.isSpectrum_iff.1 i
  exact ⟨d, ρ, still_iff.2 s, h⟩

theorem Carried.add {Λ : Labels N F} : Carried Λ α → Carried Λ β → Carried Λ (α + β) := by
  simp only [carried_iff]
  exact fun ⟨_, i, s, h⟩ ⟨_, j, t, k⟩ => ⟨_, i.add j, fun _ x e z m => (Multiset.mem_add.1 m).elim (s _ x e z) (t _ x e z),
    (h.and k).mono fun _ h u f => congr($(h.1 u f) + $(h.2 u f))⟩

variable [Sheaves L] [Places L] {S : Stage L Z} {Λ : Labels S.E.toCover F} (n : S.FrobeniusCompatibleLabels e Λ)
include n

theorem eventually_eigen : ∀ᶠ p in cofinite, ∀ v ∈ primesAbove F p, ∃ z u, S.T.InClass p z ∧ u.1 = z ^ primeDegree v ∧ Λ.IsFrob v u ∧
    ∀ σ, IsFrobAt (under e v) σ → eigen U.char σ.1 = (U.ρ (toGalois n u)).charpoly.roots := by
  filter_upwards [eventually_exists_isFrob_isFrobAt_mem_inertia n, eventually_primesAbove.2 (eventually_goodAt e V), Motives.eventually_primes_iff.2 (Links.eventually_good (S := V))]
    with p h at𝔭 good v m
  obtain ⟨z, u, σ, cls, pow, f, frob, near⟩ := h v m
  refine ⟨z, u, cls, pow, f, fun τ t => .trans (eigen_congr fun r => ?_) (eigen_char ..)⟩
  rw [(((System.goodAt_iff.1 (at𝔭 v m)).isGood j).of_mem (V.isChar j) U.char_mem).frobAt_pow U.isMotive.isChar.mem_classes t frob]
  exact (((good.isGood j).of_mem (V.isChar j) U.char_mem).apply_pow (σ := (toGalois n u).1) near r).symm

theorem exists_carried : ∃ a : ℕ, U.HasWeight a ∧ ∃ α, Matches e α a U.char ∧ Carried Λ α := by
  have := S.ground.large
  obtain ⟨_, M, packets⟩ := S.ground.finally_packets
  obtain ⟨w, π, r⟩ := (packets _ S.E (IsAbsolute.le (N := S.E.toCover) S.absolute M)).theorems.one U
  obtain ⟨w', pos, weight⟩ := SlidingFunctions.PureMotives.exists_weight U.isMotive
  obtain rfl : w' = w := weight_unique (e := e) (SlidingFunctions.PureSystem.hasWeight_iff.2 weight) <| (eventually_goodAt e V).mono fun v good σ f => by
    rw [eigen_char, ← normOf_under e]; exact r.weight _ σ good f
  lift w' to ℕ using pos
  let α (v : Ideles.Place F) := (eigen U.char (frobAt (under e v)).1).map (· / (((v.asIdeal.absNorm : ℝ) ^ (((w' : ℤ) : ℝ) / 2) : ℝ) : ℂ))
  let c : Λ.group →ₜ* SlidingFunctions.Packets.pre S.T k.fixingSubgroup :=
    ⟨Subgroup.inclusion fun z => (n.mem_iff z).1, continuous_subtype_val.subtype_mk _⟩
  refine ⟨w', r.weight, α, (matches_iff U).2 (eventually_primesAbove.1 ((eventually_eigen U n).mono fun p h v m σ f => ?_)), _,
    (π.comp (SlidingFunctions.Packets.colour S.T k)).comp c, fun t x h => ?_, hasEigenvalues_of_exists (eventually_primesAbove.1 ?_)⟩
  · obtain ⟨-, u, -, -, -, same⟩ := h v m
    rw [← eigen_char, same σ f, ← same _ (Ideals.isFrobAt_frobAt _)]
  · exact (congrArg π (Subtype.ext (show Z.phase x = 1 by simp [h, Z.phase_apply, Z.real_neg]))).trans (map_one π)
  · filter_upwards [eventually_eigen U n, Motivic.eventually_matches U S.T r] with p h roots v m
    obtain ⟨z, u, cls, pow, f, same⟩ := h v m
    obtain ⟨y, eq, roots⟩ := (roots z cls).2 (primeDegree v) (toGalois n u) (pow ▸ (inv_mul_cancel (S.T.galois u)).symm ▸ one_mem _)
    obtain rfl : y = c u := Subtype.ext (eq.trans pow.symm)
    refine ⟨u, f, roots.trans ?_⟩
    rw [← same _ (Ideals.isFrobAt_frobAt _), ← Nat.cast_pow, ← pnorm_eq_pow m]

theorem Matches.carried (h : Matches e α a x) (c : IsChar k.fixingSubgroup x) (motives : ∀ u ∈ pieces k.fixingSubgroup x, IsMotive j k.fixingSubgroup u)
    (w : IsWeil α a) : Carried Λ α := by
  suffices ∀ s ≤ pieces k.fixingSubgroup x, ∃ β, Matches e β a s.sum ∧ Carried Λ β by
    obtain ⟨β, m, d, ρ, s, eigen⟩ := this _ le_rfl
    rw [Characters.sum_pieces c] at m
    exact ⟨d, ρ, s, (eigen.and (m.unique h)).mono fun _ h => h.2 ▸ h.1⟩
  have char {s} (l : s ≤ pieces k.fixingSubgroup x) : IsChar k.fixingSubgroup s.sum := .multiset_sum fun u m => (motives u (Multiset.mem_of_le l m)).isChar
  intro s le
  induction s using Multiset.induction with
  | empty => exact ⟨0, .of_forall fun _ _ _ => eigen_eq (by simp), carried_iff.2 ⟨_, Forms.isSpectrum_zero, by simp, by simp⟩⟩
  | cons u s i =>
    have less := (s.le_cons_self u).trans le
    have mem := Multiset.mem_of_le le (s.mem_cons_self u)
    obtain ⟨β, m, carried⟩ := i less
    obtain ⟨V, U, rfl⟩ : ∃ (V : System k ℓ) (U : Motive V j), U.char = u := by
      obtain ⟨_, ⟨k', _, V, same, rfl⟩, m⟩ := motives u mem
      obtain rfl : k' = k := by rw [← InfiniteGalois.fixedField_fixingSubgroup k', same, InfiniteGalois.fixedField_fixingSubgroup]
      exact ⟨V, Links.mem_pieces.1 m⟩
    obtain ⟨b, weight, γ, m', carried'⟩ := exists_carried U n
    obtain ⟨t, eq⟩ := Multiset.exists_cons_of_mem mem
    obtain rfl : b = a := Nat.cast_injective <| weight_unique (e := e) weight <| (h.and w.choose_spec.2).mono fun v ⟨h, w⟩ σ f z i => by
      obtain ⟨int, pure⟩ := w.2 z <| by
        rw [roots_polynomial, ← h σ f, ← Characters.sum_pieces c, eq, Multiset.sum_cons, U.isMotive.isChar.eigen_add σ.2 (char (eq ▸ t.le_cons_self _))]
        exact Multiset.mem_add.2 (.inl i)
      rw [rpow_half, pure z (mem_aroots.2 ⟨minpoly.ne_zero int.tower_top, minpoly.aeval ..⟩)]
    refine ⟨γ + β, (m'.and m).mono fun v h σ f => ?_, carried'.add carried⟩
    rw [Multiset.sum_cons, U.isMotive.isChar.eigen_add σ.2 (char less), h.1 σ f, h.2 σ f, ← Multiset.map_add]; rfl

end FiniteCoverTheory.Join
