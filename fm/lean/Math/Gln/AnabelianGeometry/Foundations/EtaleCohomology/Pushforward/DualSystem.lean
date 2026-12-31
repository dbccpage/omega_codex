import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.CharpolyRootsInverse
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardPurity
open HE FrobeniusDegreeDensity FrobeniusElementExistence₄ RealPushforwardRoots
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A] {Λ : Subring (PadicAlgCl l)}
omit [IsDomain A] in
theorem ne_of {a b : A} (h : a ∣ b) {z : A →ₐ[ka] kb} (hz : z b ≠ 0) : z a ≠ 0 := fun h0 => hz (zero_dvd_iff.1 (h0 ▸ map_dvd z h))
theorem unr_mono {a b : A} (h : a ∣ b) {R : LadicGaloisSystem l A} (hR : R.Unr kb ka a) : R.Unr kb ka b := fun z hz => hR z (ne_of h hz)
theorem functionFieldLFunctionRoots_mono_of_dvd {a b : A} (h : a ∣ b) {R : LadicGaloisSystem l A} (hR : R.IsNormalizedPureSystem ka kb a) : R.IsNormalizedPureSystem ka kb b :=
  ⟨hR.1, hR.2.1, unr_mono h hR.2.2.1, fun io n hn z hz => hR.2.2.2 io n hn z (ne_of h hz)⟩
theorem Cb_of_dvd {a b : A} (h : a ∣ b) (hb : b ≠ 0) {f : ℕ → (A →ₐ[ka] kb) → PadicAlgCl l} (H : IsCombinationOfNormalizedSystems Λ a f) : IsCombinationOfNormalizedSystems Λ b f := by
  obtain ⟨h1, L, h2, h3⟩ := H
  exact ⟨nice h1 h hb, L, fun t ht => ⟨(h2 t ht).1, (h2 t ht).2.1, functionFieldLFunctionRoots_mono_of_dvd h (h2 t ht).2.2⟩, fun n hn z hz => h3 n hn z ⟨ne_of h hz.1, hz.2⟩⟩
variable {f f' : ℕ → (A →ₐ[ka] kb) → PadicAlgCl l}
theorem congr (H : ∃ a, IsCombinationOfNormalizedSystems Λ a f) {b : A} (hb : b ≠ 0) (h : ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb b n, f' n z = f n z) : ∃ a, IsCombinationOfNormalizedSystems Λ a f' := by
  obtain ⟨a, H⟩ := H
  obtain ⟨h1, L, h2, h3⟩ := Cb_of_dvd (dvd_mul_right a b) (mul_ne_zero H.1.1 hb) H
  exact ⟨_, h1, L, h2, fun n hn z hz => (h n hn z ⟨ne_of (dvd_mul_left b a) hz.1, hz.2⟩).trans (h3 n hn z hz)⟩
theorem add (H : ∃ a, IsCombinationOfNormalizedSystems Λ a f) (H' : ∃ a, IsCombinationOfNormalizedSystems Λ a f') : ∃ a, IsCombinationOfNormalizedSystems Λ a fun n z => f n z + f' n z := by
  obtain ⟨a, H⟩ := H
  obtain ⟨b, H'⟩ := H'
  obtain ⟨h1, L, h2, h3⟩ := Cb_of_dvd (dvd_mul_right a b) (mul_ne_zero H.1.1 H'.1.1) H
  obtain ⟨-, L', h2', h3'⟩ := Cb_of_dvd (dvd_mul_left b a) (mul_ne_zero H.1.1 H'.1.1) H'
  exact ⟨_, h1, L ++ L', fun t ht => (List.mem_append.1 ht).elim (h2 t) (h2' t), fun n hn z hz => by simp [h3 n hn z hz, h3' n hn z hz]⟩
theorem smul (H : ∃ a, IsCombinationOfNormalizedSystems Λ a f) (c : Λ) {ga : PadicAlgCl l} (h0 : ga ≠ 0) (hg : IsAlgebraic ℚ ga) : ∃ a, IsCombinationOfNormalizedSystems Λ a fun n z => c * ga ^ n * f n z := by
  obtain ⟨a, h1, L, h2, h3⟩ := H
  refine ⟨a, h1, L.map fun t => (c * t.1, ga * t.2.1, t.2.2), fun t ht => ?_, fun n hn z hz => ?_⟩
  · obtain ⟨t, hs, rfl⟩ := List.mem_map.1 ht
    exact ⟨mul_ne_zero h0 (h2 t hs).1, hg.mul (h2 t hs).2.1, (h2 t hs).2.2⟩
  · simp only [h3 n hn z hz, List.map_map, ← List.sum_map_mul_left]
    congr 2; ext t; simp; ring
theorem single {a : A} (h : Nice ka A a) {R : LadicGaloisSystem l A} (hR : R.IsNormalizedPureSystem ka kb a) : ∃ a, IsCombinationOfNormalizedSystems Λ a fun n (z : A →ₐ[ka] kb) => R.tr n z :=
  ⟨a, h, [(1, 1, R)], by simpa using ⟨isAlgebraic_one, hR⟩, by simp⟩
theorem lsum {a : A} (h : Nice ka A a) {ι : Type} (L : List ι) (F : ι → ℕ → (A →ₐ[ka] kb) → PadicAlgCl l) (H : ∀ t ∈ L, ∃ a, IsCombinationOfNormalizedSystems Λ a (F t)) :
    ∃ a, IsCombinationOfNormalizedSystems Λ a fun n z => (L.map fun t => F t n z).sum := by
  induction L with
  | nil => exact ⟨a, h, [], by simp, by simp⟩
  | cons t L ih => simpa using add (H t (by simp)) (ih fun s hs => H s (by simp [hs]))
theorem fsum {a : A} (h : Nice ka A a) {ι : Type} (S : Finset ι) (F : ι → ℕ → (A →ₐ[ka] kb) → PadicAlgCl l) (H : ∀ t ∈ S, ∃ a, IsCombinationOfNormalizedSystems Λ a (F t)) :
    ∃ a, IsCombinationOfNormalizedSystems Λ a fun n z => ∑ t ∈ S, F t n z := by
  simpa using lsum h S.toList F fun t ht => H t (Finset.mem_toList.1 ht)
def du (R : LadicGaloisSystem l A) : LadicGaloisSystem l A where
  d := R.d
  ρ := MonoidHom.toHomUnits ⟨⟨fun g => (R.ρ g⁻¹).valᵀ, by simp⟩, fun a b => by dsimp only; rw [_root_.mul_inv_rev, map_mul, Units.val_mul, transpose_mul]⟩
  cont := fun i j => (R.cont j i).comp continuous_inv
  fin := R.fin.imp fun _ h => ⟨h.1, fun _ _ _ => h.2 _ _ _⟩
theorem dual_trace_eq_trace_inv (R : LadicGaloisSystem l A) (g) : ((du R).ρ g).val.trace = (R.ρ g⁻¹).val.trace := trace_transpose (R.ρ g⁻¹).val
theorem dual_apply_eq_one_iff {R : LadicGaloisSystem l A} {g} : (du R).ρ g = 1 ↔ R.ρ g = 1 := by
  rw [← Units.val_eq_one, ← inv_eq_one, ← map_inv, ← Units.val_eq_one]
  exact transpose_eq_one (M := (R.ρ g⁻¹).val)
theorem unr_du {R : LadicGaloisSystem l A} {a : A} (h : R.Unr kb ka a) : (du R).Unr kb ka a := fun z hz g hg => dual_apply_eq_one_iff.2 (h z hz g hg)
theorem co_roots {T R : LadicGaloisSystem l A} (h : T.IsSimpleConstituent R) (g) : (T.ρ g).val.charpoly.roots ⊆ (R.ρ g).val.charpoly.roots := fun x hx => by
  obtain ⟨R', h⟩ := h.2.2
  rw [h, Polynomial.roots_mul (h g ▸ (charpoly_monic _).ne_zero)]
  exact Multiset.mem_add.2 (Or.inl hx)
theorem co_unr {T R : LadicGaloisSystem l A} (h : T.IsSimpleConstituent R) {a : A} (hR : R.Unr kb ka a) : T.Unr kb ka a := fun z hz g hg => h.2.1 (hR z hz g hg)
theorem cons (hl : Lin) (R : LadicGaloisSystem l A) : ∃ L : List (LadicGaloisSystem l A), (∀ T ∈ L, T.IsSimpleConstituent R) ∧ ∀ g, (R.ρ g).val.trace = (L.map fun T => (T.ρ g).val.trace).sum := by
  obtain ⟨L, h1, h2, -⟩ := (hl l A).2.1 R
  refine ⟨L, h1, fun g => ?_⟩
  simp only [trace_eq_sum_roots_charpoly, h2]
  clear h1 h2
  induction L with
  | nil => simp
  | cons T L ih =>
    rw [List.map_cons, List.prod_cons, Polynomial.roots_mul, Multiset.sum_add, ih]; rfl
    refine mul_ne_zero (charpoly_monic _).ne_zero (List.prod_ne_zero fun h => ?_)
    obtain ⟨T, -, h⟩ := List.mem_map.1 h
    exact (charpoly_monic _).ne_zero h
theorem pure_iff (hp : Pts) (hb : Base ka kb l) {a : A} (h : Nice ka A a) {R : LadicGaloisSystem l A} (hR : R.Unr kb ka a) {io} : R.Pure kb ka a io 0 ↔
    ∀ n, 1 ≤ n → ∀ z : A →ₐ[ka] kb, z a ≠ 0 → ∀ g, Frb z n g → ∀ x ∈ (R.ρ g⁻¹).val.charpoly.roots, ‖io x‖ = 1 := by
  refine ⟨fun H n hn z hz g hg x hx => ?_, fun H n hn z hz x hx => ?_⟩
  · have := H n hn z hz x (by rwa [ev_eq hp hb h hR hz hg])
    rw [zero_mul, Real.rpow_zero] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  · by_cases hg : ∃ g, Frb z n g
    · obtain ⟨g, hg⟩ := hg
      simp [H n hn z hz g hg x (by rwa [← ev_eq hp hb h hR hz hg])]
    · simp [LadicGaloisSystem.ev, hg] at hx
theorem split (hp : Pts) (hl : Lin) (hb : Base ka kb l) {a : A} (h : Nice ka A a) {R : LadicGaloisSystem l A} (hR : R.Unr kb ka a) :
    ∃ L : List (LadicGaloisSystem l A), (∀ T ∈ L, T.IsSimpleConstituent R) ∧ ∀ n, ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, R.tr n z = (L.map fun T => T.tr n z).sum := by
  obtain ⟨L, h1, h2⟩ := cons hl R
  refine ⟨L, h1, fun n z hz => ?_⟩
  obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb h hz
  rw [tr_eq hp hb h hR hz.1 hg, h2]
  exact congrArg _ (List.map_congr_left fun T hT => (tr_eq hp hb h (co_unr (h1 T hT) hR) hz.1 hg).symm)
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardPurity
