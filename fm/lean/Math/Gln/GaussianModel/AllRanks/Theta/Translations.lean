import Gln.GaussianModel.AllRanks.Theta.Defs
import Gln.GaussianModel.AllRanks.Line.Defs
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [World L] {G : HaarGroup} {A : Type} [AddCommGroup A] [MulAction G A] [Translates G A]
  [Points G A] {C : Curve Ω G A} [C.IsAffine] {v : C.Var} {y : A}

theorem Theta.exists_shift (r : v.Rational y) : ∃ τ : v.Hom v (.refl G), ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄,
    (v.const X → τ.emb X = X) ∧ (v.field X → ∀ z, v.val z (τ.emb X) = v.val (z + (v.base - y)) X) := by
  have maps (T : Frame Ω G A) (z) : (HaarGroup.Level.refl G).Maps id T (z + (v.base - y)) (T.plus (v.base - y)) z := ⟨by simp, by simp⟩
  have base (T) := add_sub_cancel y v.base ▸ maps T y
  obtain ⟨τ, c, -, k⟩ := v.exists_hom_of_surjective v (.refl G) HaarGroup.Level.surjective_refl ((SitedFieldEmbedding.id Ω).toPartialFieldEmb _) (fun _ _ _ => id)
    v.rational_base r fun w => let ⟨T, m, l, o⟩ := v.wide w; ⟨T, ⟨m, o⟩, _, Curve.IsAffine.plus_mem m _, l, base T⟩
  obtain ⟨T, m, l, o⟩ := v.wide 1
  obtain ⟨n, k⟩ := k T ⟨m, o⟩ _ (Curve.IsAffine.plus_mem m _) (base T)
  exact ⟨τ, fun _ _ _ => ⟨c, fun x z => τ.val_eq ((SitedFieldEmbedding.id Ω).toPartialFieldEmb _) (fun _ _ _ x => (c x).symm) ⟨m, o⟩ n (by linarith) k (maps T z) x⟩⟩

theorem General.hasShifts_of_absorbs (H : General v L) {c : A → ℝ} {s : ℝ} (l : H.Le c s)
    (h : ∀ᶠ y in H.filter, H.Absorbs (· + (v.base - y)) (c y)) : H.HasShifts := ⟨c, s, l, by
  filter_upwards [h, H.rational] with y a r
  obtain ⟨τ, k⟩ := Theta.exists_shift r
  exact ⟨τ, fun _ _ X => ⟨(@k _ _ X).1, fun x => by rw [(@k _ _ X).2 x, add_sub_cancel],
    fun _ _ x => x.of_absorbs a (τ.field x.1) (.of_forall ((@k _ _ X).2 x.1))⟩⟩⟩

@[simps filter] def Mean.ofWeight {P : Type*} (l : Filter P) (w : P → ℝ) (h : ∃ᶠ y in l, w y ≤ 1) : Mean P where
  Le f s := ∀ ε > 0, ∃ c, ∃ t ≥ 0, c + 2 * t ≤ s + ε ∧ ∀ᶠ y in l, f y ≤ c + t * w y
  filter := l
  le_const c _ p := ⟨c, 0, le_rfl, by linarith, by simp⟩
  le_of_const k := le_of_forall_pos_le_add fun ε p => by
    obtain ⟨c, t, q, e, k⟩ := k ε p
    obtain ⟨y, a, b⟩ := (h.and_eventually k).exists
    nlinarith
  le_mono k m ε p := let ⟨c, t, q, e, k⟩ := k ε p; ⟨c, t, q, e, (m.and k).mono fun _ h => h.1.trans h.2⟩
  le_add k k' ε p := by
    obtain ⟨c, t, q, e, k⟩ := k _ (half_pos p)
    obtain ⟨c', t', q', e', k'⟩ := k' _ (half_pos p)
    exact ⟨c + c', t + t', by positivity, by linarith, (k.and k').mono fun _ h => by linarith⟩
  le_mul {f s a} k z ε p := by
    obtain ⟨η, r, lt⟩ := exists_pos_mul_lt p a
    obtain ⟨c, t, q, e, k⟩ := k η r
    exact ⟨a * c, a * t, by positivity, by nlinarith, k.mono fun _ h => by nlinarith⟩
  le_closed k ε p := let ⟨c, t, q, e, k⟩ := k _ (half_pos p) _ (half_pos p); ⟨c, t, q, by linarith, k⟩

namespace Mean
variable {P : Type} {l : Filter P} {w f : P → ℝ} {h : ∃ᶠ y in l, w y ≤ 1} {s c : ℝ} {π : P → P}

theorem ofWeight_le (p : 0 ≤ s) (k : ∀ᶠ y in l, f y ≤ s * w y) : (ofWeight l w h).Le f (2 * s) := fun _ q => ⟨0, s, p, by linarith, by simpa⟩

theorem absorbs_ofWeight (m : Tendsto π l l) (one : 1 ≤ c) (le : ∀ y, w (π y) ≤ c * w y) : (ofWeight l w h).Absorbs π (2 * c) := fun f s z k ε p => by
  obtain ⟨η, r, lt⟩ := exists_pos_mul_lt p (2 * c)
  obtain ⟨a, t, q, e, k⟩ := k η r
  obtain ⟨y, i, j⟩ := (h.and_eventually k).exists
  have : 0 ≤ a + t := by nlinarith [z y]
  exact ⟨a, t * c, by positivity, by nlinarith, (m.eventually k).mono fun y h => by nlinarith [le y]⟩

end Mean
end Grand
