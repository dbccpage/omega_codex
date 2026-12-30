import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Lattice.BlockInjection
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Lattice.Spans

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Diagonal.LatticeTranslates Submodule Boxes
open Grand.Limit (Divisors IsConvex)
open scoped ENNReal

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r : ℕ} {D₀ : S.Excess} {B : Boxes.Bundle S r D₀} {v A R : P → ℝ} {k s t n T : ℕ} {ξ : Fˣ} {𝓐 𝓡 : Set F}

def Twisted.Divides (Z : Twisted B) (v : P → ℝ) : Prop := ∀ D ∈ S.cone, Z.row (D + v⁺) ≤ Z.row D ⊔ Z.row (D + v)

theorem Twisted.divides_span {Q N : Type} [Divisors Q] {X : Model Q r} {V : Bound.Flat.Values} [AddCommGroup N] [Module V.R N] {w : X.self.flat.Fn →+* Module.End V.R N} {π : Link S X}
    (B : Rows S r D₀ (Boxes.space V (w.comp π.j))) (Z) {a} (cv : IsConvex a) (m : v ∈ S.cone) (room : IsConvex (a - r • π.pull v⁺)) : (Twisted.span B Z cv).Divides v := fun D i =>
  (spanned_skoda (W := π.pull v⁺) (A := π.pull v⁺ - π.pull 0) (κ := π.pull v⁺ - π.pull v) (isConvex_congr (isConvex_add₂ room (π.convex i)) (by rw [map_add]; module)) (isConvex_congr (π.convex (zero_mem _)))
    (isConvex_congr (π.convex m)) (by rw [← sub_sup, ← π.sup, sup_comm 0]; exact sub_self _)).trans
      (sup_le_sup (spanned_mono (le_of_eq (by rw [map_add, map_zero]; module))) (spanned_mono (le_of_eq (by rw [map_add, map_add]; module))))

variable (h : IsScalar S v ξ) (mR : R ∈ S.cone)
include h mR

theorem Twisted.Divides.step {Z : Twisted B} (k : Z.Divides v) (t : ℕ) : Z.piece R ((t + 1) • v⁺) ≤ Z.piece R (t • v⁺) ⊔ (Z.piece R (t • v⁺)).map (B.φ ξ ^ 1) := iSup_le fun n => by
  rw [Z.piece_unit h]
  exact (Z.congr).trans ((k (t • v⁺ + n • R⁺) (add_mem (nsmul_mem (S.sup_mem h.2.1 (zero_mem _)) t) (nsmul_mem (S.sup_mem mR (zero_mem _)) n))).trans (sup_le_sup (Z.le_piece n) (Z.le_piece n)))

theorem Twisted.Divides.powers {Z : Twisted B} (k : Z.Divides v) (t : ℕ) : ∀ e : ℕ, Z.piece R ((t + e) • v⁺) ≤ ⨆ i ≤ e, (Z.piece R (t • v⁺)).map (B.φ ξ ^ i)
  | 0 => le_iSup₂_of_le 0 le_rfl (map_id _).ge
  | e + 1 => (k.step h mR (t + e)).trans <| sup_le ((k.powers t e).trans (biSup_mono fun _ => Nat.le_succ_of_le)) <| map_le_iff_le_comap.2 <| (k.powers t e).trans <|
    iSup₂_le fun i l => map_le_iff_le_comap.1 <| le_iSup₂_of_le (1 + i) (by omega) (by rw [Chain.map_map, pow_add])

theorem TwistedSubquotient.ladder (β : TwistedSubquotient B A R k) {b : ℕ → B.Sub} (mono : Monotone b) (room : r ≤ s) (first : ∀ t ≤ 2 * s, β.Y.piece R (t • v⁺) ≤ b 0 ⊔ β.N.piece R (t • v⁺)) :
    ∀ m, (∀ i < m, (b i).map (B.φ ξ ^ s) ≤ b (i + 1) ⊔ β.N.piece R 0) → ∀ t ≤ (m + 2) * s, β.Y.piece R (t • v⁺) ≤ b m ⊔ β.N.piece R (t • v⁺)
  | 0, _, t, l => first t l
  | m + 1, rung, t, l => by
    have up {a b : ℕ} (l : a ≤ b) := β.N.piece_mono (R := R) (nsmul_le_nsmul_left (posPart_nonneg v) l)
    obtain short | long := le_total t (2 * s)
    · exact (first t short).trans (sup_le_sup_right (mono bot_le) _)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show s ≤ t by omega)
    refine (β.Y.divide h mR s (by omega)).trans (sup_le ((map_mono (β.ladder mono room first m (fun i _ => rung i (by omega)) t (by linarith only [l]))).trans ?_)
      ((first _ (by omega)).trans (sup_le_sup (mono bot_le) (up (by omega)))))
    rw [Submodule.map_sup, β.N.piece_unit h]
    exact sup_le ((rung m (by omega)).trans (sup_le_sup_left (β.N.piece_mono (nsmul_nonneg (posPart_nonneg v) _)) _))
      (le_sup_of_le_right (β.N.piece_mono ((add_le_add le_rfl (nsmul_le_nsmul_right (le_posPart v) s)).trans (add_nsmul ..).ge)))

theorem TwistedSubquotient.exists_spanned (β : TwistedSubquotient B A R k) (divides : β.N.Divides v) {b} (fills : ∀ e ≤ T, β.Y.piece R ((t + e) • v⁺) ≤ b ⊔ β.N.piece R ((t + e) • v⁺)) (mA : A ∈ S.cone)
    {C : Boxes.Chart S} (tame : C.degrees.IsTame 𝓡)
    (sub : 𝓐 ⊆ AddSubgroup.closure {z | ∃ e ≤ T, ∃ x ∈ 𝓡, (∀ i ≤ e, x * ξ.1 ^ i ∈ 𝓐) ∧ ∃ y ∈ S.sec (e • v⁺ + n • R⁺), x * y = z}) :
    ∃ Z, β.Y.piece R (t • v⁺) ≤ Z ⊔ β.N.piece R (t • v⁺) ∧ B.G (B.mul 𝓐 Z) ⊥ ≠ ∞ ∧ B.mul 𝓐 Z ≤ B.mul 𝓡 b ⊔ B.mul 𝓐 (β.N.piece R (t • v⁺)) := by
  have mem (t n : ℕ) : t • v⁺ + n • R⁺ ∈ S.cone := add_mem (nsmul_mem (S.sup_mem h.2.1 (zero_mem _)) t) (nsmul_mem (S.sup_mem mR (zero_mem _)) n)
  have key : B.mul 𝓐 (β.Y.row (t • v⁺ + (k + r) • R⁺)) ≤ B.mul 𝓡 (B.row ((t + T) • v⁺ + (k + r + n) • R⁺ + k • A)) ⊓ (B.mul 𝓡 b ⊔ B.mul 𝓐 (β.N.piece R (t • v⁺))) := by
    refine times_le.2 fun z m w i => AddSubgroup.closure_induction (p := fun z _ => B.φ z w ∈ _) ?_ (by simp) (fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b)
      (fun _ _ a => by rw [map_neg]; exact neg_mem a) (sub m)
    rintro _ ⟨e, l, x, fixed, powers, y, m, rfl⟩
    have next : B.φ y w ∈ β.Y.row ((t + e) • v⁺ + (k + r + n) • R⁺) := β.Y.congr (by module) (β.Y.keeps _ (mem e n) m (mem_map_of_mem i))
    rw [map_mul]
    refine ⟨mem_times fixed (β.top (mem ..) (β.Y.mono (add_le_add (nsmul_le_nsmul_left (posPart_nonneg v) (by omega)) le_rfl) next)),
      (show _ ≤ (B.mul 𝓡 b ⊔ B.mul 𝓐 (β.N.piece R (t • v⁺))).comap (B.φ x) from ?_) (fills e l (β.Y.le_piece _ le_rfl next))⟩
    refine sup_le (fun _ k => mem_sup_left (mem_times fixed k)) ((divides.powers h mR t e).trans (iSup₂_le fun j l => map_le_iff_le_comap.2 fun _ k => mem_sup_right ?_))
    simpa only [map_mul, map_pow] using! mem_times (φ := B.φ) (powers j l) k
  exact ⟨_, β.spans mR (nsmul_mem (S.sup_mem h.2.1 (zero_mem _)) t),
    ne_top_of_le_ne_top (B.word_ne tame (add_mem (mem ..) (nsmul_mem mA k)) ⊥) (B.G.mono_left (key.trans inf_le_left)), key.trans inf_le_right⟩

end FormsAsCovers.Summit.Far.Long
