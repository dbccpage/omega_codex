import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.ChartsAbsorbPoles

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit
open Filter (atTop)

variable {K F P J : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} [Divisors P] [Fintype J] {I : Bool → Type} [∀ e, Fintype (I e)] {f W A v t : P → ℝ}
  {z : Bool → P → ℝ} {u : J → P → ℝ} {φ : ∀ e, I e → P → ℝ} {s : ∀ e, Finset (I e)} {𝒮 : Set P}

theorem IsFlat.exists_pair (cone : ∀ {D}, IsConvex D ↔ D ∈ S.cone) (flat : IsFlat W 𝒮) (pencil : ∀ e, IsPencil S f (z e)) (on : ∀ e p, 0 < W p → 0 < z e p → p ∈ 𝒮) (poles : ∀ p ∈ 𝒮, f p = 0)
    (concavity : IsConvex (-W) ∧ IsConvex (-v) ∧ (∀ e i, IsConvex (-φ e i)) ∧ ∀ j, IsConvex (-u j)) (clears : ∀ e, Clears W⁺ (z e) u v t) (cuts : ∀ e, Cuts W⁺ (z e) (φ e) (s e))
    (other : ∃ k : ℕ, ∀ p, 0 < W p → 0 < z true p → z false p ≤ k * z true p ∧ ∀ i, 0 ≤ φ false i p) (more : IsConvex A ∧ 0 ≤ A ∧ ∀ p, 0 < W p → 0 < z true p → A p = 0) :
    ∃ R X : Cross S f, R.Shares X ∧ (R.z = z false ∧ X.z = z true ∧ X.U = W⁺) ∧ R.Takes (φ false) (s false) u v t ∧ X.Takes (φ true) (s true) u v t ∧ A ≤ X.A ∧
      ∀ 𝒞 : AddSubmonoid (P → ℝ), (∀ ⦃D E⦄, E ∈ 𝒞 → (∀ p ∈ 𝒮, D p ≤ E p) → D ∈ 𝒞) → |W| ∈ 𝒞 → z false ∈ 𝒞 → |v| ∈ 𝒞 → (∀ i, |φ false i| ∈ 𝒞) → (∀ j, |v + u j| ∈ 𝒞) → R.A ∈ 𝒞 := by
  obtain ⟨E, -, small, cross⟩ := flat.exists_cross (S := S) (f := f) (A := f) cone.1 concavity.1 (sub_self f ▸ cone.2 (zero_mem _)) le_rfl (pencil true).nonneg.1
  choose X chart band fibre using fun e => cross _ (pencil e) fun p a b => ⟨on e p a b, poles p (on e p a b)⟩
  have shares : (X false).Shares (X true) := ⟨(band _).trans (band _).symm, rfl, le_add_of_nonneg_left (X true).z_nonneg, 1, by simpa [chart] using (X true).z_nonneg⟩
  obtain ⟨k, other⟩ := other
  obtain ⟨c, ⟨B, mB, B0, zero, takes, mem⟩, clear⟩ := ((Cross.exists_poles (X := X false) cone (by rw [band, fibre]; exact clears _) (by rw [band, fibre]; exact cuts _)
    ⟨concavity.2.1, concavity.2.2.1 _, concavity.2.2.2⟩).and (clears true)).exists
  let 𝒱 : AddSubmonoid (P → ℝ) := ⟨⟨{D | ∃ k : ℕ, ∀ p, 0 < W p → 0 < z true p → D p ≤ k * z true p},
    fun ⟨a, x⟩ ⟨b, y⟩ => ⟨a + b, fun p i j => (add_le_add (x p i j) (y p i j)).trans_eq (by push_cast; ring)⟩⟩, 0, by simp⟩
  have has {g w : P → ℝ} (k : ℕ) (l : ∀ p, 0 < W p → 0 < z true p → g p ≤ k * z true p + c * w p) : ((X false).A + g - c • w)⁺ ∈ 𝒱 := ⟨k, fun p i j => max_le (by
    simpa [chart, chart true ▸ (X true).poles_zero (p := p) (by simpa [band]) (by rwa [fibre])] using l p i j) (mul_nonneg k.cast_nonneg j.le)⟩
  have pos p i j e := mul_nonneg c.cast_nonneg ((other p i j).2 e)
  obtain ⟨k, le⟩ := mem 𝒱 (fun e => ⟨has 0 fun p i j => by simpa using pos p i j e, has k fun p i j => le_add_of_le_of_nonneg ((congrFun (fibre false) p).trans_le (other p i j).1) (pos p i j e)⟩)
    (has 0 fun p i j => by simpa using mul_nonneg c.cast_nonneg (clear p (posPart_pos i) j).2.1) fun e => has 0 fun p i j => by simpa [band] using (clear p (posPart_pos i) j).2.2.2 e
  obtain ⟨C, mC, C0, null, shares⟩ := shares.more mB B0 zero k (by simpa [band, fibre] using le)
  obtain ⟨-, D, mD, D0, off, own, -⟩ := (Cross.exists_poles (X := (X true).more mC C0 null) cone (by simpa [band, fibre] using clears true) (by simpa [band, fibre] using cuts true)
    ⟨concavity.2.1, concavity.2.2.1 _, concavity.2.2.2⟩).exists
  have big := add_nonneg D0 more.2.1; have old := ((X true).more mC C0 null).nonneg
  refine ⟨_, ((X true).more mC C0 null).more (add_mem mD (cone.1 more.1)) big fun p i j => by simp [off p i j, more.2.2 p (by simpa [band] using i) (by simpa [fibre] using j)],
    ⟨shares.1, shares.2, shares.3, shares.4.imp fun n l => l.trans (nsmul_le_nsmul_right (add_le_add (le_add_of_nonneg_right big) le_rfl) n)⟩, ⟨fibre false, fibre true, band true⟩,
    takes ((X false).more mB B0 zero) ⟨rfl, rfl, le_add_of_nonneg_right B0⟩ (le_add_of_nonneg_left (X false).nonneg),
    own _ ⟨rfl, rfl, le_add_of_nonneg_right big⟩ (le_add_of_nonneg_of_le old (le_add_of_nonneg_right more.2.1)), le_add_of_nonneg_of_le old (le_add_of_nonneg_left D0),
    fun 𝒞 down a b d e g => ?_⟩
  have first : (X false).A ∈ 𝒞 := down (nsmul_mem a 5) fun p m => by
    grw [chart, small p m, poles p m, show (W p)⁻ ≤ |W p| from max_le (neg_le_abs _) (abs_nonneg _)]; simp
  have has {g w} (x : g ∈ 𝒞) (g0 : 0 ≤ g) (m : w⁻ ∈ 𝒞) : ((X false).A + g - c • w)⁺ ∈ 𝒞 := down (add_mem (add_mem first x) (nsmul_mem m c)) fun p _ =>
    (sup_le (by grw [← neg_le_negPart w]; simp [sub_eq_add_neg]) (add_nonneg (add_nonneg (X false).nonneg g0) (nsmul_nonneg (negPart_nonneg w) c)) : ((X false).A + g - c • w)⁺ ≤ _) p
  have neg {w} (m : |w| ∈ 𝒞) : w⁻ ∈ 𝒞 := down m fun _ _ => max_le (neg_le_abs _) (abs_nonneg _)
  exact add_mem first (mem 𝒞 (fun i => ⟨has (zero_mem _) le_rfl (neg (e i)), has (fibre _ ▸ b) (X false).z_nonneg (neg (e i))⟩) (has (zero_mem _) le_rfl (neg d))
    fun j => has (band _ ▸ down a fun _ _ => max_le (le_abs_self _) (abs_nonneg _)) (X false).U_nonneg (neg (g j)))

end FormsAsCovers.Summit.Far.Boxes
