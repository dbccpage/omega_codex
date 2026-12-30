import Gln.GaussianModel.AllRanks.HodgeSign.PolarisationCost

namespace Grand.HodgeSignConclusion

open Limit Pointwise Filter

section

variable {P ι : Type} [Divisors P] {R : ι → ℝ} {S : ι → Set P} {u v w H : ι → P → ℝ} {𝓢 𝓢' : Space P R}

def near (𝓢 : Space P R) : Space P R where
  Mem u := Mild R u ∧ ∃ v, Reg 𝓢 v ∧ Thin R all 0 fun i p => u i p - v i p
  zero := ⟨Space.zero _, _, Space.zero _, .of_eq_zero (by simp)⟩
  add := fun ⟨a, _, b, c⟩ ⟨a', _, b', c'⟩ => ⟨a.add a', _, b.add b', (c.add c').congr⟩
  smul := fun ⟨a, _, b, c⟩ h => ⟨a.smul h, _, b.smul h, (c.smul h).congr⟩

abbrev Near (𝓢 : Space P R) (u : ι → P → ℝ) : Prop := (near 𝓢).Mem u

protected theorem Space.Mem.near (h : Reg 𝓢 u) : Near 𝓢 u := ⟨h.mild, u, h, .of_eq_zero (by simp)⟩

theorem near_mono (l : 𝓢 ≤ 𝓢') : near 𝓢 ≤ near 𝓢' := fun _ ⟨a, v, b, c⟩ => ⟨a, v, reg_mono l b, c⟩

theorem stable_near (l : thin R S w ≤ 𝓢) : (near 𝓢).Stable S w := by
  rintro σ u v hσ ⟨a, u', b, c⟩ ⟨a', v', b', c'⟩ t
  have e : Thin R all 0 fun i p => σ (u i p) (v i p) - σ (u' i p) (v' i p) := ((c.abs.add c'.abs).smul (.const 2)).le fun _ _ _ => hσ.abs_sub_le ..
  exact ⟨a.op a' hσ, _, stable_reg l hσ b b' (t.sub e.of_zero.on).congr, e⟩

theorem stable_mild : (mild P R).Stable S w := fun _ _ _ h a b _ => a.op b h

def large (𝓢 : Space P R) : Filter (ι → P → ℝ) where
  sets := {s | ∃ H, Std 𝓢 H ∧ ∀ H' : ι → P → ℝ, (∀ i, IsConvex fun p => H' i p - H i p) → H' ∈ s}
  univ_sets := ⟨_, .zero, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨H, a, b⟩ l => ⟨H, a, fun H' h => l (b H' h)⟩
  inter_sets := fun ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, a.add a', fun H h =>
    ⟨b H fun i => ((h i).add (a'.1 i)).congr fun p => by ring, b' H fun i => ((h i).add (a.1 i)).congr fun p => by ring⟩⟩

theorem large_anti (l : 𝓢 ≤ 𝓢') : large 𝓢' ≤ large 𝓢 := fun _ ⟨H, a, b⟩ => ⟨H, a.mono l, b⟩

theorem exists_std {Q : (ι → P → ℝ) → Prop} (h : ∀ᶠ H in large 𝓢, Q H) : ∃ H, Std 𝓢 H ∧ Q H :=
  Exists.imp (fun H h => ⟨h.1, h.2 H fun _ => IsConvex.zero.congr (by simp)⟩) h

theorem Std.eventually (h : Std 𝓢 H) : ∀ᶠ H' in large 𝓢, ∀ i, IsConvex fun p => H' i p - H i p := ⟨H, h, fun _ => id⟩

end

variable {n k l w : ℕ} {P ι : Type} [Classes n P] {R : ι → ℝ} {S S' : ι → Set P} {u v D H₀ : ι → P → ℝ} {𝓢 𝓢' : Space P R} {X Y : ι → Class P} {z : P → ℝ}

variable (R) in
def Lives (S : ι → Set P) (X : ι → Class P) : Prop := ∀ ⦃u⦄, Mild R u → Thin R S 0 u → Negligible R fun i => cls (u i) * X i

theorem negligible_cl (hu : Mild R u) (hv : Mild R v) (h : Thin R all 0 fun i p => u i p - v i p) : Negligible R fun i => cls (u i) - cls (v i) := by
  simpa [cl_sub (hu.tame _) (hv.tame _)] using negligible_prod (k := 1) _ _ (fun _ => ⟨hu.sub hv, h⟩) (by simp)

theorem lives_cl (hv : Mild R v) (h : Thin R (fun i => (S i)ᶜ) 0 v) : Lives R S fun i => cls (v i) := fun u hu t => by
  simpa using negligible_prod (R := R) ![u, v] ![S, fun i => (S i)ᶜ] (by simp [*]) (by simp [em])

theorem lives_mul (hv : Mild R v) (hD : Mild R D) (h : Thin R (fun i => (S i)ᶜ) 0 v) (h' : Thin R (fun i => (S' i)ᶜ) 0 D) :
    Lives R (fun i => S i ∩ S' i) fun i => cls (v i) * cls (D i) := fun u hu t => by
  simpa [Fin.prod_univ_succ] using negligible_prod (R := R) ![u, v, D] ![fun i => S i ∩ S' i, fun i => (S i)ᶜ, fun i => (S' i)ᶜ]
    (by simp [Fin.forall_fin_succ, *]) (by simp [Fin.exists_fin_succ]; tauto)

theorem Lives.prod (h : Lives R S X) {u v : Fin k → ι → P → ℝ} (hu : ∀ j, Mild R (u j)) (hv : ∀ j, Mild R (v j))
    (e : ∀ j, Thin R S 0 fun i p => u j i p - v j i p) : Negligible R fun i => X i * ∏ j, cls (u j i) - X i * ∏ j, cls (v j i) := by
  induction k with
  | zero => simpa using Negligible.zero
  | succ k ih =>
    refine (((hu 0).bounded.mul_negligible (ih (fun j => hu j.succ) (fun j => hv j.succ) fun j => e j.succ)).add
      ((h ((hu 0).sub (hv 0)) (e 0)).mul_bounded (.prod (s := .univ) fun (j : Fin k) _ => (hv j.succ).bounded))).congr fun i => ?_
    rw [cl_sub ((hu 0).tame i) ((hv 0).tame i), Fin.prod_univ_succ, Fin.prod_univ_succ]
    ring

def Poly (𝓢 : Space P R) (k : ℕ) (X : ι → Class P) : Prop := ∀ᶠ H in large 𝓢, Spans R (fun i => gen (H i) ^ k) X

theorem Space.Mem.poly (h : Near 𝓢 u) : Poly 𝓢 1 fun i => cls (u i) := by
  obtain ⟨a, v, b, c⟩ := h
  obtain ⟨H, s, d⟩ := b.2
  filter_upwards [s.eventually] with H' h
  exact (Spans.of_mem b.mild.bounded fun i => by rw [pow_one]; exact ⟨_, (d i).mono (h i), rfl⟩).near (negligible_cl a b.mild c)

namespace Poly

theorem mono (h : Poly 𝓢 k X) (l : 𝓢 ≤ 𝓢') : Poly 𝓢' k X := large_anti l h

protected theorem near (h : Poly 𝓢 k X) (e : Negligible R fun i => Y i - X i) : Poly 𝓢 k Y := Eventually.mono h fun _ h => h.near e

theorem add (h : Poly 𝓢 k X) (h' : Poly 𝓢 k Y) : Poly 𝓢 k fun i => X i + Y i := by filter_upwards [h, h'] with _ using .add

theorem smul (h : Poly 𝓢 k X) {c : ι → ℂ} (hc : Bounded R c) : Poly 𝓢 k fun i => c i • X i := Eventually.mono h fun _ h => h.smul hc

theorem mul (h : Poly 𝓢 k X) (h' : Poly 𝓢 l Y) : Poly 𝓢 (l + k) fun i => X i * Y i := by
  filter_upwards [h, h'] with _ a b using by simpa only [add_comm l, pow_add] using a.mul b

theorem prod {u : Fin k → ι → P → ℝ} (h : ∀ j, Reg 𝓢 (u j)) : Poly 𝓢 k fun i => ∏ j, cls (u j i) := by
  induction k with
  | zero => exact .of_forall fun _ => .of_mem (.const 1) (by simp)
  | succ k ih => simpa only [Fin.prod_univ_succ] using (h 0).near.poly.mul (ih fun j => h j.succ)

end Poly

def StandardDivisorBound (z : P → ℝ) (w : ℕ) (H₀ : ι → P → ℝ) (𝓢 : Space P R) (X : ι → Class P) : Prop := ∀ᶠ H in large 𝓢, Spans R (fun i => admissibleProducts z w (H₀ i) (H i)) X

namespace StandardDivisorBound

theorem mono (h : StandardDivisorBound z w H₀ 𝓢 X) (l : 𝓢 ≤ 𝓢') : StandardDivisorBound z w H₀ 𝓢' X := large_anti l h

theorem congr (h : StandardDivisorBound z w H₀ 𝓢 X) (e : ∀ i, Y i = X i) : StandardDivisorBound z w H₀ 𝓢 Y := by rwa [funext e]

theorem of_negligible (h : Negligible R X) : StandardDivisorBound z w H₀ 𝓢 X := .of_forall fun _ => .of_negligible h

theorem add (h : StandardDivisorBound z w H₀ 𝓢 X) (h' : StandardDivisorBound z w H₀ 𝓢 Y) : StandardDivisorBound z w H₀ 𝓢 fun i => X i + Y i := by filter_upwards [h, h'] with _ using .add

theorem smul (h : StandardDivisorBound z w H₀ 𝓢 X) {c : ι → ℝ} (hc : Bounded R c) : StandardDivisorBound z w H₀ 𝓢 fun i => (c i : ℂ) • X i := Eventually.mono h fun _ h => h.smul hc.ofReal

theorem tube (h : Poly 𝓢 1 Y) (hX : Spans R (fun i => gen (H₀ i) ^ (n - 1)) X) : StandardDivisorBound z w H₀ 𝓢 fun i => cls z * (Y i * X i) :=
  Eventually.mono h fun _ h => ((Spans.of_mem (S := fun _ => {cls z}) (.const _) fun _ => rfl).mul (h.mul hX)).mono fun i => by
    rw [pow_one]; exact Set.subset_union_left

theorem fibre (hn : n ≠ 0) (h : Poly 𝓢 n X) : ∀ᶠ H₀ in large 𝓢, StandardDivisorBound z w H₀ 𝓢 fun i => cls z * X i := by
  obtain ⟨H, s, h⟩ := exists_std h
  filter_upwards [s.eventually] with H₀ a
  filter_upwards [s.eventually] with H' b
  refine ((Spans.of_mem (S := fun _ => {cls z}) (.const _) fun _ => rfl).mul h).mono fun i => Set.subset_union_of_subset_left ?_ _
  rw [← mul_pow_sub_one hn]
  exact Set.mul_subset_mul_left (Set.mul_subset_mul (gen_mono (b i)) (gen_pow_mono (a i) _))

theorem vertical (hz : Reg 𝓢 fun _ => z) (z0 : ∀ p, 0 ≤ z p) (hD : Reg 𝓢 D) {J : ι → ℝ} (hJ : Bounded R J) (J1 : ∀ i, 1 ≤ J i)
    (l : ∀ i p, |D i p| ≤ J i * z p) (hX : Spans R (fun i => gen (H₀ i) ^ n) X) : StandardDivisorBound z 3 H₀ 𝓢 fun i => cls (D i) * X i := by
  have key {D} (hD : Reg 𝓢 D) (l : ∀ i p, 0 ≤ D i p ∧ D i p ≤ z p) : StandardDivisorBound z 3 H₀ 𝓢 fun i => cls (D i) * X i := by
    obtain ⟨H, s, d⟩ := hD.2
    filter_upwards [s.eventually] with H' h
    refine ((Spans.of_mem hD.mild.bounded fun i => ?_).mul hX).mono fun i => Set.subset_union_right
    exact ⟨_, ⟨rfl, (d i).mono (h i), l i⟩, rfl⟩
  have J0 (i) := zero_lt_one.trans_le (J1 i)
  have h1 := hD.smul (Bounded.inv_of_le zero_lt_one J1)
  refine (((key ((h1.add hz).smul (.const 2⁻¹)) fun i p => ?_).smul (hJ.add hJ)).add ((key hz fun _ p => ⟨z0 p, le_rfl⟩).smul hJ.neg)).congr fun i => ?_
  · have : |(J i)⁻¹ * D i p| ≤ z p := by rw [abs_mul, abs_of_pos (inv_pos.2 (J0 i)), inv_mul_le_iff₀ (J0 i)]; exact l i p
    constructor <;> linarith [abs_le.1 this]
  · have : (J i : ℂ) ≠ 0 := by simpa using (J0 i).ne'
    simp only [cl_smul ((h1.add hz).mild.tame i), cl_add (h1.mild.tame i) (hz.mild.tame i), cl_smul (hD.mild.tame i), smul_mul_assoc, add_mul]
    match_scalars <;> field_simp <;> ring

end StandardDivisorBound

theorem orthogonal_of_steps (hn : n ≠ 0) (hz : IsConvex z) (z0 : ∀ p, 0 ≤ z p) (zz : cls z * cls z = 0) (𝓢 : ℕ → Space P nat) {ξ ζ : Class P}
    (zξ : cls z * ξ = 0) (zζ : cls z * ζ = 0) (pξ : Poly (𝓢 0) n fun _ => ξ) (pζ : Poly (𝓢 0) n fun _ => ζ)
    (step : ∀ j, ∀ᶠ H₀ in large (𝓢 0), ∀ H, Std (𝓢 j) H →
      (StandardDivisorBound z 0 H₀ (𝓢 (j + 1)) fun i => cls (H i) * ξ) ∧ StandardDivisorBound z 3 H₀ (𝓢 (j + 1)) fun i => cls (H i) * ζ)
    (iso : num (ξ * star ξ) = 0) : num (ξ * ζ) = 0 := by
  obtain ⟨H₀, s₀, pξ, pζ, step⟩ := exists_std (Eventually.and pξ (Eventually.and pζ ((Finset.range 12).eventually_all.2 fun j _ => step j)))
  have next (j) (hj : j ∈ Finset.range 12) (H) (s : Std (𝓢 j) H) : ∃ H', Std (𝓢 (j + 1)) H' ∧ _ := Eventually.and (step j hj H s).1 (step j hj H s).2
  choose! f sf hf using next
  let K (j : ℕ) : ℕ → P → ℝ := j.rec H₀ f
  have sK (j) (hj : j ≤ 12) : Std (𝓢 j) (K j) := by
    induction j with
    | zero => exact s₀
    | succ j ih => exact sf j (Finset.mem_range.2 hj) _ (ih (by omega))
  obtain ⟨M, bM, hM⟩ := thin_majorant_iff.1 (sK 12 le_rfl).2
  let L (i j) : P → ℝ := if j < 12 then K j i else fun p => K 12 i p + M i * majorant p
  have eL {j} (hj : j < 12) (i) : L i j = K j i := by simp [L, hj]
  have above {j} (hj : j ≤ 12) (i) : IsConvex fun p => L i j p - K j i p := by
    rcases hj.lt_or_eq with h | rfl
    · simpa [eL h] using IsConvex.zero
    · simpa [L] using isConvex_majorant.const_mul (hM i).nonneg
  have hL (j) (hj : j ∈ Finset.range 12) := hf j hj _ (sK j (Finset.mem_range.1 hj).le) (fun i => L i (j + 1)) (above (Finset.mem_range.1 hj))
  refine Ladder.orthogonal (L := L) ⟨hn, hz, z0, zz, fun i j => ?_, fun j => ?_, fun i p => ?_⟩
    ⟨zξ, pξ, fun j hj => (hL j hj).1.congr fun i => by rw [eL (Finset.mem_range.1 hj)]⟩
    ⟨zζ, pζ, fun j hj => (hL j hj).2.congr fun i => by rw [eL (Finset.mem_range.1 hj)]⟩ iso
  · unfold L; split_ifs with h
    exacts [(sK j h.le).1 i, ((sK 12 le_rfl).1 i).add (isConvex_majorant.const_mul (hM i).nonneg)]
  · unfold L; split_ifs with h
    exacts [(sK j h.le).2, (sK 12 le_rfl).2.add (Thin.refl.smul bM)]
  · exact neg_le_iff_add_nonneg.1 ((hM i).neg_le p)

end Grand.HodgeSignConclusion
