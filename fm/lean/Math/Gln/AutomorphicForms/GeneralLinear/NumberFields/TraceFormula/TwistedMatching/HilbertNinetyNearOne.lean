import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.FinitePlaceGroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.Roots

open Filter Topology Finset Metric
open scoped Classical NNReal Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.TwistedTrace.TwistedNormGroupTheory
open GeneralLinearForms.NoTransfers (nrm)

section
variable {A : Type} [NormedRing A] {r : ℕ}
lemma lip (u : Aˣ) (hu : u.val = r) : ∃ U ∈ 𝓝 (1 : A), ∀ t ∈ U, ∀ t' ∈ U, ‖t - t' - (u⁻¹ : Aˣ).val * (t ^ r - t' ^ r)‖ ≤ 1 / 2 * ‖t - t'‖ := by
  set c : ℝ := ‖(u⁻¹ : Aˣ).val‖ * r with hc
  have c0 : 0 ≤ c := by positivity
  set ε : ℝ := 1 / (6 * (c + 1)) with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have εc : c * (3 * ε) ≤ 1 / 2 := by rw [hε]; field_simp; linarith
  refine ⟨{t | ∀ i ∈ range r, ‖t ^ i - 1‖ < ε}, ?_, fun t ht t' ht' => ?_⟩
  · refine (eventually_all_finset _).2 fun i _ => ?_
    have : Continuous fun t : A => ‖t ^ i - 1‖ := by fun_prop
    exact this.continuousAt.eventually_lt continuousAt_const (by simpa using ε0)
  set z := t - t' with hz
  have h1 : ∑ i ∈ range r, t ^ i * z * t' ^ (r - 1 - i) = t ^ r - t' ^ r := by
    have := sum_range_sub (fun i => t ^ i * t' ^ (r - i)) r
    simp only [Nat.sub_self, pow_zero, mul_one, one_mul, Nat.sub_zero] at this
    rw [← this]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [show r - (i + 1) = r - 1 - i by omega, show r - i = (r - 1 - i) + 1 by omega, pow_succ' t', pow_succ t, hz]
    noncomm_ring
  have h2 : z - (u⁻¹ : Aˣ).val * (t ^ r - t' ^ r) = (u⁻¹ : Aˣ).val * ∑ i ∈ range r, (z - t ^ i * z * t' ^ (r - 1 - i)) := by
    rw [sum_sub_distrib, h1, sum_const, card_range, nsmul_eq_mul, ← hu, mul_sub _ (_ * z), ← mul_assoc, Units.inv_mul, one_mul]
  have h3 : ∀ i ∈ range r, ‖z - t ^ i * z * t' ^ (r - 1 - i)‖ ≤ 3 * ε * ‖z‖ := fun i hi => by
    have a := (ht i hi).le
    have b := (ht' (r - 1 - i) (mem_range.2 (by have := mem_range.1 hi; omega))).le
    set p := t ^ i
    set q := t' ^ (r - 1 - i)
    rw [norm_sub_rev, show p * z * q - z = (p - 1) * z * (q - 1) + (p - 1) * z + z * (q - 1) by noncomm_ring]
    have e1 : ‖(p - 1) * z‖ ≤ ε * ‖z‖ := (norm_mul_le _ _).trans (by gcongr)
    have e2 : ‖z * (q - 1)‖ ≤ ‖z‖ * ε := (norm_mul_le _ _).trans (by gcongr)
    have e3 : ‖(p - 1) * z * (q - 1)‖ ≤ ε * ‖z‖ * 1 := (norm_mul_le _ _).trans (by gcongr; exact b.trans ε1)
    have := norm_add₃_le (a := (p - 1) * z * (q - 1)) (b := (p - 1) * z) (c := z * (q - 1))
    linarith
  rw [h2]
  refine (norm_mul_le _ _).trans ?_
  have := (norm_sum_le _ _).trans (sum_le_sum h3)
  rw [sum_const, card_range, nsmul_eq_mul] at this
  calc _ ≤ ‖(u⁻¹ : Aˣ).val‖ * (r * (3 * ε * ‖z‖)) := by gcongr
    _ = c * (3 * ε) * ‖z‖ := by rw [hc]; ring
    _ ≤ _ := by gcongr

variable [CompleteSpace A]
lemma pow_open (hr : IsUnit (r : A)) : ∀ᶠ t in 𝓝 (1 : A), 𝓝 (t ^ r) ≤ Filter.map (· ^ r) (𝓝 t) := by
  obtain ⟨u, hu⟩ := hr
  obtain ⟨U, hU, h⟩ := lip u hu
  filter_upwards [eventually_mem_nhds_iff.2 hU] with t ht S hS
  obtain ⟨δ, hδ, hb⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem ht hS)
  have c : Continuous fun y : A => ‖(u⁻¹ : Aˣ).val * (t ^ r - y)‖ := by fun_prop
  filter_upwards [c.continuousAt.eventually_lt (x₀ := t ^ r) (continuousAt_const (y := δ / 2)) (by simpa using hδ)] with y hy
  let f : A → A := fun x => x - (u⁻¹ : Aˣ).val * (x ^ r - y)
  have hf : ∀ x ∈ closedBall t δ, ∀ x' ∈ closedBall t δ, dist (f x) (f x') ≤ 1 / 2 * dist x x' := fun x hx x' hx' => by
    simp only [dist_eq_norm]
    convert h x (hb hx).1 x' (hb hx').1 using 2
    simp only [f]; noncomm_ring
  have ht0 := mem_closedBall_self (x := t) hδ.le
  have hm : Set.MapsTo f (closedBall t δ) (closedBall t δ) := fun x hx => by
    have a := hf x hx t ht0
    have b : dist (f t) t < δ / 2 := by simpa [f, dist_eq_norm] using hy
    have := dist_triangle (f x) (f t) t
    rw [mem_closedBall] at hx ⊢
    linarith
  have hk : ContractingWith (1 / 2) (hm.restrict f _ _) :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x x' => by simpa [Subtype.dist_eq] using hf x x.2 x' x'.2⟩
  obtain ⟨x, hx, e, -⟩ := hk.exists_fixedPoint' isClosed_closedBall.isComplete hm ht0 (edist_ne_top _ _)
  have : x ^ r = y := sub_eq_zero.1 ((Units.mul_right_eq_zero u⁻¹).1 (sub_eq_self.1 e))
  exact this ▸ (hb hx).2

lemma pow_open' (hr : IsUnit (r : A)) : ∀ᶠ t in 𝓝 (1 : Aˣ), 𝓝 (t ^ r) ≤ Filter.map (· ^ r) (𝓝 t) := by
  filter_upwards [(Units.continuous_val.tendsto' (1 : Aˣ) 1 rfl).eventually (pow_open hr)] with t ht
  have e := Units.isOpenEmbedding_val (R := A)
  rw [← map_le_map_iff e.injective, e.map_nhds_eq, Filter.map_map]
  rw [← e.map_nhds_eq t, Filter.map_map] at ht
  exact ht

lemma hilbert_ninety_near_one (σ : A →+* A) (τ : Aˣ →* Aˣ) (hτ : ∀ x, (τ x).val = σ x.val) (hσ : Continuous τ) (hr : IsUnit (r : A)) : ∀ W ∈ 𝓝 (1 : Aˣ), ∀ᶠ z in 𝓝 1,
    nrm τ z r = 1 → ∃ w ∈ W, z * τ w = w := by
  obtain ⟨u, hu⟩ := hr
  intro W hW
  have c : Continuous fun z : Aˣ => (u⁻¹ : Aˣ).val * ∑ i ∈ range r, (nrm τ z i).val :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => Units.continuous_val.comp (nrm_cont τ hσ i))
  have := c.continuousAt.preimage_mem_nhds (x := 1) (t := Units.val '' W) (by
    simpa [nrm_fix τ (map_one τ), ← hu] using Units.isOpenEmbedding_val.isOpenMap.image_mem_nhds hW)
  filter_upwards [this]
  rintro z ⟨w, hw, e⟩ hz
  refine ⟨w, hw, Units.ext ((Units.mul_right_inj u).1 ?_)⟩
  have e1 : (r : A) * w.val = ∑ i ∈ range r, (nrm τ z i).val := by rw [e, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
  have e2 : z.val * σ (∑ i ∈ range r, (nrm τ z i).val) = ∑ i ∈ range r, (nrm τ z i).val := by
    have := sum_range_sub (fun i => (nrm τ z i).val) r
    rw [hz, show nrm τ z 0 = 1 from rfl, sub_self, sum_sub_distrib, sub_eq_zero] at this
    simpa only [map_sum, mul_sum, nrm, Units.val_mul, hτ] using this
  rw [hu, e1, ← e2, ← e1, map_mul, map_natCast, ← mul_assoc, ← (Nat.cast_commute r z.val).eq, mul_assoc, Units.val_mul, hτ]
end

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R] [ProperSpace R] {m : ℕ}
local instance instCompleteSpaceMatrixFin : @CompleteSpace (Matrix (Fin m) (Fin m) R) PseudoMetricSpace.toUniformSpace := inferInstanceAs (CompleteSpace (Fin m → Fin m → R))
def NearOneMatrices (m : ℕ) (ε : ℝ) (hε : 0 < ε) (h1 : ε ≤ 1) : Submonoid (Matrix (Fin m) (Fin m) R) where
  carrier := {x | ∀ i j, ‖(x - 1) i j‖ ≤ ε}
  one_mem' := by simp [hε.le]
  mul_mem' {x y} hx hy i j := by
    rw [show x * y - 1 = (x - 1) * (y - 1) + ((x - 1) + (y - 1)) by noncomm_ring, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun l _ => ?_)
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx i j) (hy i j))))
    exact (norm_mul_le _ _).trans ((mul_le_mul (hx i l) ((hy l j).trans h1) (norm_nonneg _) hε.le).trans_eq (mul_one _))

lemma small : ∀ W ∈ 𝓝 (1 : GL (Fin m) R), ∃ U : Subgroup (GL (Fin m) R), ↑U ⊆ W ∧ IsCompact (U : Set (GL (Fin m) R)) ∧ IsOpen (U : Set (GL (Fin m) R)) := by
  intro W hW
  have hW' : Units.val '' W ∈ 𝓝 ((1 : Matrix (Fin m) (Fin m) R) : Fin m → Fin m → R) :=
    (Units.isOpenEmbedding_val (R := Matrix (Fin m) (Fin m) R)).isOpenMap.image_mem_nhds hW
  obtain ⟨δ, hδ, hb⟩ := (nhds_basis_closedBall (α := Fin m → Fin m → R)).mem_iff.1 hW'
  have h0 : 0 < min δ 1 := by positivity
  have e : (NearOneMatrices (R := R) m _ h0 (min_le_right _ _) : Set (Matrix (Fin m) (Fin m) R)) = closedBall (α := Fin m → Fin m → R) (1 : Matrix (Fin m) (Fin m) R) (min δ 1) := by
    ext x
    refine Iff.symm ((dist_pi_le_iff h0.le).trans (forall_congr' fun i => (dist_pi_le_iff h0.le).trans (forall_congr' fun j => ?_)))
    rw [dist_eq_norm]; rfl
  refine ⟨(NearOneMatrices m _ h0 (min_le_right _ _)).units, fun x hx => ?_, Submonoid.units_isCompact (e ▸ isCompact_closedBall (α := Fin m → Fin m → R) _ _),
    Submonoid.isOpen_units (e ▸ IsUltrametricDist.isOpen_closedBall (X := Fin m → Fin m → R) _ h0.ne')⟩
  have : x.val ∈ (NearOneMatrices (R := R) m _ h0 (min_le_right _ _) : Set (Matrix (Fin m) (Fin m) R)) := hx.1
  obtain ⟨y, hy, h⟩ := hb (closedBall_subset_closedBall (min_le_left _ _) (e ▸ this))
  exact Units.ext h ▸ hy

lemma it (σ : R →+* R) (r : ℕ) (hr : σ ^ r = 1) (x : GL (Fin m) R) : (mp σ)^[r] x = x := by
  have : ∀ n i j, ((mp σ)^[n] x).val i j = (σ ^ n) (x.val i j) := fun n i j => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', pow_succ', RingHom.mul_def, RingHom.comp_apply, ← ih]; rfl
  ext i j; rw [this, hr]; rfl
lemma fx {F : Type} [CommRing F] (ι : F →+* R) (σ : R →+* R) (hι : Function.Injective ι) (hf : ∀ x, σ x = x ↔ x ∈ ι.range) (x : GL (Fin m) R) :
    mp σ x = x ↔ x ∈ Set.range (mp ι) := by
  refine ⟨fun h => ?_, ?_⟩
  · have a : ∀ y : GL (Fin m) R, mp σ y = y → ∃ z : Matrix (Fin m) (Fin m) F, ι.mapMatrix z = y.val := fun y hy => by
      choose z hz using fun i j => (hf (y.val i j)).1 (congrArg (fun g : GL (Fin m) R => g.val i j) hy)
      exact ⟨Matrix.of z, Matrix.ext hz⟩
    obtain ⟨z, hz⟩ := a x h
    obtain ⟨z', hz'⟩ := a x⁻¹ (by rw [map_inv, h])
    have i : Function.Injective (ι.mapMatrix (m := Fin m)) := Matrix.map_injective hι
    exact ⟨⟨z, z', i (by rw [map_mul, hz, hz', map_one, Units.mul_inv]), i (by rw [map_mul, hz, hz', map_one, Units.inv_mul])⟩, Units.ext hz⟩
  · rintro ⟨y, rfl⟩
    ext i j; exact (hf _).2 ⟨y.val i j, rfl⟩
lemma rt {A : Type} [NormedRing A] {r : ℕ} (hr : IsUnit (r : A)) : ∃ B ∈ 𝓝 (1 : Aˣ), ∀ t ∈ B, ∀ t' ∈ B, ∀ g, t ^ r * g = g * t' ^ r → t * g = g * t' := by
  obtain ⟨U, hU, h⟩ := s_root _ r hr
  exact ⟨_, Units.continuous_val.continuousAt.preimage_mem_nhds hU, fun t ht t' ht' g e => Units.ext (h _ ht _ ht' g.val (by simpa using congrArg Units.val e))⟩

theorem ring {F : Type} [CommRing F] [TopologicalSpace F] (ι : F →+* R) (σ : R →+* R) (r : ℕ) (hι : IsEmbedding ι) (hσ : Continuous σ) (hr : σ ^ r = 1)
    (hu : IsUnit (r : R)) (hf : ∀ x, σ x = x ↔ x ∈ ι.range) : ∀ V ∈ 𝓝 (1 : GL (Fin m) F), ∃ (U : Subgroup (GL (Fin m) F)) (C Ω : Set (GL (Fin m) R)), ↑U ⊆ V ∧
    IsCompact (U : Set (GL (Fin m) F)) ∧ IsOpen (U : Set (GL (Fin m) F)) ∧ IsCompact Ω ∧ IsOpen Ω ∧ Cell (mp ι) C 1 ∧
      ∀ γ, TestFunctionsMatchAt (M := ℂ) (mp ι) (mp σ) r (· ∈ Set.univ) C 1 (ind ↑U) (ind Ω) γ := by
  have hu' : IsUnit (r : Matrix (Fin m) (Fin m) R) := map_natCast (algebraMap R (Matrix (Fin m) (Fin m) R)) r ▸ hu.map _
  have c : Continuous (mp (m := m) σ) := hσ.generalLinearGroup_map
  exact grp (mp ι) (mp σ) r c hι.generalLinearGroup_map (it σ r hr) (fx ι σ hι.injective hf) small (rt hu') (pow_open' hu') (hilbert_ninety_near_one σ.mapMatrix (mp σ) (fun _ => rfl) c hu')

end GeneralLinearForms.TwistedTrace.TwistedNormGroupTheory
