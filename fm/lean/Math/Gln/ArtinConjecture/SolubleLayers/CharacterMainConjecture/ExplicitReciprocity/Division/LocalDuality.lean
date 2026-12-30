import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Division.GeometricDecay
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Division.Wiebe
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.Div
open Disc
variable {p : ℕ} [hp : Fact p.Prime] {ι X : Type} [Fintype ι]
  {D : Disc p ι X} {g g' : X → ℂ_[p]} {P : ι → X → ℂ_[p]} {α β : M p ι} {c : ℂ_[p]}

theorem coeff_shift (hg : g ∈ D.hol) (a b : ι → PInvertedNaturals p) : D.coeff (D.mon a * g) (a + b) = D.coeff g b := by
  rw [← (coeff_mul (mon_mem a) hg _).tsum_eq, tsum_eq_single (a, b)]
  · simp [coeff_mon]
  · rintro ⟨a', b'⟩ h
    by_cases e : a' = a <;> simp_all [coeff_mon]

theorem coeff_le (hg : g ∈ D.int) (a : Pole p ι) {b : ι → PInvertedNaturals p} (h : ∀ i, b i < a.e i) :
    ‖D.coeff g b‖ ≤ ‖D.mul g (.single a)‖ := by
  choose c hc using fun i => exists_add (h i).le
  have e : a.e = c + b := funext hc
  refine le_trans ?_ (M.norm_le_iff.1 le_rfl ⟨c, fun i => by simpa [hc] using h i⟩)
  rw [← (hasSum_mul hg _ _).tsum_eq]
  simp [M.single_apply, Pole.ext_iff, Pole.add, e]

theorem norm_mul_int (hg : g ∈ D.int) (α : M p ι) : ‖D.mul g α‖ ≤ ‖α‖ := by
  simpa using Disc.norm_mul_le (mem_hol hg) (le_one hg) α

variable [DecidableEq ι]

theorem link_mod {S : Type} [CommRing S] (x t : ι → S) (A : Matrix ι ι S) (c : S) (hA : ∀ i, c ∣ t i - A.mulVec x i)
    (reg : ∀ j s, j ∉ s → ∀ z, t j * z ∈ Ideal.span (insert c (t '' s)) → z ∈ Ideal.span (insert c (t '' s)))
    {g : S} (h : g * A.det ∈ Ideal.span (insert c (t '' .univ))) : ∃ (r : S) (q : ι → S), g = c * r + ∑ i, q i * x i := by
  let J (s : Set ι) := Ideal.span (insert c (t '' s))
  have h1 (i s) : t i - A.mulVec x i ∈ J s := Ideal.mem_of_dvd _ (hA i) (Ideal.subset_span (.inl rfl))
  have h2 {a b : S} {I : Ideal S} (h : a - b ∈ I) : Ideal.span {a} ⊔ I ≤ Ideal.span {b} ⊔ I :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton_sup.2 ⟨1, _, h, by ring⟩)) le_sup_right
  obtain ⟨z, hz, e⟩ := link x A J (fun j s => by
      rw [← le_antisymm (h2 (h1 j s)) (h2 (sub_mem_comm_iff.1 (h1 j s))), ← Ideal.span_insert, Set.insert_comm, ← Set.image_insert_eq])
    (fun j s hj z hz => reg j s hj z (by convert add_mem ((J s).mul_mem_right z (h1 j s)) hz using 1; ring)) h
  obtain ⟨q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hz
  obtain ⟨r, hr⟩ : c ∣ g - ∑ i, q i * x i := by simpa [J, Ideal.mem_span_singleton] using e
  exact ⟨r, q, by rw [← hr]; ring⟩

theorem dual_ne (h : D.IsSys P) (hg : g ∈ D.int) (hc : c ≠ 0) (H : ‖D.mul g (D.inv P)‖ ≤ ‖c‖) :
    ∃ r ∈ D.int, ∃ q : ι → X → ℂ_[p], (∀ i, q i ∈ D.int) ∧ g - c • r = ∑ i, q i * P i := by
  have hd {u : X → ℂ_[p]} (hu : u ∈ D.int) (h : ∀ x, ‖u x‖ ≤ ‖c‖) : c⁻¹ • u ∈ D.int :=
    mem_int.2 ⟨smul_hol _ (mem_hol hu), fun x => by simpa using inv_mul_le_one_of_le₀ (h x) (norm_nonneg c)⟩
  rcases le_total 1 ‖c‖ with c1 | c1
  · exact ⟨_, hd hg fun x => (le_one hg x).trans c1, 0, fun _ => zero_mem _, by simp [hc]⟩
  obtain ⟨a, A, hA⟩ := h.exists_near (norm_pos_iff.2 hc)
  obtain ⟨B, hB, hv⟩ := exists_lift hA.2.1
  have c1 : c ∈ padicComplexIntegers₄ p := c1
  have key := link_mod (S := D.int) (fun i => ⟨P i, h.1 i⟩) (fun i => D.var _ i (a.e i)) B ⟨_, const_mem c1⟩ (g := ⟨g, hg⟩)
    (fun i => ?_) (fun j s hj z hz => ?_) ?_
  · obtain ⟨r, q, e⟩ := key
    refine ⟨r, r.2, fun i => q i, fun i => (q i).2, sub_eq_of_eq_add' (funext fun x => ?_)⟩
    simpa using congrFun (congrArg Subtype.val e) x
  · refine ⟨⟨_, hd (D.var _ i (a.e i) - B.mulVec (fun i => ⟨P i, h.1 i⟩) i).2 fun x => ?_⟩, ?_⟩
    · rw [AddSubgroupClass.coe_sub, hv]; exact hA.2.2 i x
    · ext x; exact (mul_inv_cancel_left₀ hc _).symm
  · rw [mem_span_iff c1] at hz ⊢
    intro b hb
    rw [← coeff_shift (mem_hol z.2) (Pi.single j (a.e j)), mon_single]
    exact hz _ fun i hi => by simpa [ne_of_mem_of_not_mem hi hj] using hb i hi
  · rw [mem_span_iff c1]
    refine fun b hb => (coeff_le (Subtype.prop _) a fun i => hb i trivial).trans ?_
    obtain ⟨L, hL⟩ := D.exists_mulHom
    rw [← hL, map_mul, ContinuousLinearMap.mul_apply, ← sub_add_cancel (L B.det _) (D.inv P), map_add]
    simp only [hL, hB]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_mul_int hg _).trans ?_) H)
    rw [norm_sub_rev]; exact h.norm_inv_sub hA

theorem dual_zero (h : D.IsSys P) (hg : g ∈ D.int) (H : D.mul g (D.inv P) = 0) :
    ∃ q : ι → X → ℂ_[p], (∀ i, q i ∈ D.int) ∧ g = ∑ i, q i * P i := by
  let K := {g // g ∈ D.int ∧ D.mul g (D.inv P) = 0}
  have step (g : K) : ∃ (r : K) (q : ι → X → ℂ_[p]), (∀ i, q i ∈ D.int) ∧ ∀ x, g.1 x - p * r.1 x = ∑ i, q i x * P i x := by
    obtain ⟨r, hr, q, hq, e⟩ := dual_ne h g.2.1 p_ne (by simp [g.2.2])
    have := inv_congr h (smul_hol _ (mem_hol hr)) (mem_ideal.2 ⟨q, fun i => mem_hol (hq i), e⟩)
    rw [g.2.2, (dec_inv h).smul_mul _ (mem_hol hr), eq_comm, smul_eq_zero_iff_right p_ne] at this
    exact ⟨⟨r, hr, this⟩, q, hq, fun x => by simpa using congrFun e x⟩
  choose r q hq e using step
  let G (n : ℕ) : K := n.rec ⟨g, hg, H⟩ fun _ => r
  have S {u : ℕ → X → ℂ_[p]} (hu : ∀ n, u n ∈ D.int) :=
    exists_sum (fun n => smul_mem (pow_mem (natCast_mem (padicComplexIntegers₄ p) p) n) (hu n)) fun _ _ =>
      ⟨_, tendsto_pow_atTop_nhds_zero_of_lt_one (p_pos (p := p)).le p_lt |>.mono_left Nat.cofinite_eq_atTop.le, fun n x _ => by
        simpa using norm_mul_le_of_le (le_refl ‖(p : ℂ_[p]) ^ n‖) (le_one (hu n) x)⟩
  choose Q hQ sQ using fun i => S fun n => hq (G n) i
  obtain ⟨F, -, sF⟩ := S fun n => (G n).2.1
  refine ⟨Q, hQ, funext fun x => ?_⟩
  have h1 := ((sF x).sub ((hasSum_nat_add_iff' 1).2 (sF x))).unique <|
    (hasSum_sum (s := .univ) fun i _ => (sQ i x).mul_right (P i x)).congr_fun fun n => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← e, show G (n + 1) = r (G n) from rfl]; ring
  simpa [show (G 0).1 = g from rfl] using h1

theorem mem_span_int (h : D.IsSys P) (hg : g ∈ D.int) (h' : g ∈ D.ideal P) : g ∈ Submodule.span D.int (Set.range P) := by
  obtain ⟨q, hq, e⟩ := dual_zero h hg ((dec_inv h).kill (sys_hol h) h.mul_inv h')
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => ⟨q i, hq i⟩, e.symm⟩

theorem dual (h : D.IsSys P) (hg : g ∈ D.int) (H : ‖D.mul g (D.inv P)‖ ≤ ‖c‖) : ∃ r ∈ D.int, g - c • r ∈ D.ideal P := by
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨q, hq, e⟩ := dual_zero h hg (by simpa using H)
    exact ⟨0, zero_mem _, mem_ideal.2 ⟨q, fun i => mem_hol (hq i), by simp [e]⟩⟩
  · obtain ⟨r, hr, q, hq, e⟩ := dual_ne h hg hc H
    exact ⟨r, hr, mem_ideal.2 ⟨q, fun i => mem_hol (hq i), e⟩⟩

theorem isometry (h : D.IsSys P) (hg : g ∈ D.hol) (c : ℂ_[p]) :
    ‖D.mul g (D.inv P)‖ ≤ ‖c‖ ↔ ∃ r ∈ D.int, g - c • r ∈ D.ideal P := by
  constructor
  · intro H
    obtain ⟨n, u, hu, e⟩ := exists_rem (R := padicComplexIntegers₄ p) h h.1 hg fun _ => exists_pow_mul_mem_integers₂ _
    obtain ⟨r, hr, e'⟩ := dual (c := (p : ℂ_[p]) ^ n * c) h hu (by
      rw [← inv_congr h (mem_hol hu) e, (dec_inv h).smul_mul _ hg, norm_smul, norm_mul]; gcongr)
    have := ideal_smul ((p : ℂ_[p]) ^ n)⁻¹ (add_mem e e')
    rw [sub_add_sub_cancel, ← smul_smul, ← smul_sub, inv_smul_smul₀ (pow_ne_zero _ p_ne)] at this
    exact ⟨r, hr, this⟩
  · rintro ⟨r, hr, e⟩
    rw [inv_congr h (smul_hol _ (mem_hol hr)) e, (dec_inv h).smul_mul _ (mem_hol hr), norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((norm_mul_int hr _).trans (M.norm_le_iff.2 (h.inv_mem (R := padicComplexIntegers₄ p) h.1)))

end ArtinSoluble.C.Rec.Div
