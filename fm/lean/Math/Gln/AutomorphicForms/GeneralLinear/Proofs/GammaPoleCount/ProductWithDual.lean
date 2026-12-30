import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaPoleCount.TemperedParameterSystem

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaPoleCount_top
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.GammaPoleCount GeneralLinearForms.Proofs₂.PoleCountAdditivity

variable {k : Type} [Field k] [NumberField k] {P : Form k → (k →+* ℂ) → ArchimedeanParameterMultiset}

def Gd (P : Form k → (k →+* ℂ) → ArchimedeanParameterMultiset) (S : Finset (Pl k)) (x : ℝ × Form k × Sys k) : Prop :=
  Par x.2.1 S x.2.2 ∧ x.2.1.IsTemperedAtAlmostAllPlaces ∧ (∀ τ, ∀ z ∈ P x.2.1 τ, z.2.re = 0) ∧ x.2.1.n ≤ 2 ∧ |x.1| ≤ 2 ∧ ∀ v ∉ S, ∀ z ∈ x.2.2 v, ‖z‖ = 1

theorem Gd.mono {S S' : Finset (Pl k)} {x} (h : Gd P S x) (s : S ⊆ S') : Gd P S' x :=
  ⟨fun v hv => h.1 v fun h' => hv (s h'), h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun v hv => h.2.2.2.2.2 v fun h' => hv (s h')⟩

def Rea (P : Form k → (k →+* ℂ) → ArchimedeanParameterMultiset) : Prop :=
  ∀ τ (i : ℤ) (y : ℝ), ∃ Θ : Form k, Θ.n ≤ 2 ∧ Θ.IsTemperedAtAlmostAllPlaces ∧ (∀ τ', ∀ x ∈ P Θ τ', x.2.re = 0) ∧ P Θ τ = orb (i, y * I)

theorem shiftParameter_orbit (i : ℤ) (z : ℂ) (y : ℝ) : shR (orb (i, z)) y = orb (i, z - y) := by
  unfold GammaPoleCount.orb shR
  by_cases h : i = 0 <;> simp [h]

theorem shiftParameter_add (a a' : ArchimedeanParameterMultiset) (y : ℝ) : shR (a + a') y = shR a y + shR a' y := Multiset.map_add _ _ _

theorem withUnitShift_add (a a' : ArchimedeanParameterMultiset) : withUnitShift (a + a') = withUnitShift a + withUnitShift a' := by
  simp only [withUnitShift, shiftParameter_add]; abel

theorem symmetric_parameter_orbit (t : ℤ × ℂ) : IsSignSymmetricList (orb t) := by
  obtain ⟨i, z⟩ := t
  unfold GammaPoleCount.orb IsSignSymmetricList
  by_cases h : i = 0
  · simp [h]
  · simp [h, Multiset.cons_swap]
    exact Multiset.pair_comm _ _

theorem one (h : Rea P) (τ) (i : ℤ) (b : ℝ) : ∃ Θ a S, (∀ y : ℝ, |y| ≤ 2 → Gd P S (y, Θ, a)) ∧ P Θ τ = orb (i, b * I) := by
  obtain ⟨Θ, h1, h2, h3, h4⟩ := h τ i b
  obtain ⟨S, a, h5, h6⟩ := sys Θ h2
  exact ⟨Θ, a, S, fun y hy => ⟨h5, h2, h3, h1, hy, h6⟩, h4⟩

theorem ext (h : Rea P) (τ) (Y : ArchimedeanParameterMultiset) (hY : ∀ t ∈ Y, -2 < t.2.re ∧ t.2.re < 1) : ∃ (m : Multiset (ℝ × Form k × Sys k)) (S : Finset (Pl k)),
    (∀ x ∈ m, Gd P S x) ∧ lsm m P τ = withUnitShift (Y.bind orb) ∧ ((∀ t ∈ Y, -1 / 2 < t.2.re) → ∀ x ∈ m, x.1 < 1 / 2) := by
  induction Y using Multiset.induction_on with
  | empty => exact ⟨0, ∅, by simp, by simp [lsm, withUnitShift, shR], by simp⟩
  | cons t Y ih =>
    obtain ⟨m, S, h1, h2, h3⟩ := ih fun t ht => hY t (Multiset.mem_cons_of_mem ht)
    obtain ⟨Θ, a, S', g1, g2⟩ := one h τ t.1 t.2.im
    have ht := hY t (Multiset.mem_cons_self _ _)
    refine ⟨(-t.2.re, Θ, a) ::ₘ (-t.2.re - 1, Θ, a) ::ₘ m, S ∪ S', fun x hx => ?_, ?_, fun h x hx => ?_⟩
    · simp only [Multiset.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact (g1 _ (abs_le.2 ⟨by linarith, by linarith⟩)).mono Finset.subset_union_right
      · exact (g1 _ (abs_le.2 ⟨by linarith, by linarith⟩)).mono Finset.subset_union_right
      · exact (h1 x hx).mono Finset.subset_union_left
    · rw [Multiset.cons_bind, withUnitShift_add, ← h2]
      simp only [lsm, Multiset.cons_bind, g2, shiftParameter_orbit]
      rw [← add_assoc, withUnitShift]
      have e : orb t = orb (t.1, t.2.im * I - (-t.2.re : ℝ)) := by
        congr 1
        refine Prod.ext rfl ?_
        apply Complex.ext <;> simp
      rw [e, shiftParameter_orbit]
      congr 4
      push_cast; ring
    · have := h t (Multiset.mem_cons_self _ _)
      simp only [Multiset.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · show -t.2.re < _; linarith
      · show -t.2.re - 1 < _; linarith
      · exact h3 (fun t ht => h t (Multiset.mem_cons_of_mem ht)) x hx

theorem sy_lsm_of_isTotallyReal [IsTotallyReal k] (p0 : ArchimedeanParameterAssignment P) {m : Multiset (ℝ × Form k × Sys k)} {S} (h : MembersHaveParameters m S) (τ) : IsSignSymmetricList (lsm m P τ) :=
  symmetric_bind m _ fun x hx => symmetric_realShift (syP p0 _ τ (eig (h x hx))) _

theorem card_localParameters {m : Multiset (ℝ × Form k × Sys k)} {S} (h : MembersHaveParameters m S) (v) (hv : v ∉ S) : (shiftedSatakeUnion m v).card = (m.map fun x => x.2.1.n).sum := by
  rw [shiftedSatakeUnion, Multiset.card_bind]
  congr 1
  exact Multiset.map_congr rfl fun x hx => by simp [(h x hx v hv).1]

theorem q1 (v : Pl k) : (1 : ℝ) ≤ q v := by
  have : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  show (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

theorem norm_mem_localParameters_bounds {m : Multiset (ℝ × Form k × Sys k)} {S} (h : ∀ x ∈ m, Gd P S x) (v) (hv : v ∉ S) : ∀ z ∈ shiftedSatakeUnion m v, (q v ^ 2)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ q v ^ 2 := by
  intro z hz
  obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
  have := abs_le.1 (h x hx).2.2.2.2.1
  have h0 : (0 : ℝ) ≤ q v := le_trans zero_le_one (q1 v)
  rw [norm_mul, (h x hx).2.2.2.2.2 v hv w hw, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h0 _), ← Real.rpow_two, ← Real.rpow_neg h0]
  exact ⟨Real.rpow_le_rpow_of_exponent_le (q1 v) this.1, Real.rpow_le_rpow_of_exponent_le (q1 v) this.2⟩

theorem prod [IsTotallyReal k] (cj : TwistsAndConjugates.ConjugateFormExists) (ns : WhittakerExponentBound.TemperedWeakProductHasNoShifts) (wp : ProductsOffCofinalSets k) (p0 : ArchimedeanParameterAssignment P) (c : Form k) (hc : c.IsTemperedAtAlmostAllPlaces) :
    ∃ (S : Finset (Pl k)) (d : Form k) (a b : Sys k) (m : Multiset (ℝ × Form k × Sys k)), IsProductDecomposition₄ S c d a b m ∧ d.IsTemperedAtAlmostAllPlaces ∧ (∀ τ, P d τ = (P c τ).map fun x => -x) ∧ (∀ x ∈ m, x.1 = 0) ∧
      ∀ v ∉ S, ∀ z ∈ shiftedSatakeUnion m v, ‖z‖ = 1 := by
  obtain ⟨S₀, a, ha, h1⟩ := sys c hc
  obtain ⟨S, hS', hp⟩ := wp S₀
  obtain ⟨d, hd⟩ := cj k c
  have pa : Par c S a := fun v hv => ha v fun h => hv (hS' h)
  have pd : Par d S fun v => (a v).map conj := fun v hv => hd v _ (pa v hv)
  have m1 : ∀ v ∉ S, ∀ z ∈ a v, ‖z‖ = 1 := fun v hv => h1 v fun h => hv (hS' h)
  have m2 : ∀ v ∉ S, ∀ z ∈ (a v).map conj, ‖z‖ = 1 := fun v hv z hz => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [RCLike.norm_conj, m1 v hv y hy]
  have td : d.IsTemperedAtAlmostAllPlaces := S.eventually_cofinite_notMem.mono fun v hv => ⟨_, pd v hv, m2 v hv⟩
  have e : ∀ τ, P d τ = (P c τ).map fun x => -x := fun τ => p0.dual c d τ (S.eventually_cofinite_notMem.mono fun v hv => ⟨_, pa v hv, by
    rw [Multiset.map_congr rfl fun z hz => Complex.inv_eq_conj (m1 v hv z hz)]
    exact pd v hv⟩)
  obtain ⟨Y, hY⟩ := hp c d _ _ pa pd
  have x0 := ns k c d Y td (S.eventually_cofinite_notMem.mono fun v hv => ⟨_, _, pa v hv, pd v hv, hY v hv⟩)
  have hb : ∀ v, ∃ b : Fin Y.r → Multiset ℂ, v ∉ S → (∀ i, Sat v (Y.f i).φ (b i)) ∧ ten (a v) ((a v).map conj) = ∑ i, b i := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨0, fun h => absurd hv h⟩
    · obtain ⟨b, b1, b2⟩ := hY v hv
      exact ⟨b, fun _ => ⟨b1, by simpa [x0] using b2⟩⟩
  choose b hb using hb
  have ev : ∀ v ∉ S, ten (a v) ((a v).map conj) = shiftedSatakeUnion (Finset.univ.val.map fun i => ((0 : ℝ), Y.f i, fun v => b v i)) v := fun v hv => by
    rw [(hb v hv).2, shiftedSatakeUnion, Multiset.bind_map]; simp; rfl
  refine ⟨S, d, a, _, _, ⟨pa, pd, fun y hy => ?_, ev⟩, td, e, fun y hy => ?_, fun v hv z hz => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
    exact fun v hv => (hb v hv).1 i
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
    rfl
  · rw [← ev v hv] at hz
    obtain ⟨z1, h1, h⟩ := Multiset.mem_bind.1 hz
    obtain ⟨z2, h2, rfl⟩ := Multiset.mem_map.1 h
    rw [norm_mul, m1 v hv z1 h1, m2 v hv z2 h2, one_mul]

end GeneralLinearForms.Proofs₂.GammaPoleCount_top
