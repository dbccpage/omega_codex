import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GoodReduction
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions.FiniteDimension
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
open Z.K
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {L L' : Submodule ℤ (n × X.Φ → ℂ)} {H : Matrix (n × X.Φ) (n × X.Φ) ℂ} {θ G : (n × X.Φ → ℂ) → ℂ} {a : k} {x z : n → k}
local notation "𝐞" => Z.K.emb X.Φ

variable (X n) in
def scal (a : k) : Matrix (n × X.Φ) (n × X.Φ) ℂ := diagonal fun b => b.2.1 a

theorem scal_apply (z : n × X.Φ → ℂ) (b) : (scal X n a *ᵥ z) b = b.2.1 a * z b := mulVec_diagonal _ _ _
theorem scal_emb : scal X n a *ᵥ 𝐞 x = 𝐞 (a • x) := by ext; simp [scal_apply, Z.K.emb]
theorem scal_inv (h : a ≠ 0) (z) : scal X n a *ᵥ scal X n a⁻¹ *ᵥ z = z := by ext; rw [scal_apply, scal_apply]; simp [h]

variable (X n) in
def lat (a : k) : Submodule ℤ (n × X.Φ → ℂ) := (stdLat X.Φ n).comap ((scal X n a⁻¹).mulVecLin.restrictScalars ℤ)

theorem mem_lat' {z} : z ∈ lat X n a ↔ scal X n a⁻¹ *ᵥ z ∈ stdLat X.Φ n := .rfl

theorem mem_std : 𝐞 x ∈ stdLat X.Φ n ↔ ∀ i, IsIntegral ℤ (x i) :=
  ⟨fun ⟨y, e⟩ i => X.emb_injective e ▸ (y i).2, fun h => ⟨fun i => ⟨_, h i⟩, rfl⟩⟩

theorem mem_lat : 𝐞 x ∈ lat X n a ↔ ∀ i, IsIntegral ℤ (x i / a) := by simp [mem_lat', scal_emb, mem_std, div_eq_inv_mul]

theorem isLevel_lat (h : a ≠ 0) : X.IsLevel (lat X n a) := by
  have s := X.isLevel_std (n := n)
  have t : tors (lat X n a) = X.M n := Set.ext fun z => by
    have : z ∈ tors (lat X n a) ↔ scal X n a⁻¹ *ᵥ z ∈ X.M n := by simp only [← s.tors, tors, mem_lat', mulVec_smul, Set.mem_setOf_eq]
    exact this.trans ⟨fun ⟨x, e⟩ => ⟨a • x, by rw [← scal_emb, e, scal_inv h]⟩, fun ⟨x, e⟩ => ⟨_, e ▸ scal_emb.symm⟩⟩
  obtain ⟨m, m0, hm⟩ := s.tors.ge ⟨fun _ => a, rfl⟩
  refine ⟨s.lat.of_nsmul m0 (fun z hz => ?_) fun z hz => t.ge (s.tors.le (mem_tors hz)), t, fun b x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := t.le (mem_tors hz)
    rw [← map_nsmul, mem_std] at hm ⊢
    exact fun i => by simpa [mul_assoc, mul_div_cancel₀ _ h] using (hm i).mul (mem_lat.1 hz i)
  · exact mem_lat.2 fun i => by simpa [mul_div_assoc] using b.isIntegral_coe.mul (mem_lat.1 hx i)

theorem tors_eq (h : IsLat L) (h' : IsLat L') (le : L' ≤ L) : tors L' = tors L := by
  have := h.discrete; have := h'.discrete
  have : IsZLattice ℝ L := ⟨h.span⟩
  have : IsZLattice ℝ L' := ⟨h'.span⟩
  have e := (L'.comap L.subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe le).finrank_eq, ZLattice.rank ℝ L, ZLattice.rank ℝ L', add_eq_right, Module.finrank_eq_zero_iff] at e
  refine (tors_mono le).antisymm fun x ⟨m, m0, hm⟩ => ?_
  obtain ⟨r, r0, hr⟩ := e (Submodule.Quotient.mk ⟨_, hm⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hr
  refine ⟨r.natAbs * m, by positivity, ?_⟩
  rw [mul_smul, ← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul]
  exact L'.smul_mem _ hr

theorem exists_reps (h : X.IsLevel L) (h' : X.IsLevel L') :
    ∃ s : Finset (n → k), ∀ z, 𝐞 z ∈ L' → ∃ x ∈ s, 𝐞 (z - x) ∈ L := by
  have := Module.Finite.iff_fg.2 (h'.lat.fg.map L.mkQ)
  have : Finite (L'.map L.mkQ) := Module.finite_of_fg_torsion _ <| by
    rintro ⟨_, z, hz, rfl⟩
    obtain ⟨m, m0, hm⟩ := h.tors.ge (h'.tors.le (mem_tors hz))
    exact ⟨⟨m, mem_nonZeroDivisors_of_ne_zero (by simpa)⟩, Subtype.ext ((Submodule.Quotient.mk_eq_zero L (x := (m : ℤ) • z)).2 (by rwa [natCast_zsmul]))⟩
  refine ⟨(Set.finite_range fun q : L'.map L.mkQ => Function.invFun (fun x => L.mkQ (𝐞 x)) q.1).toFinset, fun z hz =>
    ⟨_, (Set.Finite.mem_toFinset _).2 ⟨⟨_, _, hz, rfl⟩, rfl⟩, ?_⟩⟩
  rw [map_sub]
  exact (Submodule.Quotient.eq L).1 (Function.invFun_eq (f := fun x => L.mkQ (𝐞 x)) ⟨z, rfl⟩).symm

theorem conn_add (h : X.IsLevel L) (hx : X.IsConn L x) (hz : 𝐞 z ∈ L) : X.IsConn L (x + z) := fun w hw =>
  (hx w hw).imp fun a e => ⟨e.1, by rw [smul_add, map_add]; exact add_mem e.2 (h.smul a z hz)⟩

theorem ideal_eq_top {I : Ideal (NumberField.RingOfIntegers k)} (h : ∀ w : Pl k, ∃ a ∉ w.asIdeal, a ∈ I) : 1 ∈ I := by
  by_contra e
  obtain ⟨P, m, le⟩ := I.exists_le_maximal (I.ne_top_iff_one.2 e)
  obtain ⟨a, h1, h2⟩ := h ⟨P, m.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField m (NumberField.RingOfIntegers.not_isField k)⟩
  exact h1 (le h2)

theorem conn_lift (h : X.IsLevel L) (h' : X.IsLevel L') (hz : X.IsConn L' z) : ∃ x, 𝐞 x ∈ L' ∧ X.IsConn L (z - x) := by
  let I : Ideal (NumberField.RingOfIntegers k) :=
    { carrier := {b | ∃ x, 𝐞 x ∈ L' ∧ X.IsConn L ((b : k) • z - x)}
      zero_mem' := ⟨0, by simp, fun w _ => ⟨1, w.asIdeal.one_notMem, by simp⟩⟩
      add_mem' := fun ⟨x, m, c⟩ ⟨x', m', c'⟩ => ⟨x + x', by rw [map_add]; exact add_mem m m', fun w hw => by
        obtain ⟨a, h1, h2⟩ := c w hw; obtain ⟨a', h3, h4⟩ := c' w hw
        refine ⟨a * a', w.isPrime.mul_notMem h1 h3, ?_⟩
        have := add_mem (h.smul a' _ h2) (h.smul a _ h4)
        rw [← map_add] at this; convert this using 2; push_cast; module⟩
      smul_mem' := fun b _ ⟨x, m, c⟩ => ⟨_, h'.smul b x m, fun w hw => (c w hw).imp fun a e => ⟨e.1, by
        convert h.smul b _ e.2 using 2; rw [smul_eq_mul]; push_cast; module⟩⟩ }
  suffices 1 ∈ I by simpa [I] using this
  refine ideal_eq_top fun w => ?_
  by_cases hw : w ∈ X.conn
  swap; exact (hz w hw).imp fun a e => ⟨e.1, _, e.2, fun w _ => ⟨1, w.asIdeal.one_notMem, by simp⟩⟩
  obtain ⟨m, m0, hm⟩ := h.tors.ge ⟨z, rfl⟩
  obtain ⟨e, Q, h1, h2⟩ := WfDvdMonoid.max_power_factor (a₀ := Ideal.span {(m : NumberField.RingOfIntegers k)}) (by simpa) w.irreducible
  obtain ⟨b, b1, b2⟩ := SetLike.not_le_iff_exists.1 (mt Ideal.dvd_iff_le.2 h1)
  refine ⟨b, b2, 0, by simp, fun v hv => ?_⟩
  obtain ⟨a, a1, a2⟩ := SetLike.not_le_iff_exists.1 fun le : w.asIdeal ≤ v.asIdeal =>
    hv (IsDedekindDomain.HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top le) ▸ hw)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (h2.ge (Ideal.mul_mem_mul (Ideal.pow_mem_pow a1 e) b1))
  refine ⟨a ^ e, fun m => a2 (v.isPrime.mem_of_pow_mem _ m), ?_⟩
  rw [← map_nsmul] at hm
  convert h.smul c _ hm using 2
  rw [sub_zero, smul_smul, ← Nat.cast_smul_eq_nsmul k, smul_smul]
  exact congrArg (fun a : NumberField.RingOfIntegers k => (a : k) • z) hc.symm

theorem exists_commutator_eq_char (hL : tors L = X.M n) (h : IsPol L H) (y : n → k) : ∃ t, ∀ x, Th.heisenbergCommutator H (𝐞 x) (𝐞 t) = chr y x := by
  have (x t : n → k) : ∃ q : ℚ, q = (herm H (𝐞 x) (𝐞 t)).im := by
    obtain ⟨a, a0, ha⟩ := hL.ge ⟨x, rfl⟩; obtain ⟨b, b0, hb⟩ := hL.ge ⟨t, rfl⟩
    obtain ⟨m, e⟩ := h.even _ ha _ hb
    rw [herm_nsmul_left, herm_nsmul_right] at e
    exact ⟨2 * m / a / b, by simp [← e, a0, b0]⟩
  choose q hq using this
  let B : (n → k) →+ Module.Dual ℚ (n → k) := .mk' (fun t => (AddMonoidHom.mk' (q · t) fun _ _ =>
    Rat.cast_injective (α := ℝ) (by simp [hq])).toRatLinearMap) fun _ _ => LinearMap.ext fun _ => Rat.cast_injective (α := ℝ) (by simp [hq])
  obtain ⟨t, ht⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm (f := B.toRatLinearMap)).1
    ((injective_iff_map_eq_zero _).2 fun t e => by
      let K := (Complex.imLm ∘ₗ (Th.hermitianFormLeftLinear H (𝐞 t)).toLinearMap.restrictScalars ℝ).ker
      have h2 : ⊤ ≤ K := h.lat.span ▸ Submodule.span_le.2 fun z hz => by
        obtain ⟨x, rfl⟩ := hL.le (mem_tors hz)
        exact (hq x t).symm.trans (Rat.cast_eq_zero.2 (congrArg (· x) e))
      by_contra ne
      exact (Th.herm_pos h.pos ((map_ne_zero_iff _ X.emb_injective).2 ne)).ne' (by simpa [K] using @h2 (Complex.I • 𝐞 t) trivial))
    (AddMonoidHom.mk' (fun x => -Algebra.trace ℚ k (y ⬝ᵥ x)) (by simp [add_comm])).toRatLinearMap
  refine ⟨t, fun x => ?_⟩
  rw [Th.heisenbergCommutator, chr, ← hq, show q x t = -Algebra.trace ℚ k (y ⬝ᵥ x) from congrArg (· x) ht]
  congr 1; push_cast; ring

theorem exists_normal (hL : tors L = X.M n) (h : IsPol L H) (hθ : θ ∈ theta L H) {z} (ne : θ z ≠ 0) :
    ∃ c : Chart X.ι L, c.tube.Nonempty ∧ c.gen = {z | θ z ≠ 0} := by
  obtain ⟨x, ⟨e, he⟩, hx⟩ := X.exists_max hL h hθ
  have n0 : normalisedValue H θ x ≠ 0 := fun e => ne <| congrFun (g := fun _ => 0) ((Th.diff hθ).continuous.ext_on (Th.dense_pow h.lat one_lt_two)
    continuous_const fun y ⟨r, hr⟩ => by simpa [e, Th.normalizedValue_eq_zero_iff] using hx y (hL.le ⟨_, by simp, hr⟩)) z
  refine ⟨⟨H, (normalisedValue H θ x)⁻¹ • θ, h, Submodule.smul_mem _ _ hθ, fun y hy => ?_⟩, ⟨x, ⟨_, by simp, he⟩, by simp [normalisedValue_smul, n0]⟩,
    by simp [Chart.gen, n0]⟩
  simpa [normalisedValue_smul] using inv_mul_le_one_of_le₀ (hx y (hL.le hy)) (norm_nonneg _)

theorem eq_zero_of_tube (hL : tors L = X.M n) (c : Chart X.ι L) (ne : c.tube.Nonempty) (hG : IsReg L c.gen G)
    (h : ∀ x ∈ c.tube, G x = 0) {z} (hz : z ∈ c.gen) : G z = 0 := by
  obtain ⟨H, pol, θ₀, -, θ, m, e⟩ := hG
  by_contra h0
  obtain ⟨c', h1, h2⟩ := exists_normal hL pol m (z := z) (by simpa [e z hz] using h0)
  obtain ⟨x, a, b⟩ := X.tube_inter hL hL c c' ne h1
  exact h2.le (c'.tube_subset_gen b) (by simpa [e x (c.tube_subset_gen a)] using h x a)

theorem exists_charts (hL : X.IsLevel L) (x : n → k) : ∃ T : Finset {c : Chart X.ι L // c.tube.Nonempty ∧ 𝐞 x ∉ c.gen},
    (∀ z, ¬ X.IsConn L (z - x) → ∃ c ∈ T, 𝐞 z ∈ c.1.tube) ∧ ∀ z, z - 𝐞 x ∉ L → ∃ c ∈ T, z ∈ c.1.gen := by
  classical
  let I := {c : Chart X.ι L // c.tube.Nonempty ∧ 𝐞 x ∉ c.gen}
  obtain ⟨s, hs⟩ := X.finite_subcover hL.tors fun c : I => c.1
  obtain ⟨t, ht⟩ := IsAff.finite_subcover fun c : I => c.1.isAff
  refine ⟨s ∪ t, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨c, h1, -, h2⟩ := X.exists_chart hL {z} {x} ∅ (by simpa) (by simp)
    obtain ⟨c, a, b⟩ := Set.mem_iUnion₂.1 (hs.ge (Set.mem_iUnion.2 ⟨⟨c, ⟨_, h1 z (by simp)⟩, h2 x (by simp)⟩, h1 z (by simp)⟩))
    exact ⟨c, Finset.mem_union_left _ a, b⟩
  · obtain ⟨c, -, h1, h2⟩ := X.exists_chart hL ∅ {x} {z} (by simp) (by simpa)
    obtain ⟨c', ne, e⟩ := exists_normal hL.tors c.pol c.int.1 (h1 z (by simp))
    obtain ⟨c, a, b⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_iUnion.2 ⟨⟨c', ne, e ▸ h2 x (by simp)⟩, e.ge (h1 z (by simp))⟩))
    exact ⟨c, Finset.mem_union_right _ a, b⟩

end ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
