import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.ArtinSchreier
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.GeometricEquivalenceCharacter
open HE AutomorphismDegreeMod DegreeCharacterDensity ArtinSchreierMonodromy
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} {l : ℕ} [Fact l.Prime]
variable (C) in
def N : Subgroup (GK K) := fixingSubgroup (GK K) (kSet (K := K) C.p)
theorem mem_N {g : GK K} : g ∈ N C ↔ g ∈ barPart C.p (⊤ : Subgroup (GK K)) := (mem_fixingSubgroup_iff _).trans ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
theorem nrm (X : Set (Cl K)) (h : ∀ g : GK K, ∀ x ∈ X, g x ∈ X) : (fixingSubgroup (GK K) X).Normal := ⟨fun n hn g => (mem_fixingSubgroup_iff _).2 fun x hx => by
  rw [mul_smul, mul_smul, (mem_fixingSubgroup_iff _).1 hn (g⁻¹ • x) (h g⁻¹ x hx), smul_inv_smul]⟩
instance nN : (N C).Normal := nrm _ fun g x ⟨n, a, b⟩ => ⟨n, a, by rw [← map_pow, b]⟩
instance nG (c : ℕ) : (ConstantExtensionFixingSubgroup C c).Normal := nrm _ fun g x (b : Fx C c x) => (by rw [Fx, ← map_pow, b] : Fx C c _)
variable (C) in
def HasDegreeOnConstants (g : GK K) (n : ℕ) : Prop := ∀ x ∈ kSet (K := K) C.p, g x = x ^ C.p ^ (C.f * n)
theorem HasDegreeOnConstants.pow {g : GK K} {n : ℕ} (h : HasDegreeOnConstants C g n) (k : ℕ) : HasDegreeOnConstants C (g ^ k) (n * k) := fun x hx => by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, h x hx, ← pow_mul, ← pow_add]; congr 2; ring
theorem HasDegreeOnConstants.geo {g g' : GK K} {n : ℕ} (h : HasDegreeOnConstants C g n) (h' : HasDegreeOnConstants C g' n) : g * g'⁻¹ ∈ N C := by
  have : g'⁻¹ * g ∈ N C := mem_N.2 ⟨trivial, fun x hx => by rw [AlgEquiv.mul_apply, h x hx, ← h' x hx]; exact g'.symm_apply_apply x⟩
  exact (nN.mem_comm_iff).1 this
theorem fr_pow {p n : ℕ} [Fact p.Prime] [CharP K p] {g : GK K} {s} (hg : Fr p g s n) {i : ℕ} (h : 1 ≤ i) : Fr p (g ^ i) s (n * i) :=
  ⟨Nat.mul_pos hg.1 h, by simpa [ResiduePowerAction.Acts, ← pow_mul, mul_assoc] using InertiaFrobeniusResidue.acts_pow hg.2 i⟩
theorem liesOver_act_of_hasDegreeOnConstants {σ : GK K} {b : ℕ} (hσ : HasDegreeOnConstants C σ b) {s z} (hs : ValuationLiesOverPoint C s z) : ValuationLiesOverPoint C (act σ s) (th C b z) := by
  refine ⟨fun e => hs.1 (eq_top_iff.2 fun x _ => ?_), fun i => ?_⟩
  · have : σ x ∈ act σ s := e ▸ trivial
    simpa [act, ValuationSubring.mem_comap] using this
  · obtain ⟨⟨n, a, b'⟩, h2⟩ := hs.2 i
    refine ⟨⟨n, a, by rw [th, pow_right_comm, b']⟩, ?_⟩
    rw [FrobeniusConjugation₂.valuation_act_lt_one_iff₂, th, ← hσ _ ⟨n, a, b'⟩, map_sub, AlgEquiv.commutes]
    simpa [AlgEquiv.aut_inv] using h2
theorem frobeniusTwist_mem_rationalChartPoints_of_degree {σ : GK K} {b : ℕ} (hσ : HasDegreeOnConstants C σ b) {n z} (hz : z ∈ RationalChartPoints C S n) : th C b z ∈ RationalChartPoints C S n := by
  obtain ⟨⟨s, a, b'⟩, c⟩ := hz
  exact ⟨⟨_, liesOver_act_of_hasDegreeOnConstants hσ a, by rwa [FrobeniusConjugation₂.below_act]⟩, fun i => by rw [Fx, th, pow_right_comm, c i]⟩
variable [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S)
include h
theorem N_le {c : ℕ} (hc : 1 ≤ c) : N C ≤ ConstantExtensionFixingSubgroup C c := fun _ hg => bar_gc h hc (mem_N.1 hg)
theorem hasDegreeOnConstants_of_frobenius {g : GK K} {s n} (hg : Fr C.p g s (C.f * n)) : HasDegreeOnConstants C g n := fun z ⟨M, hM, hz⟩ => by
  obtain ⟨i1, i2, hf⟩ := chr h
  exact fr_apply C.p hg hM hz
theorem exF : ∃ F : GK K, HasDegreeOnConstants C F 1 := by
  obtain ⟨i1, i2, hf⟩ := chr h
  have := h.2.2.1
  obtain ⟨g, hg⟩ := FunctionFieldLFunctionRoots.exists_galois_frobenius_on_constSet C.p h.1 ka K h.2.2.2.1
  refine ⟨g, fun x ⟨M, hM, hx⟩ => ?_⟩
  rw [hg x ⟨M, hM, by rw [h.2.1, ← pow_mul, mul_comm]; simpa using pow_iter C.p hx C.f 0⟩, h.2.1, mul_one]
theorem mem_constantExtensionGroup_iff_dvd {e : ℕ} (he : 1 ≤ e) {g : GK K} {n : ℕ} (hg : HasDegreeOnConstants C g n) : g ∈ ConstantExtensionFixingSubgroup C e ↔ e ∣ n := by
  obtain ⟨i1, i2, hf⟩ := chr h
  have ha := Nat.mul_pos hf he
  rw [mem_gc]
  constructor
  · intro H
    have := (autDegreeMod_eq_ofAdd C.p ha g _ fun x hx => hg x ⟨_, ha, hx⟩).symm.trans (autDegreeMod_eq_ofAdd C.p ha g 0 (by simpa using H))
    exact Nat.dvd_of_mul_dvd_mul_left hf ((ZMod.natCast_eq_zero_iff _ _).1 (by simpa using this))
  · rintro ⟨k, rfl⟩ x hx
    rw [hg x ⟨_, ha, hx⟩, ← mul_assoc]; simpa using pow_iter C.p hx k 0
theorem dec {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) {Φ : GK K} (hΦ : HasDegreeOnConstants C Φ b) (g : ConstantExtensionFixingSubgroup C b) : ∃ (x : ConstantExtensionFixingSubgroup C c) (i : ℕ), g.1 = x * Φ ^ i := by
  obtain ⟨g', ⟨k, z, s, -, -, -, a⟩, m⟩ := (dense h hb).exists_mem_open ((gc_open h hc).preimage (f := fun y : ConstantExtensionFixingSubgroup C b => g.1 * y.1⁻¹) (by fun_prop)) ⟨g, by simp⟩
  exact ⟨⟨_, mul_mem m (N_le h hc ((hasDegreeOnConstants_of_frobenius h a).geo (hΦ.pow k)))⟩, k, by simp⟩
def pi (R : Sys C l S) : N C →* GL (Fin R.d) (PadicAlgCl l) := R.ρ.comp (Subgroup.inclusion (N_le h R.hc))
theorem simple_iff (R : Sys C l S) : R.Simple ↔ 1 ≤ R.d ∧ Submodule.span (PadicAlgCl l) (Set.range fun w => (pi h R w).val) = ⊤ := by
  have : (fun g => (R.ρ g).val) '' R.geo = Set.range fun w => (pi h R w).val := by
    ext x; constructor
    · rintro ⟨g, a, rfl⟩; exact ⟨⟨g, mem_N.2 a⟩, rfl⟩
    · rintro ⟨g, rfl⟩; exact ⟨⟨g, N_le h R.hc g.2⟩, mem_N.1 g.2, rfl⟩
  rw [Sys.Simple, this]
def chi (R : Sys C l S) (w : N C) : PadicAlgCl l := (pi h R w).val.trace
theorem geoEq_iff_character_eq (R R' : Sys C l S) : R.GeoEq R' ↔ chi h R = chi h R' :=
  ⟨fun H => funext fun w => H ⟨w, _⟩ (mem_N.1 w.2) _ rfl, fun H g hg g' e => by
    obtain ⟨g', m⟩ := g'; subst e; exact congrFun H ⟨g, mem_N.2 hg⟩⟩
end PadicSections.G.FunctionFieldLanglands.GeometricEquivalenceCharacter
