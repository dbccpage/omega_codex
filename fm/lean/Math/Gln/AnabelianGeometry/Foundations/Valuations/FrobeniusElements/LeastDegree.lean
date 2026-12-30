import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.EmbeddingLaws
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.AutomorphismDegree
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.FrobeniusAndInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTower.ArtinSystemsInertia

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences
namespace InertiaConjugation₂

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem charP_closure : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p

theorem hasFrobeniusDegree_of_frobenius {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} {n : ℕ} (h : HE.Fr p g w n) : HasFrobeniusDegree₃ p g n :=
  fun _ ⟨_, hM, hc⟩ => AutomorphismDegreeMod.fr_apply p h hM hc

theorem inert_fix {i : HE.GK K} {w : ValuationSubring (HE.Cl K)} (h : HE.InertAt i w) :
    ∀ c ∈ HE.kSet (K := K) p, i c = c := by
  haveI := charP_closure (K := K) p
  exact fun c hc => inertAt_fixes_constants (Fact.out) h hc

theorem fix_closure {g : HE.GK K} {T : Set (HE.Cl K)} (hT : ∀ x ∈ T, g x = x) :
    ∀ x ∈ Subfield.closure T, g x = x := by
  intro x hx
  have hle : Subfield.closure T ≤ RingHom.eqLocusField (g : HE.Cl K →+* HE.Cl K) (RingHom.id _) :=
    Subfield.closure_le.2 fun y hy => by simpa using hT y hy
  simpa using hle hx

theorem fixes_subfieldWithFiniteConstants {g : HE.GK K} {T : Set (HE.Cl K)} {a : ℕ} (hT : ∀ x ∈ T, g x = x)
    (hc : ∀ c : HE.Cl K, c ^ p ^ a = c → g c = c) : ∀ x ∈ SubfieldWithFiniteConstants p T a, g x = x :=
  fix_closure (K := K) fun x hx => hx.elim (hT x) (hc x)

theorem fix_Mk {g : HE.GK K} {X : Cv K} (hg : g ∈ X.G) (hc : ∀ c ∈ HE.kSet (K := K) p, g c = c) :
    ∀ x ∈ ConstantFieldCompositum₄ p X, g x = x :=
  fix_closure (K := K) fun x hx => hx.elim (fun h => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x h) (hc x)

theorem KQ_le_Mk_of_one_le (X : Cv K) {a : ℕ} (ha : 1 ≤ a) : SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a ≤ ConstantFieldCompositum₄ p X :=
  Subfield.closure_mono fun x hx => hx.elim Or.inl fun h => Or.inr ⟨a, ha, h⟩

theorem G_anti {X Z : Cv K} (h : X.F ≤ Z.F) : Z.G ≤ X.G := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h hx)

theorem field_le_of_eq_subfieldWithFiniteConstants {X X' : Cv K} {a : ℕ} (h : X'.F.toSubfield = SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a) : X.F ≤ X'.F := by
  intro x hx
  have : x ∈ X'.F.toSubfield := by rw [h]; exact Subfield.subset_closure (Or.inl hx)
  exact this

theorem mem_group_of_eq_subfieldWithFiniteConstants {X X' : Cv K} {a : ℕ} (h : X'.F.toSubfield = SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a) {g : HE.GK K}
    (hg : g ∈ X.G) (hc : ∀ c : HE.Cl K, c ^ p ^ a = c → g c = c) : g ∈ X'.G := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have : x ∈ X'.F.toSubfield := hx
  rw [h] at this
  exact fixes_subfieldWithFiniteConstants p (fun y hy => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg y hy) hc x this

theorem KQ_le_KQ_of_dvd (T : Set (HE.Cl K)) {a A : ℕ} (h : a ∣ A) : SubfieldWithFiniteConstants p T a ≤ SubfieldWithFiniteConstants p T A := by
  refine Subfield.closure_mono fun x hx => hx.elim Or.inl fun hc => Or.inr ?_
  obtain ⟨k, rfl⟩ := h
  have : ∀ j : ℕ, x ^ p ^ (a * j) = x := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hc]
  exact this k

theorem stab_lt {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} (hs : ∀ a, g a ∈ u ↔ a ∈ u) {b : HE.Cl K}
    (hbu : b ∈ u) (hgb : u.valuation (g b) < 1) : u.valuation b < 1 := by
  by_contra hlt
  have hb1 : u.valuation b = 1 := le_antisymm ((u.valuation_le_one_iff b).2 hbu) (not_lt.1 hlt)
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, map_zero] at hb1
    exact zero_ne_one hb1
  have hbinv : b⁻¹ ∈ u := (u.valuation_le_one_iff _).1 (by rw [map_inv₀, hb1, inv_one])
  have hgbinv : u.valuation (g b⁻¹) ≤ 1 := (u.valuation_le_one_iff _).2 ((hs _).2 hbinv)
  have h1 : u.valuation (g b) * u.valuation (g b⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hb0, map_one, map_one]
  have h2 : u.valuation (g b) * u.valuation (g b⁻¹) < 1 :=
    (mul_le_of_le_one_right' hgbinv).trans_lt hgb
  rw [h1] at h2
  exact lt_irrefl _ h2

theorem fr_sub {g₀ g : HE.GK K} {u : ValuationSubring (HE.Cl K)} {f n : ℕ} (h₀ : HE.Fr p g₀ u f)
    (h : HE.Fr p g u n) (hfn : f < n) : HE.Fr p (g₀⁻¹ * g) u (n - f) := by
  have hinv : ∀ a, g₀⁻¹ a ∈ u ↔ a ∈ u := fun a => by
    rw [← h₀.2.1 (g₀⁻¹ a), AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  refine ⟨by omega, fun a => by rw [AlgEquiv.mul_apply, hinv, h.2.1], fun a ha => ?_⟩
  set z := a ^ p ^ (n - f)
  have hz : z ∈ u := u.pow_mem ha _
  have hzz : z ^ p ^ f = a ^ p ^ n := by
    rw [← pow_mul, ← pow_add]; congr 2; omega
  set b := (g₀⁻¹ * g) a - z with hb
  have hga : (g₀⁻¹ * g) a ∈ u := by rw [AlgEquiv.mul_apply]; exact (hinv _).2 ((h.2.1 a).2 ha)
  have hbu : b ∈ u := u.sub_mem hga hz
  refine stab_lt (K := K) h₀.2.1 hbu ?_
  have e : g₀ b = (g a - a ^ p ^ n) - (g₀ z - z ^ p ^ f) := by
    rw [hb, map_sub, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, hzz]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (h.2.2 a ha) (h₀.2.2 z hz))

theorem fr_decomp (H : Subgroup (HE.GK K)) {g₀ : HE.GK K} {u : ValuationSubring (HE.Cl K)} {f : ℕ}
    (hg₀ : g₀ ∈ H) (h₀ : HE.Fr p g₀ u f) (hmin : ∀ g ∈ H, ∀ m, HE.Fr p g u m → f ≤ m) :
    ∀ n, ∀ g ∈ H, HE.Fr p g u n → ∃ (q : ℕ) (i : HE.GK K), i ∈ H ∧ HE.InertAt i u ∧ g = g₀ ^ q * i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hg hfr
    have hf := hmin g hg n hfr
    rcases hf.lt_or_eq with hlt | heq
    · obtain ⟨q, i, hi, hin, he⟩ := ih (n - f) (by have := h₀.1; omega) (g₀⁻¹ * g) (H.mul_mem (H.inv_mem hg₀) hg)
        (fr_sub p h₀ hfr hlt)
      refine ⟨q + 1, i, hi, hin, ?_⟩
      rw [pow_succ', mul_assoc, ← he, ← mul_assoc, mul_inv_cancel, one_mul]
    · subst heq
      exact ⟨1, g₀⁻¹ * g, H.mul_mem (H.inv_mem hg₀) hg, ArtinFrobeniusInertia.inert_of_fr h₀ hfr, by group⟩

theorem inert_conj' {i : HE.GK K} {w : ValuationSubring (HE.Cl K)} (h : HE.InertAt i w) (c : HE.GK K) :
    HE.InertAt (c * i * c⁻¹) (w.comap (c.symm : HE.Cl K →+* HE.Cl K)) := by
  obtain ⟨hW, hv⟩ := h
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · simp only [ValuationSubring.mem_comap, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    simp only [RingHom.coe_coe, AlgEquiv.symm_apply_apply]
    exact hW _
  · simp only [ValuationSubring.mem_comap, RingHom.coe_coe] at ha ⊢
    have h0 := hv _ ha
    rw [FrobeniusOnConstants.val_lt_one_iff] at h0 ⊢
    simp only [ValuationSubring.mem_comap, RingHom.coe_coe, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    have key : c.symm (c (i (c.symm a)) - a) = i (c.symm a) - c.symm a := by
      simp [map_sub]
    rcases h0 with h | h
    · left
      exact (map_eq_zero_iff _ c.symm.injective).mp (by rw [key, h])
    · right
      rwa [map_inv₀, key]

theorem inert_conj {i : HE.GK K} {w : ValuationSubring (HE.Cl K)} (h : HE.InertAt i w) (c : HE.GK K) :
    HE.InertAt (c * i * c⁻¹) (HE.act c w) := inert_conj' h c

end InertiaConjugation₂
end AffineCurveCorrespondences
end G
end PadicSections
