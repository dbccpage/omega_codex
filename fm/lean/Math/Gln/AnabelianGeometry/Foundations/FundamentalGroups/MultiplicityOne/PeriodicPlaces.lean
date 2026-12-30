import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.TowerStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.PeriodicOrbits
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.ZerosAndPoles
import Gln.AnabelianGeometry.Foundations.Curves.LimitField.PlaceRestriction

noncomputable section
namespace PadicSections
namespace G
namespace TowerPeriodicPlaces
open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def th (ph : twT k L A l S ≃+* twT k L A l S)
    (h1 : ∀ x : L, ∃ y : L, ph (algebraMap L _ x) = algebraMap L _ y)
    (h2 : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y) : L ≃+* L where
  toFun x := (h1 x).choose
  invFun x := (h2 x).choose
  left_inv x := by
    apply (algebraMap L (twT k L A l S)).injective
    rw [← (h2 _).choose_spec, ← (h1 x).choose_spec, RingEquiv.symm_apply_apply]
  right_inv x := by
    apply (algebraMap L (twT k L A l S)).injective
    rw [← (h1 _).choose_spec, ← (h2 x).choose_spec, RingEquiv.apply_symm_apply]
  map_mul' x y := by
    apply (algebraMap L (twT k L A l S)).injective
    have e := (h1 (x * y)).choose_spec
    generalize (h1 (x * y)).choose = c at e ⊢
    rw [map_mul, map_mul, (h1 x).choose_spec, (h1 y).choose_spec] at e
    show _ = algebraMap L _ ((h1 x).choose * (h1 y).choose)
    rw [map_mul]; exact e.symm
  map_add' x y := by
    apply (algebraMap L (twT k L A l S)).injective
    have e := (h1 (x + y)).choose_spec
    generalize (h1 (x + y)).choose = c at e ⊢
    rw [map_add, map_add, (h1 x).choose_spec, (h1 y).choose_spec] at e
    show _ = algebraMap L _ ((h1 x).choose + (h1 y).choose)
    rw [map_add]; exact e.symm

theorem th_spec (ph : twT k L A l S ≃+* twT k L A l S) h1 h2 (a : L) :
    ph (algebraMap L _ a) = algebraMap L _ (th ph h1 h2 a) := (h1 a).choose_spec

theorem th_iter (ph : twT k L A l S ≃+* twT k L A l S) h1 h2 :
    ∀ (n : ℕ) (a : L), (⇑ph)^[n] (algebraMap L _ a) = algebraMap L _ ((⇑(th ph h1 h2))^[n] a)
  | 0, a => rfl
  | n + 1, a => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, th_spec ph h1 h2, th_iter ph h1 h2 n]

theorem ringEquiv_pow_apply_eq_iterate {R : Type} [Semiring R] (θ : R ≃+* R) (n : ℕ) (a : R) : (θ ^ n) a = (⇑θ)^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Function.iterate_succ_apply', ← ih]; rfl

theorem vlt_of (V : ValuationSubring L) (f : L) (h : f ∈ V ∧ f⁻¹ ∉ V) :
    V.valuation f < 1 := by
  refine lt_of_le_of_ne ((V.valuation_le_one_iff f).2 h.1) fun he => h.2 ?_
  rw [← V.valuation_le_one_iff, map_inv₀, he, inv_one]

theorem of_vlt (V : ValuationSubring L) (f : L) (hf : f ≠ 0) (h : V.valuation f < 1) :
    f ∈ V ∧ f⁻¹ ∉ V := by
  refine ⟨(V.valuation_le_one_iff f).1 h.le, fun hi => ?_⟩
  have h2 := (V.valuation_le_one_iff _).2 hi
  rw [map_inv₀] at h2
  have h0 : 0 < V.valuation f := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hf
  have := (inv_le_one₀ h0).1 h2
  exact absurd h (not_lt.2 this)

theorem th_const (ph : twT k L A l S ≃+* twT k L A l S) h1 h2 (Q : ℕ)
    (hc : ∀ c : k, ph (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c) ^ Q) :
    ∀ (n : ℕ) (c : k), ∃ c' : k, (⇑(th ph h1 h2))^[n] (algebraMap k L c) = algebraMap k L c'
  | 0, c => ⟨c, rfl⟩
  | n + 1, c => by
    obtain ⟨c', h⟩ := th_const ph h1 h2 Q hc n (c ^ Q)
    refine ⟨c', ?_⟩
    rw [Function.iterate_succ_apply]
    have : th ph h1 h2 (algebraMap k L c) = algebraMap k L (c ^ Q) := by
      apply (algebraMap L (twT k L A l S)).injective
      rw [← th_spec, hc, map_pow, map_pow]
    rw [this, h]

theorem per (hk : IsAlgClosed k) (hL : IsFunField k L) {Q : ℕ}
    {ph : twT k L A l S ≃+* twT k L A l S} (hph : twFrob Q ph) (y : HPlace k L) :
    ∃ s : ℕ, 1 ≤ s ∧ CurveTraceFormula.phFix ((ph : RingAut (twT k L A l S)) ^ s) y := by
  classical
  set θ := th ph hph.2.1 hph.2.2.1
  obtain ⟨f, hf0, hfy⟩ := MarkedCurveModel.PlacesAlgebraicExtension.exists_zero (K := k) (L := L) y
  obtain ⟨N, hN, hNf⟩ := exists_frobenius_iterate_fix_finset hph {f}
  have hθf : (⇑θ)^[N] f = f := by
    apply (algebraMap L (twT k L A l S)).injective
    rw [← th_iter, hNf f (Finset.mem_singleton_self f)]
  set φ : L ≃+* L := θ ^ N
  have hφ : ∀ a, φ a = (⇑θ)^[N] a := ringEquiv_pow_apply_eq_iterate θ N
  have hφf : φ f = f := by rw [hφ, hθf]
  have hφfi : φ f⁻¹ = f⁻¹ := by rw [map_inv₀, hφf]
  let cm : HPlace k L → HPlace k L := fun V => ⟨V.1.comap φ.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]
      show φ (algebraMap k L c) ∈ V.1
      obtain ⟨c', h⟩ := th_const ph hph.2.1 hph.2.2.1 Q hph.2.2.2.1 N c
      rw [hφ, h]; exact V.2.1 c',
    fun h => V.2.2 (eq_top_iff.2 fun b _ => by
      have hb : φ.symm b ∈ V.1.comap φ.toRingHom := by rw [h]; exact trivial
      rw [ValuationSubring.mem_comap] at hb
      simpa using hb)⟩
  have hcm : ∀ V a, a ∈ (cm V).1 ↔ φ a ∈ V.1 := fun V a => ValuationSubring.mem_comap
  have hinj : Function.Injective cm := by
    intro V W h
    apply Subtype.ext
    ext a
    have := congrArg (fun X : HPlace k L => φ.symm a ∈ X.1) h
    simp only [hcm, RingEquiv.apply_symm_apply] at this
    exact Iff.of_eq this
  set Z : Set (HPlace k L) := {V | f ∈ V.1 ∧ f⁻¹ ∉ V.1}
  have hZ : Z.Finite := (FiniteZerosPoles.zeros_fin k L hk hL f hf0).subset fun V hV => vlt_of V.1 f hV
  have hZc : ∀ V ∈ Z, cm V ∈ Z := fun V hV =>
    ⟨(hcm V f).2 (by rw [hφf]; exact hV.1), fun h => hV.2 (by rw [← hφfi]; exact (hcm V _).1 h)⟩
  have horb : {z | ∃ m : ℕ, cm^[m] y = z} ⊆ Z := by
    rintro _ ⟨m, rfl⟩
    induction m with
    | zero => exact of_vlt y.1 f hf0 hfy
    | succ m ih => rw [Function.iterate_succ_apply']; exact hZc _ ih
  obtain ⟨n, hn, hny⟩ := exists_iterate_eq_self_of_finite_orbit₂ cm hinj y (hZ.subset horb)
  have hit : ∀ (m : ℕ) (V : HPlace k L) (a : L), a ∈ (cm^[m] V).1 ↔ (⇑θ)^[N * m] a ∈ V.1 := by
    intro m
    induction m with
    | zero => intro V a; rfl
    | succ m ih =>
      intro V a
      rw [Function.iterate_succ_apply, ih, hcm, hφ, show N * (m + 1) = N + N * m by ring,
        Function.iterate_add_apply]
  refine ⟨N * n, Nat.mul_pos hN hn, ?_⟩
  intro a b hab
  rw [tower_ringEquiv_pow_apply, th_iter ph hph.2.1 hph.2.2.1] at hab
  have hb := (algebraMap L (twT k L A l S)).injective hab
  subst hb
  rw [← hit n y a, hny]

end TowerPeriodicPlaces
end G
end PadicSections
