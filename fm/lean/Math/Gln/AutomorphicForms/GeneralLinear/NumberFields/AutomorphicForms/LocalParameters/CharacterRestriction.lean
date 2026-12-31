import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.StepStatements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverNumberField

open NumberField Filter Complex RamanujanSelberg Matrix
open GaussianFoundations QuaternionForms QuaternionForms.Local.Fields
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar ind)
open Automorphic.Curve (extend)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top
namespace Rules
variable (M : Model) (K : Type) [Field K] [NumberField K] (p : Nat.Primes)

theorem ps_inj {a b : Multiset ℂ} (h : ∀ j, FunctorialLifts₂.ps j a = FunctorialLifts₂.ps j b) : a = b := by
  have f : ∀ (c : Multiset ℂ) j, 0 < j → FunctorialLifts₂.ps j (c.filter (· ≠ 0)) = FunctorialLifts₂.ps j c := fun c j hj => by
    induction c using Multiset.induction_on with
    | empty => rfl
    | cons z c ih => by_cases z = 0 <;> simp_all [FunctorialLifts₂.ps, hj.ne']
  have e : a.filter (· ≠ 0) = b.filter (· ≠ 0) := vandermonde_moment_uniqueness.2 _ _ (by simp) fun j hj => (f a j hj).trans ((h j).trans (f b j hj).symm)
  have s : ∀ c : Multiset ℂ, c = c.filter (· ≠ 0) + .replicate (c.count 0) 0 := fun c => by
    rw [← Multiset.filter_eq', add_comm, Multiset.filter_add_not]
  have c : a.card = b.card := by simpa [FunctorialLifts₂.ps] using h 0
  rw [s a, s b, e] at c ⊢
  simp only [Multiset.card_add, Multiset.card_replicate, add_right_inj] at c
  rw [c]

theorem tr : M.TrRules K := by
  have := (numberFieldPlaces_residueCard_holds K).2.1
  have dim : ∀ φ (γ : Sys K) n, M.Tr φ γ → (∀ᶠ v in cofinite, (γ v).card = n) → IsChar n φ ∧ φ 1 = n := fun φ γ n ⟨⟨d, c⟩, t⟩ h => by
    obtain ⟨v, ⟨⟨u, hu⟩, e⟩, rfl⟩ := (((M.ex K).and t).and h).exists
    have e1 : φ 1 = (γ v).card := by simpa [FunctorialLifts₂.ps] using e u hu 0
    obtain rfl : d = (γ v).card := by
      obtain ⟨ρ, -, -, r⟩ := c
      rw [← r] at e1
      simpa using e1
    exact ⟨c, e1⟩
  refine ⟨⟨⟨1, by convert Automorphic.isChar_const (G := M.H K) 1; simp⟩, .of_forall fun v u _ j => by simp [FunctorialLifts₂.ps, ch]⟩,
    fun φ ψ γ δ ⟨⟨_, a⟩, b⟩ ⟨⟨_, c⟩, d⟩ => ⟨⟨_, a.mul c⟩, (b.and d).mono fun v h u hu j => (congrArg₂ (· * ·) (h.1 u hu j) (h.2 u hu j)).trans (FunctorialLifts₂.powerSum_tensor₅ ..).symm⟩,
    fun φ γ ⟨⟨_, a⟩, b⟩ => ⟨⟨_, a.star⟩, b.mono fun v h u hu j => by rw [cj, FunctorialLifts₂.ps_conj, ← h u hu]; rfl⟩,
    fun φ γ δ h => ⟨fun h' => (((M.ex K).and h.2).and h'.2).mono fun v ⟨⟨⟨u, hu⟩, a⟩, b⟩ => ps_inj fun j => (a u hu j).symm.trans (b u hu j),
      fun e => ⟨h.1, (h.2.and e).mono fun v h => h.2 ▸ h.1⟩⟩, fun φ γ Y h y => dim φ γ _ h (y.2.mono fun v ⟨c, hc, e⟩ => ?_), fun κ h => ?_⟩
  · rw [e, Multiset.card_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Multiset.card_map, (hc i).1]
  · obtain ⟨χ, t⟩ := (M.aut K _).1 (IsUnimodularCuspidalOff.wa ⟨h, fun v _ _ hz => Multiset.mem_singleton.1 hz ▸ (s_chr K).norm κ h v⟩)
    obtain ⟨⟨ρ, -, -, r⟩, o⟩ := dim χ _ 1 t (.of_forall fun _ => rfl)
    exact ⟨χ, t, by simpa using o, fun u u' => by simp [← r, trace, mul_apply]⟩

theorem all (e : Qbar →+* PadicAlgCl p) : ∃ x, ∀ a, M.e p (M.gal x a) = e a := by
  let := (M.e p).toAlgebra
  obtain ⟨x, hx⟩ := M.onto (e.toRatAlgHom.restrictNormal' Qbar)
  exact ⟨x, fun a => hx ▸ e.toRatAlgHom.restrictNormal_commutes Qbar a⟩

theorem ex (t : K →+* PadicAlgCl p) : ∃ x, M.DefinesPadicEmbedding x t := by
  let := (M.ε K).toAlgebra
  let := t.toAlgebra
  have : Algebra.IsAlgebraic K Qbar := .tower_top (K := ℚ) K
  obtain ⟨x, hx⟩ := all M p (IsAlgClosed.lift (R := K) (S := Qbar) (M := PadicAlgCl p)).toRingHom
  exact ⟨x, fun a => (hx _).trans (AlgHom.commutes _ a)⟩

variable {M K p} {x y : M.Z} {t : K →+* PadicAlgCl p}

theorem at_iff (h : M.DefinesPadicEmbedding x t) : M.DefinesPadicEmbedding y t ↔ x⁻¹ * y ∈ M.H K := by
  rw [M.mem]
  refine forall_congr' fun a => ?_
  rw [← h, (M.e p).injective.eq_iff, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.coe_inv, AlgEquiv.symm_apply_eq]

theorem at_move (h : M.DefinesPadicEmbedding x t) (g : LG p) : M.DefinesPadicEmbedding (M.j p g * x) (move g.1 t) := fun a => by
  rw [map_mul, AlgEquiv.mul_apply, M.usual, h]; rfl

theorem mem (h : M.DefinesPadicEmbedding x t) (g : LG p) : x⁻¹ * M.j p g * x ∈ M.H K ↔ g ∈ CompletionLanglandsSubgroup t := by
  rw [mul_assoc, ← at_iff h, CompletionLanglandsSubgroup, Subgroup.mem_comap, Subgroup.mem_iInf]
  exact forall_congr' fun a => by rw [at_move h g a]; rfl

theorem eq (h : M.DefinesPadicEmbedding x t) {φ : M.H K → ℂ} (c : ∀ u w, φ (w * u * w⁻¹) = φ u) (g : LG p) : M.loc t φ g = extend φ (x⁻¹ * M.j p g * x) := by
  have e : ∃ x, M.DefinesPadicEmbedding x t := ⟨x, h⟩
  rw [Model.loc, dite_eq_left e, extend, extend]
  by_cases m : g ∈ CompletionLanglandsSubgroup t
  · rw [dite_eq_left ((mem e.choose_spec g).2 m), dite_eq_left ((mem h g).2 m), ← c _ ⟨_, (at_iff h).1 e.choose_spec⟩]
    exact congrArg φ (Subtype.ext (by simp [mul_assoc]))
  · rw [dite_eq_right (mt (mem e.choose_spec g).1 m), dite_eq_right (mt (mem h g).1 m)]

variable (M K p)

theorem loc : M.LocRules K p := by
  have e : ∀ t : K →+* PadicAlgCl p, ∃ x, M.DefinesPadicEmbedding x t ∧ ∀ φ g, M.loc t φ g = extend φ (x⁻¹ * M.j p g * x) := fun t =>
    ⟨_, (ex M K p t).choose_spec, fun φ g => dite_eq_left (ex M K p t)⟩
  have := Automorphic.Curve.finite_cosets (M.isOpen K)
  have := Subgroup.finiteIndex_of_finite_quotient (H := M.H K)
  have cj := (M.j p).continuous
  let J (x : M.Z) : LG p →* M.Z := ⟨⟨fun g => x⁻¹ * M.j p g * x, by simp⟩, fun _ _ => by simp [mul_assoc]⟩
  refine ⟨all M p, ex M K p, fun _ _ g h => mem h g, fun _ _ _ g h c => eq h c g, fun t => ?_, fun t φ g m => ?_, fun t φ => ?_, fun t => ?_, fun t φ h g c => ?_, fun φ g c => ?_⟩
  · obtain ⟨x, h, e⟩ := e t
    exact ⟨⟨((J x).comp (CompletionLanglandsSubgroup t).subtype).codRestrict _ fun g => (mem h g).2 g.2, Continuous.subtype_mk (show Continuous fun g : CompletionLanglandsSubgroup t => x⁻¹ * M.j p g * x by fun_prop) _⟩,
      fun φ g => (e φ g).trans (dite_eq_left ((mem h g).2 g.2))⟩
  · obtain ⟨x, h, e⟩ := e t
    exact (e φ g).trans (dite_eq_right (mt (mem h g).1 m))
  · obtain ⟨x, -, e⟩ := e t
    have := continuous_extend (M.isOpen K) φ
    rw [funext (e φ)]; fun_prop
  · obtain ⟨x, h, -⟩ := e t
    rw [show CompletionLanglandsSubgroup t = (M.H K).comap (J x) from Subgroup.ext fun g => (mem h g).symm]
    exact ⟨(M.isOpen K).preimage (show Continuous fun g => x⁻¹ * M.j p g * x by fun_prop), ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩⟩
  · obtain ⟨x, a, e⟩ := e t
    rw [eq (at_move a h) c, e]
    simp [mul_assoc]
  · let := Fintype.ofFinite (M.Z ⧸ M.H K)
    let T (x : M.Z) : K →+* PadicAlgCl p := (M.e p).comp ((M.gal x).toRingEquiv.toRingHom.comp (M.ε K))
    have a : ∀ x, M.DefinesPadicEmbedding x (T x) := fun _ _ => rfl
    rw [Automorphic.Curve.ind_eq]
    refine Fintype.sum_bijective (fun c => T c.out) ⟨fun c d h => ?_, fun t => ?_⟩ _ _ fun d => (eq (a _) c g).symm
    · rw [← c.out_eq, ← d.out_eq]
      exact QuotientGroup.eq.2 ((at_iff (a _)).1 (by rw [show T c.out = _ from h]; exact a _))
    · obtain ⟨x, h, -⟩ := e t
      exact ⟨x, RingHom.ext ((at_iff h).2 (QuotientGroup.eq.1 (Quotient.out_eq _).symm))⟩

end Rules
end GeneralLinearForms.Local
