import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.AbstractSteps

open Matrix Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.TwistedTrace.TwistedConjugation₄
open GeneralLinearForms.NoTransfers (nrm Cyc MatrixHilbertNinety)

section
variable {Γ : Type} [Group Γ] (τ : Γ →* Γ)
theorem nrm_map {M M' F : Type} [Monoid M] [Monoid M'] [FunLike F M M'] [MonoidHomClass F M M'] (φ : F) {σ : M → M} {σ' : M' → M'}
    (h : ∀ x, φ (σ x) = σ' (φ x)) (y : M) : ∀ n, φ (nrm σ y n) = nrm σ' (φ y) n
  | 0 => map_one φ
  | n + 1 => by rw [nrm, nrm, map_mul, h, nrm_map φ h y n]
theorem nrm_tw (g y : Γ) : ∀ n, nrm τ (g⁻¹ * y * τ g) n = g⁻¹ * nrm τ y n * τ^[n] g
  | 0 => by simp [nrm]
  | n + 1 => by rw [nrm, nrm, nrm_tw g y n, Function.iterate_succ_apply']; simp [mul_assoc]
theorem nrm_succ (y : Γ) : ∀ n, y * τ (nrm τ y n) = nrm τ y n * τ^[n] y
  | 0 => by simp [nrm]
  | n + 1 => by rw [Function.iterate_succ_apply', nrm, mul_assoc, ← map_mul, ← nrm_succ y n]
variable {τ} {γ : Γ}
theorem commute_map_of_fixed (hγ : τ γ = γ) {x} (h : Commute x γ) : Commute (τ x) γ := hγ ▸ h.map τ
theorem commute_nrm_of_fixed (hγ : τ γ = γ) {x} (h : Commute x γ) : ∀ n, Commute (nrm τ x n) γ
  | 0 => .one_left _
  | n + 1 => h.mul_left (commute_map_of_fixed hγ (commute_nrm_of_fixed hγ h n))
def HilbertNinety (τ : Γ →* Γ) (r : ℕ) : Prop := ∀ t, nrm τ t r = 1 → ∃ y, t * τ y = y ∧ ∀ c, (∀ i, Commute c (nrm τ t i)) → Commute c y
theorem tw_of_nrm {r} (H : HilbertNinety τ r) (hγ : τ γ = γ) (hc : ∀ x y, Commute x γ → Commute y γ → Commute x y) {δ p} (hδ : Commute δ γ) (hp : Commute p γ)
    (e : nrm τ δ r = nrm τ p r) : ∃ y, Commute y γ ∧ y⁻¹ * δ * τ y = p := by
  have ht := hp.inv_left.mul_left hδ
  have : ∀ n, nrm τ p n * nrm τ (p⁻¹ * δ) n = nrm τ δ n := fun n => by
    induction n with
    | zero => simp [nrm]
    | succ n ih =>
      rw [nrm, nrm, nrm, ← ih, map_mul, mul_assoc, (hc _ _ (commute_map_of_fixed hγ (commute_nrm_of_fixed hγ hp n)) ht).left_comm]; simp [mul_assoc]
  obtain ⟨y, h1, h2⟩ := H (p⁻¹ * δ) (by simpa [e] using this r)
  have hy := (h2 γ fun i => (commute_nrm_of_fixed hγ ht i).symm).symm
  refine ⟨y, hy, ?_⟩
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at h1 ⊢
  rw [h1, (hc _ _ hy hp).eq]

def TwistedConjGroup (_ : Γ →* Γ) : Type := Γ
def TwistedConjGroup.mk (τ : Γ →* Γ) : Γ ≃ TwistedConjGroup τ := Equiv.refl _
instance [Countable Γ] : Countable (TwistedConjGroup τ) := ‹_›
instance : MulAction (Γ × Multiplicative ℤ) (TwistedConjGroup τ) where
  smul l y := TwistedConjGroup.mk τ (l.1 * (TwistedConjGroup.mk τ).symm y * (τ l.1)⁻¹)
  one_smul y := show TwistedConjGroup.mk τ (1 * (TwistedConjGroup.mk τ).symm y * (τ 1)⁻¹) = y by simp
  mul_smul l l' y := show TwistedConjGroup.mk τ (l.1 * l'.1 * (TwistedConjGroup.mk τ).symm y * (τ (l.1 * l'.1))⁻¹) =
    TwistedConjGroup.mk τ (l.1 * (l'.1 * (TwistedConjGroup.mk τ).symm y * (τ l'.1)⁻¹) * (τ l.1)⁻¹) by simp [mul_assoc]
theorem smul_iff (l : Γ × Multiplicative ℤ) (y y' : Γ) : l • TwistedConjGroup.mk τ y = TwistedConjGroup.mk τ y' ↔ l.1⁻¹ * y' * τ l.1 = y :=
  show l.1 * y * (τ l.1)⁻¹ = y' ↔ _ from ⟨fun h => by simp [← h, mul_assoc], fun h => by simp [← h, mul_assoc]⟩
end

section
variable {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
theorem iter (f : R →+* R) {r : ℕ} (h : f ^ r = 1) (g : GL (Fin m) R) : (GeneralLinearGroup.map f)^[r] g = g := by
  have : ∀ n, (GeneralLinearGroup.map f)^[n] g = GeneralLinearGroup.map (f ^ n) g := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']; rfl
  rw [this, h]; rfl
theorem comp_map (f : R →+* S) {γ : GL (Fin m) R} (h : Comp γ.val) : Comp (GeneralLinearGroup.map f γ).val := fun a b hb => by
  show f (γ.val a b) = _
  rw [h a b hb]; split_ifs <;> simp
theorem comp_of_map (f : R →+* S) (i : Function.Injective f) {γ : GL (Fin m) R} (h : Comp (GeneralLinearGroup.map f γ).val) : Comp γ.val := fun a b hb =>
  i ((h a b hb).trans (by split_ifs <;> simp))
theorem map_inj (f : R →+* S) (i : Function.Injective f) : Function.Injective (GeneralLinearGroup.map (n := Fin m) f) := fun _ _ h =>
  Units.ext (Matrix.ext fun a b => i (congrArg (·.val a b) h))
theorem charpoly_eq_of_isConj {x y : GL (Fin m) R} (h : IsConj x y) : x.val.charpoly = y.val.charpoly := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  simpa using (charpoly_units_conj c x.val).symm
theorem comp_eq (C : St_comp) {x y : GL (Fin m) R} (hx : Comp x.val) (hy : Comp y.val) (h : IsConj x y) : x = y :=
  Units.ext (Matrix.ext fun a b => by
    by_cases e : b.val + 1 < m
    · rw [hx a b e, hy a b e]
    · rw [C.last R m _ hx a b (by omega), C.last R m _ hy a b (by omega), charpoly_eq_of_isConj h])
theorem commute_of_commute_comp (C : St_comp) {γ : GL (Fin m) R} (h : Comp γ.val) (x y : GL (Fin m) R) (hx : Commute x γ) (hy : Commute y γ) : Commute x y :=
  Commute.units_of_val (Algebra.commute_of_mem_adjoin_singleton_of_commute (C.memAdjoinOfCommute R m _ _ h hy.units_val) hx.units_val)
theorem h90 (N : MatrixHilbertNinety) (σ : R →+* R) {r} (c : Cyc σ m r) : HilbertNinety (GeneralLinearGroup.map (n := Fin m) σ) r := fun t ht => by
  have e := nrm_map (Units.coeHom _) (σ := GeneralLinearGroup.map σ) (σ' := σ.mapMatrix) (fun _ => rfl) t
  obtain ⟨y, hy, ⟨u, rfl⟩, h⟩ := N R σ m r t.val c (by rw [← Units.coeHom_apply, ← e, ht]; rfl)
  refine ⟨u, Units.ext h, fun c hc => Commute.units_of_val ?_⟩
  refine Submodule.span_induction (p := fun y _ => Commute c.val y) ?_ (.zero_right _) (fun _ _ _ _ => .add_right) (fun a _ _ h => h.smul_right a) hy
  rintro _ ⟨i, rfl⟩
  exact (e i) ▸ (hc i).units_val
theorem fixed (f : R →+* S) (i : Function.Injective f) (σ : S →+* S) (h : ∀ x, σ x = x → ∃ y, f y = x) (g : GL (Fin m) S)
    (hg : GeneralLinearGroup.map σ g = g) : ∃ x, GeneralLinearGroup.map f x = g := by
  have key : ∀ g : GL (Fin m) S, GeneralLinearGroup.map σ g = g → ∃ x, f.mapMatrix x = g.val := fun g hg => by
    choose x hx using fun a b => h (g.val a b) (congrArg (·.val a b) hg)
    exact ⟨x, Matrix.ext hx⟩
  obtain ⟨x, hx⟩ := key g hg
  obtain ⟨x', hx'⟩ := key g⁻¹ (by rw [map_inv, hg])
  have j : Function.Injective (f.mapMatrix (m := Fin m)) := Matrix.map_injective i
  exact ⟨⟨x, x', j (by rw [map_mul, hx, hx']; simp), j (by rw [map_mul, hx, hx']; simp)⟩, Units.ext hx⟩
end

end GeneralLinearForms.TwistedTrace.TwistedConjugation₄
