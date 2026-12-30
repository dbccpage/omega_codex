import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.FamilyStatements
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.FlatSections
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.ResidueDisc

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.L
open Raw
variable {K₀ K₁ : IntermediateField ℚ ℂ} {n g : ℕ}

structure Sc (K₁ : IntermediateField ℚ ℂ) (n : ℕ) where
  b : ℕ
  d : MP (Fin n) (IntegersAwayFrom₂ K₁ b)
  y₀ : Fin n → ℂ
  s : ℂ
  κ : ℂ

def rescaleFamily (Φ : Raw K₀ n g) (X : Sc K₁ n) (t : ℂ) : Raw K₁ n g :=
  ⟨Φ.ι, Φ.o, Φ.E, X.b, X.d, Φ.T, fun τ => X.s⁻¹ • (Φ.y τ - X.y₀), fun z ξ => Φ.sec z (X.s • ξ), fun τ => X.κ * Φ.a τ,
    fun i τ z => Φ.θ i τ (t • z), fun τ => t⁻¹ • Φ.P τ, fun τ => t • Φ.η τ⟩

structure Adm (Φ : Raw K₀ n g) (X : Sc K₁ n) : Prop where
  le : K₀ ≤ K₁
  fin : FiniteDimensional ℚ K₁
  b_ne : X.b ≠ 0
  mem : (∀ i, X.y₀ i ∈ K₁) ∧ X.s ∈ K₁ ∧ X.κ ∈ K₁
  ne : X.s ≠ 0 ∧ X.κ ≠ 0
  d_eq : ∃ c ∈ K₁, c ≠ 0 ∧ ∀ τ, MvPolynomial.aeval (X.s⁻¹ • (Φ.y τ - X.y₀)) X.d = c * MvPolynomial.aeval (Φ.y τ) Φ.d
  etale : ∃ A u w : Polynomial (MvPolynomial (Fin n) (IntegersAwayFrom₂ K₁ X.b)), A.Monic ∧ u * A + w * A.derivative = Polynomial.C X.d ∧
    ∀ τ ∈ Φ.T, A.eval₂ (MvPolynomial.aeval (X.s⁻¹ • (Φ.y τ - X.y₀))).toRingHom (X.κ * Φ.a τ) = 0

variable {Φ : Raw K₀ n g} {X : Sc K₁ n} {t : ℂ}

theorem integersAway_one_le {K : IntermediateField ℚ ℂ} (b : ℕ) : IntegersAwayFrom₂ K 1 ≤ IntegersAwayFrom₂ K b := fun _ h =>
  Subring.subset_closure (.inr (mem_localizedIntegers_one_iff.1 h))

theorem mem_eq {T : Type} {A : Subring (T → ℂ)} {f f' : T → ℂ} (h : f' ∈ A) (e : ∀ τ, f τ = f' τ) : f ∈ A := (funext e : f = f') ▸ h

def di (Φ : Raw K₀ n g) : BaseFunction Φ := fun τ => (MvPolynomial.aeval (Φ.y τ) Φ.d)⁻¹

theorem regK_le (A : Subring (BaseFunction Φ)) (hc : ∀ c ∈ IntegersAwayFrom₂ K₀ Φ.b, cst Φ c ∈ A) (hy : ∀ i, yy Φ i ∈ A)
    (ha : (fun τ => Φ.a τ : BaseFunction Φ) ∈ A) (hd : di Φ ∈ A) : RegK Φ K₀ ≤ A := by
  have hb : cst Φ (Φ.b : ℂ)⁻¹ ∈ A := hc _ (Subring.subset_closure (.inl rfl))
  refine Subring.closure_le.2 ?_
  rintro f (h | rfl | rfl | rfl)
  · exact pol_ind (fun c h => hc c (integersAway_one_le _ h)) hy h
  · exact ha
  · have := mul_mem (pow_mem hb (cc Φ)) hd
    refine mem_eq (this) fun τ => ?_
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, bd, mul_inv, di, constFunction_apply_eq, inv_pow]
  · exact hb

theorem inv_denominator_mem_regular (hb : Φ.b ≠ 0) : di Φ ∈ RegK Φ K₀ := by
  have := mul_mem (pow_mem (natCast_mem (RegK Φ K₀) Φ.b) (cc Φ)) (inv_mem_regularFunctions (Φ := Φ) (K := K₀))
  refine mem_eq (this) fun τ => ?_
  have : (Φ.b : ℂ) ^ cc Φ ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb)
  simp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, bd, mul_inv, di, Pi.natCast_apply]
  rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]

theorem twistedConjugate_mem (i) : yy Φ i ∈ RegK Φ K₀ := pol_le (Subring.subset_closure (Or.inr ⟨i, rfl⟩))

theorem regular_rescale_le (h : Adm Φ X) (hb : Φ.b ≠ 0) (A : Subring (BaseFunction Φ)) (hc : ∀ c ∈ K₁, cst Φ c ∈ A) (hR : RegK Φ K₀ ≤ A) :
    RegK (rescaleFamily Φ X t) K₁ ≤ A := by
  refine regK_le (Φ := rescaleFamily Φ X t) A (fun c k => hc c (mem_field_of_mem_localizedIntegers₂ k)) (fun i => ?_) ?_ ?_
  · exact mul_mem (hc _ (inv_mem h.mem.2.1)) (sub_mem (hR (twistedConjugate_mem i)) (hc _ (h.mem.1 i)))
  · exact mul_mem (hc _ h.mem.2.2) (hR a_mem)
  · obtain ⟨c, k, -, e⟩ := h.d_eq
    refine mem_eq (mul_mem (hc _ (inv_mem k)) (hR (inv_denominator_mem_regular hb))) fun τ => ?_
    exact (congrArg Inv.inv (e τ.1)).trans (mul_inv _ _)

theorem regular_le_of_regular_rescale_le (h : Adm Φ X) (A : Subring (BaseFunction Φ)) (hc : ∀ c ∈ K₁, cst Φ c ∈ A) (hR : RegK (rescaleFamily Φ X t) K₁ ≤ A) :
    RegK Φ K₀ ≤ A := by
  refine regK_le A (fun c k => hc c (h.le (mem_field_of_mem_localizedIntegers₂ k))) (fun i => ?_) ?_ ?_
  · refine mem_eq (add_mem (mul_mem (hc _ h.mem.2.1) (hR (twistedConjugate_mem (Φ := rescaleFamily Φ X t) i))) (hc _ (h.mem.1 i))) fun τ => ?_
    show Φ.y τ i = X.s * (X.s⁻¹ * (Φ.y τ i - X.y₀ i)) + X.y₀ i
    rw [mul_inv_cancel_left₀ h.ne.1, sub_add_cancel]
  · refine mem_eq (mul_mem (hc _ (inv_mem h.mem.2.2)) (hR (a_mem (Φ := rescaleFamily Φ X t)))) fun τ => ?_
    exact (inv_mul_cancel_left₀ h.ne.2 _).symm
  · obtain ⟨c, k, k0, e⟩ := h.d_eq
    refine mem_eq (mul_mem (hc _ k) (hR (inv_denominator_mem_regular (Φ := rescaleFamily Φ X t) h.b_ne))) fun τ => ?_
    show _ = c * (MvPolynomial.aeval (X.s⁻¹ • (Φ.y τ - X.y₀)) X.d)⁻¹
    rw [e, mul_inv, mul_inv_cancel_left₀ k0]; rfl

def Sat {F : Type} [CommRing F] (S : Subring F) : Subring F where
  carrier := {f | ∃ m : ℕ, m ≠ 0 ∧ m * f ∈ S}
  mul_mem' := by
    rintro a b ⟨m, h, k⟩ ⟨m', h', k'⟩
    refine ⟨m * m', mul_ne_zero h h', ?_⟩
    convert mul_mem k k' using 1; push_cast; ring
  one_mem' := ⟨1, one_ne_zero, by simpa using S.one_mem⟩
  add_mem' := by
    rintro a b ⟨m, h, k⟩ ⟨m', h', k'⟩
    refine ⟨m * m', mul_ne_zero h h', ?_⟩
    convert add_mem (mul_mem (natCast_mem S m') k) (mul_mem (natCast_mem S m) k') using 1; push_cast; ring
  zero_mem' := ⟨1, one_ne_zero, by simpa using S.zero_mem⟩
  neg_mem' := by
    rintro a ⟨m, h, k⟩
    exact ⟨m, h, by rw [mul_neg]; exact neg_mem k⟩

theorem sat_ext {F : Type} [CommRing F] (S : Subring F) (φ : S →+* ℂ) :
    ∃ ψ : Sat S →+* ℂ, ∀ (f : Sat S) (m : ℕ) (x : S), x.1 = m * f.1 → φ x = m * ψ f := by
  choose M hM hS using fun f : Sat S => f.2
  have hM' : ∀ f, (M f : ℂ) ≠ 0 := fun f => by exact_mod_cast hM f
  let ψ : Sat S → ℂ := fun f => φ ⟨_, hS f⟩ / M f
  have key : ∀ (f : Sat S) (m : ℕ) (x : S), x.1 = m * f.1 → φ x = m * ψ f := by
    intro f m x e
    have : (M f : S) * x = m * ⟨_, hS f⟩ := Subtype.ext (by push_cast; rw [e]; ring)
    have := congrArg φ this
    simp only [map_mul, map_natCast] at this
    have h0 := hM' f
    simp only [ψ]; field_simp; linear_combination this
  refine ⟨⟨⟨⟨ψ, ?_⟩, fun a b => ?_⟩, ?_, fun a b => ?_⟩, key⟩
  · simpa using (key 1 1 1 (by simp)).symm
  · have := key (a * b) (M a * M b) (⟨_, hS a⟩ * ⟨_, hS b⟩) (by push_cast; ring)
    rw [map_mul, key a (M a) _ rfl, key b (M b) _ rfl] at this
    apply mul_left_cancel₀ (mul_ne_zero (hM' a) (hM' b))
    push_cast at this; linear_combination -this
  · simpa using (key 0 1 0 (by simp)).symm
  · have := key (a + b) (M a * M b) (M b * ⟨_, hS a⟩ + M a * ⟨_, hS b⟩) (by push_cast; ring)
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, key a (M a) _ rfl, key b (M b) _ rfl] at this
    apply mul_left_cancel₀ (mul_ne_zero (hM' a) (hM' b))
    push_cast at this; simp only []; linear_combination -this

theorem nat_clear {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {c : ℂ} (h : c ∈ K) : ∃ m : ℕ, m ≠ 0 ∧ m * c ∈ IntegersAwayFrom₂ K 1 := by
  have h1 : IsAlgebraic ℚ c := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨c, h⟩ : K)).algHom K.val
  obtain ⟨m, h0, k⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h1).exists_integral_multiple
  refine ⟨m.natAbs, Int.natAbs_ne_zero.2 h0, mem_localizedIntegers_one_iff.2 ⟨mul_mem (natCast_mem K _) h, ?_⟩⟩
  rw [zsmul_eq_mul] at k
  rcases Int.natAbs_eq m with e | e
  · rw [e] at k; simpa using k
  · rw [e] at k; simpa using k.neg

end MumfordTateTateForms.LG.LevelRing.L
