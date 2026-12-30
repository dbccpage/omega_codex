import Gln.Functoriality.SmallRank.TraceFormula.QuaternionComparison.WeightedOrbitSums
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.ClassFieldTheory.HasseNorm.UnramifiedInvolution
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
section
open scoped Classical
open MulAction Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (Match reducedNorm₂)
noncomputable section
namespace HilbertGaloisRepresentation
section
variable {F : Type} [Field F] [NumberField F] (v : Pl F) (D : Type) [Ring D] [Algebra (Fv F v) D]
def scD : (Fv F v)ˣ →* Dˣ := Units.map (algebraMap (Fv F v) D).toMonoidHom
def scG : (Fv F v)ˣ →* GLv (Fin 2) v := GeneralLinearGroup.scalar (Fin 2)
def IwahoriGL2 : Subgroup (GLv (Fin 2) v) := Subgroup.closure {g | g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) ∧ ‖g.val 1 0‖ < 1}
def fSt (g : GLv (Fin 2) v) : ℂ :=
  (if g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) then 2 / ((SymplecticTransfer.qv v : ℂ) + 1) else 0) - if g ∈ IwahoriGL2 v then 1 else 0
variable {v D} [Module.Free (Fv F v) D] [Module.Finite (Fv F v) D] [TopologicalSpace D]
def SplitOrbitalSumsVanish (K' : Subgroup (GLv (Fin 2) v)) (f' : GLv (Fin 2) v → ℂ) : Prop :=
  ∀ g : GLv (Fin 2) v, g.val.charpoly.Separable → ¬ SimpleTraceFormula.Ell g → ∀ S : Subgroup (GLv (Fin 2) v),
    (∀ a ∈ S, a * g = g * a) → (∀ y : GLv (Fin 2) v ⧸ K', Finite (stabilizer S y)) →
    {ω : orbitRel.Quotient S (GLv (Fin 2) v ⧸ K') | f' (ω.out.out⁻¹ * g * ω.out.out) ≠ 0}.Finite →
    orb S K' f' g = 0
structure Pair (K : Subgroup Dˣ) (f : Dˣ → ℂ) (U : Set Dˣ) (K' : Subgroup (GLv (Fin 2) v))
    (f' : GLv (Fin 2) v → ℂ) (z : ℂ) : Prop where
  isOpenIsCompactNormal : IsOpen (K : Set Dˣ) ∧ IsCompact (K : Set Dˣ) ∧ K.Normal
  oc' : IsOpen (K' : Set (GLv (Fin 2) v)) ∧ IsCompact (K' : Set (GLv (Fin 2) v))
  hf : IsComplexHeckeFunction K f
  hf' : IsComplexHeckeFunction K' f'
  hU : IsComplexHeckeFunction K (U.indicator 1) ∧ ∀ a, f a ≠ 0 → a ∈ U
  om : ∃ Ω : Set (GLv (Fin 2) v), IsComplexHeckeFunction K' (Ω.indicator 1) ∧
    ∀ g g', Match g g' → (∃ y, y⁻¹ * g' * y ∈ U) → ∃ y, y⁻¹ * g * y ∈ Ω
  ell : ∀ J ≤ K, IsOpen (J : Set Dˣ) → J.Normal → ∃ κ : ℂ, κ ≠ 0 ∧ ∀ u : (Fv F v)ˣ, ‖(u : Fv F v)‖ < 1 →
    Finite (Dˣ ⧸ (Subgroup.zpowers (scD v D u) ⊔ J)) ∧ (∀ n : ℤ, scD v D u ^ n ∈ J → n = 0) ∧
    (∀ n : ℤ, scG v u ^ n ∈ K' → n = 0) ∧ ((∃ a ∈ J, ∃ b ∈ K', ∃ h : ℕ, scD v D u = scD v D (SymplecticTransfer.unif v) ^ h * a ∧
      scG v u = scG v (SymplecticTransfer.unif v) ^ h * b) → ∀ g g', Match g g' →
      orb (Subgroup.zpowers (scD v D u)) J f g' = κ * orb (Subgroup.zpowers (scG v u)) K' f' g)
  hyp : SplitOrbitalSumsVanish K' f'
  idem : ∃ c : ℂ, c ≠ 0 ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Dˣ →* Module.End ℂ V) (x : V),
    (∀ a ∈ K, ρ a x = x) → ρ (scD v D (SymplecticTransfer.unif v)) x = z • x → complexHeckeOperator K ρ f (complexHeckeOperator K ρ f x) = c • complexHeckeOperator K ρ f x
end
def OrbitalVanishingOfConstantTerm : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (K' : Subgroup (GLv (Fin 2) v))
  (f' : GLv (Fin 2) v → ℂ), IsOpen (K' : Set (GLv (Fin 2) v)) → K' ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → IsComplexHeckeFunction K' f' →
  (∀ [MeasurableSpace (Fv F v)] [BorelSpace (Fv F v)] (ν : MeasureTheory.Measure (Fv F v)), ν.IsAddHaarMeasure →
    ∀ (t : GLv (Fin 2) v) (n : Fv F v → GLv (Fin 2) v), t.val 0 1 = 0 → t.val 1 0 = 0 →
    (∀ x, (n x).val = !![1, x; 0, 1]) →
    ∑ᶠ k : SymplecticTransfer.IntegralGLSubgroup v (Fin 2) ⧸ K'.subgroupOf (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)),
      ∫ x, f' ((k.out : GLv (Fin 2) v)⁻¹ * (t * n x) * k.out) ∂ν = 0) → SplitOrbitalSumsVanish K' f'
def PairSc : Prop := SimpleTraceFormula.ForAllLocalDivisionAlgebras fun F _ _ v n D _ _ _ _ _ => n = 2 → ∀ σ : Rp (GLv (Fin 2) v), AutomorphicRepresentationsGL.SC σ →
  ∃ (K : Subgroup Dˣ) (f : Dˣ → ℂ) (U : Set Dˣ) (K' : Subgroup (GLv (Fin 2) v)) (f' : GLv (Fin 2) v → ℂ) (z e : ℂ),
    Pair K f U K' f' z ∧ SimpleTraceFormula.UniformizerActsBy σ z ∧ e ≠ 0 ∧ (∃ y : σ.Y, (∀ a ∈ K', σ.π a y = y) ∧ complexHeckeOperator K' σ.π f' y ≠ 0) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : GLv (Fin 2) v →* Module.End ℂ V) (x : V),
      (∀ a ∈ K', ρ a x = x) → ρ (scG v (SymplecticTransfer.unif v)) x = z • x → complexHeckeOperator K' ρ f' (complexHeckeOperator K' ρ f' x) = e • complexHeckeOperator K' ρ f' x
def PairSt : Prop := SimpleTraceFormula.ForAllLocalDivisionAlgebras fun F _ _ v n D _ _ _ _ _ => n = 2 → ∃ K : Subgroup Dˣ,
  (∀ a : Dˣ, a ∈ K ↔ ‖Algebra.norm (Fv F v) (a : D)‖ = 1) ∧
  ∀ z, Pair K ((K : Set Dˣ).indicator 1) K (IwahoriGL2 v) (fSt v) z
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open MulAction
noncomputable section
namespace HilbertGaloisRepresentation
section
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {p : Γ} {W : Set Γ} {M : Type}
structure Fd (K : Subgroup Γ) (p : Γ) (W : Set Γ) : Prop where
  cen : ∀ g, p * g = g * p
  ex : ∀ x, ∃! k : ℤ, p ^ k * x ∈ W
  rk : ∀ a ∈ K, ∀ g, g * a ∈ W ↔ g ∈ W
abbrev DomainCosets (K : Subgroup Γ) (W : Set Γ) : Type := {δ : Γ ⧸ K // δ.out ∈ W}
def Inv (K : Subgroup Γ) (p : Γ) (τ : Γ → M) : Prop := (∀ g, ∀ a ∈ K, τ (g * a) = τ g) ∧ ∀ g, τ (p * g) = τ g
theorem out_mkL (g : Γ) : ∃ a ∈ K, ((g : Γ ⧸ K)).out = g * a :=
  let ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul K g; ⟨a, a.2, e⟩
theorem out_inv {τ : Γ → M} (t : ∀ g, ∀ a ∈ K, τ (g * a) = τ g) (g : Γ) : τ ((g : Γ ⧸ K)).out = τ g := by
  obtain ⟨a, ha, e⟩ := out_mkL (K := K) g
  rw [e, t g a ha]
theorem Fd.cz (h : Fd K p W) (m : ℤ) (g : Γ) : p ^ m * g = g * p ^ m :=
  Commute.zpow_left (show Commute p g from h.cen g) m
theorem Inv.zp {τ : Γ → M} (t : Inv K p τ) (m : ℤ) (g : Γ) : τ (p ^ m * g) = τ g := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih => rw [add_comm, zpow_add, zpow_one, mul_assoc, t.2, ih]
  | pred i ih =>
    rw [← ih, ← t.2 (p ^ (-(i : ℤ) - 1) * g), ← mul_assoc, ← zpow_one_add]
    congr 3; ring
def Fd.kk (h : Fd K p W) (x : Γ) : ℤ := (h.ex x).choose
theorem Fd.zpow_domainExponent_mul_mem (h : Fd K p W) (x : Γ) : p ^ h.kk x * x ∈ W := (h.ex x).choose_spec.1
theorem Fd.eq_domainExponent_of_mem (h : Fd K p W) {x : Γ} {m : ℤ} (e : p ^ m * x ∈ W) : m = h.kk x := (h.ex x).choose_spec.2 m e
def Fd.mkW (h : Fd K p W) (x : Γ) : DomainCosets K W := ⟨((p ^ h.kk x * x : Γ) : Γ ⧸ K), by
  obtain ⟨a, ha, e⟩ := out_mkL (K := K) (p ^ h.kk x * x)
  rw [e]; exact (h.rk a ha _).2 (h.zpow_domainExponent_mul_mem x)⟩
theorem Fd.domainCoset_mk_eq (h : Fd K p W) {x a : Γ} {w : DomainCosets K W} {m : ℤ} (ha : a ∈ K) (e : w.1.out = p ^ m * x * a) :
    h.mkW x = w := by
  have hm : p ^ m * x ∈ W := (h.rk a ha _).1 (e ▸ w.2)
  have k := h.eq_domainExponent_of_mem hm
  refine Subtype.ext ?_
  rw [← Quotient.out_eq' w.1]
  show ((p ^ h.kk x * x : Γ) : Γ ⧸ K) = ((w.1.out : Γ) : Γ ⧸ K)
  rw [e, ← k, QuotientGroup.eq, show (p ^ m * x)⁻¹ * (p ^ m * x * a) = a by group]; exact ha
theorem Fd.invariant_apply_domainCoset_out (h : Fd K p W) {τ : Γ → M} (t : Inv K p τ) (x : Γ) : τ (h.mkW x).1.out = τ x :=
  (out_inv t.1 _).trans (t.zp _ _)
def Fd.Te (h : Fd K p W) (g : Γ) : DomainCosets K W ≃ DomainCosets K W :=
  have key : ∀ (g : Γ) (w : DomainCosets K W), h.mkW (g⁻¹ * (h.mkW (g * w.1.out)).1.out) = w := fun g w => by
    obtain ⟨a, ha, e⟩ := out_mkL (K := K) (p ^ h.kk (g * w.1.out) * (g * w.1.out))
    refine h.domainCoset_mk_eq (m := -h.kk (g * w.1.out)) (inv_mem ha) ?_
    rw [show (h.mkW (g * w.1.out)).1.out = _ from e, h.cz (h.kk (g * w.1.out)) (g * w.1.out)]
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc, h.cz, mul_assoc, zpow_neg]; simp
  { toFun := fun w => h.mkW (g * w.1.out)
    invFun := fun w => h.mkW (g⁻¹ * w.1.out)
    left_inv := key g
    right_inv := fun w => by simpa using key g⁻¹ w }
theorem Fd.apply_Te_out_of_inv (h : Fd K p W) {τ : Γ → M} (t : Inv K p τ) (g : Γ) (w : DomainCosets K W) :
    τ (h.Te g w).1.out = τ (g * w.1.out) := h.invariant_apply_domainCoset_out t _
theorem Fd.fold [AddCommMonoid M] (h : Fd K p W) {τ : Γ → M} (t : Inv K p τ) (g : Γ) :
    ∑ᶠ w : DomainCosets K W, τ (g * w.1.out) = ∑ᶠ w : DomainCosets K W, τ w.1.out := by
  exact (finsum_congr fun w => (h.apply_Te_out_of_inv t g w).symm).trans (finsum_comp_equiv (h.Te g) (f := fun w : DomainCosets K W => τ w.1.out))
theorem Fd.fold_fin (h : Fd K p W) {P : Γ → Prop} (t : Inv K p P) (g : Γ) (hf : {w : DomainCosets K W | P w.1.out}.Finite) :
    {w : DomainCosets K W | P (g * w.1.out)}.Finite := by
  refine (hf.preimage (h.Te g).injective.injOn).subset fun w hw => ?_
  show P (h.Te g w).1.out
  rw [h.apply_Te_out_of_inv t]; exact hw
theorem Fd.p_free (h : Fd K p W) {m : ℤ} (hm : p ^ m ∈ K) : m = 0 := by
  have hw := h.zpow_domainExponent_mul_mem 1
  set w := p ^ h.kk 1 * 1
  have e : p ^ m * w ∈ W := by rw [h.cz]; exact (h.rk _ hm _).2 hw
  exact (h.ex w).unique e (by simpa using hw)
section ow
variable {u b : Γ} {n : ℕ}
theorem Fd.act (h : Fd K p W) (hb : b ∈ K) (bc : ∀ g, b * g = g * b) (hu : u = p ^ n * b) (m : ℤ) (x : Γ) :
    ((u ^ m * x : Γ) : Γ ⧸ K) = ((p ^ ((n : ℤ) * m) * x : Γ) : Γ ⧸ K) := by
  have c : Commute (p ^ n) b := ((show Commute p b from h.cen b).pow_left n)
  have e : u ^ m = p ^ ((n : ℤ) * m) * b ^ m := by
    rw [hu, c.mul_zpow, zpow_mul, zpow_natCast]
  have c2 : b ^ m * x = x * b ^ m := Commute.zpow_left (show Commute b x from bc x) m
  rw [eq_comm, QuotientGroup.eq, e, mul_assoc, c2,
    show (p ^ ((n : ℤ) * m) * x)⁻¹ * (p ^ ((n : ℤ) * m) * (x * b ^ m)) = b ^ m by group]
  exact zpow_mem hb m
theorem Fd.stab (h : Fd K p W) (n0 : 0 < n) (hb : b ∈ K) (bc : ∀ g, b * g = g * b) (hu : u = p ^ n * b) (x : Γ ⧸ K) :
    Nat.card (stabilizer (Subgroup.zpowers u) x) = 1 := by
  have : stabilizer (Subgroup.zpowers u) x = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun t ht => by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 t.2
    have e : ((t.1 * x.out : Γ) : Γ ⧸ K) = x.out := by
      have e0 : t • ((x.out : Γ) : Γ ⧸ K) = ((x.out : Γ) : Γ ⧸ K) := by
        rw [show ((x.out : Γ) : Γ ⧸ K) = x from Quotient.out_eq' x]; exact ht
      exact e0
    rw [← hm, h.act hb bc hu, eq_comm, QuotientGroup.eq,
      show x.out⁻¹ * (p ^ ((n : ℤ) * m) * x.out) = p ^ ((n : ℤ) * m) by rw [h.cz]; group] at e
    have := h.p_free e
    have m0 : m = 0 := by
      rcases mul_eq_zero.1 this with a | a
      · exact absurd (by exact_mod_cast a) n0.ne'
      · exact a
    exact Subtype.ext (by rw [← hm, m0, zpow_zero]; rfl)
  rw [this]; exact Nat.card_unique
theorem Fd.orbBij (h : Fd K p W) (n0 : 0 < n) (hb : b ∈ K) (bc : ∀ g, b * g = g * b) (hu : u = p ^ n * b) :
    Function.Bijective (fun iw : Fin n × DomainCosets K W => (Quotient.mk (orbitRel (Subgroup.zpowers u) (Γ ⧸ K))
      ((p ^ (iw.1 : ℕ) * iw.2.1.out : Γ) : Γ ⧸ K))) := by
  have nz : (0 : ℤ) < n := by exact_mod_cast n0
  constructor
  · rintro ⟨i, w⟩ ⟨j, w'⟩ e
    obtain ⟨t, ht⟩ := (orbitRel_apply.1 (Quotient.exact e))
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 t.2
    have e1 : ((u ^ m * (p ^ (j : ℕ) * w'.1.out) : Γ) : Γ ⧸ K) = ((p ^ (i : ℕ) * w.1.out : Γ) : Γ ⧸ K) := by
      rw [hm]; exact ht
    rw [h.act hb bc hu, QuotientGroup.eq] at e1
    set a := (p ^ ((n : ℤ) * m) * (p ^ (j : ℕ) * w'.1.out))⁻¹ * (p ^ (i : ℕ) * w.1.out) with ha'
    have e3 : p ^ (i : ℕ) * w.1.out = p ^ ((n : ℤ) * m) * (p ^ (j : ℕ) * w'.1.out) * a := by rw [ha', mul_inv_cancel_left]
    have e2 : w.1.out = p ^ (-(i : ℤ) + ((n : ℤ) * m + j)) * w'.1.out * a := by
      have : w.1.out = (p ^ (i : ℕ))⁻¹ * (p ^ ((n : ℤ) * m) * (p ^ (j : ℕ) * w'.1.out) * a) := by rw [← e3]; group
      rw [this, zpow_add, zpow_neg, zpow_add, zpow_natCast, zpow_natCast]; simp only [mul_assoc]
    have c0 : -(i : ℤ) + ((n : ℤ) * m + j) = 0 :=
      (h.ex w'.1.out).unique ((h.rk a e1 _).1 (e2 ▸ w.2)) (by simpa using w'.2)
    have hi : (i : ℤ) < n := by exact_mod_cast i.2
    have hj : (j : ℤ) < n := by exact_mod_cast j.2
    have i0 : (0 : ℤ) ≤ i := by positivity
    have j0 : (0 : ℤ) ≤ j := by positivity
    have m0 : m = 0 := by
      rcases lt_trichotomy m 0 with l | l | l
      · nlinarith
      · exact l
      · nlinarith
    have ij : (i : ℕ) = j := by rw [m0] at c0; have : (i : ℤ) = j := by linarith
                                exact_mod_cast this
    rw [c0, zpow_zero, one_mul] at e2
    have e4 : ((w'.1.out : Γ) : Γ ⧸ K) = ((w.1.out : Γ) : Γ ⧸ K) := by
      rw [QuotientGroup.eq, e2]; simpa using e1
    exact Prod.ext (Fin.ext ij) (Subtype.ext ((Quotient.out_eq' _).symm.trans (e4.symm.trans (Quotient.out_eq' _))))
  · intro ω
    induction ω using Quotient.inductionOn with
    | h y =>
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨a, ha, ea⟩ := out_mkL (K := K) (p ^ h.kk x * x)
    have em : -h.kk x % n + n * (-h.kk x / n) = -h.kk x := Int.emod_add_mul_ediv _ _
    have i0 := Int.emod_nonneg (-h.kk x) nz.ne'
    have i1 := Int.emod_lt_of_pos (-h.kk x) nz
    have it : (((-h.kk x % n).toNat : ℕ) : ℤ) = -h.kk x % n := Int.toNat_of_nonneg i0
    refine ⟨⟨⟨(-h.kk x % n).toNat, by omega⟩, h.mkW x⟩, Quotient.sound (orbitRel_apply.2
      ⟨⟨u ^ (-(-h.kk x / n)), zpow_mem (Subgroup.mem_zpowers u) _⟩, ?_⟩)⟩
    show ((u ^ (-(-h.kk x / n)) * x : Γ) : Γ ⧸ K) = _
    rw [h.act hb bc hu, QuotientGroup.eq]
    show _ * (p ^ _ * (((p ^ h.kk x * x : Γ) : Γ ⧸ K)).out) ∈ K
    rw [ea]
    have ex : p ^ (-h.kk x % n).toNat * p ^ h.kk x = p ^ ((n : ℤ) * -(-h.kk x / n)) := by
      rw [← zpow_natCast, it, ← zpow_add]; congr 1; linarith
    rw [show p ^ (-h.kk x % n).toNat * (p ^ h.kk x * x * a) = p ^ (-h.kk x % n).toNat * p ^ h.kk x * x * a by
      simp only [mul_assoc], ex, show ∀ c : Γ, (c * x)⁻¹ * (c * x * a) = a from fun c => by group]
    exact ha
theorem Fd.ow_zpowers_eq_mul_finsum (h : Fd K p W) (n0 : 0 < n) (hb : b ∈ K) (bc : ∀ g, b * g = g * b) (hu : u = p ^ n * b)
    {Φ : Γ → ℂ} (t : Inv K p Φ) (fin : {w : DomainCosets K W | Φ w.1.out ≠ 0}.Finite) :
    weightedOrbitSum₃ (Subgroup.zpowers u) (Γ ⧸ K) (fun x => Φ x.out) = n * ∑ᶠ w : DomainCosets K W, Φ w.1.out := by
  have e1 : weightedOrbitSum₃ (Subgroup.zpowers u) (Γ ⧸ K) (fun x => Φ x.out) = ∑ᶠ iw : Fin n × DomainCosets K W, Φ iw.2.1.out := by
    refine (finsum_eq_of_bijective _ (h.orbBij n0 hb bc hu) fun iw => ?_).symm
    rw [h.stab n0 hb bc hu]
    simp only [Nat.cast_one, div_one]
    obtain ⟨t', ht⟩ := (orbitRel_apply.1 (Quotient.mk_out (s := orbitRel (Subgroup.zpowers u) (Γ ⧸ K))
      ((p ^ (iw.1 : ℕ) * iw.2.1.out : Γ) : Γ ⧸ K)))
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 t'.2
    rw [← ht]
    show _ = Φ ((((t'.1 * (p ^ (iw.1 : ℕ) * iw.2.1.out) : Γ)) : Γ ⧸ K)).out
    rw [← hm, h.act hb bc hu, out_inv t.1, t.zp, ← zpow_natCast, t.zp]
  rw [e1]
  have s1 : Function.support (fun iw : Fin n × DomainCosets K W => Φ iw.2.1.out) ⊆ (↑(Finset.univ ×ˢ fin.toFinset : Finset (Fin n × DomainCosets K W)) : Set (Fin n × DomainCosets K W)) :=
    fun iw hi => by simpa using hi
  have s2 : Function.support (fun w : DomainCosets K W => Φ w.1.out) ⊆ (fin.toFinset : Set _) := fun w hi => by simpa using hi
  rw [finsum_eq_sum_of_support_subset _ s1, finsum_eq_sum_of_support_subset _ s2, Finset.sum_product]
  simp
end ow
section hk
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem hkc_indicator_eq_finsum (ρ : Γ →* Module.End ℂ V) (ψ : Γ → ℂ) :
    complexHeckeOperator K ρ (W.indicator ψ) = ∑ᶠ w : DomainCosets K W, ψ w.1.out • ρ w.1.out := by
  rw [complexHeckeOperator, finsum_subtype_eq_finsum_cond (fun δ : Γ ⧸ K => δ.out ∈ W) (f := fun δ : Γ ⧸ K => ψ δ.out • ρ δ.out)]
  refine finsum_congr fun δ => ?_
  by_cases e : δ.out ∈ W <;> simp [e]
theorem hkc_indicator_apply_eq_finsum (ρ : Γ →* Module.End ℂ V) {ψ : Γ → ℂ} (fin : {w : DomainCosets K W | ψ w.1.out ≠ 0}.Finite) (x : V) :
    complexHeckeOperator K ρ (W.indicator ψ) x = ∑ᶠ w : DomainCosets K W, ψ w.1.out • ρ w.1.out x := by
  rw [hkc_indicator_eq_finsum]
  have := (LinearMap.applyₗ (R := ℂ) (M := V) (M₂ := V) x).toAddMonoidHom.map_finsum
    (f := fun w : DomainCosets K W => ψ w.1.out • ρ w.1.out)
    (fin.subset fun w hw => by
      intro e; exact hw (by simp [e]))
  exact this
theorem Fd.idem (h : Fd K p W) {ψ : Γ → ℂ} (hk : ∀ a ∈ K, ∀ g, ψ (a * g) = ψ g ∧ ψ (g * a) = ψ g) {ζ c : ℂ}
    (z0 : ζ ≠ 0) (hψ : ∀ g, ψ (p * g) = ζ⁻¹ * ψ g) (fin : {w : DomainCosets K W | ψ w.1.out ≠ 0}.Finite)
    (conv : ∀ γ, ∑ᶠ w : DomainCosets K W, ψ w.1.out * ψ (w.1.out⁻¹ * γ) = c * ψ γ)
    (ρ : Γ →* Module.End ℂ V) (x : V) (hx : ∀ a ∈ K, ρ a x = x) (hz : ρ p x = ζ • x) :
    complexHeckeOperator K ρ (W.indicator ψ) (complexHeckeOperator K ρ (W.indicator ψ) x) = c • complexHeckeOperator K ρ (W.indicator ψ) x := by
  have ti : ∀ d : Γ, Inv K p (fun g => ψ (d⁻¹ * g) • ρ g x) := fun d => ⟨fun g a ha => by
      simp only [← mul_assoc, (hk a ha _).2, map_mul, Module.End.mul_apply, hx a ha], fun g => by
      simp only [map_mul, Module.End.mul_apply]
      rw [← mul_assoc, ← h.cen d⁻¹, mul_assoc, hψ, ← Module.End.mul_apply, ← map_mul, h.cen, map_mul,
        Module.End.mul_apply, hz, map_smul, smul_smul, mul_assoc, mul_comm _ ζ, ← mul_assoc, inv_mul_cancel₀ z0, one_mul]⟩
  have pi : Inv K p (fun g => ψ g ≠ 0) := ⟨fun g a ha => by simp only [(hk a ha g).2], fun g => by
    simp only [hψ, ne_eq, mul_eq_zero, inv_eq_zero, z0, false_or]⟩
  have fd : ∀ d : Γ, {w : DomainCosets K W | ψ (d⁻¹ * w.1.out) ≠ 0}.Finite := fun d => h.fold_fin pi d⁻¹ fin
  have sd : ∀ d : Γ, (Function.support fun w : DomainCosets K W => ψ (d⁻¹ * w.1.out) • ρ w.1.out x).Finite := fun d =>
    (fd d).subset fun w hw e => hw (by simp [e])
  have s0 : (Function.support fun w : DomainCosets K W => ψ w.1.out • ρ w.1.out x).Finite :=
    fin.subset fun w hw e => hw (by simp [e])
  have in1 : ∀ w : DomainCosets K W, ρ w.1.out (complexHeckeOperator K ρ (W.indicator ψ) x) =
      ∑ᶠ w' : DomainCosets K W, ψ (w.1.out⁻¹ * w'.1.out) • ρ w'.1.out x := fun w => by
    rw [hkc_indicator_apply_eq_finsum ρ fin x, ← h.fold (ti w.1.out) w.1.out]
    have := (ρ w.1.out).toAddMonoidHom.map_finsum (f := fun w' : DomainCosets K W => ψ w'.1.out • ρ w'.1.out x) s0
    simp only [LinearMap.toAddMonoidHom_coe, map_smul] at this
    rw [this]
    exact finsum_congr fun w' => by simp [map_mul]
  have s1 : Function.support (fun w : DomainCosets K W => ψ w.1.out • ρ w.1.out (complexHeckeOperator K ρ (W.indicator ψ) x)) ⊆
      (fin.toFinset : Set (DomainCosets K W)) := fun w hw => by
    simp only [Set.Finite.coe_toFinset]; intro e; exact hw (by simp [e])
  rw [hkc_indicator_apply_eq_finsum ρ fin (complexHeckeOperator K ρ (W.indicator ψ) x), finsum_eq_sum_of_support_subset _ s1, hkc_indicator_apply_eq_finsum ρ fin x,
    smul_finsum' c s0]
  have e2 : ∀ w ∈ fin.toFinset, ψ w.1.out • ρ w.1.out (∑ᶠ w' : DomainCosets K W, ψ w'.1.out • ρ w'.1.out x) =
      ∑ᶠ w' : DomainCosets K W, ψ w.1.out • ψ (w.1.out⁻¹ * w'.1.out) • ρ w'.1.out x := fun w _ => by
    rw [← hkc_indicator_apply_eq_finsum ρ fin x, in1, smul_finsum' _ (sd _)]
  rw [Finset.sum_congr rfl e2, ← finsum_sum_comm _ _ fun w _ =>
    (sd w.1.out).subset fun w' hw' e => hw' (by simp [e])]
  refine finsum_congr fun w' => ?_
  have s2 : Function.support (fun w : DomainCosets K W => ψ w.1.out * ψ (w.1.out⁻¹ * w'.1.out)) ⊆
      (fin.toFinset : Set (DomainCosets K W)) := fun w hw => by
    simp only [Set.Finite.coe_toFinset]; intro e; exact hw (by simp [e])
  have := conv w'.1.out
  rw [finsum_eq_sum_of_support_subset _ s2] at this
  simp only [smul_smul]
  rw [← Finset.sum_smul, this]
end hk
end
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open MulAction MeasureTheory Matrix
noncomputable section
namespace HilbertGaloisRepresentation
section
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {p : Γ} {W : Set Γ}
theorem sum_ind {M : Type} [AddCommMonoid M] (Θ : Γ → M) :
    ∑ᶠ δ : Γ ⧸ K, W.indicator Θ δ.out = ∑ᶠ w : DomainCosets K W, Θ w.1.out := by
  rw [finsum_subtype_eq_finsum_cond (fun δ : Γ ⧸ K => δ.out ∈ W) (f := fun δ : Γ ⧸ K => Θ δ.out)]
  refine finsum_congr fun δ => ?_
  by_cases e : δ.out ∈ W <;> simp [e]
theorem Fd.orb_eq (h : Fd K p W) {u b : Γ} {n : ℕ} (n0 : 0 < n) (hb : b ∈ K) (bc : ∀ g, b * g = g * b)
    (hu : u = p ^ n * b) {F : Γ → ℂ} (hF : ∀ a ∈ K, ∀ g, F (a * g) = F g ∧ F (g * a) = F g) (γ : Γ)
    (fin : {w : DomainCosets K W | F (w.1.out⁻¹ * γ * w.1.out) ≠ 0}.Finite) :
    orb (Subgroup.zpowers u) K F γ = n * ∑ᶠ w : DomainCosets K W, F (w.1.out⁻¹ * γ * w.1.out) := by
  refine h.ow_zpowers_eq_mul_finsum n0 hb bc hu (Φ := fun x => F (x⁻¹ * γ * x)) ⟨fun g a ha => ?_, fun g => ?_⟩ fin
  · show F ((g * a)⁻¹ * γ * (g * a)) = F (g⁻¹ * γ * g)
    rw [show (g * a)⁻¹ * γ * (g * a) = a⁻¹ * (g⁻¹ * γ * g) * a by group, (hF a ha _).2, (hF _ (inv_mem ha) _).1]
  · show F ((p * g)⁻¹ * γ * (p * g)) = F (g⁻¹ * γ * g)
    rw [h.cen, show (g * p)⁻¹ * γ * (g * p) = p⁻¹ * (g⁻¹ * γ * g) * p by group,
      show p⁻¹ * (g⁻¹ * γ * g) * p = g⁻¹ * γ * g by
        rw [mul_assoc, ← h.cen, inv_mul_cancel_left]]
theorem fin_cpt [TopologicalSpace Γ] [ContinuousMul Γ] (hK : IsOpen (K : Set Γ)) {Q : Set Γ} (hQ : IsCompact Q) :
    {δ : Γ ⧸ K | δ.out ∈ Q}.Finite := by
  obtain ⟨T, -, h2⟩ := SymplecticTransfer.cover_cosets hK hQ
  refine (T.finite_toSet.image fun t => ((t : Γ) : Γ ⧸ K)).subset fun δ hδ => ?_
  obtain ⟨t, ht, e⟩ := h2 _ hδ
  exact ⟨t, ht, (QuotientGroup.eq.2 e).trans (Quotient.out_eq' δ)⟩
theorem int_cosets [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ)
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] (hK : IsOpen (K : Set Γ)) (hc : IsCompact (K : Set Γ))
    {φ : Γ → ℂ} (t : ∀ g, ∀ a ∈ K, φ (g * a) = φ g) (fin : {δ : Γ ⧸ K | φ δ.out ≠ 0}.Finite) :
    ∫ g, φ g ∂μ = μ.real K * ∑ᶠ δ : Γ ⧸ K, φ δ.out := by
  let C : Γ ⧸ K → Set Γ := fun δ => (fun g => δ.out⁻¹ * g) ⁻¹' K
  have mC : ∀ δ, MeasurableSet (C δ) := fun δ => (hK.preimage (continuous_const_mul _)).measurableSet
  have vC : ∀ δ, μ (C δ) = μ K := fun δ => measure_preimage_mul μ _ _
  have fC : ∀ δ, μ (C δ) ≠ ⊤ := fun δ => by rw [vC]; exact hc.measure_lt_top.ne
  have mem : ∀ (δ : Γ ⧸ K) g, g ∈ C δ ↔ (g : Γ ⧸ K) = δ := fun δ g =>
    (QuotientGroup.eq (a := δ.out) (b := g)).symm.trans (by rw [show ((δ.out : Γ) : Γ ⧸ K) = δ from Quotient.out_eq' δ]; exact eq_comm)
  have e : φ = fun g => ∑ δ ∈ fin.toFinset, (C δ).indicator (fun _ => φ δ.out) g := funext fun g => by
    have o := out_inv t g
    by_cases hg : ((g : Γ ⧸ K)) ∈ fin.toFinset
    · rw [Finset.sum_eq_single_of_mem _ hg fun δ _ n => by
        rw [Set.indicator_of_notMem]; exact fun m => n ((mem δ g).1 m).symm]
      rw [Set.indicator_of_mem ((mem _ g).2 rfl), o]
    · have : φ g = 0 := by rw [← o]; simpa using hg
      rw [this, Finset.sum_eq_zero]
      intro δ hδ
      rw [Set.indicator_of_notMem]
      exact fun m => hg (((mem δ g).1 m) ▸ hδ)
  have s : Function.support (fun δ : Γ ⧸ K => φ δ.out) ⊆ (fin.toFinset : Set (Γ ⧸ K)) := fun δ hi => by simpa using hi
  rw [finsum_eq_sum_of_support_subset _ s]
  conv_lhs => rw [e]
  rw [integral_finsetSum _ fun δ _ => (integrable_indicator_iff (mC δ)).2 (integrableOn_const (fC δ)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [integral_indicator_const _ (mC δ), measureReal_def, vC, ← measureReal_def]
  simp
end
section
variable {H : Type} [Group H] {d : ℕ}
theorem schur_scal {r : H →* WeilDeligneTheory.Mat d ℂ} (hr : WeilDeligneTheory.Irred r) {C : WeilDeligneTheory.Mat d ℂ} (hc : ∀ g, r g * C = C * r g) :
    ∃ a : ℂ, C = a • 1 := by
  obtain ⟨d0, hI⟩ := hr
  have : Nonempty (Fin d) := ⟨⟨0, d0⟩⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (Matrix.toLin' C)
  have inv : ∀ g, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' C) a, r g *ᵥ v ∈ Module.End.eigenspace (Matrix.toLin' C) a := fun g v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    simp only [toLin'_apply] at hv ⊢
    rw [mulVec_mulVec, ← hc, ← mulVec_mulVec, hv, mulVec_smul]
  rcases hI _ inv with e | e
  · exact absurd e ha
  · refine ⟨a, Matrix.toLin'.injective (LinearMap.ext fun v => ?_)⟩
    have := Module.End.mem_eigenspace_iff.1 (e ▸ Submodule.mem_top : v ∈ Module.End.eigenspace (Matrix.toLin' C) a)
    rw [this]; simp [Matrix.smul_mulVec]
end
section
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {p : Γ} {W : Set Γ} {d : ℕ}
theorem Fd.schur (h : Fd K p W) [Finite (DomainCosets K W)] {r : Γ →* WeilDeligneTheory.Mat d ℂ} (hr : WeilDeligneTheory.Irred r) (hK : ∀ a ∈ K, r a = 1)
    {ζ : ℂ} (z0 : ζ ≠ 0) (hp : r p = ζ • 1) (γ : Γ) :
    ∑ᶠ w : DomainCosets K W, (r w.1.out⁻¹).trace * (r (w.1.out⁻¹ * γ)⁻¹).trace =
      (Nat.card (DomainCosets K W) / d : ℂ) * (r γ⁻¹).trace := by
  have := Fintype.ofFinite (DomainCosets K W)
  have d0 : (d : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  have hp' : r p⁻¹ = ζ⁻¹ • 1 := by
    have : r p⁻¹ * r p = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [hp, mul_smul_comm, mul_one] at this
    rw [← one_smul ℂ (r p⁻¹), ← inv_mul_cancel₀ z0, mul_smul, this]
  have ti : ∀ M : WeilDeligneTheory.Mat d ℂ, Inv K p (fun g => r g * M * r g⁻¹) := fun M => ⟨fun g a ha => by
      simp only [_root_.mul_inv_rev, map_mul, hK a ha, hK _ (inv_mem ha), mul_one, one_mul], fun g => by
      simp only [_root_.mul_inv_rev, map_mul, hp, hp']
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, inv_mul_cancel₀ z0, mul_inv_cancel₀ z0,
        one_smul]⟩
  let P : WeilDeligneTheory.Mat d ℂ → WeilDeligneTheory.Mat d ℂ := fun M => ∑ w : DomainCosets K W, r w.1.out * M * r w.1.out⁻¹
  have cm : ∀ M g, r g * P M = P M * r g := fun M g => by
    have f := h.fold (ti M) g
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at f
    have e : r g * P M * r g⁻¹ = P M := by
      show r g * P M * r g⁻¹ = ∑ w : DomainCosets K W, r w.1.out * M * r w.1.out⁻¹
      rw [← f]
      simp only [P, Finset.mul_sum, Finset.sum_mul, _root_.mul_inv_rev, map_mul, mul_assoc]
    calc r g * P M = r g * P M * r g⁻¹ * r g := by
          rw [mul_assoc _ (r g⁻¹), ← map_mul, inv_mul_cancel, map_one, mul_one]
      _ = P M * r g := by rw [e]
  have hP : ∀ M, P M = ((Nat.card (DomainCosets K W) / d : ℂ) * M.trace) • 1 := fun M => by
    obtain ⟨a, ha⟩ := schur_scal hr (cm M)
    have t : (P M).trace = Nat.card (DomainCosets K W) * M.trace := by
      simp only [P, trace_sum]
      rw [Finset.sum_congr rfl fun w _ => show (r w.1.out * M * r w.1.out⁻¹).trace = M.trace by
        rw [trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]]
      simp [Nat.card_eq_fintype_card]
    rw [ha, trace_smul, trace_one] at t
    simp only [Fintype.card_fin, smul_eq_mul] at t
    rw [ha]; congr 1
    field_simp; linear_combination t
  let B : WeilDeligneTheory.Mat d ℂ := ∑ w : DomainCosets K W, (r w.1.out⁻¹).trace • r w.1.out
  have hB : B = (Nat.card (DomainCosets K W) / d : ℂ) • 1 := Matrix.ext fun k l => by
    have e : B k l = ∑ i, P (Matrix.single l i 1) k i := by
      simp only [B, P, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace, diag_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.mul_apply, Matrix.single, mul_comm, ite_and]
    rw [e]
    simp only [hP, Matrix.smul_apply, smul_eq_mul]
    simp [Matrix.trace, Matrix.single_apply, Matrix.one_apply, ite_and]
    done
  rw [finsum_eq_sum_of_fintype]
  have : (r γ⁻¹ * B).trace = (Nat.card (DomainCosets K W) / d : ℂ) * (r γ⁻¹).trace := by
    rw [hB]; simp
  rw [← this]
  simp only [B, Finset.mul_sum, trace_sum, mul_smul_comm, trace_smul, smul_eq_mul, _root_.mul_inv_rev, inv_inv, map_mul]
end
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.TwoByTwoMatrixLemmas
variable {K : Type} [Field K] [NumberField K] [IsCMField K]

def P (t n : K) : K[X] := X ^ 2 - C t * X + C n

lemma P_deg (t n : K) : (P t n).natDegree = 2 := by
  rw [P]; compute_degree!

lemma P_monic (t n : K) : (P t n).Monic := by
  rw [P]; monicity!

lemma P_irr {t n : K} (hd : ¬ IsSquare (t ^ 2 - 4 * n)) : Irreducible (P t n) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [P_deg]) fun z hz => hd ?_
  have h : z ^ 2 - t * z + n = 0 := by simpa [P, IsRoot] using hz
  exact ⟨2 * z - t, by linear_combination (-4 : K) * h⟩

section L
variable (t n : K) [Fact (Irreducible (P t n))]

abbrev LL : Type := AdjoinRoot (P t n)
abbrev rt : LL t n := AdjoinRoot.root (P t n)
abbrev of : K →+* LL t n := AdjoinRoot.of (P t n)

instance fdL : FiniteDimensional K (LL t n) := (AdjoinRoot.powerBasis (P_monic t n).ne_zero).finite
instance nfL : NumberField (LL t n) := NumberField.of_module_finite K (LL t n)

lemma root_quadratic_eq_zero : rt t n ^ 2 - of t n t * rt t n + of t n n = 0 := by
  calc _ = AdjoinRoot.mk (P t n) (X ^ 2 - C t * X + C n) := by
        simp only [map_add, map_sub, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    _ = 0 := AdjoinRoot.mk_self

lemma coef_ex (y : LL t n) : ∃ a b : K, y = of t n a + of t n b * rt t n := by
  induction y using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a => exact ⟨a, 0, by rw [map_zero, zero_mul, add_zero, AdjoinRoot.mk_C]⟩
    | add p q hp hq =>
      obtain ⟨a, b, h⟩ := hp
      obtain ⟨c, e, h'⟩ := hq
      exact ⟨a + c, b + e, by rw [map_add, h, h', map_add, map_add]; ring⟩
    | monomial m a h =>
      obtain ⟨u, v, h⟩ := h
      refine ⟨-(v * n), u + v * t, ?_⟩
      have e : AdjoinRoot.mk (P t n) (C a * X ^ (m + 1)) =
          AdjoinRoot.mk (P t n) (C a * X ^ m) * rt t n := by
        rw [pow_succ, ← mul_assoc, map_mul, AdjoinRoot.mk_X]
      rw [e, h]
      simp only [map_add, map_mul, map_neg]
      linear_combination (of t n v) * root_quadratic_eq_zero t n

lemma coef_zero (hd : ¬ IsSquare (t ^ 2 - 4 * n)) {a b : K} (h : of t n a + of t n b * rt t n = 0) :
    a = 0 ∧ b = 0 := by
  have hi : Function.Injective (of t n) := (of t n).injective
  have hb : b = 0 := by
    by_contra hb
    have e : rt t n = of t n (-a / b) := by
      have : of t n b ≠ 0 := fun h' => hb (hi (by rwa [map_zero]))
      rw [map_div₀, map_neg]
      field_simp
      linear_combination h
    have h2 := root_quadratic_eq_zero t n
    rw [e] at h2
    have h3 : (-a / b) ^ 2 - t * (-a / b) + n = 0 :=
      hi (by rw [map_zero, ← h2]; simp only [map_add, map_sub, map_mul, map_pow])
    exact hd ⟨2 * (-a / b) - t, by linear_combination (-4 : K) * h3⟩
  subst hb
  exact ⟨hi (by simpa using h), rfl⟩

variable {t n}
def tau (st : star t = t) (sn : star n = n) : LL t n →+* LL t n :=
  AdjoinRoot.lift ((of t n).comp (starRingEnd K)) (of t n t - rt t n) (by
    have h := root_quadratic_eq_zero t n
    simp only [P, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, RingHom.comp_apply,
      starRingEnd_apply, st, sn]
    linear_combination h)

lemma tau_of (st : star t = t) (sn : star n = n) (a : K) : tau st sn (of t n a) = of t n (star a) := by
  rw [tau, AdjoinRoot.lift_of]; rfl
lemma involution_root_eq_trace_sub (st : star t = t) (sn : star n = n) : tau st sn (rt t n) = of t n t - rt t n := by
  rw [tau, AdjoinRoot.lift_root]
lemma tau_tau (st : star t = t) (sn : star n = n) (y : LL t n) : tau st sn (tau st sn y) = y := by
  obtain ⟨a, b, rfl⟩ := coef_ex t n y
  simp only [map_add, map_mul, tau_of, involution_root_eq_trace_sub, map_sub, star_star, st]
  ring

def stL (st : star t = t) (sn : star n = n) : StarRing (LL t n) where
  star := tau st sn
  star_involutive := tau_tau st sn
  star_mul x y := (map_mul _ x y).trans (mul_comm _ _)
  star_add := map_add _

lemma smL (st : star t = t) (sn : star n = n) : @StarModule K (LL t n) _ (stL st sn).toStar _ := by
  let _ := stL st sn
  exact ⟨fun a x => by
    change tau st sn (a • x) = star a • tau st sn x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, AdjoinRoot.algebraMap_eq, tau_of]⟩

lemma tau_mul (st : star t = t) (sn : star n = n) (a b : K) :
    tau st sn (of t n a + of t n b * rt t n) * (of t n a + of t n b * rt t n) =
      of t n (star a * a + t * (star b * a) + n * (star b * b)) +
      of t n (star a * b - star b * a) * rt t n := by
  simp only [map_add, map_mul, tau_of, involution_root_eq_trace_sub, map_sub]
  linear_combination (-of t n (star b) * of t n b) * root_quadratic_eq_zero t n
end L
end HilbertGaloisRepresentation.TwoByTwoMatrixLemmas
end
end
section
open scoped NumberField ComplexOrder Topology WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.TwoByTwoMatrixLemmas
variable {K : Type} [Field K] [NumberField K] [IsCMField K]

def fm {w : Pl K} (cw : Ew K w →+* Ew K w) (t n : K) (p : Ew K w × Ew K w) : Ew K w :=
  cw p.1 * p.1 + algebraMap K _ t * (cw p.2 * p.1) + algebraMap K _ n * (cw p.2 * p.2)
def fc {w : Pl K} (cw : Ew K w →+* Ew K w) (p : Ew K w × Ew K w) : Ew K w := cw p.1 * p.2 - cw p.2 * p.1

lemma continuous_of_valuation_eq {w : Pl K} (cw : Ew K w →+* Ew K w) (hc : ∀ x, Valued.v (cw x) = Valued.v x) :
    Continuous cw := by
  refine continuous_of_continuousAt_zero cw ?_
  rw [ContinuousAt, map_zero]
  refine ((Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)).2
    fun γ _ => ⟨γ, trivial, fun x hx => ?_⟩
  simp only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding, hc] at hx ⊢
  exact hx

lemma approx {w : Pl K} (cw : Ew K w →+* Ew K w) (hc : ∀ x, Valued.v (cw x) = Valued.v x)
    (hs : ∀ a : K, cw (algebraMap K _ a) = algebraMap K _ (star a)) (t n : K) (p : Ew K w × Ew K w)
    (hz : fm cw t n p ≠ 0) (hcr : fc cw p = 0) {γ : ℤᵐ⁰} (hγ : γ ≠ 0) :
    ∃ a b : K, w.valuation K (star a * a + t * (star b * a) + n * (star b * b)) = Valued.v (fm cw t n p) ∧
      w.valuation K (star a * b - star b * a) < γ := by
  have hcc := continuous_of_valuation_eq cw hc
  have hcv := Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective K)
  have c1 : Continuous (fm cw t n) := by unfold fm; fun_prop
  have c2 : Continuous (fc cw) := by unfold fc; fun_prop
  set U := {q | Valued.v (fm cw t n q - fm cw t n p) < Valued.v (fm cw t n p)} ∩ {q | Valued.v (fc cw q) < γ}
  have hU : IsOpen U := (WithZeroTopology.isOpen_Iio.preimage (hcv.comp (c1.sub continuous_const))).inter
    (WithZeroTopology.isOpen_Iio.preimage (hcv.comp c2))
  have hp : p ∈ U := ⟨by simpa [zero_lt_iff] using hz, by simpa [hcr, zero_lt_iff] using hγ⟩
  obtain ⟨⟨a, b⟩, ⟨h1, h2⟩⟩ := ((w.denseRange_algebraMap K).prodMap (w.denseRange_algebraMap K)).exists_mem_open
    hU ⟨p, hp⟩
  have e1 : fm cw t n (algebraMap K _ a, algebraMap K _ b) =
      algebraMap K _ (star a * a + t * (star b * a) + n * (star b * b)) := by
    simp only [fm, hs, map_add, map_mul]
  have e2 : fc cw (algebraMap K _ a, algebraMap K _ b) = algebraMap K _ (star a * b - star b * a) := by
    simp only [fc, hs, map_sub, map_mul]
  refine ⟨a, b, ?_, ?_⟩
  · rw [← v_alg, ← e1]
    simpa using Valuation.map_eq_of_sub_lt _ h1
  · rw [← v_alg, ← e2]; exact h2

lemma small {g X : ℤᵐ⁰} (hg : g ≠ 0) : ∃ γ : ℤᵐ⁰, γ ≠ 0 ∧ γ ≤ 1 ∧ ∀ x, x < γ → x * X < g := by
  by_cases hX : X = 0
  · exact ⟨1, one_ne_zero, le_rfl, fun x _ => by rw [hX, mul_zero]; exact zero_lt_iff.2 hg⟩
  refine ⟨min 1 (g / X), ?_, min_le_left _ _, fun x hx => ?_⟩
  · rcases min_choice (1 : ℤᵐ⁰) (g / X) with h | h <;> rw [h]
    exacts [one_ne_zero, div_ne_zero hg hX]
  · calc x * X < g / X * X := mul_lt_mul_of_pos_right (hx.trans_le (min_le_right _ _)) (zero_lt_iff.2 hX)
      _ = g := div_mul_cancel₀ g hX

theorem hasse2 (unr : UnitaryLift.Unr K) {t n : K} (st : star t = t) (sn : star n = n) (hd : ¬ IsSquare (t ^ 2 - 4 * n))
    {a : K} (ha : star a = a) (h0 : a ≠ 0) (hpos : ∀ φ : K →+* ℂ, 0 < φ a)
    (hloc : ∀ w : Pl K, conjPlace K w = w → ∃ (cw : Ew K w →+* Ew K w) (p : Ew K w × Ew K w),
      (∀ x, Valued.v (cw x) = Valued.v x) ∧ (∀ b : K, cw (algebraMap K _ b) = algebraMap K _ (star b)) ∧
      Valued.v (fm cw t n p) = w.valuation K a ∧ fc cw p = 0) :
    ∃ α β : K, star α * β = star β * α ∧ star α * α + t * (star β * α) + n * (star β * β) = a := by
  have : Fact (Irreducible (P t n)) := ⟨P_irr hd⟩
  let _ := stL st sn
  have := smL st sn
  have hval : ∀ (w : Pl K) (V : Valuation (LL t n) ℤᵐ⁰) (e : ℕ), e ≠ 0 → conjPlace K w = w →
      (∀ x, V (algebraMap K (LL t n) x) = w.valuation K x ^ e) → ∃ β : LL t n, V (of t n a) = V (β * star β) := by
    intro w V e he hw hV'
    have hV : ∀ x, V (of t n x) = w.valuation K x ^ e := hV'
    obtain ⟨cw, p, hc, hs, hv, hcr⟩ := hloc w hw
    have ga : w.valuation K a ≠ 0 := by simpa using h0
    have hz : fm cw t n p ≠ 0 := fun h => ga (by rw [← hv, h, map_zero])
    obtain ⟨γ, g0, g1, hγ⟩ := small (X := V (rt t n)) (pow_ne_zero e ga)
    obtain ⟨a₀, b₀, h1, h2⟩ := approx cw hc hs t n p hz hcr g0
    refine ⟨of t n a₀ + of t n b₀ * rt t n, ?_⟩
    rw [mul_comm]
    change _ = V (tau st sn _ * _)
    rw [tau_mul, Valuation.map_add_eq_of_lt_left, hV, hV, h1, hv]
    rw [map_mul, hV, hV, h1, hv]
    refine lt_of_le_of_lt ?_ (hγ _ h2)
    exact mul_le_mul_left (pow_le_of_le_one zero_le (h2.le.trans g1) he) _
  obtain ⟨y, hy⟩ := UnitaryBaseChange.LandherrOddDegree.hasseU (E := K) (M := LL t n) unr (a := of t n a)
    (by change tau st sn _ = _; rw [tau_of, ha]) (by simpa using h0)
    (fun φ => by simpa using hpos (φ.comp (of t n))) hval
  · obtain ⟨α, β, rfl⟩ := coef_ex t n y
    change of t n a = tau st sn _ * _ at hy
    rw [tau_mul] at hy
    have h := coef_zero t n hd (a := star α * α + t * (star β * α) + n * (star β * β) - a)
      (b := star α * β - star β * α) (by rw [map_sub]; linear_combination -hy)
    exact ⟨α, β, by linear_combination h.2, by linear_combination h.1⟩
end HilbertGaloisRepresentation.TwoByTwoMatrixLemmas
end
end
