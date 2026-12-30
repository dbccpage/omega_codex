import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.HomSums
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ConstantField

noncomputable section

open Classical

namespace PadicSections.G.ClassesOverSubfield

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians PadicSections.G.ClassMapAdditivity

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def OvL (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) (x : ThetaQuotientGroup T) : Prop := ∃ X : T.M, cl T X = x ∧ T.fl X ≤ L

def GenericEigenpoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ l : ℕ, l.Prime → l ≠ p → ∀ S : AddSubgroup (ThetaQuotientGroup T), IsZeroSetOfSections k T (S : Set (ThetaQuotientGroup T)) →
    ∃ y : T.M, cl T y ∈ S ∧
      (∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ σ₀ : Ω ≃ₐ[K] Ω, Fix (k0 K k Ω) σ₀ ∧ σ₀ • y - l ^ N₀ • y ∈ T.Λ) ∧
      ∃ N : ℕ, N ≠ 0 ∧ ∀ t : T.M, cl T t ∈ S → T.IsFixedOverSubfield (k0 K k Ω) t →
        ∃ σ : Ω ≃ₐ[K] Ω, Fix (k0 K k Ω) σ ∧ σ • y - (y + N • t) ∈ T.Λ

def IntegralFormIsotropicPoints : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ F : IntermediateField K Ω, F.FG → ∃ B : ThetaQuotientGroup T → ThetaQuotientGroup T → ℤ,
    (∀ x x' w, OvL T (k0 K k Ω ⊔ F) x → OvL T (k0 K k Ω ⊔ F) x' → OvL T (k0 K k Ω ⊔ F) w →
      B (x + x') w = B x w + B x' w ∧ B w (x + x') = B w x + B w x') ∧
    ∀ x, OvL T (k0 K k Ω ⊔ F) x → B x x = 0 → OvL T (k0 K k Ω) x

def AdicApproximationDivisible : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
    (Ψ : Matrix n n ℤ_[l]), l ≠ p → IsCompatibleRootsOfUnity₄ l ζ → IsTorsionBasisWithWeilPairing l T ζ ι₀ Ψ →
  ∀ S : AddSubgroup (ThetaQuotientGroup T), IsZeroSetOfSections k T (S : Set (ThetaQuotientGroup T)) →
  ∀ (q : ℕ) (a : Fin q → ThetaQuotientGroup T →+ ThetaQuotientGroup T) (c : Fin q → ℤ_[l]), (∀ i, a i ∈ Hom k T T) →
    (∀ v, ι₀ v ∈ S → ∑ i, a i (ι₀ ((c i : ℚ_[l]) • v)) = 0) →
  ∀ (y : T.M) (N₀ : ℕ) (σ₀ : Ω ≃ₐ[K] Ω), cl T y ∈ S → 1 ≤ N₀ → Fix (k0 K k Ω) σ₀ →
    σ₀ • y - l ^ N₀ • y ∈ T.Λ →
    ∃ e : ℕ, (∀ i, OvL T (k0 K k Ω ⊔ T.fl y) (p ^ e • a i (cl T y))) ∧
      ∀ m : ℕ, ∃ w, OvL T (k0 K k Ω ⊔ T.fl y) w ∧
        p ^ e • ∑ i, PadicInt.appr (c i) m • a i (cl T y) = l ^ m • w

def GramMatrixSingular : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (q : ℕ) (G : Matrix (Fin q) (Fin q) ℤ) (c : Fin q → ℤ_[l]), c ≠ 0 →
    (∀ m : ℕ, ∀ j, (l : ℤ) ^ m ∣ ∑ i, G j i * (PadicInt.appr (c i) m : ℤ)) →
    ∃ u : Fin q → ℤ, u ≠ 0 ∧ G.mulVec u = 0

section G

variable {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]

theorem fieldOfDefinition_zero {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) : T.fl 0 = ⊥ := hT.o5c 0 T.Λ.zero_mem

theorem fieldOfDefinition_neg_le {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (X : T.M) : T.fl (-X) ≤ T.fl X := by
  have := hT.o5d 0 X
  rw [zero_sub, fieldOfDefinition_zero hT, bot_sup_eq] at this
  exact this

theorem fieldOfDefinition_add_le {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (X Y : T.M) : T.fl (X + Y) ≤ T.fl X ⊔ T.fl Y := by
  have := hT.o5d X (-Y)
  rw [sub_neg_eq_add] at this
  exact this.trans (sup_le_sup_left (fieldOfDefinition_neg_le hT Y) _)

def classesOverSubgroup {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω) : AddSubgroup (ThetaQuotientGroup T) where
  carrier := {x | OvL T L x}
  zero_mem' := ⟨0, rfl, by rw [fieldOfDefinition_zero hT]; exact bot_le⟩
  add_mem' := by
    rintro _ _ ⟨X, rfl, hX⟩ ⟨Y, rfl, hY⟩
    exact ⟨X + Y, rfl, (fieldOfDefinition_add_le hT X Y).trans (sup_le hX hY)⟩
  neg_mem' := by
    rintro _ ⟨X, rfl, hX⟩
    exact ⟨-X, rfl, (fieldOfDefinition_neg_le hT X).trans hX⟩

theorem b_zsmul_left {T : ThetaVarietyData K Ω} (P : AddSubgroup (ThetaQuotientGroup T)) (B : ThetaQuotientGroup T → ThetaQuotientGroup T → ℤ)
    (hB : ∀ x x' w, x ∈ P → x' ∈ P → w ∈ P → B (x + x') w = B x w + B x' w ∧ B w (x + x') = B w x + B w x')
    {x w : ThetaQuotientGroup T} (hx : x ∈ P) (hw : w ∈ P) (m : ℤ) : B (m • x) w = m * B x w ∧ B w (m • x) = m * B w x := by
  have h0 : B 0 w = 0 ∧ B w 0 = 0 := by
    have := hB 0 0 w P.zero_mem P.zero_mem hw
    simp only [add_zero] at this
    constructor <;> omega
  induction m using Int.induction_on with
  | zero => simp only [zero_smul, zero_mul]; exact h0
  | succ i ih =>
    have := hB ((i : ℤ) • x) x w (P.zsmul_mem hx _) hx hw
    rw [add_smul, one_smul, this.1, this.2, ih.1, ih.2]; constructor <;> ring
  | pred i ih =>
    have := hB ((-(i : ℤ) - 1) • x) x w (P.zsmul_mem hx _) hx hw
    rw [show (-(i : ℤ) - 1) • x + x = (-(i : ℤ)) • x by rw [sub_smul, one_smul, sub_add_cancel]] at this
    rw [ih.1, ih.2] at this
    constructor <;> linarith [this.1, this.2]

theorem b_sum {T : ThetaVarietyData K Ω} (P : AddSubgroup (ThetaQuotientGroup T)) (B : ThetaQuotientGroup T → ThetaQuotientGroup T → ℤ)
    (hB : ∀ x x' w, x ∈ P → x' ∈ P → w ∈ P → B (x + x') w = B x w + B x' w ∧ B w (x + x') = B w x + B w x')
    {q : ℕ} (u : Fin q → ℤ) (z : Fin q → ThetaQuotientGroup T) (hz : ∀ i, z i ∈ P) {w : ThetaQuotientGroup T} (hw : w ∈ P) :
    B (∑ i, u i • z i) w = ∑ i, u i * B (z i) w ∧ B w (∑ i, u i • z i) = ∑ i, u i * B w (z i) := by
  induction q with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty]; have := hB 0 0 w P.zero_mem P.zero_mem hw; simp only [add_zero] at this; constructor <;> omega
  | succ q ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : (∑ i : Fin q, u i.succ • z i.succ) ∈ P :=
      P.sum_mem (fun i _ => P.zsmul_mem (hz _) _)
    have e := hB (u 0 • z 0) (∑ i : Fin q, u i.succ • z i.succ) w (P.zsmul_mem (hz 0) _) hrest hw
    have ih' := ih (fun i => u i.succ) (fun i => z i.succ) (fun i => hz _)
    have e0 := b_zsmul_left P B hB (hz 0) hw (u 0)
    rw [e.1, e.2, e0.1, e0.2, ih'.1, ih'.2]
    exact ⟨rfl, rfl⟩

end G

theorem anH_skel (h1 : GenericEigenpoint) (h2 : IntegralFormIsotropicPoints) (h3 : AdicApproximationDivisible) (h4 : GramMatrixSingular) (hDv : ThetaVarieties.Dv) : PadicSections.G.AnnihilatorStatement.AnH := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l _ ζ n _ ι₀ Ψ hl hZt hTl r E z hGc S hSc q a c ha hli hc hkill
  have hl' : l.Prime := Fact.out
  obtain ⟨y, hyS, ⟨N₀, hN₀, σ₀, hσ₀, hσ₀y⟩, N, hN, htr⟩ := h1 p K k Ω hp hU h T hT l hl' hl S hSc
  obtain ⟨e, hze, hw⟩ := h3 p K k Ω hp hU h T hT l ζ n ι₀ Ψ hl hZt hTl S hSc q a c ha hkill y N₀ σ₀ hyS hN₀ hσ₀ hσ₀y
  obtain ⟨B, hBadd, hBiso⟩ := h2 p K k Ω hp hU h T hT (T.fl y) (hT.o5a y)
  set P := classesOverSubgroup hT (k0 K k Ω ⊔ T.fl y) with hPdef
  have hB : ∀ x x' w, x ∈ P → x' ∈ P → w ∈ P → B (x + x') w = B x w + B x' w ∧ B w (x + x') = B w x + B w x' :=
    fun x x' w hx hx' hw => hBadd x x' w hx hx' hw
  set zz : Fin q → ThetaQuotientGroup T := fun i => p ^ e • a i (cl T y) with hzz
  have hz : ∀ i, zz i ∈ P := fun i => hze i
  set G : Matrix (Fin q) (Fin q) ℤ := fun j i => B (zz j) (zz i) with hG
  have hdiv : ∀ m : ℕ, ∀ j, (l : ℤ) ^ m ∣ ∑ i, G j i * (PadicInt.appr (c i) m : ℤ) := by
    intro m j
    obtain ⟨w, hwP, hweq⟩ := hw m
    have e1 := (b_sum P B hB (fun i => (PadicInt.appr (c i) m : ℤ)) zz hz (hz j)).2
    have e2 : (∑ i, (PadicInt.appr (c i) m : ℤ) • zz i) = ((l ^ m : ℕ) : ℤ) • w := by
      rw [natCast_zsmul, ← hweq, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [natCast_zsmul, hzz]; dsimp only; rw [smul_comm]
    rw [e2, (b_zsmul_left P B hB hwP (hz j) _).2] at e1
    have e3 : ∑ i, G j i * (PadicInt.appr (c i) m : ℤ) = ∑ i, (PadicInt.appr (c i) m : ℤ) * B (zz j) (zz i) :=
      Finset.sum_congr rfl (fun i _ => by rw [hG, mul_comm])
    rw [e3, ← e1]
    apply Dvd.dvd.mul_right
    push_cast
    exact dvd_rfl
  obtain ⟨u, hu, hGu⟩ := h4 l q G c hc hdiv
  set wv := ∑ i, u i • zz i with hwv
  have hwvP : wv ∈ P := P.sum_mem (fun i _ => P.zsmul_mem (hz i) _)
  have hBw : B wv wv = 0 := by
    rw [(b_sum P B hB u zz hz hwvP).1]
    apply Finset.sum_eq_zero
    intro j _
    rw [(b_sum P B hB u zz hz (hz j)).2]
    have := congrFun hGu j
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    rw [show ∑ i, u i * B (zz j) (zz i) = ∑ i, G j i * u i from
      Finset.sum_congr rfl (fun i _ => by rw [hG, mul_comm]), this, mul_zero]
  obtain ⟨W, hW, hWk⟩ := hBiso wv hwvP hBw
  refine ⟨u, hu, p ^ e * N, Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hN, ?_⟩
  intro x hx hxT
  have hcl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := by
    obtain ⟨hc1, hc2⟩ := PadicSections.G.BaseAlgebraicClosureImage.k0_cl (K := K) (k := k) (Ω := Ω) hU.2.1.isAlgebraic hU.2.1.isAlgClosed
    exact ⟨hc1, by rw [show k0 K k Ω = (IsScalarTower.toAlgHom K k Ω).fieldRange from rfl, hc2]; exact Cardinal.aleph0_pos⟩
  obtain ⟨j, hj⟩ := (hTl.2.1 x).1 hxT
  have hox : cl T (Quotient.out x) = x := Quotient.out_eq x
  have hcln : ∀ (m : ℕ) (X : T.M), cl T (m • X) = m • cl T X := fun m X => map_nsmul (QuotientAddGroup.mk' T.Λ) m X
  have ht0 : Quotient.out x ∈ T.TorsionPreimageSubgroup (l ^ j) := by
    show (l ^ j) • Quotient.out x ∈ T.Λ
    have : cl T ((l ^ j) • Quotient.out x) = 0 := by
      rw [hcln, hox, hj]
    exact (QuotientAddGroup.eq_zero_iff _).mp this
  have hpl : ¬ p ∣ l ^ j := by
    intro hd
    exact hl ((Nat.prime_dvd_prime_iff_eq hp hl').mp (hp.dvd_of_dvd_pow hd)).symm
  have hfl := (hDv p K k Ω hp hU h T hT (l ^ j) hpl).2.2 _ ht0
  obtain ⟨lam, hlam, hfx⟩ := hT.o6b _ hcl _ hfl
  set t := Quotient.out x + lam with htdef
  have hct : cl T t = x := by
    have hl0 : cl T lam = 0 := (QuotientAddGroup.eq_zero_iff lam).mpr hlam
    rw [htdef, show cl T (Quotient.out x + lam) = cl T (Quotient.out x) + cl T lam from rfl, hox, hl0, add_zero]
  obtain ⟨σ, hσ, hσy⟩ := htr t (by rw [hct]; exact hx) hfx
  have hσcl : cl T (σ • y) = cl T y + N • x := by
    rw [← hct]
    have e5 : cl T (σ • y) = cl T (y + N • t) := QuotientAddGroup.eq_iff_sub_mem.mpr hσy
    rw [e5, show cl T (y + N • t) = cl T y + cl T (N • t) from rfl, hcln]
  set A := ∑ i, u i • a i with hAdef
  have hA : A ∈ Hom k T T := hom_sum hT u a ha
  have hY : A (cl T y) = cl T (Quotient.out (A (cl T y))) := (Quotient.out_eq _).symm
  have hAσ := (hA y _ hY).1 σ hσ
  have hwvA : wv = p ^ e • A (cl T y) := by
    rw [hwv, hAdef, AddMonoidHom.finsetSum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hzz, AddMonoidHom.smul_apply]; dsimp only; rw [smul_comm]
  have hσW : cl T (σ • W) = cl T W := by
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (hT.o5e W σ (fun b hb => hσ b (hWk hb)))
  have hsm : ∀ (m : ℕ) (X : T.M), σ • (m • X) = m • (σ • X) := fun m X =>
    map_nsmul (DistribMulAction.toAddMonoidHom T.M σ) m X
  have hpY : cl T (p ^ e • Quotient.out (A (cl T y))) = cl T W := by
    rw [hW, hwvA, hcln, ← hY]
  have key : p ^ e • A (cl T (σ • y)) = p ^ e • A (cl T y) := by
    rw [hAσ, ← hcln, ← hsm, cl_smul hT σ hpY, hσW, hW, hwvA]
  rw [hσcl, map_add, smul_add, map_nsmul] at key
  have hfin : p ^ e • N • A x = 0 := by
    have := key
    exact add_left_cancel (this.trans (add_zero _).symm)
  show A ((p ^ e * N) • x) = 0
  rw [map_nsmul, mul_smul]
  exact hfin

end PadicSections.G.ClassesOverSubfield
