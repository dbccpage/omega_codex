import Gln.Functoriality.SmallRank.LFunctions.SatoTate.FusionRules
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.CasimirPositivity
import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.HeckeEigenvalueBound
section
open NumberField IsDedekindDomain Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinSatoTate
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
section
variable {k : Fld} [NumberField k]
def sa (A : UC k) (v : AutomorphicTensorProduct.Pl k) : Multiset ℂ := AutomorphicTensorProduct.sat (A.1.2.loc v)
def saI (S : Multiset (UC k)) (v : AutomorphicTensorProduct.Pl k) : Multiset ℂ := S.bind (sa · v)
def wtP (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Multiset ℝ := φ.bind fun a => a.1.elim (fun c => {c.2}) fun c => {c.2, c.2}
def pr (S T : Multiset (UC k)) : ℕ := (S.map fun A => T.count A).sum
def PlaceNorm₂ (v : AutomorphicTensorProduct.Pl k) : ℕ := Ideal.absNorm v.asIdeal
end
def RankTwoTensorTransfer : Prop := ∀ (F : Fld) [NumberField F] [IsTotallyReal F] (A π : UC F), π.1.1 = 2 → ∃ S : Multiset (UC F),
  (∀ᶠ v in cofinite, saI S v = AutomorphicTensorProduct.tens (sa A v) (sa π v)) ∧
  ∀ w, (S.bind fun B => B.1.2.parR w) = SymmetricPowerDeduction.Loc.tenP (l := locR) (A.1.2.parR w) (π.1.2.parR w)
def WtE : Prop := (∀ (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (e e' : Bool) (τ : ℝ),
    wtP (SymmetricPowerDeduction.Loc.tenP (l := locR) φ {(.inl (e, τ), 0), (.inl (e', -τ), 0)}) = (wtP φ).map (· + τ) + (wtP φ).map (· - τ)) ∧
  ∀ (k : Fld) [NumberField k], (∀ (A : UC k) w, (wtP (A.1.2.parR w)).card = A.1.1) ∧
    (∀ w, wtP ((UC.one k).1.2.parR w) = {0}) ∧ (∀ᶠ v in cofinite, sa (UC.one k) v = {1}) ∧
    ∀ A : UC k, ∀ᶠ v in cofinite, (sa A v).card = A.1.1 ∧ ∀ a ∈ sa A v, a ≠ 0
def PoleOrd : Prop := ∀ (k : Fld) [NumberField k] (A B : UC k), ∀ᶠ S : Finset (AutomorphicTensorProduct.Pl k) in atTop, ∃ (L : ℂ → ℂ) (c : ℂ),
  (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} =>
    ((AutomorphicTensorProduct.tens (sa A v) ((sa B v).map (·⁻¹))).map fun a => 1 - a * (PlaceNorm₂ v.1 : ℂ) ^ (-s)).prod⁻¹) (L s)) ∧ c ≠ 0 ∧
  Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ (if A = B then 1 else 0) * L s) (𝓝[>] 1) (𝓝 c)
def Pair : Prop := ∀ (k : Fld) [NumberField k] (S T S' T' : Multiset (UC k)),
  (∀ᶠ v in cofinite, AutomorphicTensorProduct.tens (saI S v) ((saI T v).map (·⁻¹)) = AutomorphicTensorProduct.tens (saI S' v) ((saI T' v).map (·⁻¹))) →
  pr S T = pr S' T'
def PlQ : Prop := ∃ e : AutomorphicTensorProduct.Pl MaassForm.RatAsTotallyRealField.K ≃ Nat.Primes, ∀ v, PlaceNorm₂ v = e v ∧ SymplecticTransfer.qv v = (e v : ℕ) ∧
  ‖((e v : ℕ) : AdelicSymplecticBasics.Fv MaassForm.RatAsTotallyRealField.K v)‖ = ((e v : ℕ) : ℝ)⁻¹
def Std : Prop := ∀ (A : UC MaassForm.RatAsTotallyRealField.K) (c : ℕ → Multiset ℂ), 2 ≤ A.1.1 → (∀ᶠ v in cofinite, sa A v = c (PlaceNorm₂ v)) →
  ∃ B : Finset ℕ, EntireNonvanishingEulerProduct fun p => if p ∈ B then 0 else c p
def Dir : Prop := ∀ B : UC MaassForm.RatAsTotallyRealField.K, B.1.1 = 1 → (∀ᶠ v in cofinite, ∀ a ∈ sa B v, a ^ 2 = 1) →
  ∃ (M : ℕ) (ψ : DirichletCharacter ℂ M), M ≠ 0 ∧ ∀ᶠ v in cofinite, sa B v = {ψ (PlaceNorm₂ v)}
def MBi : Prop := ∀ (S0 : Finset (AutomorphicTensorProduct.Pl MaassForm.RatAsTotallyRealField.K)) (ρ : SymplecticTransfer.CuspFin MaassForm.RatAsTotallyRealField.K S0 (Fin 2)) (φ) (lam : ℂ), MaassForm.IsBoundedCuspFormGL2 φ → MaassForm.IsWeightZeroEigenfunction lam φ →
  (∃ ψ ∈ ρ.ρ, ∫ g in ρ.m.D, φ g * starRingEnd ℂ (ψ g) ∂ρ.m.μ ≠ 0) → ∀ w, ∃ (e e' : Bool) (τ : ℝ),
    (AutomorphicRepresentationsGL.CM.C0 AutomorphicRepresentationsGL.CM.o2 AutomorphicRepresentationsGL.heckeAbs ρ).parR w = {(.inl (e, τ), 0), (.inl (e', -τ), 0)} ∧ lam = 1 / 4 + τ ^ 2
def MBf : Prop := ∀ (N : ℕ) (lam : ℂ) (f : UpperHalfPlane → ℂ) (a : ℕ → ℂ), N ≠ 0 → MaassForm.IsMaassCuspFormGamma0 N 1 lam f →
  (∀ (p : ℕ) (hp : p.Prime), ¬ p ∣ N → ∀ z, MaassForm.hecke (1 : DirichletCharacter ℂ N) p hp.pos f z = a p * f z) →
  ∀ (v₀ : AutomorphicTensorProduct.Pl MaassForm.RatAsTotallyRealField.K) (w : InfinitePlace MaassForm.RatAsTotallyRealField.K) (ρ : SymplecticTransfer.CuspFin MaassForm.RatAsTotallyRealField.K {v₀} (Fin 2)) (R : MaassForm.GL2HilbertRealisation ρ),
  R.pr (fun y => MaassForm.AD {v₀} w {1} N f y.1) ≠ 0 → ∀ᶠ v in cofinite, ∃ α : ℂ, α ≠ 0 ∧
    AutomorphicTensorProduct.sat ((AutomorphicRepresentationsGL.CM.C0 AutomorphicRepresentationsGL.CM.o2 AutomorphicRepresentationsGL.heckeAbs ρ).loc v) = {α, α⁻¹} ∧ α + α⁻¹ = a (PlaceNorm₂ v)
def MaassEigenformCuspForm : Prop := ∀ (N : ℕ) (lam : ℂ) (f : UpperHalfPlane → ℂ) (a : ℕ → ℂ), N ≠ 0 → MaassForm.IsMaassCuspFormGamma0 N 1 lam f →
  (∀ (p : ℕ) (hp : p.Prime), ¬ p ∣ N → ∀ z, MaassForm.hecke (1 : DirichletCharacter ℂ N) p hp.pos f z = a p * f z) →
  ∃ π : UC MaassForm.RatAsTotallyRealField.K, π.1.1 = 2 ∧
    (∀ᶠ v in cofinite, ∃ α : ℂ, ‖α‖ = 1 ∧ sa π v = {α, α⁻¹} ∧ α + α⁻¹ = a (PlaceNorm₂ v)) ∧
    ∀ w, ∃ (e e' : Bool) (τ : ℝ), π.1.2.parR w = {(.inl (e, τ), 0), (.inl (e', -τ), 0)} ∧ lam = 1 / 4 + τ ^ 2
end ArtinSatoTate
end
end
section
open Filter (cofinite)
open Multiset
open scoped Classical
noncomputable section
namespace ArtinSatoTate
namespace TensorParameters
open AutomorphicTensorProduct CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
theorem tens_assoc (s t u : Multiset ℂ) : tens (tens s t) u = tens s (tens t u) := by
  simp only [tens, bind_assoc, bind_map, map_bind, map_map, Function.comp_def, mul_assoc]
theorem tens_comm (s t : Multiset ℂ) : tens s t = tens t s := by
  have h : ∀ s t : Multiset ℂ, tens s t = s.bind fun a => t.bind fun b => {a * b} := by
    intro s t; simp [tens, bind_singleton]
  rw [h, h, bind_bind]; simp only [mul_comm]
theorem tens_inv (s t : Multiset ℂ) :
    (tens s t).map (·⁻¹) = tens (s.map (·⁻¹)) (t.map (·⁻¹)) := by
  simp only [tens, bind_map, map_bind, map_map, Function.comp_def, mul_inv]
theorem tens_one (s : Multiset ℂ) : tens {1} s = s := by simp [tens]
theorem tens_pair (s : Multiset ℂ) (a b : ℂ) : tens s {a, b} = s.map (· * a) + s.map (· * b) := by
  simp only [tens, insert_eq_cons, map_cons, map_singleton]
  have : ∀ x : ℂ, x * a ::ₘ ({x * b} : Multiset ℂ) = {x * a} + {x * b} := fun x => rfl
  simp only [this, bind_add, bind_singleton]
theorem hs_zero (α : ℂ) : ArtinSatoTate.hs α 0 = {1} := by simp [ArtinSatoTate.hs]
theorem hs_succ (α : ℂ) (k : ℕ) : ArtinSatoTate.hs α (k + 1) = α⁻¹ ^ (k + 1) ::ₘ (ArtinSatoTate.hs α k).map (· * α) := by
  simp only [ArtinSatoTate.hs, Finset.range_val, Multiset.range_succ (k + 1), map_cons, map_map, Function.comp_def,
    Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine map_congr rfl fun j hj => ?_
  have : j ≤ k := by
    have := Multiset.mem_range.1 hj; omega
  rw [Nat.succ_sub this, pow_succ]; ring
theorem hs_one (α : ℂ) : ArtinSatoTate.hs α 1 = {α, α⁻¹} := by
  rw [hs_succ, hs_zero]
  simp only [map_singleton, one_mul, zero_add, pow_one, insert_eq_cons]
  exact cons_swap _ _ 0
theorem hs_tens {α : ℂ} (h : α ≠ 0) (k : ℕ) :
    tens (ArtinSatoTate.hs α (k + 1)) {α, α⁻¹} = ArtinSatoTate.hs α (k + 2) + ArtinSatoTate.hs α k := by
  have e : (ArtinSatoTate.hs α (k + 1)).map (· * α⁻¹) = α⁻¹ ^ (k + 2) ::ₘ ArtinSatoTate.hs α k := by
    rw [hs_succ, map_cons, map_map, pow_succ α⁻¹ (k + 1)]
    simp [h]
  rw [tens_pair, e, hs_succ α (k + 1), add_cons, cons_add]
section
variable {k : Fld} [NumberField k]
theorem isobaricSatake_singleton₂ (A : UC k) (v) : saI {A} v = sa A v := by simp [saI]
theorem isobaricSatake_pair (A B : UC k) (v) : saI {A, B} v = sa A v + sa B v := by
  simp [saI, insert_eq_cons]
theorem pr_right (S : Multiset (UC k)) (B : UC k) : pr S {B} = S.count B := by
  induction S using Multiset.induction_on with
  | empty => simp [pr]
  | cons a S ih =>
    simp only [pr, map_cons, sum_cons] at ih ⊢
    rw [ih, count_cons, count_singleton]; by_cases h : B = a <;> simp [h, eq_comm, add_comm]
theorem pr_left (A : UC k) (T : Multiset (UC k)) : pr {A} T = T.count A := by simp [pr]
theorem card_le_countPairing_self (S : Multiset (UC k)) : card S ≤ pr S S := by
  have := card_nsmul_le_sum (s := S.map fun A => S.count A) (a := 1) (by
    intro x hx; obtain ⟨A, hA, rfl⟩ := mem_map.1 hx; exact count_pos.2 hA)
  simpa [pr] using this
theorem sm1 (hP : Pair) {S : Multiset (UC k)} {π : UC k} (h : ∀ᶠ v in cofinite, saI S v = sa π v) :
    S = {π} := by
  have a := hP k S S {π} {π} (by filter_upwards [h] with v hv; simp only [isobaricSatake_singleton₂, hv])
  have b := hP k S {π} {π} {π} (by filter_upwards [h] with v hv; simp only [isobaricSatake_singleton₂, hv])
  rw [pr_right, pr_left, count_singleton_self] at b
  rw [pr_left, count_singleton_self] at a
  have c := card_le_countPairing_self S
  obtain ⟨T, rfl⟩ := exists_cons_of_mem (count_pos.1 (by omega) : π ∈ S)
  have : T = 0 := by
    rw [a, card_cons] at c; exact card_eq_zero.1 (by omega)
  simp [this]
theorem recip (hP : Pair) {π : UC k} (hπ : ∀ᶠ v in cofinite, (sa π v).map (·⁻¹) = sa π v)
    {ten : UC k → Multiset (UC k)}
    (hten : ∀ A, ∀ᶠ v in cofinite, saI (ten A) v = tens (sa A v) (sa π v)) (A B : UC k) :
    (ten A).count B = (ten B).count A := by
  have := hP k (ten A) {B} {A} (ten B) (by
    filter_upwards [hten A, hten B, hπ] with v a b c
    rw [isobaricSatake_singleton₂, isobaricSatake_singleton₂, a, b, tens_inv, c, tens_assoc, tens_comm (sa π v)])
  rwa [pr_right, pr_left] at this
end
theorem twist {μ α : ℂ} (h : α ≠ 0) (e : tens {μ} {α, α⁻¹} = {α, α⁻¹}) :
    μ ^ 2 = 1 ∧ μ * (α + α⁻¹) = α + α⁻¹ := by
  have e' : ({μ * α, μ * α⁻¹} : Multiset ℂ) = {α, α⁻¹} := by simpa [tens] using e
  have s := congrArg Multiset.sum e'
  have p := congrArg Multiset.prod e'
  simp only [insert_eq_cons, sum_cons, sum_singleton, prod_cons, prod_singleton] at s p
  constructor
  · field_simp at p; linear_combination p
  · linear_combination s
end TensorParameters
end ArtinSatoTate
end
end
section
open Filter (cofinite)
open Multiset NumberField
open scoped Classical
noncomputable section
namespace ArtinSatoTate
namespace TensorParameters
open AutomorphicTensorProduct CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
theorem sym {k : Fld} [NumberField k] {π : UC k} {ten : UC k → Multiset (UC k)}
    (hten : ∀ A, ∀ᶠ v in cofinite, saI (ten A) v = tens (sa A v) (sa π v))
    {α : Pl k → ℂ} (hα : ∀ᶠ v in cofinite, α v ≠ 0 ∧ sa π v = {α v, (α v)⁻¹})
    {σ : ℕ → UC k} (h0 : ∀ᶠ v in cofinite, sa (σ 0) v = {1}) (h1 : σ 1 = π)
    (hσ : ∀ n, ten (σ (n + 1)) = {σ (n + 2), σ n}) (n : ℕ) :
    ∀ᶠ v in cofinite, sa (σ n) v = ArtinSatoTate.hs (α v) n ∧ sa (σ (n + 1)) v = ArtinSatoTate.hs (α v) (n + 1) := by
  induction n with
  | zero =>
    filter_upwards [h0, hα] with v a b
    rw [hs_zero, zero_add, hs_one, h1]; exact ⟨a, b.2⟩
  | succ n ih =>
    filter_upwards [ih, hα, hten (σ (n + 1))] with v a b c
    refine ⟨a.2, ?_⟩
    rw [hσ, isobaricSatake_pair, a.1, a.2, b.2, hs_tens b.1] at c
    exact add_right_cancel c
theorem fusion_rules_dichotomy (h2 : RankTwoTensorTransfer) (h3 : WtE) (h4 : Pair) (h5 : Fus) {π : UC MaassForm.RatAsTotallyRealField.K} (h2π : π.1.1 = 2)
    (hinv : ∀ᶠ v in cofinite, (sa π v).map (·⁻¹) = sa π v) (w : RP MaassForm.RatAsTotallyRealField.K) {e e' : Bool} {τ : ℝ}
    (hτ : τ ≠ 0) (hw : π.1.2.parR w = {(.inl (e, τ), 0), (.inl (e', -τ), 0)}) :
    ∃ ten : UC MaassForm.RatAsTotallyRealField.K → Multiset (UC MaassForm.RatAsTotallyRealField.K),
      (∀ A, ∀ᶠ v in cofinite, saI (ten A) v = tens (sa A v) (sa π v)) ∧
      ((∃ σ : ℕ → UC MaassForm.RatAsTotallyRealField.K, σ 0 = UC.one _ ∧ σ 1 = π ∧ (∀ n, ten (σ (n + 1)) = {σ (n + 2), σ n}) ∧
        ∀ n, (σ n).1.1 = n + 1) ∨ ∃ B, B ≠ UC.one _ ∧ ten B = {π} ∧ B.1.1 = 1) := by
  have := MaassForm.RatAsTotallyRealField.tr
  choose ten t1 t2 using fun A => h2 MaassForm.RatAsTotallyRealField.K A π h2π
  obtain ⟨w1, w2⟩ := h3
  obtain ⟨c1, c2, c3, -⟩ := w2 MaassForm.RatAsTotallyRealField.K
  refine ⟨ten, t1, ?_⟩
  have hb : ∀ S : Multiset (UC MaassForm.RatAsTotallyRealField.K), S.bind (fun B => wtP (B.1.2.parR w)) =
      wtP (S.bind fun B => B.1.2.parR w) := fun S => by simp only [wtP, bind_assoc]
  have := h5 (UC MaassForm.RatAsTotallyRealField.K) ten (fun A => wtP (A.1.2.parR w)) (UC.one _) π τ hτ (recip h4 hinv t1)
    (fun A h => by
      have a := c1 A w
      have b := A.2.1
      have h' : wtP (A.1.2.parR w) = 0 := h
      rw [h', card_zero] at a; omega)
    (fun A => by rw [hb, t2, hw]; exact w1 _ e e' τ) (c2 w)
    (sm1 h4 (by filter_upwards [t1 (UC.one _), c3] with v a b; rw [a, b, tens_one]))
  rcases this with ⟨σ, a, b, c, d⟩ | ⟨B, a, b, c⟩
  · exact Or.inl ⟨σ, a, b, c, fun n => by rw [← c1 (σ n) w]; exact d n⟩
  · exact Or.inr ⟨B, a, b, by rw [← c1 B w]; exact c⟩
end TensorParameters
end ArtinSatoTate
end
end
section
open Filter (cofinite)
open Multiset NumberField
open scoped Classical
noncomputable section
namespace ArtinSatoTate
namespace TensorParameters
open AutomorphicTensorProduct CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
theorem fin_primes {E : Pl MaassForm.RatAsTotallyRealField.K ≃ Nat.Primes} (hE : ∀ v : Pl MaassForm.RatAsTotallyRealField.K, PlaceNorm₂ v = E v) {Q : ℕ → Prop}
    (h : ∀ᶠ v : Pl MaassForm.RatAsTotallyRealField.K in cofinite, ¬ Q (PlaceNorm₂ v)) : {p : ℕ | p.Prime ∧ Q p}.Finite := by
  refine ((Filter.eventually_cofinite.1 h).image fun v => PlaceNorm₂ v).subset ?_
  rintro p ⟨hp, q⟩
  have hv : PlaceNorm₂ (E.symm ⟨p, hp⟩) = p := by
    rw [hE]; exact congrArg Subtype.val (E.apply_symm_apply ⟨p, hp⟩)
  refine ⟨E.symm ⟨p, hp⟩, ?_, hv⟩
  show ¬ ¬ Q (PlaceNorm₂ _)
  rw [hv]; exact not_not.2 q
theorem fin_dvd {E : Pl MaassForm.RatAsTotallyRealField.K ≃ Nat.Primes} (hE : ∀ v : Pl MaassForm.RatAsTotallyRealField.K, PlaceNorm₂ v = E v) {M : ℕ} (hM : M ≠ 0) :
    ∀ᶠ v : Pl MaassForm.RatAsTotallyRealField.K in cofinite, Nat.Coprime (PlaceNorm₂ v) M := by
  have inj : Function.Injective fun v : Pl MaassForm.RatAsTotallyRealField.K => PlaceNorm₂ v := fun a b h => by
    simp only [hE] at h; exact E.injective (Subtype.ext h)
  have fin : {v : Pl MaassForm.RatAsTotallyRealField.K | PlaceNorm₂ v ∣ M}.Finite :=
    ((Nat.divisors M).finite_toSet.preimage inj.injOn).subset fun v hv => by
      simpa [hM] using hv
  refine Filter.eventually_cofinite.2 (fin.subset fun v hv => ?_)
  have hp : (PlaceNorm₂ v).Prime := by rw [hE]; exact (E v).2
  by_contra h
  exact hv ((Nat.Prime.coprime_iff_not_dvd hp).2 h)
end TensorParameters
theorem lK (h1 : MaassEigenformCuspForm) (h2 : RankTwoTensorTransfer) (h3 : WtE) (h4 : Pair) (h5 : Fus) (h6 : Dir) (h7 : Std) (h8 : PlQ) : SymmetricPowerLFunctions₂ := by
  intro N lam f a hN hM hlam hH hnon
  obtain ⟨π, h2π, hsat, hpar⟩ := h1 N lam f a hN hM hH
  have := MaassForm.RatAsTotallyRealField.tr
  obtain ⟨w0⟩ : Nonempty (InfinitePlace MaassForm.RatAsTotallyRealField.K) := inferInstance
  obtain ⟨e, e', τ, hw, hl⟩ := hpar ⟨w0, IsTotallyReal.isReal w0⟩
  have hτ : τ ≠ 0 := by rintro rfl; apply hlam; simpa using hl
  have hinv : ∀ᶠ v in cofinite, (sa π v).map (·⁻¹) = sa π v := by
    filter_upwards [hsat] with v h
    obtain ⟨α, -, b, -⟩ := h
    rw [b]; simp only [insert_eq_cons, map_cons, map_singleton, inv_inv]; exact cons_swap _ _ 0
  obtain ⟨ten, ht, hf⟩ := TensorParameters.fusion_rules_dichotomy h2 h3 h4 h5 h2π hinv _ hτ hw
  obtain ⟨E, hE⟩ := h8
  have hE1 : ∀ v, PlaceNorm₂ v = E v := fun v => (hE v).1
  let P : AutomorphicTensorProduct.Pl MaassForm.RatAsTotallyRealField.K → ℂ → Prop := fun v β => ‖β‖ = 1 ∧ sa π v = {β, β⁻¹} ∧ β + β⁻¹ = a (PlaceNorm₂ v)
  have ex : ∀ v, ∃ β : ℂ, ‖β‖ = 1 ∧ ((∃ β, P v β) → P v β) := fun v => by
    by_cases h : ∃ β, P v β
    · obtain ⟨β, hb⟩ := h; exact ⟨β, hb.1, fun _ => hb⟩
    · exact ⟨1, by simp, fun g => absurd g h⟩
  choose αv n1 hα using ex
  have hgood : ∀ᶠ v in cofinite, P v (αv v) := hsat.mono fun v h => hα v h
  obtain ⟨c1, -, c3, c4⟩ := h3.2 MaassForm.RatAsTotallyRealField.K
  rcases hf with ⟨σ, s0, s1, s2, s3⟩ | ⟨B, hBo, hB, hB1⟩
  · have hsym := TensorParameters.sym ht (α := αv) (hgood.mono fun v h => ⟨by
      intro z; have := h.1; rw [z] at this; simp at this, h.2.1⟩) (by rw [s0]; exact c3) s1 s2
    let α : ℕ → ℂ := fun p => if hp : p.Prime then αv (E.symm ⟨p, hp⟩) else 1
    have hαN : ∀ v, α (PlaceNorm₂ v) = αv v := fun v => by
      have hp : (PlaceNorm₂ v).Prime := by rw [hE1]; exact (E v).2
      have : E.symm ⟨PlaceNorm₂ v, hp⟩ = v := by
        exact E.symm_apply_eq.2 (Subtype.ext (hE1 v))
      simp only [α, dif_pos hp, this]
    refine ⟨α, fun p => ?_, TensorParameters.fin_primes hE1 (Q := fun p => a p ≠ α p + (α p)⁻¹) ?_, fun n hn => ?_⟩
    · by_cases hp : p.Prime
      · simp only [α, dif_pos hp]; exact n1 _
      · simp [α, hp]
    · filter_upwards [hgood] with v h
      rw [hαN]; exact not_not.2 h.2.2.symm
    · exact h7 (σ n) (fun p => ArtinSatoTate.hs (α p) n) (by rw [s3]; omega)
        ((hsym n).mono fun v h => by simp only [hαN]; exact h.1)
  · exfalso
    have hμ : ∀ᶠ v in cofinite, ∃ μ : ℂ, sa B v = {μ} ∧ μ ^ 2 = 1 ∧ μ * a (PlaceNorm₂ v) = a (PlaceNorm₂ v) := by
      filter_upwards [c4 B, ht B, hgood] with v x y z
      obtain ⟨μ, hμ⟩ := card_eq_one.1 (x.1.trans hB1)
      rw [hB, TensorParameters.isobaricSatake_singleton₂, hμ, z.2.1] at y
      have nz : αv v ≠ 0 := by
        intro q; have := z.1; rw [q] at this; simp at this
      obtain ⟨u, t⟩ := TensorParameters.twist nz y.symm
      exact ⟨μ, hμ, u, by rw [← z.2.2]; exact t⟩
    obtain ⟨M, ψ, hM0, hψ⟩ := h6 B hB1 (hμ.mono fun v ⟨μ, x, y, _⟩ b hb => by
      rw [x, mem_singleton] at hb; rw [hb]; exact y)
    have hψ1 : ψ ≠ 1 := by
      rintro rfl
      refine hBo (singleton_inj.1 (TensorParameters.sm1 h4 ?_))
      filter_upwards [hψ, c3, TensorParameters.fin_dvd hE1 hM0] with v x y z
      rw [TensorParameters.isobaricSatake_singleton₂, x, y, MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).2 z)]
    refine hnon M ψ hM0 hψ1 (TensorParameters.fin_primes hE1 (Q := fun p => ψ p * a p ≠ a p) ?_)
    filter_upwards [hμ, hψ] with v h z
    obtain ⟨μ, x, _, y⟩ := h
    rw [x] at z
    rw [← singleton_inj.1 z]; exact not_not.2 y
end ArtinSatoTate
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinSatoTate
namespace Wt
open MaassForm
variable {F : Type} [Field F] [NumberField F]
theorem prime_cast (h : IsRat F) {p : ℕ} (hp : p.Prime) : Prime (p : 𝓞 F) := by
  have := (MulEquiv.prime_iff h.e.toMulEquiv (p := (p : ℤ))).2 (Nat.prime_iff_prime_int.1 hp)
  simpa using this
theorem absNorm_of_mem (h : IsRat F) {p : ℕ} (hp : p.Prime) (v : AdelicSymplecticBasics.Pl F) (hm : (p : 𝓞 F) ∈ v.asIdeal) :
    Ideal.absNorm v.asIdeal = p := by
  have hP := prime_cast h hp
  have hpr : (Ideal.span {(p : 𝓞 F)}).IsPrime := (Ideal.span_singleton_prime hP.ne_zero).2 hP
  have hmax : (Ideal.span {(p : 𝓞 F)}).IsMaximal :=
    hpr.isMaximal (by simpa using hP.ne_zero)
  have e : Ideal.span {(p : 𝓞 F)} = v.asIdeal :=
    hmax.eq_of_le v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hm)
  have h1 : Module.finrank ℤ (𝓞 F) = 1 := by
    rw [← (h.e.toAddEquiv.toIntLinearEquiv).finrank_eq]; simp
  have h2 : (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) := by simp
  rw [← e, Ideal.absNorm_span_singleton, h2, Algebra.norm_algebraMap, h1]; simp
theorem exists_prime (v : AdelicSymplecticBasics.Pl F) (N : ℕ) : N ≠ 0 → ‖(N : AdelicSymplecticBasics.Fv F v)‖ < 1 →
    ∃ p : ℕ, p.Prime ∧ ‖(p : AdelicSymplecticBasics.Fv F v)‖ < 1 := by
  induction N using Nat.recOnMul with
  | zero => exact fun h => (h rfl).elim
  | one => intro _ h; simp at h
  | prime p hp => exact fun _ h => ⟨p, hp, h⟩
  | mul a b ha hb =>
    intro h0 h
    have a0 : a ≠ 0 := left_ne_zero_of_mul h0
    have b0 : b ≠ 0 := right_ne_zero_of_mul h0
    by_cases h1 : ‖(a : AdelicSymplecticBasics.Fv F v)‖ < 1
    · exact ha a0 h1
    by_cases h2 : ‖(b : AdelicSymplecticBasics.Fv F v)‖ < 1
    · exact hb b0 h2
    rw [Nat.cast_mul, norm_mul] at h
    nlinarith [not_lt.1 h1, not_lt.1 h2]
theorem place_bij (h : IsRat F) : ∃ g : Nat.Primes → AdelicSymplecticBasics.Pl F, Function.Bijective g ∧
    ∀ p : Nat.Primes, ‖((p : ℕ) : AdelicSymplecticBasics.Fv F (g p))‖ = ((p : ℕ) : ℝ)⁻¹ := by
  choose g _ _ h1 h2 h3 using fun p : Nat.Primes => h.place p p.2
  have lt : ∀ p : Nat.Primes, ‖((p : ℕ) : AdelicSymplecticBasics.Fv F (g p))‖ < 1 := fun p => by
    rw [h1]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt)
  refine ⟨g, ⟨fun p q e => ?_, fun v => ?_⟩, h1⟩
  · by_contra hne
    have hd : ¬ (p : ℕ) ∣ q := fun hd => hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).1 hd))
    have := h3 p q hd
    rw [e] at this
    exact (lt q).ne this
  · have hN : ‖((Ideal.absNorm v.asIdeal : ℕ) : AdelicSymplecticBasics.Fv F v)‖ < 1 :=
      (norm_nat_lt v _).2 (by simpa using Ideal.absNorm_mem v.asIdeal)
    obtain ⟨p, hp, hl⟩ := exists_prime v _ (by
      simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot) hN
    refine ⟨⟨p, hp⟩, ?_⟩
    by_contra hne
    exact hl.ne (h2 ⟨p, hp⟩ v (Ne.symm hne))
theorem plQ : PlQ := by
  obtain ⟨g, hb, hn⟩ := place_bij (F := MaassForm.RatAsTotallyRealField.K) stArith.1
  let e := Equiv.ofBijective g hb
  refine ⟨e.symm, fun v => ?_⟩
  obtain ⟨p, rfl⟩ := e.surjective v
  have hl : ((p : ℕ) : 𝓞 MaassForm.RatAsTotallyRealField.K) ∈ (e p).asIdeal := (norm_nat_lt _ _).1 (by
    change ‖((p : ℕ) : AdelicSymplecticBasics.Fv _ (g p))‖ < 1
    rw [hn]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt))
  have ha := absNorm_of_mem stArith.1 p.2 (e p) hl
  rw [Equiv.symm_apply_apply]
  exact ⟨ha, by simp [SymplecticTransfer.qv, ha], hn p⟩
end Wt
end ArtinSatoTate
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSatoTate
namespace RankTwoTensorProduct₂
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
variable {k : Fld} [NumberField k]

def Has (S₀ : Finset (AutomorphicTensorProduct.Pl k)) (X : AutomorphicTensorProduct.Pl k → Multiset ℂ) (e : ℕ) : Prop := ∃ (L : ℂ → ℂ) (c : ℂ),
  (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S₀} =>
    ((X v.1).map fun a => 1 - a * (PlaceNorm₂ v.1 : ℂ) ^ (-s)).prod⁻¹) (L s)) ∧ c ≠ 0 ∧
  Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ e * L s) (𝓝[>] 1) (𝓝 c)

theorem has_zero (S₀ : Finset (AutomorphicTensorProduct.Pl k)) : Has S₀ (fun _ => 0) 0 :=
  ⟨fun _ => 1, 1, fun s _ => by simp, one_ne_zero, by simp⟩

theorem has_add {S₀ : Finset (AutomorphicTensorProduct.Pl k)} {X Y : AutomorphicTensorProduct.Pl k → Multiset ℂ} {e f : ℕ}
    (hX : Has S₀ X e) (hY : Has S₀ Y f) : Has S₀ (fun v => X v + Y v) (e + f) := by
  obtain ⟨L, c, h, hc, t⟩ := hX
  obtain ⟨L', c', h', hc', t'⟩ := hY
  refine ⟨fun s => L s * L' s, c * c', fun s hs => ?_, mul_ne_zero hc hc', ?_⟩
  · simpa [Multiset.map_add, Multiset.prod_add, mul_inv, mul_comm] using (h s hs).mul (h' s hs)
  · refine (t.mul t').congr fun s => ?_
    ring

theorem has_congr {S₀ : Finset (AutomorphicTensorProduct.Pl k)} {X Y : AutomorphicTensorProduct.Pl k → Multiset ℂ} {e f : ℕ}
    (hXY : ∀ v, v ∉ S₀ → X v = Y v) (hef : e = f) (hX : Has S₀ X e) : Has S₀ Y f := by
  subst hef
  obtain ⟨L, c, h, hc, t⟩ := hX
  refine ⟨L, c, fun s hs => ?_, hc, t⟩
  have : (fun v : {v // v ∉ S₀} => ((Y v.1).map fun a => 1 - a * (PlaceNorm₂ v.1 : ℂ) ^ (-s)).prod⁻¹) =
      fun v : {v // v ∉ S₀} => ((X v.1).map fun a => 1 - a * (PlaceNorm₂ v.1 : ℂ) ^ (-s)).prod⁻¹ := by
    funext v; rw [hXY v.1 v.2]
  rw [this]; exact h s hs

theorem not_lt_of {S₀ : Finset (AutomorphicTensorProduct.Pl k)} {X : AutomorphicTensorProduct.Pl k → Multiset ℂ} {e f : ℕ}
    (hX : Has S₀ X e) (hY : Has S₀ X f) : ¬ e < f := by
  intro hlt
  obtain ⟨L, c, h, hc, t⟩ := hX
  obtain ⟨L', c', h', hc', t'⟩ := hY
  have h0 : Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ (f - e)) (𝓝[>] 1) (𝓝 0) := by
    have : Continuous fun s : ℝ => ((s : ℂ) - 1) ^ (f - e) := by fun_prop
    have h1 := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa [Nat.sub_ne_zero_of_lt hlt] using h1
  have h2 := h0.mul t
  rw [zero_mul] at h2
  have h3 : (fun s : ℝ => ((s : ℂ) - 1) ^ (f - e) * (((s : ℂ) - 1) ^ e * L s)) =ᶠ[𝓝[>] 1]
      fun s : ℝ => ((s : ℂ) - 1) ^ f * L' s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 1 < (s : ℂ).re := by simpa using hs
    rw [(h s hs').unique (h' s hs'), ← mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]
  exact hc' (tendsto_nhds_unique (h2.congr' h3) t').symm

theorem has_unique {S₀ : Finset (AutomorphicTensorProduct.Pl k)} {X : AutomorphicTensorProduct.Pl k → Multiset ℂ} {e f : ℕ}
    (hX : Has S₀ X e) (hY : Has S₀ X f) : e = f :=
  le_antisymm (not_lt.1 (not_lt_of hY hX)) (not_lt.1 (not_lt_of hX hY))

theorem tens_add_left₂ (s s' t : Multiset ℂ) : AutomorphicTensorProduct.tens (s + s') t = AutomorphicTensorProduct.tens s t + AutomorphicTensorProduct.tens s' t :=
  Multiset.add_bind _ _ _

theorem tens_add_right₂ (s t t' : Multiset ℂ) : AutomorphicTensorProduct.tens s (t + t') = AutomorphicTensorProduct.tens s t + AutomorphicTensorProduct.tens s t' := by
  simp [AutomorphicTensorProduct.tens, Multiset.map_add, Multiset.bind_add]

theorem has_col {S₀ : Finset (AutomorphicTensorProduct.Pl k)} (A : UC k) (T : Multiset (UC k))
    (h : ∀ B ∈ T, Has S₀ (fun v => AutomorphicTensorProduct.tens (sa A v) ((sa B v).map (·⁻¹))) (if A = B then 1 else 0)) :
    Has S₀ (fun v => AutomorphicTensorProduct.tens (sa A v) ((saI T v).map (·⁻¹))) (T.count A) := by
  induction T using Multiset.induction_on with
  | empty => exact has_congr (fun v _ => by simp [saI, AutomorphicTensorProduct.tens]) (by simp) (has_zero S₀)
  | cons B T ih =>
    refine has_congr (fun v _ => ?_) ?_ (has_add (h B (Multiset.mem_cons_self _ _))
      (ih fun C hC => h C (Multiset.mem_cons_of_mem hC)))
    · simp [saI, Multiset.map_add, tens_add_right₂]
    · rw [Multiset.count_cons]; simp [add_comm]

theorem has_all {S₀ : Finset (AutomorphicTensorProduct.Pl k)} (S T : Multiset (UC k))
    (h : ∀ A ∈ S, ∀ B ∈ T, Has S₀ (fun v => AutomorphicTensorProduct.tens (sa A v) ((sa B v).map (·⁻¹))) (if A = B then 1 else 0)) :
    Has S₀ (fun v => AutomorphicTensorProduct.tens (saI S v) ((saI T v).map (·⁻¹))) (pr S T) := by
  induction S using Multiset.induction_on with
  | empty => exact has_congr (fun v _ => by simp [saI, AutomorphicTensorProduct.tens]) (by simp [pr]) (has_zero S₀)
  | cons A S ih =>
    refine has_congr (fun v _ => ?_) ?_ (has_add (has_col A T (h A (Multiset.mem_cons_self _ _)))
      (ih fun C hC => h C (Multiset.mem_cons_of_mem hC)))
    · simp [saI, tens_add_left₂]
    · simp [pr]

end RankTwoTensorProduct₂

theorem pair (h : PoleOrd) : Pair := by
  intro k _ S T S' T' hs
  have hfin := Filter.eventually_cofinite.1 hs
  have hev : ∀ᶠ S₀ : Finset (AutomorphicTensorProduct.Pl k) in atTop, hfin.toFinset ≤ S₀ ∧
      ∀ A ∈ (S + S').toFinset, ∀ B ∈ (T + T').toFinset,
        RankTwoTensorProduct₂.Has S₀ (fun v => AutomorphicTensorProduct.tens (sa A v) ((sa B v).map (·⁻¹))) (if A = B then 1 else 0) :=
    (eventually_ge_atTop _).and ((Filter.eventually_all_finset _).2 fun A _ =>
      (Filter.eventually_all_finset _).2 fun B _ => h k A B)
  obtain ⟨S₀, hb, hp⟩ := hev.exists
  have h1 := RankTwoTensorProduct₂.has_all S T fun A hA B hB => hp A (by simp [hA]) B (by simp [hB])
  have h2 := RankTwoTensorProduct₂.has_all S' T' fun A hA B hB => hp A (by simp [hA]) B (by simp [hB])
  refine RankTwoTensorProduct₂.has_unique (RankTwoTensorProduct₂.has_congr (fun v hv => ?_) rfl h1) h2
  by_contra hne
  exact hv (hb (by simpa using hne))

end ArtinSatoTate
end
end
