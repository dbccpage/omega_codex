import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckeOnWhittaker
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeSeriesPolynomialOperators
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {Γ H : Type} [Monoid Γ] [Monoid H] (ι : H →* Γ)

def rho : H →* Module.End ℂ (Γ → ℂ) where
  toFun x := { toFun := fun F g => F (g * ι x), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := by ext F g; simp
  map_mul' x y := by ext F g; simp [mul_assoc]

def T : MonoidAlgebra ℂ H →ₐ[ℂ] Module.End ℂ (Γ → ℂ) := MonoidAlgebra.lift ℂ _ H (rho ι)

theorem T_apply (a : MonoidAlgebra ℂ H) (F : Γ → ℂ) (g : Γ) : T ι a F g = a.coeff.sum fun x c => c * F (g * ι x) := by
  rw [T, MonoidAlgebra.lift_apply, Finsupp.sum, Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply]
  rfl

theorem T_single (x : H) (c : ℂ) (F : Γ → ℂ) (g : Γ) : T ι (MonoidAlgebra.single x c) F g = c * F (g * ι x) := by
  rw [T, MonoidAlgebra.lift_single]; rfl

variable (K : Submodule ℂ (Γ → ℂ))

def CommutingSubalgebra (𝒯 : Set (MonoidAlgebra ℂ H)) : Subalgebra ℂ (MonoidAlgebra ℂ H) where
  carrier := {a | (∀ F ∈ K, T ι a F ∈ K) ∧ ∀ t ∈ 𝒯, ∀ F ∈ K, T ι a (T ι t F) = T ι t (T ι a F)}
  mul_mem' := fun {a b} ha hb => ⟨fun F hF => by rw [map_mul]; exact ha.1 _ (hb.1 F hF), fun t ht F hF => by
    rw [map_mul]
    show T ι a (T ι b (T ι t F)) = T ι t (T ι a (T ι b F))
    rw [hb.2 t ht F hF, ha.2 t ht _ (hb.1 F hF)]⟩
  add_mem' := fun {a b} ha hb => ⟨fun F hF => by rw [map_add]; exact K.add_mem (ha.1 F hF) (hb.1 F hF), fun t ht F hF => by
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha.2 t ht F hF, hb.2 t ht F hF]⟩
  algebraMap_mem' := fun r => ⟨fun F hF => by
    rw [AlgHom.commutes, Module.algebraMap_end_apply]; exact K.smul_mem r hF, fun t ht F hF => by
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]⟩

variable (e : ℕ → (Γ → ℂ) → Γ → ℂ) (m : ℕ) (ν : ℕ → MonoidAlgebra ℂ H)

structure Ops : Prop where
  h1 : ∀ i ≤ m, ∀ F ∈ K, e i F = T ι (ν i) F
  h2 : ∀ i ≤ m, ∀ F ∈ K, T ι (ν i) F ∈ K
  h3 : ∀ i ≤ m, ∀ j ≤ m, ∀ F ∈ K, T ι (ν i) (T ι (ν j) F) = T ι (ν j) (T ι (ν i) F)

abbrev C1 : Subalgebra ℂ (MonoidAlgebra ℂ H) := CommutingSubalgebra ι K {t | ∃ i ≤ m, t = ν i}
abbrev C2 : Subalgebra ℂ (MonoidAlgebra ℂ H) := CommutingSubalgebra ι K (C1 ι K m ν : Set (MonoidAlgebra ℂ H))

variable {ι K e m ν}

theorem nu1 (o : Ops ι K e m ν) {i : ℕ} (hi : i ≤ m) : ν i ∈ C1 ι K m ν :=
  ⟨o.h2 i hi, by rintro _ ⟨j, hj, rfl⟩ F hF; exact o.h3 i hi j hj F hF⟩

theorem nu2 (o : Ops ι K e m ν) {i : ℕ} (hi : i ≤ m) : ν i ∈ C2 ι K m ν :=
  ⟨o.h2 i hi, fun t ht F hF => (ht.2 _ ⟨i, hi, rfl⟩ F hF).symm⟩

theorem hpL (o : Ops ι K e m ν) (j : ℕ) : ∃ b ∈ C1 ι K m ν, ∀ F ∈ K, hp e m j F = T ι b F := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => exact ⟨1, one_mem _, fun F _ => by rw [hp, map_one]; rfl⟩
    | succ j =>
      have : ∀ i : Fin (j + 1), ∃ b ∈ C1 ι K m ν, ∀ F ∈ K, hp e m (j - i.val) F = T ι b F := fun i => ih _ (by omega)
      choose b hb hb' using this
      refine ⟨∑ i : Fin (j + 1), if i.val < m then ((-1 : ℂ) ^ i.val) • (ν (i.val + 1) * b i) else 0,
        sum_mem fun i _ => ?_, fun F hF => ?_⟩
      · split_ifs with h
        · exact Subalgebra.smul_mem _ (mul_mem (nu1 o h) (hb i)) _
        · exact zero_mem _
      · funext g
        rw [hp, map_sum, LinearMap.sum_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [hb' i F hF, o.h1 _ h _ ((hb i).1 F hF), map_smul, map_mul]; rfl
        · rw [map_zero]; rfl

theorem itL (o : Ops ι K e m ν) {i : ℕ} (hi : i ≤ m) (n : ℕ) : ∀ F ∈ K, (e i)^[n] F = T ι (ν i ^ n) F := by
  induction n with
  | zero => intro F _; rw [pow_zero, map_one]; rfl
  | succ n ih =>
    intro F hF
    rw [Function.iterate_succ_apply', ih F hF, o.h1 i hi _ ((pow_mem (nu1 o hi) n).1 F hF), pow_succ', map_mul]; rfl

theorem foL (o : Ops ι K e m ν) (n : Fin m → ℕ) (l : List (Fin m)) :
    ∃ a ∈ C2 ι K m ν, ∀ F ∈ K, l.foldr (fun i G => (e (i.val + 1))^[n i] G) F = T ι a F := by
  induction l with
  | nil => exact ⟨1, one_mem _, fun F _ => by rw [map_one]; rfl⟩
  | cons i l ih =>
    obtain ⟨a, ha, ha'⟩ := ih
    refine ⟨ν (i.val + 1) ^ n i * a, mul_mem (pow_mem (nu2 o i.isLt) _) ha, fun F hF => ?_⟩
    rw [List.foldr_cons, ha' F hF, itL o i.isLt _ _ (ha.1 F hF), map_mul]; rfl

theorem peL (o : Ops ι K e m ν) (P : MvPolynomial (Fin m) ℂ) :
    ∃ a ∈ C2 ι K m ν, ∀ F ∈ K, pe (fun i : Fin m => e (i.val + 1)) P F = T ι a F := by
  choose a ha ha' using fun n : Fin m →₀ ℕ => foL o n (List.finRange m)
  refine ⟨∑ n ∈ P.support, P.coeff n • a n, sum_mem fun n _ => Subalgebra.smul_mem _ (ha n) _, fun F hF => ?_⟩
  funext g
  rw [pe, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ha' n F hF, map_smul]; rfl

end GeneralLinearForms.Proofs₂.HeckeSeriesPolynomialOperators
