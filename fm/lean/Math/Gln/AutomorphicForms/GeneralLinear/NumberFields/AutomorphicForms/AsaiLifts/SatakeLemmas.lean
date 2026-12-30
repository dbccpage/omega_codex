import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.UnramifiedCriterion
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Frobenius

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open SemidirectProduct (inl inr)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top

namespace AsaiFrobeniusLemmas
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] {p : Nat.Primes} {t : N →+* PadicAlgCl p}

theorem mem_embeddingStabilizer_iff_forall {t : K →+* PadicAlgCl p} {g : LG p} : g ∈ CompletionLanglandsSubgroup t ↔ ∀ x, g.1 • t x = t x := by
  rw [CompletionLanglandsSubgroup, Subgroup.mem_comap, Subgroup.mem_iInf]
  rfl

theorem lies_mem {g : LG p} {σ : Gal(N/K)} (h : ActsAs₂ t g σ) : g ∈ CompletionLanglandsSubgroup (t.comp (algebraMap K N)) :=
  mem_embeddingStabilizer_iff_forall.2 fun x => (h _).symm.trans (congrArg t (σ.commutes x))

theorem lies_mul {g g' : LG p} {σ σ' : Gal(N/K)} (h : ActsAs₂ t g σ) (h' : ActsAs₂ t g' σ') : ActsAs₂ t (g * g') (σ * σ') := fun y => by
  rw [AlgEquiv.mul_apply, h, h', Prod.fst_mul, mul_smul]

theorem lies_pow {g : LG p} {σ : Gal(N/K)} (h : ActsAs₂ t g σ) (j : ℕ) : ActsAs₂ t (g ^ j) (σ ^ j) := by
  induction j with
  | zero => exact fun y => by simp
  | succ j k => rw [pow_succ, pow_succ]; exact lies_mul k h

theorem lies_eq {g : LG p} {σ σ' : Gal(N/K)} (h : ActsAs₂ t g σ) (h' : ActsAs₂ t g σ') : σ = σ' :=
  AlgEquiv.ext fun y => t.injective ((h y).trans (h' y).symm)

theorem right_pow {D : Datum K N} (G : D.L) (j : ℕ) : (G ^ j).right = G.right ^ j := map_pow SemidirectProduct.rightHom G j

theorem value_pow {D : Datum K N} {R : Family} {g : LG p} {G : D.L} (h : D.Value R t g G) (j : ℕ) : D.Value R t (g ^ j) (G ^ j) := by
  refine ⟨right_pow G j ▸ lies_pow h.1 j, fun i x k hk => ?_⟩
  rw [right_pow, ← pow_mul] at hk
  rw [← pow_mul, ← h.2 i x _ hk, cycleEntryTrace, cycleEntryTrace, pow_mul]

theorem card {Y : RealIsobaricSum K} {v : Pl K} {a : Multiset ℂ} (h : Y.HasIsobaricSatakeParameters v a) : a.card = Y.rank := by
  obtain ⟨b, hb, e⟩ := h
  rw [e, Multiset.card_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Multiset.card_map]; exact (hb i).1

theorem one_lt (v : Pl K) : 1 < placeAbsNorm₂ v := by
  have := (numberFieldPlaces_residueCard_holds K).1 v
  rw [q] at this
  exact_mod_cast this

theorem fr_iff (d : St_dec) {Q : Pl N} (h : PlaceOf t Q) (σ : Gal(N/K)) (j : ℕ) :
    IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K)) ^ j) σ ↔ ∃ g : LG p, WeilGroup.deg g.1 = primeDegreeK (Q.under (𝓞 K)) * j ∧ ActsAs₂ t g σ := by
  obtain ⟨-, e, f⟩ := d K N p t Q h
  rw [e, ← pow_mul, f, Nat.cast_mul]

end AsaiFrobeniusLemmas
end GeneralLinearForms.Twisted
