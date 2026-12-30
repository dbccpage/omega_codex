import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.SchurLemma
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Part01
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.Part07
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.Part02
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part01
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneDecomposition
open LocalCorrespondence ArtinGalois.EL Matrix

variable {x : LocalCorrespondence.LF}

def z0 {n : ℕ} (V : WD x n) : WD x n where
  ρ := V.ρ
  N := 0
  smooth := V.smooth
  nil := IsNilpotent.zero
  rel := fun w => by simp
  ss := V.ss

theorem dim_of_tr {n m : ℕ} {V : WD x n} {U : WD x m} (e : V.tr = U.tr) : n = m := by
  have := congrFun e 1
  simp only [WD.tr, map_one, Matrix.trace_one, Fintype.card_fin] at this
  exact_mod_cast this

theorem par_z0 {n : ℕ} (M : LocalFieldModel x) (V : WD x n) : M.par (z0 V) = WeilDeligneTheory.parameterOfCharacter M.pt (M.ch V.tr) := by
  rw [LocalFieldModel.par, WeilDeligneTheory.P.par_N0 (M.fl (z0 V)) rfl, WeilDeligneDictionary.WeilDeligneTransport.character_flat_eq_model_character_trace]
  rfl

theorem iso_of_tr {n m : ℕ} (V : WD x n) (U : WD x m) (e : V.tr = U.tr) :
    ∃ h : m = n, ∃ g : GL (Fin n) ℂ, ∀ w, V.ρ w * g.val = g.val * (h ▸ U : WD x n).ρ w := by
  obtain rfl := dim_of_tr e
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  have hp : M.par (z0 U) = M.par (z0 V) := by rw [par_z0, par_z0, e]
  obtain ⟨X, -, hX⟩ := ((WeilDeligneDictionary.pIso x M n).1 (z0 U) (z0 V)).2 hp
  exact ⟨rfl, X, hX⟩

theorem hom_tr {n n' m : ℕ} {V : WD x n} {V' : WD x n'} (e : V.tr = V'.tr) (X : WD x m) :
    hom V X = hom V' X ∧ hom X V = hom X V' := by
  obtain ⟨h, g, hg⟩ := iso_of_tr V V' e
  subst h
  exact hom_iso g hg X

theorem dec_ex {n : ℕ} (V : WD x n) : ∃ (k : ℕ) (d : Fin k → ℕ) (U : ∀ i, WD x (d i))
    (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ), (∀ i, (U i).Irr ∧ (U i).N = 0) ∧ Dec V U j := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  obtain ⟨k, d, U, a, hU, ha, hS⟩ := WeilDeligneDictionary.WeilDeligneTempered.split WeilDeligneDictionary.pIso (WeilDeligneDictionary.pSum WeilDeligneDictionary.flat WeilDeligneDictionary.pIso) M (z0 V)
  obtain ⟨hn, j, hj, hr⟩ := hS
  refine ⟨k, d, fun i => z0 (U i), j, fun i => ⟨?_, rfl⟩, hn, hj, fun i w => ?_⟩
  · have hai := ha i
    rw [par_z0, WeilDeligneTheory.parameterOfCharacter] at hai
    obtain ⟨c, -, hc⟩ := Multiset.mem_map.1 hai
    exact (WeilDeligneDictionary.pIrr WeilDeligneDictionary.flat x M (d i) (U i)).2 ⟨c.1, c.2, by rw [hU i, ← hc]; rfl⟩
  · have := (hr i).2 w
    rwa [Pi.zero_apply, WeilDeligneDictionary.WeilDeligneTempered.nrm_zero, one_smul] at this

theorem sum_ex {k : ℕ} {d : Fin k → ℕ} (V : ∀ i, WD x (d i)) :
    ∃ (S : WD x (∑ i, d i)) (j : ∀ i, Matrix (Fin (∑ i, d i)) (Fin (d i)) ℂ), Dec S V j := by
  obtain ⟨S, hn, j, hj, hr⟩ := WeilDeligneDictionary.exSum x (Fin k) d V 0
  exact ⟨S, j, hn, hj, fun i w => by
    have := (hr i).2 w
    rwa [Pi.zero_apply, WeilDeligneDictionary.WeilDeligneTempered.nrm_zero, one_smul] at this⟩

end ArtinGaloisProofs.WeilDeligneDecomposition
