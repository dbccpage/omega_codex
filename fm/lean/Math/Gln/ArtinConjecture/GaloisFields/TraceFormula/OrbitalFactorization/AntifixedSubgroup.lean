import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.FactorizationMeasure
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Involution
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitMeasureSplitting
open NumberField IsDedekindDomain MeasureTheory ArtinGalois.PW
open scoped Classical

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem singleAdele_fst_eq_zero (w : RamanujanSelberg.Pl k) (a : w.adicCompletion k) : (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w a).1 = 0 := rfl

theorem singleAdele_snd_apply_self₂ (w : RamanujanSelberg.Pl k) (a : w.adicCompletion k) : (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w a).2 w = a :=
  RestrictedProduct.single_eq_same _ w a

theorem singleAdele_snd_eq_zero_of_ne (w u : RamanujanSelberg.Pl k) (hu : u ≠ w) (a : w.adicCompletion k) : (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w a).2 u = 0 :=
  RestrictedProduct.single_eq_of_ne _ a hu

theorem singleAdele_add₂ (w : RamanujanSelberg.Pl k) (a b : w.adicCompletion k) :
    ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (a + b) = ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w a + ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w b := by
  refine Prod.ext (by show (0 : InfiniteAdeleRing k) = 0 + 0; rw [add_zero]) ?_
  apply RestrictedProduct.ext
  intro u
  show (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (a + b)).2 u = (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w a).2 u + (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w b).2 u
  by_cases hu : u = w
  · subst hu; simp only [singleAdele_snd_apply_self₂]
  · simp only [singleAdele_snd_eq_zero_of_ne w u hu, add_zero]

theorem cont_fs (w : RamanujanSelberg.Pl k) :
    Continuous (fun y : w.adicCompletion k => RestrictedProduct.single (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w y) := by
  have hle : (Filter.cofinite : Filter (RamanujanSelberg.Pl k)) ≤ Filter.principal ({w}ᶜ) :=
    Filter.le_principal_iff.2 (Set.finite_singleton w).compl_mem_cofinite
  let sP : w.adicCompletion k → RestrictedProduct (fun v : RamanujanSelberg.Pl k => v.adicCompletion k)
      (fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) (Filter.principal ({w}ᶜ)) :=
    fun y => ⟨Pi.single w y, Filter.eventually_principal.2 fun v hv => by
      rw [Pi.single_eq_of_ne hv]; exact zero_mem _⟩
  have hc : Continuous sP := by
    refine RestrictedProduct.continuous_rng_of_principal_iff_forall.2 fun v => ?_
    by_cases hv : v = w
    · subst hv
      convert continuous_id using 1
      funext y
      exact Pi.single_eq_same (M := fun u : RamanujanSelberg.Pl k => u.adicCompletion k) v y
    · convert continuous_const (y := (0 : v.adicCompletion k)) using 1
      funext y
      exact Pi.single_eq_of_ne (M := fun u : RamanujanSelberg.Pl k => u.adicCompletion k) hv y
  have e : (fun y : w.adicCompletion k => RestrictedProduct.single (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w y) =
      RestrictedProduct.inclusion _ _ hle ∘ sP := by
    funext y
    apply RestrictedProduct.ext
    intro v
    by_cases hv : v = w
    · subst hv
      exact (RestrictedProduct.single_eq_same _ v y).trans
        (Pi.single_eq_same (M := fun u : RamanujanSelberg.Pl k => u.adicCompletion k) v y).symm
    · exact (RestrictedProduct.single_eq_of_ne _ y hv).trans
        (Pi.single_eq_of_ne (M := fun u : RamanujanSelberg.Pl k => u.adicCompletion k) hv y).symm
  rw [e]
  exact (RestrictedProduct.continuous_inclusion hle).comp hc

theorem continuous_singleAdele₂ (w : RamanujanSelberg.Pl k) : Continuous (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (k := k) w) :=
  continuous_const.prodMk (cont_fs w)

theorem eq_singleAdele_of_vanish_off (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k) (h1 : x.1 = 0) (h2 : ∀ u, u ≠ w → x.2 u = 0) :
    x = ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (x.2 w) := by
  refine Prod.ext h1 ?_
  apply RestrictedProduct.ext
  intro u
  show x.2 u = (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (x.2 w)).2 u
  by_cases hu : u = w
  · subst hu; rw [singleAdele_snd_apply_self₂]
  · rw [singleAdele_snd_eq_zero_of_ne w u hu, h2 u hu]


section conj
variable (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c)
include hc

theorem c_fin (x : RamanujanSelberg.Ad k) (hx : x.1 = 0) : (c x).1 = 0 := by
  have e : x = ArtinGaloisProofs.a12_conj.eF * x := by
    refine Prod.ext ?_ ?_
    · show x.1 = 0 * x.1; rw [hx, mul_zero]
    · show x.2 = 1 * x.2; rw [one_mul]
  rw [e, map_mul]
  change (c ArtinGaloisProofs.a12_conj.eF).1 * (c x).1 = 0
  rw [ArtinGaloisProofs.a12_conj.map_finiteIdempotent_fst c hc, zero_mul]

theorem c_supp (w : RamanujanSelberg.Pl k) (a : w.adicCompletion k) (u : RamanujanSelberg.Pl k) (hu : u ≠ conjOf w) :
    (c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w a)).2 u = 0 := by
  have h1 := ArtinGaloisProofs.a12_conj.c_norm c hc (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w a) u
  have h2 : conjOf u ≠ w := by
    intro h; apply hu; rw [← h, ArtinGaloisProofs.g1true.conjOf_conjOf]
  rw [singleAdele_snd_eq_zero_of_ne w _ h2, norm_zero] at h1
  exact norm_eq_zero.1 h1

theorem conj_single_eq_single_conjOf (w : RamanujanSelberg.Pl k) (a : w.adicCompletion k) :
    c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w a) = ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf w) ((c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w a)).2 (conjOf w)) :=
  eq_singleAdele_of_vanish_off _ _ (c_fin c hc _ rfl) (c_supp c hc w a)

end conj

def AmG (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) : AddSubgroup (RamanujanSelberg.Ad k) where
  carrier := {x | c x = -x}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *; rw [map_add, ha, hb, neg_add]
  zero_mem' := by simp
  neg_mem' {a} ha := by
    simp only [Set.mem_setOf_eq] at *; rw [map_neg, ha]

theorem Am_eq (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) : ArtinGalois.SliceCentralCharacter.AntiInvariantAdeles c = AmG c := AddSubgroup.closure_eq (AmG c)

theorem mem_Am (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (x : RamanujanSelberg.Ad k) : x ∈ ArtinGalois.SliceCentralCharacter.AntiInvariantAdeles c ↔ c x = -x := by
  rw [Am_eq]; rfl

theorem Am_closed (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) : IsClosed (ArtinGalois.SliceCentralCharacter.AntiInvariantAdeles c : Set (RamanujanSelberg.Ad k)) := by
  have : (ArtinGalois.SliceCentralCharacter.AntiInvariantAdeles c : Set (RamanujanSelberg.Ad k)) = {x | c x = -x} := by ext x; exact mem_Am c x
  rw [this]; exact isClosed_eq hc.1 continuous_neg

end ArtinGaloisProofs.SplitOrbitMeasureSplitting
