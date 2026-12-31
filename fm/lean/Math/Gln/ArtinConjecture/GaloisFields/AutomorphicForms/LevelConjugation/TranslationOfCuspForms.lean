import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.HeckeModuleForm
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelConjugation₂
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B)

def inFin (x : FiniteAdeleRing (𝓞 D.K) D.K) : RamanujanSelberg.Ad D.K := (0, x)

def finG : FiniteAdelicGL₁₁ D →* RamanujanSelberg.G D.K D.N := RamanujanSelberg.emb
  { toFun := fun x => (0, x)
    map_zero' := rfl
    map_add' := fun x y => Prod.ext (add_zero _).symm rfl
    map_mul' := fun x y => Prod.ext (mul_zero _).symm rfl }

theorem finitePartLift_val_apply (u : FiniteAdelicGL₁₁ D) (a b : Fin D.N) : (finG D u).val a b =
    (1 : Matrix (Fin D.N) (Fin D.N) (RamanujanSelberg.Ad D.K)) a b + inFin D ((u.val - 1) a b) := rfl

theorem jFin_val (v : RamanujanSelberg.Pl D.K) (k : GL (Fin D.N) (v.adicCompletion D.K)) (a b : Fin D.N) : (RamanujanSelberg.finitePlaceEmbedding v k).val a b =
    (1 : Matrix (Fin D.N) (Fin D.N) (RamanujanSelberg.Ad D.K)) a b +
      inFin D (RestrictedProduct.single (fun w : RamanujanSelberg.Pl D.K => w.adicCompletionIntegers D.K) v ((k.val - 1) a b)) := rfl

theorem isFinPart_finitePartLift (u : FiniteAdelicGL₁₁ D) : IsFinPartA D u (finG D u) := by
  intro a b
  rw [finitePartLift_val_apply]
  show ((1 : Matrix (Fin D.N) (Fin D.N) (RamanujanSelberg.Ad D.K)) a b).1 + 0 = _ ∧
    ((1 : Matrix (Fin D.N) (Fin D.N) (RamanujanSelberg.Ad D.K)) a b).2 + (u.val - 1) a b = _
  rw [add_zero, Matrix.sub_apply]
  by_cases h : a = b
  · subst h
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq, if_pos rfl]
    exact ⟨rfl, add_sub_cancel _ _⟩
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h, if_neg h]
    exact ⟨rfl, (zero_add _).trans (sub_zero _)⟩

theorem fin_uniq {u : FiniteAdelicGL₁₁ D} {h h' : RamanujanSelberg.G D.K D.N} (e : IsFinPartA D u h) (e' : IsFinPartA D u h') : h = h' :=
  Units.ext (Matrix.ext fun a b => Prod.ext ((e a b).1.trans (e' a b).1.symm) ((e a b).2.trans (e' a b).2.symm))

theorem jFin_isFin (v : RamanujanSelberg.Pl D.K) (k : GL (Fin D.N) (v.adicCompletion D.K)) :
    ∃ u : FiniteAdelicGL₁₁ D, RamanujanSelberg.finitePlaceEmbedding v k = finG D u ∧ ∀ w, w ≠ v → ArithmeticGroupCohomology.localComponentGL w u = 1 := by
  refine ⟨Matrix.GeneralLinearGroup.map (RingHom.snd _ _) (RamanujanSelberg.finitePlaceEmbedding v k), fin_uniq D ?_ (isFinPart_finitePartLift D _), fun w hw => ?_⟩
  · intro a b
    refine ⟨?_, rfl⟩
    rw [jFin_val]
    show ((1 : Matrix (Fin D.N) (Fin D.N) (RamanujanSelberg.Ad D.K)) a b).1 + 0 = _
    rw [add_zero]
    by_cases h : a = b
    · subst h; rw [Matrix.one_apply_eq, if_pos rfl]; rfl
    · rw [Matrix.one_apply_ne h, if_neg h]; rfl
  · refine Units.ext (Matrix.ext fun a b => ?_)
    show ((RamanujanSelberg.finitePlaceEmbedding v k).val a b).2 w = (1 : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) a b
    rw [jFin_val]
    show ((1 : Matrix (Fin D.N) (Fin D.N) (RamanujanSelberg.Ad D.K)) a b).2 w + RestrictedProduct.single (fun u : RamanujanSelberg.Pl D.K => u.adicCompletionIntegers D.K) v ((k.val - 1) a b) w = _
    rw [RestrictedProduct.single_eq_of_ne _ _ hw, add_zero]
    by_cases h : a = b
    · subst h; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]; rfl
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h]; rfl

theorem cusp_right {φ : RamanujanSelberg.G D.K D.N → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) (h : RamanujanSelberg.G D.K D.N) :
    RamanujanSelberg.IsCuspForm fun g => φ (g * h) where
  cont := hφ.cont.comp (continuous_id.mul continuous_const)
  inv γ g := by simp only [mul_assoc]; exact hφ.inv γ _
  cen z := by
    obtain ⟨c, hc⟩ := hφ.cen z
    exact ⟨c, fun g => by simp only [mul_assoc]; exact hc _⟩
  bdd := by
    obtain ⟨C, hC⟩ := hφ.bdd
    exact ⟨C, fun g => hC _⟩
  cusp i i0 i1 μ _ E hE g := by simp only [mul_assoc]; exact hφ.cusp i i0 i1 μ E hE (g * h)
  ne := fun e => hφ.ne (funext fun g => by simpa using congrFun e (g * h⁻¹))

theorem sat_right {v : RamanujanSelberg.Pl D.K} {ψ : RamanujanSelberg.G D.K D.N → ℂ} {a : Multiset ℂ} (h : RamanujanSelberg.G D.K D.N)
    (hc : ∀ k, RamanujanSelberg.finitePlaceEmbedding v k * h = h * RamanujanSelberg.finitePlaceEmbedding v k) (hs : RamanujanSelberg.Sat v ψ a) : RamanujanSelberg.Sat v (fun g => ψ (g * h)) a := by
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨h1, fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · show ψ (g * RamanujanSelberg.finitePlaceEmbedding v k * h) = ψ (g * h)
    rw [mul_assoc, hc, ← mul_assoc, h2 k hk]
  · refine Eq.trans (finsum_congr fun q => finsum_congr fun _ => ?_) (h3 ϖ hϖ i hi (g * h))
    show ψ (g * RamanujanSelberg.finitePlaceEmbedding v q.out * h) = ψ (g * h * RamanujanSelberg.finitePlaceEmbedding v q.out)
    rw [mul_assoc, hc, ← mul_assoc]

theorem right_stability (S : Set (RamanujanSelberg.Pl D.K)) (hS : S.Finite) (φ : RamanujanSelberg.G D.K D.N → ℂ) (g : FiniteAdelicGL₁₁ D)
    (hg : ∀ w ∉ S, ArithmeticGroupCohomology.localComponentGL w g = 1) (hext : ∀ x y : FiniteAdelicGL₁₁ D, (∀ w, ArithmeticGroupCohomology.localComponentGL w x = ArithmeticGroupCohomology.localComponentGL w y) → x = y)
    {ψ : RamanujanSelberg.G D.K D.N → ℂ} (hψ : ψ ∈ SatakeSpan φ) : (fun x => ψ (x * finG D g)) ∈ SatakeSpan φ := by
  induction hψ using Submodule.span_induction with
  | mem ψ h =>
    obtain ⟨hs, hc, he⟩ := h
    refine Submodule.subset_span ⟨hs, cusp_right D hc _, ?_⟩
    filter_upwards [he, hS.compl_mem_cofinite] with v hv hvS a ha
    refine sat_right D _ (fun k => ?_) (hv a ha)
    obtain ⟨u, hu, hu1⟩ := jFin_isFin D v k
    rw [hu, ← map_mul, ← map_mul]
    refine congrArg _ (hext _ _ fun w => ?_)
    rw [map_mul, map_mul]
    by_cases e : w = v
    · subst e; rw [hg w hvS, one_mul, mul_one]
    · rw [hu1 w e, one_mul, mul_one]
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx
end ArtinGaloisProofs.LevelConjugation₂
