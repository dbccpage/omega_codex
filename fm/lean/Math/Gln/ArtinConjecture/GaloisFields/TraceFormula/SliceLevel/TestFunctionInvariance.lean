import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.BasePoint
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St
open NumberField.InfinitePlace.Completion

variable {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {N r : ℕ}

def rho (w : InfinitePlace k) : RamanujanSelberg.Ad k →+* ℂ :=
  (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).toRingHom.comp
    ((Pi.evalRingHom (fun v : InfinitePlace k => v.Completion) w).comp (RingHom.fst _ _))

theorem archComponent_eq_map (w : InfinitePlace k) (s : RamanujanSelberg.G k N) : cI w s = s.val.map (rho w) := rfl

theorem archComponent_mul (w : InfinitePlace k) (x y : RamanujanSelberg.G k N) : cI w (x * y) = cI w x * cI w y := by
  rw [archComponent_eq_map, archComponent_eq_map, archComponent_eq_map, Units.val_mul, Matrix.map_mul]

theorem archComponent_eq_one_of_finite (w : InfinitePlace k) (A : RamanujanSelberg.G k N) (hA : ∀ i j, (A.val i j).1 = if i = j then 1 else 0) :
    cI w A = 1 := by
  ext i j
  have hrho : ∀ x : RamanujanSelberg.Ad k, rho w x = ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) (x.1 w) :=
    fun _ => rfl
  rw [archComponent_eq_map, map_apply, one_apply, hrho, hA]
  split_ifs
  · exact map_one _
  · exact map_zero _

theorem one_fst (i j : Fin N) : (((1 : RamanujanSelberg.G k N).val i j).1) = if i = j then 1 else 0 := by
  rw [Units.val_one, one_apply]; split_ifs <;> rfl

theorem archComponent_inv_eq_one (w : InfinitePlace k) (A : RamanujanSelberg.G k N) (h : cI w A = 1) : cI w A⁻¹ = 1 := by
  have e := archComponent_mul w A⁻¹ A
  rw [inv_mul_cancel, h, mul_one, archComponent_eq_one_of_finite w 1 one_fst] at e
  exact e.symm

theorem c_fst (hc0 : ∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (g.c x).1 = 0) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj g.c) {e : RamanujanSelberg.Ad k} (d : Prop)
    [Decidable d] (he : e.1 = if d then 1 else 0) : (g.c e).1 = if d then 1 else 0 := by
  have hd : g.c (if d then 1 else 0) = if d then 1 else 0 := by split_ifs <;> simp
  have hd1 : ((if d then 1 else 0 : RamanujanSelberg.Ad k)).1 = if d then 1 else 0 := by split_ifs <;> rfl
  have hsub : ∀ a b : RamanujanSelberg.Ad k, (a - b).1 = a.1 - b.1 := fun _ _ => rfl
  have h0 : (e - if d then 1 else 0).1 = 0 := by
    rw [hsub, he, hd1, sub_self]
  have := hc0 _ h0
  rw [map_sub, hd, hsub, sub_eq_zero, hd1] at this
  exact this

theorem Mb_fst_eq_ite (p : RamanujanSelberg.G k r) (hp : ∀ a b, (p.val a b).1 = if a = b then 1 else 0) (i j : Fin N) :
    (UpperLeftBlockMatrix N r p.val i j).1 = if i = j then 1 else 0 := by
  by_cases h : i.val < r ∧ j.val < r
  · rw [Mb_apply_of_lt _ h.1 h.2, hp]
    by_cases e : i = j
    · subst e; simp
    · rw [if_neg (fun e' => e (Fin.ext (by simpa using congrArg Fin.val e'))), if_neg e]
  · rw [Mb_apply_of_not_lt _ h]; split_ifs <;> rfl

theorem archComponent_act_of_finite (hc0 : ∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (g.c x).1 = 0) (hrN : r ≤ N) (w : InfinitePlace k) (s : RamanujanSelberg.G k N)
    (p : RamanujanSelberg.G k r) (hp : ∀ a b, (p.val a b).1 = if a = b then 1 else 0) : cI w (g.act s (emb N r p)) = cI w s := by
  have hE : ∀ i j, ((emb N r p).val i j).1 = if i = j then 1 else 0 := by
    intro i j; rw [emb_def, unitOfMatrix_val _ (isUnit_Mb hrN _)]; exact Mb_fst_eq_ite p hp i j
  have h1 : cI w (emb N r p) = 1 := archComponent_eq_one_of_finite w _ hE
  have h2 : cI w (g.bar (emb N r p)) = 1 := archComponent_eq_one_of_finite w _ (fun i j => c_fst hc0 g.hc (i = j) (hE i j))
  unfold GlobalChoices.act
  rw [archComponent_mul, archComponent_mul, archComponent_inv_eq_one w _ h1, h2, one_mul, mul_one]

theorem Phi_inv {k' L K : Fld} [NumberField K] [NumberField L] {hS : ArtinGalois.FieldTowers.Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : ArtinGalois.FieldTowers.Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {κ : ℕ} {O : ℝ}
    (S : Sys T Tw n gc g κ O) (hc0 : ∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (g.c x).1 = 0) (i : ArtinGalois.PW.Fam Tw)
    (hrN : r ≤ 2 * n + 1) (p : RamanujanSelberg.G k r) (hp : ∀ a b, (p.val a b).1 = if a = b then 1 else 0)
    (hf : ∀ s, g.InAdelicSymmetricSpace s → S.Φf i 0 (g.act s (emb _ r p)) = S.Φf i 0 s) (s : RamanujanSelberg.G k (2 * n + 1)) (hs : g.InAdelicSymmetricSpace s) :
    S.Φ i 0 (g.act s (emb _ r p)) = S.Φ i 0 s := by
  unfold Sys.Φ
  simp only [Pi.mul_apply]
  rw [hf s hs]
  congr 1
  obtain ⟨x, Φ', v, hΦ, -⟩ := S.arch
  rw [hΦ, hΦ]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [archComponent_act_of_finite hc0 hrN w s p hp]

end ArtinGaloisProofs.SliceLevelBound
