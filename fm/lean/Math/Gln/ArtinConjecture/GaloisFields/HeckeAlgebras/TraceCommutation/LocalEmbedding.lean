import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.TraceCommutation.SymmetricOperators
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.DegreeOnePlaces
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.LocalElements
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.Compatibility
import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.DegreeOnePlaces
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceMapHeckeCommute
open ArtinGalois.Fam ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f44
open DworkFamily.St (Fld Qb Zb)

variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B}

abbrev LocalGLAtPlace (D : ArtinGalois.Fam.Datum B) (w : RamanujanSelberg.Pl D.K) : Type := GL (Fin D.N) (w.adicCompletion D.K)

theorem th_th {w : RamanujanSelberg.Pl D.K} (g : LocalGLAtPlace D w) : inverseTransposeHom₄ (inverseTransposeHom₄ g) = g := by
  apply Units.ext
  rw [ArtinGaloisProofs.AuxiliaryPlaceOperator.th_val, ← map_inv, ArtinGaloisProofs.AuxiliaryPlaceOperator.th_val, inv_inv, Matrix.transpose_transpose]

def tau (D : ArtinGalois.Fam.Datum B) (w : RamanujanSelberg.Pl D.K) : LocalGLAtPlace D w →* LocalGLAtPlace D w :=
  if Str D w then MonoidHom.id _ else inverseTransposeHom₄

theorem tau_tau {w : RamanujanSelberg.Pl D.K} (g : LocalGLAtPlace D w) : tau D w (tau D w g) = g := by
  unfold tau; split_ifs
  · rfl
  · exact th_th g

def localToAdelicEmbedding (D : ArtinGalois.Fam.Datum B) (w : RamanujanSelberg.Pl D.K) : LocalGLAtPlace D w →* FiniteAdelicGL₁₁ D :=
  MonoidHom.mk' (fun a => (ArtinGalois.Fam.locEx_holds B D w a).choose) fun a b => by
    have ha := (ArtinGalois.Fam.locEx_holds B D w a).choose_spec
    have hb := (ArtinGalois.Fam.locEx_holds B D w b).choose_spec
    have hab := (ArtinGalois.Fam.locEx_holds B D w (a * b)).choose_spec
    refine ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq D fun w' => ?_
    rw [map_mul]
    by_cases h : w' = w
    · subst h
      exact Units.ext (by rw [hab.1, Units.val_mul, Units.val_mul, ha.1, hb.1])
    · rw [hab.2 w' h, ha.2 w' h, hb.2 w' h, one_mul]

theorem localComponent_placeInclusion {w : RamanujanSelberg.Pl D.K} (a : LocalGLAtPlace D w) : atW D w (localToAdelicEmbedding D w a) = a :=
  Units.ext (ArtinGalois.Fam.locEx_holds B D w a).choose_spec.1

theorem localComponent_placeInclusion_of_ne {w w' : RamanujanSelberg.Pl D.K} (h : w' ≠ w) (a : LocalGLAtPlace D w) : atW D w' (localToAdelicEmbedding D w a) = 1 :=
  (ArtinGalois.Fam.locEx_holds B D w a).choose_spec.2 w' h

def transportedLocalEmbedding₂ (D : ArtinGalois.Fam.Datum B) (w : RamanujanSelberg.Pl D.K) : G (LocalCorrespondence.lf w) D.N →* FiniteAdelicGL₁₁ D := (localToAdelicEmbedding D w).comp (tau D w)

theorem localComponent_localEmbedding₂ {w : RamanujanSelberg.Pl D.K} (a : G (LocalCorrespondence.lf w) D.N) : atW D w (transportedLocalEmbedding₂ D w a) = tau D w a := localComponent_placeInclusion _

theorem localComponent_localEmbedding_of_ne₄ {w w' : RamanujanSelberg.Pl D.K} (h : w' ≠ w) (a : G (LocalCorrespondence.lf w) D.N) : atW D w' (transportedLocalEmbedding₂ D w a) = 1 :=
  localComponent_placeInclusion_of_ne h _

theorem commute_localEmbedding₂ {w : RamanujanSelberg.Pl D.K} (a : G (LocalCorrespondence.lf w) D.N) {v : FiniteAdelicGL₁₁ D} (hv : atW D w v = 1) : Commute (transportedLocalEmbedding₂ D w a) v := by
  refine ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq D fun w' => ?_
  rw [map_mul, map_mul]
  by_cases h : w' = w
  · subst h; rw [hv, mul_one, one_mul]
  · rw [localComponent_localEmbedding_of_ne₄ h, mul_one, one_mul]

theorem le_exp_iff (a : WithZero (Multiplicative ℤ)) : a ≤ WithZero.exp (-((1 : ℕ) : ℤ)) ↔ a < 1 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, a = WithZero.exp k := ⟨WithZero.log a, (WithZero.exp_log h).symm⟩
    rw [← WithZero.exp_zero, WithZero.exp_le_exp, WithZero.exp_lt_exp]
    omega

theorem tau_mem {w : RamanujanSelberg.Pl D.K} (g : G (LocalCorrespondence.lf w) D.N) :
    tau D w g ∈ BlockCongruenceSubgroup D w (B.b + 1) 1 ↔ g ∈ J1g (x := LocalCorrespondence.lf w) (n := D.N) (B.b + 1) := by
  have hj : g ∈ J1g (x := LocalCorrespondence.lf w) (n := D.N) (B.b + 1) ↔
      ((∀ p q, Valued.v (g.val p q) ≤ 1) ∧ ∀ p q, Valued.v ((g⁻¹).val p q) ≤ 1) ∧
        ∀ p q : Fin D.N, B.b + 1 ≤ p.val → q.val < B.b + 1 → Valued.v (g.val p q) < 1 := by
    rw [mem_parahoricSubgroup, mem_integralGL_iff_entries]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩
  by_cases hs : Str D w
  · have e : tau D w g = g := by unfold tau; rw [if_pos hs]; rfl
    rw [e, hj]
    exact ⟨fun h => ⟨h.1, fun p q hp hq => (le_exp_iff _).1 (h.2 p q (by rw [if_pos hs]; exact ⟨hp, hq⟩))⟩,
      fun h => ⟨h.1, fun p q hpq => by
        rw [if_pos hs] at hpq; exact (le_exp_iff _).2 (h.2 p q hpq.1 hpq.2)⟩⟩
  · have e : tau D w g = inverseTransposeHom₄ g := by unfold tau; rw [if_neg hs]
    have v1 : ∀ p q, (inverseTransposeHom₄ g : LocalGLAtPlace D w).val p q = (g⁻¹).val q p := fun p q => by
      rw [ArtinGaloisProofs.AuxiliaryPlaceOperator.th_val]; rfl
    have v2 : ∀ p q, ((inverseTransposeHom₄ g : LocalGLAtPlace D w)⁻¹).val p q = g.val q p := fun p q => by
      rw [← map_inv, ArtinGaloisProofs.AuxiliaryPlaceOperator.th_val, inv_inv]; rfl
    rw [e]
    have hlow : g ∈ J1g (x := LocalCorrespondence.lf w) (n := D.N) (B.b + 1) →
        ∀ p q : Fin D.N, B.b + 1 ≤ p.val → q.val < B.b + 1 → Valued.v ((g⁻¹).val p q) < 1 := fun h =>
      (mem_parahoricSubgroup.1 ((J1g _).inv_mem h)).2.2
    constructor
    · intro h
      have hi : g⁻¹ ∈ J1g (x := LocalCorrespondence.lf w) (n := D.N) (B.b + 1) := by
        refine mem_parahoricSubgroup.2 ⟨mem_integralGL_iff_entries.2 ⟨fun p q => ?_, fun p q => ?_⟩, fun p q => ?_, fun p q hp hq => ?_⟩
        · rw [← v1]; exact h.1.1 q p
        · rw [inv_inv, ← v2]; exact h.1.2 q p
        · rw [← v1]; exact h.1.1 q p
        · rw [← v1]; exact (le_exp_iff _).1 (h.2 q p (by rw [if_neg hs]; exact ⟨hq, hp⟩))
      simpa using (J1g _).inv_mem hi
    · intro h
      obtain ⟨⟨a, b⟩, -⟩ := hj.1 h
      refine ⟨⟨fun p q => by rw [v1]; exact b q p, fun p q => by rw [v2]; exact a q p⟩, fun p q hpq => ?_⟩
      rw [if_neg hs] at hpq
      rw [v1]
      exact (le_exp_iff _).2 (hlow h q p hpq.2 hpq.1)

theorem ex_unif {n : ℕ} {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) :
    ∃ (j : Fin D.r) (_ : PlaceLiesAbove w (D.q j n)) (e : (D.q j n).adicCompletion D.F →+* w.adicCompletion D.K),
      (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w x) ∧
      ∃ ϖ : (LocalCorrespondence.lf w).Kˣ, RamanujanSelberg.Unif (LocalCorrespondence.lf w).v ϖ ∧ (ϖ : (LocalCorrespondence.lf w).K) = e (D.unif j n) := by
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above hw
  have hov := hj
  obtain ⟨P, hP, hPK, hPF⟩ := hj
  haveI := hP
  obtain ⟨-, ⟨e, he⟩, hval⟩ := ArtinGaloisProofs.F13_zero.deg_one D.hFK P hPK hPF (D.q_splitsCompletely j n P hP hPF)
  have hv : Valued.v (e.f (D.unif j n)) = WithZero.exp (-1 : ℤ) := (hval e he _).trans (D.hunif j n)
  have hne : e.f (D.unif j n) ≠ 0 := fun h0 => by
    rw [h0, Valuation.map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  exact ⟨j, hov, e.f, fun x => he x, Units.mk0 _ hne, hv, rfl⟩

theorem isLoc_lp {w : RamanujanSelberg.Pl D.K} (k : ℕ) (ϖ : (LocalCorrespondence.lf w).Kˣ) :
    IsLocAt D w (Matrix.diagonal fun j' : Fin D.N => if j'.val < k then
      (if Str D w then (ϖ : (LocalCorrespondence.lf w).K) else (ϖ : (LocalCorrespondence.lf w).K)⁻¹) else 1)
      (transportedLocalEmbedding₂ D w (ArtinGalois.CyclicBaseChangeInputs.lp k ϖ : G (LocalCorrespondence.lf w) D.N)) := by
  refine ⟨?_, fun w' h => localComponent_localEmbedding_of_ne₄ h _⟩
  rw [localComponent_localEmbedding₂]
  have hv : ((ArtinGalois.CyclicBaseChangeInputs.lp k ϖ : G (LocalCorrespondence.lf w) D.N) : LocalGLAtPlace D w).val =
      Matrix.diagonal fun j' : Fin D.N => if j'.val < k then (ϖ : (LocalCorrespondence.lf w).K) else 1 := by
    rw [lp_eq]
    unfold te vec
    show Matrix.diagonal _ = _
    refine congrArg Matrix.diagonal (funext fun a => ?_)
    by_cases h : a.val < k <;> simp [mem_low, h]
  by_cases hs : Str D w
  · unfold tau
    simp only [if_pos hs]
    exact hv
  · unfold tau
    simp only [if_neg hs]
    rw [ArtinGaloisProofs.AuxiliaryPlaceOperator.th_diag _ _ (fun a => by split_ifs <;> simp) hv]
    refine congrArg Matrix.diagonal (funext fun a => ?_)
    split_ifs <;> simp

end ArtinGaloisProofs.TraceMapHeckeCommute
