import Gln.GaussianModel.AllRanks.GeneratingSeries.ContinuousLinearMaps
import Gln.GaussianModel.AllRanks.Zeros.AdmissibleFunction
import Gln.GaussianModel.AllRanks.Chart.Sheets

noncomputable section

namespace Grand.Series

open Limit 𝔸 Matrix Tube
open Test (slide cellPoint)
open Zero (pullTest cellSum divide level_pullTest)
open scoped Classical

variable {n k M M' M'' : ℕ} {Ψ Φ : Test (Fin n × Fin k) ℂ}

def atCell (Ψ : Test (Fin n × Fin k) ℂ) (v : Matrix (Fin n) (Fin k) ℝ) (t : Matrix (Fin n) (Fin k) (ZMod (M ^ 2))) : ℂ :=
  Ψ.slice (cellPoint (M : ℚ)⁻¹ fun p => t p.1 p.2) (WithLp.toLp 2 fun p => v p.1 p.2)

def pnt (M : ℕ) (v : Matrix (Fin n) (Fin k) ℝ) (z : Matrix (Fin n) (Fin k) Zhat) : Matrix (Fin n) (Fin k) 𝔸 := of fun i c => (v i c, (M : ℚ)⁻¹ • (z i c).1)

theorem pnt_mul_joinGL (v : Matrix (Fin n) (Fin k) ℝ) (z g u) : pnt M v z * (joinGL g (.map Zhat.subtype u)).1 = pnt M (v * g.1) (z * u.1) := by
  ext i c
  · exact Prod.fst_sum
  · simp [pnt, Matrix.mul_apply, joinGL, Prod.snd_sum, Finset.smul_sum]

variable [NeZero M] [NeZero M'] [NeZero M''] (d : Datum n (.sym M))

theorem mat_pnt_eq_atCell (l : Ψ.level ∣ M) (v z) : Ψ.mat (pnt M v z) = atCell Ψ v (z.map (Window.sym M).residue) :=
  congr($(Zero.slice_over l fun p => z p.1 p.2) (WithLp.toLp 2 fun p => v p.1 p.2))

theorem eq_of_mat_pnt_eq (l : Ψ.level ∣ M) (l' : Φ.level ∣ M) (e : ∀ v z, Ψ.mat (pnt M v z) = Φ.mat (pnt M v z)) : Ψ = Φ := Test.ext fun x => by
  change Ψ.slice (finite x) (real x) = Φ.slice (finite x) (real x)
  by_cases m : finite x ∈ lattice _ (M : ℚ)⁻¹
  · obtain ⟨z, q⟩ := Zero.exists_over.1 m
    exact q ▸ e (of fun i c => real x (i, c)) (of fun i c => z (i, c))
  · rw [Zero.slice_of_notMem l m, Zero.slice_of_notMem l' m]

theorem pullTest_mat_pnt_eq_sum (Ψ : Test (Fin n × Fin k) ℂ) (v z) :
    (pullTest d Ψ).mat (pnt M v z) = ∑ a : Fin k → d.tors, atCell Ψ v (d.cell * z.map (Window.sym M).residue + of fun i c => (a c).1 i) :=
  congr($(Zero.slice_pullTest d Ψ fun p => z p.1 p.2) (WithLp.toLp 2 fun p => v p.1 p.2)).trans (by rw [cellSum, _root_.sum_apply]; rfl)

theorem pull_slide (l : Ψ.level ∣ M) {γ} (h : finiteGL γ ∈ integralGL _) : pullTest d (slide 1 γ Ψ) = slide 1 γ (pullTest d Ψ) := by
  refine eq_of_mat_pnt_eq (level_pullTest d _) (level_integral h (level_pullTest d _)) fun v z => ?_
  have l' := level_integral h l
  obtain ⟨g, u, rfl⟩ : ∃ g u, joinGL g (.map Zhat.subtype u) = γ := ⟨realGL γ, h.imp fun u e => by rw [e, joinGL_parts]⟩
  let r : GL (Fin k) (ZMod (M ^ 2)) := .map (Window.sym M).residue u
  have one (t : Matrix (Fin n) (Fin k) (ZMod (M ^ 2))) : atCell (slide 1 (joinGL g (.map Zhat.subtype u)) Ψ) v t = atCell Ψ (v * g.1) (t * r.1) := by
    obtain ⟨z, rfl⟩ : ∃ z : Matrix _ _ Zhat, z.map (Window.sym M).residue = t := ⟨t.map (·.val), 
      Matrix.ext fun i c => (map_natCast (Window.sym M).residue _).trans (ZMod.natCast_zmod_val (t i c))⟩
    rw [← mat_pnt_eq_atCell l', Test.mat_slide, Units.val_one, Matrix.one_mul, pnt_mul_joinGL, mat_pnt_eq_atCell l, Matrix.map_mul]; rfl
  rw [Test.mat_slide, Units.val_one, Matrix.one_mul, pnt_mul_joinGL, pullTest_mat_pnt_eq_sum, pullTest_mat_pnt_eq_sum]
  let f (a : Fin k → d.tors) : Fin k → d.tors := fun c => ∑ j, (r.1 j c).val • a j
  have eq (a) : (of fun i c => (f a c).1 i) = (of fun i c => (a c).1 i) * r.1 := by
    ext; simp only [f, of_apply, Matrix.mul_apply, AddSubgroup.val_finsetSum, Finset.sum_apply, AddSubgroup.coe_nsmul, Pi.smul_apply]; simp [mul_comm]
  refine Fintype.sum_bijective f (Finite.injective_iff_bijective.1 fun a b e => ?_) _ _ fun a => ?_
  · have := congr($((eq a).symm.trans (e ▸ eq b)) * r⁻¹.1)
    simp only [Matrix.mul_assoc, r.mul_inv, Matrix.mul_one] at this
    ext c i; exact congr($this i c)
  · rw [one, eq, Matrix.add_mul, Matrix.mul_assoc, Matrix.map_mul]; rfl

theorem linear_pull : IsLinearMap ℂ (pullTest (k := k) d) := by
  refine ⟨fun Φ Ψ => eq_of_mat_pnt_eq (level_pullTest d _) (Test.level_add_dvd (level_pullTest d _) (level_pullTest d _)) fun v z => ?_,
    fun c Ψ => eq_of_mat_pnt_eq (level_pullTest d _) ((Test.level_smul_dvd _ _).trans (level_pullTest d _)) fun v z => ?_⟩
  · exact (pullTest_mat_pnt_eq_sum ..).trans (Finset.sum_add_distrib.trans congr($(pullTest_mat_pnt_eq_sum d Φ v z) + $(pullTest_mat_pnt_eq_sum d Ψ v z)).symm)
  · exact (pullTest_mat_pnt_eq_sum ..).trans (congr(c * $(pullTest_mat_pnt_eq_sum d Ψ v z)).trans (Finset.mul_sum ..)).symm

def leftGL : GL (Fin n) Zhat →* GL (Fin n) 𝔸 := .mk' (fun l => joinGL 1 (.map Zhat.subtype l)) fun _ _ => by rw [joinGL_mul, map_mul, mul_one]

theorem level_left (h : Ψ.level ∣ M) (l) : (slide (leftGL l) 1 Ψ).level ∣ M := by
  simpa using (within_one (γ := leftGL l) ⟨l, rfl⟩).level_slide (within_one (γ := 1) (by simp)) h

def IsLift {N : Window} (U : Chart n N) (l : GL (Fin n) Zhat) : Prop := U.datum = .clean (.map N.residue l)

theorem exists_isLift {N : Window} {U : Chart n N} (h : U.datum.Clean) : ∃ l, IsLift U l :=
  h.exists_eq.elim fun u e => (Zero.exists_liftGL u).imp fun l q => e.trans (by rw [q])

theorem IsLift.base {N N' : Window} {U : Chart n N} {U' : Chart n N'} {l} (h : IsLift U' l) (s : U'.IsSheet U) : IsLift U l := by
  rw [IsLift, s.datum, h]
  exact Datum.ext rfl (Matrix.ext fun _ _ => s.divides.reduce_residue _)

variable {U : Chart n (.sym M)} {U' : Chart n (.sym M')} {l : GL (Fin n) Zhat}

theorem IsLift.pull (h : IsLift U l) (v : Ψ.level ∣ M) : pullTest U.datum Ψ = slide (leftGL l) 1 Ψ := by rw [h]; exact Zero.pullTest_clean v l

def chartTestFunction (U : Chart n (.sym M)) (Ψ : Test (Fin n × Fin k) ℂ) : Test (Fin n × Fin k) ℂ := pullTest ⟨⊥, U.datum.cell⁻¹⟩ Ψ

theorem level_chartTestFunction (U : Chart n (.sym M)) (Ψ : Test (Fin n × Fin k) ℂ) : (chartTestFunction U Ψ).level ∣ M := level_pullTest _ _

theorem IsLift.sheet (h : IsLift U l) (v : Ψ.level ∣ M) : chartTestFunction U Ψ = slide (leftGL l⁻¹) 1 Ψ := by
  rw [chartTestFunction, h, Datum.clean_cell, ← coe_units_inv, ← map_inv]; exact Zero.pullTest_clean v l⁻¹

theorem pull_chartTestFunction (h : U.datum.Clean) (v : Ψ.level ∣ M) : pullTest U.datum (chartTestFunction U Ψ) = Ψ := by
  obtain ⟨l, e⟩ := exists_isLift h
  rw [e.pull (level_chartTestFunction U Ψ), e.sheet v]; simp [slide_slide]

theorem pull_sheet (s : U'.IsSheet U) (v : Ψ.level ∣ M) : pullTest U'.datum Ψ = pullTest U.datum Ψ :=
  (exists_isLift s.clean).elim fun _ e => (e.pull (v.trans s.divides.den)).trans ((e.base s).pull v).symm

theorem chartTestFunction_sheet (s : U'.IsSheet U) (v : Ψ.level ∣ M) : chartTestFunction U' Ψ = chartTestFunction U Ψ :=
  (exists_isLift s.clean).elim fun _ e => (e.sheet (v.trans s.divides.den)).trans ((e.base s).sheet v).symm

theorem chartTestFunction_slide (s : U'.IsSheet U) (v : Ψ.level ∣ M) {γ} (v' : (slide 1 γ (pullTest U.datum Ψ)).level ∣ M') :
    chartTestFunction U' (slide 1 γ (pullTest U.datum Ψ)) = slide 1 γ Ψ := by
  obtain ⟨l, e⟩ := exists_isLift s.clean
  rw [e.sheet v', (e.base s).pull v]; simp [slide_slide]

theorem sum_sheets_sheets {A : Type} [AddCommMonoid A] (a : M ∣ M') (b : M' ∣ M'') (U : Chart n (.sym M)) (f : Chart n (.sym M'') → A) :
    ∑ U' ∈ U.sheets (.sym M'), ∑ U'' ∈ U'.sheets (.sym M''), f U'' = ∑ U'' ∈ U.sheets (.sym M''), f U'' := by
  rw [← Finset.sum_biUnion fun U₁ _ U₂ _ ne => Finset.disjoint_left.2 fun V u v => ne <|
    have u := Chart.mem_sheets.1 u; have v := Chart.mem_sheets.1 v; Chart.ext (u.box.symm.trans v.box) (u.datum.trans v.datum.symm)]
  congr with V
  simp only [Finset.mem_biUnion, Chart.mem_sheets]
  refine ⟨fun ⟨_, u, v⟩ => v.trans u, fun s => ⟨⟨U.box, ⟨⊥, V.datum.cell.map (divides_sym b).reduce⟩,
    U.three_le.trans (Nat.le_of_dvd (NeZero.pos _) (divides_sym a).size)⟩, ⟨divides_sym a, rfl, ⟨rfl, s.clean.2.map (divides_sym b).reduce.mapMatrix⟩,
      s.datum.trans (Datum.ext rfl (Matrix.ext fun i j => ?_))⟩, divides_sym b, s.box, s.clean, rfl⟩⟩
  exact congr($(RingHom.ext_zmod s.divides.reduce ((divides_sym a).reduce.comp (divides_sym b).reduce)) _)

end Grand.Series
