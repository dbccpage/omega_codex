import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.EvaluationDensity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.EulerPolynomials
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.F10_one
open ArtinGalois.Fam ArtinGalois.Fam.F10_one Filter Topology Polynomial NumberField
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
open scoped Classical

section maps
set_option linter.unusedSectionVars false
variable {O G G' : Type} [CommRing O] [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  (φ : G →* G') (hφ : Continuous φ)

theorem iwasawaAlgebraMap_algebraMap₂ (o : O) : iwasawaAlgebraMap (RingHom.id O) φ hφ (algebraMap O _ o) = algebraMap O _ o := by
  simp [iwasawaAlgebraMap]

theorem iwasawaAlgebraMap_of₃ (g : G) : iwasawaAlgebraMap (RingHom.id O) φ hφ (ArtinSoluble.Iwasawa.of O g) = ArtinSoluble.Iwasawa.of O (φ g) := by
  simp [iwasawaAlgebraMap]; rfl

theorem proj_iwasawaAlgebraMap (U : OpenSubgroup G) (V : OpenSubgroup G') (h : ∀ g ∈ U, φ g ∈ V) (x : ArtinSoluble.Iwasawa O G) :
    ArtinSoluble.Iwasawa.proj V (iwasawaAlgebraMap (RingHom.id O) φ hφ x) =
      ArtinSoluble.Iwasawa.levelMap O (⟨φ, hφ⟩ : G →ₜ* G') U V h (ArtinSoluble.Iwasawa.proj U x) := by
  show ArtinSoluble.Iwasawa.proj V (ArtinSoluble.Iwasawa.push O ⟨φ, hφ⟩ (ArtinSoluble.Iwasawa.mapCoeff G (RingHom.id O) x)) = _
  rw [ArtinSoluble.Iwasawa.proj_push _ U V h, ArtinSoluble.Iwasawa.proj_mapCoeff]
  congr 1
  induction ArtinSoluble.Iwasawa.proj U x using ArtinSoluble.Iwasawa.Level.induction <;> simp_all

theorem ultralimit_iwasawaAlgebraMap {p : ℕ} {x : ℕ → ArtinSoluble.Iwasawa O G} {y : ArtinSoluble.Iwasawa O G} (hx : IsIwasawaUltralimit p x y) :
    IsIwasawaUltralimit p (fun n => iwasawaAlgebraMap (RingHom.id O) φ hφ (x n)) (iwasawaAlgebraMap (RingHom.id O) φ hφ y) := by
  intro V k
  let U : OpenSubgroup G := V.comap φ hφ
  filter_upwards [hx U k] with n hn
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 hn
  rw [← map_sub, proj_iwasawaAlgebraMap φ hφ U V (fun _ hg => hg), hz, map_mul, map_pow, map_natCast]
  exact Ideal.mem_span_singleton.2 (Dvd.intro _ rfl)

theorem iwasawaAlgebraMap_comp_apply {H : Type} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] (ψ : G' →* H) (hψ : Continuous ψ)
    (x : ArtinSoluble.Iwasawa O G) :
    iwasawaAlgebraMap (RingHom.id O) ψ hψ (iwasawaAlgebraMap (RingHom.id O) φ hφ x) = iwasawaAlgebraMap (RingHom.id O) (ψ.comp φ) (hψ.comp hφ) x := by
  refine ArtinSoluble.Iwasawa.ext fun W => ?_
  let V : OpenSubgroup G' := W.comap ψ hψ
  let U : OpenSubgroup G := V.comap φ hφ
  have h1 : ∀ g ∈ V, (⟨ψ, hψ⟩ : G' →ₜ* H) g ∈ W := fun _ h => h
  have h2 : ∀ g ∈ U, (⟨φ, hφ⟩ : G →ₜ* G') g ∈ V := fun _ h => h
  have h3 : ∀ g ∈ U, (⟨ψ.comp φ, hψ.comp hφ⟩ : G →ₜ* H) g ∈ W := fun _ h => h
  rw [proj_iwasawaAlgebraMap ψ hψ V W h1, proj_iwasawaAlgebraMap φ hφ U V h2, proj_iwasawaAlgebraMap (ψ.comp φ) (hψ.comp hφ) U W h3]
  induction ArtinSoluble.Iwasawa.proj U x using ArtinSoluble.Iwasawa.Level.induction with
  | single g a => rw [ArtinSoluble.Iwasawa.levelMap_single, ArtinSoluble.Iwasawa.levelMap_single, ArtinSoluble.Iwasawa.levelMap_single]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end maps

variable {B : Base} {D : Datum B} {A : F0 D} {c : Coef B} {η : A.Wax →* (Ql B.p)ˣ} {e : A.AxisIwasawaAlgebra c →+* Ql B.p}

def frob (w : RamanujanSelberg.Pl D.K) : AbsGaloisRat := (ArtinGaloisProofs.F8E_7a.exists_lies (K := D.K) w).choose_spec.choose

theorem frob_spec (w : RamanujanSelberg.Pl D.K) : ∃ P, Lies P w ∧ IsFrob D.K P (frob w) :=
  ⟨_, (ArtinGaloisProofs.F8E_7a.exists_lies (K := D.K) w).choose_spec.choose_spec⟩

theorem coeff_ev (hv : A.ValIn c) (he : A.EvI η e) {g : AbsGaloisRat} (hg : g ∈ Gal D.K) (i : ℕ) :
    e ((A.InducedAxisMatrix c g).charpolyRev.coeff i) = (A.Pol η g).coeff i := by
  rw [F0.Pol, ← ArtinGaloisProofs.DescentMatchAlmostAll.induced_axis_map_eq_indRep A c hv he hg, ← Polynomial.coeff_map]
  congr 1
  (first | simpa using (ArtinGaloisProofs.DescentMatchAlmostAll.map_charpolyRev e _) | exact_mod_cast (ArtinGaloisProofs.DescentMatchAlmostAll.map_charpolyRev e _) | (convert (ArtinGaloisProofs.DescentMatchAlmostAll.map_charpolyRev e _) using 1 <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (apply (ArtinGaloisProofs.DescentMatchAlmostAll.map_charpolyRev e _) <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | exact fun _ => (ArtinGaloisProofs.DescentMatchAlmostAll.map_charpolyRev e _) | exact ((ArtinGaloisProofs.DescentMatchAlmostAll.map_charpolyRev e _) :) | exact (ArtinGaloisProofs.DescentMatchAlmostAll.map_charpolyRev e _).symm)

variable (A c) in
def val (w : RamanujanSelberg.Pl D.K) (i : ℕ) : A.AxisIwasawaAlgebra c :=
  (-1) ^ i * ((Ideal.absNorm w.asIdeal : ℕ) : A.AxisIwasawaAlgebra c) ^ (i * (B.p - i) / 2) * (A.InducedAxisMatrix c (frob w)⁻¹).charpolyRev.coeff i

theorem val_top_unit (hv : A.ValIn c) (w : RamanujanSelberg.Pl D.K) : IsUnit (val A c w B.p) := by
  obtain ⟨P, -, hf⟩ := frob_spec w
  have h := ArtinGaloisProofs.DescentMatchAlmostAll.det_unit A c hv (inv_mem hf.1)
  have hd : (A.InducedAxisMatrix c (frob w)⁻¹).charpolyRev.coeff B.p = (-1) ^ B.p * (A.InducedAxisMatrix c (frob w)⁻¹).det := by
    simpa using ArtinGaloisProofs.DescentMatchAlmostAll.coeff_charpolyRev_card (A.InducedAxisMatrix c (frob w)⁻¹)
  rw [val, hd, Nat.sub_self, Nat.mul_zero, Nat.zero_div, pow_zero, mul_one]
  exact (isUnit_one.neg.pow _).mul ((isUnit_one.neg.pow _).mul h)

def sN (j : WeightGroup D →* A.Wax) (hj : Continuous j) (n : ℕ) : LevelWeightDiamondAlgebra D c n →+* A.AxisIwasawaAlgebra c :=
  MonoidAlgebra.liftNCRingHom (iwasawaAlgebraMap (RingHom.id c.O) j hj) (1 : DiamondGroupModPow D n →* A.AxisIwasawaAlgebra c) fun _ _ => .all _ _

def tN (hv : A.ValIn c) (j : WeightGroup D →* A.Wax) (hj : Continuous j) (n : ℕ) : AbstractLevelHeckeAlgebra D c n →+* A.AxisIwasawaAlgebra c :=
  Ideal.Quotient.lift (heckeRelationIdeal D c n)
    (MvPolynomial.eval₂Hom (sN j hj n)
      (Sum.elim (fun x : PlaceOutsideLevel D n × Fin D.N => val A c x.1.1 (x.2.val + 1)) (fun w => Ring.inverse (val A c w.1 B.p))))
    (by
      intro a ha
      refine RingHom.mem_ker.1 ((Ideal.span_le.2 ?_ : heckeRelationIdeal D c n ≤ RingHom.ker _) ha)
      rintro _ ⟨w, rfl⟩
      have hl : (lastIndex₂ D).val + 1 = B.p := Nat.succ_pred_eq_of_pos B.fp.out.pos
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X',
        Sum.elim_inl, Sum.elim_inr, hl, Ring.mul_inverse_cancel _ (val_top_unit hv w.1), sub_self])

theorem tN_hecke_eq_val (hv : A.ValIn c) (j : WeightGroup D →* A.Wax) (hj : Continuous j) (n : ℕ) (w : PlaceOutsideLevel D n) (i : ℕ)
    (h0 : 0 < i) (hi : i ≤ D.N) : tN hv j hj n (T D c n w i) = val A c w.1 i := by
  rw [T, dif_pos ⟨h0, hi⟩]
  show MvPolynomial.eval₂Hom _ _ (MvPolynomial.X _) = _
  rw [MvPolynomial.eval₂Hom_X', Sum.elim_inl]
  congr 1
  show i - 1 + 1 = i
  omega

theorem tN_algebraMap_eq_sN (hv : A.ValIn c) (j : WeightGroup D →* A.Wax) (hj : Continuous j) (n : ℕ) (s : LevelWeightDiamondAlgebra D c n) :
    tN hv j hj n (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) = sN j hj n s := by
  show MvPolynomial.eval₂Hom _ _ (MvPolynomial.C s) = _
  rw [MvPolynomial.eval₂Hom_C]

theorem hp_coeff (a : Multiset ℂ) (i : ℕ) : (hp B a).coeff i = (-1) ^ i * B.iC.symm (a.esymm i) := by
  have h : hp B a = ((a.map B.iC.symm).map fun z => 1 - C z * X).prod := by rw [hp, Multiset.map_map]; rfl
  rw [h, ArtinGaloisProofs.F8E_7a.coeff_eulerPolynomial_eq_esymm, Multiset.esymm, Multiset.esymm, Multiset.powersetCard_map, map_multiset_sum]
  simp [Multiset.map_map, Function.comp_def, map_multiset_prod]

theorem q_nonneg (w : RamanujanSelberg.Pl D.K) : 0 ≤ RamanujanSelberg.q w := by simp [RamanujanSelberg.q]

theorem q_map (w : RamanujanSelberg.Pl D.K) : B.iC.symm ((RamanujanSelberg.q w : ℝ) : ℂ) = ((Ideal.absNorm w.asIdeal : ℕ) : Ql B.p) := by
  simp [RamanujanSelberg.q]

theorem val_ev (hv : A.ValIn c) (he : A.EvI η e) (w : RamanujanSelberg.Pl D.K) (i : ℕ)
    (a : Multiset ℂ) (polarization_condition : hp B a = A.Pol η (frob w)⁻¹) :
    e (val A c w i) = B.iC.symm ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (i * (D.N - i)) * a.esymm i) := by
  obtain ⟨P, -, hf⟩ := frob_spec w
  have hev : Even (i * (B.p - i)) := by
    have := B.hp
    rcases Nat.even_or_odd i with h | h
    · exact h.mul_right _
    · exact (Nat.Odd.sub_odd ⟨B.b, this⟩ h).mul_left _
  obtain ⟨m, hm⟩ := hev
  have hd : i * (B.p - i) / 2 = m := by omega
  have hm2 : i * (D.N - i) = 2 * m := by show i * (B.p - i) = _; omega
  rw [val, map_mul, map_mul, map_pow, map_pow, map_neg, map_one, map_natCast, coeff_ev hv he (inv_mem hf.1), ← polarization_condition,
    hd, hm2, hp_coeff, pow_mul, map_mul, map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (q_nonneg w), q_map]
  rw [mul_comm ((-1) ^ i : Ql B.p), mul_assoc, ← mul_assoc ((-1) ^ i : Ql B.p), ← mul_pow, neg_mul_neg, one_mul,
    one_pow, one_mul]

end ArtinGaloisProofs.F10_one
