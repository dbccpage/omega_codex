import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace EnlargedCoefficientRing
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l}

theorem integers_mono₄ (h : E ≤ E') : OE E ≤ OE E' := fun _ hx => mem_coefficientRing_iff.2 ⟨h (mem_coefficientRing_iff.1 hx).1, (mem_coefficientRing_iff.1 hx).2⟩
def oh (h : E ≤ E') : OE E →+* OE E' := Subring.inclusion (integers_mono₄ h)
def gg (h : E ≤ E') (q N : ℕ) : PolarisedDeformation.DiamondGroupRing E q N →+* PolarisedDeformation.DiamondGroupRing E' q N := AddMonoidAlgebra.mapRingHom _ (oh h)

theorem gg_single_eq_single_oh (h : E ≤ E') (q N : ℕ) (d : Fin q → ZMod (l ^ N)) (c : OE E) :
    gg h q N (AddMonoidAlgebra.single d c) = AddMonoidAlgebra.single d (oh h c) := by
  simp [gg]
theorem gg_algebraMap (h : E ≤ E') (q N : ℕ) (o : OE E) :
    gg h q N (algebraMap _ _ o) = algebraMap _ _ (oh h o) := by
  simp [AddMonoidAlgebra.coe_algebraMap, gg_single_eq_single_oh]
theorem aug_single (q N : ℕ) (d : Fin q → ZMod (l ^ N)) (c : OE E') :
    PolarisedDeformation.aug E' q N (AddMonoidAlgebra.single d c) = c := by
  simp [PolarisedDeformation.aug, AddMonoidAlgebra.lift_single]

theorem aug_alg (q N : ℕ) (o : OE E') : PolarisedDeformation.aug E' q N (algebraMap _ _ o) = o := (PolarisedDeformation.aug E' q N).commutes o

theorem retr_ex (h : E ≤ E') (fd' : FiniteDimensional ℚ_[l] E') :
    ∃ r : OE E' →+ OE E, r 1 = 1 ∧ ∀ c y, r (oh h c * y) = c * r y := by
  have fd : FiniteDimensional ℚ_[l] E :=
    .of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion h).injective
  let : Algebra (OE E) (OE E') := (oh h).toAlgebra
  have := complO fd (a := l) (by simpa using l_ne) norm_natCast_coefficientRing_lt_one
  have := complO fd' (a := algebraMap (OE E) (OE E') l) (by simpa using l_ne) (by simpa using norm_l)
  obtain ⟨s, hs⟩ := net fd' (norm_pos_iff.2 (l_ne (l := l)))
  have : Module.Finite (OE E) (OE E') := LocalLiftingRing.A.fin_of (l : OE E) (Submodule.span _ s) ⟨s, rfl⟩ fun b =>
    (hs b).imp fun t h =>  ⟨Submodule.subset_span h.1, Ideal.mem_span_singleton.2
      (dvd_of_norm (by simpa using l_ne) (by simpa using h.2.le))⟩
  have := DworkFamily.StableLatticeBoundedMonoid.pid E fd
  have : Module.IsTorsionFree (OE E) (OE E') := .of_smul_eq_zero fun a b h => by
    have h' : (a : Ql l) * (b : Ql l) = 0 := congrArg Subtype.val h
    exact (mul_eq_zero.1 h').imp Subtype.ext Subtype.ext
  have : Module.Free (OE E) (OE E') := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis (OE E) (OE E')
  have : ∃ i, ¬ ‖(b.repr 1 i : Ql l)‖ < 1 := by
    by_contra hc
    push Not at hc
    have e := b.sum_repr 1
    have : (1 : OE E') ∈ maximalIdeal (OE E') := by
      rw [← e]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (mem_lam.2 (hc i))
    exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal _).ne_top this
  obtain ⟨i, hi⟩ := this
  obtain ⟨u, hu⟩ := unit_iff.2 hi
  refine ⟨(((u⁻¹ : (OE E)ˣ) : OE E) • b.coord i).toAddMonoidHom, ?_, fun c y => ?_⟩
  · show ((u⁻¹ : (OE E)ˣ) : OE E) • b.repr 1 i = 1
    rw [← hu]; simp
  · have : oh h c * y = c • y := rfl
    rw [this]
    show ((u⁻¹ : (OE E)ˣ) : OE E) • b.coord i (c • y) = c * (((u⁻¹ : (OE E)ˣ) : OE E) • b.coord i y)
    rw [map_smul]; simp only [smul_eq_mul]; ring

def jd (h : E ≤ E') (q N m : ℕ) : Ideal (PolarisedDeformation.DiamondGroupRing E' q N) := Ideal.map (gg h q N) (DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m)
abbrev LL (h : E ≤ E') (q N m : ℕ) : Type := PolarisedDeformation.DiamondGroupRing E' q N ⧸ jd h q N m

theorem l_pow_mem (h : E ≤ E') (q N m : ℕ) : (l : PolarisedDeformation.DiamondGroupRing E' q N) ^ m ∈ jd h q N m := by
  have a : (l : PolarisedDeformation.DiamondGroupRing E q N) ∈ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) :=
    Ideal.subset_span ⟨(l : OE E), norm_natCast_coefficientRing_lt_one, by simp⟩
  have := Ideal.mem_map_of_mem (gg h q N) (Ideal.pow_mem_pow a m)
  simpa [jd] using this
theorem l_zero (h : E ≤ E') (q N m : ℕ) : (l : LL h q N m) ^ m = 0 := by
  have := Ideal.Quotient.eq_zero_iff_mem.2 (l_pow_mem h q N m)
  simpa using this

def coefficientRingHom (h : E ≤ E') (q N m : ℕ) : Aco E' q N m →+* LL h q N m :=
  AdjoinRoot.lift (Ideal.Quotient.mk _) 1 (by
    have := l_zero h q N m
    simp [Polynomial.eval₂_finsetSum, this])
def lamHom (h : E ≤ E') (q N m : ℕ) : GroupRingModPower E q N m →+* LL h q N m :=
  Ideal.quotientMap _ (gg h q N) Ideal.le_comap_map

def eHom (h : E ≤ E') (q N : ℕ) {m : ℕ} (hm : 0 < m) : LL h q N m →+* kl l :=
  Ideal.Quotient.lift _ ((rs E').comp (PolarisedDeformation.aug E' q N : _ →+* OE E')) (by
    have : jd h q N m ≤ RingHom.ker ((rs E').comp (PolarisedDeformation.aug E' q N : _ →+* OE E')) := by
      refine Ideal.map_le_iff_le_comap.2 ((Ideal.pow_le_self hm.ne').trans ?_)
      refine Ideal.span_le.2 ?_
      rintro _ ⟨o, ho, rfl⟩
      show (rs E').comp (PolarisedDeformation.aug E' q N : _ →+* OE E') (gg h q N (algebraMap _ _ o)) = 0
      rw [gg_algebraMap]
      show rs E' (PolarisedDeformation.aug E' q N (algebraMap _ _ (oh h o))) = 0
      rw [aug_alg]
      exact residue_eq_zero_iff_norm_lt_one₃.2 ho
    exact fun a ha => this ha)

theorem nil_l {A : Type} [CommRing A] {m : ℕ} (N : ℕ) (hl : (l : A) ^ m = 0) (t : A) (ht : t ^ l ^ N = 1) :
    IsNilpotent (t - 1) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : l.Prime) (t - 1) 1 N
  have e : (t - 1) ^ l ^ N = -(l * ((t - 1) * r)) := by
    rw [sub_add_cancel, ht, one_pow] at hr
    linear_combination -hr
  refine ⟨l ^ N * m, ?_⟩
  rw [pow_mul, e, neg_pow, mul_pow, hl]; simp

theorem nil_sub (h : E ≤ E') (q N m : ℕ) (s : PolarisedDeformation.DiamondGroupRing E' q N) :
    Ideal.Quotient.mk (jd h q N m) s - Ideal.Quotient.mk _ (algebraMap _ _ (PolarisedDeformation.aug E' q N s)) ∈
      nilradical (LL h q N m) := by
  induction s using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have := add_mem ha hb
    simp only [map_add]
    convert this using 1
    ring
  | single d c =>
    have e : (AddMonoidAlgebra.single d c : PolarisedDeformation.DiamondGroupRing E' q N) =
        algebraMap _ _ c * AddMonoidAlgebra.single d 1 := by
      simp [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.single_mul_single]
    have hd : (AddMonoidAlgebra.single d 1 : PolarisedDeformation.DiamondGroupRing E' q N) ^ l ^ N = 1 := by
      rw [AddMonoidAlgebra.single_pow, one_pow]
      have : (l ^ N) • d = 0 := by
        funext i
        simp
      rw [this]; rfl
    have hn := nil_l N (l_zero h q N m) (Ideal.Quotient.mk (jd h q N m) (AddMonoidAlgebra.single d 1))
      (by rw [← map_pow, hd, map_one])
    rw [aug_single, e, map_mul]
    have := Ideal.mul_mem_left _ (Ideal.Quotient.mk (jd h q N m) (algebraMap _ _ c)) (mem_nilradical.2 hn)
    convert this using 1
    ring

theorem pow_kill {A : Type} [CommRing A] {a c b : A} {k m : ℕ} (e : a ^ k = c * b) (hc : c ^ m = 0) :
    a ^ (k * m) = 0 := by
  rw [pow_mul, e, mul_pow, hc, zero_mul]

theorem nil_o (h : E ≤ E') (q N m : ℕ) (o : OE E') (ho : ‖(o : Ql l)‖ < 1) :
    (Ideal.Quotient.mk (jd h q N m) (algebraMap _ _ o) : LL h q N m) ∈ nilradical (LL h q N m) := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (l_ne (l := l))) ho
  obtain ⟨u, hu⟩ : (l : OE E') ∣ o ^ k := dvd_of_norm (by simpa using l_ne) (by simpa using hk.le)
  have e : (Ideal.Quotient.mk (jd h q N m) (algebraMap _ _ o) : LL h q N m) ^ k =
      l * Ideal.Quotient.mk (jd h q N m) (algebraMap _ _ u) := by
    rw [← map_pow, ← map_pow, hu, map_mul, map_mul, map_natCast, map_natCast]
  exact mem_nilradical.2 ⟨k * m, pow_kill (A := LL h q N m) e (l_zero h q N m)⟩

theorem nil_all (h : E ≤ E') (q N : ℕ) {m : ℕ} (hm : 0 < m) (x : LL h q N m) (hx : eHom h q N hm x = 0) :
    IsNilpotent x := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h2 : ‖(PolarisedDeformation.aug E' q N s : Ql l)‖ < 1 := residue_eq_zero_iff_norm_lt_one₃.1 hx
  have := add_mem (nil_sub h q N m s) (nil_o h q N m _ h2)
  rw [sub_add_cancel] at this
  exact mem_nilradical.1 this

theorem finite_integers_quotient_span_singleton (fd' : FiniteDimensional ℚ_[l] E') (a : OE E') (ha : (a : Ql l) ≠ 0) :
    Finite (OE E' ⧸ Ideal.span {a}) := by
  obtain ⟨T, hT⟩ := net fd' (norm_pos_iff.2 ha)
  refine Finite.of_surjective (fun t : T => Ideal.Quotient.mk (Ideal.span {a}) t.1) fun x => ?_
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨t, ht, h⟩ := hT o
  exact ⟨⟨t, ht⟩, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (dvd_of_norm ha h.le))).symm⟩

theorem fin_mod {R B : Type} [CommRing R] [CommRing B] [Algebra R B] [Module.Finite R B] (a : R)
    [Finite (R ⧸ Ideal.span {a})] (h : algebraMap R B a = 0) : Finite B := by
  let : Algebra (R ⧸ Ideal.span {a}) B := (Ideal.Quotient.lift _ (algebraMap R B) fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hx
    simp [h]).toAlgebra
  have : IsScalarTower R (R ⧸ Ideal.span {a}) B := .of_algebraMap_eq fun _ => rfl
  have := Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {a}) B
  exact Module.finite_of_finite (R ⧸ Ideal.span {a})

theorem fin_L (h : E ≤ E') (fd' : FiniteDimensional ℚ_[l] E') (q N m : ℕ) : Finite (LL h q N m) := by
  have := finite_integers_quotient_span_singleton fd' ((l : OE E') ^ m) (by simpa using pow_ne_zero m (l_ne (l := l)))
  have : NeZero (l ^ N) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have e : PolarisedDeformation.DiamondGroupRing E' q N ≃ₗ[OE E'] ((Fin q → ZMod (l ^ N)) →₀ OE E') := AddMonoidAlgebra.coeffLinearEquiv (OE E')
  have : Module.Finite (OE E') (PolarisedDeformation.DiamondGroupRing E' q N) := .equiv e.symm
  have : Module.Finite (OE E') (LL h q N m) :=
    .of_surjective (Ideal.Quotient.mkₐ (OE E') (jd h q N m)).toLinearMap (Ideal.Quotient.mkₐ_surjective (OE E') (jd h q N m))
  refine fin_mod ((l : OE E') ^ m) ?_
  have := l_zero h q N m
  simpa using this
end EnlargedCoefficientRing
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace EnlargedCoefficientRing
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l}

def groupRingCoefficientMap (r : OE E' →+ OE E) (q N : ℕ) : PolarisedDeformation.DiamondGroupRing E' q N →+ PolarisedDeformation.DiamondGroupRing E q N where
  toFun := AddMonoidAlgebra.map r
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _

theorem groupRingCoefficientMap_single (r : OE E' →+ OE E) (q N : ℕ) (d : Fin q → ZMod (l ^ N)) (c : OE E') :
    groupRingCoefficientMap r q N (AddMonoidAlgebra.single d c) = AddMonoidAlgebra.single d (r c) :=
  AddMonoidAlgebra.map_single ..

theorem groupRingCoefficientMap_mul (h : E ≤ E') {r : OE E' →+ OE E} (hr : ∀ c y, r (oh h c * y) = c * r y) (q N : ℕ)
    (a : PolarisedDeformation.DiamondGroupRing E q N) (y : PolarisedDeformation.DiamondGroupRing E' q N) : groupRingCoefficientMap r q N (gg h q N a * y) = a * groupRingCoefficientMap r q N y := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | single d c =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [mul_add, map_add, ha, hb]
    | single e f =>
      rw [gg_single_eq_single_oh, AddMonoidAlgebra.single_mul_single, groupRingCoefficientMap_single, groupRingCoefficientMap_single,
        AddMonoidAlgebra.single_mul_single, hr]

theorem groupRingCoefficientMap_mem_pow (h : E ≤ E') {r : OE E' →+ OE E} (hr : ∀ c y, r (oh h c * y) = c * r y) (q N m : ℕ)
    {y : PolarisedDeformation.DiamondGroupRing E' q N} (hy : y ∈ jd h q N m) : groupRingCoefficientMap r q N y ∈ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m := by
  have key : ∀ z, groupRingCoefficientMap r q N (z * y) ∈ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m := by
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      intro z
      rw [mul_comm, groupRingCoefficientMap_mul h hr]
      exact Ideal.mul_mem_right _ _ ha
    | zero => simp
    | add a b _ _ ha hb =>
      intro z
      rw [mul_add, map_add]
      exact add_mem (ha z) (hb z)
    | smul c a _ ha =>
      intro z
      rw [smul_eq_mul, ← mul_assoc]
      exact ha _
  simpa using key 1

def pFun (r : OE E' →+ OE E) (h : E ≤ E') (q N m : ℕ) (x : LL h q N m) : GroupRingModPower E q N m :=
  Ideal.Quotient.mk _ (groupRingCoefficientMap r q N (Function.surjInv Ideal.Quotient.mk_surjective x))

theorem p_mk (h : E ≤ E') {r : OE E' →+ OE E} (hr : ∀ c y, r (oh h c * y) = c * r y) (q N m : ℕ)
    (y : PolarisedDeformation.DiamondGroupRing E' q N) : pFun r h q N m (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (groupRingCoefficientMap r q N y) := by
  refine Ideal.Quotient.eq.2 ?_
  rw [← map_sub]
  refine groupRingCoefficientMap_mem_pow h hr q N m (Ideal.Quotient.eq.1 ?_)
  exact Function.surjInv_eq Ideal.Quotient.mk_surjective _

theorem lam_mk (h : E ≤ E') (q N m : ℕ) (a : PolarisedDeformation.DiamondGroupRing E q N) :
    lamHom h q N m (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (gg h q N a) :=
  Ideal.quotientMap_mk

def coefOf (h : E ≤ E') (q N : ℕ) {m : ℕ} (hm : 0 < m) : Coef E E' q N m where
  L := LL h q N m
  cr := inferInstance
  aA := (coefficientRingHom h q N m).toAlgebra
  aL := (lamHom h q N m).toAlgebra
  e := eHom h q N hm
  g := gg h q N

theorem redS_coefOf_eq_mk (h : E ≤ E') (q N : ℕ) {m : ℕ} (hm : 0 < m) (s : PolarisedDeformation.DiamondGroupRing E' q N) :
    groupRingToCoefficients E' q N m (coefOf h q N hm).L s = (Ideal.Quotient.mk (jd h q N m) s : LL h q N m) := by
  show coefficientRingHom h q N m (AdjoinRoot.of _ s) = _
  unfold coefficientRingHom
  rw [AdjoinRoot.lift_of]

theorem aug_groupRing_inclusion (h : E ≤ E') (q N : ℕ) (s : PolarisedDeformation.DiamondGroupRing E q N) :
    ((PolarisedDeformation.aug E' q N (gg h q N s) : OE E') : Ql l) = PolarisedDeformation.aug E q N s := by
  induction s using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Subring.coe_add, ha, hb]
  | single d c => rw [gg_single_eq_single_oh, aug_single, aug_single]; rfl

theorem exists_linear_retraction_lamHom (h : E ≤ E') (fd' : FiniteDimensional ℚ_[l] E') (q N m : ℕ) :
    ∃ p : LL h q N m →+ GroupRingModPower E q N m, (∀ a x, p (lamHom h q N m a * x) = a * p x) ∧
      ∀ x, p (lamHom h q N m x) = x := by
  obtain ⟨r, r1, hr⟩ := retr_ex h fd'
  have gaugeClass_mul_right_invariant : ∀ a : PolarisedDeformation.DiamondGroupRing E q N, groupRingCoefficientMap r q N (gg h q N a) = a := fun a => by
    have := groupRingCoefficientMap_mul h hr q N a 1
    have e : groupRingCoefficientMap r q N 1 = 1 := by
      rw [AddMonoidAlgebra.one_def, groupRingCoefficientMap_single, r1]
      exact AddMonoidAlgebra.one_def.symm
    simpa [e] using this
  refine ⟨AddMonoidHom.mk' (pFun r h q N m) fun x y => ?_, fun a x => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, p_mk h hr, p_mk h hr, p_mk h hr, map_add, map_add]
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    show pFun r h q N m _ = _ * pFun r h q N m _
    rw [lam_mk, ← map_mul, p_mk h hr, p_mk h hr, groupRingCoefficientMap_mul h hr, map_mul]
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    show pFun r h q N m _ = _
    rw [lam_mk, p_mk h hr, gaugeClass_mul_right_invariant]

theorem retr_L (h : E ≤ E') (fd' : FiniteDimensional ℚ_[l] E') (q N : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ p : (coefOf h q N hm).L →ₗ[GroupRingModPower E q N m] GroupRingModPower E q N m, ∀ x, p (algebraMap _ (coefOf h q N hm).L x) = x := by
  obtain ⟨p, h1, h2⟩ := exists_linear_retraction_lamHom h fd' q N m
  exact ⟨{ toFun := p, map_add' := p.map_add, map_smul' := fun a x => h1 a x }, h2⟩

theorem coefOf_ok (h : E ≤ E') (fd' : FiniteDimensional ℚ_[l] E') (q N : ℕ) {m : ℕ} (hm : 0 < m) :
    (coefOf h q N hm).Ok where
  fin := fin_L h fd' q N m
  onto := fun x => by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (I := jd h q N m) x
    exact ⟨s, (redS_coefOf_eq_mk h q N hm s).trans hs⟩
  root := by
    show coefficientRingHom h q N m (AdjoinRoot.root _) = 1
    unfold coefficientRingHom
    rw [AdjoinRoot.lift_root]
  retr := retr_L h fd' q N hm
  nil := nil_all h q N hm
  comp := fun s => (lam_mk h q N m s).trans (redS_coefOf_eq_mk h q N hm _).symm
  res := fun s => by
    rw [redS_coefOf_eq_mk]
    rfl
  oo := fun o o' e => by
    have : oh h o = o' := Subtype.ext e
    show gg h q N _ = _
    rw [gg_algebraMap, this]
  aug := aug_groupRing_inclusion h q N
  pow := l_zero h q N m
end EnlargedCoefficientRing
end ArithmeticGroupCohomology
end
end
section
namespace ArithmeticGroupCohomology
theorem lamEx : LamEx := fun _ _ _ _ q N _ h fd' hm => ⟨EnlargedCoefficientRing.coefOf h q N hm, EnlargedCoefficientRing.coefOf_ok h fd' q N hm⟩
end ArithmeticGroupCohomology
end
