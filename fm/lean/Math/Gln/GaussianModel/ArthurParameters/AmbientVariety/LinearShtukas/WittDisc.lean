import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.UnramifiedSubfield
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.RationalLattice
import Gln.GaussianModel.Ramanujan.Tube.WittVectors.SquareZero

noncomputable section

namespace ArthurParameters

open RamanujanBound Ambient TensorProduct Chevalley
open scoped PowerSeries

structure Ground where
  (F₀ F : Local)
  [ramified : Ramified F₀ F]
  k : Type
  [field : Field k]
  [closed : IsAlgClosed k]
  [algebra : Algebra F₀.𝔽 k]

namespace Ground

attribute [instance] ramified field closed algebra

variable (𝔊 : Ground) (R : Type) {S S' : Type} [CommRing R] [Algebra 𝔊.k R] [CommRing S] [Algebra 𝔊.k S] [CommRing S'] [Algebra 𝔊.k S']

abbrev r : ℕ := 𝔊.ramified.r
abbrev p : ℕ := 𝔊.F₀.p
abbrev q : ℕ := 𝔊.F₀.q

instance : CharP 𝔊.k 𝔊.p := charP_of_injective_algebraMap' 𝔊.F₀.𝔽 _

instance : NeZero 𝔊.r := ⟨fun z => by
  have := 𝔊.ramified.basis.index_nonempty
  exact (Fin.cast z this.some).elim0⟩

def ι : 𝔊.F₀.𝔽 →+* R := (algebraMap 𝔊.k R).comp (algebraMap _ _)

abbrev W : Type := Witt (𝔊.ι R)

def Δ : Type := 𝔊.W R ⊗[𝔊.F₀.O] 𝔊.F.O

instance : CommRing (𝔊.Δ R) := inferInstanceAs (CommRing (_ ⊗[_] _))
instance : Algebra (𝔊.W R) (𝔊.Δ R) := inferInstanceAs (Algebra _ (_ ⊗[_] _))
instance : Algebra 𝔊.F.O (𝔊.Δ R) := RingHom.toAlgebra (Algebra.TensorProduct.includeRight (R := 𝔊.F₀.O) (A := 𝔊.W R) (B := 𝔊.F.O)).toRingHom

def t : 𝔊.Δ R := algebraMap _ _ 𝔊.F.ϖ

def basis : Module.Basis (Fin 𝔊.r) (𝔊.W R) (𝔊.Δ R) := Algebra.TensorProduct.basis (𝔊.W R) 𝔊.ramified.basis

abbrev Trunc : Type := R⟦X⟧ ⧸ Ideal.span {(.X ^ 𝔊.r : R⟦X⟧)}

variable {𝔊 R} (a : R →ₐ[𝔊.k] S) (b : S →ₐ[𝔊.k] S') (z : 𝔊.Δ R) (w : 𝔊.W R) (c : 𝔊.F.O)

@[simp] theorem algebraMap_ϖ : algebraMap _ _ 𝔊.F.ϖ = 𝔊.t R := rfl

theorem basis_apply (i) : 𝔊.basis R i = 𝔊.t R ^ i.1 := by
  rw [t, ← map_pow, ← 𝔊.ramified.basis_apply]; exact Algebra.TensorProduct.basis_apply ..

theorem algebraMap_comm (c : 𝔊.F₀.O) : algebraMap (𝔊.W R) (𝔊.Δ R) (algebraMap _ _ c) = algebraMap 𝔊.F.O _ (algebraMap _ _ c) :=
  (Algebra.TensorProduct.includeRight (R := 𝔊.F₀.O) (A := 𝔊.W R) (B := 𝔊.F.O)).commutes c |>.symm

theorem associated_t : Associated (𝔊.t R ^ 𝔊.r) (algebraMap _ _ (Witt.ϖ (𝔊.ι R))) := by
  rw [Witt.ϖ, algebraMap_comm, t, ← map_pow]; exact 𝔊.ramified.associated.map _

def wittMapAlgHom : 𝔊.W R →ₐ[𝔊.F₀.O] 𝔊.W S := Witt.map a.toRingHom fun _ => a.commutes _

@[simp] theorem coeff_wittMapAlgHom (i) : (wittMapAlgHom a w).coeff i = a (w.coeff i) := rfl
@[simp] theorem res_wittMapAlgHom : (wittMapAlgHom a w).res = a w.res := rfl

namespace Δ

def lift (f : 𝔊.W R →ₐ[𝔊.F₀.O] 𝔊.W S) : 𝔊.Δ R →+* 𝔊.Δ S := (Algebra.TensorProduct.map f (.id 𝔊.F₀.O 𝔊.F.O)).toRingHom

variable (f : 𝔊.W R →ₐ[𝔊.F₀.O] 𝔊.W S)

theorem lift_witt : lift f (algebraMap _ _ w) = algebraMap _ _ (f w) := rfl
theorem lift_const : lift f (algebraMap _ _ c) = algebraMap _ _ c := congr($(map_one f) ⊗ₜ[𝔊.F₀.O] c)

attribute [irreducible] lift basis

theorem sum_repr : ∑ i, algebraMap _ _ ((𝔊.basis R).repr z i) * 𝔊.t R ^ i.1 = z := by
  simpa only [basis_apply, Algebra.smul_def] using (𝔊.basis R).sum_repr z

theorem repr_sum (x : Fin 𝔊.r → 𝔊.W R) (i) : (𝔊.basis R).repr (∑ i, algebraMap _ _ (x i) * 𝔊.t R ^ i.1) i = x i := by
  simpa only [basis_apply, Algebra.smul_def] using congrFun ((𝔊.basis R).repr_sum_self x) i

theorem repr_lift (i) : (𝔊.basis S).repr (lift f z) i = f ((𝔊.basis R).repr z i) := by
  conv_lhs => rw [← z.sum_repr, map_sum]; simp only [map_mul, map_pow, lift_witt, show lift f (𝔊.t R) = 𝔊.t S from lift_const ..]
  exact repr_sum ..

def digit (i : Fin 𝔊.r × ℕ) : R := ((𝔊.basis R).repr z i.1).coeff i.2

theorem digit_bijective : Function.Bijective (digit : 𝔊.Δ R → _) :=
  ⟨fun _ _ e => (𝔊.basis R).ext_elem fun i => Witt.ext (funext fun j => congr($e (i, j))),
    fun x => ⟨_, funext fun i => congr(($(repr_sum (𝔊 := 𝔊) (fun i => ⟨fun j => x (i, j)⟩) i.1)).coeff i.2)⟩⟩

theorem ext {z z' : 𝔊.Δ R} (h : ∀ i, z.digit i = z'.digit i) : z = z' := digit_bijective.1 (funext h)

@[simp] theorem digit_zero (i) : (0 : 𝔊.Δ R).digit i = 0 := by simp [digit]

def map : 𝔊.Δ R →+* 𝔊.Δ S := lift (wittMapAlgHom a)

def σ : 𝔊.Δ R →+* 𝔊.Δ R := lift Witt.σ

@[simp] theorem digit_map (i) : (map a z).digit i = a (z.digit i) := congr(($(repr_lift z (wittMapAlgHom a) i.1)).coeff i.2)
@[simp] theorem digit_σ (i) : (σ z).digit i = z.digit i ^ 𝔊.q := by simp [digit, σ, repr_lift]
@[simp] theorem map_witt : map a (algebraMap _ _ w) = algebraMap _ _ (wittMapAlgHom a w) := lift_witt ..
@[simp] theorem σ_witt : σ (algebraMap _ (𝔊.Δ R) w) = algebraMap _ _ (Witt.σ w) := lift_witt ..
@[simp] theorem map_const : map a (algebraMap _ _ c) = algebraMap _ _ c := lift_const ..
@[simp] theorem σ_const : σ (algebraMap _ (𝔊.Δ R) c) = algebraMap _ _ c := lift_const ..
@[simp] theorem map_t : map a (𝔊.t R) = 𝔊.t S := lift_const ..
@[simp] theorem σ_t : σ (𝔊.t R) = 𝔊.t R := lift_const ..
@[simp] theorem map_id : map (.id _ _) z = z := ext (by simp)
@[simp] theorem map_map : map b (map a z) = map (b.comp a) z := ext (by simp)
theorem map_σ : map a (σ z) = σ (map a z) := ext (by simp)

theorem map_injective {a : R →ₐ[𝔊.k] S} (h : Function.Injective a) : Function.Injective (map a) :=
  fun _ _ e => ext fun i => h (by simpa using congr(($e).digit i))

theorem map_surjective {a : R →ₐ[𝔊.k] S} (h : Function.Surjective a) : Function.Surjective (map a) :=
  fun z => (h.comp_left.comp digit_bijective.2 z.digit).imp fun _ e => ext fun i => (digit_map ..).trans (congrFun e i)

theorem σ_bijective [PerfectRing R 𝔊.p] : Function.Bijective (σ : 𝔊.Δ R → _) := by
  refine (digit_bijective.of_comp_iff' _).1 ?_
  convert ((PerfectRing.bijective_frobenius (R := R) (p := 𝔊.p)).iterate 𝔊.F₀.f).comp_left.comp (digit_bijective (𝔊 := 𝔊)) using 1
  ext; simp [𝔊.F₀.q_eq]

variable (𝔊) in
def teich : R →*₀ 𝔊.Δ R := (algebraMap (𝔊.W R) _).toMonoidWithZeroHom.comp (Witt.teich _)

theorem teich_apply (x : R) : teich 𝔊 x = algebraMap (𝔊.W R) _ (Witt.teich _ x) := rfl
@[simp] theorem map_teich (x : R) : map a (teich 𝔊 x) = teich 𝔊 (a x) := by simp [teich_apply, wittMapAlgHom]
@[simp] theorem σ_teich (x : R) : σ (teich 𝔊 x) = teich 𝔊 (x ^ 𝔊.q) := by simp [teich_apply]

theorem exists_trunc : ∃ f : 𝔊.Δ R →+* 𝔊.Trunc R, f (𝔊.t R) = Ideal.Quotient.mk _ .X ∧ ∀ w : 𝔊.W R, f (algebraMap _ _ w) = Ideal.Quotient.mk _ (.C w.res) := by
  let _ : Algebra (𝔊.W R) (𝔊.Trunc R) := (((Ideal.Quotient.mk _).comp PowerSeries.C).comp Witt.res).toAlgebra
  let B : PowerBasis (𝔊.W R) (𝔊.Δ R) := ⟨𝔊.t R, 𝔊.r, 𝔊.basis R, basis_apply⟩
  suffices h : _ from ⟨(B.lift (Ideal.Quotient.mk _ .X : 𝔊.Trunc R) h).toRingHom, B.lift_gen _ h, (B.lift _ h).commutes⟩
  obtain ⟨u, e⟩ := (associated_t (𝔊 := 𝔊) (R := R)).symm.dvd
  rw [← B.minpolyGen_eq, PowerBasis.minpolyGen, show B.gen ^ B.dim = _ from e, ← Algebra.smul_def]
  simp [RingHom.algebraMap_toAlgebra]; exact (map_pow ..).symm.trans (Ideal.Quotient.mk_singleton_self _)

@[irreducible] def trunc : 𝔊.Δ R →+* 𝔊.Trunc R := exists_trunc.choose

@[simp] theorem trunc_t : trunc (𝔊.t R) = Ideal.Quotient.mk _ .X := by rw [trunc]; exact exists_trunc.choose_spec.1
@[simp] theorem trunc_witt : trunc (algebraMap _ (𝔊.Δ R) w) = Ideal.Quotient.mk _ (.C w.res) := by rw [trunc]; exact exists_trunc.choose_spec.2 w
@[simp] theorem trunc_teich (x : R) : trunc (teich 𝔊 x) = Ideal.Quotient.mk _ (.C x) := trunc_witt _

def series : R⟦X⟧ := ∑ i, .C (z.digit (i, 0)) * .X ^ i.1

theorem trunc_eq : trunc z = Ideal.Quotient.mk _ z.series := by (conv_lhs => rw [← z.sum_repr]); simp [series]; rfl

theorem coeff_series (i : Fin 𝔊.r) : z.series.coeff i = z.digit (i, 0) := by simp [series, PowerSeries.coeff_X_pow, Fin.val_inj]

theorem series_map : (map a z).series = z.series.map a.toRingHom := by simp [series]

theorem trunc_eq_iff {s : R⟦X⟧} : trunc z = Ideal.Quotient.mk _ s ↔ ∀ i : Fin 𝔊.r, z.digit (i, 0) = s.coeff i := by
  simp only [trunc_eq, Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff, map_sub, sub_eq_zero, ← coeff_series, Fin.forall_iff]

theorem trunc_surjective : Function.Surjective (trunc : 𝔊.Δ R → _) := Ideal.Quotient.mk_surjective.forall.2 fun s =>
  (digit_bijective.2 fun i => s.coeff i.1).imp fun z e => z.trunc_eq_iff.2 fun _ => congrFun e _

theorem trunc_eq_zero : trunc z = 0 ↔ ∀ i, z.digit (i, 0) = 0 := by simpa using z.trunc_eq_iff (s := 0)

theorem dvd_of_repr (h : ∀ i, Witt.ϖ _ ∣ (𝔊.basis R).repr z i) : 𝔊.t R ^ 𝔊.r ∣ z :=
  z.sum_repr ▸ Finset.dvd_sum fun i _ => (associated_t.dvd.trans (map_dvd _ (h i))).mul_right _

theorem trunc_eq_zero_iff [PerfectRing R 𝔊.p] : trunc z = 0 ↔ 𝔊.t R ^ 𝔊.r ∣ z :=
  ⟨fun h => z.dvd_of_repr fun i => Witt.dvd_iff.2 (z.trunc_eq_zero.1 h i), by
    rintro ⟨w, rfl⟩; rw [map_mul, map_pow, trunc_t, ← map_pow, Ideal.Quotient.mk_singleton_self, zero_mul]⟩

theorem dvd_σ (h : trunc z = 0) : 𝔊.t R ^ 𝔊.r ∣ σ z := dvd_of_repr _ fun i => ⟨⟨fun j => z.digit (i, j + 1) ^ 𝔊.p ^ (𝔊.F₀.f - 1)⟩, by
  ext (_ | j) <;> refine (z.digit_σ (i, _)).trans ?_
  · simp [z.trunc_eq_zero.1 h, ← Witt.res_apply, 𝔊.F₀.q_eq]
  · rw [Witt.coeff_ϖ_mul, ← pow_mul, pow_sub_one_mul 𝔊.F₀.f_pos.ne', ← 𝔊.F₀.q_eq]⟩

def res : 𝔊.Δ R →+* R := .comp (Ideal.Quotient.lift _ PowerSeries.constantCoeff fun _ m =>
  PowerSeries.X_dvd_iff.1 ((dvd_pow_self _ (NeZero.ne 𝔊.r)).trans (Ideal.mem_span_singleton.1 m))) trunc

@[simp] theorem res_t : res (𝔊.t R) = 0 := by simp [res]
@[simp] theorem res_witt : res (algebraMap _ (𝔊.Δ R) w) = w.res := by simp [res]
@[simp] theorem res_teich (x : R) : res (teich 𝔊 x) = x := res_witt _
theorem res_eq : res z = z.digit (0, 0) := by simp [res, trunc_eq, ← coeff_series]
@[simp] theorem res_map : res (map a z) = a (res z) := by simp [res_eq]
@[simp] theorem res_σ : res (σ z) = res z ^ 𝔊.q := by simp [res_eq]

theorem exists_sub {n : ℕ} (h : .X ^ n ∣ z.series) : ∃ w, trunc (z - 𝔊.t R ^ n * w) = 0 := by
  obtain ⟨s, e⟩ := h
  exact (trunc_surjective (Ideal.Quotient.mk _ s)).imp fun w k => by simp [k, z.trunc_eq, e]

theorem pow_dvd_iff [PerfectRing R 𝔊.p] {n : ℕ} (l : n ≤ 𝔊.r) : 𝔊.t R ^ n ∣ z ↔ .X ^ n ∣ z.series := by
  refine ⟨fun ⟨w, e⟩ => (dvd_sub_left (dvd_mul_right _ w.series)).1 ((pow_dvd_pow _ l).trans ?_), fun h => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_dvd]; simp [← trunc_eq, e]
  · obtain ⟨w, e⟩ := z.exists_sub h
    exact (dvd_sub_left (dvd_mul_right _ w)).1 ((pow_dvd_pow _ l).trans ((trunc_eq_zero_iff _).1 e))

theorem dvd_iff [PerfectRing R 𝔊.p] : 𝔊.t R ∣ z ↔ res z = 0 := by
  simpa [PowerSeries.X_dvd_iff, res, trunc_eq] using z.pow_dvd_iff (n := 1) (NeZero.pos 𝔊.r)

instance : Module.Finite (𝔊.W R) (𝔊.Δ R) := .of_basis (𝔊.basis R)
instance : Module.Free (𝔊.W R) (𝔊.Δ R) := .of_basis (𝔊.basis R)
instance instNontrivial [Nontrivial R] : Nontrivial (𝔊.Δ R) := res.domain_nontrivial

theorem mem_jacobson (h : res z = 0) : z ∈ Ideal.jacobson ⊥ := Ideal.mem_sInf.2 fun M ⟨_, _⟩ => by
  have key {w : 𝔊.W R} (h : w.res = 0) : algebraMap _ _ w ∈ M :=
    Ideal.mem_sInf.1 (Ideal.mem_jacobson_bot (x := w) |>.2 fun _ => Witt.isUnit_iff.2 (by simp [h]))
      ⟨bot_le, Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap (𝔊.W R) (𝔊.Δ R)) Algebra.IsIntegral.isIntegral M⟩
  refine z.sum_repr ▸ sum_mem fun i _ => ?_
  obtain rfl | n := eq_or_ne i 0
  · exact M.mul_mem_right _ (key (z.res_eq.symm.trans h))
  · exact M.mul_mem_left _ (M.pow_mem_of_mem (Ideal.IsPrime.mem_of_pow_mem inferInstance _ (M.mem_of_dvd associated_t.symm.dvd (key Witt.res_ϖ))) _
      (Nat.pos_of_ne_zero (by simpa)))

theorem isUnit_iff : IsUnit z ↔ IsUnit (res z) := ⟨.map _, fun u =>
  let ⟨x, e⟩ := u.exists_right_inv
  isUnit_of_mul_isUnit_left (Ideal.isUnit_of_sub_one_mem_jacobson_bot (z * teich 𝔊 x) (mem_jacobson _ (by simp [e])))⟩

instance : IsLocalHom (res : 𝔊.Δ R →+* R) := ⟨fun z => z.isUnit_iff.2⟩
instance instIsLocalRing [IsLocalRing R] : IsLocalRing (𝔊.Δ R) := res.domain_isLocalRing

theorem isRegular_t [IsReduced R] : IsRegular (𝔊.t R) := by
  obtain ⟨u, e⟩ := (dvd_pow_self (𝔊.t R) (NeZero.ne 𝔊.r)).trans associated_t.dvd
  refine .of_mul_left ((congrArg IsRegular e).mp (isLeftRegular_iff_isRegular.1 fun z w h => (𝔊.basis R).ext_elem fun i => Witt.isRegular_ϖ.left ?_))
  simpa [← Algebra.smul_def] using congr((𝔊.basis R).repr $h i)

theorem finiteMultiplicity (ne : z ≠ 0) : FiniteMultiplicity (𝔊.t R) z := by
  contrapose ne
  refine ext fun i => ?_
  obtain ⟨w, rfl⟩ := (associated_t.pow_pow (n := i.2 + 1)).symm.dvd.trans ((pow_mul (𝔊.t R) ..).symm.dvd.trans (FiniteMultiplicity.not_iff_forall.1 ne _))
  rw [← map_pow, ← Algebra.smul_def]; simp [digit, Witt.coeff_ϖ_pow_mul]

variable {E : Type} [Field E] [Algebra 𝔊.k E] [PerfectRing E 𝔊.p]

theorem exists_eq_pow_mul {z : 𝔊.Δ E} (ne : z ≠ 0) : ∃ (n : ℕ) (u : (𝔊.Δ E)ˣ), z = 𝔊.t E ^ n * u :=
  let ⟨u, e, n⟩ := (z.finiteMultiplicity ne).exists_eq_pow_mul_and_not_dvd; ⟨_, (u.isUnit_iff.2 (Ne.isUnit (mt u.dvd_iff.2 n))).unit, e⟩

instance instIsDomain : IsDomain (𝔊.Δ E) := by
  have : NoZeroDivisors (𝔊.Δ E) := ⟨fun {x y} e => or_iff_not_imp_left.2 fun h => by
    obtain ⟨n, u, rfl⟩ := exists_eq_pow_mul h
    exact ((isRegular_t.pow n).mul u.isRegular).left (by simpa using e)⟩
  exact NoZeroDivisors.to_isDomain _

theorem irreducible_t : Irreducible (𝔊.t E) := Prime.irreducible ⟨isRegular_t.ne_zero, by simp [isUnit_iff], by simp [dvd_iff]⟩

instance : IsDiscreteValuationRing (𝔊.Δ E) := .ofHasUnitMulPowIrreducibleFactorization ⟨_, irreducible_t, fun h =>
  let ⟨n, u, e⟩ := exists_eq_pow_mul h; ⟨n, u, e.symm⟩⟩

end Δ

variable (𝔊 R) in
def L : Type := Localization.Away (𝔊.t R)

instance : CommRing (𝔊.L R) := inferInstanceAs (CommRing (Localization _))
instance : Algebra (𝔊.Δ R) (𝔊.L R) := inferInstanceAs (Algebra _ (Localization _))
instance : IsLocalization.Away (𝔊.t R) (𝔊.L R) := Localization.isLocalization

instance : Algebra 𝔊.F.K (𝔊.L R) := RingHom.toAlgebra <|
  IsLocalization.lift (M := nonZeroDivisors 𝔊.F.O) (g := (algebraMap (𝔊.Δ R) (𝔊.L R)).comp (algebraMap _ _)) fun c =>
    let ⟨n, a⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.coe_ne_zero c) (irreducible_unif 𝔊.F.O)
    (a.map _).symm.isUnit (by rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (𝔊.t R)).pow n)

theorem algebraMap_field : algebraMap 𝔊.F.K (𝔊.L R) (algebraMap _ _ c) = algebraMap (𝔊.Δ R) _ (algebraMap _ _ c) := IsLocalization.lift_eq ..

variable (𝔊 R) in
def τ : (𝔊.L R)ˣ := (IsLocalization.Away.algebraMap_isUnit (𝔊.t R)).unit

@[simp] theorem algebraMap_t : algebraMap _ _ (𝔊.t R) = (𝔊.τ R).1 := rfl

namespace L

def map : 𝔊.L R →+* 𝔊.L S := IsLocalization.Away.lift (𝔊.t R) (g := (algebraMap _ _).comp (Δ.map a)) (by simp)

def σ : 𝔊.L R →+* 𝔊.L R := IsLocalization.Away.lift (𝔊.t R) (g := (algebraMap _ _).comp Δ.σ) (by simp)

@[simp] theorem map_algebraMap : map a (algebraMap _ _ z) = algebraMap _ _ (Δ.map a z) := IsLocalization.Away.lift_eq ..
@[simp] theorem σ_algebraMap : σ (algebraMap _ (𝔊.L R) z) = algebraMap _ _ (Δ.σ z) := IsLocalization.Away.lift_eq ..

attribute [irreducible] map σ

theorem hom_ext {A : Type} [CommRing A] (f g : 𝔊.L R →+* A) (h : ∀ z : 𝔊.Δ R, f (algebraMap _ _ z) = g (algebraMap _ _ z)) (x) : f x = g x :=
  congr($(IsLocalization.ringHom_ext (.powers (𝔊.t R)) (j := f) (k := g) (RingHom.ext h)) x)

variable (x : 𝔊.L R)

@[simp] theorem map_id : map (.id _ _) x = x := hom_ext _ (.id _) (by simp) x
@[simp] theorem map_map : map b (map a x) = map (b.comp a) x := hom_ext ((map b).comp (map a)) _ (by simp) x
theorem map_σ : map a (σ x) = σ (map a x) := hom_ext ((map a).comp σ) (σ.comp (map a)) (by simp [Δ.map_σ]) x
@[simp] theorem map_τ : map a (𝔊.τ R) = 𝔊.τ S := by rw [← algebraMap_t, map_algebraMap, Δ.map_t]; rfl
@[simp] theorem σ_τ : σ (𝔊.τ R).1 = 𝔊.τ R := by rw [← algebraMap_t, σ_algebraMap, Δ.σ_t]

@[simp] theorem map_const (c : 𝔊.F.K) : map a (algebraMap _ _ c) = algebraMap _ _ c := RingHom.congr_fun (f := (map a).comp (algebraMap 𝔊.F.K _))
  (IsLocalization.ringHom_ext (nonZeroDivisors 𝔊.F.O) (by ext; simp [algebraMap_field])) c

@[simp] theorem σ_const (c : 𝔊.F.K) : σ (algebraMap _ (𝔊.L R) c) = algebraMap _ _ c := RingHom.congr_fun (f := σ.comp (algebraMap 𝔊.F.K (𝔊.L R)))
  (IsLocalization.ringHom_ext (nonZeroDivisors 𝔊.F.O) (by ext; simp [algebraMap_field])) c

end L

variable [IsReduced R] [IsReduced S]

variable (𝔊 R) in
@[simps] def disc : Disc (𝔊.Δ R) (𝔊.L R) where
  t := 𝔊.t R
  τ := 𝔊.τ R
  map_t := rfl
  injective := IsLocalization.injective (M := .powers (𝔊.t R)) _ (Submonoid.powers_le.2 Δ.isRegular_t.mem_nonZeroDivisors)
  isUnit := by simp [Δ.isUnit_iff]

theorem maps : (𝔊.disc R).Maps (𝔊.disc S) (L.map a) := ⟨Units.ext (L.map_τ a), fun z => ⟨_, L.map_algebraMap a z⟩⟩

variable (𝔊 R) in
theorem maps_σ : (𝔊.disc R).Maps (𝔊.disc R) L.σ := ⟨Units.ext L.σ_τ, fun z => ⟨_, L.σ_algebraMap z⟩⟩

variable (𝔊 R) in
theorem isFrobenius [IsDomain R] [PerfectRing R 𝔊.p] : (𝔊.disc R).IsFrobenius L.σ (algebraMap 𝔊.F.K _) where
  toMaps := 𝔊.maps_σ R
  fix := L.σ_const
  exists_τ := ⟨.mk0 (algebraMap _ _ 𝔊.F.ϖ) (by simpa using (irreducible_unif 𝔊.F.O).ne_zero), Units.ext (algebraMap_field _)⟩
  lift x m h := by
    have key (z : 𝔊.Δ R) : algebraMap _ _ z ∈ (𝔊.disc R).pow 1 ↔ z.res = 0 := ((𝔊.disc R).map_mem_iff 1).trans (by simpa using z.dvd_iff)
    obtain ⟨z, rfl⟩ : ∃ z : 𝔊.Δ R, algebraMap _ _ z = x := by simpa using (Disc.mem_pow _).1 m
    rw [L.σ_algebraMap, ← map_sub, key, map_sub, Δ.res_σ, sub_eq_zero] at h
    obtain ⟨c, e⟩ := (Witt.σ_eq_self (x := Witt.teich (𝔊.ι R) z.res)).1 (by rw [Witt.σ_teich, h])
    exact ⟨algebraMap 𝔊.F.O _ (algebraMap _ _ c), by rw [algebraMap_field, ← algebraMap_comm, ← map_sub, key]; simp [e]⟩

instance {E : Type} [Field E] [Algebra 𝔊.k E] [PerfectRing E 𝔊.p] : (𝔊.disc E).IsField := by
  refine ⟨Δ.irreducible_t.not_isUnit, fun x ne => ?_⟩
  obtain ⟨m, z, e⟩ := IsLocalization.Away.surj (𝔊.t E) x
  rw [algebraMap_t, ← Units.val_pow_eq_pow_val, ← Units.eq_mul_inv_iff_mul_eq] at e
  obtain ⟨n, u, rfl⟩ := Δ.exists_eq_pow_mul (z := z) (by rintro rfl; simp [e] at ne)
  exact ⟨n - m, u, by simp [e, zpow_sub, mul_right_comm]⟩

end Ground

end ArthurParameters
