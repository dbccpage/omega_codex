import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.Cauchy
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Dictionary
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Stage
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CoefficientsOrder
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CentralCharacter
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Pole
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (wildLev)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsLev IsChar wild)
open Sh (Oper)
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B}
  {A R C : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] [CommRing R] [Algebra ℤ_[p] R] [CommRing C] {V : Set (Pl 𝔫.K)} {U : OpenSubgroup T.LevelClassGroup}

open ArtinAllFields.EF.Op (IsZeta IsTwFn)
open ArtinAllFields.EF.Op.Bd.BoundaryCoefficients
open Sh.Face (low)

section
open ArtinAllFields.Cx Ch
variable {K : Type} [Field K] [NumberField K] {X : Side p K} {L M : Set (Pl K)} {N N' : ℕ} [NeZero N] [NeZero N'] {χ : Kˣ →* R}

theorem htpy_zero {P ι : Type} [Fintype ι] [AddCommGroup P] [Module C P] [DifferentialGrading P] {f : Module.End C P} {g : ι → _} (e : f = ∑ i, g i) (h : ∀ i, Htpy C 0 (g i) 0) : Htpy C 0 f 0 := by
  choose H a k using h
  simp only [Pi.zero_apply, sub_zero] at k
  exact ⟨∑ i, H i, fun n x m => by rw [LinearMap.sum_apply]; exact sum_mem fun i _ => a i m, by simp [e, k, Finset.sum_add_distrib]⟩

open TensorProduct in
theorem htpy_move {O P P' Q : Type} [AddCommGroup O] [Module R O] [DifferentialGrading O] [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P'] [AddCommGroup Q] [Module R Q]
    [DifferentialGrading (P ⊗[R] Q)] [DifferentialGrading (P' ⊗[R] Q)] {t : P →ₗ[R] P'} {f f'} (tw : f' ∘ₗ t = t ∘ₗ f) (hom : IsHom 0 (t.rTensor Q)) {g : Q →ₗ[R] Q} {e : O →ₗ[R] P ⊗[R] Q} {Z : O →ₗ[R] O} {r : R} {k} :
    Htpy R k (e ∘ Z) (⇑(r • TensorProduct.map f g) ∘ e) → Htpy R k ((t.rTensor Q ∘ₗ e) ∘ₗ Z) (TensorProduct.map (r • f') g ∘ₗ t.rTensor Q ∘ₗ e) := fun ⟨H, a, b⟩ =>
  ⟨t.rTensor Q ∘ₗ H, fun _ _ m => by simpa using hom.deg (a m), fun x => by simpa [map_smul_left, tw, hom.comm] using congrArg (t.rTensor Q) (b x)⟩

theorem hasBdAt_zeta {c : ∀ N, [NeZero N] → Ker N N K R} {la} (z : ∀ N [NeZero N], IsZeta X M χ (c N) la) (le : L ⊆ M) {δ : Fin (N + N') → (Af K)ˣ →* Rˣ} (ch : IsChar p L δ) {b r}
    (H : EF.Op.Bd.HasBdry X M b (X.principalSeriesAt R L (Sh.Face.fstChar p δ)) (X.principalSeriesAt R L (δ ∘ Fin.natAdd N)) c la r) :
    (Sh.Oper.zeta X L M (c _) la).HasBdAt b δ (δ ∘ Fin.castAdd N') (δ ∘ Fin.natAdd N) 1 (fun _ => r • Sh.Oper.zeta X L M (c N) la) fun _ => Sh.Oper.zeta X L M (c N') la := by
  have em : X.IsSupp L ∅ := fun _ h => h.elim
  have ord {k} [NeZero k] (π : Submodule R (GA K k → R)) : X.IsOrd M (low X L π) := Sh.ExactFreeChains.isOrd le (z N).lev ⟨R, _, _, em⟩
  have ze {k} [NeZero k] {la} (z : IsZeta X M χ (c k) la) (π : Submodule R (GA K k → R)) : EF.Op.coeff X M (c k) la (.id R) (low X L π) = X.zeta M (c k) la _ := z.coeff_ringHom (ord π) (.id R)
  have lz {k} [NeZero k] (π : Submodule R (GA K k → R)) : (Sh.Oper.zeta X L M (c k) la).lin π ∅ = X.zeta M (c k) la _ := by rw [zeta_eq (z k) le, lin_coeff (z k) le _ _ em, ze (z k)]
  have sm (T : Oper N R X L) (π : Submodule R (GA K N → R)) : (r • T).lin π ∅ = r • T.lin π ∅ := by rw [lin_eq_ch_of_isSupp _ _ em, lin_eq_ch_of_isSupp _ _ em, map_smul]; rfl
  have st := Sh.Face.isStep_flagged_pair (X := X) (W := R) ch
  have bij := Sh.Face.bijOn_twSub (X := X) (n' := N') (π₀ := X.principalSeriesAt R L (δ ∘ Fin.castAdd N')) ch.lev ch.nil
  rw [Sh.Face.twSub_flagged_eq_flagged_eps_pow] at bij
  have cl := EF.Op.Bd.CentralCharacter₄.classFn_val (Sh.Face.isStep_flagged_pair (X := X) (W := R) (⟨(z N).lev, ch.nil, fun _ => .const 1⟩ : IsChar p M (1 : Fin (N + N') → _ →* Rˣ))).isClassFn_tw
  have z' : IsZeta X M χ (c N) _ := { z N with cls := EF.Op.Bd.CentralCharacter₄.twFn_eps X (z N).lev ch.nil (z N).cls N' }
  have tw := z'.twist (.id R) (ord _) (ord _) (ξ := (Units.coeHom R).comp (eps p .univ R ^ N')) cl cl (fun _ _ => rfl) (Sh.Face.isMap_tw (X := X) st.isClassFn_tw bij.1)
  rw [show ((fun x => (eps p .univ R x⁻¹ : R) ^ N' * la x) * fun x => ((eps p .univ R ^ N' : (Af K)ˣ →* Rˣ) x).val) = la from
    funext fun x => by simp [mul_right_comm _ (la x), ← mul_pow], ze z', ze (z N)] at tw
  rw [zeta_eq (z (N + N')) le]
  intro G h
  obtain rfl : G = X.zeta M (c _) la _ := ((on_ends (z _) le ch.lev _ _ _).1 h).trans ((z _).coeff_ringHom (isOrd_ends (z _) le ch.lev _) (.id R))
  rw [Finset.sum_range_one, sm, lz, lz]
  exact htpy_move tw (Sh.Face.isEquiv_tw (X := X) st.isClassFn_tw bij).1 (H R _ _ _ L st (Sh.Face.isProd_left _ (Sh.Face.isChar_factors ch).2) le)

theorem coeff_sum {ι : Type} {c : Ker N N K R} {la : ι → _} {la₀} (z₀ : IsZeta X M χ c la₀) (z : ∀ i, IsZeta X M χ c (la i)) {W : Type} [AddCommGroup W] [Module C W] {Ψ : OrdinaryCoefficientSystem N K C W}
    (o : X.IsOrd M Ψ) (r : ι → R) (ℓ : R →+ C) (s : Finset ι) :
    IsTwFn M χ (∑ i ∈ s, r i • la i) ∧ EF.Op.coeff X M c (∑ i ∈ s, r i • la i) ℓ Ψ = ∑ i ∈ s, EF.Op.coeff X M c (la i) (ℓ.comp (.mulLeft (r i))) Ψ := by
  induction s using Finset.induction with
  | empty =>
    have t : IsTwFn M χ 0 := ⟨.const 0, by simp, by simp⟩
    exact ⟨t, by simpa [show ℓ.comp (.mulLeft 1) = ℓ by ext; simp] using z₀.coeff_smul_add ℓ o t 1⟩
  | insert i s m ih =>
    rw [Finset.sum_insert m, Finset.sum_insert m, ← ih.2]
    generalize ∑ i ∈ s, r i • la i = f at ih
    exact ⟨⟨((z i).cls.smooth.comp (r i * ·)).add ih.1.smooth, fun _ _ => by simp [(z i).cls.princ, ih.1.princ]; ring, by simp +contextual [(z i).cls.unram, ih.1.unram]⟩,
      (z i).coeff_smul_add ℓ o ih.1 _⟩

theorem conductor {G : Type} [CommGroup G] {f : (Af K)ˣ →* G} (h : IsLocallyConstant f) : ∀ᶠ n : ℕ in atTop, ∀ g ∈ cong (p ^ n) K 1, f (Cx.part (wild p K) g.det) = 1 := by
  obtain ⟨q, ne, k⟩ := (Lc.hasBasis_cong (K := K) (N := 1)).eventually_iff.1 ((h.comp_continuous Matrix.GeneralLinearGroup.continuous_det).eventually_eq 1)
  obtain ⟨e, r, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ne p hp.out.ne_one
  filter_upwards [eventually_ge_atTop e] with n le g m
  have := k (x := Cx.part (wild p K) g) (Lc.mem_cong_of_local fun v => if w : v ∈ wild p K then ⟨p ^ e, ?_, g, Lc.cong_anti (pow_dvd_pow p le) m, by simp [w]⟩ else ⟨_, le_rfl, 1, one_mem _, by simp [w]⟩)
  · simpa [Lc.det_part] using this
  have one := (v.valuation_eq_one_iff_notMem (K := K) (r := r)).2 fun m => by
    obtain ⟨x, y, e⟩ := (hp.out.coprime_iff_not_dvd.2 nd).cast (R := NumberField.RingOfIntegers K)
    exact v.isPrime.one_notMem (e ▸ add_mem (v.asIdeal.mul_mem_left x w) (v.asIdeal.mul_mem_left y m))
  rw [Nat.cast_mul, map_mul, show v.valuation K r = 1 from one, mul_one]
end

variable (𝔫 U) in
def ideleClassQuotientHom : (Af 𝔫.K)ˣ →* T.LevelClassGroup ⧸ U.toSubgroup := (QuotientGroup.mk' U.toSubgroup).comp ((𝔫.limCl T).comp (Pi.constMonoidHom ℕ _))

theorem limCl_div_mem_eq_ideleClassQuotientHom_eq (g : T.LevelClassGroup) : (fun a => 𝔫.limCl T (fun _ => a) / g ∈ U) = (ideleClassQuotientHom 𝔫 U · = g) := funext fun _ => propext (QuotientGroup.eq_iff_div_mem (N := U.toSubgroup)).symm

variable (U) {𝔬 : FieldChoices 𝔨 𝔫} (φ : A →+* R) (lev : IsLev p V) (md : Mod 𝔬.X T) (le : V ⊆ 𝔫.lev T 0) (nil : IsNilpotent (p : A)) (τ : 𝔬.Cyc A)

def up : LaurentRing₃ A →+* FiniteClassGroupRing R U := (algebraMap (LaurentRing₃ R) (FiniteClassGroupRing R U)).comp (lmap φ)

def big (x : (Af 𝔫.K)ˣ) : FiniteClassGroupRing R U := letI := 𝔬.alg; (taut 𝔫 R U x).1 * up U φ (τ.1.tame x)

theorem cf_of_mul_up_eq_ite (h g k f) : cf (MonoidAlgebra.of _ _ h * up U φ f) g k = if h = g then φ (LaurentRing₃.coeff k f) else 0 := by
  split_ifs with e <;> simp [cf, up, e]
  rfl

include lev md le

theorem adm (P : _ → Prop) : Th.Adm 𝔬 V (𝔫.lev T 0) fun a => P (ideleClassQuotientHom 𝔫 U a) := ⟨lev, le, (𝔫.isLev T 0).finite, 𝔫.lev_mono _ md.le 0, Th.cls_comp (Th.cls_fixed 𝔫 md.fixed U) P⟩

include nil

theorem pole {δ : Fin (n + 1) → (Af 𝔫.K)ˣ →* Rˣ} (ch : IsChar p V δ) (g) : ∀ᶠ k in atBot, ∀ ℓ : LaurentRing₃ A →+ R, (∀ f, (∀ i < k, LaurentRing₃.coeff i f = 0) → ℓ f = 0) →
    Ch.Htpy R 0 (EF.Op.coeff 𝔫.X (𝔫.lev T 0) (Th.ker τ n) (Th.fn A (ideleClassQuotientHom 𝔫 U · = g)) ℓ (low 𝔫.X V (𝔫.X.principalSeriesAt R V δ))) 0 := by
  let := 𝔬.alg; have := Fact.mk B.seven_le
  have ad := adm U lev md le (· = g)
  obtain ⟨m, a, b, c⟩ := ((conductor (p := p) (f := ideleClassQuotientHom 𝔫 U) (Th.cls_fixed 𝔫 md.fixed U).smooth).and
    ((eventually_all.2 fun i => conductor (p := p) (f := (δ i).comp (ArtinAllFields.Cx.part V)) (ch.smooth i)).and (eventually_ge_atTop ch.nil.choose))).exists
  simp only [MonoidHom.comp_apply, ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 lev.wild] at b
  obtain ⟨M, fg, H⟩ := τ.1.exists_pole (fun x => ⟨_, (τ.2 x).symm⟩) 𝔫.X (n + 1) m
  filter_upwards [fg_low fg] with k bd ℓ z
  have e : algebraMap (PowerSeries (Witt p)) (LaurentRing₃ A) ∘ (fun a => @ite _ (ideleClassQuotientHom 𝔫 U a = g) (Classical.propDecidable _) 1 0) * (show (Af 𝔫.K)ˣ → LaurentRing₃ A from τ.1.tame) = Th.fn A (ideleClassQuotientHom 𝔫 U · = g) := funext fun a => by
    refine (congrArg₂ (· * · : LaurentRing₃ A → LaurentRing₃ A → LaurentRing₃ A) rfl (τ.2 _)).trans (?_ : algebraMap (PowerSeries (Witt p)) (LaurentRing₃ A) (@ite _ (ideleClassQuotientHom 𝔫 U a = g) (Classical.propDecidable _) 1 0) *
      Th.epsilonInfinity A (ArtinAllFields.Cx.eps p .univ ℤ_[p] (ArtinAllFields.Cx.part (wild p 𝔫.K)ᶜ a)) = _)
    by_cases h : ideleClassQuotientHom 𝔫 U a = g <;> simp [Th.fn, h]
  rw [← e]
  exact (H _ (𝔬.isGlobal nil τ ad.fin ad.X) _ (Th.cls_comp ad.cls fun P => if P then (1 : PowerSeries (Witt p)) else 0)
    (fun x u m => congrArg (fun q => @ite _ (q = g) (Classical.propDecidable _) (1 : PowerSeries (Witt p)) 0) (((ideleClassQuotientHom 𝔫 U).map_mul x _).trans (mul_eq_left.2 (a u m))))
    R (pow_eq_zero_of_le c ch.nil.choose_spec) δ b ℓ (fun f m => z f (bd f m)) V lev le ∅ (.inl rfl)).1 R

theorem isZeta_big (n) : IsZeta 𝔫.X (𝔫.lev T 0) ((up U φ).toMonoidHom.comp (Th.chi τ)) (up U φ ∘ Th.ker τ n ·) (big U φ τ) := by
  refine (congrArg _ (funext fun x => ?_)).mp ((((adm U lev md le fun _ => True).isZeta nil τ n).map (up U φ)).mul (Th.cls_comp (Th.cls_fixed 𝔫 md.fixed U) (MonoidAlgebra.of (LaurentRing₃ R) _)) 1)
  rw [mul_one]
  exact congrArg (_ * up U φ ·) ((if_pos trivial).trans (τ.2 _).symm)

theorem coeff_big [Algebra ℤ_[p] C] [Fintype (T.LevelClassGroup ⧸ U.toSubgroup)] (ℓ : FiniteClassGroupRing R U →+ C) (D : 𝔫.X.Coef (n + 1) C V) : EF.Op.coeff 𝔫.X (𝔫.lev T 0) (up U φ ∘ Th.ker τ n ·) (big U φ τ) ℓ (Sh.ExactFreeChains.sy D) =
    ∑ g, EF.Op.coeff 𝔫.X (𝔫.lev T 0) (Th.ker τ n) (Th.fn A (ideleClassQuotientHom 𝔫 U · = g)) ((ℓ.comp (.mulLeft (.of _ _ g))).comp (up U φ).toAddMonoidHom) _ := by
  have z (g) := (adm U lev md le (· = g)).isZeta nil τ n
  have o := Sh.ExactFreeChains.isOrd le (𝔫.isLev T 0) D
  have : big U φ τ = ∑ g, MonoidAlgebra.of (LaurentRing₃ R) _ g • (up U φ ∘ Th.fn A (ideleClassQuotientHom 𝔫 U · = g)) := funext fun x => by
    rw [Finset.sum_apply, Fintype.sum_eq_single (ideleClassQuotientHom 𝔫 U x) fun g ne => by simp [Th.fn, ne.symm]]
    exact congrArg (_ * up U φ ·) ((if_pos rfl).trans (τ.2 _).symm).symm
  rw [this, (coeff_sum ((z 1).map (up U φ)) (fun g => (z g).map (up U φ)) o _ ℓ _).2]
  exact Finset.sum_congr rfl fun g _ => (z g).coeff_map o _ _

theorem op_big (g : T.LevelClassGroup) (k) : (𝔬.raw.op A n V ⟨T, U, g, k⟩).push φ V =
    Th.stageThetaOperator 𝔫.X V (𝔫.lev T 0) (up U φ ∘ Th.ker (𝔬.nonempty_cyc A nil).some n ·) (big U φ (𝔬.nonempty_cyc A nil).some) (cfL R (g : T.LevelClassGroup ⧸ U.toSubgroup) k).toAddMonoidHom := by
  let := Fintype.ofFinite (T.LevelClassGroup ⧸ U.toSubgroup)
  rw [Th.op_eq, Th.gop_eq_zop_ker nil]
  generalize (𝔬.nonempty_cyc A nil).some = τ
  have z (g) := (adm U lev md le (· = g)).isZeta nil τ n
  dsimp only
  rw [limCl_div_mem_eq_ideleClassQuotientHom_eq, Th.push_zop_eq_zop_comp (z _) le _ _ le_rfl]
  apply Sh.Oper.injective_operator_ch
  rw [Th.ch_zop_eq_coeff (z _) le, Th.ch_zop_eq_coeff (isZeta_big U φ lev md le nil τ n) le]
  funext D
  rw [coeff_big U φ lev md le nil, Fintype.sum_eq_single (g : T.LevelClassGroup ⧸ U.toSubgroup) fun h ne => LinearMap.ext fun x => ?_]
  · exact congrArg (EF.Op.coeff _ _ _ _ · _) (AddMonoidHom.ext fun f => ((cf_of_mul_up_eq_ite U φ _ _ k f).trans (if_pos rfl)).symm)
  obtain ⟨_, a, _, e⟩ := (z h).finite (Sh.ExactFreeChains.isOrd le (𝔫.isLev T 0) D) x
  exact (e _).trans (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_left ((cf_of_mul_up_eq_ite U φ _ _ k (a i)).trans (if_neg ne)) _)

theorem pole_big [Algebra ℤ_[p] C] {δ : Fin (n + 1) → (Af 𝔫.K)ˣ →* Cˣ} (ch : IsChar p V δ) : ∀ᶠ k in atBot, ∀ t : FiniteClassGroupRing R U →+ C, (∀ x, Low k x → t x = 0) →
    Ch.Htpy C 0 (EF.Op.coeff 𝔫.X (𝔫.lev T 0) (up U φ ∘ Th.ker τ n ·) (big U φ τ) t (low 𝔫.X V (𝔫.X.principalSeriesAt C V δ))) 0 := by
  let := Fintype.ofFinite (T.LevelClassGroup ⧸ U.toSubgroup)
  filter_upwards [eventually_all.2 (pole U lev md le nil τ ch)] with k H t z
  exact htpy_zero (coeff_big U φ lev md le nil τ t ⟨C, 𝔫.X.principalSeriesAt C V δ, ∅, fun _ h => h.elim⟩) fun g => H g _ fun f l => z _ fun h i lt =>
    (cf_of_mul_up_eq_ite U φ g h i f).trans (by simp [l i lt])

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
