import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.TateIntegral.HeckeSeriesTerm
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.OverconvergentFarValues
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Edge
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneTateIntegral
open NumberField ArtinAllFields.Cx ArtinAllFields.Cx.Lc Filter Topology
open WithZero (exp log)
open ArtinSoluble.Z.K.Ad (val val_alg val_eq ev_idem)
open ArtinSoluble (Iwasawa PComplete IsFiniteZpModule)
open ArtinSoluble.CA IsLocalRing
open ArtinSoluble.L (Chars)
open ArtinSoluble.L.Op (Witt)
open EF.Op.EulerCycleRatio (boundaryValueAtZeta evZ cyclotomicTwistIdele OverconvergentRing)
open EF.Op.EulerCycleRatio.RatioDeterminant
open scoped PowerSeries
attribute [-instance] primeJ
set_option synthInstance.maxHeartbeats 60000
variable {p k : ℕ} [hp : Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : ArtinSoluble.L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) {S : F.Lev}

abbrev jj : ℕ := letI := 𝔬.alg; 𝔬.𝔰.j
abbrev ee : AddChar ℚ (Witt p) := letI := 𝔬.alg; 𝔬.𝔰.e
local instance primeO {p} {_ : Fact (Nat.Prime p)} {E : ArtinSoluble.ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : ArtinSoluble.L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) : Fact (jj 𝔬).Prime := letI := 𝔬.alg; ⟨𝔬.𝔰.prime⟩
theorem cop : ¬ p ∣ jj 𝔬 := letI := 𝔬.alg; 𝔬.𝔰.coprime
def dat : Dat 𝔫.fld (jj 𝔬) (ee 𝔬) := letI := 𝔬.alg; (nonempty_dat 𝔫.fld (j := jj 𝔬) 𝔬.𝔰.ker_e).some

theorem wild_le (md : Mod 𝔬.X S) : wild (jj 𝔬) 𝔫.fld ⊆ lv 𝔫 S := fun v m => by
  obtain ⟨P, rfl⟩ := un_surjective 𝔫 v
  have : P.char = 𝔨.j := ((un_mem_wild_iff_char_eq 𝔫 Fact.out).1 m).trans 𝔬.j_eq
  exact (un_mem_level_iff 𝔫 md.2).2 (md.1 ((𝔬.mem_X _).2 ⟨_, by simp [this], char_ofQ P⟩))

theorem art_mapH_lc_atJ_eq_rc (md : Mod 𝔬.X S) (z : 𝔫.fld) : S.art (𝔬.X.mapH S le_rfl (lc 𝔫 𝔬.X (atJ (jj 𝔬) z))) = rc 𝔫 S (atJ (jj 𝔬) z) := by
  have : ArtinAllFields.Cx.part (lv 𝔫 𝔬.X) (atJ (jj 𝔬) z) = atJ (jj 𝔬) z ∧ ∀ m, 𝔫.lev 𝔬.X m = lv 𝔫 𝔬.X :=
    have fx w (m : w ∈ 𝔬.X) : w.IsFixed := ((𝔬.mem_X w).1 m).imp fun _ => And.right
    ⟨by rw [atJ, part_part, Set.inter_eq_right.2 (wild_le 𝔬 ⟨le_rfl, fx⟩)], lev_eq 𝔫 fx⟩
  refine (congrArg S.art ((𝔫.map_lim_eq_lim_part 𝔬.X S _).trans (congrArg (𝔫.lim S) (funext fun m => ?_)))).trans (rc_part 𝔫 md.2 fun v n m => (n (wild_le 𝔬 md m)).elim).symm
  rw [this.2]; exact this.1

theorem term_eq (md : Mod 𝔬.X S) (χ : Chars S.LevelClassGroup ℂ_[p]) {a : (Af 𝔫.fld)ˣ} {l : (𝔫.fld)ˣ} {n} (hn : ideleDivisor₃ (princ l / a) = n) :
    jj 𝔬 ^ Module.finrank ℤ (𝓞 𝔫.fld) * term 𝔬 (test (fun g => (χ g).1) a) l.1 =
      (if Ok (wild (jj 𝔬) _) (lv 𝔫 S) n then (χ (rc 𝔫 S (ArtinAllFields.Cx.part (lv 𝔫 S)ᶜ (ofD n)))).1 else 0) *
        gs (jj 𝔬) (ee 𝔬) (Witt p).subtype (fun z => (χ (rc 𝔫 S (atJ (jj 𝔬) z))).1) ((dat 𝔬).pw (n ·)) := by
  let _ := 𝔬.alg
  let ξ : S.LevelClassGroup →* ℂ_[p] := (Units.coeHom _).comp χ.toMonoidHom
  have := integ_fourier 𝔬.𝔰 l.ne_zero ((dat 𝔬).uniformizerPow_ne_zero₃ (n ·)) (χ := fun z => ξ.comp (rc 𝔫 S) (atJ (jj 𝔬) z)) (fun u u0 z d => congrArg ξ (map_wildIdele_mul_of_isWildMultiple (cop 𝔬) (rc 𝔫 S) u0 d))
    (fn_pt (dat 𝔬) (cop 𝔬) (wild_le 𝔬 md) (χ := ξ.comp (rc 𝔫 S)) (fun u => (congrArg ξ (rc_princ 𝔫 u)).trans ξ.map_one)
      (fun _ h => (congrArg ξ (rc_unram 𝔫 md.2 h)).trans ξ.map_one) hn)
  exact this

theorem term_mem (md : Mod 𝔬.X S) {χ : Chars S.LevelClassGroup ℂ_[p]} (alg : ∀ g, ∃ c, B.ι c = (χ g).1) (a : (Af 𝔫.fld)ˣ) (l : (𝔫.fld)ˣ) :
    term 𝔬 (test (fun g => (χ g).1) a) l.1 ∈ B.ι.fieldRange := by
  let _ := 𝔬.alg
  have rt (r : ℚ) : (Witt p).subtype (ee 𝔬 r) ∈ B.ι.fieldRange := B.range_ι.ge <| ArtinSoluble.Z.PadicHeckeCharacter.exists_coe <| .of_pow r.den_pos <| by
    rw [← map_pow, ← AddChar.map_nsmul_eq_pow, (𝔬.𝔰.ker_e _).2 (by simp [𝔬.𝔰.prime.ne_one]), map_one]; exact isIntegral_one
  rw [(eq_inv_mul_iff_mul_eq₀ (NeZero.ne _)).2 (term_eq 𝔬 md χ rfl)]
  exact mul_mem (inv_mem (pow_mem (natCast_mem _ _) _)) (mul_mem (ite_mem.2 ⟨fun _ => alg _, fun _ => zero_mem _⟩)
    (ite_mem.2 ⟨fun _ => sum_mem fun _ _ => mul_mem (alg _) (rt _), fun _ => zero_mem _⟩))

theorem isPartialLValueAtZero_sum (md : Mod 𝔬.X S) {χ : Chars S.LevelClassGroup ℂ_[p]} (alg : ∀ g, ∃ c, B.ι c = (χ g).1) {c : 𝔫.fld → ℂ_[p]} (hc : ∀ z, c z = (χ (rc 𝔫 S (atJ (jj 𝔬) z))).1)
    (ne : (dat 𝔬).num (Witt p).subtype c ≠ 0) {I : Type} [Fintype I] {a : I → (Af 𝔫.fld)ˣ} {s : I → ℂ_[p]} (reps : IsReps a)
    (ser : ∀ i, IsSer 𝔬 (test (fun g => (χ g).1) (a i)) (s i)) : IsPartialLValueAtZero B χ ((dat 𝔬).den c / (dat 𝔬).num (Witt p).subtype c * ∑ i, s i) := by
  let _ := 𝔬.alg
  obtain rfl := funext hc
  choose f z sum hs hf using ser
  obtain rfl := funext hs
  let ξ : S.LevelClassGroup →* ℂ_[p] := (Units.coeHom _).comp χ.toMonoidHom
  have unr a (h : IsSUnit (lv 𝔫 S) a) := (congrArg ξ (rc_unram 𝔫 md.2 h)).trans ξ.map_one
  obtain ⟨P, l, l0, prod, hP, e⟩ := (dat 𝔬).euler (ι := B.ι) (χ := ξ.comp (rc 𝔫 S)) (fun _ => alg _) (wild_le 𝔬 md) unr reps sum (φ := (Witt p).subtype) 
    (fun i l n hn => by rw [hf]; exact term_eq 𝔬 md χ hn) ne
  refine ⟨P ∘ (primes 𝔫 md.2).symm, l, l0, (Equiv.hasProd_iff _).2 prod, (primes 𝔫 md.2).surjective.forall.2 fun v => ?_, e⟩
  rw [Function.comp, Equiv.symm_apply_apply, hP, MonoidHom.comp_apply, rc_unif 𝔫 md.2 v.2]; rfl

theorem far_frac {O : Type} [CommRing O] [IsCNL O] [PComplete p O] [Ints p O] {a b : O⟦X⟧} {y : 𝕆 O} (u : IsUnit (𝕆.of O b)) (h : y * 𝕆.of O b = 𝕆.of O a) :
    ArtinSoluble.L.Bdry.IsOver y ∧ ∀ᶠ t in EF.Op.EulerCycleRatio.far p, evZ t.2 b ≠ 0 ∧ boundaryValueAtZeta t.2 y = evZ t.2 a / evZ t.2 b := by
  have := Val.regular p O
  let d (s : O⟦X⟧) : OverconvergentRing O := algebraMap O⟦X⟧ (ArtinSoluble.L.Bdry.dagger (Val.𝔪 O) .X) s
  obtain ⟨c, e⟩ := u.exists_right_inv
  obtain ⟨c, rfl⟩ := OverconvergentRing.isOver_iff.1 ((d b).isOver.of_mul_eq_one (y := c) e)
  obtain rfl : y = (d a * c).out := by rw [← mul_one y, ← e, ← mul_assoc, h, map_mul]; rfl
  have e : d b * c = OverconvergentRing.C 1 := OverconvergentRing.inj (by rw [map_mul, map_one, map_one]; exact e)
  refine ⟨OverconvergentRing.isOver _, ?_⟩
  filter_upwards [OverconvergentRing.at_ops p (d a) c, OverconvergentRing.at_ops p (d b) c, OverconvergentRing.at_C p (O := O), OverconvergentRing.conv p (O := O) 0] with t ⟨_, h₁⟩ ⟨_, h₂⟩ one cv
  have k s : (d s).at t = evZ t.2 s := cv.val_algebraMap s
  rw [e, one, map_one, k] at h₂
  exact ⟨left_ne_zero_of_mul_eq_one h₂.symm, h₁.trans (by rw [k, eq_inv_of_mul_eq_one_right h₂.symm, div_eq_mul_inv])⟩

section
variable (W : Type) [CommRing W] [IsCNL W] [PComplete p W] [Algebra (Witt p) W]

def chr (z : 𝔫.fld) : 𝕀 W 𝔬.X.H := Det.taut W (eps p .univ ℤ_[p]) (lc 𝔫 𝔬.X) (atJ (jj 𝔬) z)
def cst : Witt p →+* 𝕀 W 𝔬.X.H := (algebraMap W⟦X⟧ _).comp (PowerSeries.C.comp (algebraMap _ W))

theorem red_π (v) : Det.red W _ (chr 𝔬 W ((dat 𝔬).π v)) ≠ 1 := fun h => (dat 𝔬).eps_π (cop 𝔬) 𝔫.X v <| by
  rw [chr, Det.red_taut] at h
  obtain ⟨g, e, -⟩ := 𝔫.exists_artin fun _ => atJ (jj 𝔬) ((dat 𝔬).π v : 𝔫.fld)
  have e := eps_eq 𝔫 (a := atJ (jj 𝔬) ((dat 𝔬).π v : 𝔫.fld)) (e 𝔬.X)
  rw [e] at h ⊢
  exact Det.eps_eq_one_of_ulog_eq_one (Det.eq_one_of_onePow h)

theorem charP : CharP (ResidueField W)⟦X⟧ p := (CharP.charP_iff_prime_eq_zero hp.out).2 <| by
  rw [← map_natCast (PowerSeries.C.comp (residue W)), RingHom.comp_apply, (residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p W), map_zero]

theorem isUnit_den : IsUnit (inc W _ ((dat 𝔬).den (chr 𝔬 W))) := by
  have := charP (p := p) W
  rw [Det.isUnit_inc, Dat.map_den]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => sub_ne_zero.2 (red_π 𝔬 W v).symm) (pow_ne_zero _ (mt (CharP.cast_eq_zero_iff _ p _).1 (cop 𝔬)))

theorem isUnit_num : IsUnit (inc W _ ((dat 𝔬).num (cst 𝔬 W) (chr 𝔬 W))) := by
  have := charP (p := p) W
  obtain ⟨ζ, h⟩ : ∃ ζ : 𝔫.fld, IsPrimitiveRoot ζ p := 𝔫.X.mu
  rw [Det.isUnit_inc, Dat.map_num]
  refine (dat 𝔬).num_ne h (cop 𝔬) ((Det.red W _).comp (cst 𝔬 W)) (fun b b0 u k => ?_) (fun b => (((Group.isUnit _).map (Det.taut W _ _)).map _).ne_zero) (red_π 𝔬 W)
  rw [chr, chr, Det.red_taut, Det.red_taut, wildIdele_mul b0 k.ne, map_mul, eps_wildIdele_eq_one_of_unit (cop 𝔬) (show Side p 𝔫.fld from 𝔫.X) k, mul_one]

def unit : (𝔸 W 𝔬.X.H)ˣ := (isUnit_den 𝔬 W).unit / (isUnit_num 𝔬 W).unit

theorem unit_mul : (unit 𝔬 W).1 * inc W _ ((dat 𝔬).num (cst 𝔬 W) (chr 𝔬 W)) = inc W _ ((dat 𝔬).den (chr 𝔬 W)) :=
  congrArg Units.val (div_mul_cancel (isUnit_den 𝔬 W).unit (isUnit_num 𝔬 W).unit)

variable {W} in
theorem map_unit {R : Type} [CommRing R] (φ : 𝔸 W 𝔬.X.H →+* R) {f : Witt p → R} {c : 𝔫.fld → R} (hf : ∀ w, φ (algebraMap _ _ (𝕆.of W (.C (algebraMap _ W w)))) = f w)
    (hc : ∀ z, φ (Iwasawa.of _ (lc 𝔫 𝔬.X (atJ (jj 𝔬) z))) * φ (algebraMap _ _ (𝕆.of W (cyclotomicTwistIdele p W (atJ (jj 𝔬) z)).1)) = c z) :
    IsUnit ((dat 𝔬).num f c) ∧ φ (unit 𝔬 W).1 * (dat 𝔬).num f c = (dat 𝔬).den c := by
  have hf w : φ (inc W _ (cst 𝔬 W w)) = f w := (congrArg φ (Iwasawa.mapCoeff_algebraMap ..)).trans (hf w)
  have hc z : φ (inc W _ (chr 𝔬 W z)) = c z := by
    rw [← hc, ← map_mul, ← Iwasawa.mapCoeff_of (𝕆.of W), ← Iwasawa.mapCoeff_algebraMap, ← map_mul]; rfl
  simpa only [map_mul, Dat.map_num, Dat.map_den, hf, hc] using And.intro ((isUnit_num 𝔬 W).map φ) (congrArg φ (unit_mul 𝔬 W))

variable {W} in
theorem unit_congr {R : Type} [CommRing R] {φ ψ : 𝔸 W 𝔬.X.H →+* R} (h : ∀ s, φ (algebraMap _ _ (𝕆.of W s)) = ψ (algebraMap _ _ (𝕆.of W s)))
    (k : ∀ a, φ (Iwasawa.of _ (lc 𝔫 𝔬.X (ArtinAllFields.Cx.part (wild 𝔨.j 𝔫.fld) a))) = ψ (Iwasawa.of _ (lc 𝔫 𝔬.X (ArtinAllFields.Cx.part (wild 𝔨.j 𝔫.fld) a)))) : φ (unit 𝔬 W).1 = ψ (unit 𝔬 W).1 := by
  rw [← 𝔬.j_eq] at k
  have a := map_unit 𝔬 ψ (fun _ => rfl) fun _ => rfl
  exact a.1.mul_right_cancel ((map_unit 𝔬 φ (fun _ => h _) fun _ => congrArg₂ _ (k _) (h _)).2.trans a.2.symm)

theorem has_unit [Ints p W] [Fits p W] (md : Mod 𝔬.X S) (x : OneSidedWeightCharacter k 𝔨 S W) : x.Has (x.ev (glob _ S (unit 𝔬 W).1)) fun _ χ y =>
    ∀ (I : Type) [Fintype I] (a : I → (Af 𝔫.fld)ˣ) (s : I → ℂ_[p]), IsReps a → (∀ i, IsSer 𝔬 (test (fun g => (χ g).1) (a i)) (s i)) → IsPartialLValueAtZero B χ (y * ∑ i, s i) := by
  have e₁ s : x.ev.comp (glob 𝔬.X S) (algebraMap _ _ (𝕆.of W s)) = 𝕆.of x.O (s.map x.i) :=
    (congrArg x.ev (AlgHom.commutes ..)).trans ((congrArg (evAt x.ψ) (Iwasawa.mapCoeff_algebraMap ..)).trans ((ArtinAllFields.Pt.ofChr_algebraMap ..).trans (𝕆.map_of x.i s)))
  have e₂ g : x.ev.comp (glob 𝔬.X S) (Iwasawa.of _ g) = algebraMap x.O _ (x.ψ (S.art (𝔬.X.mapH S le_rfl g))).1 :=
    (congrArg x.ev (Iwasawa.push_of ..)).trans ((congrArg (evAt x.ψ) (Iwasawa.mapCoeff_of ..)).trans (ArtinAllFields.Pt.ofChr_of _ (Det.small p fun g => by
      have := Ideal.mem_map_of_mem (algebraMap x.O (𝕆 x.O)) (x.small g)
      rwa [← 𝕆.maximalIdeal_eq, map_sub, map_one] at this) _))
  have := map_unit 𝔬 (x.ev.comp (glob 𝔬.X S)) (f := fun w => 𝕆.of x.O (.C (x.i (algebraMap _ W w))))
    (c := fun z => 𝕆.of x.O ((cyclotomicTwistIdele p x.O (atJ (jj 𝔬) z)).1 * .C (x.ψ (rc 𝔫 S (atJ (jj 𝔬) z))).1)) (fun w => by rw [e₁, PowerSeries.map_C]) fun z => by
      rw [e₁, e₂, art_mapH_lc_atJ_eq_rc 𝔬 md, map_mul, 𝕆.of_C, mul_comm]; exact congrArg (𝕆.of x.O · * _) (Det.map_onePow x.i _)
  rw [← Dat.map_num, ← Dat.map_den] at this
  obtain ⟨ov, far⟩ := far_frac (p := p) this.1 this.2
  refine ⟨ov, (EF.Op.EulerCycleRatio.eventually_far.1 (far.and (EF.Op.EulerCycleRatio.far_hom p x.O))).mono fun n h ζ χ at' I _ a s reps ser => ?_⟩
  obtain ⟨h, f, e, rt⟩ := h ζ at'.1
  have e : evZ ζ = f := e
  have fc (a : x.O) : f (.C a) = Ints.e a := e ▸ (tsum_eq_single 0 fun n h => by simp [PowerSeries.coeff_C, h]).trans (by simp)
  have sj : Function.Surjective S.toCl := ArtinSoluble.toCl_surjective _ _
  simp only [e, Dat.map_num, Dat.map_den, map_mul, fc, x.e_i, Fits.e_witt, RingHom.comp_apply] at h
  rw [h.2]
  refine isPartialLValueAtZero_sum 𝔬 md (sj.forall.2 fun g => B.range_ι.ge ?_) (fun z => ?_) h.1 reps ser
  · obtain ⟨ξ, -, k⟩ := x.wt
    obtain ⟨y, hy⟩ := ArtinSoluble.Z.PadicHeckeCharacter.exists_coe (IsIntegral.of_pow (NeZero.pos (p ^ (2 * n))) ((rt (unitLog₂ (F.ε g))).symm ▸ isIntegral_one) : IsIntegral (PadicAlgCl p) (f (onePow x.O (unitLog₂ (F.ε g))).1))
    exact ⟨y * ξ g, by rw [at'.2, e, k, map_mul, hy]; rfl⟩
  obtain ⟨g, k⟩ := sj (rc 𝔫 S (atJ (jj 𝔬) z))
  rw [← k, at'.2, e, ← eps_eq 𝔫 k.symm]; rfl
end

end ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneTateIntegral
