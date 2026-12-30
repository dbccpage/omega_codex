import Gln.GaussianModel.Arakelov.Currents.CycleModels.SheafRanks
import Gln.GaussianModel.Arakelov.Digits.SquareOfVariety
import Gln.GaussianModel.Varieties.Transfer.Koszul

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Current
open Filter Function Finset MulOpposite GaussianFoundations.Laurent Locus Matrix
open QuaternionForms (VField 𝒪 Rk)
open GaussianVarieties (Qbar Germs Blocks Problem)
open GaussianVarieties.Transfer (Face outside cycleMarks cycleCoefs)
open GaussianVarieties.Jets (kos kos_apply kos_kos)
open Fintype (card)
variable {F R E X α : Type} [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {τ : Maass.Scale} [Divisible τ] {S : Blocks} [Nonempty S.ι]
  [Fintype α]

theorem room_pos (S : Blocks) : (0 : ℚ) < S.room + 2 := by positivity

namespace Corner
variable (U : Face S)

def poly : S.Poly Qbar := ∏ k ∈ U, S.axes Qbar 1 k

theorem poly_mem : poly U ∈ S.forms Qbar fun _ => #U :=
  (congrArg (S.forms Qbar) (by ext; simp)).le (MvPolynomial.IsWeightedHomogeneous.prod U _ _ fun k _ => S.axes_mem Qbar 1 k)

theorem sec : S.locus.Sec (#U • .unit) (complexify S (poly U)) := ⟨(congrArg S.locus.deg (by ext; simp)).le ⟨_, complexify_mem (poly_mem U), rfl⟩, fun v => by
  simpa [poly, Blocks.axes, complexify, -Blocks.locus_reduce] using prod_le_one₀ (by intros; positivity) fun _ _ => prod_le_one₀ (by simp) fun _ _ => norm_le_one v _⟩

variable (τ)

theorem mem : ↑(fun i : τ => complexify S (poly U) ^ τ.N i) ∈ (S.locus.singles τ).deg (#U • .unit) := Small.mem (.of_sec (.of_forall fun _ => (sec U).pow _)) (nsmul_mem unit_mem _)

def form : S.locus.tame τ := ⟨_, (mem τ U).1⟩

variable {τ}

theorem form_erase {k} (h : k ∈ U) : form τ (U.erase k)ᶜ = form τ Uᶜ * form τ {k} := Subtype.ext (congrArg Germ.ofFun (funext fun _ => by simp [poly, h, mul_pow, mul_comm]))

theorem reduce_pow (n) : S.reduce (poly Uᶜ) ^ n = S.monomial (fun _ => n) (S.exponents (outside U)) := by
  simp [Blocks.monomial_exponents, Blocks.toric, outside, poly, Blocks.axes, prod_pow, -mem_compl]

theorem regular {f} (h : f * poly Uᶜ ∈ S.ideal Qbar) : f ∈ S.ideal Qbar := Ideal.Quotient.eq_zero_iff_mem.1 <| S.eq_zero_of_monomial (f := S.reduce f) <| by
  rw [← reduce_pow U 1, pow_one, ← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.2 h

variable (moving : ∀ k, S.moving k) (i : τ)
include moving

theorem mul_mem_shift (m : S.Mark) : marked m i ≤ Submodule.comap (.mulLeft _ (complexify S (poly Uᶜ) ^ τ.N i)) (marked (m.shift (S.exponents (outside U))) i) :=
  Ideal.span_le.2 <| Set.image_subset_iff.2 fun f ⟨⟨_, h⟩, k⟩ => Ideal.subset_span ⟨f * poly Uᶜ ^ τ.N i,
    ⟨⟨_, MvPolynomial.IsWeightedHomogeneous.mul h (.pow (poly_mem _) _)⟩, by
      rw [map_mul, map_pow, reduce_pow, ← show S.units (τ.N i) = fun _ => τ.N i from funext (ite_eq_left <| moving ·)]; exact Blocks.Mark.mul_mem_shift.2 k⟩, by simp [mul_comm]⟩

theorem mem_divisor (k) : complexify S (poly Uᶜ) ^ τ.N i ∈ marked (.divisor (S.exponents (outside U)) k) i := by
  refine Ideal.subset_span ⟨_, ⟨⟨_, MvPolynomial.IsWeightedHomogeneous.pow (poly_mem Uᶜ) (τ.N i)⟩, ?_⟩, map_pow ..⟩
  rw [map_pow, reduce_pow, Blocks.monomial, Fintype.prod_sigma]
  simp only [← map_pow, ← map_prod]
  refine Ideal.mem_map_of_mem _ (Ideal.prod_mem _ (mem_univ k) (Ideal.mem_iSup_of_mem k ?_))
  simpa [Blocks.Mark.divisor, Blocks.units, moving, pow_mul, prod_pow] using Ideal.mem_map_of_mem (MvPolynomial.rename (R := Qbar) (τ := S.Var) (⟨k, ·⟩))
    ((GaussianVarieties.Factor.Mark.mul_mem_cons (m := []) (E := (S.exponents (outside U) ⟨k, ·⟩)) (u := τ.N i) (f := 1)).2 (by simp [GaussianVarieties.Factor.Mark.mem_ideal, GaussianVarieties.Factor.Mark.product]))

end Corner

namespace Infinite
variable (𝔓 : Infinite τ γ E)

section
variable (Q : Grid X S.locus τ) [fits : Q.Fits] {a : S.ι → ℚ}

theorem act_injective {p} {n : ℕ} (m : p ∈ S.forms Qbar fun _ => n) (reg : ∀ {f}, f * p ∈ S.ideal Qbar → f ∈ S.ideal Qbar) (pos : 0 ≤ a) {w} (h : w ∈ 𝔓.mark Q ⊤ a)
    (z : 𝔓.act Q.sample ↑(fun i : τ => complexify S p ^ τ.N i) * w = 0) : w = 0 := by
  have := base (S.var Qbar) fits.moving
  let e := S.embedded Qbar
  obtain ⟨B, basis, mono⟩ := Digit.exists_monomial_basis (d := S.dim) (S.var Qbar)
  have mono g p : ∃ m, B.vec g p = e.reduce (.monomial m 1) := (mono g p).elim fun m e => ⟨m.1, e⟩
  have place a := Fits.nonempty (Λ := Q.Λ) ((congrArg _ fits.card).mpr (fits_frame (τ := τ) B a))
  obtain ⟨⟨P⟩, ⟨P'⟩⟩ := place a, place (a + n)
  have l : 0 ≤ a + n := add_nonneg pos n.cast_nonneg'
  have mem : e.reduce p ∈ _ := (e.deg_eq _).ge ⟨p, m, rfl⟩
  have digits := Digits.power (u := τ.N) (e.reduce p) .refl
  have deg (i : τ) : degree (S.var Qbar) a i + τ.N i • e.degree (fun _ => n) = degree (S.var Qbar) (a + n : S.ι → ℚ) i := by
    rw [← map_nsmul, ← map_add]; refine congrArg _ (funext fun k => ?_)
    rw [Pi.add_apply a, Pi.natCast_apply, mul_add, ← Nat.cast_mul, Nat.ceil_add_natCast (mul_nonneg (by simp) (pos k))]; simp
  obtain ⟨v, ⟨u, top⟩, rfl⟩ := 𝔓.expand_onto Q mono basis pos P h
  obtain ⟨-, -, -, k⟩ := 𝔓.expand_mul Q mono pos l P P' (digits.admissible .refl) (.of_forall fun i => by rw [← deg, add_sub_cancel_left]; exact (S.var Qbar).pow_mem mem _)
  have zero := 𝔓.expand_injective Q mono basis l P' (k v).1 (zero_mem _) ((k v).2.trans (by simpa only [map_pow, map_zero, toComplex_reduce] using z))
  obtain ⟨L, inv, dig⟩ := Digit.exists_left_inverse B (Field.toIsField _) (z := ⟨_, _, mem⟩) <| mem_nonZeroDivisors_iff_right.2 <| e.surjective.forall.2 fun f h =>
    e.reduce_eq_zero.2 (reg (e.reduce_eq_zero.1 ((map_mul ..).trans h)))
  replace zero := congr($zero ᵥ* 𝔓.real.legs.mat Q.legs P' P fun i => L _ _ (τ.N i))
  rw [vecMul_vecMul, zero_vecMul, 𝔓.real.legs.mat_mul _ _ _
    (Digit.entries_of (digits₂_iff.2 (B.mat_digits _ _ (short_degree.comp _) (short_degree.comp _) (digits.comp _))) (.of_forall fun _ => rfl) fun _ _ => admissible_iff_adm.1)
    (Digit.entries_of (dig τ _ _ _ _ short_degree short_degree .refl) (.of_forall fun _ => rfl) fun _ _ => admissible_iff_adm.1),
    funext fun i => (inv _ _ _ (deg i)).trans (show _ = 1 by ext; simp [Digit.Frame.mat, basis _, one_apply, eq_comm])] at zero
  rw [show v = 0 by simpa [← top, 𝔓.real.legs.mat_mul _ _ _ (.one RingClosed.one) (.one RingClosed.one)] using zero, map_zero]

theorem rk_sheaf (W : Problem S F α) (pos : ∀ i, 0 < a i) (n : ℕ) : Rk ((𝔓.sheaf Q W).obj ((a, 0) + n • MetrisedLineBundle.unit)) ⊥ = .ofReal (γ.dim W (a · + n)) := by
  have := 𝔓.rank_sheaf Q W (a := a + n) fun i => add_pos_of_pos_of_nonneg (pos i) n.cast_nonneg
  rw [← natCast_zsmul, Sheaf.add_units, Int.cast_natCast, ← ENNReal.ofReal_toReal (Sheaf.rk_ne_top _ le_rfl _), ← Sheaf.rank, this]; simp

theorem rk_cycles [DecidableEq α] {J : Type} (m : J → S.Mark) (f : J → α → F) (pos : 0 ≤ a) :
    Rk (chains _ (𝔓.sheaf Q (.range fun j => (m j, f j))).obj .unit (a, 0) ⊓ (kos fun j => (𝔓.host α Q).space.form (Corner.form τ {j})).ker) ⊥ ≤
      Rk ((𝔓.sheaf Q (.range fun j => (cycleMarks α m j, cycleCoefs f j))).obj ((a, 0) + (S.width + 1) • MetrisedLineBundle.unit)) ⊥ := by
  obtain ⟨φ, eq⟩ : ∃ φ : (Face S → α → X → E) →ₗ[(𝒪 E)ᵐᵒᵖ] Face S × α → X → E, ∀ c p, φ c p = (𝔓.space Q.sample).form (Corner.form τ p.1ᶜ) (c p.1 p.2) :=
    ⟨.pi fun p => (𝔓.space Q.sample).form (Corner.form τ p.1ᶜ) ∘ₗ .proj p.2 ∘ₗ .proj p.1, fun _ _ => rfl⟩
  have deg (U : Face S) : ((a, 0) + (S.width + 1) • MetrisedLineBundle.unit : MetrisedLineBundle S.Var S.ι) = (a, 0) + #U • MetrisedLineBundle.unit + #Uᶜ • MetrisedLineBundle.unit := by
    rw [add_assoc, ← add_smul, card_add_card_compl, Fintype.card_fin]
  refine Rk.le_of_map φ (fun c h => ?_) fun c h z => funext₂ fun U p => 𝔓.act_injective Q (Corner.poly_mem Uᶜ) (Corner.regular U) (add_nonneg pos (nsmul_nonneg zero_le_one _))
    ((mem_sheaf.1 (h.1 U trivial)).1 p).1 ((eq c (U, p)).symm.trans (congrFun z (U, p)))
  have k U := mem_sheaf.1 (h.1 U trivial)
  refine mem_sheaf.2 ⟨fun p => ?_, Set.forall_mem_range.2 ?_⟩
  · rw [eq, deg p.1]; exact ⟨stable_mark.mem (Corner.mem τ _) _ _ ((k p.1).1 p.2).1, stable_integral.mem (Corner.mem τ _) _ _ ((k p.1).1 p.2).2⟩
  rintro ⟨U, j | ⟨_ | j, p⟩⟩ <;> rw [row_apply, deg U]
  · rw [Fintype.sum_prod_type, Fintype.sum_eq_single U (by simp +contextual [cycleCoefs])]
    have row := (k U).2 (m j, f j) ⟨j, rfl⟩
    have mul := act_mark (𝔓 := 𝔓) (Q := Q) (J := marked (m j)) (I := marked ((m j).shift (S.exponents (outside U)))) (Corner.mem τ Uᶜ)
      (.of_forall (Corner.mul_mem_shift U fits.moving · (m j))) ((a, 0) + #U • MetrisedLineBundle.unit : MetrisedLineBundle S.Var S.ι).1
    refine Set.mem_of_eq_of_mem (s := 𝔓.mark Q _ _) (y := (𝔓.space Q.sample).form (Corner.form τ Uᶜ) (𝔓.row (RamanujanBound.copyAlong (half 1) ∘ f j) (c U))) ?_ (mul row)
    simp only [row_apply, map_sum, Space.comm, eq, Function.comp_apply, cycleCoefs, ite_true]
  · refine Set.mem_of_eq_of_mem (s := 𝔓.mark Q _ _) (.trans ?_ ((congrArg ((𝔓.space Q.sample).form (Corner.form τ Uᶜ)) (congrFun₂ h.2 U p)).trans (map_zero _))) (zero_mem _)
    rw [Fintype.sum_prod_type_right, Fintype.sum_eq_single p (by simp +contextual [cycleCoefs])]
    simp only [Function.comp_apply, cycleCoefs, ite_true, map_intCast, op_intCast, Int.cast_smul_eq_zsmul]
    rw [← RamanujanBound.Koszul.d_eq_sum, RamanujanBound.Koszul.d_apply, kos_apply, Finset.sum_apply, map_sum]
    refine sum_congr rfl fun j i => ?_
    rw [eq, Corner.form_erase U i, map_mul, Pi.one_apply, one_smul, Pi.smul_apply, map_zsmul]; rfl
  rw [Fintype.sum_eq_single (U, p) fun _ n => by simp [cycleCoefs, n]]
  exact coef_mem_mark _ (eq c (U, p) ▸ act_mark (Corner.mem τ Uᶜ) (.of_forall fun i _ _ => Ideal.mul_mem_right _ _ (Corner.mem_divisor U fits.moving i j)) _ ((k U).1 p).1)

theorem koszulHomologySize_corner_le_defect {W : Problem S F α} (fin : W.Finite) (big : ∀ i, S.room < a i) :
    koszulHomologySize Rk (fun j => (𝔓.host α Q).space.form (Corner.form τ {j})) (𝔓.sheaf Q W).obj .unit (a, 0) ≤ .ofReal (γ.defect W (a ·)) := by
  classical
  obtain ⟨n, m, f, rfl⟩ : ∃ (n : ℕ) (m : Fin n → _) (f : Fin n → _), Set.range (fun j => (m j, f j)) = W := let ⟨n, w, e⟩ := fin.fin_embedding; ⟨n, (w · |>.1), (w · |>.2), e⟩
  have pos i := S.room.cast_nonneg.trans_lt (big i)
  have le := (𝔓.rk_cycles Q m f (pos · |>.le)).trans_eq (𝔓.rk_sheaf Q _ pos _)
  have all : Rk (chains (Fin (S.width + 1)) (𝔓.sheaf Q (.range fun j => (m j, f j))).obj .unit (a, 0)) ⊥ = _ :=
    .trans (by rw [Submodule.pi_univ_bot]) ((Rk.pi _ fun _ => ⊥).trans (sum_congr rfl fun U _ => 𝔓.rk_sheaf Q (.range fun j => (m j, f j)) pos #U))
  rw [GaussianVarieties.Transfer.defect_eq S.divides_room (fun i => mod_cast big i), GaussianVarieties.Transfer.expected, ENNReal.ofReal_sub _ (sum_nonneg fun _ _ => γ.dim_nonneg)]
  refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => γ.dim_nonneg, ← all, ← Rk.map_add_ker (kos fun j => (𝔓.host α Q).space.form (Corner.form τ {j})), ← add_assoc, two_mul,
    ENNReal.ofReal_add γ.dim_nonneg γ.dim_nonneg]
  refine add_le_add (le_of_eq_of_le (Rk.add_of_le ?_ bot_le) le) le
  rintro _ ⟨c, h, rfl⟩
  exact ⟨Sheaf.kos_mem (fun j => (𝔓.sheaf Q _).stable.mem (Graded.cast (Corner.mem τ {j}) (one_smul ..))) c h, kos_kos (fun _ _ => Space.commute ..) c⟩

end

variable (S) in
theorem exists_defect : ∃ n : ℕ, ∀ {X α : Type} [Fintype α] (Q : Grid X S.locus τ) [Q.Fits] {W : Problem S F α} {a : S.ι → ℚ} {ε}, W.Finite → S.room + 2 ≤ a →
    (∀ k ≤ n, γ.defect W (a · + k) ≤ ε) → (𝔓.sheaf Q W).defect a ≤ .ofReal (n * ε) := by
  obtain ⟨n, far, big⟩ := ((eventually_ge_atTop (card (Fin (card S.Var + 1)) + Graded.Axes.reach S.width (card S.Var + 2))).and
    (eventually_ge_atTop (Graded.Axes.loss S.width (card S.Var + 2) * 2 ^ card (Fin (card S.Var + 1))))).exists
  refine ⟨n, fun {_ α _} Q _ W a ε fin low small => ?_⟩
  have sec (j) : S.locus.Sec .unit (complexify S (Corner.poly {j})) := (Corner.sec {j}).cast (one_smul ..)
  have axis j : S.locus.Small (τ := τ) .unit (complexify S (Corner.poly {j}) ^ τ.N ·) := .of_sec (.of_forall fun _ => (sec j).pow _)
  have := koszulHomologySize_le (L := (𝔓.sheaf Q W).obj) (ρ := (𝔓.host α Q).space.form) (y := fun j => Corner.form τ {j}) (z := fun j => ⟨_, ((S.locus.frame τ).mem j).1⟩) (u := .unit) (v := .unit)
    (c := card S.Var + 2) (a := (a, 0)) (ε := .ofReal ε) Rk (by simp) (fun j => (𝔓.sheaf Q W).stable.mem ((axis j).mem unit_mem))
    (fun j => (𝔓.sheaf Q W).stable.mem ((S.locus.frame τ).mem j)) (fun j => ?_) fun p i q j => ?_
  · rw [ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast]; exact this.trans (mul_le_mul' (mod_cast big) le_rfl)
  · obtain ⟨g, m, e⟩ := (multiple_seq le_rfl ((S.locus.small τ).pow_mem (axis j) _)).mem (nsmul_mem unit_mem _) fun _ => unit_mem
    exact ⟨fun k => ⟨_, (m k).1⟩, fun k => (𝔓.sheaf Q W).stable.mem (m k), Subtype.ext ((AddSubmonoidClass.coe_finsetSum ..).trans e)⟩
  rw [show ((a, 0) + p • MetrisedLineBundle.unit + q • MetrisedLineBundle.unit : MetrisedLineBundle S.Var S.ι) = (a + (p + q : ℕ), 0) by ext <;> simp [add_assoc]]
  exact (𝔓.koszulHomologySize_corner_le_defect Q fin fun k => (lt_add_of_pos_right _ two_pos).trans_le (le_add_of_le_of_nonneg (low k) (Nat.cast_nonneg _))).trans
    (ENNReal.ofReal_le_ofReal (by simpa using small (p + q) (by omega)))

end Infinite
end Arakelov.Current
