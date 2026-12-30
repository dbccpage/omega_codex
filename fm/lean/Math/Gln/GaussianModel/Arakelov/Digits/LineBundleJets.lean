import Gln.GaussianModel.Arakelov.Digits.NarrowBundles
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Arakelov.Digit
open Finset Filter Topology Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
open MvPowerSeries (C monomial)
variable {R I : Type} [CommRing R] {d : ℕ} {u : I → ℕ}

theorem tendsto_mono : Tendsto (fun t : ℕ => (card (Mono d t) / t ^ d : ℝ)) atTop (𝓝 (1 / d.factorial)) := by
  have this t : d.factorial * card (Mono d (t + 1)) = ∏ j ∈ range d, (t + 1 + j) := by
    rw [← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose, ← Nat.sum_range_multichoose,
      Fintype.card_of_subtype ((range (t + 1)).biUnion (finsuppAntidiag univ)) (by simp [Finsupp.degree_eq_sum]), card_biUnion fun _ _ _ _ ne => by simp +contextual [disjoint_left, ne]]
    simp [card_finsuppAntidiag_nat_eq_multichoose]
  have lim := (tendsto_finsetProd (range d) fun j _ => (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ)).const_add 1).div_const (d.factorial : ℝ)
  rw [add_zero, prod_const_one] at lim
  refine lim.congr' ((eventually_gt_atTop 0).mono fun t pos => ?_)
  replace this := congr(($(this (t - 1)) : ℝ))
  simp only [Nat.sub_add_cancel pos, Nat.cast_prod, Nat.cast_mul, Nat.cast_add] at this
  simp only [one_add_div (Nat.cast_ne_zero (R := ℝ) |>.2 pos.ne'), prod_div_distrib, ← this, prod_const, card_range]; field_simp

theorem choose_le {q t j : ℕ} (l : j ≤ t) : (q * (q * t)).choose j ≤ 6 ^ (q * t) := by
  rw [← Nat.cast_le (α := ℝ)]
  calc _ ≤ (q : ℝ) ^ j * ((q * t : ℕ) ^ j / j.factorial) := (Nat.choose_le_pow_div ..).trans_eq (by push_cast; ring)
    _ ≤ (2 ^ q) ^ t * 3 ^ (q * t) := mul_le_mul (mod_cast (Nat.pow_le_pow_left Nat.lt_two_pow_self.le j).trans (Nat.pow_le_pow_right (by simp) l))
      ((Real.pow_div_factorial_le_exp _ (by positivity) j).trans (by rw [← Real.exp_one_pow]; gcongr; exact Real.exp_one_lt_three.le)) (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, ← mul_pow]; norm_num

theorem Admits.range {t : I → ℕ} {f : I → ℕ → Series d R} (s : Short u t) (h : Admits (I := Σ i, Fin (t i)) (u ·.1) fun p => f p.1 p.2) : Admits u fun i => ∑ j ∈ range (t i), f i j :=
  have : CardHasFewDigits u (Fin <| t ·) := ⟨by simpa using s.hasFewDigits_of_short⟩
  (Admits.sum (f := fun i (j : Fin (t i)) => f i j) h).congr fun _ => (sum_range _).symm

def mulMatrix (t : ℕ) (f : Series d R) : Matrix (Mono d t) (Mono d t) R := .of fun γ => cut t (monomial γ.1 1 * f)

theorem mulMatrix_mul {t} {f g : Series d R} (h : cut t (f * g) = cut t 1) : mulMatrix t f * mulMatrix t g = 1 := funext fun γ => by
  have (y : Mono d t → R) : y ᵥ* mulMatrix t g = cut t (poly y * g) := by
    rw [vecMul_eq_sum, poly_apply, sum_mul, map_sum]
    exact sum_congr rfl fun γ _ => ((cut t).map_smul (y γ) (monomial γ.1 1 * g)).symm.trans (by rw [← smul_mul_assoc, ← map_smul, smul_eq_mul, mul_one])
  refine (this (cut t (monomial γ.1 1 * f))).trans ((cut_mul (cut_poly (cut t (monomial γ.1 1 * f))) g).trans ?_)
  rw [mul_rotate, cut_mul h]; ext; simp [cut, MvPowerSeries.coeff_monomial, Matrix.one_apply, Subtype.val_inj, eq_comm]

namespace Shift
variable (T : Shift R d)

def binomial (n t : ℕ) (r : R) : Series d R := ∑ j ∈ range t, (T.θ r - C r) ^ j * C (r ^ (t - j) * n.choose j)

theorem cut_binomial {n t} (l : t ≤ n) (r) : cut t (C r ^ (n - t) * T.binomial n t r) = cut t (T.θ r ^ n) := by
  rw [← sub_add_cancel (T.θ r) (C r), add_pow, ← sum_range_add_sum_Ico _ (l.trans n.le_succ), map_add, (cut_eq_zero (f := ∑ j ∈ Ico t _, _)).2, add_zero, binomial, mul_sum]
  · exact congrArg _ (sum_congr rfl fun j m => by rw [← Nat.sub_add_sub_cancel l (mem_range.1 m).le]; simp; ring)
  · exact sum_mem fun j m => Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (high_anti (mem_Ico.1 m).1 (high_pow (Ideal.pow_mem_pow (by simp [mem_high_one, T.const]) j))))

theorem admits_binomial (q t : I → ℕ+) (r) : Admits (fun i => q i * t i) fun i => T.binomial (q i * (q i * t i)) (t i) r := by
  have s : Short (fun i => q i * t i) (t ·) := Short.refl.mono fun i => Nat.le_mul_of_pos_left _ (q i).pos
  have s' := (s.comp Sigma.fst).mono fun p : Σ i, Fin (t i) => Nat.succ_le_of_lt p.2.2
  refine .range s (.mul ?_ (.C ((Digits.power r ((s.comp _).mono fun _ => Nat.sub_le ..)).mul (.natCast ((Short.refl.pow 6).mono fun p => choose_le p.2.2.le)))))
  simp only [sub_eq_add_neg, add_pow]
  exact .range s' (((T.digits (.power r ((s'.comp Sigma.fst).mono (·.2.2.le)))).mul (.C ((Digits.power (-r) ((s'.comp Sigma.fst).mono fun p => (Nat.sub_le p.1.2 p.2).trans (Nat.le_succ _))).mul
    (.natCast ((((s'.comp Sigma.fst).mono fun _ => Nat.le_succ _).pow 2).mono fun p => Nat.choose_le_two_pow p.1.2 p.2))))).congr (by simp [mul_assoc]))

end Shift

namespace Setup
variable {k : Type} [CommRing k] {X : Variety k} [e : Standard X] [base : Base X d] {S : Setup d X} {b c g w : X.G}

def Count.line (ν : S.Count) (g : X.G) : ℝ := ν.val 0 fun n => ⟨(⊤ : S.𝒜.Sub Unit), (n : ℕ) • g⟩

def Count.jets (ν : S.Count) (t : ℕ+ → ℕ) (a b : ℕ+ → X.G) : ℝ :=
  ν.val d (fun n => ⟨S.near (V := Unit) (t n) (a n) ⊤, b n⟩) - ν.val d fun n => ⟨S.near (V := Unit) (t n) (a n) ⊥, b n⟩

theorem Count.jets_congr (ν : S.Count) {t t' : ℕ+ → ℕ} {a a' b b' : ℕ+ → X.G} (h : ∀ᶠ n in ν.l, t n = t' n ∧ a n = a' n ∧ b n = b' n) : ν.jets t a b = ν.jets t' a' b' :=
  congrArg₂ _ (ν.congr (h.mono fun _ e => by rw [e.1, e.2.1, e.2.2])) (ν.congr (h.mono fun _ e => by rw [e.1, e.2.1, e.2.2]))

set_option maxHeartbeats 1000000 in
theorem exists_cocycle (hg : S.Big 0 g) (hw : S.Big 0 w) (le : e.degree b ≤ e.degree c) : ∃ B : ℕ, ∀ {I : Type} (q t : I → ℕ+), (∀ i, B < q i) →
    ∃ (r : ℕ) (N : _ → _ → ∀ i, Matrix (Mono d (t i)) (Mono d (t i)) X.A), S.Cocycle (fun i => q i * t i) (fun i => (q i * t i : ℕ) • r • S.x.deg) N ∧
      letI n := fun i => q i * (q i * t i)
      ∀ᶠ ν in S.counts b, ∀ p, Path ν.l n p → ν.jets (t <| p ·) (fun m => (n (p m) : ℕ) • g + (t (p m) : ℕ) • w) (fun m => (n (p m) : ℕ) • c + (t (p m) : ℕ) • w) =
        ν.at d p (S.glued N) fun i => (n i : ℕ) • c + (n i - (t i + B) : ℕ) • g + (q i * t i : ℕ) • r • S.x.deg := by
  have pg : 0 ≤ e.degree g := fun j => le_trans (by simp) (hg j)
  choose l deg unit using fun α => S.𝒜.unit α g pg
  obtain ⟨B, cancel⟩ := (eventually_all.2 fun α => eventually_all.2 fun β => (eventually_cancel (S.π β (l α))).and (eventually_cancel (S.π β (S.𝒜.s α).val))).exists
  refine ⟨B, fun {I} q t lt => ?_⟩
  let n (i) := q i * (q i * t i)
  have tu : Short (fun i => q i * t i) (t ·) := Short.refl.mono fun i => Nat.le_mul_of_pos_left _ (q i).pos
  have un : Short (n ·) fun i => q i * t i := Short.refl.mono fun i => Nat.le_mul_of_pos_left _ (q i).pos
  have tn := un.trans tu
  have room (i) : t i + B ≤ n i := le_trans (b := (q i * t i : ℕ)) (by nlinarith [lt i, (t i).pos]) (Nat.le_mul_of_pos_left _ (q i).pos)
  have low (i) := Nat.le_of_add_right_le (room i)
  have sa := (ShortDeg.smul (u := (n ·)) .refl g).add (.smul tn w)
  have big (i) : S.Big (t i) ((n i : ℕ) • g + (t i : ℕ) • w) := fun j => by
    have a := hg j; have b := hw j; have : (1 : ℤ) ≤ (n i : ℕ) := mod_cast (n i).pos
    simp at a b ⊢; nlinarith
  have := cardHasFewDigits_monomials_of_short (d := d) tn; have := S.F.cardHasFewDigits_of_shortDeg sa
  choose Z r hZ ur dZ jZ using fun α => S.exists_monomials α hw
  let τ (β i) : Matrix (S.𝒜.ι × Mono d (t i)) _ _ := .of fun p => cut (t i) ((S.T β).binomial (n i) (t i) (S.π β (l p.1)) * S.jet β (Z p.1 _ p.2))
  have dig (α) {J : Type} (φ : J → I) (γ : ∀ j, Mono d (t (φ j))) := ((hZ α).comp fun j => ⟨_, γ j⟩).unit (tu.comp φ)
  obtain ⟨r', H⟩ := (eventually_all.2 fun β => (S.𝒜.chart β).eventually_block (n := fun i => q i * t i) (r := τ β) (.of fun φ p γ => Digits.cases
    (fun α => ((((S.T β).admits_binomial q t (S.π β (l α))).comp φ).mul (S.admits_jet β (dig α φ (p · |>.2)))).cut (tu.comp φ) γ) (p · |>.1)) (.const (-(B • g))) B).exists
  choose v f uv hf df loc g' f' df' dvd using H
  let N (α β i) : Matrix _ _ X.A := l α ^ B • (f β i).submatrix (α, ·) id
  let G (i) : Matrix (S.𝒜.ι × Mono d (t i)) (Unit × _) X.A := .of fun p z => S.F.coords ((n i : ℕ) • g + (t i : ℕ) • w) (left (l p.1 ^ (n i : ℕ)) * Z p.1 _ p.2) z.2
  let D (i) := Matrix.diagonal fun p : S.𝒜.ι × Mono d (t i) => l p.1 ^ (n i - t i : ℕ)
  let F (i) : Matrix _ (S.𝒜.ι × _) X.A := .of fun p z => (D i * f z.1 i) p z.2
  have dG (i α γ) := mul_deg (left_deg (X.pow_mem (deg α) (n i))) (dZ α (t i) γ) rfl (zero_add _)
  have mG : Maps X n (fun i => (t i : ℕ) • w) G := ⟨.of fun φ p z => S.F.coords_digits _ (sa.comp φ)
    (Digits.cases (fun α => ((Digits.power (l α) .refl).map left).mul ((dig α φ (p · |>.2)).unit (un.comp φ))) (p · |>.1)), fun i p _ => S.F.coords_deg (dG i p.1 p.2) _⟩
  have mD : Maps X n (fun i => (n i - t i : ℕ) • g) D := ⟨.of fun _ _ _ => (Digits.powers l _ (Short.refl.mono (by simp))).ite (.const 0),
    fun _ _ _ => ite_mem.2 ⟨fun _ => X.pow_mem (deg _) _, fun _ => zero_mem _⟩⟩
  have row := bundle_near (V := fun _ => Unit) tn sa big .bot
  have link (α i y) : S.𝒜.lin α (D i * f α i) y = v α i • cut (t i) (S.expand α _ (S.𝒜.lin α (G i) y ⟨(), ·⟩)) := by
    rw [show (S.𝒜.lin α (G i) y ⟨(), ·⟩) = ∑ p, y p • S.π α ∘ S.F.coords _ (left (l p.1 ^ (n i : ℕ)) * Z p.1 _ p.2) from funext fun _ => .symm (Finset.sum_apply ..)]
    simp only [map_sum, map_smul, expand_gather, S.F.gather_coords (dG i _ _), smul_sum, vecMulLinear_apply, vecMul_eq_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [map_mul, jet_left, map_pow, map_pow, ← cut_mul ((S.T α).cut_binomial (low i) _), mul_assoc, ← map_pow, ← MvPowerSeries.smul_eq_C_mul, map_smul]
    ext γ; simp [D, show S.π α (f α i p γ) = _ from congrFun₂ (loc α i) p γ, τ, -Matrix.map_mul]; ring
  have ker₁ (α i y) : y ∈ S.𝒜.comap (G i) (S.near (t i) _ ⊥) α ↔ S.𝒜.lin α (D i * f α i) y = 0 := by
    rw [link, ((uv α).isUnit i).smul_eq_zero, Submodule.mem_comap, mem_near_bot, Unique.forall_iff]; rfl
  have ker {α i y} (z : S.𝒜.lin α (D i * f α i) y = 0) (δ) : S.𝒜.lin α (D i * f δ i) y = 0 := by
    rw [dvd, Matrix.mul_smul]
    exact ((row.1 i).comap (mG.2 i)).kills (cancel δ α).2 ((mD.2 i).mul (df' δ i) rfl) (fun y m => by rwa [← Matrix.mul_smul, ← dvd, ← ker₁]) ((ker₁ ..).2 z)
  let ι {α i} (β : S.𝒜.ι) : (Mono d (t i) → S.R α) →ₗ[S.R α] _ × _ → _ := .pi fun p => (if p.1 = β then 1 else 0 : S.R α) • .proj p.2
  have block (α β δ i y) : S.𝒜.lin α (D i * f δ i) (ι β y) = S.π α (l β) ^ (n i - (t i + B) : ℕ) • y ᵥ* (N β δ i).map (S.π α) := by
    ext; simp [show ∀ p, ι β y p = if p.1 = β then y p.2 else 0 from fun _ => boole_mul .., D, N, vecMul, dotProduct, Fintype.sum_prod_type, mul_sum, -Matrix.map_mul]
    exact sum_congr rfl fun _ _ => by rw [← pow_sub_mul_pow _ (Nat.le_sub_of_add_le' (room i)), Nat.sub_sub]; ring
  have sub : Short (n ·) fun i => n i - (t i + B) := Short.refl.mono (by simp)
  have co : S.Cocycle (fun i => q i * t i) (fun i => (q i * t i : ℕ) • r' • S.x.deg) N := by
    refine ⟨fun α β => ⟨((hf β).submatrix _ _).smul (.const _), fun i _ _ => X.mul_mem (X.pow_mem (deg α) B) (df ..) (add_neg_cancel_left ..)⟩, fun α => ?_⟩
    obtain ⟨x, hx, ex⟩ := (((uv α).mul (.power (unit α) (.const B))).mul (.power (ur α) tu)).inv
    obtain ⟨y, hy, ey⟩ := (Units.power (ur α) tu).inv
    obtain ⟨z, ez⟩ := (unit α).exists_left_inv
    obtain ⟨H, hH, inv⟩ : ∃ H : ∀ i, Matrix _ _ (S.R α), Digits₂ (fun i => q i * t i) H ∧ ∀ i, H i * (N α α i).map (S.π α) = 1 := by
      refine ⟨fun i => mulMatrix _ (C (x i) * (S.T α).θ (y i) * (S.T α).binomial (n i) (t i) z), .of fun φ p γ =>
        ((Admits.monomial (.const 1) _).mul ((((Admits.C hx).mul ((S.T α).digits hy)).mul ((S.T α).admits_binomial q t z)).comp φ)).cut (tu.comp φ) γ, fun i => ?_⟩
      have p := (S.T α).cut_binomial (low i)
      convert mulMatrix_mul (g := C (v α i * S.π α (l α) ^ B * r α ^ (t i : ℕ)) * (S.T α).θ (r α ^ (t i : ℕ)) * (S.T α).binomial (n i) (t i) (S.π α (l α))) ?_
      · ext γ δ
        trans cut _ ((v α i * S.π α (l α) ^ B) • ((S.T α).binomial (n i) (t i) (S.π α (l α)) * S.jet α (Z α _ γ))) δ
        · simp [N, show S.π α (f α i (α, γ) δ) = _ from congrFun₂ (loc α i) _ δ, τ]; ring
        · rw [mulMatrix, of_apply]; congr 2; exact (by rw [jZ]; simp [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.monomial_eq']; ring)
      convert cut_eq.2 (Ideal.mul_sub_mul_mem _ (cut_eq.1 (p z)) (cut_eq.1 (p (S.π α (l α))))) using 2
      · rw [mul_mul_mul_comm, mul_mul_mul_comm (C _), ← map_mul, ← map_mul, ex, ey, mul_mul_mul_comm (_ ^ _), ← mul_pow, ← map_mul C, ez]; simp
      · rw [← mul_pow, ← map_mul, ez]; simp
    refine ⟨H, hH, fun i => ⟨inv i, fun β δ => ext_iff_vecMul.2 fun y => ?_⟩⟩
    obtain ⟨s, es⟩ := ((unit α).pow (n i - (t i + B))).exists_left_inv
    have := ker (y := ι β y - S.π α (l β) ^ (n i - (t i + B) : ℕ) • s • ι α (y ᵥ* ((N β α i).map (S.π α) * H i)))
      (by simp only [map_sub, map_smul, block, smul_smul s, es]; simp [mul_assoc, inv]) δ
    simp only [map_sub, map_smul, block, smul_smul s, es, one_smul, vecMul_vecMul] at this
    rw [← sub_eq_zero]
    simp only [N, Chart.smul _ (l β ^ B), Matrix.smul_mul, vecMul_smul, ← smul_sub, map_pow] at this ⊢
    rw [smul_smul, ← pow_add] at this
    exact funext fun γ => (cancel β α).1 _ _ (congrFun this γ)
  have wide : S.Cocycle n _ N := ⟨fun α β => ⟨(co.1 α β).1.unit un, (co.1 α β).2⟩, fun α => (co.2 α).imp fun _ p => ⟨p.1.unit un, p.2⟩⟩
  have sec (α) : ∃ s : ∀ i, Module.End (S.R α) (Mono d (t i) → S.R α), Tidy (n ·) (fun i => ι α ∘ₗ s i) ∧ ∀ i y, S.𝒜.lin α (D i * f α i) (ι α (s i y)) = y ∧
      ∀ δ, S.𝒜.lin α (D i * f δ i) (ι α (s i (y ᵥ* (N α α i).map (S.π α)))) = y ᵥ* (N α δ i).map (S.π α) := by
    obtain ⟨H, hH, eq⟩ := wide.2 α
    obtain ⟨x, hx, ex⟩ := (Units.power (unit α) sub).inv
    refine ⟨fun i => x i • (H i).vecMulLinear, Tidy.comp (g := fun _ => ι α) (fun _ _ _ h => .of fun _ _ => ((Digits.const 1).ite (.const 0)).mul (h.seq ..)) ((Tidy.vecMul hH).smul hx), fun i y => ?_⟩
    simp only [LinearMap.smul_apply, map_smul, block, smul_smul, ex]
    simp [(eq i).1, mul_eq_one_comm.1 (eq i).1]
  have tc : Twist n b fun i => (n i : ℕ) • c := ⟨.smul .refl c, fun _ => by simpa only [map_nsmul] using nsmul_le_nsmul_right le _⟩
  have one := (Rule.add (S := S) (n := n) (f := G) (K := fun _ => ⊤) (N := fun i => S.near (t i) _ ⊥) (L := fun i => S.near (t i) _ ⊤)
   ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun α => by
    obtain ⟨s, tidy, eq⟩ := sec α
    refine ⟨fun i => v α i • (ι α ∘ₗ s i) ∘ₗ (cut _ ∘ₗ S.expand α _) ∘ₗ .funLeft _ _ ((), ·), (tidy.comp ((S.tidy_expand α tn sa).comp (.index _))).smul ((uv α).1.unit un),
      fun i y _ => ⟨trivial, mem_near_bot.2 fun _ => (map_sub (cut _ ∘ₗ S.expand α _) ..).trans (sub_eq_zero.2 (.trans ?_ ((link ..).symm.trans (eq i _).1)))⟩⟩
    exact ((cut _ ∘ₗ S.expand α _) ∘ₗ .funLeft _ _ ((), ·) ∘ₗ S.𝒜.lin α (G i)).map_smul ..⟩
    mG.cast .top row (bundle_near tn sa big .top) tc (tc.add tn (g := w) fun j => le_trans (by simp) (hw j))).holds
  have two := count_short (f := F) (K' := fun i => ⊤ ⊓ S.𝒜.comap (G i) (S.near (t i) _ ⊥)) ⟨by simp, fun i α y _ => lin_mem (fun p => ?_) y, fun α => ?_⟩
    ⟨.blocks (fun δ => mD.1.mul ((hf δ).unit un)) fun _ p z => ⟨z.1, p, z.2, rfl⟩, fun i p z => (mD.2 i).mul (df z.1 i) ?_ p z.2⟩ .top wide.bundle tc
    ((tc.add sub pg).add un (g := r' • S.x.deg) fun j => by have := S.pos j; simp; positivity)
    fun i α y => and_congr_right fun _ => (ker₁ ..).trans ⟨fun z => funext fun p => congrFun (ker z p.1) p.2, fun z => funext fun γ => congrFun z (α, γ)⟩
  · refine ⟨r', N, co, (one.and two).mono fun ν h p path => ?_⟩
    have := path.small (S := S) sa
    have : Small ν.l d fun m => Mono d (t (p m)) := ⟨1, path.mono fun m e => card_mono_le.trans (by rw [one_mul]; gcongr; exact (low _).trans_eq (congrArg _ e))⟩
    exact (h.1 d p path inferInstance inferInstance).symm.trans (sub_eq_of_eq_add' (h.2 d p path))
  · exact ⟨Pi.single p (S.π α (l p.1) ^ (n i - t i - B : ℕ)), by ext; simp [F, D, N, ← mul_assoc, pow_sub_mul_pow _ (Nat.le_sub_of_add_le' (room i))]⟩
  · obtain ⟨s, tidy, eq⟩ := sec α
    refine ⟨fun i => (ι α ∘ₗ s i) ∘ₗ .funLeft _ _ (α, ·), tidy.comp (.index _), fun i x m => ⟨trivial, sub_eq_zero.2 ?_⟩⟩
    obtain ⟨y, e⟩ := wide.mem.1 m
    exact funext fun p => congrFun (a := p.2) (e α ▸ e p.1 ▸ (eq i y).2 p.1)
  · rw [← Nat.sub_add_cancel (Nat.le_sub_of_add_le' (room i)), Nat.sub_sub, PNat.mul_coe]; module

theorem narrow_jets (hg : S.Big 0 g) (hw : S.Big 0 w) (le : e.degree b ≤ e.degree c) : ∃ Q : ℕ → ℕ+, Tendsto (Q · : ℕ → ℕ) atTop atTop ∧ ∀ᶠ ν in S.counts b,
    Tendsto (β := ℝ) (fun q => ν.jets (· / Q q) (fun n => (n : ℕ) • g + (n / Q q : ℕ) • w) (fun n => (n : ℕ) • c + (n / Q q : ℕ) • w) * ((Q q : ℕ) : ℝ) ^ d) atTop
      (𝓝 (ν.line (c + g) / d.factorial)) := by
  obtain ⟨B, H⟩ := exists_cocycle hg hw le
  let Q (q : ℕ) := (q + B).succPNat
  obtain ⟨r, N, co, eq⟩ := H (I := ℕ × ℕ+) (Q ·.1) (·.2) (by simp [Q])
  let n (i : ℕ × ℕ+) := Q i.1 * (Q i.1 * i.2)
  have pg : 0 ≤ e.degree g := fun j => le_trans (by simp) (hg j)
  have short : Short (n ·) fun i => (i.1 + 1) * (Q i.1 * i.2) := Short.refl.mono fun _ => Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.le_add_right ..))
  have room (i : ℕ × ℕ+) : i.2 + B ≤ Q i.1 * i.2 := by simp [Q]; nlinarith [i.2.pos]
  have ta := Twist.add (n := n) (b := b) ⟨.smul .refl c, fun _ => by simpa only [map_nsmul] using nsmul_le_nsmul_right le _⟩ (Short.refl.mono fun i => Nat.sub_le _ (i.2 + B)) pg
  refine ⟨fun q => Q q * Q q, tendsto_atTop_mono (fun q => by simp [Q]; nlinarith) tendsto_id, ?_⟩
  have := cardHasFewDigits_monomials_of_short (d := d) (Short.refl.mono fun i : ℕ × ℕ+ => Nat.le_mul_of_pos_left i.2 (Q i.1).pos)
  filter_upwards [eq, Cocycle.narrow (u := fun i : ℕ × ℕ+ => Q i.1 * i.2) (slim := this) ta (by simpa only [mul_smul (_ + 1)] using ShortDeg.smul short (r • S.x.deg)) (fun _ j => by have := S.pos j; simp; positivity) co short,
    narrow_twist (S := S) (w := fun i : ℕ × ℕ+ => (i.2 + B : ℕ) • g) ta (by simpa only [mul_smul] using ShortDeg.smul (short.mono fun i => Nat.mul_le_mul_left _ (room i)) g)
      fun _ => map_nsmul e.degree .. ▸ nsmul_nonneg pg _] with ν eq x y
  let p (q) (m : ℕ+) := (m / (Q q * Q q : ℕ+) : ℕ).toPNat'
  have good (q) : ∀ᶠ m : ℕ+ in ν.l, n (q, p q m) = m ∧ (p q m : ℕ) = m / (Q q * Q q : ℕ+) := (ν.dvd (Q q * Q q)).mono fun m h =>
    have e : (p q m : ℕ) = _ := PNat.toPNat'_coe (Nat.div_pos (Nat.le_of_dvd m.pos h) (PNat.pos _))
    ⟨PNat.eq (by simpa [n, e, mul_assoc] using Nat.mul_div_cancel' h), e⟩
  have path (q) : Path ν.l n (q, p q ·) := (good q).mono fun _ => And.left
  have rank (q) : Tendsto (fun m : ℕ+ => (card (Mono d (p q m)) / m ^ d : ℝ)) ν.l (𝓝 (1 / d.factorial / ((Q q * Q q : ℕ+) : ℕ) ^ d)) := by
    refine ((tendsto_mono.comp (f := fun m => (p q m : ℕ)) (tendsto_atTop.2 fun j => ?_)).div_const _).congr' ((path q).mono fun m e => ?_)
    · filter_upwards [good q, ν.dvd (j.succPNat * (Q q * Q q))] with m e h
      exact j.le_succ.trans (e.2 ▸ (Nat.le_div_iff_mul_le (PNat.pos _)).2 (Nat.le_of_dvd m.pos h))
    · simp only [Function.comp, ← congrArg PNat.val e, n]; push_cast; field_simp; ring
  have := (((x d p _ path (fun q => by have := (Q q * Q q).pos; positivity) rank).sub (y p path)).add_const (ν.line (c + g))).div_const (d.factorial : ℝ)
  rw [sub_self, zero_add] at this
  refine this.congr fun q => ?_
  rw [sub_sub_sub_cancel_right]
  erw [← eq _ (path q), show ν.at (V := fun _ => Unit) 0 (q, p q ·) (fun _ => ⊤) _ = ν.line (c + g) from ν.congr ((path q).mono fun m e => congrArg _ (by
    rw [Pi.add_apply, add_assoc, ← add_smul, Nat.sub_add_cancel (show _ ≤ (n (q, p q m) : ℕ) from (room (q, p q m)).trans (Nat.le_mul_of_pos_left _ (Q q).pos)), e, smul_add]))]
  rw [sub_add_cancel, div_div_eq_mul_div, div_div, one_div_mul_cancel (by positivity), div_one]
  exact congrArg (· * _) (ν.jets_congr ((good q).mono fun m e => by simp only [show Q q * (Q q * p q m) = m from e.1, e.2, and_self]))

end Setup
end Arakelov.Digit
