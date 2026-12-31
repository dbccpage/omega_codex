import Gln.GaussianModel.Arakelov.Digits.SquareOfVariety
import Gln.GaussianModel.Arakelov.Digits.Subbundles
import Gln.GaussianModel.Arakelov.Digits.JetSymmetry

noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
open MvPowerSeries (C coeff monomial)
variable {k I : Type} [CommRing k] {d : ℕ} {X : Variety k} [e : Standard X] [base : Base X d] {u : I → ℕ}

variable (d X) in
structure Setup where
  {σ : Type}
  [fintype : Fintype σ]
  [order : LinearOrder σ]
  x : X.System σ
  pos (a) : 0 < e.degree x.deg a
  irr (j) : x.val j ∈ X.irr.radical
  𝒜 : Etale d X x.deg
  F : Frame X d

attribute [instance] Setup.fintype Setup.order

namespace Setup
scoped instance : X.Projective := base.projective

variable (S : Setup d X) (α : S.𝒜.ι) {t : ℕ} {a b g : X.G} {f : (X.prod X).A}

abbrev R := S.𝒜.R α
abbrev π := S.𝒜.π α

@[irreducible] def T : Taylor k (S.R α) d := (nonempty_taylor (S.𝒜.etale α).choose_spec).some

@[irreducible] def jet : (X.prod X).A →ₐ[k] Series d (S.R α) :=
  Algebra.TensorProduct.productMap (.comp ⟨(S.T α).θ, (S.T α).linear⟩ (S.π α)) ((IsScalarTower.toAlgHom ..).comp (S.π α))

@[simp] theorem jet_left (a) : S.jet α (left a) = (S.T α).θ (S.π α a) := by rw [jet]; exact Algebra.TensorProduct.productMap_left_apply ..
@[simp] theorem jet_right (a) : S.jet α (right a) = C (S.π α a) := by rw [jet]; exact Algebra.TensorProduct.productMap_right_apply ..

theorem admits_jet {f : I → (X.prod X).A} (h : Digits u f) : Admits u (S.jet α <| f ·) := by
  obtain ⟨V, a, b, few, p, q, e⟩ := h.tensor (k := k) (A := X.A) (B := X.A)
  have := CardHasFewDigits.mk few
  have eq (i) : f i = ∑ v, left (a i v) * right (b i v) := (e i).trans (sum_congr rfl fun _ _ => .symm ((Algebra.TensorProduct.tmul_mul_tmul ..).trans (by simp)))
  simp only [eq, map_sum, map_mul, jet_left, jet_right]
  exact .sum (((S.T α).digits ((digits₁_iff.1 p).map _)).mul (.C ((digits₁_iff.1 q).map _)))

theorem jet_high (h : f ∈ diagonal X ^ t) : S.jet α f ∈ high t :=
  high_pow (Ideal.le_comap_pow (S.jet α) t (Ideal.pow_right_mono (diagonal_le (by simp [mem_high_one, Shift.const, mul_comm])) t h))

theorem exists_mul_mem (m : f ∈ (X.prod X).deg (a, b)) (h : S.jet α f ∈ high t) (j) : ∃ n : ℕ, (left (S.x.val j) * right (S.𝒜.s α).val) ^ n * f ∈ diagonal X ^ t := by
  refine GaussianVarieties.Jets.exists_pow_mem (k := k) fun L _ _ Φ unit zero => ?_
  rw [map_mul, IsUnit.mul_iff] at unit
  let χ := S.𝒜.chart α
  let N := (diagonal X).map Φ
  have nil : N ^ t = ⊥ := (Ideal.map_pow ..).symm.trans ((Ideal.map_eq_bot_iff_le_ker _).2 zero)
  have minor {g a b} (p : a ∈ X.deg g) (q : b ∈ X.deg g) : Φ (left a) * Φ (right b) - Φ (left b) * Φ (right a) ∈ N := by simpa using Ideal.mem_map_of_mem Φ (minor_mem p q)
  obtain ⟨q, hq⟩ := χ.desc L (Φ.comp right) unit.2
  choose w' unit' eq' using hq
  have move {g a b} (p : a ∈ X.deg g) (m : b ∈ X.deg g) (u : IsUnit (Φ (left a))) (v : IsUnit (χ.π b)) : IsUnit (Φ (left b)) :=
    isUnit_of_mul_isUnit_left (y := Φ (right a)) (by
      simpa using IsNilpotent.isUnit_add_right_of_commute ⟨t, nil.le (Ideal.pow_mem_pow (minor m p) t)⟩
        (u.mul (show IsUnit (Φ.comp right b) from eq' g b m ▸ (unit' g).mul (v.map q))) (.all ..))
  obtain ⟨p, hp⟩ := χ.desc L (Φ.comp left) <| by
    obtain ⟨n, c, m, u⟩ := (χ.pad (-χ.s.deg)).exists
    have := move (X.pow_mem (S.x.mem j) n) (X.mul_mem χ.s.mem m) (by simpa using unit.1.pow n) (by simpa using χ.unit.mul u)
    rw [map_mul, map_mul] at this; exact isUnit_of_mul_isUnit_left this
  choose w unit eq using hp
  simp only [AlgHom.comp_apply] at eq eq'
  obtain ⟨ev, kill, spec⟩ := (S.T α).formula p q nil fun r => by
    obtain ⟨g, a, ha, b, hb, u, e⟩ := χ.frac r
    refine (N.unit_mul_mem_iff_mem (((unit g).mul (unit' g)).mul ((u.map p).mul (u.map q)))).1 ?_
    convert minor ha hb using 1
    rw [eq g a ha, eq g b hb, eq' g a ha, eq' g b hb, e, map_mul, map_mul]; ring
  suffices Φ f = w a * w' b * ev (S.jet α f) by rw [this, kill _ h, mul_zero]
  refine pair_deg_induction m (fun x hx y hy => ?_) fun _ _ a b => by simp [a, b, mul_add]
  simp only [map_mul, eq a x hx, eq' b y hy, jet_left, jet_right, spec]; exact mul_mul_mul_comm ..

def leftForm (j : S.σ) : (X.prod X).Form := ⟨_, _, left_deg (S.x.mem j)⟩

theorem noZero : (X.prod X).NoZero S.leftForm := (X.fst X).irr_le.trans (Ideal.radical_le_radical_iff.2
  ((Ideal.map_mono S.x.irr_le).trans ((Ideal.map_radical_le _).trans_eq (by rw [Ideal.map_span, ← Set.range_comp]; rfl))))

def Above (m t : ℕ) (a : X.G) : Prop := ∀ i, m * (t + 1) ≤ e.degree a i

omit base in
theorem Above.mono {m m' t t' : ℕ} (h : Above m t a) (l : m' ≤ m) (l' : t' ≤ t) (p : 0 ≤ e.degree (b - a)) : Above m' t' b :=
  fun i => le_trans (by gcongr) ((h i).trans (by simpa using p i))

structure Large (m : ℕ) : Prop where
  koszul {I : Type} {u t n : I → ℕ} {a b : I → X.G} {c : I → Finset S.σ → (X.prod X).A} :
    letI P (c : I → Finset S.σ → (X.prod X).A) := ∀ T, InPower u (diagonal X) (fun i => (a i + (#T * n i) • S.x.deg, b i)) t (c · T)
    ShortDeg u a → ShortDeg u b → Short u t → Short u n → (∀ i, Above m (t i) (a i) ∧ Above m (t i) (b i)) → P c →
      (∀ i, Koszul.d (fun j => left (S.x.val j) ^ n i) (c i) = 0) → ∃ y, P y ∧ ∀ i, Koszul.d (fun j => left (S.x.val j) ^ n i) (y i) = c i
  frac (α w) : Above m 0 w → ∃ b ∈ X.deg w, IsUnit (S.π α b) ∧ ∀ j, ∃ a ∈ X.deg w, S.π α a = S.π α b * (S.T α).z j

theorem exists_large : ∃ m, S.Large m := by
  obtain ⟨m, H⟩ := exists_koszul_power (diagonal X) S.noZero fun _ => Sum.rec (S.pos · |>.le) fun a => (congrFun (map_zero e.degree) a).ge
  choose r g a unit ha eq using fun α => (S.𝒜.chart α).exists_vector (Option.elim · 1 (S.T α).z)
  obtain ⟨m', l, big⟩ := ((eventually_ge_atTop m).and (eventually_all.2 fun α => eventually_all.2 fun i =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (e.degree (g α) i))).exists
  refine ⟨m', fun {I u t n a b c} ha hb ht hn large => ?_, fun α w large => ?_⟩
  · have deg (i) (T : Finset S.σ) : (a i + (#T * n i) • S.x.deg, b i) = (show (X.prod X).G from (a i, b i)) + ∑ j ∈ T, n i • (S.leftForm j).deg :=
      show _ = (a i, b i) + ∑ j ∈ T, n i • (S.x.deg, (0 : X.G)) by simp [mul_smul]
    simpa only [deg] using! H I u t _ (fun _ => n) c (ha.prod hb) ht
      (fun i => Sum.rec ((large i).1.mono l le_rfl (by simp)) ((large i).2.mono l le_rfl (by simp))) fun _ => hn
  obtain ⟨c, hc, u⟩ := S.𝒜.unit α (w - g α) fun i => by simpa using (big α i).trans (by simpa using large i)
  replace eq (j) : S.π α (a α j) = r α * j.elim 1 (S.T α).z := congrFun (eq α) j
  exact ⟨_, X.mul_mem hc (ha α none), by simpa [eq] using u.mul (unit α), fun j => ⟨_, X.mul_mem hc (ha α j), by simp [eq, mul_assoc]⟩⟩

def m : ℕ := S.exists_large.choose

theorem large : S.Large S.m := S.exists_large.choose_spec

abbrev Big (t : ℕ) (a : X.G) := Above S.m t a

variable {S} in
theorem Big.saturated (p : S.Big t a) (q : S.Big t b) (m : f ∈ (X.prod X).deg (a, b)) (h : ∀ j, ∃ n : ℕ, left (S.x.val j) ^ n * f ∈ diagonal X ^ t) : f ∈ diagonal X ^ t := by
  obtain ⟨n, h⟩ := (eventually_all.2 fun j => eventually_atTop.2 ((h j).imp fun _ h _ l => Ideal.mem_of_dvd _ (mul_dvd_mul_right (pow_dvd_pow _ l) f) h)).exists
  have key {s} (l : s ≤ t) {c : Finset S.σ → _} (h : ∀ T, c T ∈ (X.prod X).deg (a + (#T * n) • S.x.deg, b) ∧ c T ∈ diagonal X ^ s) :=
    S.large.koszul (I := Unit) (u := 0) (c := fun _ => c) (.const a) (.const b) (.const s) (.const n)
      (fun _ => ⟨p.mono le_rfl l (by simp), q.mono le_rfl l (by simp)⟩) fun T => ⟨.const _, fun _ => h T⟩
  obtain ⟨y, hy, e⟩ := key le_rfl (c := Koszul.d (fun j => left (S.x.val j) ^ n) (Pi.single ∅ f)) (fun T => by
    refine sum_induction _ (fun f => f ∈ _ ∧ f ∈ _) (fun _ _ a b => ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩) ⟨zero_mem _, zero_mem _⟩ fun j k => ?_
    obtain z | z := eq_or_ne (T.erase j) ∅
    · rw [← card_erase_add_one k, z, Pi.single_eq_same]
      exact ⟨zsmul_mem (mul_deg (map_pow left (S.x.val j) n ▸ left_deg (X.pow_mem (S.x.mem j) n) :) m (by simp [add_comm])) _, zsmul_mem (h j) _⟩
    · simp [z]) fun _ => Koszul.d_d ..
  obtain ⟨_, -, z⟩ := key t.zero_le (c := Pi.single ∅ f - y ()) (fun T => ⟨sub_mem (by by_cases z : T = ∅ <;> simp [z, m]) ((hy T).2 ()).1, by simp⟩) fun _ => by simp [e]
  rw [show f = y () ∅ by simpa [Koszul.d_apply, sub_eq_zero] using (congrFun (z ()) ∅).symm]
  exact ((hy _).2 _).2

variable {S α} in
theorem Big.exists_pow (p : S.Big t a) (m : f ∈ (X.prod X).deg (a, b)) (h : S.jet α f ∈ high t) : ∀ᶠ n : ℕ in atTop, right (S.𝒜.s α).val ^ n * f ∈ diagonal X ^ t := by
  obtain ⟨n, h⟩ := (eventually_all.2 fun j => eventually_atTop.2 ((S.exists_mul_mem α m h j).imp fun _ h _ l => Ideal.mem_of_dvd _ (mul_dvd_mul_right (pow_dvd_pow _ l) f) h)).exists
  obtain ⟨c, big, y, deg, unit⟩ := ((eventually_le S.pos (b + n • (S.𝒜.s α).deg) (S.m * (t + 1))).and ((S.𝒜.chart α).pad 0)).exists
  have := p.saturated big (mul_deg (right_deg (X.mul_mem deg (X.pow_mem (S.𝒜.s α).mem n) rfl)) m) fun j => ⟨n, Ideal.mem_of_dvd _ ⟨right y, by simp; ring⟩ (h j)⟩
  rw [← map_add_atTop_eq_nat n]
  exact ((S.𝒜.chart α).exists_cofactor deg unit).mono fun N ⟨z, _, e⟩ => Ideal.mem_of_dvd _ ⟨right z, by rw [pow_add, ← map_pow, ← e]; simp; ring⟩ this

variable {S} in
theorem Big.mem_iff (p : S.Big t a) (q : S.Big t b) (m : f ∈ (X.prod X).deg (a, b)) : f ∈ diagonal X ^ t ↔ ∀ α, S.jet α f ∈ high t := by
  refine ⟨fun h α => S.jet_high α h, fun h => turn_mem.1 (q.saturated p (turn_deg m) fun j => ?_)⟩
  obtain ⟨n, h⟩ := (eventually_all.2 fun α => p.exists_pow m (h α)).exists
  exact (Ideal.radical_le_radical_iff.2 (S.𝒜.irr_le n) (S.irr j)).imp fun m l => map_pow left (S.x.val j) m ▸
    (Ideal.span_le (I := .comap left (Submodule.comap (LinearMap.mulRight _ (turn f)) (diagonal X ^ t)))).2 (Set.range_subset_iff.2 fun α => by simpa using turn_mem.2 (h α)) l

theorem exists_monomials {w} (big : S.Big 0 w) : ∃ (Z : ∀ t, Mono d t → (X.prod X).A) (r : S.R α), Digits (I := Σ t, Mono d t) (·.1) (Z _ ·.2) ∧ IsUnit r ∧
    ∀ t γ, Z t γ ∈ (X.prod X).deg (t • w, t • w) ∧ S.jet α (Z t γ) = monomial γ.1 (r ^ t) * (S.T α).θ (r ^ t) := by
  obtain ⟨b, hb, unit, H⟩ := S.large.frac α w big
  choose a ha eq using H
  refine ⟨fun t γ => (left b * right b) ^ (t - γ.1.degree) * ∏ j, (left (a j) * right b - left b * right (a j)) ^ γ.1 j, _, (Digits.power _ (Short.refl.mono (by simp))).mul
    (.finset_prod fun j _ => .power _ (Short.refl.mono fun p => (Finsupp.le_degree ..).trans p.2.2.le)), unit, fun t γ => ⟨?_, ?_⟩⟩
  · have both {a b} (p : a ∈ X.deg w) (q : b ∈ X.deg w) : left a * right b ∈ (X.prod X).deg (w, w) := mul_deg (left_deg p) (right_deg q)
    refine (X.prod X).mul_mem ((X.prod X).pow_mem (both hb hb) _) (SetLike.prod_pow_mem_graded _ _ _ _ fun j _ => sub_mem (both (ha j) hb) (both hb (ha j))) ?_
    rw [← sum_smul, ← add_smul, ← Finsupp.degree_eq_sum, Nat.sub_add_cancel γ.2.le]; rfl
  have this j : S.jet α (left (a j) * right b - left b * right (a j)) = S.jet α (left b * right b) * .X j := by simp [eq, Taylor.θ_z]; ring
  simp only [map_mul _ (_ ^ _), map_prod, map_pow, this, mul_pow _ (MvPowerSeries.X _), prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← Finsupp.degree_eq_sum, pow_sub_mul_pow _ γ.2.le, MvPowerSeries.monomial_eq']
  simp; ring

def expand (a) : (S.F.V a → S.R α) →ₗ[S.R α] Series d (S.R α) := Fintype.linearCombination _ fun p => (S.T α).θ (S.π α (S.F.vec a p))

theorem expand_gather (v) : S.expand α a (S.π α ∘ v) = S.jet α (S.F.gather v) := by
  simp [expand, Frame.gather_eq, Fintype.linearCombination_apply, MvPowerSeries.smul_eq_C_mul, mul_comm]

theorem expand_push (m : f ∈ (X.prod X).deg (b - a, g)) (v) : S.expand α b (S.𝒜.lin α (S.F.push a b f) v) = S.expand α a v * S.jet α f := by
  rw [vecMulLinear_apply, vecMul_eq_sum, map_sum, expand.eq_1 S α a, Fintype.linearCombination_apply, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [map_smul, smul_mul_assoc, ← jet_left, ← map_mul, ← S.F.gather_coords (g := b) (mul_deg (left_deg (S.F.vec_mem a p)) m (by abel) rfl), ← expand_gather]; rfl

def row (t : ℕ) (a) : S.𝒜.Sub (S.F.V a) := fun α => (cut t ∘ₗ S.expand α a).ker

theorem mem_row {v} : v ∈ S.row t a α ↔ S.expand α a v ∈ high t := cut_eq_zero

variable {S} in
theorem Big.sheaf (p : S.Big t a) : IsSheaf (S.row t a) := fun α β g v m h => by
  simp only [mem_row, map_smul, expand_gather] at h ⊢
  exact (p.exists_pow (S.F.gather_deg m) h).mono fun _ h => by simpa [MvPowerSeries.smul_eq_C_mul] using S.jet_high β h

variable {t : I → ℕ} {a : I → X.G} (ht : Short u t) (ha : ShortDeg u a)

include ha in
theorem exists_unit (pos : ∀ i, 0 ≤ e.degree (a i)) : ∃ f, Digits u f ∧ Units u (S.π α <| f ·) ∧ ∀ i, f i ∈ X.deg (a i) := by
  choose y mem unit using fun j => S.𝒜.unit α (e.degree.symm (Pi.single j 1)) (by simp)
  have short (j) : Short u fun i => (e.degree (a i) j).natAbs := ha ((Pi.evalAddMonoidHom _ j).comp e.degree.toAddMonoidHom)
  refine ⟨_, .finset_prod (s := univ) fun j _ => .power (y j) (short j),
    by simpa [prod_fn] using Finset.prod_induction (s := univ) _ (Units u) (fun _ _ => .mul) .one fun j _ => Units.power (unit j) (short j), fun i => ?_⟩
  convert SetLike.prod_pow_mem_graded X.deg _ _ _ (F := univ) fun j _ => mem j
  exact e.degree.injective (funext fun j => .symm (by simpa [Pi.single_apply] using pos i j))

include ht ha

theorem tidy_expand : Tidy u fun i => cut (t i) ∘ₗ S.expand α (a i) := fun _ e v h => .of fun e' γ =>
  have := S.F.cardHasFewDigits_of_shortDeg ((ha.comp e).comp e')
  ((Admits.sum (f := fun j p => C (v (e' j) p) * (S.T α).θ (S.π α (S.F.vec _ p))) ((Admits.C (h.seq ..)).mul ((S.T α).digits ((S.F.vec_digits _ (ha.comp _)).map _)))).congr
    (g := fun j => S.expand α _ (v (e' j))) (by simp [expand, Fintype.linearCombination_apply, MvPowerSeries.smul_eq_C_mul])).cut (ht.comp _) γ

theorem exists_jet (big : ∀ i, S.Big (t i) (a i)) : ∃ s : ∀ i, (Mono d (t i) → S.R α) →ₗ[S.R α] S.F.V (a i) → S.R α, Tidy u (s ·) ∧ ∀ i y, cut _ (S.expand α _ (s i y)) = y := by
  have := cardHasFewDigits_monomials_of_short (d := d) ht
  refine Covers.lift (f := fun i => cut (t i) ∘ₗ S.expand α (a i)) (L := fun _ => ⊤) (fun J φ y hy _ => ?_) (fun _ => .id) .id (by simp)
  obtain ⟨Z, r, hZ, unit, spec⟩ := S.exists_monomials α (w := e.degree.symm S.m) (by simp [Above])
  obtain ⟨l, hl, ul, ml⟩ := S.exists_unit α (ha.sub (.smul ht (e.degree.symm S.m))) fun i j => by have := big i j; simp; nlinarith
  obtain ⟨w, hw, inv⟩ := (ul.mul (.power unit ht)).inv
  obtain ⟨w', hw', inv'⟩ := (Units.power unit ht).inv
  let c (j) := cut (t (φ j)) (poly (y j) * (S.T α).θ (w (φ j)))
  have := this.comp φ
  refine ⟨fun j => (w' (φ j) • c j) ᵥ* .of fun γ => S.π α ∘ S.F.coords _ (left (l (φ j)) * Z _ γ),
    .vecMul (.smul (.of fun e γ => (((admits_poly hy (ht.comp φ)).mul ((S.T α).digits (hw.comp φ))).comp e).cut (ht.comp _) γ) (hw'.comp φ))
      (.of fun e γ p => (S.F.coords_digits p (ha.comp _) (((hl.comp _).map left).mul ((hZ.comp fun j => ⟨_, γ j⟩).unit (ht.comp _)))).map (S.π α)), fun j => ⟨trivial, ?_⟩⟩
  have := cut_mul (cut_poly (c j)) ((S.T α).θ (S.π α (l (φ j)) * r ^ t (φ j)))
  rw [mul_assoc, ← map_mul, inv, map_one, mul_one, cut_poly] at this
  refine .trans (congrArg (cut _) (show S.expand α _ (_ ᵥ* _) = _ from ?_)) this
  rw [vecMul_eq_sum, map_sum, poly_apply, sum_mul]
  refine sum_congr rfl fun γ _ => (map_smul ..).trans ((congrArg _ (S.expand_gather ..)).trans ?_)
  rw [S.F.gather_coords (mul_deg (left_deg (ml _)) (spec _ γ).1 (by abel) rfl), map_mul, (spec ..).2, ← mul_one (c j γ), ← inv' (φ j)]
  simp [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.monomial_eq']; ring

end Setup
end Arakelov.Digit
