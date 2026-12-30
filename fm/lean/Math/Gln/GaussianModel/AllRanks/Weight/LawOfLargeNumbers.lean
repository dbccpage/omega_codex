import Gln.GaussianModel.AllRanks.Weight.Word
import Gln.GaussianModel.AllRanks.Weight.LatticeColength
import Gln.GaussianModel.AllRanks.Weight.LatticeLaw

noncomputable section

namespace Grand.Weight

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms FunField Set MeasureTheory

variable {E E' : Type} [VField E] [VField E'] {G : Maass.HaarGroup} {F : FunField (lin E) G} {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {g : 𝔖}
  {A B : F.K.Sub Unit} {a b : 𝒪 E} {d d' : E'} {s r ε : ℝ} {x : F.Space} {y : F.VPoint E'}

def cdf (B : F.K.Sub Unit) (a : 𝒪 E) (s : ℝ) (x : F.Space) : ℝ := x.rksQuot s B a / (1 - rk B)

theorem hasLaw_iff (t : B ≠ ⊤) : HasLaw (y.pt B) (y.hom a) d ↔ ∀ s, cdf B a s y.space = rks s d := by
  simp [HasLaw, cdf, div_eq_iff (corank_pos.2 t).ne', mul_comm]

theorem exists_cdf (t : B ≠ ⊤) (a : 𝒪 E) (y : F.VPoint E') (z : γ) : ∃ d : E', (∀ s, cdf B a s y.space = rks s d) ∧ d ⫫ z := by
  simpa only [hasLaw_iff t] using exists_hasLaw (X := y.pt B) (by simpa using corank_pos.2 t) (y.hom a) z

theorem cdf_mul (p : A ≠ ⊤) (q : B ≠ ⊤) (o : (A, a) ⫫ (B, b)) (h : ∀ s, cdf A a s y.space = rks s d) (k : ∀ s, cdf B b s y.space = rks s d')
    (o' : d ⫫ d') : ∀ s, cdf (A ⊔ B) (a * b) s y.space = rks s (d * d') := by
  have i : A ⫫ B := by apart!
  rw [← hasLaw_iff (sup_ne_top i p q), y.pt.map_sup_of_indep i, 𝒪.coe_mul, map_mul]
  exact ((hasLaw_iff p).2 h).mul ((hasLaw_iff q).2 k) (by apart!) o'

@[simp] theorem cdf_smul : cdf (g • B) (g • a) s x = cdf B a s x := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  simp [cdf]

@[simp] theorem cdf_zero : cdf B 0 s x = 0 := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  simp [cdf]

theorem cdf_mono (l : s ≤ r) : cdf B a s x ≤ cdf B a r x := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  exact div_le_div_of_nonneg_right (by simpa using rksQuot_mono _ _ l) (sub_nonneg.2 (rk_le_one B))

theorem cdf_add_le : cdf B (a + b) s x ≤ cdf B a s x + cdf B b s x := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  simp only [cdf, ← add_div]
  exact div_le_div_of_nonneg_right (by simpa using rksQuot_add_le ..) (sub_nonneg.2 (rk_le_one B))

theorem cdf_le_of_dvd (h : a ∣ b) : cdf B b s x ≤ cdf B a s x := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  exact div_le_div_of_nonneg_right (by simpa using rksQuot_le_of_divides ((𝒪.coe_divides.2 h).map _) ..) (sub_nonneg.2 (rk_le_one B))

theorem cdf_mul_le (p : A ≠ ⊤) (q : B ≠ ⊤) (o : (A, a) ⫫ (B, b)) : cdf (A ⊔ B) (a * b) (s + r) x ≤ cdf A a s x + cdf B b r x := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  obtain ⟨d', k, -⟩ := exists_cdf q b y ()
  obtain ⟨d, h, i⟩ := exists_cdf p a y d'
  rw [cdf_mul p q o h k i, h, k]; exact rks_mul_le ..

namespace Word

variable {P Q : Word F} {M : Letter F}

protected def cdf (Q : Word F) (s : ℝ) (x : F.Space) : ℝ := Q.lift (fun M => cdf M.B M.op s x) (by simp)

theorem cdf_mono (l : s ≤ r) : Q.cdf s x ≤ Q.cdf r x := by induction Q; exact Weight.cdf_mono l

def Law (Q : Word F) (y : F.VPoint E') (d : E') : Prop := ∀ s, Q.cdf s y.space = rks s d

theorem exists_law (Q : Word F) (y : F.VPoint E') (z : γ) : ∃ d, Q.Law y d ∧ d ⫫ z := by induction Q with | h M => exact exists_cdf M.ne_top ..

theorem Law.mul (p : P.Law y d) (q : Q.Law y d') (o : d ⫫ d') : (P * Q).Law y (d * d') := by
  induction P, Q using ind₂ with | h M N h => rw [← word_mul h]; exact cdf_mul M.ne_top N.ne_top (by apart) p q o

theorem cdf_eq_zero (h : r ≤ v (M.op : E)) (l : s < r) : M.word.cdf s x = 0 := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  simp [Word.cdf, cdf, rksQuot_eq_zero (a := y.hom M.op) (by simpa) l]

theorem Bounded.cdf_eq_one (h : Q.Bounded r) (l : r ≤ s) : Q.cdf s x = 1 := by
  induction Q with | h M =>
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  simp [Word.cdf, cdf, rksQuot_of_within (y.hom.within_map.2 h) l, M.pos.ne']

theorem cdf_of_neg (l : s < 0) : Q.cdf s x = 0 := by induction Q; exact cdf_eq_zero (by simp) l

theorem Law.within (h : Q.Law y d) (b : Q.Bounded r) : Within 0 r d :=
  within_iff_rks.2 ⟨le_v_iff_rks.2 fun s l => h s ▸ cdf_of_neg l, h r ▸ b.cdf_eq_one le_rfl⟩

theorem Law.pow (h : Q.Law y d) {n} (p : IsPow d n d') : (Q ^ n).Law y d' := by
  induction p with
  | zero => intro s; rw [rks_one]; split_ifs with l; exacts [(bounded_sys 1).cdf_eq_one l, cdf_of_neg (not_le.1 l)]
  | succ g _ o k => exact pow_succ Q _ ▸ k.mul (by simpa [Law] using h) o

def mean (Q : Word F) (x : F.Space) : ℝ := (∫⁻ s in Ioi 0, .ofReal (1 - Q.cdf s x)).toReal

theorem Law.mean_eq (h : Q.Law y d) : Q.mean y.space = (len d).toReal := by simp only [mean, h _, len]

theorem mean_word (M : Letter F) (y : F.VPoint E') : M.word.mean y.space = colen (y.pt M.B) (y.hom M.op) / (1 - rk M.B) := by
  obtain ⟨d, h, -⟩ := M.word.exists_law y ()
  simp [h.mean_eq, ((hasLaw_iff M.ne_top).2 h).colen, M.pos.ne']

def exponent (Q : Word F) : C(F.Space, ℝ) := ⟨Q.mean, by
  induction Q with | h M =>
  obtain ⟨r, h⟩ := M.within
  refine Continuous.congr (f := fun x => (r * (1 - rk M.B) - x.lenQuot r M.B M.op) / (1 - rk M.B)) (by fun_prop) fun x => ?_
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  simp [mean_word, colen_eq (y.hom.within_map.2 h) h.le_bound]⟩

theorem exponent_word (M : Letter F) (y : F.VPoint E') : M.word.exponent y.space = colen (y.pt M.B) (y.hom M.op) / (1 - rk M.B) := mean_word M y

@[simp] theorem exponent_nonneg : 0 ≤ Q.exponent x := ENNReal.toReal_nonneg

theorem Law.exponent (h : Q.Law y d) (b : Q.Bounded r) : Q.exponent y.space = lenTo r d :=
  h.mean_eq.trans (by simp [len_eq_lenTo ((h.within b).rks_eq_one le_rfl)])

theorem mul_le_exponent (s : ℝ) : s * (1 - Q.cdf s x) ≤ Q.exponent x := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  obtain ⟨d, h, -⟩ := Q.exists_law y ()
  obtain ⟨r, b⟩ := Q.exists_bounded
  rw [h.exponent (b.mono (le_max_left r s)), h]
  exact (mul_le_lenTo ..).trans (lenTo_mono _ (le_max_right ..))

theorem Bounded.le_exponent (b : Q.Bounded r) (h : Q.cdf s x ≤ ε) (l : ε < 1) : s - r * ε ≤ Q.exponent x := by
  have : s < r := not_le.1 fun k => by linarith [b.cdf_eq_one (x := x) k]
  have : 0 ≤ Q.cdf s x := (cdf_of_neg (min_lt_of_right_lt neg_one_lt_zero)).ge.trans (cdf_mono (min_le_left ..))
  nlinarith [mul_le_exponent (Q := Q) (x := x) s, b.nonneg]

theorem Bounded.exponent_le (b : Q.Bounded r) (k : 1 - ε ≤ Q.cdf s x) (l : ε < 1) : Q.exponent x ≤ s + r * ε := by
  have p : 0 ≤ s := not_lt.1 fun k => by linarith [cdf_of_neg (Q := Q) (x := x) k]
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  obtain ⟨d, h, -⟩ := Q.exists_law y ()
  rw [h.exponent (b.mono (le_add_of_nonneg_left p))]
  nlinarith [lenTo_sub_le p (le_add_of_nonneg_right b.nonneg) d, h s, b.nonneg, lenTo_le p d]

theorem Bounded.cdf_pow (b : Q.Bounded r) (p : 0 < ε) (n : ℕ) (x) :
    (Q ^ n).cdf (n * Q.exponent x - ε) x ≤ n * r ^ 2 / ε ^ 2 ∧ 1 - (Q ^ n).cdf (n * Q.exponent x + ε) x ≤ n * r ^ 2 / ε ^ 2 := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  obtain ⟨d, h, -⟩ := Q.exists_law y ()
  obtain ⟨e, i, -⟩ := exists_isPow d n ()
  have w := h.within b
  rw [h.pow i, h.pow i, show Q.exponent y.space = QuaternionForms.mean d from h.mean_eq.trans (mean_eq_len w.le).symm]
  simpa only [sub_zero] using And.intro (i.rks_le w p) (i.le_rks w p)

end Word

end Grand.Weight
