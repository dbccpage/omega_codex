import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.Statement
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.GeneralLinearGroup
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.Pseudocharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CuspFormDefs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.AbstractCongruence
import Mathlib.Algebra.Category.Grp.Injective
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Patching
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.UnitaryDatum
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.RankOneIdempotentLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.LatticesAndTraceLimits
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.CentralOperators
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.A.UltrametricIntegers
variable {k : Type} [NormedField k] [IsUltrametricDist k]
def Bd (d : ℝ) (M : Matrix (Fin 2) (Fin 2) k) : Prop := ∀ i j, ‖M i j‖ ≤ d
theorem norm_add_le_of_le_ultrametric₂ {a b : k} {d : ℝ} (ha : ‖a‖ ≤ d) (hb : ‖b‖ ≤ d) : ‖a + b‖ ≤ d :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
theorem Bd.add {d : ℝ} {M M' : Matrix (Fin 2) (Fin 2) k} (h : Bd d M) (h' : Bd d M') : Bd d (M + M') :=
  fun i j => norm_add_le_of_le_ultrametric₂ (h i j) (h' i j)
theorem Bd.mul {a b : ℝ} {M M' : Matrix (Fin 2) (Fin 2) k} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Bd a M) (h' : Bd b M') :
    Bd (a * b) (M * M') := fun i j => by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  refine norm_add_le_of_le_ultrametric₂ ?_ ?_ <;> (rw [norm_mul]; exact mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ha)
theorem Bd.mono {a b : ℝ} {M : Matrix (Fin 2) (Fin 2) k} (h : Bd a M) (e : a ≤ b) : Bd b M :=
  fun i j => (h i j).trans e
theorem Bd.one : Bd 1 (1 : Matrix (Fin 2) (Fin 2) k) := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp
theorem Bd.pow {a : ℝ} {M : Matrix (Fin 2) (Fin 2) k} (ha : 0 ≤ a) (a1 : a ≤ 1) (h : Bd a M) (n : ℕ) :
    Bd (a ^ (n + 1)) (M ^ (n + 1)) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [pow_succ M, pow_succ a]; exact ih.mul (pow_nonneg ha _) ha h
theorem natCast_matrix_mul_apply (c : ℕ) (M : Matrix (Fin 2) (Fin 2) k) (i j) :
    ((c : Matrix (Fin 2) (Fin 2) k) * M) i j = (c : k) * M i j := by
  rw [← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]
theorem Bd.nat {a : ℝ} {M : Matrix (Fin 2) (Fin 2) k} (h : Bd a M) (c : ℕ) : Bd a ((c : Matrix (Fin 2) (Fin 2) k) * M) := by
  intro i j
  rw [natCast_matrix_mul_apply, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one k c)).trans (h i j)
theorem Bd.sum {a : ℝ} (ha : 0 ≤ a) {s : Finset ℕ} {f : ℕ → Matrix (Fin 2) (Fin 2) k} (h : ∀ x ∈ s, Bd a (f x)) :
    Bd a (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i j; simpa using ha
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (h x (by simp)).add (ih fun y hy => h y (by simp [hy]))
theorem le_prime {l p : ℕ} (hl : l.Prime) (hp : p.Prime) (h1 : ‖(l : k)‖ < 1) : ‖(l : k)‖ ≤ ‖(p : k)‖ := by
  by_cases e : p = l
  · rw [e]
  have c : IsCoprime (p : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hl).2 e)
  obtain ⟨a, b, h⟩ := c
  have h' : (a : k) * p + b * l = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → k) h
  have hi : ∀ z : ℤ, ‖(z : k)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one k
  have : (1 : ℝ) ≤ max ‖(p : k)‖ ‖(l : k)‖ := by
    have := IsUltrametricDist.norm_add_le_max ((a : k) * p) (b * l)
    rw [h', norm_one, norm_mul, norm_mul] at this
    exact this.trans (max_le_max (mul_le_of_le_one_left (norm_nonneg _) (hi a))
      (mul_le_of_le_one_left (norm_nonneg _) (hi b)))
  rcases le_max_iff.1 this with h | h
  · exact h1.le.trans h
  · linarith
theorem no_tors {g : GL (Fin 2) k} {l p : ℕ} (hl : l.Prime) (hp : p.Prime) (h0 : (l : k) ≠ 0)
    (h1 : ‖(l : k)‖ < 1) (hg : Bd (‖(l : k)‖ ^ 2) (g.val - 1)) (e : g ^ p = 1) : g = 1 := by
  by_contra hne
  set y : Matrix (Fin 2) (Fin 2) k := g.val - 1 with hy
  have y0 : y ≠ 0 := fun h => hne (Units.ext (sub_eq_zero.1 h))
  set ρ := ‖(l : k)‖ with hρ
  have ρ0 : 0 < ρ := norm_pos_iff.2 h0
  obtain ⟨⟨i, j⟩, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 2))
    (fun q => ‖y q.1 q.2‖) ⟨(0, 0), by simp⟩
  set δ := ‖y i j‖ with hδ
  have yd : Bd δ y := fun a b => hm (a, b) (by simp)
  have δ0 : 0 < δ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => y0 ?_
    ext a b
    exact norm_le_zero_iff.1 (h ▸ yd a b)
  have δρ : δ ≤ ρ ^ 2 := hg i j
  have δ1 : δ < 1 := by nlinarith
  have p2 := hp.two_le
  have key : (y + 1) ^ p = y ^ p + 1 + (p : Matrix (Fin 2) (Fin 2) k) * y *
      ∑ c ∈ Finset.Ioo 0 p, y ^ (c - 1) * ((p.choose c / p : ℕ) : Matrix (Fin 2) (Fin 2) k) := by
    simpa using (Commute.one_right y).add_pow_prime_eq hp
  have gp : (y + 1) ^ p = 1 := by
    have : (g ^ p).val = 1 := by rw [e]; rfl
    simpa [hy] using this
  have split : Finset.Ioo 0 p = insert 1 (Finset.Ioo 1 p) := by
    ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
  rw [gp, split, Finset.sum_insert (by simp)] at key
  have c1 : (p.choose 1 / p : ℕ) = 1 := by simp [hp.pos]
  rw [c1] at key
  set S := ∑ c ∈ Finset.Ioo 1 p, y ^ (c - 1) * ((p.choose c / p : ℕ) : Matrix (Fin 2) (Fin 2) k) with hS
  have Sd : Bd δ S := by
    refine Bd.sum δ0.le fun c hc => ?_
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by have := (Finset.mem_Ioo.1 hc).1; omega⟩
    rw [← Nat.cast_comm, show c' + 2 - 1 = c' + 1 by omega]
    exact ((yd.pow δ0.le δ1.le c').mono (by simpa using pow_le_of_le_one δ0.le δ1.le (Nat.succ_ne_zero c'))).nat _
  have yS : Bd (δ * δ) (y * S) := yd.mul δ0.le δ0.le Sd
  have yp : Bd (δ ^ p) (y ^ p) := by
    obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [hp']; exact yd.pow δ0.le δ1.le p'
  have eqM : (p : Matrix (Fin 2) (Fin 2) k) * y = - y ^ p - (p : Matrix (Fin 2) (Fin 2) k) * (y * S) := by
    have h := key
    simp only [pow_zero, Nat.sub_self, Nat.cast_one, mul_one, mul_add, mul_assoc] at h
    have h2 : (p : Matrix (Fin 2) (Fin 2) k) * y - (- y ^ p - (p : Matrix (Fin 2) (Fin 2) k) * (y * S)) =
        (y ^ p + 1 + ((p : Matrix (Fin 2) (Fin 2) k) * y + (p : Matrix (Fin 2) (Fin 2) k) * (y * S))) - 1 := by abel
    rw [← h, sub_self] at h2
    exact sub_eq_zero.1 h2
  have eq : ((p : k)) * y i j = - (y ^ p) i j - (p : k) * (y * S) i j := by
    have := congrFun (congrFun eqM i) j
    simpa only [natCast_matrix_mul_apply, Matrix.sub_apply, Matrix.neg_apply] using this
  have pρ : ρ ≤ ‖(p : k)‖ := le_prime hl hp h1
  have pp : 0 < ‖(p : k)‖ := ρ0.trans_le pρ
  have b := IsUltrametricDist.norm_add_le_max (- (y ^ p) i j) (-((p : k) * (y * S) i j))
  rw [← sub_eq_add_neg, ← eq, norm_mul, norm_neg, norm_neg, norm_mul] at b
  rcases le_max_iff.1 b with h | h
  · have : ‖(p : k)‖ * δ ≤ δ ^ p := h.trans (yp i j)
    have d2 : δ ^ p ≤ δ ^ 2 := pow_le_pow_of_le_one δ0.le δ1.le p2
    have : ‖(p : k)‖ ≤ δ := by nlinarith
    nlinarith
  · have : δ ≤ ‖(y * S) i j‖ := le_of_mul_le_mul_left h pp
    have := this.trans (yS i j)
    nlinarith
theorem fin_tors (J : Subgroup (GL (Fin 2) k)) {l : ℕ} (hl : l.Prime) (h0 : (l : k) ≠ 0) (h1 : ‖(l : k)‖ < 1)
    (hJ : ∀ g ∈ J, Bd (‖(l : k)‖ ^ 2) (g.val - 1)) {g : GL (Fin 2) k} (hg : g ∈ J) (hf : IsOfFinOrder g) : g = 1 := by
  by_contra hne
  have n0 := hf.orderOf_pos
  have n1 : orderOf g ≠ 1 := fun h => hne (orderOf_eq_one_iff.1 h)
  obtain ⟨p, hp, d⟩ := Nat.exists_prime_and_dvd n1
  have e : (g ^ (orderOf g / p)) ^ p = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel d, pow_orderOf_eq_one]
  have := no_tors hl hp h0 h1 (hJ _ (pow_mem hg _)) e
  exact pow_ne_one_of_lt_orderOf (Nat.div_pos (Nat.le_of_dvd n0 d) hp.pos).ne'
    (Nat.div_lt_self n0 hp.one_lt) this
variable (k) in
def IntegerAddSubgroup : AddSubgroup k where
  carrier := {x | ‖x‖ ≤ 1}
  add_mem' := fun ha hb => norm_add_le_of_le_ultrametric₂ ha hb
  zero_mem' := by simp
  neg_mem' := fun h => by simpa using h
theorem zmod_tors {N : ℕ} (hN : 1 < N) : ∃ f : ZMod N →+ AddCircle (1 : ℚ), Function.Injective f ∧
    ∀ x : AddCircle (1 : ℚ), N • x = 0 → x ∈ f.range := by
  have : NeZero N := ⟨by omega⟩
  set g : AddCircle (1 : ℚ) := (((1 : ℚ) / (N : ℚ) : ℚ) : AddCircle (1 : ℚ)) with hg
  have og : addOrderOf g = N := AddCircle.addOrderOf_period_div (by omega)
  have Ng : N • g = 0 := og ▸ addOrderOf_nsmul_eq_zero g
  let f : ZMod N →+ AddCircle (1 : ℚ) := ZMod.lift N ⟨zmultiplesHom _ g, by simpa using Ng⟩
  have fz : ∀ i : ℤ, f (i : ZMod N) = i • g := fun i => by simp [f, ZMod.lift_coe]
  refine ⟨f, (injective_iff_map_eq_zero f).2 fun z hz => ?_, fun x hx => ?_⟩
  · have h := fz (z.val : ℤ)
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, hz, natCast_zsmul] at h
    have := addOrderOf_dvd_of_nsmul_eq_zero h.symm
    rw [og] at this
    rw [← ZMod.natCast_zmod_val z]
    exact (ZMod.natCast_eq_zero_iff _ _).2 this
  · obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    have h : (((N • r : ℚ)) : AddCircle (1 : ℚ)) = 0 := hx
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff _).1 h
    refine ⟨(z : ZMod N), ?_⟩
    rw [fz, hg]
    have N0 : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have : z • ((1 : ℚ) / (N : ℚ)) = r := by
      simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hz ⊢
      rw [hz]; field_simp
    rw [← this]; rfl
theorem ex_tau {l : ℕ} (m : ℕ) (hl : l.Prime) (h0 : (l : k) ≠ 0) (h1 : ‖(l : k)‖ < 1) :
    ∃ τ : IntegerAddSubgroup k →+ ZMod (l ^ m), Function.Surjective τ ∧ ∀ x : IntegerAddSubgroup k, ‖x.1‖ ≤ ‖(l : k)‖ ^ m → τ x = 0 := by
  cases m with
  | zero =>
    have : Subsingleton (ZMod (l ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨0, fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩
  | succ m =>
    have := Fact.mk hl
    set ρ := ‖(l : k)‖ with hρ
    have ρ0 : 0 < ρ := norm_pos_iff.2 h0
    have hN : 1 < l ^ (m + 1) := Nat.one_lt_pow (by omega) hl.one_lt
    let P : AddSubgroup (IntegerAddSubgroup k) :=
      { carrier := {x | ‖x.1‖ ≤ ρ ^ (m + 1)}
        add_mem' := fun ha hb => norm_add_le_of_le_ultrametric₂ ha hb
        zero_mem' := by simp; positivity
        neg_mem' := fun h => by simpa using h }
    have ln : ∀ n : ℕ, ‖((l : k) ^ n)‖ ≤ 1 := fun n => by
      rw [norm_pow]; exact pow_le_one₀ ρ0.le h1.le
    let e0 : IntegerAddSubgroup k := ⟨(l : k) ^ m, ln m⟩
    let one : IntegerAddSubgroup k := ⟨1, by simp [IntegerAddSubgroup]⟩
    have a0 : (QuotientAddGroup.mk e0 : IntegerAddSubgroup k ⧸ P) ≠ 0 := fun h => by
      have h' : e0 ∈ P := (QuotientAddGroup.eq_zero_iff _).1 h
      have : ρ ^ m ≤ ρ ^ (m + 1) := by simpa [P, e0, norm_pow] using h'
      rw [pow_succ] at this
      nlinarith [pow_pos ρ0 m]
    obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero a0
    let cc : IntegerAddSubgroup k →+ AddCircle (1 : ℚ) := AddMonoidHom.comp (show (IntegerAddSubgroup k ⧸ P) →+ AddCircle (1 : ℚ) from c) (QuotientAddGroup.mk' P)
    have Pk : ∀ x ∈ P, cc x = 0 := fun x hx => by
      have : (QuotientAddGroup.mk x : IntegerAddSubgroup k ⧸ P) = 0 := (QuotientAddGroup.eq_zero_iff _).2 hx
      show c (QuotientAddGroup.mk x) = 0
      rw [this]; exact map_zero (show (IntegerAddSubgroup k ⧸ P) →+ AddCircle (1 : ℚ) from c)
    have Nk : ∀ x, l ^ (m + 1) • cc x = 0 := fun x => by
      rw [← map_nsmul]
      refine Pk _ ?_
      show ‖((l ^ (m + 1) • x : IntegerAddSubgroup k) : k)‖ ≤ ρ ^ (m + 1)
      have : ((l ^ (m + 1) • x : IntegerAddSubgroup k) : k) = (l : k) ^ (m + 1) * x.1 := by simp
      rw [this, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) x.2
    obtain ⟨f, fi, fr⟩ := zmod_tors hN
    let τ : IntegerAddSubgroup k →+ ZMod (l ^ (m + 1)) := (AddMonoidHom.ofInjective fi).symm.toAddMonoidHom.comp
      (cc.codRestrict f.range fun x => fr _ (Nk x))
    have fτ : ∀ x, f (τ x) = cc x := fun x => by
      simp [τ]
    refine ⟨τ, fun z => ?_, fun x hx => fi (by rw [fτ, map_zero]; exact Pk x hx)⟩
    have oθ : addOrderOf (τ one) = l ^ (m + 1) := by
      rw [← addOrderOf_injective f fi, fτ]
      refine addOrderOf_eq_prime_pow (fun h => hc ?_) (Nk one)
      rw [← map_nsmul] at h
      have : l ^ m • one = e0 := by ext; simp [e0, one]
      rw [this] at h
      exact h
    have top : AddSubgroup.zmultiples (τ one) = ⊤ := AddSubgroup.eq_top_of_card_eq _ (by
      rw [Nat.card_zmultiples, oθ, Nat.card_zmod])
    obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.1 (top ▸ AddSubgroup.mem_top z)
    exact ⟨i • one, by rw [map_zsmul, hi]⟩
end HilbertGaloisRepresentation.A.UltrametricIntegers
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.A.UltrametricIntegers
variable {k : Type} [NormedField k] [IsUltrametricDist k] {N : ℕ}
def ZeroExtensionOffIntegers (τ : IntegerAddSubgroup k →+ ZMod N) (x : k) : ZMod N := if h : ‖x‖ ≤ 1 then τ ⟨x, h⟩ else 0
theorem Tz_coe₂ (τ : IntegerAddSubgroup k →+ ZMod N) (x : IntegerAddSubgroup k) : ZeroExtensionOffIntegers τ x.1 = τ x := dif_pos x.2
theorem zeroExtensionOffIntegers_eq_zero {τ : IntegerAddSubgroup k →+ ZMod N} {ε : ℝ} (e1 : ε ≤ 1) (hτ : ∀ x : IntegerAddSubgroup k, ‖x.1‖ ≤ ε → τ x = 0) {x : k}
    (hx : ‖x‖ ≤ ε) : ZeroExtensionOffIntegers τ x = 0 := (Tz_coe₂ τ ⟨x, hx.trans e1⟩).trans (hτ ⟨x, hx.trans e1⟩ hx)
theorem zeroExtensionOffIntegers_add (τ : IntegerAddSubgroup k →+ ZMod N) {x y : k} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ZeroExtensionOffIntegers τ (x + y) = ZeroExtensionOffIntegers τ x + ZeroExtensionOffIntegers τ y := by
  have c := Tz_coe₂ τ (⟨x, hx⟩ + ⟨y, hy⟩)
  rw [map_add] at c
  exact c.trans (congrArg₂ (· + ·) (Tz_coe₂ τ ⟨x, hx⟩).symm (Tz_coe₂ τ ⟨y, hy⟩).symm)
theorem Bd.trace {d : ℝ} {M : Matrix (Fin 2) (Fin 2) k} (h : Bd d M) : ‖M.trace‖ ≤ d := by
  rw [Matrix.trace_fin_two]; exact norm_add_le_of_le_ultrametric₂ (h 0 0) (h 1 1)
theorem Bd.smul {a : ℝ} {M : Matrix (Fin 2) (Fin 2) k} (c : k) (h : Bd a M) : Bd (‖c‖ * a) (c • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)
theorem ex_a (J : Subgroup (GL (Fin 2) k)) {w : k} {ε : ℝ} (w0 : w ≠ 0) (hw : ‖w‖ ≤ ε) (e1 : ε ≤ 1)
    (hJ : ∀ g ∈ J, Bd ‖w‖ (g.val - 1)) (τ : IntegerAddSubgroup k →+ ZMod N) (hτ : ∀ x : IntegerAddSubgroup k, ‖x.1‖ ≤ ε → τ x = 0)
    {ξ : Matrix (Fin 2) (Fin 2) k} (hξ : Bd 1 ξ) : ∃ a : J →* Multiplicative (ZMod N),
      ∀ (g : J) (x : Matrix (Fin 2) (Fin 2) k), Bd 1 x → g.1.val = 1 + w • x →
        a g = Multiplicative.ofAdd (ZeroExtensionOffIntegers τ (ξ * x).trace) := by
  have wp : 0 < ‖w‖ := norm_pos_iff.2 w0
  let X : J → Matrix (Fin 2) (Fin 2) k := fun g => w⁻¹ • (g.1.val - 1)
  have Xb : ∀ g, Bd 1 (X g) := fun g => by
    have := (hJ g.1 g.2).smul w⁻¹
    rwa [norm_inv, inv_mul_cancel₀ wp.ne'] at this
  have Xe : ∀ g : J, g.1.val = 1 + w • X g := fun g => by simp [X, smul_smul, mul_inv_cancel₀ w0]
  have Xu : ∀ (g : J) x, g.1.val = 1 + w • x → X g = x := fun g x h => by simp [X, h, smul_smul, inv_mul_cancel₀ w0]
  have tb : ∀ {x}, Bd 1 x → ‖(ξ * x).trace‖ ≤ 1 := fun {x} h => Bd.trace (by simpa using hξ.mul zero_le_one zero_le_one h)
  have T0 : ZeroExtensionOffIntegers τ (0 : k) = 0 := by
    have := Tz_coe₂ τ 0
    simpa using this
  refine ⟨{ toFun := fun g => Multiplicative.ofAdd (ZeroExtensionOffIntegers τ (ξ * X g).trace)
            map_one' := by simp [X, T0]
            map_mul' := fun g h => ?_ }, fun g x _ e => by simp [Xu g x e]⟩
  have e : X (g * h) = X g + X h + w • (X g * X h) := by
    apply Xu
    rw [Subgroup.coe_mul, Units.val_mul, Xe g, Xe h]
    simp only [mul_add, add_mul, one_mul, mul_one, smul_add, smul_smul, smul_mul_smul_comm, add_assoc]
  have gen : ∀ A B C : Matrix (Fin 2) (Fin 2) k, (ξ * (A + B + w • C)).trace =
      (ξ * A).trace + ((ξ * B).trace + w * (ξ * C).trace) := fun A B C => by
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, add_assoc]
  have s : ‖w * (ξ * (X g * X h)).trace‖ ≤ ε := by
    rw [norm_mul]
    have : Bd 1 (X g * X h) := by simpa using (Xb g).mul zero_le_one zero_le_one (Xb h)
    exact (mul_le_of_le_one_right wp.le (tb this)).trans hw
  have s1 := s.trans e1
  have z : ZeroExtensionOffIntegers τ (w * (ξ * (X g * X h)).trace) = 0 := zeroExtensionOffIntegers_eq_zero e1 hτ s
  rw [e, gen, zeroExtensionOffIntegers_add τ (tb (Xb g)) (norm_add_le_of_le_ultrametric₂ (tb (Xb h)) s1), zeroExtensionOffIntegers_add τ (tb (Xb h)) s1, z, add_zero]
  rfl
def un (x : k) : GL (Fin 2) k := ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
def cm (c : k) : Matrix (Fin 2) (Fin 2) k := !![0, c; 1, 1]
theorem cm_bd {c : k} (hc : ‖c‖ ≤ 1) : Bd 1 (cm c) := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [cm, hc]
theorem tr_conj (c t : k) (κ : GL (Fin 2) k) : (cm c * (t • ((κ⁻¹).val * !![0, 1; 0, 0] * κ.val))).trace =
    t * (κ.val.det⁻¹ * (κ.val 1 1 ^ 2 - κ.val 1 0 * κ.val 1 1 - c * κ.val 1 0 ^ 2)) := by
  have d : IsUnit κ.val.det := (Matrix.isUnit_iff_isUnit_det _).1 κ.isUnit
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  simp only [cm, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  simp
  ring
theorem upperUnipotent_val₄ (x : k) : (un x).val = 1 + x • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [un]
theorem norm_sub_one {a b : k} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) : ‖a - b‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]; exact norm_add_le_of_le_ultrametric₂ ha.le (by simpa using hb.le)
  · have := IsUltrametricDist.norm_add_le_max (a - b) b
    rw [sub_add_cancel, ha] at this
    rcases le_max_iff.1 this with h | h
    · exact h
    · linarith
theorem nf {c r s : k} (hc : ‖c‖ ≤ 1) (h : ∀ x : k, ‖x‖ ≤ 1 → ‖x ^ 2 - x - c‖ = 1) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1)
    (p : ‖r‖ = 1 ∨ ‖s‖ = 1) : ‖s ^ 2 - r * s - c * r ^ 2‖ = 1 := by
  by_cases e : ‖r‖ = 1
  · have r0 : r ≠ 0 := by intro h; simp [h] at e
    have : s ^ 2 - r * s - c * r ^ 2 = r ^ 2 * ((s / r) ^ 2 - s / r - c) := by field_simp
    rw [this, norm_mul, norm_pow, e, h _ (by rw [norm_div, e, div_one]; exact hs)]; simp
  · have r1 := lt_of_le_of_ne hr e
    have s1 := p.resolve_left e
    rw [sub_sub]
    refine norm_sub_one (by rw [norm_pow, s1, one_pow]) ?_
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul, s1, mul_one]; exact r1
    · rw [norm_mul, norm_pow]
      have : ‖r‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) r1 two_ne_zero
      exact (mul_le_of_le_one_left (by positivity) hc).trans_lt this
theorem norm_elliptic_value_eq_one {c : k} (hc : ‖c‖ ≤ 1) (h : ∀ x : k, ‖x‖ ≤ 1 → ‖x ^ 2 - x - c‖ = 1) {κ : GL (Fin 2) k}
    (hb : Bd 1 κ.val) (hd : ‖κ.val.det‖ = 1) :
    ‖κ.val.det⁻¹ * (κ.val 1 1 ^ 2 - κ.val 1 0 * κ.val 1 1 - c * κ.val 1 0 ^ 2)‖ = 1 := by
  rw [norm_mul, norm_inv, hd, inv_one, one_mul]
  refine nf hc h (hb 1 0) (hb 1 1) ?_
  by_contra hn
  push Not at hn
  have r1 := lt_of_le_of_ne (hb 1 0) hn.1
  have s1 := lt_of_le_of_ne (hb 1 1) hn.2
  have : ‖κ.val.det‖ < 1 := by
    rw [Matrix.det_fin_two, sub_eq_add_neg]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hb 0 0)).trans_lt s1
    · rw [norm_neg, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hb 0 1)).trans_lt r1
  linarith
section rep
variable {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin 2) k) V)
  (Nn : Subgroup (GL (Fin 2) k))
def CoinvariantRelationSpan : Submodule ℂ V := Submodule.span ℂ {x | ∃ u ∈ Nn, ∃ y', x = π u y' - y'}
variable {π Nn}
theorem apply_mem_Wn_of_normalizes {b : GL (Fin 2) k} (hb : ∀ u ∈ Nn, b * u * b⁻¹ ∈ Nn) {x : V} (hx : x ∈ CoinvariantRelationSpan π Nn) :
    π b x ∈ CoinvariantRelationSpan π Nn := by
  refine Submodule.span_induction (p := fun x _ => π b x ∈ CoinvariantRelationSpan π Nn) ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨u, hu, y', rfl⟩
    refine Submodule.subset_span ⟨_, hb u hu, π b y', ?_⟩
    have : π (b * u * b⁻¹) (π b y') = π b (π u y') := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply]
    rw [this, map_sub]
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
theorem vec_mem (hN : ∀ x, un x ∈ Nn) {J : Subgroup (GL (Fin 2) k)} {w c : k} {τ : IntegerAddSubgroup k →+ ZMod N}
    (a : J →* Multiplicative (ZMod N)) (hτ : Function.Surjective τ) (hc : ‖c‖ ≤ 1)
    (h : ∀ x : k, ‖x‖ ≤ 1 → ‖x ^ 2 - x - c‖ = 1) (w0 : w ≠ 0)
    (ha : ∀ (g : J) (x : Matrix (Fin 2) (Fin 2) k), Bd 1 x → g.1.val = 1 + w • x →
      a g = Multiplicative.ofAdd (ZeroExtensionOffIntegers τ (cm c * x).trace))
    {κ : GL (Fin 2) k} (hb : Bd 1 κ.val) (hb' : Bd 1 (κ⁻¹).val) (hd : ‖κ.val.det‖ = 1)
    (hJ : ∀ t : k, ‖t‖ ≤ 1 → κ⁻¹ * un (w * t) * κ ∈ J)
    {χ : Multiplicative (ZMod N) →* ℂˣ} (hχ : χ ≠ 1) {y : V} (hy : ∀ g : J, π g.1 y = (χ (a g) : ℂ) • y) :
    π κ y ∈ CoinvariantRelationSpan π Nn := by
  obtain ⟨e, he⟩ : ∃ e, χ e ≠ 1 := by
    by_contra hn
    push Not at hn
    exact hχ (MonoidHom.ext hn)
  set W := κ.val.det⁻¹ * (κ.val 1 1 ^ 2 - κ.val 1 0 * κ.val 1 1 - c * κ.val 1 0 ^ 2) with hW
  have Wn1 : ‖W‖ = 1 := norm_elliptic_value_eq_one hc h hb hd
  have W0 : W ≠ 0 := by intro h; simp [h] at Wn1
  obtain ⟨z, hz⟩ := hτ (Multiplicative.toAdd e)
  set t := W⁻¹ * z.1 with ht
  have t1 : ‖t‖ ≤ 1 := by rw [ht, norm_mul, norm_inv, Wn1, inv_one, one_mul]; exact z.2
  set E : Matrix (Fin 2) (Fin 2) k := (κ⁻¹).val * !![0, 1; 0, 0] * κ.val with hE
  have Eb : Bd 1 E := by
    have e0 : Bd 1 (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) := fun i j => by
      fin_cases i <;> fin_cases j <;> simp
    have h2 := (hb'.mul zero_le_one zero_le_one e0).mul (by norm_num) zero_le_one hb
    rwa [mul_one, mul_one] at h2
  have xb : Bd 1 (t • E) := (Eb.smul t).mono (by rw [mul_one]; exact t1)
  let g : J := ⟨_, hJ t t1⟩
  have gv : g.1.val = 1 + w • (t • E) := by
    have i1 : (κ⁻¹).val * κ.val = 1 := by simp
    show ((κ⁻¹).val * (un (w * t)).val * κ.val) = _
    rw [upperUnipotent_val₄, Matrix.mul_add, Matrix.add_mul, mul_one, i1, smul_smul, hE, Matrix.mul_smul, Matrix.smul_mul]
  have ag : a g = e := by
    have tw : t * W = z.1 := by rw [ht, mul_comm, ← mul_assoc, mul_inv_cancel₀ W0, one_mul]
    rw [ha g _ xb gv, hE, tr_conj, ← hW, tw, Tz_coe₂, hz]; rfl
  have act : π (un (w * t)) (π κ y) = (χ e : ℂ) • π κ y := by
    have : un (w * t) * κ = κ * g.1 := by simp [g, mul_assoc]
    rw [← Module.End.mul_apply, ← map_mul, this, map_mul, Module.End.mul_apply, hy g, ag, map_smul]
  have ne : (χ e : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact fun h => he (Units.ext h)
  have mem : π (un (w * t)) (π κ y) - π κ y ∈ CoinvariantRelationSpan π Nn := Submodule.subset_span ⟨_, hN _, _, rfl⟩
  have : π κ y = ((χ e : ℂ) - 1)⁻¹ • (π (un (w * t)) (π κ y) - π κ y) := by
    rw [act, show (χ e : ℂ) • π κ y - π κ y = ((χ e : ℂ) - 1) • π κ y by rw [sub_smul, one_smul],
      smul_smul, inv_mul_cancel₀ ne, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ mem
end rep
end HilbertGaloisRepresentation.A.UltrametricIntegers
end
end
section
open scoped NumberField Classical Matrix
open NumberField IsDedekindDomain Filter Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicComparison (Rp GLv)
open QuaternionJacquetLanglands (U2 FormsOfLevel₃ FormsOfOpenLevel Const Has IsIsotypic₂ IsSplitPlaceEmbedding pw IntegralUnitaryLevel LocalUnitarySubgroup)
open UnitarySimilitudeShimura (GLw KOs EigV hk subgroupFixedVectors HeckeIndicator₂ SplitE Over CrisBox qw Far)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.A
structure CMQuaternionData : Type 1 where
  F : Fld
  K : Fld
  E₀ : Fld
  [nF : NumberField F]
  [nK : NumberField K]
  [tr : IsTotallyReal F]
  [cm : IsCMField K]
  le : F ≤ K
  two : letI := (IntermediateField.inclusion le).toRingHom.toAlgebra; Module.finrank F K = 2
  base : UnitarySimilitudeShimura.Base K E₀
  unr : UnitarySimilitudeShimura.Unr K
  C : AdConj K
  Q : QuaternionJacquetLanglands.Quat F
attribute [instance] CMQuaternionData.nF CMQuaternionData.nK CMQuaternionData.tr CMQuaternionData.cm
namespace CMQuaternionData
variable (d : CMQuaternionData)
instance alg : Algebra d.F d.K := (IntermediateField.inclusion d.le).toRingHom.toAlgebra
abbrev Γ : Type := U2 d.C
abbrev Δ : Subgroup d.Γ := QuaternionJacquetLanglands.Quat.ΔU d.C d.Q
abbrev ρ {w : Pl d.K} (i : GLw w 2 →* d.Γ) : GLw w 2 →* Module.End ℂ (d.Γ → ℂ) := (UnitarySimilitudeShimura.rt d.Γ).comp i
def At (U : Subgroup d.Γ) {w : Pl d.K} (i : GLw w 2 →* d.Γ) (J : Subgroup (GLw w 2)) : Prop :=
  IsSplitPlaceEmbedding d.C w i ∧ (∀ u ∈ U, pw d.C w u ∈ J) ∧ ∀ k ∈ J, i k ∈ U
def IsOpenCompactLevel (U : Subgroup d.Γ) : Prop := IsOpen (U : Set d.Γ) ∧ IsCompact (U : Set d.Γ)
structure IsHeckeEigenform (U : Subgroup d.Γ) (f : d.Γ → ℂ) (α : Pl d.K → Fin 2 → ℂ) : Prop where
  oc : d.IsOpenCompactLevel U
  mem : f ∈ FormsOfLevel₃ d.Δ ℂ U
  ne : f ≠ 0
  eig : ∀ w i, SplitE d.E₀ w → d.At U i (KOs w 2) → EigV w 2 (d.ρ i) f (α w)
def Gen (U : Subgroup d.Γ) (α : Pl d.K → Fin 2 → ℂ) : Prop :=
  ∀ w i, SplitE d.E₀ w → d.At U i (KOs w 2) → ∀ a b, α w a ≠ qw w * α w b
def IsIsotypicPiece (x : Submodule ℂ (d.Γ → ℂ)) : Prop := x ≤ FormsOfOpenLevel d.Δ ℂ ∧ (∀ g, ∀ f ∈ x, SymplecticTransfer.rt g f ∈ x) ∧
  ∀ w i, conjPlace d.K w ≠ w → IsSplitPlaceEmbedding d.C w i → ∃ σ : Rp (GLv (Fin 2) w), σ.Good ∧ Has i x σ ∧ IsIsotypic₂ i x σ
def Det (f : d.Γ → ℂ) : Prop := ∀ g : d.Γ, g.1.val.det = 1 → SymplecticTransfer.rt g f = f
variable {l : ℕ} [Fact l.Prime]
def IsAttachedAtGoodPlaces (ι : Ql l ≃+* ℂ) (U : Subgroup d.Γ) (α : Pl d.K → Fin 2 → ℂ) (good : Pl d.K → Prop) (r : Rep 2 (Ol l)) : Prop :=
  IsRep (Gal d.K) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal d.K) (gen r) ∧ ∀ w i (v : Over d.K w), SplitE d.E₀ w → d.At U i (KOs w 2) →
    good w → (l : Zb) ∉ v.P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι d.K v.P r (∏ a, (X - Polynomial.C (α w a)))
def IsCrystallineAtGoodPlaces (U : Subgroup d.Γ) (good : Pl d.K → Prop) (r : Rep 2 (Ol l)) : Prop :=
  ∀ w i (v : Over d.K w), SplitE d.E₀ w → d.At U i (KOs w 2) → good w → (l : Zb) ∈ v.P → CrisBox 1 d.K v.P r
def trI {s : Pl d.K} (i : GLw s 2 →* d.Γ) (f : d.Γ → ℂ) : d.Γ → ℂ :=
  ∑ᶠ k : KOs s 2 ⧸ (AutomorphicRepresentationsGL.Iw s 2).subgroupOf (KOs s 2), SymplecticTransfer.rt (i k.out.1) f
def New {s : Pl d.K} (i : GLw s 2 →* d.Γ) (f : d.Γ → ℂ) : Prop := d.trI i f = 0 ∧ ∀ η : GLw s 2,
  η.val = !![0, 1; (SymplecticTransfer.unif s : DefiniteUnitaryGroup.Ew d.K s), 0] → d.trI i (SymplecticTransfer.rt (i η) f) = 0
def placeUnder₈ (P : Ideal Zb) (hP : P.IsMaximal) : Pl d.K := (PolarisedDeformation.pt d.K P hP).v
end CMQuaternionData
def GaloisRepSupercuspidalPlace : Prop := ∀ (d : CMQuaternionData) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (x : Submodule ℂ (d.Γ → ℂ)) (s : Pl d.K)
  (i : GLw s 2 →* d.Γ) (σ : Rp (GLv (Fin 2) s)) U f α, d.IsIsotypicPiece x → SplitE d.E₀ s → IsSplitPlaceEmbedding d.C s i → AutomorphicRepresentationsGL.SC σ →
  Has i x σ → IsIsotypic₂ i x σ → f ∈ x → d.IsHeckeEigenform U f α → d.Gen U α → ∃ r, d.IsAttachedAtGoodPlaces ι U α (Far {s}) r ∧ d.IsCrystallineAtGoodPlaces U (Far {s}) r
def GaloisRepSteinbergPlace : Prop := ∀ (d : CMQuaternionData) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (s : Pl d.K) (i : GLw s 2 →* d.Γ) U f α,
  SplitE d.E₀ s → d.At U i (AutomorphicRepresentationsGL.Iw s 2) → d.New i f → d.IsHeckeEigenform U f α → d.Gen U α →
  ∃ r, d.IsAttachedAtGoodPlaces ι U α (Far {s}) r ∧ d.IsCrystallineAtGoodPlaces U (Far {s}) r
structure AdelicUnitaryGroupFacts (d : CMQuaternionData) : Prop where
  top : IsTopologicalGroup d.Γ
  inc : ∀ w, conjPlace d.K w ≠ w → ∃ i : GLw w 2 →* d.Γ, IsSplitPlaceEmbedding d.C w i ∧ Continuous i ∧ Continuous (pw d.C w) ∧
    (∀ h g, pw d.C w g = 1 → Commute (i h) g) ∧ (∀ i', IsSplitPlaceEmbedding d.C w i' → i' = i) ∧
    (∀ h, h.val.det = 1 → (i h).1.val.det = 1) ∧ ∀ δ ∈ d.Δ, pw d.C w δ = 1 → δ = 1
  good : ∀ U, d.IsOpenCompactLevel U → ∀ᶠ w in cofinite, ∀ i, conjPlace d.K w ≠ w → IsSplitPlaceEmbedding d.C w i → d.At U i (KOs w 2)
  cls : ∀ U : Subgroup d.Γ, IsOpen (U : Set d.Γ) → ∃ Y : Finset d.Γ, ∀ g, ∃ δ ∈ d.Δ, ∃ y ∈ Y, ∃ u ∈ U, g = δ * y * u
  fin : ∀ U : Subgroup d.Γ, IsCompact (U : Set d.Γ) → ∀ g, {u | u ∈ U ∧ g * u * g⁻¹ ∈ d.Δ}.Finite
  lev : ∀ f ∈ FormsOfOpenLevel d.Δ ℂ, ∃ U, d.IsOpenCompactLevel U ∧ f ∈ FormsOfLevel₃ d.Δ ℂ U
  sa : ∀ w i (U : Subgroup d.Γ) (g : d.Γ), conjPlace d.K w ≠ w → IsSplitPlaceEmbedding d.C w i → IsOpen (U : Set d.Γ) → g.1.val.det = 1 →
    ∃ δ ∈ d.Δ, ∃ h : GLw w 2, h.val.det = 1 ∧ ∃ u ∈ U, g = δ * i h * u
  span : ∀ U, d.IsOpenCompactLevel U → FormsOfLevel₃ d.Δ ℂ U ≤ ⨆ x ∈ {x | d.IsIsotypicPiece x}, x ⊓ FormsOfLevel₃ d.Δ ℂ U
  scal : ∀ x w i, d.IsIsotypicPiece x → conjPlace d.K w ≠ w → IsSplitPlaceEmbedding d.C w i → ∃ α, ∀ f ∈ x, f ∈ subgroupFixedVectors (KOs w 2) (d.ρ i) →
    EigV w 2 (d.ρ i) f α
def AllAdelicUnitaryGroupFacts : Prop := ∀ d, AdelicUnitaryGroupFacts d
def SatakeRatioForcesDetOneInvariance : Prop := ∀ (d : CMQuaternionData) U f α, AdelicUnitaryGroupFacts d → d.IsHeckeEigenform U f α → ¬ d.Det f → d.Gen U α
def Vals {l : ℕ} [Fact l.Prime] (d : CMQuaternionData) (ι : Ql l ≃+* ℂ) (R : Finset (Pl d.K)) (α : Pl d.K → Fin 2 → ℂ)
    (a : Pl d.K × Fin 2 → Ol l) : Prop := ∀ w ∉ R, SplitE d.E₀ w →
  ι (a (w, 0)) = α w 0 + α w 1 ∧ qw w * ι (a (w, 1)) = α w 0 * α w 1
def Cong {l : ℕ} [Fact l.Prime] (d : CMQuaternionData) (ι : Ql l ≃+* ℂ) (m : ℕ) (R : Finset (Pl d.K)) (a : Pl d.K × Fin 2 → Ol l)
    {J : Type} (β : J → Pl d.K → Fin 2 → ℂ) : Prop := ∃ b : J → Pl d.K × Fin 2 → Ol l, (∀ j, Vals d ι R (β j) (b j)) ∧
  ∀ Q : MvPolynomial {p : Pl d.K × Fin 2 // p.1 ∉ R ∧ SplitE d.E₀ p.1} (Ol l),
    (∀ j, MvPolynomial.eval (fun p => b j p.1) Q = 0) → (l : Ol l) ^ m ∣ MvPolynomial.eval (fun p => a p.1) Q
def Out (d : CMQuaternionData) (U : Subgroup d.Γ) (R : Finset (Pl d.K)) : Prop :=
  ∀ w ∉ R, ∀ i, SplitE d.E₀ w → IsSplitPlaceEmbedding d.C w i → d.At U i (KOs w 2)
def EigenvalueIntegrality₂ : Prop := ∀ (d : CMQuaternionData) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) U f α R, AdelicUnitaryGroupFacts d → d.IsHeckeEigenform U f α → Out d U R →
  ∃ a, Vals d ι R α a ∧ ∃ M : Subfield ℂ, FiniteDimensional ℚ M ∧ ∀ w ∉ R, SplitE d.E₀ w → ∀ j, ι (a (w, j)) ∈ M
def ScLoc : Prop := ∀ (K : Type) [Field K] [NumberField K] (s : Pl K) (l : ℕ), l.Prime → (l : 𝓞 K) ∈ s.asIdeal →
  ∀ (m : ℕ) (V : Subgroup (GLw s 2)), IsOpen (V : Set (GLw s 2)) → ∃ (J : Subgroup (GLw s 2))
    (a : J →* Multiplicative (ZMod (l ^ m))), J ≤ V ∧ IsOpen (J : Set (GLw s 2)) ∧ IsCompact (J : Set (GLw s 2)) ∧
    (∀ g ∈ J, IsOfFinOrder g → g = 1) ∧ Function.Surjective a ∧ IsOpen (a.ker.map J.subtype : Set (GLw s 2)) ∧
    ∀ (χ : Multiplicative (ZMod (l ^ m)) →* ℂˣ) (σ : Rp (GLv (Fin 2) s)) (y : σ.Y), χ ≠ 1 → σ.Good → y ≠ 0 →
      (∀ g : J, σ.π g.1 y = (χ (a g) : ℂ) • y) → AutomorphicRepresentationsGL.SC σ
def SupercuspidalCongruence₂ : Prop := ∀ (d : CMQuaternionData) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) U f α R a (s : Pl d.K) (i : GLw s 2 →* d.Γ) (m : ℕ),
  AdelicUnitaryGroupFacts d → d.IsHeckeEigenform U f α → Out d U R → Vals d ι R α a → SplitE d.E₀ s → IsSplitPlaceEmbedding d.C s i → (l : 𝓞 d.K) ∈ s.asIdeal →
  s ∈ R → conjPlace d.K s ∈ R → ∃ (U' : Subgroup d.Γ) (J : Type) (_ : Fintype J) (x : J → Submodule ℂ (d.Γ → ℂ))
    (g : J → d.Γ → ℂ) (β : J → Pl d.K → Fin 2 → ℂ), Out d U' R ∧ Cong d ι m R a β ∧ ∀ j, d.IsIsotypicPiece (x j) ∧ g j ∈ x j ∧
      d.IsHeckeEigenform U' (g j) (β j) ∧ ¬ d.Det (g j) ∧ ∃ σ : Rp (GLv (Fin 2) s), AutomorphicRepresentationsGL.SC σ ∧ Has i (x j) σ ∧ IsIsotypic₂ i (x j) σ
def LRz : Prop := ∀ (d : CMQuaternionData) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) U f α R a, AdelicUnitaryGroupFacts d → d.IsHeckeEigenform U f α → ¬ d.Det f →
  Out d U R → Vals d ι R α a → ∃ c : ℕ, ∀ (s : Pl d.K) (i : GLw s 2 →* d.Γ) (m : ℕ), s ∉ R → conjPlace d.K s ∉ R →
    SplitE d.E₀ s → IsSplitPlaceEmbedding d.C s i → (l : Ol l) ^ (m + c) ∣ a (s, 0) → l ^ (m + c) ∣ qw s + 1 →
    ∃ (J : Type) (_ : Fintype J) (g : J → d.Γ → ℂ) (β : J → Pl d.K → Fin 2 → ℂ),
      Cong d ι m (insert s (insert (conjPlace d.K s) R)) a β ∧ ∀ j, d.New i (g j) ∧ ¬ d.Det (g j) ∧
        d.IsHeckeEigenform (U ⊓ (AutomorphicRepresentationsGL.Iw s 2).comap (pw d.C s)) (g j) (β j)
def CrystallineLimit : Prop := ∀ (l : ℕ) [Fact l.Prime] (N b : ℕ) (k : Fld) [NumberField k] (P : Ideal Zb) (r : Rep N (Ol l)),
  P.IsMaximal → (l : Zb) ∈ P → IsRep (Gal k) r → Irr (Gal k) (red r) →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep N (Ol l)) (D : Set G), D ⊆ Gal k ∧ (Gal k : Set G) ⊆ closure D ∧
    (∀ j, IsRep (Gal k) (ρ j) ∧ TameTaylorWilesSystems.Box N b k P (ρ j)) ∧ ∀ Q : MvPolynomial D (Ol l),
      (∀ j, MvPolynomial.eval (fun g : D => (ρ j g).val.trace) Q = 0) →
      (l : Ol l) ^ m ∣ MvPolynomial.eval (fun g : D => (r g).val.trace) Q) → TameTaylorWilesSystems.Box N b k P r
def EigenformGaloisRepresentation : Prop := ∀ (d : CMQuaternionData) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) U f α, d.IsHeckeEigenform U f α → ¬ d.Det f →
  (∃ s : Pl d.K, SplitE d.E₀ s ∧ (l : 𝓞 d.K) ∈ s.asIdeal) → ∃ r, d.IsAttachedAtGoodPlaces ι U α (fun _ => True) r
def UnitaryGaloisRepCrystalline : Prop := ∀ (d : CMQuaternionData) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) U f α (R : Finset (Pl d.K)) (r : Rep 2 (Ol l)),
  l ≠ 2 → d.IsHeckeEigenform U f α → ¬ d.Det f → IsRep (Gal d.K) r → Irr (Gal d.K) (red r) →
  (∀ w i (v : Over d.K w), w ∉ R → SplitE d.E₀ w → d.At U i (KOs w 2) → (l : Zb) ∉ v.P → ∀ φ, IsFrob d.K v.P φ →
    ι (gen r φ⁻¹).val.trace = α w 0 + α w 1 ∧ ι (gen r φ⁻¹).val.det = α w 0 * α w 1) →
  (∃ g ∈ Gal d.K, ‖eps l g + 1‖ < 1 ∧ (red r g).val.trace = 0) →
  ∀ w i (v : Over d.K w), SplitE d.E₀ w → d.At U i (KOs w 2) → (l : Zb) ∈ v.P → TameTaylorWilesSystems.Box 2 1 d.K v.P r
def NotDet : Prop := ∀ (d : CMQuaternionData) σ χ, Const d.Q.Γ σ → QuaternionJacquetLanglands.Pair σ χ → ¬ QuaternionJacquetLanglands.FactorsThroughDet σ → ∀ f ∈ QuaternionJacquetLanglands.Res d.C σ χ, f ≠ 0 → ¬ d.Det f
def UnitaryGaloisCompatibilityAwayFromL : Prop := ∀ (d : CMQuaternionData) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) σ (χ : AutomorphicRepresentationsGL.Hecke d.K), Const d.Q.Γ σ → QuaternionJacquetLanglands.Pair σ χ →
  ¬ QuaternionJacquetLanglands.FactorsThroughDet σ → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal d.E₀) →
  ∃ r : Rep 2 (Ol l), IsRep (Gal d.K) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal d.K) (gen r) ∧ PolarisedDeformation.Pol d.F d.K (eps l) (gen r) ∧
    ∀ P hP, (l : Zb) ∉ P →
      (conjPlace d.K (d.placeUnder₈ P hP) = d.placeUnder₈ P hP → QuaternionJacquetLanglands.InSph d.C σ χ (d.placeUnder₈ P hP) → Unram d.K P r) ∧
      ∀ τ : Rp (GLv (Fin 2) (d.placeUnder₈ P hP)), conjPlace d.K (d.placeUnder₈ P hP) ≠ d.placeUnder₈ P hP → QuaternionJacquetLanglands.IsSplitPlaceComponent d.F σ χ (d.placeUnder₈ P hP) τ →
        (τ.Sph → PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι d.K P r
          ((AutomorphicTensorProduct.sat τ).map fun z : ℂ => X - Polynomial.C (((√(GaloisComparison.qq d.K P) : ℝ) : ℂ) * z)).prod) ∧
        ∀ ξ : Fin 2 → BaseChangeAndInduction.Chr (PolarisedDeformation.pt d.K P hP), (∀ a, Continuous (ξ a)) →
          supp (cl (x := PolarisedDeformation.pt d.K P hP) τ) = Finset.univ.val.map (fun a => BaseChangeAndInduction.ch (ξ a)) →
          (∀ a b, ξ a ≠ ξ b * BaseChangeAndInduction.nu _ 1) → (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal d.K, r g ^ e = 1) ∧
            ∀ g : (PolarisedDeformation.pt d.K P hP).W, ι (gen r g).val.trace = ∑ a, WeilDeligneTheory.chQ _ (ξ a * BaseChangeAndInduction.nu _ (-1 / 2)) g
end HilbertGaloisRepresentation.A
end
end
section
open scoped NumberField
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.A
namespace CMQuaternionData
variable (d : CMQuaternionData)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem finrank_K (h1 : Module.finrank ℚ d.F = 1) : Module.finrank ℚ d.K = 2 := by
  have t : Module.finrank d.F d.K = 2 := d.two
  have := Module.finrank_mul_finrank ℚ d.F d.K
  rw [h1, t, one_mul] at this; exact this.symm
theorem conj_of_sq {z : ℂ} {m : ℕ} (e : z ^ 2 = (m : ℂ)) : (starRingEnd ℂ) z = z := by
  have h : (z - ((√(m : ℝ) : ℝ) : ℂ)) * (z + ((√(m : ℝ) : ℝ) : ℂ)) = 0 := by
    have : (((√(m : ℝ) : ℝ) : ℂ)) ^ 2 = (m : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg m)
    linear_combination e - this
  rcases mul_eq_zero.1 h with h | h
  · rw [sub_eq_zero.1 h, Complex.conj_ofReal]
  · rw [eq_neg_of_add_eq_zero_left h, map_neg, Complex.conj_ofReal]
theorem one_lt : 1 < Module.finrank ℚ d.F := by
  by_contra hc
  have h1 : Module.finrank ℚ d.F = 1 := le_antisymm (not_lt.1 hc) Module.finrank_pos
  have hK := d.finrank_K h1
  obtain ⟨m, x, hm, hx, e⟩ := d.base.rq
  let y : d.K := ⟨x, hx⟩
  have ey : y ^ 2 = (m : d.K) := Subtype.ext (by simpa [y] using e)
  obtain ⟨φ⟩ : Nonempty (d.K →+* ℂ) := inferInstance
  let S := AlgHom.equalizer φ.toRatAlgHom ((starRingEnd ℂ).comp φ).toRatAlgHom
  have hy : y ∈ S := by
    have : φ y ^ 2 = (m : ℂ) := by rw [← map_pow, ey, map_natCast]
    exact (conj_of_sq this).symm
  have hb : S ≠ ⊥ := fun hS => by
    rw [hS] at hy
    obtain ⟨q, hq⟩ := Algebra.mem_bot.1 hy
    have : q ^ 2 = (m : ℚ) := by
      apply (algebraMap ℚ d.K).injective
      rw [map_pow, show algebraMap ℚ d.K q = y from hq, ey, map_natCast]
    exact hm (Rat.isSquare_natCast_iff.1 ⟨q, by rw [← this, sq]⟩)
  have hT : Subalgebra.toSubmodule S = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have a1 : Module.finrank ℚ S ≤ Module.finrank ℚ d.K := Submodule.finrank_le (Subalgebra.toSubmodule S)
    have a2 : Module.finrank ℚ S ≠ 1 := fun h => hb (Subalgebra.eq_bot_of_finrank_one h)
    have a3 : 0 < Module.finrank ℚ S := Module.finrank_pos
    change Module.finrank ℚ S = Module.finrank ℚ d.K
    omega
  refine IsTotallyComplex.complexEmbedding_not_isReal φ (ComplexEmbedding.isReal_iff.2 ?_)
  ext a
  have : a ∈ S := by
    have : a ∈ Subalgebra.toSubmodule S := hT ▸ Submodule.mem_top
    exact this
  exact (show φ a = (starRingEnd ℂ) (φ a) from this).symm
end CMQuaternionData
end HilbertGaloisRepresentation.A
end
end
section
open scoped Classical
noncomputable section
namespace HilbertGaloisRepresentation.AlgebraicFormAveraging
open AutomorphyLiftingStatement (Ql Ol)
section av
variable {A : Type} [Group A] (B : Subgroup A) {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def av (τ : A →* Module.End ℂ V) (θ : A →* ℂˣ) (v : V) : V :=
  ∑ᶠ c : A ⧸ B, ((θ c.out)⁻¹ : ℂˣ).val • τ c.out v
variable (τ : A →* Module.End ℂ V) (θ : A →* ℂˣ)
theorem cosetAverage_eq_sum (v : V) [Fintype (A ⧸ B)] : av B τ θ v = ∑ c : A ⧸ B, ((θ c.out)⁻¹ : ℂˣ).val • τ c.out v :=
  finsum_eq_sum_of_fintype _
variable [Finite (A ⧸ B)]
theorem cosetAverage_add (v w : V) : av B τ θ (v + w) = av B τ θ v + av B τ θ w := by
  cases nonempty_fintype (A ⧸ B)
  simp [cosetAverage_eq_sum, smul_add, Finset.sum_add_distrib]
theorem cosetAverage_smul (z : ℂ) (v : V) : av B τ θ (z • v) = z • av B τ θ v := by
  cases nonempty_fintype (A ⧸ B)
  simp [cosetAverage_eq_sum, Finset.smul_sum, smul_comm z]
theorem map_cosetAverage₂ (τ' : A →* Module.End ℂ W) (j : V →ₗ[ℂ] W) (hj : ∀ g v, j (τ g v) = τ' g (j v)) (v : V) :
    j (av B τ θ v) = av B τ' θ (j v) := by
  cases nonempty_fintype (A ⧸ B)
  simp [cosetAverage_eq_sum, hj]
theorem cosetAverage_mem (P : Submodule ℂ V) (hP : ∀ g, ∀ v ∈ P, τ g v ∈ P) {v : V} (hv : v ∈ P) : av B τ θ v ∈ P := by
  cases nonempty_fintype (A ⧸ B)
  rw [cosetAverage_eq_sum]
  exact P.sum_mem fun c _ => P.smul_mem _ (hP _ _ hv)
theorem average_const₃ {v : V} (h : ∀ k, τ k v = (θ k).val • v) : av B τ θ v = Nat.card (A ⧸ B) • v := by
  cases nonempty_fintype (A ⧸ B)
  rw [cosetAverage_eq_sum, Finset.sum_congr rfl fun c _ => by rw [h, smul_smul, Units.inv_mul, one_smul]]
  simp [Nat.card_eq_fintype_card]
theorem average_eq₂ (hθ : ∀ b ∈ B, θ b = 1) {v : V} (hv : ∀ b ∈ B, τ b v = v) (k : A) :
    τ k (av B τ θ v) = (θ k).val • av B τ θ v := by
  cases nonempty_fintype (A ⧸ B)
  have key : ∀ c : A ⧸ B, ∃ b ∈ B, (k • c).out = k * c.out * b := fun c => by
    refine ⟨(k * c.out)⁻¹ * (k • c).out, ?_, by group⟩
    rw [← QuotientGroup.eq]
    simp [show ((k * c.out : A) : A ⧸ B) = k • c from by
      conv_rhs => rw [← QuotientGroup.out_eq' c]
      rfl]
  have F : ∀ c : A ⧸ B, ((θ (k • c).out)⁻¹ : ℂˣ).val • τ (k • c).out v =
      ((θ k)⁻¹ : ℂˣ).val • ((θ c.out)⁻¹ : ℂˣ).val • τ k (τ c.out v) := fun c => by
    obtain ⟨b, hb, e⟩ := key c
    rw [e, map_mul τ, map_mul τ, Module.End.mul_apply, Module.End.mul_apply, hv b hb, map_mul θ, map_mul θ, hθ b hb,
      mul_one, mul_inv, Units.val_mul, mul_smul]
  conv_rhs => rw [cosetAverage_eq_sum, ← Equiv.sum_comp (MulAction.toPerm k)]
  rw [cosetAverage_eq_sum]
  simp only [MulAction.toPerm_apply, F, map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
def thetaFrobeniusValues {n : ℕ} (c : A →* Multiplicative (ZMod n)) (ψ : AddChar (ZMod n) ℂ) : A →* ℂˣ := ψ.toMonoidHom.toHomUnits.comp c
theorem orth {n : ℕ} [NeZero n] (c : A →* Multiplicative (ZMod n)) (hB : ∀ a, a ∈ B ↔ c a = 1) {v : V}
    (hv : ∀ b ∈ B, τ b v = v) : ∑ ψ : AddChar (ZMod n) ℂ, av B τ (thetaFrobeniusValues c ψ) v = (n : ℂ) • v := by
  cases nonempty_fintype (A ⧸ B)
  simp only [cosetAverage_eq_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have e : ∀ a : A, ∑ ψ : AddChar (ZMod n) ℂ, ((thetaFrobeniusValues c ψ a)⁻¹ : ℂˣ).val = if a ∈ B then (n : ℂ) else 0 := fun a => by
    have : ∀ ψ : AddChar (ZMod n) ℂ, ((thetaFrobeniusValues c ψ a)⁻¹ : ℂˣ).val = ψ (-(Multiplicative.toAdd (c a))) := fun ψ => by
      rw [AddChar.map_neg_eq_inv]; simp [thetaFrobeniusValues, MonoidHom.toHomUnits]
    simp only [this, AddChar.sum_apply_eq_ite, hB, neg_eq_zero, ZMod.card]
    congr 1
  have h : ∀ b : A ⧸ B, b.out ∈ B ↔ b = ((1 : A) : A ⧸ B) := fun b => by
    conv_rhs => rw [← QuotientGroup.out_eq' b]
    rw [QuotientGroup.eq]; simp
  simp only [e]
  rw [Finset.sum_eq_single ((1 : A) : A ⧸ B)]
  · have := (h ((1 : A) : A ⧸ B)).2 rfl
    rw [if_pos this, hv _ this]
  · intro b _ hb
    rw [if_neg (fun e => hb ((h b).1 e)), zero_smul]
  · simp
end av
section free
variable {Γ : Type} [Group Γ] (Δ U₁ U' : Subgroup Γ)
def dc : Setoid Γ where
  r x y := ∃ δ ∈ Δ, ∃ u ∈ U₁, y = δ * x * u
  iseqv := ⟨fun x => ⟨1, Δ.one_mem, 1, U₁.one_mem, by simp⟩,
    fun ⟨δ, h, u, k, e⟩ => ⟨δ⁻¹, Δ.inv_mem h, u⁻¹, U₁.inv_mem k, by rw [e]; group⟩,
    fun ⟨δ, h, u, k, e⟩ ⟨δ', h', u', k', e'⟩ => ⟨δ' * δ, Δ.mul_mem h' h, u * u', U₁.mul_mem k k', by rw [e', e]; group⟩⟩
def rp (x : Γ) : Γ := (Quotient.mk (dc Δ U₁) x).out
theorem exists_eq_mul_doubleCosetRep_mul (x : Γ) : ∃ δ ∈ Δ, ∃ u ∈ U₁, x = δ * rp Δ U₁ x * u := Quotient.mk_out (s := dc Δ U₁) x
theorem doubleCosetRep_mul_mul {x δ u : Γ} (h : δ ∈ Δ) (k : u ∈ U₁) : rp Δ U₁ (δ * x * u) = rp Δ U₁ x :=
  congrArg Quotient.out (Quotient.sound (s := dc Δ U₁) ((dc Δ U₁).symm ⟨δ, h, u, k, rfl⟩))
def sec : Set Γ := {x | ∃ δ ∈ Δ, ∃ u ∈ U', x = δ * rp Δ U₁ x * u}
theorem free_sec (hU : U' ≤ U₁) (fr : ∀ c, ∀ u ∈ U₁, c * u * c⁻¹ ∈ Δ → u = 1) {f : Γ → ℂ} (hf : f ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ U₁)
    [Finite (U₁ ⧸ U'.subgroupOf U₁)] : ∃ h ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ U', (∀ x, h x = 0 ∨ h x = f x) ∧
      av (U'.subgroupOf U₁) ((UnitarySimilitudeShimura.rt Γ).comp U₁.subtype) 1 h = f := by
  cases nonempty_fintype (U₁ ⧸ U'.subgroupOf U₁)
  have sl : ∀ x, ∀ δ ∈ Δ, (δ * x ∈ sec Δ U₁ U' ↔ x ∈ sec Δ U₁ U') := fun x δ h => by
    have e : ∀ y, rp Δ U₁ (δ * y) = rp Δ U₁ y := fun y => by simpa using doubleCosetRep_mul_mul Δ U₁ (x := y) h U₁.one_mem
    constructor
    · rintro ⟨a, ha, u, hu, e'⟩
      rw [e] at e'
      exact ⟨δ⁻¹ * a, Δ.mul_mem (Δ.inv_mem h) ha, u, hu, by rw [mul_assoc, mul_assoc, ← mul_assoc a, ← e']; group⟩
    · rintro ⟨a, ha, u, hu, e'⟩
      exact ⟨δ * a, Δ.mul_mem h ha, u, hu, by rw [e]; conv_lhs => rw [e']
                                              group⟩
  have sr : ∀ x, ∀ k ∈ U', (x * k ∈ sec Δ U₁ U' ↔ x ∈ sec Δ U₁ U') := fun x k h => by
    have e : ∀ y, rp Δ U₁ (y * k) = rp Δ U₁ y := fun y => by simpa using doubleCosetRep_mul_mul Δ U₁ (x := y) Δ.one_mem (hU h)
    constructor
    · rintro ⟨a, ha, u, hu, e'⟩
      rw [e] at e'
      exact ⟨a, ha, u * k⁻¹, U'.mul_mem hu (U'.inv_mem h), by rw [← mul_assoc, ← e']; group⟩
    · rintro ⟨a, ha, u, hu, e'⟩
      exact ⟨a, ha, u * k, U'.mul_mem hu h, by rw [e]; conv_lhs => rw [e']
                                               group⟩
  refine ⟨(sec Δ U₁ U').indicator f, ⟨fun δ h x => ?_, fun k h x => ?_⟩, fun x => ?_, ?_⟩
  · simp only [Set.indicator, sl x δ h, hf.1 δ h x]
  · simp only [Set.indicator, sr x k h, hf.2 k (hU h) x]
  · by_cases h : x ∈ sec Δ U₁ U' <;> simp [h]
  funext x
  obtain ⟨δ₀, hδ, u₀, hu₀, e⟩ := exists_eq_mul_doubleCosetRep_mul Δ U₁ x
  have key : ∀ t : U₁, x * t ∈ sec Δ U₁ U' ↔ ((t : U₁) : U₁ ⧸ U'.subgroupOf U₁) = ((⟨u₀, hu₀⟩⁻¹ : U₁) : U₁ ⧸ _) := fun t => by
    have e2 : rp Δ U₁ (x * t) = rp Δ U₁ x := by simpa using doubleCosetRep_mul_mul Δ U₁ (x := x) Δ.one_mem t.2
    rw [eq_comm, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simp only [inv_inv, Subgroup.coe_mul]
    constructor
    · rintro ⟨a, ha, b, hb, e'⟩
      rw [e2] at e'
      have := fr (rp Δ U₁ x) (u₀ * t * b⁻¹) (U₁.mul_mem (U₁.mul_mem hu₀ t.2) (U₁.inv_mem (hU hb))) (by
        have : rp Δ U₁ x * (u₀ * t * b⁻¹) * (rp Δ U₁ x)⁻¹ = δ₀⁻¹ * a := by
          have e3 : δ₀ * rp Δ U₁ x * u₀ * t = a * rp Δ U₁ x * b := by rw [← e, e']
          calc _ = δ₀⁻¹ * (δ₀ * rp Δ U₁ x * u₀ * t) * b⁻¹ * (rp Δ U₁ x)⁻¹ := by group
            _ = _ := by rw [e3]; group
        rw [this]; exact Δ.mul_mem (Δ.inv_mem hδ) ha)
      rwa [show u₀ * t = b from by rw [mul_inv_eq_one.1 this]]
    · intro h
      exact ⟨δ₀, hδ, _, h, by rw [e2]; conv_lhs => rw [e]
                              group⟩
  rw [cosetAverage_eq_sum]
  have t : ∀ c : U₁ ⧸ U'.subgroupOf U₁, (((1 : U₁ →* ℂˣ) c.out)⁻¹ : ℂˣ).val • ((UnitarySimilitudeShimura.rt Γ).comp U₁.subtype) c.out
      ((sec Δ U₁ U').indicator f) = fun y => (sec Δ U₁ U').indicator f (y * c.out) := fun c => by
    funext y
    simp [UnitarySimilitudeShimura.rt, LinearMap.funLeft]
  simp only [t, Finset.sum_apply]
  rw [Finset.sum_eq_single ((⟨u₀, hu₀⟩⁻¹ : U₁) : U₁ ⧸ U'.subgroupOf U₁)]
  · have : ∀ c : U₁ ⧸ U'.subgroupOf U₁, ((c.out : U₁) : U₁ ⧸ _) = c := fun c => QuotientGroup.out_eq' c
    rw [Set.indicator_of_mem ((key _).2 (this _)), hf.2 _ (SetLike.coe_mem _)]
  · intro c _ hc
    exact Set.indicator_of_notMem (fun h => hc (((QuotientGroup.out_eq' c).symm).trans ((key _).1 h))) _
  · simp
end free
section smooth
variable {H Γ : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group Γ]
theorem ex_y (i : H →* Γ) (σ : AutomorphicComparison.Rp H) (sm : SymplecticTransfer.Smooth σ.π) (J B₀ : Subgroup H) (Jc : IsCompact (J : Set H))
    (θ : J →* ℂˣ) (Bo : IsOpen (B₀ : Set H)) (hB : ∀ b : J, b.1 ∈ B₀ → θ b = 1) (x : Submodule ℂ (Γ → ℂ))
    (hI : QuaternionJacquetLanglands.IsIsotypic₂ i x σ) {g : Γ → ℂ} (hg : g ∈ x) (g0 : g ≠ 0) (hk : ∀ k : J, SymplecticTransfer.rt (i k) g = (θ k).val • g) :
    ∃ y : σ.Y, y ≠ 0 ∧ ∀ k : J, σ.π k y = (θ k).val • y := by
  by_contra hc
  push Not at hc
  let τ₁ : J →* Module.End ℂ σ.Y := σ.π.comp J.subtype
  let τ₂ : J →* Module.End ℂ (Γ → ℂ) := ((UnitarySimilitudeShimura.rt Γ).comp i).comp J.subtype
  have fin : ∀ J' : Subgroup H, IsOpen (J' : Set H) → Finite (J ⧸ J'.subgroupOf J) := fun J' h => by
    have := isCompact_iff_compactSpace.1 Jc
    exact Subgroup.quotient_finite_of_isOpen _ (h.preimage continuous_subtype_val)
  have P : ∃ W : Subgroup H, IsOpen (W : Set H) ∧ ∀ J' : Subgroup H, IsOpen (J' : Set H) → J' ≤ W → J' ≤ B₀ →
      av (J'.subgroupOf J) τ₂ θ g = 0 := by
    refine Submodule.span_induction (p := fun f _ => ∃ W : Subgroup H, IsOpen (W : Set H) ∧ ∀ J' : Subgroup H,
      IsOpen (J' : Set H) → J' ≤ W → J' ≤ B₀ → av (J'.subgroupOf J) τ₂ θ f = 0) ?_ ?_ ?_ ?_ (hI hg)
    · rintro _ ⟨j, -, hj, y, rfl⟩
      let W : Subgroup H := { carrier := {h | σ.π h y = y}, one_mem' := by simp,
                              mul_mem' := fun {a b} ha hb => by simp_all,
                              inv_mem' := fun {a} ha => by
                                have : σ.π a⁻¹ (σ.π a y) = y := by
                                  rw [← Module.End.mul_apply, ← map_mul]; simp
                                change σ.π a y = y at ha
                                change σ.π a⁻¹ y = y
                                rwa [ha] at this }
      refine ⟨W, sm y, fun J' ho hW hB' => ?_⟩
      have := fin J' ho
      have e := average_eq₂ (J'.subgroupOf J) τ₁ θ (fun b hb => hB b (hB' hb)) (v := y) (fun b hb => hW hb)
      have z : av (J'.subgroupOf J) τ₁ θ y = 0 := by
        by_contra h
        obtain ⟨k, hk'⟩ := hc _ h
        exact hk' (e k)
      rw [← show j y = j y from rfl, ← map_cosetAverage₂ (J'.subgroupOf J) τ₁ θ τ₂ j (fun g v => hj _ _), z, map_zero]
    · exact ⟨⊤, isOpen_univ, fun J' ho _ _ => by
        have := fin J' ho
        simpa using cosetAverage_smul (J'.subgroupOf J) τ₂ θ 0 (0 : Γ → ℂ)⟩
    · rintro a b _ _ ⟨W, hW, h⟩ ⟨W', hW', h'⟩
      refine ⟨W ⊓ W', hW.inter hW', fun J' ho hl hB' => ?_⟩
      have := fin J' ho
      rw [cosetAverage_add, h J' ho (hl.trans inf_le_left) hB', h' J' ho (hl.trans inf_le_right) hB', add_zero]
    · rintro z a _ ⟨W, hW, h⟩
      refine ⟨W, hW, fun J' ho hl hB' => ?_⟩
      have := fin J' ho
      rw [cosetAverage_smul, h J' ho hl hB', smul_zero]
  obtain ⟨W, hW, h⟩ := P
  have ho : IsOpen ((W ⊓ B₀ : Subgroup H) : Set H) := hW.inter Bo
  have := fin _ ho
  have := h _ ho inf_le_left inf_le_right
  rw [average_const₃ _ _ _ (fun k => hk k)] at this
  exact g0 ((smul_eq_zero.1 this).resolve_left (Nat.card_pos.ne'))
end smooth
section norm
variable {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {Γ : Type} [Group Γ]
theorem bd_ex {Δ K : Subgroup Γ} (Y : Finset Γ) (hY : ∀ g, ∃ δ ∈ Δ, ∃ y ∈ Y, ∃ u ∈ K, g = δ * y * u) {f : Γ → ℂ}
    (hf : f ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ K) (f0 : f ≠ 0) : ∃ x₀, f x₀ ≠ 0 ∧ ∀ x, ‖ι.symm (f x)‖ ≤ ‖ι.symm (f x₀)‖ := by
  have ne : Y.Nonempty := by
    obtain ⟨_, _, y, h, _⟩ := hY 1
    exact ⟨y, h⟩
  obtain ⟨y₀, -, h⟩ := Y.exists_max_image (fun y => ‖ι.symm (f y)‖) ne
  have all : ∀ x, ‖ι.symm (f x)‖ ≤ ‖ι.symm (f y₀)‖ := fun x => by
    obtain ⟨δ, hδ, y, hy, u, hu, rfl⟩ := hY x
    rw [hf.2 u hu, hf.1 δ hδ]
    exact h y hy
  refine ⟨y₀, fun e => f0 (funext fun x => ?_), all⟩
  have := all x
  rw [e, map_zero, norm_zero] at this
  simpa using this
theorem hecke_bd {H : Type} [Group H] (K : Subgroup H) (i : H →* Γ) (φ : H → ℤ) {f : Γ → ℂ} {r : ℝ}
    (h : ∀ x, ‖ι.symm (f x)‖ ≤ r) (x : Γ) : ‖ι.symm (UnitarySimilitudeShimura.hk K ((UnitarySimilitudeShimura.rt Γ).comp i) φ f x)‖ ≤ r := by
  unfold UnitarySimilitudeShimura.hk
  have key := finsum_induction (f := fun δ : H ⧸ K => φ δ.out • ((UnitarySimilitudeShimura.rt Γ).comp i) δ.out)
    (fun D : Module.End ℂ (Γ → ℂ) => ∀ (f : Γ → ℂ) (r : ℝ), (∀ x, ‖ι.symm (f x)‖ ≤ r) → ∀ x, ‖ι.symm (D f x)‖ ≤ r) ?_ ?_ ?_
  · exact key f r h x
  · intro f r h x
    simpa using (norm_nonneg _).trans (h 1)
  · intro a b ha hb f r h x
    simp only [LinearMap.add_apply, Pi.add_apply, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha f r h x) (hb f r h x))
  · intro c f r h x
    have e : ∀ n : ℤ, ‖(n : Ql l)‖ ≤ 1 := fun n => IsUltrametricDist.norm_intCast_le_one _ n
    have : (((φ c.out • ((UnitarySimilitudeShimura.rt Γ).comp i) c.out) : Module.End ℂ (Γ → ℂ)) f x) = (φ c.out : ℂ) * f (x * i c.out) := by
      simp [UnitarySimilitudeShimura.rt, LinearMap.funLeft]
    rw [this, map_mul, norm_mul, map_intCast]
    exact (mul_le_of_le_one_left (norm_nonneg _) (e _)).trans (h _)
end norm
end HilbertGaloisRepresentation.AlgebraicFormAveraging
end
end
section
open scoped Classical
open scoped Classical NumberField
open IsDedekindDomain NumberField Polynomial AutomorphyLiftingStatement DefiniteUnitaryGroup
open QuaternionJacquetLanglands (FormsOfLevel₃ pw IsSplitPlaceEmbedding)
open UnitarySimilitudeShimura (GLw KOs HeckeIndicator₂ EigV hk qw hpoly SplitE)
open HilbertGaloisRepresentation.A
noncomputable section
namespace HilbertGaloisRepresentation.AlgebraicFormAveraging
section dec
variable {Γ : Type} [Group Γ] (Δ U₁ U' : Subgroup Γ)
def avL {A V : Type} [Group A] (B : Subgroup A) [Finite (A ⧸ B)] [AddCommGroup V] [Module ℂ V]
    (τ : A →* Module.End ℂ V) (θ : A →* ℂˣ) : V →ₗ[ℂ] V where
  toFun := av B τ θ
  map_add' := cosetAverage_add B τ θ
  map_smul' := cosetAverage_smul B τ θ
abbrev tu : U₁ →* Module.End ℂ (Γ → ℂ) := (UnitarySimilitudeShimura.rt Γ).comp U₁.subtype
theorem rightTranslate_eq_self_of_mem_level {K : Subgroup Γ} {f : Γ → ℂ} (h : f ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ K) {k : Γ} (hk : k ∈ K) : UnitarySimilitudeShimura.rt Γ k f = f :=
  funext fun x => h.2 k hk x
theorem sk_bot (g : Γ) {f : Γ → ℂ} (h : f ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ (⊥ : Subgroup Γ)) : UnitarySimilitudeShimura.rt Γ g f ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ (⊥ : Subgroup Γ) :=
  ⟨fun γ hγ x => by simpa [UnitarySimilitudeShimura.rt, LinearMap.funLeft, mul_assoc] using h.1 γ hγ (x * g), fun k hk x => by
    rw [Subgroup.mem_bot.1 hk, mul_one]⟩
theorem cyclicChar_one {A : Type} [Group A] {n : ℕ} (c : A →* Multiplicative (ZMod n)) : thetaFrobeniusValues c 1 = 1 := by
  ext a
  simp [thetaFrobeniusValues, MonoidHom.toHomUnits]
theorem decomp [Finite (U₁ ⧸ U'.subgroupOf U₁)] (hU : U' ≤ U₁) {n : ℕ} [NeZero n] (c : U₁ →* Multiplicative (ZMod n))
    (hB : ∀ a, a ∈ U'.subgroupOf U₁ ↔ c a = 1) (X : Set (Submodule ℂ (Γ → ℂ)))
    (hX : ∀ x ∈ X, ∀ g, ∀ f ∈ x, UnitarySimilitudeShimura.rt Γ g f ∈ x) (hs : QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ U' ≤ ⨆ x ∈ X, x ⊓ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ U') {h : Γ → ℂ}
    (hh : h ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ U') : ∃ (J : Type) (_ : Fintype J) (x : J → Submodule ℂ (Γ → ℂ)) (v : J → Γ → ℂ)
      (ψ : J → AddChar (ZMod n) ℂ), (∀ j, x j ∈ X ∧ v j ∈ x j ∧ v j ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ U' ∧ v j ≠ 0 ∧ ψ j ≠ 1 ∧
        ∀ u : U₁, UnitarySimilitudeShimura.rt Γ u (v j) = (thetaFrobeniusValues c (ψ j) u).val • v j) ∧
      av (U'.subgroupOf U₁) (tu U₁) 1 h - ∑ j, v j = (n : ℂ) • h := by
  have m : h ∈ ⨆ x : X, (x.1 ⊓ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ U') := by simpa only [iSup_subtype'] using hs hh
  obtain ⟨F, hF, e⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 m
  let B := U'.subgroupOf U₁
  let E : F.support × AddChar (ZMod n) ℂ → Γ → ℂ := fun p => av B (tu U₁) (thetaFrobeniusValues c p.2) (F p.1)
  have fx : ∀ (k : X), ∀ b ∈ B, tu U₁ b (F k) = F k := fun k b hb => rightTranslate_eq_self_of_mem_level Δ (hF k).2 hb
  have tr : ∀ (k : X) ψ, ∀ b ∈ B, thetaFrobeniusValues c ψ b = 1 := fun k ψ b hb => by
    simp [thetaFrobeniusValues, (hB b).1 hb]
  refine ⟨{p // p.2 ≠ 1 ∧ E p ≠ 0}, inferInstance, fun j => j.1.1.1.1, fun j => -E j.1, fun j => j.1.2, fun j => ?_, ?_⟩
  · obtain ⟨⟨k, ψ⟩, h1, h2⟩ := j
    have ee := average_eq₂ B (tu U₁) (thetaFrobeniusValues c ψ) (tr k.1 ψ) (fx k.1)
    have hk : ∀ u : U₁, UnitarySimilitudeShimura.rt Γ u (E (k, ψ)) = (thetaFrobeniusValues c ψ u).val • E (k, ψ) := ee
    have mx : E (k, ψ) ∈ k.1.1 := cosetAverage_mem B _ _ _ (fun g f hf => hX _ k.1.2 _ _ hf) (hF k.1).1
    have ml : E (k, ψ) ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ (⊥ : Subgroup Γ) := cosetAverage_mem B _ _ _ (fun g f hf => sk_bot Δ _ hf)
      ⟨(hF k.1).2.1, by simp⟩
    refine ⟨k.1.2, neg_mem mx, Submodule.neg_mem _ (show E (k, ψ) ∈ QuaternionJacquetLanglands.FormsOfLevel₃ Δ ℂ U' from ⟨ml.1, fun u hu x => ?_⟩), neg_ne_zero.2 h2, h1,
      fun u => by simp only [map_neg, hk, smul_neg]⟩
    have := congrFun (hk ⟨u, hU hu⟩) x
    rw [show thetaFrobeniusValues c ψ ⟨u, hU hu⟩ = 1 from tr k.1 ψ _ hu] at this
    simpa [UnitarySimilitudeShimura.rt, LinearMap.funLeft] using this
  · have hsum : h = ∑ k : F.support, F k := by
      rw [← e, Finsupp.sum, Finset.sum_coe_sort F.support (fun k => F k)]
    have s1 : ∑ j : {p // p.2 ≠ 1 ∧ E p ≠ 0}, E j.1 = ∑ p : F.support × AddChar (ZMod n) ℂ, if p.2 ≠ 1 then E p else 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun p => p.2 ≠ 1 ∧ E p ≠ 0) (by simp) E, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases a : p.2 ≠ 1 <;> by_cases b : E p = 0 <;> simp [a, b]
    have s2 : ∀ k : F.support, ∑ ψ : AddChar (ZMod n) ℂ, E (k, ψ) =
        E (k, 1) + ∑ ψ : AddChar (ZMod n) ℂ, if ψ ≠ 1 then E (k, ψ) else 0 := fun k => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 1)]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun ψ => if ψ ≠ 1 then E (k, ψ) else 0) (Finset.mem_univ 1)]
      simp only [ne_eq, not_true_eq_false, if_false, zero_add]
      exact Finset.sum_congr rfl fun ψ hψ => by simp [(Finset.mem_erase.1 hψ).1]
    have s3 : ∀ k : F.support, ∑ ψ : AddChar (ZMod n) ℂ, E (k, ψ) = (n : ℂ) • F k := fun k =>
      orth B (tu U₁) c hB (fx k.1)
    have s4 : av B (tu U₁) 1 h = ∑ k : F.support, E (k, 1) := by
      conv_lhs => rw [hsum]
      simp only [E, cyclicChar_one]
      exact map_sum (avL B (tu U₁) 1) _ _
    rw [Finset.sum_neg_distrib, sub_neg_eq_add, s1, Fintype.sum_prod_type, show av (U'.subgroupOf U₁) (tu U₁) 1 h = _ from s4,
      ← Finset.sum_add_distrib]
    simp only [← s2, s3]
    rw [← Finset.smul_sum, ← hsum]
end dec
section lev
variable {Γ H : Type} [Group Γ] [Group H] (p : Γ →* H) (i : H →* Γ) (U : Subgroup Γ)
def ModifiedLevelSubgroup (pi : ∀ h, p (i h) = h) (cm : ∀ h g, p g = 1 → Commute (i h) g) (W : Subgroup H) : Subgroup Γ where
  carrier := {u | p u ∈ W ∧ (i (p u))⁻¹ * u ∈ U}
  one_mem' := by simp [W.one_mem, U.one_mem]
  mul_mem' := fun {u v} hu hv => by
    refine ⟨by simpa using W.mul_mem hu.1 hv.1, ?_⟩
    have h0 : p ((i (p u))⁻¹ * u) = 1 := by simp [pi]
    have c := (cm (p v)⁻¹ _ h0).eq
    rw [map_inv] at c
    have e : (i (p (u * v)))⁻¹ * (u * v) = (i (p u))⁻¹ * u * ((i (p v))⁻¹ * v) := by
      calc (i (p (u * v)))⁻¹ * (u * v) = (i (p v))⁻¹ * ((i (p u))⁻¹ * u) * v := by simp [map_mul, mul_assoc]
        _ = _ := by rw [c, mul_assoc]
    rw [e]
    exact U.mul_mem hu.2 hv.2
  inv_mem' := fun {u} hu => by
    refine ⟨by simpa using W.inv_mem hu.1, ?_⟩
    have h0 : p (((i (p u))⁻¹ * u)⁻¹) = 1 := by simp [pi]
    have c := (cm (p u) _ h0).eq
    have e : (i (p u⁻¹))⁻¹ * u⁻¹ = ((i (p u))⁻¹ * u)⁻¹ := by
      calc (i (p u⁻¹))⁻¹ * u⁻¹ = i (p u) * ((i (p u))⁻¹ * u)⁻¹ * (i (p u))⁻¹ := by simp [map_inv, mul_assoc]
        _ = _ := by rw [c]; group
    rw [e]
    exact U.inv_mem hu.2
variable {p i} (pi : ∀ h, p (i h) = h) (cm : ∀ h g, p g = 1 → Commute (i h) g) {U} {W W' : Subgroup H}
theorem mem_modifiedLevelSubgroup {u : Γ} : u ∈ ModifiedLevelSubgroup p i U pi cm W ↔ p u ∈ W ∧ (i (p u))⁻¹ * u ∈ U := Iff.rfl
theorem apply_mem_Dg_of_mem {k : H} (h : k ∈ W) : i k ∈ ModifiedLevelSubgroup p i U pi cm W := by
  rw [mem_modifiedLevelSubgroup, pi]; simp [h, U.one_mem]
theorem mem_Dg_of_map_eq_one {u : Γ} (h : p u = 1) (hU : u ∈ U) : u ∈ ModifiedLevelSubgroup p i U pi cm W := by
  rw [mem_modifiedLevelSubgroup, h]; simp [W.one_mem, hU]
theorem Dg_le_Dg_of_le (h : W ≤ W') : ModifiedLevelSubgroup p i U pi cm W ≤ ModifiedLevelSubgroup p i U pi cm W' := fun _ hu => ⟨h hu.1, hu.2⟩
theorem modifiedLevelSubgroup_le (h : ∀ k ∈ W, i k ∈ U) : ModifiedLevelSubgroup p i U pi cm W ≤ U := fun u hu => by
  have := U.mul_mem (h _ hu.1) hu.2
  simpa using this
variable [TopologicalSpace Γ] [TopologicalSpace H] [IsTopologicalGroup Γ]
theorem isOpen_Dg (cp : Continuous p) (ci : Continuous i) (ho : IsOpen (U : Set Γ)) (hW : IsOpen (W : Set H)) :
    IsOpen (ModifiedLevelSubgroup p i U pi cm W : Set Γ) :=
  (hW.preimage cp).inter (ho.preimage (((ci.comp cp).inv).mul continuous_id))
theorem isCompact_Dg (hc : IsCompact (U : Set Γ)) (ho : IsOpen (ModifiedLevelSubgroup p i U pi cm W : Set Γ)) (h : ∀ k ∈ W, i k ∈ U) :
    IsCompact (ModifiedLevelSubgroup p i U pi cm W : Set Γ) :=
  hc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ ho) (modifiedLevelSubgroup_le pi cm h)
end lev
open HilbertGaloisRepresentation.A

theorem hp_coeff {q : ℕ} {t : ℕ → ℂ} {a : Fin 2 → ℂ} (h : hpoly 2 q t = ∏ i, (X - C (a i))) :
    t 1 = a 0 + a 1 ∧ (q : ℂ) * t 2 = a 0 * a 1 := by
  have e : ∏ i, (X - C (a i)) = monomial 2 (1 : ℂ) + monomial 1 (-(a 0 + a 1)) + monomial 0 (a 0 * a 1) := by
    rw [Fin.prod_univ_two, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [map_one, map_neg, map_add, map_mul, pow_one, pow_zero, mul_one, one_mul]
    ring
  rw [e, hpoly] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have h0 := congrArg (coeff · 0) h
  have h1 := congrArg (coeff · 1) h
  simp [coeff_monomial] at h0 h1
  exact ⟨by linear_combination -h1, by linear_combination h0⟩

theorem residueCard_ne_zero₅ {E : Type} [Field E] [NumberField E] (w : Pl E) : qw w ≠ 0 := by
  have h := (Ideal.absNorm_eq_zero_iff (I := w.asIdeal)).not.2 w.ne_bot
  rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h
theorem splitE_ne {d : CMQuaternionData} {w : Pl d.K} (h : SplitE d.E₀ w) : conjPlace d.K w ≠ w := by
  obtain ⟨x, hx, -, hx'⟩ := h
  intro e; rw [e] at hx'; exact hx' hx

variable {d : CMQuaternionData} (kit : AdelicUnitaryGroupFacts d)
def splitPlaceEmbedding₃ (w : Pl d.K) : GLw w 2 →* d.Γ := if h : conjPlace d.K w ≠ w then (kit.inc w h).choose else 1
theorem splitPlace_embedding_spec_unique {w : Pl d.K} (h : conjPlace d.K w ≠ w) : IsSplitPlaceEmbedding d.C w (splitPlaceEmbedding₃ kit w) ∧ ∀ i', IsSplitPlaceEmbedding d.C w i' → i' = splitPlaceEmbedding₃ kit w := by
  have := (kit.inc w h).choose_spec
  rw [splitPlaceEmbedding₃, dif_pos h]; exact ⟨this.1, this.2.2.2.2.1⟩
variable (R : Finset (Pl d.K))
abbrev SplitHeckeIndex : Type := {p : Pl d.K × Fin 2 // p.1 ∉ R ∧ SplitE d.E₀ p.1}
def TT (p : SplitHeckeIndex R) : Module.End ℂ (d.Γ → ℂ) := hk (KOs p.1.1 2) (d.ρ (splitPlaceEmbedding₃ kit p.1.1)) (HeckeIndicator₂ p.1.1 2 ((p.1.2 : ℕ) + 1))
theorem TT_eig {g : d.Γ → ℂ} {β : Fin 2 → ℂ} (p : SplitHeckeIndex R) (h : EigV p.1.1 2 (d.ρ (splitPlaceEmbedding₃ kit p.1.1)) g β)
    (z : Pl d.K × Fin 2 → ℂ) (h0 : z (p.1.1, 0) = β 0 + β 1) (h1 : (qw p.1.1 : ℂ) * z (p.1.1, 1) = β 0 * β 1) :
    TT kit R p g = z p.1 • g := by
  obtain ⟨⟨w, k⟩, hw⟩ := p
  obtain ⟨-, t, ht, hp⟩ := h
  obtain ⟨e1, e2⟩ := hp_coeff hp
  fin_cases k
  · simpa [TT, e1, ← h0] using ht 1 (by norm_num)
  · have q0 : (qw w : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (residueCard_ne_zero₅ w)
    have : t 2 = z (w, 1) := mul_left_cancel₀ q0 (e2.trans h1.symm)
    simpa [TT, this] using ht 2 (by norm_num)
variable {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
theorem central_heckeOperator (p : SplitHeckeIndex R) : UnitarySimilitudeShimura.Cl.HasOperatorNormLe₂ ι 1 ((TT kit R p).compLeft Unit) := fun f r hf x y => by
  show ‖ι.symm (TT kit R p (f x) y)‖ ≤ 1 * r
  rw [one_mul]; exact hecke_bd ι _ (splitPlaceEmbedding₃ kit p.1.1) _ (fun y => hf x y) y
theorem eig_b {g : d.Γ → ℂ} {β : Pl d.K → Fin 2 → ℂ} {r : ℝ} (hb : ∀ x, ‖ι.symm (g x)‖ ≤ r) (g0 : g ≠ 0)
    (he : ∀ w, w ∉ R → SplitE d.E₀ w → EigV w 2 (d.ρ (splitPlaceEmbedding₃ kit w)) g (β w)) :
    ∃ b : Pl d.K × Fin 2 → Ol l, Vals d ι R β b ∧ ∀ p : SplitHeckeIndex R, TT kit R p g = ι (b p.1) • g := by
  let zc : Pl d.K × Fin 2 → ℂ := fun q => if q.2 = 0 then β q.1 0 + β q.1 1 else β q.1 0 * β q.1 1 / qw q.1
  have key : ∀ p : Pl d.K × Fin 2, ∃ z : Ol l, ∀ hp : p.1 ∉ R ∧ SplitE d.E₀ p.1, ι z = zc p ∧
      TT kit R ⟨p, hp⟩ g = ι z • g := fun p => by
    by_cases hp : p.1 ∉ R ∧ SplitE d.E₀ p.1
    · have q0 : (qw p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (residueCard_ne_zero₅ p.1)
      have e := TT_eig kit R ⟨p, hp⟩ (he _ hp.1 hp.2) zc (by simp [zc]) (by simp [zc]; field_simp)
      have hi := UnitarySimilitudeShimura.Cl.int_eig (ι := ι) (central_heckeOperator kit R ι ⟨p, hp⟩) (f := fun _ : Unit => g) (r := r) (fun _ y => hb y)
        (fun h => g0 (congrFun h ())) (t := zc p) (by funext u; simp [e])
      exact ⟨⟨ι.symm (zc p), hi⟩, fun _ => by simp [e]⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose b hb using key
  refine ⟨b, fun w hw hs => ⟨?_, ?_⟩, fun p => (hb p.1 p.2).2⟩
  · rw [(hb (w, 0) ⟨hw, hs⟩).1]; simp [zc]
  · have q0 : (qw w : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (residueCard_ne_zero₅ w)
    rw [(hb (w, 1) ⟨hw, hs⟩).1]; simp [zc]; field_simp
theorem cong_of {J : Type} [Fintype J] {f : d.Γ → ℂ} {a : Pl d.K × Fin 2 → Ol l}
    (hf : ∀ p : SplitHeckeIndex R, TT kit R p f = ι (a p.1) • f) {x₀ : d.Γ} (f1 : f x₀ = 1) (m : ℕ) (v : J → d.Γ → ℂ)
    (b : J → Pl d.K × Fin 2 → Ol l) (hv : ∀ j (p : SplitHeckeIndex R), TT kit R p (v j) = ι (b j p.1) • v j) {h : d.Γ → ℂ}
    (hb : ∀ x, ‖ι.symm (h x)‖ ≤ 1) (e : f - ∑ j, v j = ((l : ℂ) ^ m) • h) (β : J → Pl d.K → Fin 2 → ℂ)
    (hβ : ∀ j, Vals d ι R (β j) (b j)) : Cong d ι m R a β := by
  refine ⟨b, hβ, fun Q hQ => UnitarySimilitudeShimura.Cl.cong (X := Unit) (fun p => (TT kit R p).compLeft Unit) (central_heckeOperator kit R ι)
    (f := fun _ => f) (α := fun p => a p.1) (fun p => by funext u; simp [hf p]) (x := ()) (y := x₀) m
    (fun j _ => v j) (fun j p => b j p.1) (fun j p => by funext u; simp [hv j p]) (by simp [f1]) ?_ Q hQ⟩
  intro u y
  have := congrFun e y
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simp only [Pi.sub_apply, Finset.sum_apply, f1, map_one, norm_one, mul_one, this, map_mul, map_pow, map_natCast,
    norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb y)
end HilbertGaloisRepresentation.AlgebraicFormAveraging
end
end
section
open scoped Classical NumberField
open IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup
open QuaternionJacquetLanglands (pw IsSplitPlaceEmbedding)
open UnitarySimilitudeShimura (GLw)
open AdelicSymplecticBasics (Fv)
open QuaternionJacquetLanglands (FormsOfLevel₃ pw IsSplitPlaceEmbedding)
open UnitarySimilitudeShimura (GLw KOs HeckeIndicator₂ EigV hk qw SplitE subgroupFixedVectors)
open HilbertGaloisRepresentation.A
noncomputable section
namespace HilbertGaloisRepresentation.AlgebraicFormAveraging
open HilbertGaloisRepresentation.A

theorem ext_char {G : Type} [CommGroup G] (S : Subgroup G) (ξ₀ : S →* ℂˣ) : ∃ ξ : G →* ℂˣ, ∀ s : S, ξ s = ξ₀ s := by
  let _ : DivisibleBy (Additive ℂˣ) ℤ := divisibleByOfSMulRightSurj _ _ fun {n} hn x => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul x : ℂˣ) : ℂ) (Int.natAbs_pos.2 hn)
    have z0 : z ≠ 0 := fun e => by
      rw [e, zero_pow (Int.natAbs_pos.2 hn).ne'] at hz
      exact (Additive.toMul x).ne_zero hz.symm
    have hu : (Units.mk0 z z0) ^ n.natAbs = Additive.toMul x := Units.ext (by simpa using hz)
    rcases Int.natAbs_eq n with e | e
    · refine ⟨Additive.ofMul (Units.mk0 z z0), ?_⟩
      apply Additive.toMul.injective
      rw [toMul_zsmul, toMul_ofMul, e, zpow_natCast, hu]
    · refine ⟨Additive.ofMul (Units.mk0 z z0)⁻¹, ?_⟩
      apply Additive.toMul.injective
      rw [toMul_zsmul, toMul_ofMul, e, inv_zpow, zpow_neg, inv_inv, zpow_natCast, hu]
  obtain ⟨h, e⟩ := Module.Baer.extension_property_addMonoidHom (Module.Baer.of_divisible (Additive ℂˣ))
    (MonoidHom.toAdditive S.subtype) Subtype.val_injective (MonoidHom.toAdditive ξ₀)
  exact ⟨AddMonoidHom.toMultiplicative h, fun s => DFunLike.congr_fun e (Additive.ofMul s)⟩

variable {K : Type} [Field K] [NumberField K] {s : Pl K}
def chR (ξ : (Ew K s)ˣ →* ℂˣ) : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) s) where
  Y := ℂ
  π := (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp (ξ.comp Matrix.GeneralLinearGroup.det))
theorem detCharacterRep_apply (ξ : (Ew K s)ˣ →* ℂˣ) (h : AutomorphicComparison.GLv (Fin 2) s) (y : ℂ) :
    (chR ξ).π h y = (ξ (Matrix.GeneralLinearGroup.det h) : ℂ) * y := by
  change (algebraMap ℂ (Module.End ℂ ℂ) ((ξ (Matrix.GeneralLinearGroup.det h) : ℂ))) y = _
  rw [Module.algebraMap_end_apply, smul_eq_mul]
theorem det_rad {u : AutomorphicComparison.GLv (Fin 2) s} (h : u ∈ SymplecticTransfer.unipotentRadicalGL (fun a : Fin 2 => if a ≤ 0 then (1 : ℤ) else 0) (Fv K s)) :
    Matrix.GeneralLinearGroup.det u = 1 := by
  induction h using Subgroup.closure_induction with
  | mem g hg =>
    have a := hg 0 0 (by simp)
    have b := hg 1 1 (by simp)
    have c := hg 1 0 (by simp)
    ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, a, b, c]
  | one => simp
  | mul x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx => simp [hx]
theorem detCharacterRep_not_supercuspidal (ξ : (Ew K s)ˣ →* ℂˣ) : ¬ AutomorphicRepresentationsGL.SC (chR ξ) := fun ⟨_, _, h⟩ => by
  have := h 0 ⟨1, by decide⟩ (1 : ℂ)
  have sp : Submodule.span ℂ {x | ∃ u ∈ SymplecticTransfer.unipotentRadicalGL (fun a : Fin 2 => if a ≤ 0 then (1 : ℤ) else 0) (Fv K s), ∃ y' : (chR ξ).Y,
      x = (chR ξ).π u y' - y'} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨u, hu, y', rfl⟩
    have e := detCharacterRep_apply ξ u y'
    rw [det_rad hu] at e
    simp only [map_one, Units.val_one] at e
    exact sub_eq_zero.2 (e.trans (one_mul (show ℂ from y')))
  rw [sp] at this
  exact one_ne_zero (show (1 : ℂ) = 0 from (Submodule.mem_bot ℂ).1 this)
theorem not_det {d : CMQuaternionData} {s : Pl d.K} {i : GLw s 2 →* d.Γ}
    (dt : ∀ h : GLw s 2, h.val.det = 1 → (i h).1.val.det = 1) {J : Subgroup (GLw s 2)} {n : ℕ}
    (a : J →* Multiplicative (ZMod n)) (ko : IsOpen (a.ker.map J.subtype : Set (GLw s 2)))
    (hsc : ∀ (χ : Multiplicative (ZMod n) →* ℂˣ) (σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) s)) (y : σ.Y), χ ≠ 1 → σ.Good → y ≠ 0 →
      (∀ g : J, σ.π g.1 y = (χ (a g) : ℂ) • y) → AutomorphicRepresentationsGL.SC σ) {χ : Multiplicative (ZMod n) →* ℂˣ} (hχ : χ ≠ 1)
    {g : d.Γ → ℂ} (g0 : g ≠ 0) (hg : ∀ k : J, SymplecticTransfer.rt (i k) g = (χ (a k) : ℂ) • g) : ¬ d.Det g := fun hD => by
  have triv : ∀ k : J, Matrix.GeneralLinearGroup.det k.1 = 1 → χ (a k) = 1 := fun k hk => by
    have e := hg k
    rw [hD _ (dt _ (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val hk))] at e
    by_contra hne
    apply g0
    have : ((χ (a k) : ℂ) - 1) • g = 0 := by rw [sub_smul, ← e, one_smul, sub_self]
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun h => hne (Units.ext h))
  let D : J →* (Ew d.K s)ˣ := Matrix.GeneralLinearGroup.det.comp J.subtype
  have hker : D.ker ≤ (χ.comp a).ker := fun k hk => triv k hk
  let ξ₀ : D.range →* ℂˣ := (QuotientGroup.lift D.ker (χ.comp a) hker).comp
    (QuotientGroup.quotientKerEquivRange D).symm.toMonoidHom
  have h0 : ∀ k : J, ξ₀ ⟨D k, k, rfl⟩ = χ (a k) := fun k => by
    have : (QuotientGroup.quotientKerEquivRange D).symm ⟨D k, k, rfl⟩ = (k : J ⧸ D.ker) := by
      rw [MulEquiv.symm_apply_eq]; rfl
    simp only [ξ₀, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, this]
    rfl
  obtain ⟨ξ, hξ⟩ := ext_char D.range ξ₀
  have hk : ∀ k : J, ξ (Matrix.GeneralLinearGroup.det k.1) = χ (a k) := fun k => (hξ ⟨D k, k, rfl⟩).trans (h0 k)
  let S : Subgroup (AutomorphicComparison.GLv (Fin 2) s) := (ξ.comp Matrix.GeneralLinearGroup.det).ker
  have So : IsOpen (S : Set (AutomorphicComparison.GLv (Fin 2) s)) := Subgroup.isOpen_mono (H₁ := a.ker.map J.subtype) (fun x hx => by
    obtain ⟨k, hk', rfl⟩ := hx
    show ξ (Matrix.GeneralLinearGroup.det k.1) = 1
    rw [hk, hk', map_one]) ko
  refine detCharacterRep_not_supercuspidal ξ (hsc χ (chR ξ) (show (chR ξ).Y from (1 : ℂ)) hχ ⟨fun y => ?_, ⟨inferInstanceAs (Nontrivial ℂ),
    fun W _ => Ideal.eq_bot_or_top (W : Ideal ℂ)⟩⟩ (one_ne_zero : (1 : ℂ) ≠ 0) fun k => ?_)
  · by_cases y0 : y = 0
    · convert isOpen_univ (X := AutomorphicComparison.GLv (Fin 2) s) using 1
      ext h; simp [y0]
    · convert So using 1
      ext h
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, S, MonoidHom.mem_ker, MonoidHom.comp_apply]
      have := detCharacterRep_apply ξ h y
      rw [this]
      constructor
      · intro e
        exact Units.ext ((mul_eq_right₀ y0).1 e)
      · intro e; rw [e, Units.val_one]; exact one_mul (show ℂ from y)
  · rw [detCharacterRep_apply, hk]; rfl

theorem fs_out {d : CMQuaternionData} {R : Finset (Pl d.K)} {s : Pl d.K} (hsR : s ∈ R) (hcR : conjPlace d.K s ∈ R) {U U' : Subgroup d.Γ}
    (hO : Out d U R) (hU : U' ≤ U) (hk : ∀ k : d.Γ, pw d.C s k = 1 → k ∈ U → k ∈ U') : Out d U' R := by
  intro w hw i' hsw hi'
  obtain ⟨hI', hu, hk'⟩ := hO w hw i' hsw hi'
  refine ⟨hI', fun u h => hu u (hU h), fun k hk0 => hk _ ((hi' k).2 s (fun e => hw (e ▸ hsR)) fun e => hw ?_) (hk' k hk0)⟩
  rw [← AutomorphyLiftingStatement.cPl_cPl w, ← e]; exact hcR

theorem fs_free {d : CMQuaternionData} (kit : AdelicUnitaryGroupFacts d) {s : Pl d.K} {U₁ : Subgroup d.Γ} (c1 : IsCompact (U₁ : Set d.Γ))
    {J : Subgroup (GLw s 2)} (Jt : ∀ g ∈ J, IsOfFinOrder g → g = 1) (hJ : ∀ u ∈ U₁, pw d.C s u ∈ J)
    (dl : ∀ δ ∈ d.Δ, pw d.C s δ = 1 → δ = 1) : ∀ c, ∀ u ∈ U₁, c * u * c⁻¹ ∈ d.Δ → u = 1 := by
  intro c u hu hc
  have fo : IsOfFinOrder u := by
    by_contra hn
    apply Set.infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.2 hn)
    refine (kit.fin U₁ c1 c).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨U₁.pow_mem hu n, by simpa [conj_pow] using d.Δ.pow_mem hc n⟩
  have p1 : pw d.C s u = 1 := Jt _ (hJ u hu) ((pw d.C s).isOfFinOrder fo)
  have := dl _ hc (by simp [p1])
  simpa using this

theorem fs : ScLoc → SupercuspidalCongruence₂ := by
  intro hSc d l _ ι U f α R a s i m kit hE hO hV hsp hI hl hsR hcR
  have := kit.top
  have cs := splitE_ne hsp
  obtain ⟨i0, -, ci, cp, cm, uq, dt, dl⟩ := kit.inc s cs
  obtain rfl := uq i hI
  have pi : ∀ h, pw d.C s (i h) = h := fun h => (hI h).1
  obtain ⟨J, a', hJV, Jo, Jc, Jt, -, ko, hsc⟩ := hSc d.K s l Fact.out hl m (U.comap i) (hE.oc.1.preimage ci)
  let W' := a'.ker.map J.subtype
  let U₁ := ModifiedLevelSubgroup (pw d.C s) i U pi cm J
  let U' := ModifiedLevelSubgroup (pw d.C s) i U pi cm W'
  have hJW : W' ≤ J := Subgroup.map_subtype_le _
  have hle1 : ∀ k ∈ J, i k ∈ U := fun k hk => hJV hk
  have U1U : U₁ ≤ U := modifiedLevelSubgroup_le pi cm hle1
  have U'U1 : U' ≤ U₁ := Dg_le_Dg_of_le pi cm hJW
  have o1 : IsOpen (U₁ : Set d.Γ) := isOpen_Dg pi cm cp ci hE.oc.1 Jo
  have o' : IsOpen (U' : Set d.Γ) := isOpen_Dg pi cm cp ci hE.oc.1 ko
  have c1 : IsCompact (U₁ : Set d.Γ) := isCompact_Dg pi cm hE.oc.2 o1 hle1
  have c' : IsCompact (U' : Set d.Γ) := isCompact_Dg pi cm hE.oc.2 o' fun k hk => hle1 k (hJW hk)
  have fin : Finite (U₁ ⧸ U'.subgroupOf U₁) := by
    have := isCompact_iff_compactSpace.1 c1
    exact Subgroup.quotient_finite_of_isOpen _ (o'.preimage continuous_subtype_val)
  have : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  let cU : U₁ →* Multiplicative (ZMod (l ^ m)) := a'.comp (((pw d.C s).comp U₁.subtype).codRestrict J fun u => u.2.1)
  have hB : ∀ u, u ∈ U'.subgroupOf U₁ ↔ cU u = 1 := fun u => by
    rw [Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨⟨k, hk, e⟩, -⟩
      have : (⟨pw d.C s u, u.2.1⟩ : J) = k := Subtype.ext e.symm
      show a' _ = 1
      rw [show (((pw d.C s).comp U₁.subtype).codRestrict J fun u => u.2.1) u = k from this]
      exact hk
    · intro h; exact ⟨⟨⟨pw d.C s u, u.2.1⟩, h, rfl⟩, u.2.2⟩
  have hcU : ∀ k : J, cU ⟨i k, apply_mem_Dg_of_mem pi cm k.2⟩ = a' k := fun k => by
    show a' _ = _; congr 1; exact Subtype.ext (pi k)
  have fr := fs_free kit c1 Jt (fun u hu => hu.1) dl
  have hOut : Out d U' R := fs_out hsR hcR hO (U'U1.trans U1U) fun k hk hU => mem_Dg_of_map_eq_one pi cm hk hU
  obtain ⟨Y, hY⟩ := kit.cls U hE.oc.1
  obtain ⟨x₀, fx0, hmax⟩ := bd_ex ι Y hY hE.mem hE.ne
  let f' := (f x₀)⁻¹ • f
  have f'1 : f' x₀ = 1 := by simp [f', fx0]
  have f'U : f' ∈ FormsOfLevel₃ d.Δ ℂ U₁ := ⟨fun γ h x => by simp [f', hE.mem.1 γ h x],
    fun k h x => by simp [f', hE.mem.2 k (U1U h) x]⟩
  have p0 : 0 < ‖ι.symm (f x₀)‖ := norm_pos_iff.2 (by simpa using fx0)
  have Tf : ∀ p : SplitHeckeIndex R, TT kit R p f' = ι (a p.1) • f' := fun p => by
    have hs := splitE_ne p.2.2
    have e := TT_eig kit R p (hE.eig _ _ p.2.2 (hO _ p.2.1 _ p.2.2 (splitPlace_embedding_spec_unique kit hs).1)) (fun q => ι (a q))
      (hV _ p.2.1 p.2.2).1 (hV _ p.2.1 p.2.2).2
    simp only [f', map_smul, e, smul_comm (ι (a p.1))]
  obtain ⟨h, hh, h01, hTr⟩ := free_sec d.Δ U₁ U' U'U1 fr f'U
  have hb : ∀ x, ‖ι.symm (h x)‖ ≤ 1 := fun x => by
    rcases h01 x with e | e
    · simp [e]
    · rw [e]
      simp only [f', Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, norm_mul, norm_inv]
      rw [inv_mul_le_iff₀ p0, mul_one]; exact hmax x
  obtain ⟨J', _, x, v, ψ, hv, heq⟩ := decomp d.Δ U₁ U' U'U1 cU hB {x | d.IsIsotypicPiece x} (fun x hx g f hf => hx.2.1 g f hf)
    (kit.span U' ⟨o', c'⟩) hh
  rw [hTr] at heq
  have hβ : ∀ j, ∃ β : Pl d.K → Fin 2 → ℂ, ∀ w, SplitE d.E₀ w → ∀ g ∈ x j,
      g ∈ subgroupFixedVectors (KOs w 2) (d.ρ (splitPlaceEmbedding₃ kit w)) → EigV w 2 (d.ρ (splitPlaceEmbedding₃ kit w)) g (β w) := fun j => by
    have : ∀ w, ∃ β : Fin 2 → ℂ, SplitE d.E₀ w → ∀ g ∈ x j,
        g ∈ subgroupFixedVectors (KOs w 2) (d.ρ (splitPlaceEmbedding₃ kit w)) → EigV w 2 (d.ρ (splitPlaceEmbedding₃ kit w)) g β := fun w => by
      by_cases hs : SplitE d.E₀ w
      · obtain ⟨β, hβ⟩ := kit.scal (x j) w (splitPlaceEmbedding₃ kit w) (hv j).1 (splitE_ne hs) (splitPlace_embedding_spec_unique kit (splitE_ne hs)).1
        exact ⟨β, fun _ => hβ⟩
      · exact ⟨0, fun h => absurd h hs⟩
    choose β hβ using this
    exact ⟨β, hβ⟩
  choose β hβ using hβ
  have fx : ∀ j w i', d.At U' i' (KOs w 2) → v j ∈ subgroupFixedVectors (KOs w 2) (d.ρ i') := fun j w i' hA =>
    (Representation.mem_invariants _ _).2 fun k => rightTranslate_eq_self_of_mem_level d.Δ (hv j).2.2.1 (hA.2.2 k.1 k.2)
  have eg : ∀ j, d.IsHeckeEigenform U' (v j) (β j) := fun j => ⟨⟨o', c'⟩, (hv j).2.2.1, (hv j).2.2.2.1, fun w i' hs hA => by
    obtain rfl := (splitPlace_embedding_spec_unique kit (splitE_ne hs)).2 i' hA.1
    exact hβ j w hs _ (hv j).2.1 (fx j w _ hA)⟩
  have hb' : ∀ j, ∃ b : Pl d.K × Fin 2 → Ol l, Vals d ι R (β j) b ∧ ∀ p : SplitHeckeIndex R, TT kit R p (v j) = ι (b p.1) • v j :=
    fun j => by
      obtain ⟨Y', hY'⟩ := kit.cls U' o'
      obtain ⟨y₀, -, hy⟩ := bd_ex ι Y' hY' (hv j).2.2.1 (hv j).2.2.2.1
      exact eig_b kit R ι hy (hv j).2.2.2.1 fun w hw hs =>
        (eg j).eig w _ hs (hOut w hw _ hs (splitPlace_embedding_spec_unique kit (splitE_ne hs)).1)
  choose b hbV hbT using hb'
  refine ⟨U', J', inferInstance, x, v, β, hOut, cong_of kit R ι Tf f'1 m v b hbT hb (by rw [heq]; push_cast; rfl) β hbV,
    fun j => ⟨(hv j).1, (hv j).2.1, eg j, ?_⟩⟩
  let χ : Multiplicative (ZMod (l ^ m)) →* ℂˣ := (ψ j).toMonoidHom.toHomUnits
  have hχ : χ ≠ 1 := fun e => (hv j).2.2.2.2.1 (by
    ext z
    have := congrArg (fun χ : Multiplicative (ZMod (l ^ m)) →* ℂˣ => (χ (Multiplicative.ofAdd z) : ℂ)) e
    simpa [χ, MonoidHom.toHomUnits] using this)
  have hk : ∀ k : J, SymplecticTransfer.rt (i k) (v j) = (χ (a' k) : ℂ) • v j := fun k => by
    have := (hv j).2.2.2.2.2 ⟨i k, apply_mem_Dg_of_mem pi cm k.2⟩
    rw [show thetaFrobeniusValues cU (ψ j) ⟨i k, apply_mem_Dg_of_mem pi cm k.2⟩ = χ (a' k) from by simp only [thetaFrobeniusValues, MonoidHom.comp_apply, hcU]; rfl] at this
    exact this
  refine ⟨not_det dt a' ko hsc hχ (hv j).2.2.2.1 hk, ?_⟩
  obtain ⟨σ, σG, σH, σI⟩ := (hv j).1.2.2 s i cs hI
  obtain ⟨y, y0, hy⟩ := ex_y i σ σG.1 J W' Jc (χ.comp a') ko (fun b hb => by
    obtain ⟨k, hk, e⟩ := hb
    obtain rfl : k = b := Subtype.ext e
    simp [MonoidHom.mem_ker.1 hk]) (x j) σI (hv j).2.1 (hv j).2.2.2.1 hk
  exact ⟨σ, hsc χ σ y hχ σG y0 hy, σH, σI⟩
end HilbertGaloisRepresentation.AlgebraicFormAveraging
namespace HilbertGaloisRepresentation.A
theorem fs : ScLoc → SupercuspidalCongruence₂ := HilbertGaloisRepresentation.AlgebraicFormAveraging.fs
end HilbertGaloisRepresentation.A
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.A.UltrametricIntegers
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K]
theorem ex_c (v : Pl K) : ∃ c : Fv K v, ‖c‖ ≤ 1 ∧ ∀ x : Fv K v, ‖x‖ ≤ 1 → ‖x ^ 2 - x - c‖ = 1 := by
  let O := v.adicCompletionIntegers K
  have hf : Finite (IsLocalRing.ResidueField O) :=
    Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)
  let f : IsLocalRing.ResidueField O → IsLocalRing.ResidueField O := fun x => x ^ 2 - x
  have ni : ¬ Function.Injective f := fun h => zero_ne_one (h (by simp [f]))
  obtain ⟨c', hc'⟩ : ∃ c', ∀ x, f x ≠ c' := by
    by_contra hn
    push Not at hn
    exact ni (Finite.injective_iff_surjective.2 fun c => hn c)
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective c'
  have nI : ∀ x : O, ‖(x : Fv K v)‖ ≤ 1 := fun x =>
    Valued.toNormedField.norm_le_one_iff.2 ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 x.2)
  refine ⟨c, nI c, fun x hx => ?_⟩
  let X : O := ⟨x, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (Valued.toNormedField.norm_le_one_iff.1 hx)⟩
  have u : IsUnit (X ^ 2 - X - c) := by
    by_contra hn
    have : IsLocalRing.residue O (X ^ 2 - X - c) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hn)
    apply hc' (IsLocalRing.residue O X)
    simp only [f, map_sub, map_pow] at this ⊢
    exact sub_eq_zero.1 this
  obtain ⟨U, hU⟩ := u
  have e : ((U : O) : Fv K v) * ((U⁻¹ : Oˣ) : Fv K v) = 1 := by
    have h : ((U : O) * ((U⁻¹ : Oˣ) : O) : O) = 1 := U.mul_inv
    exact congrArg Subtype.val h
  have e2 : ((U : O) : Fv K v) = x ^ 2 - x - c := by rw [hU]; rfl
  have n1 := congrArg norm e
  rw [norm_mul, norm_one] at n1
  have a1 := nI U
  have a2 := nI (U⁻¹ : Oˣ)
  rw [← e2]
  nlinarith [norm_nonneg ((U : O) : Fv K v), norm_nonneg ((U⁻¹ : Oˣ) : Fv K v)]
abbrev wt : Fin 2 → ℤ := fun a => if a ≤ 0 then 1 else 0
theorem un_mem_radGL {v : Pl K} (x : Fv K v) : un x ∈ SymplecticTransfer.unipotentRadicalGL wt (Fv K v) :=
  Subgroup.subset_closure fun a b h => by fin_cases a <;> fin_cases b <;> simp [un, wt] at h ⊢
theorem rad_conj {v : Pl K} {b : GL (Fin 2) (Fv K v)} (hb : b.val 1 0 = 0) :
    ∀ u ∈ SymplecticTransfer.unipotentRadicalGL wt (Fv K v), b * u * b⁻¹ ∈ SymplecticTransfer.unipotentRadicalGL wt (Fv K v) := by
  intro u hu
  refine Subgroup.closure_induction (p := fun u _ => b * u * b⁻¹ ∈ SymplecticTransfer.unipotentRadicalGL wt (Fv K v)) ?_ (by simp)
    (fun x y _ _ hx hy => by simpa [mul_assoc] using mul_mem hx hy)
    (fun x _ hx => by simpa [mul_assoc] using inv_mem hx) hu
  intro u hu
  have r := fun i j => congrFun (congrFun b.mul_inv i) j
  have e10 := r 1 0
  have e00 := r 0 0
  have e11 := r 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hb, zero_mul, zero_add, Matrix.one_apply] at e10 e00 e11
  simp at e10 e00 e11
  have b11 : b.val 1 1 ≠ 0 := left_ne_zero_of_mul_eq_one e11
  have c10 : (b.val)⁻¹ 1 0 = 0 := e10.resolve_left b11
  have u00 : u.val 0 0 = 1 := by simpa using hu 0 0 le_rfl
  have u11 : u.val 1 1 = 1 := by simpa using hu 1 1 le_rfl
  have u10 : u.val 1 0 = 0 := by simpa using hu 1 0 (by simp [wt])
  refine Subgroup.subset_closure fun i j h => ?_
  fin_cases i <;> fin_cases j <;> simp [wt] at h ⊢ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb, c10, u00, u11, u10] 
  · simpa [c10] using e00
  · exact e11
theorem unipotent_mul_torus_lowerLeft_eq_zero {v : Pl K} {u : GL (Fin 2) (Fv K v)} (hu : SymplecticTransfer.UniT u) (μ : Fin 2 → ℤ) : (u * SymplecticTransfer.tμ 2 v μ).val 1 0 = 0 := by
  have u10 : u.val 1 0 = 0 := by simpa using hu 1 0 (by decide)
  simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, Matrix.mul_apply, Fin.sum_univ_two, u10]
end HilbertGaloisRepresentation.A.UltrametricIntegers
namespace HilbertGaloisRepresentation.A
open UltrametricIntegers
open AdelicSymplecticBasics (Pl Fv)
theorem scLoc : ScLoc := by
  intro K _ _ s l hl hls m V hV
  set ρ := ‖(l : Fv K s)‖ with hρ
  have h0 : (l : Fv K s) ≠ 0 := by
    have : (AdelicSymplecticBasics.toV s) ((l : 𝓞 K) : K) ≠ 0 := (map_ne_zero _).2 (by simpa using hl.ne_zero)
    simpa using this
  have h1 : ρ < 1 := by
    have := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := s) (l : 𝓞 K)).2 hls
    rwa [show (((l : 𝓞 K)) : K) = (l : K) by norm_cast, map_natCast] at this
  have ρ0 : 0 < ρ := norm_pos_iff.2 h0
  obtain ⟨n₀, hn₀⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (hV.mem_nhds V.one_mem)
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (pow_pos ρ0 (m + 2)) (SymplecticTransfer.inv_residueCard_lt_one₂ s)
  set q := (SymplecticTransfer.qv s)⁻¹ with hq
  have q0 : 0 < q := SymplecticTransfer.inv_residueCard_pos₂ s
  have q1 : q < 1 := SymplecticTransfer.inv_residueCard_lt_one₂ s
  set n := n₀ + n₁ + 1 with hn
  set w : Fv K s := (SymplecticTransfer.unif s).val ^ n with hw
  have wn : ‖w‖ = q ^ n := by rw [hw, norm_pow, SymplecticTransfer.norm_unif]
  have w0 : w ≠ 0 := pow_ne_zero _ (SymplecticTransfer.unif s).ne_zero
  have wρ : ‖w‖ ≤ ρ ^ (m + 2) := wn ▸ (pow_le_pow_of_le_one q0.le q1.le (by omega)).trans hn₁.le
  have ρm : ρ ^ (m + 2) ≤ ρ ^ m := pow_le_pow_of_le_one ρ0.le h1.le (by omega)
  have e1 : ρ ^ m ≤ 1 := pow_le_one₀ ρ0.le h1.le
  have hJ : ∀ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL s (Fin 2) n, Bd ‖w‖ (g.val - 1) := fun g hg i j => wn ▸ hg.1 i j
  obtain ⟨τ, hτs, hτ0⟩ := ex_tau m hl h0 h1
  obtain ⟨c, hc, hcu⟩ := ex_c s
  obtain ⟨a, ha⟩ := ex_a (SymplecticTransfer.PrincipalCongruenceSubgroupGL s (Fin 2) n) w0 (wρ.trans ρm) e1 hJ τ hτ0 (cm_bd hc)
  have E0 : Bd 1 (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (Fv K s)) := fun i j => by
    fin_cases i <;> fin_cases j <;> simp
  have unJ : ∀ t : Fv K s, ‖t‖ ≤ 1 → un (w * t) ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL s (Fin 2) n := fun t ht =>
    (SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos (by omega)).2 fun i j => by
      rw [upperUnipotent_val₄, add_sub_cancel_left]
      refine ((E0.smul (w * t)) i j).trans ?_
      rw [mul_one, norm_mul, wn]; exact mul_le_of_le_one_right (pow_nonneg q0.le _) ht
  refine ⟨SymplecticTransfer.PrincipalCongruenceSubgroupGL s (Fin 2) n, a, fun g hg => hn₀ g (SymplecticTransfer.principalCongruenceSubgroupGL_anti (by omega) hg), SymplecticTransfer.principalCongruenceSubgroupGL_open n,
    SymplecticTransfer.principalCongruenceSubgroupGL_compact n, fun g hg hf => fin_tors _ hl h0 h1 (fun g hg => (hJ g hg).mono (wρ.trans
      (pow_le_pow_of_le_one ρ0.le h1.le (by omega)))) hg hf, fun e => ?_, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hτs (Multiplicative.toAdd e)
    refine ⟨⟨_, unJ z.1 z.2⟩, ?_⟩
    have xb : Bd 1 (z.1 • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (Fv K s))) := (E0.smul z.1).mono (by rw [mul_one]; exact z.2)
    rw [ha _ _ xb (by rw [upperUnipotent_val₄, smul_smul])]
    have : (cm c * (z.1 • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (Fv K s)))).trace = z.1 := by
      simp [cm, Matrix.trace_fin_two]
    rw [this, Tz_coe₂, hz]; rfl
  · refine Subgroup.isOpen_mono (H₁ := SymplecticTransfer.PrincipalCongruenceSubgroupGL s (Fin 2) (n + n₁)) (fun g hg => ?_) (SymplecticTransfer.principalCongruenceSubgroupGL_open _)
    have gJ : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL s (Fin 2) n := SymplecticTransfer.principalCongruenceSubgroupGL_anti (by omega) hg
    refine Subgroup.mem_map.2 ⟨⟨g, gJ⟩, MonoidHom.mem_ker.2 ?_, rfl⟩
    have xb : Bd (q ^ n₁) (w⁻¹ • (g.val - 1)) := by
      have := (show Bd (q ^ (n + n₁)) (g.val - 1) from hg.1).smul w⁻¹
      have hw' : ‖w⁻¹‖ * q ^ (n + n₁) = q ^ n₁ := by
        rw [norm_inv, wn, pow_add q n n₁, ← mul_assoc, inv_mul_cancel₀ (pow_pos q0 n).ne', one_mul]
      exact this.mono hw'.le
    have xe : g.val = 1 + w • (w⁻¹ • (g.val - 1)) := by rw [smul_smul, mul_inv_cancel₀ w0, one_smul]; abel
    have xs : q ^ n₁ ≤ ρ ^ m := hn₁.le.trans ρm
    rw [ha ⟨g, gJ⟩ _ (xb.mono (xs.trans e1)) xe]
    have tb := ((cm_bd hc).mul zero_le_one (pow_nonneg q0.le _) xb).trace
    rw [one_mul] at tb
    rw [zeroExtensionOffIntegers_eq_zero e1 hτ0 (tb.trans xs)]; rfl
  · intro χ σ y hχ hσ y0 hy
    refine ⟨two_pos, hσ, ?_⟩
    intro c' ⟨b', hb'⟩ y'
    have c0 : c' = 0 := Fin.ext (by omega)
    subst c0
    show y' ∈ CoinvariantRelationSpan σ.π (SymplecticTransfer.unipotentRadicalGL wt (Fv K s))
    have all : ∀ g, σ.π g y ∈ CoinvariantRelationSpan σ.π (SymplecticTransfer.unipotentRadicalGL wt (Fv K s)) := fun g => by
      obtain ⟨u, μ, κ, hκ, hu, rfl⟩ := SymplecticTransfer.iwasawa_GL g
      have e : σ.π (u * SymplecticTransfer.tμ 2 s μ * κ) y = σ.π (u * SymplecticTransfer.tμ 2 s μ) (σ.π κ y) := by
        rw [MonoidHom.map_mul σ.π]; rfl
      rw [e]
      have hb := rad_conj (unipotent_mul_torus_lowerLeft_eq_zero hu μ)
      refine apply_mem_Wn_of_normalizes (k := Fv K s) (π := σ.π) hb ?_
      have hI := SymplecticTransfer.mem_integralGLSubgroup.1 hκ
      have b1 : Bd 1 κ.val := hI.1
      have b2 : Bd 1 (κ⁻¹).val := hI.2
      have hd : ‖κ.val.det‖ = 1 := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hκ).2
      have hc' : ∀ t : Fv K s, ‖t‖ ≤ 1 → κ⁻¹ * un (w * t) * κ ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL s (Fin 2) n := fun t ht => by
        have := SymplecticTransfer.principalCongruenceSubgroupGL_conj (inv_mem hκ) (unJ t ht)
        rwa [inv_inv] at this
      exact vec_mem (k := Fv K s) (N := l ^ m) (π := σ.π) (Nn := SymplecticTransfer.unipotentRadicalGL wt (Fv K s)) (J := SymplecticTransfer.PrincipalCongruenceSubgroupGL s (Fin 2) n)
        (w := w) (c := c) (τ := τ) (κ := κ) (χ := χ) (y := y) un_mem_radGL a hτs hc hcu w0 ha b1 b2 hd hc' hχ hy
    let W' : Submodule ℂ σ.Y := Submodule.span ℂ (Set.range fun g => σ.π g y)
    have inv : ∀ h, ∀ ξ ∈ W', σ.π h ξ ∈ W' := fun h ξ hξ => by
      refine Submodule.span_induction (p := fun x _ => σ.π h x ∈ W') ?_ (by simp) ?_ ?_ hξ
      · rintro _ ⟨g, rfl⟩
        exact Submodule.subset_span ⟨h * g, by simp only; rw [MonoidHom.map_mul σ.π]; rfl⟩
      · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
      · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
    have yW : y ∈ W' := Submodule.subset_span ⟨1, by simp⟩
    rcases hσ.2.2 W' inv with h | h
    · exact absurd ((Submodule.mem_bot ℂ).1 (h ▸ yW)) y0
    · exact Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact all g) (h ▸ Submodule.mem_top)
end HilbertGaloisRepresentation.A
end
end
section
open scoped NumberField Classical
open NumberField Polynomial
open CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace HilbertGaloisRepresentation
def unitaryFrobeniusPolynomial {F : Fld} [NumberField F] (π : Cusp F (Fin 2)) (P : Ideal Zb) (hP : P.IsMaximal) : ℂ[X] :=
  ((AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt F P hP).v)).map fun z : ℂ => X - Polynomial.C (((√(GaloisComparison.qq F P) : ℝ) : ℂ) * z)).prod
def WeightTwoHilbertGaloisRepExists : Prop := ∀ (F : Fld) [NumberField F] [IsTotallyReal F] (π : Cusp F (Fin 2)) (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ), QuaternionJacquetLanglands.IsWeightTwo π → ∃ R : Rep 2 (Ol l), IsRep (Gal F) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen R) ∧
    ∀ P (hP : P.IsMaximal), (l : Zb) ∉ P → (π.loc (PolarisedDeformation.pt F P hP).v).Sph → PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι F P R (unitaryFrobeniusPolynomial π P hP)
def SplitCMFieldFamilyExists : Prop := ∀ (F : Fld) [NumberField F] [IsTotallyReal F] (l : ℕ) (B : Finset ℕ), l.Prime → (∀ p ∈ B, p.Prime) →
  ∃ d : A.CMQuaternionData, F ≤ d.F ∧ GalOver F d.K ∧ FiniteDimensional ℚ d.K ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal d.E₀) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (∃ p ∈ B, (p : Zb) ∈ P) → Dec P ⊓ Gal F ≤ Gal d.K
def GaloisRepOverSplitCMField : Prop := ∀ (F : Fld) [NumberField F] [IsTotallyReal F] (d : A.CMQuaternionData) (π : Cusp F (Fin 2)) (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ), F ≤ d.F → QuaternionJacquetLanglands.IsWeightTwo π → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal d.E₀) →
  ∃ r : Rep 2 (Ol l), IsRep (Gal d.K) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal d.K) (gen r) ∧
    ∀ P (hP : P.IsMaximal), (l : Zb) ∉ P → Dec P ⊓ Gal F ≤ Gal d.K → (π.loc (PolarisedDeformation.pt F P hP).v).Sph →
      PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι d.K P r (unitaryFrobeniusPolynomial π P hP)
end HilbertGaloisRepresentation
end
end
section
open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPolynomial Filter Topology TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra
noncomputable section
namespace HilbertGaloisRepresentation.A.PolynomialEvaluation
variable {l : ℕ} [Fact l.Prime] {N : ℕ}
def ev (H : Set G) (ρ : Rep N (Ol l)) : MvPolynomial H (Ol l) →+* Ql l :=
  (algebraMap (Ol l) (Ql l)).comp (eval fun g : H => (ρ g).val.trace)
theorem ev_eq (H : Set G) (ρ : Rep N (Ol l)) (Q) :
    ev H ρ Q = ((eval (fun g : H => (ρ g).val.trace) Q : Ol l) : Ql l) := rfl
theorem ev_le (H : Set G) (ρ : Rep N (Ol l)) (Q) : ‖ev H ρ Q‖ ≤ 1 := UnitarySimilitudeShimura.Cl.mem_Ol.1 (Subtype.prop _)
theorem ev_X (H : Set G) (ρ : Rep N (Ol l)) (g) : ev H ρ (X g) = ((ρ g).val.trace : Ol l) := by simp [ev_eq]
theorem ev_C (H : Set G) (ρ : Rep N (Ol l)) (c) : ev H ρ (C c) = c := by simp [ev_eq]
def Rel (H : Set G) {J : Type} (ρ : J → Rep N (Ol l)) (r : Rep N (Ol l)) (c : ℝ) : Prop :=
  ∃ ε > 0, ∀ Q, (∀ j, ‖ev H (ρ j) Q‖ < ε) → ‖ev H r Q‖ ≤ c
theorem rel_of {H : Subgroup G} {J : Type} [Fintype J] {ρ : J → Rep N (Ol l)} {r : Rep N (Ol l)} {D : Set G}
    {m : ℕ} (hD : D ⊆ H) (hc : (H : Set G) ⊆ closure D) (hρ : ∀ j, IsRep H (ρ j)) (hr : IsRep H r)
    (h : ∀ Q : MvPolynomial D (Ol l), (∀ j, eval (fun g : D => (ρ j g).val.trace) Q = 0) →
      (l : Ol l) ^ m ∣ eval (fun g : D => (r g).val.trace) Q) : Rel H ρ r (‖(l : Ql l)‖ ^ m) := by
  obtain ⟨δ, d0, hδ⟩ := UnitarySimilitudeShimura.IdempotentLifting₂.bound _ _ m h
  refine ⟨δ, d0, fun Q hQ => ?_⟩
  have nb : ∀ g : (H : Set G), (𝓝[D] (g : G)).NeBot := fun g => mem_closure_iff_nhdsWithin_neBot.1 (hc g.2)
  let P : G → MvPolynomial D (Ol l) := fun g => if a : g ∈ D then X ⟨g, a⟩ else 0
  let F := Filter.pi fun g : (H : Set G) => 𝓝[D] (g : G)
  have key : ∀ x : Rep N (Ol l), IsRep H x → Tendsto (fun d : Set.Elem (H : Set G) → G =>
      ‖((eval (fun g : D => (x g).val.trace) (bind₁ (fun g : (H : Set G) => P (d g)) Q) : Ol l) : Ql l)‖) F (𝓝 ‖ev H x Q‖) :=
    fun x hx => by
    simp only [UnitarySimilitudeShimura.IdempotentLifting₂.eval_bind, ev_eq]
    refine (UnitarySimilitudeShimura.IdempotentLifting₂.tend (fun g => Tendsto.comp (g := fun d =>
      ((eval (fun g : D => (x g).val.trace) (P d) : Ol l) : Ql l)) ?_ (tendsto_eval_pi _ g)) Q).norm
    have : ContinuousOn (fun g => (((x g).val.trace : Ol l) : Ql l)) H := by
      simp only [← gen_tr]
      exact (continuous_id.matrix_trace).comp_continuousOn hx.2
    exact Tendsto.congr' (eventually_nhdsWithin_of_forall fun d hd => by simp [P, hd])
      ((this g g.2).mono hD).tendsto
  refine le_of_tendsto (key r hr) ?_
  filter_upwards [eventually_all.2 fun j => (key _ (hρ j)).eventually_lt_const (hQ j)] with d hd
  exact hδ _ fun j => by simpa only [UnitarySimilitudeShimura.IdempotentLifting₂.eval_bind, ev_eq] using hd j
theorem Rel.loc {H : Set G} {J : Type} [Fintype J] {ρ : J → Rep N (Ol l)} {r : Rep N (Ol l)} {c : ℝ}
    (h : Rel H ρ r c) : Rel H (fun j : {j // ∀ g ∈ H, (red (ρ j) g).val.trace = (red r g).val.trace} => ρ j) r c := by
  obtain ⟨ε, e0, h⟩ := h
  have : ∀ j, ∃ u : MvPolynomial H (Ol l), ‖ev H r u‖ = 1 ∧
      ((¬ ∀ g ∈ H, (red (ρ j) g).val.trace = (red r g).val.trace) → ev H (ρ j) u = 0) := fun j => by
    by_cases a : ∀ g ∈ H, (red (ρ j) g).val.trace = (red r g).val.trace
    · exact ⟨1, by simp, fun b => (b a).elim⟩
    · push Not at a
      obtain ⟨g, hg, a⟩ := a
      refine ⟨X ⟨g, hg⟩ - C (ρ j g).val.trace, le_antisymm (ev_le _ _ _) (not_lt.1 fun b => a ?_), fun _ => by
        rw [map_sub, ev_X, ev_C, sub_self]⟩
      rw [ev_eq, ← res_iff, map_sub, eval_X, eval_C, map_sub, res_tr, res_tr, sub_eq_zero] at b
      exact b.symm
  choose u u1 u2 using this
  refine ⟨ε, e0, fun Q hQ => ?_⟩
  have := h ((∏ j, u j) * Q) fun j => by
    by_cases a : ∀ g ∈ H, (red (ρ j) g).val.trace = (red r g).val.trace
    · rw [map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ev_le _ _ _)).trans_lt (hQ ⟨j, a⟩)
    · rwa [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ j) (u2 j a), zero_mul, norm_zero]
  simpa [u1] using this
theorem over_of {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) {H : Subgroup G} {r : Rep N (Ol l)} (h : IsRep H r)
    (e : ∀ g ∈ H, ∀ i j, (gen r g).val i j ∈ E) : Over E H (red r) := by
  obtain ⟨σE, p, a, c⟩ := alg.lift_self fd h e
  exact IsLift.over (R := alg.self E fd) (lift_of ⟨h, fun _ _ => rfl⟩ p a c)
def S (H : Set G) {Pt : Type} (ρ : Pt → Rep N (Ol l)) : Subring (Pt → Ql l) :=
  (RingHom.pi fun p => ev H (ρ p)).range
theorem S_const (H : Set G) {Pt : Type} (ρ : Pt → Rep N (Ol l)) (c : Ol l) : (fun _ => (c : Ql l)) ∈ S H ρ :=
  ⟨C c, funext fun _ => ev_C _ _ _⟩
theorem adj_S (H : Set G) {Pt : Type} (ρ : Pt → Rep N (Ol l)) {E : Cf l} {s : Set (Pt → Ql l)}
    (hs : s ⊆ S H ρ) {b} (hb : b ∈ Algebra.adjoin (OE E) s) : b ∈ S H ρ := by
  induction hb using Algebra.adjoin_induction with
  | mem x h => exact hs h
  | algebraMap o => exact S_const H ρ ⟨o, o.2.2⟩
  | add x y _ _ a b => exact add_mem a b
  | mul x y _ _ a b => exact mul_mem a b
theorem core {k : Fld} {Pt : Type} [Finite Pt] (ρ : Pt → Rep N (Ol l)) (p₀ : Pt) (hN : 0 < N)
    (hρ : ∀ p, IsRep (Gal k) (ρ p)) (hI : Irr (Gal k) (red (ρ p₀)))
    (ht : ∀ p, ∀ g ∈ Gal k, (red (ρ p) g).val.trace = (red (ρ p₀) g).val.trace) :
    ∃ Y : Pt → GL (Fin N) (Ol l), Y p₀ = 1 ∧ ∀ g ∈ Gal k, (∀ p, red (cj (Y p) (ρ p)) g = red (ρ p₀) g) ∧
      ∀ a b, (fun p => (gen (cj (Y p) (ρ p)) g).val a b) ∈ S (Gal k) ρ := by
  choose E' fd' hE' using fun p => AutomorphicRepresentationsGL.LB.def_fld (ρ := gen (ρ p))
    ⟨fun a ha b hb => by simp only [gen, (hρ p).1 a ha b hb, map_mul], (hρ p).2⟩
  let E : Cf l := ⨆ p, E' p
  have fd : FiniteDimensional ℚ_[l] E := IntermediateField.finiteDimensional_iSup_of_finite
  have hE : ∀ p, ∀ g ∈ Gal k, ∀ a b, (gen (ρ p) g).val a b ∈ E := fun p g hg a b =>
    le_iSup E' p (hE' p g hg a b)
  let T : G → Pt → Ql l := fun g p => ((ρ p g).val.trace : Ol l)
  let o : ∀ p, ∀ g ∈ Gal k, OE E := fun p g hg => ⟨T g p, by
    simp only [T, ← gen_tr]; exact sum_mem fun i _ => hE p g hg i i, Subtype.prop _⟩
  let B := Algebra.adjoin (OE E) (T '' Gal k)
  let φ := (Algebra.ofId (OE E) (Ql l)).compLeft Pt
  have le : B ≤ φ.range := Algebra.adjoin_le (by rintro _ ⟨g, hg, rfl⟩; exact ⟨fun p => o p g hg, rfl⟩)
  have := noethO fd
  have : Module.Finite (OE E) φ.range := .of_surjective φ.rangeRestrict.toLinearMap φ.rangeRestrict_surjective
  have : Module.Finite (OE E) B :=
    .of_injective (Subalgebra.inclusion le).toLinearMap (Subalgebra.inclusion_injective le)
  have : Nonempty Pt := ⟨p₀⟩
  obtain ⟨C, j, jinj, hj, hle, hm⟩ := exists_completeNoetherianLocal_subring fd B fun b hb => res_mem (by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨o p₀ g hg, fun p => res_eq' ((res_tr _ _).trans ((ht p g hg).trans (res_tr _ _).symm))⟩) hb
  let i : Pt → (C.R →+* Ol l) := coord j hle
  have hT : ∀ g, ∃ x, g ∈ Gal k → j x = T g := fun g => by
    by_cases hg : g ∈ Gal k
    · obtain ⟨x, hx⟩ : T g ∈ j.range := hj ▸ Algebra.subset_adjoin ⟨g, hg, rfl⟩
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => (hg h).elim⟩
  choose t ht' using hT
  have htr : ∀ p, ∀ g ∈ Gal k, i p (t g) = (ρ p g).val.trace := fun p g hg =>
    Subtype.ext (congrFun (ht' g hg) p)
  obtain ⟨R, hR⟩ := desc C i (coord_local j hle hm) (fun x hx => jinj (by
    rw [map_zero]
    exact funext fun p => congrArg Subtype.val (hx p))) hN (over_of fd (hρ p₀) (hE p₀)) hI ρ (fun p => (hρ p).1) t htr
    fun g hg => by rw [← coord_res j hle hm p₀, ← res_tr, ← htr p₀ g hg]
  choose Z hZ using hR
  refine ⟨fun p => Z p₀ * (Z p)⁻¹, mul_inv_cancel _, fun g hg => ?_⟩
  have e : ∀ p, cj (Z p₀ * (Z p)⁻¹) (ρ p) g =
      Z p₀ * Matrix.GeneralLinearGroup.map (i p) (R ⟨g, hg⟩) * (Z p₀)⁻¹ := fun p => by
    rw [cj, hZ p ⟨g, hg⟩]; group
  refine ⟨fun p => ?_, fun a b => ?_⟩
  · rw [red, red, e, hZ p₀ ⟨g, hg⟩]
    simp only [map_mul]
    congr 2
    exact Units.ext (Matrix.ext fun a b => (coord_res j hle hm p _).trans (coord_res j hle hm p₀ _).symm)
  · have : (fun p => (gen (cj (Z p₀ * (Z p)⁻¹) (ρ p)) g).val a b) = ∑ d, (∑ c, (fun _ => ((Z p₀).val a c : Ql l)) *
        j ((R ⟨g, hg⟩).val c d)) * fun _ => ((Z p₀)⁻¹.val d b : Ql l) := by
      funext p
      rw [gen, e]
      change (((_ * _ * _ : Matrix _ _ (Ol l)) a b : Ol l) : Ql l) = _
      simp only [Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply]
      push_cast
      rfl
    rw [this]
    refine sum_mem fun d _ => mul_mem (sum_mem fun c _ => mul_mem (S_const _ _ _)
      (adj_S (E := E) (s := T '' Gal k) _ _ ?_ ?_)) (S_const _ _ _)
    · rintro _ ⟨g, hg, rfl⟩
      exact ⟨X ⟨g, hg⟩, funext fun _ => ev_X _ _ _⟩
    · change _ ∈ B
      rw [← hj]; exact ⟨_, rfl⟩
theorem small {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) {R : CompleteNoetherianLocalAlgebra E} (x : R.R →ₐ[OE E] Ql l) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ maximalIdeal R.R ^ n, ‖x y‖ < ε := by
  obtain ⟨-, ⟨c, c1, hc⟩, -⟩ := alg.ptInt l E R x fd
  have c0 : 0 ≤ c := by simpa using hc 1 0 (zero_mem _)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one c0 c1).eventually_lt_const e0] with n hn y hy
  exact (hc n y hy).trans_lt hn
theorem box_iso {b : ℕ} {k : Fld} {P : Ideal Zb} (t : At l k P) {σ σ' : Rep N (Ol l)} (r : IsRep (loc k P) σ)
    (r' : IsRep (loc k P) σ') (e : Iso (loc k P) σ σ') (h : TameTaylorWilesSystems.Box N b k P σ) : TameTaylorWilesSystems.Box N b k P σ' :=
  have a := PadicHodge.laws'.res N l k k P σ σ' t t le_rfl r r' e.gen
  ⟨a.1 h.1, h.2.imp fun M m => ⟨a.2 M m.1, m.2⟩⟩
end PolynomialEvaluation
open PolynomialEvaluation in
theorem crLim' (hB : PerfectRingCohomology.T.BoxCrystallineQuotientExists) : CrystallineLimit := by
  intro l _ N b k _ P r hP hl hr hI h
  have t : At l k P := ⟨inferInstance, hP, hl⟩
  rcases N.eq_zero_or_pos with rfl | hN
  · obtain ⟨J, _, ρ, D, -, -, h1, h2⟩ := h 1
    by_contra c
    have := UnitarySimilitudeShimura.IdempotentLifting₂.norm_le_of_dvd (h2 1 fun j => (c (Subsingleton.elim (ρ j) r ▸ (h1 j).2)).elim)
    simp only [map_one, OneMemClass.coe_one, norm_one, pow_one] at this
    exact this.not_gt UnitarySimilitudeShimura.IdempotentLifting₂.l_lt
  have gl := goodLoc l k P Fact.out t.1 hP
  have lo : loc k P ≤ Gal k := inf_le_right
  have rl : r ∈ Lifts (loc k P) (red r) := ⟨hr.mono lo, fun _ _ => rfl⟩
  obtain ⟨E₁, f₁, -, o⟩ := alg.over_lift gl rl
  obtain ⟨E₂, f₂, lg⟩ := largeEx l k P t.1
  have fd := fd_sup' f₁ f₂
  obtain ⟨R, u, U⟩ := univ_exists l N _ k P _ fd t.1 hP (o.mono le_sup_left)
  obtain ⟨I, hq, -⟩ := hB N l k P _ _ R u b ⟨t, fd, lg.mono le_sup_right, U⟩
  obtain ⟨x₀, hx₀⟩ := alg.pt_ex fd gl U rl
  refine (hq.pts x₀ r hx₀).1 fun y hy => ?_
  suffices a : ∀ m : ℕ, ‖x₀ y‖ ≤ ‖(l : Ql l)‖ ^ m from norm_le_zero_iff.1
    (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) UnitarySimilitudeShimura.IdempotentLifting₂.l_lt) a)
  intro m
  obtain ⟨J, _, ρ, D, hD, hc, h1, h2⟩ := h m
  obtain ⟨ε, e0, he⟩ := (rel_of hD hc (fun j => (h1 j).1) hr h2).loc
  let J' := {j // ∀ g ∈ (Gal k : Set G), (red (ρ j) g).val.trace = (red r g).val.trace}
  let ρ' : Option J' → Rep N (Ol l) := fun p => p.elim r fun j => ρ j
  have hρ' : ∀ p, IsRep (Gal k) (ρ' p) := by rintro (_ | j); exacts [hr, (h1 j).1]
  obtain ⟨Y, Y1, hY⟩ := core ρ' none hN hρ' hI (by rintro (_ | j); exacts [fun _ _ => rfl, j.2])
  have rp : ∀ p, IsRep (loc k P) (cj (Y p) (ρ' p)) := fun p => isRep_conjRep₂ ((hρ' p).mono lo) _
  choose x hx using fun p => alg.pt_ex fd gl U ⟨rp p, fun g hg => (hY g (lo hg)).1 p⟩
  obtain rfl : x₀ = x none := alg.pt_uniq fd gl.1 U hx₀ (hx none) fun g _ => by simp [cj, Y1, ρ']
  obtain ⟨n, hn⟩ := (eventually_all.2 fun p => small fd (x p) (lt_min e0 (UnitarySimilitudeShimura.IdempotentLifting₂.l_pos (l := l) m))).exists
  obtain ⟨a, ha, hya⟩ := (alg.extendedUniversalProperty₂ l N _ _ _ R u fd gl.1 U).1 y n
  have : (AlgHom.pi x) a ∈ S (Gal k) ρ' := adj_S _ _ (s := AlgHom.pi x '' {e : R.R | ∃ g ∈ loc k P, ∃ i j, e = (u g).val i j}) (by
      rintro _ ⟨_, ⟨g, hg, i, j, rfl⟩, rfl⟩
      show _ ∈ S _ _
      convert (hY g (lo hg)).2 i j using 2
      exact congrArg (fun M => M.val i j) (hx _ g hg))
    (by rw [Algebra.adjoin_image]; exact ⟨a, ha, rfl⟩)
  obtain ⟨Q, hQ⟩ := this
  have hQ' : ∀ p, ev (Gal k) (ρ' p) Q = x p a := congrFun hQ
  have := he Q fun j => by
    have z : x (some j) y = 0 := (hq.pts _ _ (hx (some j))).2
      (box_iso t ((h1 j).1.mono lo) (rp (some j)) ⟨Y (some j), fun _ _ => rfl⟩ (h1 j).2) hy
    have := (hn (some j) _ hya).trans_le (min_le_left _ _)
    rwa [map_sub, z, zero_sub, norm_neg, ← hQ'] at this
  rw [← sub_add_cancel y a, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((hn none _ hya).trans_le (min_le_right _ _)).le (hQ' none ▸ this))
theorem crLim : UnitarySimilitudeShimura.Carayol → PerfectRingCohomology.T.BoxCrystallineQuotientExists → CrystallineLimit := fun _ => crLim'
end HilbertGaloisRepresentation.A
end
end
section
open scoped Classical Matrix
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.A.UnitaryGroupElements
section sl
variable {k : Type} [Field k] {A : Type} [CommGroup A] (f : GL (Fin 2) k →* A)
def mkG (a b c e : k) (h : a * e - b * c ≠ 0) : GL (Fin 2) k :=
  GeneralLinearGroup.mkOfDetNeZero !![a, b; c, e] (by simpa [Matrix.det_fin_two_of] using h)
theorem val_mkG_eq_matrix (a b c e : k) (h) : (mkG a b c e h).val = !![a, b; c, e] := rfl
theorem one_ne (x : k) (hx0 : x ≠ 0) : x * 1 - 0 * 0 ≠ 0 := by simpa using hx0
theorem one_ne' (x : k) (hx0 : x ≠ 0) : 1 * x - 0 * 0 ≠ 0 := by simpa using hx0
theorem u_ne (b : k) : (1 : k) * 1 - b * 0 ≠ 0 := by simp
theorem l_ne (c : k) : (1 : k) * 1 - 0 * c ≠ 0 := by simp
theorem eq_one_of {a b c : A} (h : a * b * c = c * b) : a = 1 := by
  rw [mul_assoc, mul_comm c b] at h; exact mul_eq_right.1 h
theorem f_u {x : k} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (b : k) : f (mkG 1 b 0 1 (u_ne b)) = 1 := by
  have hx : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  refine eq_one_of (b := f (mkG 1 (b / (x - 1)) 0 1 (u_ne _))) (c := f (mkG x 0 0 1 (one_ne x hx0))) ?_
  rw [← map_mul, ← map_mul, ← map_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [val_mkG_eq_matrix, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
theorem f_l {x : k} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (c : k) : f (mkG 1 0 c 1 (l_ne c)) = 1 := by
  have hx : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  refine eq_one_of (b := f (mkG 1 0 (c / (x - 1)) 1 (l_ne _))) (c := f (mkG 1 0 0 x (one_ne' x hx0))) ?_
  rw [← map_mul, ← map_mul, ← map_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [val_mkG_eq_matrix, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
theorem f_d {a : k} (ha : a ≠ 0) : f (mkG a 0 0 a⁻¹ (by simp [ha])) = 1 := by
  refine eq_one_of (b := f (mkG 0 1 1 0 (by simp))) (c := f (mkG a 0 0 1 (one_ne a ha))) ?_
  rw [← map_mul, ← map_mul, ← map_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [val_mkG_eq_matrix, Matrix.mul_apply, Fin.sum_univ_two, ha]
theorem kill {x : k} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (M : GL (Fin 2) k) (hM : M.val.det = 1) : f M = 1 := by
  rw [Matrix.det_fin_two] at hM
  by_cases hc : M.val 1 0 = 0
  · have ha : M.val 0 0 ≠ 0 := fun h => by simp [h, hc] at hM
    have e : M = mkG (M.val 0 0) 0 0 (M.val 0 0)⁻¹ (by simp [ha]) * mkG 1 (M.val 0 1 / M.val 0 0) 0 1 (u_ne _) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [val_mkG_eq_matrix, Matrix.mul_apply, Fin.sum_univ_two, hc]
      · field_simp
      · rw [hc, mul_zero, sub_zero] at hM; exact (inv_eq_of_mul_eq_one_right hM).symm
    rw [e, map_mul, f_d f ha, f_u f hx0 hx1, mul_one]
  · have e : M = mkG 1 ((M.val 0 0 - 1) / M.val 1 0) 0 1 (u_ne _) * mkG 1 0 (M.val 1 0) 1 (l_ne _) *
        mkG 1 ((M.val 1 1 - 1) / M.val 1 0) 0 1 (u_ne _) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [val_mkG_eq_matrix, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
        first | ring1 | linear_combination hM | linear_combination (-1 : k) * hM
    rw [e, map_mul, map_mul, f_u f hx0 hx1, f_l f hx0 hx1, f_u f hx0 hx1, mul_one, mul_one]
end sl
end HilbertGaloisRepresentation.A.UnitaryGroupElements
end
open scoped NumberField Classical Matrix Topology
open NumberField Filter CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicComparison (Rp GLv)
open QuaternionJacquetLanglands (U2 FormsOfLevel₃ FormsOfOpenLevel Const Has IsIsotypic₂ IsSplitPlaceEmbedding pw IntegralUnitaryLevel LocalUnitarySubgroup)
open UnitarySimilitudeShimura (GLw KOs EigV hk subgroupFixedVectors HeckeIndicator₂ SplitE)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.A.UnitaryGroupElements
variable (d : CMQuaternionData)
theorem coe (a : d.F) : ((algebraMap d.F d.K a : d.K) : Qb) = (a : Qb) := rfl
theorem sk_mono {U V : Subgroup d.Γ} (h : U ≤ V) {f : d.Γ → ℂ} (hf : f ∈ FormsOfLevel₃ d.Δ ℂ V) : f ∈ FormsOfLevel₃ d.Δ ℂ U :=
  ⟨hf.1, fun k hk => hf.2 k (h hk)⟩
theorem two_ne (w : Pl d.K) : (2 : AdelicSymplecticBasics.Fv d.K w) ≠ 0 ∧ (2 : AdelicSymplecticBasics.Fv d.K w) ≠ 1 := by
  have h := (algebraMap d.K (AdelicSymplecticBasics.Fv d.K w)).injective
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have : algebraMap d.K (AdelicSymplecticBasics.Fv d.K w) 2 = algebraMap d.K _ 0 := by rw [map_ofNat, map_zero, e]
    exact two_ne_zero (h this)
  · have : algebraMap d.K (AdelicSymplecticBasics.Fv d.K w) 2 = algebraMap d.K _ 1 := by rw [map_ofNat, map_one, e]
    exact OfNat.ofNat_ne_one 2 (h this)
theorem det_i {w : Pl d.K} (i : GLw w 2 →* d.Γ) (h : GLw w 2) (hh : h.val.det = 1) : (i h).1.val.det = 1 := by
  have e := kill (Matrix.GeneralLinearGroup.det.comp ((U2 d.C).subtype.comp i)) (two_ne d w).1 (two_ne d w).2 h hh
  have := congrArg Units.val e
  simpa using this
theorem map_mem_Uv_of_isI {w : Pl d.K} {i : GLw w 2 →* d.Γ} (hi : IsSplitPlaceEmbedding d.C w i) (h : GLw w 2) : i h ∈ LocalUnitarySubgroup d.C w :=
  Subgroup.mem_iInf.2 fun u => Subgroup.mem_iInf.2 fun hu => MonoidHom.mem_ker.2 ((hi h).2 u hu.1 hu.2)
variable {d}
theorem inc (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) : ∀ w, conjPlace d.K w ≠ w → ∃ i : GLw w 2 →* d.Γ, IsSplitPlaceEmbedding d.C w i ∧ Continuous i ∧
    Continuous (pw d.C w) ∧ (∀ h g, pw d.C w g = 1 → Commute (i h) g) ∧ (∀ i', IsSplitPlaceEmbedding d.C w i' → i' = i) ∧
    (∀ h, h.val.det = 1 → (i h).1.val.det = 1) ∧ ∀ δ ∈ d.Δ, pw d.C w δ = 1 → δ = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, hδ, -, hsp⟩ := hS d.F d.K d.C d.Q (coe d) d.two
  intro w hw
  obtain ⟨⟨i, hi⟩, H⟩ := hsp w hw
  obtain ⟨hc, hU, hcomm, -⟩ := H i hi
  refine ⟨i, hi, hc, (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ w).comp continuous_subtype_val, fun h g hg => (hcomm g h hg).symm,
    fun i' hi' => MonoidHom.ext fun h => ?_, fun h hh => det_i d i h hh, fun δ hδ' hp => (hδ δ hδ').1 w hp⟩
  rw [hU _ (map_mem_Uv_of_isI d hi' h), (hi' h).1]
theorem cls (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) : ∀ U : Subgroup d.Γ, IsOpen (U : Set d.Γ) → ∃ Y : Finset d.Γ, ∀ g, ∃ δ ∈ d.Δ,
    ∃ y ∈ Y, ∃ u ∈ U, g = δ * y * u := (hS d.F d.K d.C d.Q (coe d) d.two).2.2.2.2.2.2.1
theorem fin (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) : ∀ U : Subgroup d.Γ, IsCompact (U : Set d.Γ) → ∀ g,
    {u | u ∈ U ∧ g * u * g⁻¹ ∈ d.Δ}.Finite := by
  obtain ⟨-, -, -, -, -, -, -, hfin, -⟩ := hS d.F d.K d.C d.Q (coe d) d.two
  intro U hU g
  have hA := hfin _ (hU.image (f := fun u => g * u * g⁻¹) (by fun_prop))
  refine (hA.preimage (f := fun u => g * u * g⁻¹) (fun a _ b _ e => by simpa using e)).subset ?_
  rintro u ⟨hu, hd⟩
  exact ⟨⟨u, hu, rfl⟩, hd⟩
theorem lev (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) : ∀ f ∈ FormsOfOpenLevel d.Δ ℂ, ∃ U, d.IsOpenCompactLevel U ∧ f ∈ FormsOfLevel₃ d.Δ ℂ U := by
  obtain ⟨hKo, hKc, -⟩ := hS d.F d.K d.C d.Q (coe d) d.two
  let T : Submodule ℂ (d.Γ → ℂ) :=
    { carrier := {f | ∃ U, d.IsOpenCompactLevel U ∧ f ∈ FormsOfLevel₃ d.Δ ℂ U}
      add_mem' := by
        rintro f g ⟨U, hU, hf⟩ ⟨V, hV, hg⟩
        refine ⟨U ⊓ V, ⟨?_, ?_⟩, add_mem (sk_mono d inf_le_left hf) (sk_mono d inf_le_right hg)⟩
        · rw [Subgroup.coe_inf]; exact hU.1.inter hV.1
        · rw [Subgroup.coe_inf]; exact hU.2.inter_right (Subgroup.isClosed_of_isOpen _ hV.1)
      zero_mem' := ⟨IntegralUnitaryLevel d.C, ⟨hKo, hKc⟩, zero_mem _⟩
      smul_mem' := fun c f ⟨U, hU, hf⟩ => ⟨U, hU, Submodule.smul_mem _ c hf⟩ }
  have hT : FormsOfOpenLevel d.Δ ℂ ≤ T := iSup₂_le fun K hK f hf => by
    refine ⟨K ⊓ IntegralUnitaryLevel d.C, ⟨?_, ?_⟩, sk_mono d inf_le_left hf⟩
    · rw [Subgroup.coe_inf]; exact IsOpen.inter hK hKo
    · rw [Subgroup.coe_inf]; exact hKc.inter_left (Subgroup.isClosed_of_isOpen K hK)
  exact fun f hf => hT hf
end HilbertGaloisRepresentation.A.UnitaryGroupElements
end
open scoped NumberField Classical Matrix Topology
open NumberField Filter CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicComparison (Rp GLv)
open QuaternionJacquetLanglands (U2 FormsOfLevel₃ FormsOfOpenLevel Const Has IsIsotypic₂ IsSplitPlaceEmbedding pw IntegralUnitaryLevel LocalUnitarySubgroup)
open UnitarySimilitudeShimura (GLw KOs EigV hk subgroupFixedVectors HeckeIndicator₂ SplitE)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.A.UnitaryGroupElements
variable {d : CMQuaternionData}
theorem good_out (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) {U : Subgroup d.Γ} (hU : IsCompact (U : Set d.Γ)) :
    ∀ᶠ w in cofinite, ∀ u ∈ U, pw d.C w u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := by
  obtain ⟨hKo, -, hKm, -⟩ := hS d.F d.K d.C d.Q (coe d) d.two
  obtain ⟨t, -, ht⟩ := hU.elim_nhds_subcover (fun y => (fun g => y⁻¹ * g) ⁻¹' (IntegralUnitaryLevel d.C : Set d.Γ))
    fun y _ => (hKo.preimage (by fun_prop)).mem_nhds (by simp)
  refine ((Filter.eventually_all_finset t).2 fun y _ => AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ y.1).mono fun w hw u hu => ?_
  obtain ⟨y, hy, hu'⟩ := Set.mem_iUnion₂.1 (ht hu)
  have e : u = y * (y⁻¹ * u) := by group
  rw [e, map_mul]
  exact mul_mem (hw y hy) ((hKm _).1 hu' w)
theorem good_in (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) {U : Subgroup d.Γ} (hU : IsOpen (U : Set d.Γ)) :
    ∀ᶠ w in cofinite, ∀ i, IsSplitPlaceEmbedding d.C w i → ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2), i k ∈ U := by
  obtain ⟨-, -, -, -, -, hK2, -⟩ := hS d.F d.K d.C d.Q (coe d) d.two
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU
  have h1 : (1 : QuaternionJacquetLanglands.FiniteAdelicGL2 d.K) ∈ O := by
    have : (1 : d.Γ) ∈ ((↑) : d.Γ → QuaternionJacquetLanglands.FiniteAdelicGL2 d.K) ⁻¹' O := hOU ▸ U.one_mem
    simpa using this
  obtain ⟨S, V, hV, hSV⟩ := SimpleTraceFormula.Soft.exists_product_nhds_one_subset O (hO.mem_nhds h1)
  have E : ∀ᶠ w in cofinite, w ∉ S ∧ conjPlace d.K w ∉ S :=
    Filter.eventually_cofinite.2 ((S.finite_toSet.union (S.finite_toSet.image (conjPlace d.K))).subset fun w hw => by
      by_cases h : w ∈ S
      · exact Or.inl h
      · refine Or.inr ⟨conjPlace d.K w, ?_, cPl_cPl w⟩
        by_contra h'; exact hw ⟨h, h'⟩)
  refine E.mono fun w hw i hi k hk => ?_
  have hc := hw.2
  have : ((i k : d.Γ) : QuaternionJacquetLanglands.FiniteAdelicGL2 d.K) ∈ O := by
    refine hSV _ (fun v hv => ?_) fun v hv => ?_
    · have e : pw d.C v (i k) = 1 := (hi k).2 v (fun h => hw.1 (h ▸ hv)) fun h => hc (h ▸ hv)
      exact (show SimpleTraceFormula.cp v ((i k : d.Γ) : QuaternionJacquetLanglands.FiniteAdelicGL2 d.K) = 1 from e) ▸ mem_of_mem_nhds (hV v)
    · by_cases h₁ : v = w
      · subst h₁; show pw d.C v (i k) ∈ _; rw [(hi k).1]; exact hk
      by_cases h₂ : v = conjPlace d.K w
      · subst h₂; exact hK2 w (i k) (by rw [(hi k).1]; exact hk)
      exact (show pw d.C v (i k) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) from ((hi k).2 v h₁ h₂).symm ▸ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)).one_mem)
  have h' : i k ∈ ((↑) : d.Γ → QuaternionJacquetLanglands.FiniteAdelicGL2 d.K) ⁻¹' O := this
  rw [hOU] at h'; exact h'
theorem good (hS : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties) : ∀ U, d.IsOpenCompactLevel U → ∀ᶠ w in cofinite, ∀ i, conjPlace d.K w ≠ w → IsSplitPlaceEmbedding d.C w i →
    d.At U i (KOs w 2) := fun _ hU => ((good_out hS hU.2).and (good_in hS hU.1)).mono fun w hw i _ hi =>
  ⟨hi, fun u hu => UnitarySimilitudeShimura.LocalHeckeLift.kos_eq (w := w) (N := 2) ▸ hw.1 u hu, fun k hk =>
    hw.2 i hi k (UnitarySimilitudeShimura.LocalHeckeLift.kos_eq (w := w) (N := 2) ▸ hk)⟩
end HilbertGaloisRepresentation.A.UnitaryGroupElements
end
end
section
open scoped NumberField Classical Matrix Topology
open NumberField Filter CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicComparison (Rp GLv)
open UnitarySimilitudeShimura (GLw KOs EigV hk subgroupFixedVectors HeckeIndicator₂ SplitE)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.A.UnitaryGroupElements
variable {E : Type} [Field E] [NumberField E] {w : Pl E}
theorem kos_open' : IsOpen (KOs w 2 : Set (GLw w 2)) := by rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_open
theorem kos_cpt' : IsCompact (KOs w 2 : Set (GLw w 2)) := by rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_compact
theorem irr_top (σ : Rp (GLv (Fin 2) w)) (hσ : σ.Good) : UnitarySimilitudeShimura.HS.Irr σ.π ⊤ := by
  obtain ⟨-, hnt, hirr⟩ := hσ
  exact ⟨fun h => by
    obtain ⟨a, b, hab⟩ := hnt
    exact hab ((Submodule.eq_bot_iff _).1 h a trivial ▸ ((Submodule.eq_bot_iff _).1 h b trivial).symm),
    fun _ _ _ => trivial, fun P _ hP => hirr P hP⟩
theorem loc_scal (σ : Rp (GLv (Fin 2) w)) (hσ : σ.Good) (j : ℕ) :
    ∃ s : ℂ, ∀ y ∈ subgroupFixedVectors (KOs w 2) σ.π, hk (KOs w 2) σ.π (HeckeIndicator₂ w 2 j) y = s • y := by
  set M := subgroupFixedVectors (KOs w 2) σ.π
  obtain ⟨W₀, hW₀, hM₀⟩ := (SimpleTraceFormula.adm_gl hσ).2 _ kos_open'
  have : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le (S₂ := W₀)
    fun y hy => hM₀ y fun k hk => UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hy k hk
  by_cases hM : M = ⊥
  · exact ⟨0, fun x hx => by rw [hM, Submodule.mem_bot] at hx; rw [hx, map_zero, smul_zero]⟩
  have hT := UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator (w := w) (N := 2) j
  set f := hk (KOs w 2) σ.π (HeckeIndicator₂ w 2 j)
  have sM : ∀ x ∈ M, f x ∈ M := fun x hx => UnitarySimilitudeShimura.Hk.heckeOperator_mem_fixedVectors₃ hT hx
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.2 hM
  obtain ⟨s, hs⟩ := Module.End.exists_eigenvalue (f.restrict sM)
  obtain ⟨v, hv⟩ := hs.exists_hasEigenvector
  set W : Submodule ℂ σ.Y := M ⊓ LinearMap.ker (f - s • 1)
  have hW : ∀ x, x ∈ W ↔ x ∈ M ∧ f x = s • x := fun x => by
    simp only [W, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero]
  have hst : ∀ φ, UnitarySimilitudeShimura.HFn (KOs w 2) φ → ∀ x ∈ W, hk (KOs w 2) σ.π φ x ∈ W := by
    intro φ hφ x hx
    obtain ⟨hxM, hfx⟩ := (hW x).1 hx
    refine (hW _).2 ⟨UnitarySimilitudeShimura.Hk.heckeOperator_mem_fixedVectors₃ hφ hxM, ?_⟩
    show hk _ _ _ (hk _ _ φ x) = _
    rw [← UnitarySimilitudeShimura.Hk.heckeOperator_conv hT hφ hxM, UnitarySimilitudeShimura.LocalHeckeLift.conv_comm hT hφ, UnitarySimilitudeShimura.Hk.heckeOperator_conv hφ hT hxM]
    show hk _ _ φ (f x) = _
    rw [hfx, map_smul]
  have hne : W ≠ ⊥ := by
    intro h
    have hv1 : (v : σ.Y) ∈ W := (hW _).2 ⟨v.2, by
      have := Module.End.mem_eigenspace_iff.1 hv.1
      exact congrArg Subtype.val this⟩
    rw [h, Submodule.mem_bot] at hv1
    exact hv.2 (Subtype.ext hv1)
  have hWM := (UnitarySimilitudeShimura.HS.simple kos_open' kos_cpt' (irr_top σ hσ) (W := W) (by
    rw [top_inf_eq]; exact inf_le_left) hst).resolve_left hne
  refine ⟨s, fun x hx => ?_⟩
  rw [top_inf_eq] at hWM
  exact ((hW x).1 (hWM ▸ hx)).2
theorem loc_eig (σ : Rp (GLv (Fin 2) w)) (hσ : σ.Good) : ∃ α : Fin 2 → ℂ, ∃ t : ℕ → ℂ,
    (∀ j ≤ 2, ∀ y ∈ subgroupFixedVectors (KOs w 2) σ.π, hk (KOs w 2) σ.π (HeckeIndicator₂ w 2 j) y = t j • y) ∧
    UnitarySimilitudeShimura.hpoly 2 (UnitarySimilitudeShimura.qw w) t = ∏ i, (X - C (α i)) := by
  obtain ⟨s₁, h₁⟩ := loc_scal σ hσ 1
  obtain ⟨s₂, h₂⟩ := loc_scal σ hσ 2
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (s₁ ^ 2 - 4 * ((UnitarySimilitudeShimura.qw w : ℂ) * s₂))
  let t : ℕ → ℂ := fun j => if j = 0 then 1 else if j = 1 then s₁ else s₂
  refine ⟨![(s₁ + z) / 2, (s₁ - z) / 2], t, fun j hj y hy => ?_, ?_⟩
  · interval_cases j
    · simp [t, UnitarySimilitudeShimura.D.hk_Tj_zero_apply_of_fixed hy]
    · simpa [t] using h₁ y hy
    · simpa [t] using h₂ y hy
  · have e : UnitarySimilitudeShimura.hpoly 2 (UnitarySimilitudeShimura.qw w) t = X ^ 2 - C s₁ * X + C ((UnitarySimilitudeShimura.qw w : ℂ) * s₂) := by
      simp [UnitarySimilitudeShimura.hpoly, Finset.sum_range_succ, t, ← C_mul_X_pow_eq_monomial]; ring_nf
    rw [e, Fin.prod_univ_two]
    have e2 : (UnitarySimilitudeShimura.qw w : ℂ) * s₂ = (s₁ + z) / 2 * ((s₁ - z) / 2) := by linear_combination (-1 / 4 : ℂ) * hz
    have e1 : s₁ = (s₁ + z) / 2 + (s₁ - z) / 2 := by ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [e2]; conv_lhs => rw [e1]
    simp only [map_add, map_mul]; ring_nf
end HilbertGaloisRepresentation.A.UnitaryGroupElements
end
open scoped NumberField Classical Matrix Topology
open NumberField Filter CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicComparison (Rp GLv)
open QuaternionJacquetLanglands (U2 FormsOfLevel₃ FormsOfOpenLevel Const Has IsIsotypic₂ IsSplitPlaceEmbedding pw IntegralUnitaryLevel LocalUnitarySubgroup)
open UnitarySimilitudeShimura (GLw KOs EigV hk subgroupFixedVectors HeckeIndicator₂ SplitE)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.A.UnitaryGroupElements
section gen
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
theorem sum_cosets_mem_fixedVectors {L M : Subgroup G} [Fintype (L ⧸ M.subgroupOf L)] (ρ : G →* Module.End ℂ V) {z : V}
    (hz : z ∈ subgroupFixedVectors M ρ) : ∑ κ : L ⧸ M.subgroupOf L, ρ (κ.out : L) z ∈ subgroupFixedVectors L ρ := by
  refine UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun a ha => ?_
  rw [map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (MulAction.toPerm (⟨a, ha⟩ : L)) fun κ : L ⧸ M.subgroupOf L => ρ (κ.out : L) z)
  refine Finset.sum_congr rfl fun κ _ => ?_
  show ρ a (ρ (κ.out : L) z) = ρ (((⟨a, ha⟩ : L) • κ).out : L) z
  have e : (⟨a, ha⟩ : L) • κ = (((⟨a, ha⟩ : L) * κ.out : L) : L ⧸ M.subgroupOf L) := by
    conv_lhs => rw [← QuotientGroup.out_eq' κ]
    rfl
  obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (M.subgroupOf L) ((⟨a, ha⟩ : L) * κ.out)
  rw [e, hm]
  have hm' : ((m : L) : G) ∈ M := m.2
  simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply]
  rw [UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hz _ hm']
theorem hecke_comm_equivariant_map {K : Subgroup G} {σ : Rp G} {ρ : G →* Module.End ℂ V} (j : σ.Y →ₗ[ℂ] V)
    (hj : ∀ g y, j (σ.π g y) = ρ g (j y)) {φ : G → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) (y : σ.Y) :
    hk K ρ φ (j y) = j (hk K σ.π φ y) := by
  have h0 : ∀ δ ∉ UnitarySimilitudeShimura.Hk.sup hφ, φ δ.out = 0 := fun δ h => by
    by_contra h'; exact h ((UnitarySimilitudeShimura.Hk.mem_sup hφ).2 h')
  rw [UnitarySimilitudeShimura.Hk.hk_apply_eq_sum_of_support_subset (ρ := ρ) φ _ h0, UnitarySimilitudeShimura.Hk.hk_apply_eq_sum_of_support_subset (ρ := σ.π) φ _ h0, map_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [map_zsmul, hj]
def stab (σ : Rp G) (y : σ.Y) : Subgroup G where
  carrier := {g | σ.π g y = y}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul, Module.End.mul_apply] at *; rw [hb, ha]
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_setOf_eq] at *
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
theorem eig_span [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G} (hKc : IsCompact (K : Set G))
    (ρ : G →* Module.End ℂ V) (σ : Rp G) (hsm : SymplecticTransfer.Smooth σ.π) {φ : G → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) {s : ℂ}
    (hs : ∀ y ∈ subgroupFixedVectors K σ.π, hk K σ.π φ y = s • y) {f : V}
    (hf : f ∈ Submodule.span ℂ {f | ∃ j : σ.Y →ₗ[ℂ] V, (∀ g y, j (σ.π g y) = ρ g (j y)) ∧ ∃ y, f = j y})
    (hK : f ∈ subgroupFixedVectors K ρ) : hk K ρ φ f = s • f := by
  set W : Submodule ℂ V := subgroupFixedVectors K ρ ⊓ LinearMap.ker (hk K ρ φ - s • 1)
  have hW : ∀ x, x ∈ W ↔ x ∈ subgroupFixedVectors K ρ ∧ hk K ρ φ x = s • x := fun x => by
    simp only [W, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero]
  have hQ : f ∈ UnitarySimilitudeShimura.HS.AveragesInSubspace K ρ W := by
    refine Submodule.span_le.2 ?_ hf
    rintro _ ⟨j, hj, y, rfl⟩
    refine ⟨stab σ y, hsm y, fun L hL hle => ?_⟩
    haveI := UnitarySimilitudeShimura.HS.fin_idx hKc hL
    letI := Fintype.ofFinite (K ⧸ L.subgroupOf K)
    rw [UnitarySimilitudeShimura.HS.avg_apply]
    have e : ∑ κ : K ⧸ L.subgroupOf K, ρ (κ.out : K) (j y) =
        j (∑ κ : K ⧸ L.subgroupOf K, σ.π (κ.out : K) y) := by
      rw [map_sum]; simp only [hj]
    have hz := sum_cosets_mem_fixedVectors (L := K) (M := L) σ.π (z := y) (UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun a ha => hle ha)
    rw [e]
    refine (hW _).2 ⟨UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun a ha => by rw [← hj, UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hz a ha], ?_⟩
    rw [hecke_comm_equivariant_map j hj hφ, hs _ hz, map_smul]
  obtain ⟨L₀, h₀, H⟩ := hQ
  have h := H L₀ h₀ le_rfl
  haveI := UnitarySimilitudeShimura.HS.fin_idx hKc h₀
  letI := Fintype.ofFinite (K ⧸ L₀.subgroupOf K)
  haveI : Nonempty (K ⧸ L₀.subgroupOf K) := ⟨QuotientGroup.mk 1⟩
  rw [UnitarySimilitudeShimura.HS.avg_fix hK] at h
  exact ((hW _).1 ((W.smul_mem_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 h)).2
end gen
variable {d : CMQuaternionData}
theorem scal : ∀ x w i, d.IsIsotypicPiece x → conjPlace d.K w ≠ w → IsSplitPlaceEmbedding d.C w i → ∃ α, ∀ f ∈ x,
    f ∈ subgroupFixedVectors (KOs w 2) (d.ρ i) → EigV w 2 (d.ρ i) f α := by
  intro x w i hx hw hi
  obtain ⟨σ, hσ, -, hI⟩ := hx.2.2 w i hw hi
  obtain ⟨α, t, ht, hp⟩ := loc_eig σ hσ
  refine ⟨α, fun f hf hK => ⟨hK, t, fun j hj => ?_, hp⟩⟩
  refine eig_span kos_cpt' (d.ρ i) σ hσ.1 (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator j) (ht j hj) ?_ hK
  refine Submodule.span_mono ?_ (hI hf)
  rintro _ ⟨J, -, hJ, y, rfl⟩
  exact ⟨J, hJ, y, rfl⟩
theorem pc_res_of_const_of_pair (hR : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) (σ χ) (hc : Const d.Q.Γ σ) (hp : QuaternionJacquetLanglands.Pair σ χ) : d.IsIsotypicPiece (QuaternionJacquetLanglands.Res d.C σ χ) := by
  obtain ⟨-, -, -, -, hSF, -, hst, -, hsp, -⟩ := hR d.F d.K d.C d.Q (coe d) d.two σ χ hc hp
  refine ⟨hSF, hst, fun w i hw hi => ?_⟩
  obtain ⟨⟨τ, hτ⟩, H⟩ := hsp w hw
  obtain ⟨h1, h2, h3⟩ := H τ i hτ hi
  exact ⟨τ, h1, h2, h3⟩
theorem span (hP : QuaternionJacquetLanglands.UnitaryFormsSpannedByQuaternionic) (hR : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) :
    ∀ U, d.IsOpenCompactLevel U → FormsOfLevel₃ d.Δ ℂ U ≤ ⨆ x ∈ {x | d.IsIsotypicPiece x}, x ⊓ FormsOfLevel₃ d.Δ ℂ U := by
  intro U hU
  obtain ⟨-, hsp⟩ := hP d.F d.K d.C d.Q (coe d) d.two
  have hSF : FormsOfOpenLevel d.Δ ℂ ≤ FormsOfLevel₃ d.Δ ℂ ⊥ := iSup₂_le fun K _ f hf => sk_mono d bot_le hf
  have hle : FormsOfLevel₃ d.Δ ℂ U ≤ FormsOfOpenLevel d.Δ ℂ := le_iSup₂ (f := fun (K : Subgroup d.Γ)
    (_ : K ∈ {K : Subgroup d.Γ | IsOpen (K : Set d.Γ)}) => FormsOfLevel₃ d.Δ ℂ K) U hU.1
  refine (hsp U (fun _ => 1) (FormsOfLevel₃ d.Δ ℂ U) hU.2 fun Φ => ⟨fun h => ⟨hle h, fun k hk x => by
    rw [one_mul]; exact h.2 k hk x⟩, fun h => ⟨(hSF h.1).1, fun k hk x => by rw [h.2 k hk x, one_mul]⟩⟩).trans
    (iSup_le fun p => ?_)
  exact le_iSup₂_of_le (QuaternionJacquetLanglands.Res d.C p.1.1 p.1.2) (pc_res_of_const_of_pair hR _ _ p.2.1 p.2.2) le_rfl
end HilbertGaloisRepresentation.A.UnitaryGroupElements
end
end
