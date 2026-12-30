import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.PolynomialIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolynomialRealisedMatrices
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂

section InjectivityAuxiliary
variable {A : Type} [CommRing A] {E : Cx A}

theorem aEnd_of_mul (X Y : End E) : DegreewiseAddEnd.of (X * Y) = DegreewiseAddEnd.of X * DegreewiseAddEnd.of Y := rfl
theorem aEnd_of_sub (X Y : End E) : DegreewiseAddEnd.of (X - Y) = DegreewiseAddEnd.of X - DegreewiseAddEnd.of Y := rfl
theorem aEnd_of_add (X Y : End E) : DegreewiseAddEnd.of (X + Y) = DegreewiseAddEnd.of X + DegreewiseAddEnd.of Y := rfl
theorem aEnd_of_one : DegreewiseAddEnd.of (1 : End E) = 1 := rfl
theorem aEnd_of_smul (c : A) (X : End E) : DegreewiseAddEnd.of (c • X) = DegreewiseAddEnd.of (c • (1 : End E)) * DegreewiseAddEnd.of X := rfl

theorem apply_app_comm_of_commute {ρ : DegreewiseAddEnd E} {K : End E} (h : Commute ρ (DegreewiseAddEnd.of K)) (i : ℤ) (v : E.X i) :
    ρ i (app K i v) = app K i (ρ i v) :=
  DFunLike.congr_fun (congrFun h.eq i) v

theorem aEnd_apply_mem_boundaries_of_commute {ϖ : A} {ρ : DegreewiseAddEnd E} (ch : ρ.IsChainEndomorphism) (hϖ : Commute ρ (DegreewiseAddEnd.of (ϖ • 1))) {i : ℤ} {v : E.X i}
    (hv : v ∈ boundary₂ E (.span {ϖ}) i) : ρ i v ∈ boundary₂ E (.span {ϖ}) i := by
  obtain ⟨_, ⟨a, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]
  refine add_mem ?_ ?_
  · show ρ i (dif E (i - 1) i a) ∈ _
    rw [ch]
    exact differential_mem_boundaries (by omega) _
  · rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hb
    obtain ⟨w, -, rfl⟩ := hb
    have h2 : ρ i (ϖ • w) = ϖ • ρ i w := DFunLike.congr_fun (congrFun hϖ.eq i) w
    rw [h2]
    exact mem_boundaries_of_mem_ideal_smul (ideal_smul_mem (Ideal.mem_span_singleton_self ϖ) _)

variable {O : Type} [CommRing O] {π : A →+* O} {ϖ : A}

theorem smul_mem_boundaries_of_map_eq_zero (ker : RingHom.ker π = .span {ϖ}) {c : A} (hc : π c = 0) {i : ℤ} (v : E.X i) :
    c • v ∈ boundary₂ E (.span {ϖ}) i :=
  mem_boundaries_of_mem_ideal_smul (ideal_smul_mem (by rw [← ker]; exact RingHom.mem_ker.2 hc) v)

theorem mem_boundaries_of_isUnit_smul_mem (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) {c : A} (hc : IsUnit (π c))
    {i : ℤ} {v : E.X i} (hv : c • v ∈ boundary₂ E (.span {ϖ}) i) : v ∈ boundary₂ E (.span {ϖ}) i := by
  obtain ⟨d, hd⟩ := su (↑hc.unit⁻¹)
  have h1 : π (d * c) = 1 := by rw [map_mul, hd]; exact hc.val_inv_mul
  have h2 := smul_mem_boundaries_of_map_eq_zero (E := E) ker (c := d * c - 1) (by rw [map_sub, h1, map_one, sub_self]) v
  have h3 : (d * c) • v ∈ boundary₂ E (.span {ϖ}) i := by rw [mul_smul]; exact Submodule.smul_mem _ d hv
  have h4 : v = (d * c) • v - (d * c - 1) • v := by rw [sub_smul, one_smul]; abel
  rw [h4]; exact sub_mem h3 h2

end InjectivityAuxiliary

section InjectivityBand
variable {R : Type*} [CommRing R] {m : ℕ}

def vanishesBelowBand (n : ℕ) (U : Matrix (Fin m) (Fin m) R) : Prop := ∀ i l : Fin m, l.1 < i.1 + n → U i l = 0

theorem vanishesBelowBand.mul {n n' : ℕ} {U V : Matrix (Fin m) (Fin m) R} (hU : vanishesBelowBand n U) (hV : vanishesBelowBand n' V) : vanishesBelowBand (n + n') (U * V) := by
  intro i l hil
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : q.1 < i.1 + n
  · rw [hU i q hq, zero_mul]
  · rw [hV q l (by omega), mul_zero]

theorem vanishesBelowBand.sub {n : ℕ} {U V : Matrix (Fin m) (Fin m) R} (hU : vanishesBelowBand n U) (hV : vanishesBelowBand n V) : vanishesBelowBand n (U - V) := by
  intro i l hil; rw [Matrix.sub_apply, hU i l hil, hV i l hil, sub_zero]

theorem vanishesBelowBand.eq_zero {n : ℕ} (h : m ≤ n) {U : Matrix (Fin m) (Fin m) R} (hU : vanishesBelowBand n U) : U = 0 := by
  ext i l; exact hU i l (by have := l.2; omega)

theorem vanishesBelowBand.one : vanishesBelowBand 0 (1 : Matrix (Fin m) (Fin m) R) := by
  intro i l hil; rw [Matrix.one_apply_ne]; intro h; subst h; omega

theorem vanishesBelowBand.pow {U : Matrix (Fin m) (Fin m) R} (hU : vanishesBelowBand 0 U) : ∀ k : ℕ, vanishesBelowBand 0 (U ^ k) ∧ ∀ i, (U ^ k) i i = U i i ^ k
  | 0 => ⟨by simpa using vanishesBelowBand.one, fun i => by simp⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := vanishesBelowBand.pow hU k
    refine ⟨by rw [pow_succ]; simpa using h1.mul hU, fun i => ?_⟩
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, h2, pow_succ]
    · intro q _ hq
      have hq' : q.1 ≠ i.1 := fun e => hq (Fin.ext e)
      by_cases hlt : q.1 < i.1
      · rw [h1 i q (by omega), zero_mul]
      · rw [hU q i (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem vanishesBelowBand.unip {U : Matrix (Fin m) (Fin m) R} (hU : vanishesBelowBand 0 U) {k : ℕ} (hd : ∀ i, U i i ^ k = 1) : vanishesBelowBand 1 (U ^ k - 1) := by
  intro i l hil
  obtain ⟨h1, h2⟩ := vanishesBelowBand.pow hU k
  rw [Matrix.sub_apply]
  by_cases h : l.1 < i.1
  · rw [h1 i l (by omega), Matrix.one_apply_ne, sub_zero]; intro e; subst e; omega
  · have : l = i := Fin.ext (by omega)
    subst this
    rw [h2, hd, Matrix.one_apply_eq, sub_self]

end InjectivityBand

section InjectivityCompression
variable {R : Type*} [CommRing R] {h m : ℕ} {a' : Matrix (Fin h) (Fin m) R} {b' : Matrix (Fin m) (Fin h) R}

theorem compression_pow_mul (hba : b' * a' = 1) (U : Matrix (Fin m) (Fin m) R) : ∀ k : ℕ, (a' * U * b') ^ k * a' = a' * U ^ k
  | 0 => by simp
  | k + 1 => by
    calc (a' * U * b') ^ (k + 1) * a' = (a' * U * b') ^ k * (a' * U * (b' * a')) := by
          rw [pow_succ]; simp only [Matrix.mul_assoc]
      _ = (a' * U * b') ^ k * a' * U := by simp only [hba, Matrix.mul_one, Matrix.mul_assoc]
      _ = a' * U ^ k * U := by rw [compression_pow_mul hba U k]
      _ = a' * U ^ (k + 1) := by rw [pow_succ, Matrix.mul_assoc]

theorem compression_mul_pow_eq (hba : b' * a' = 1) (U : Matrix (Fin m) (Fin m) R) (M : Matrix (Fin h) (Fin h) R) (k : ℕ) :
    b' * (M * (a' * U * b') ^ k) * a' = b' * M * a' * U ^ k := by
  calc b' * (M * (a' * U * b') ^ k) * a' = b' * (M * ((a' * U * b') ^ k * a')) := by simp only [Matrix.mul_assoc]
    _ = b' * (M * (a' * U ^ k)) := by rw [compression_pow_mul hba U k]
    _ = b' * M * a' * U ^ k := by simp only [Matrix.mul_assoc]

end InjectivityCompression

section InjectivityGoodPairs
variable {p : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

def rGood (t : Table p ι₀ ι k O) (π : A →+* O) {E : Cx A} (opE : ι → End E) (σ τ : DegreewiseAddEnd E)
    (M : Matrix (Fin t.h) (Fin t.h) O) (X : End E) : Prop :=
  IsPolynomiallyRealised π t.v opE M X ∧ Commute σ (DegreewiseAddEnd.of X) ∧ Commute τ (DegreewiseAddEnd.of X)

def rKill (t : Table p ι₀ ι k O) (π : A →+* O) {E : Cx A} (opE : ι → End E) (σ τ : DegreewiseAddEnd E) {m : ℕ}
    (a' : Matrix (Fin t.h) (Fin m) O) (b' : Matrix (Fin m) (Fin t.h) O) (ϖ : A) (ê : End E) (n : ℕ) (i : ℤ) (y : E.X i) : Prop :=
  ∀ M X, rGood t π opE σ τ M X → vanishesBelowBand n (b' * M * a') → app (ê * X) i y ∈ boundary₂ E (.span {ϖ}) i

variable {t : Table p ι₀ ι k O} {π : A →+* O} {E : Cx A} {opE : ι → End E} {σ τ : DegreewiseAddEnd E}
  {M N : Matrix (Fin t.h) (Fin t.h) O} {X Y : End E}

theorem rGood.mul (h1 : rGood t π opE σ τ M X) (h2 : rGood t π opE σ τ N Y) : rGood t π opE σ τ (M * N) (X * Y) :=
  ⟨h1.1.mul h2.1, by rw [aEnd_of_mul]; exact h1.2.1.mul_right h2.2.1, by rw [aEnd_of_mul]; exact h1.2.2.mul_right h2.2.2⟩

theorem rGood.sub (h1 : rGood t π opE σ τ M X) (h2 : rGood t π opE σ τ N Y) : rGood t π opE σ τ (M - N) (X - Y) := by
  refine ⟨?_, by rw [aEnd_of_sub]; exact h1.2.1.sub_right h2.2.1, by rw [aEnd_of_sub]; exact h1.2.2.sub_right h2.2.2⟩
  have := h1.1.add (h2.1.smul (-1))
  simpa [map_neg, map_one, neg_smul, one_smul, ← sub_eq_add_neg] using this

theorem rGood.one : rGood t π opE σ τ 1 1 :=
  ⟨IsPolynomiallyRealised.one, by rw [aEnd_of_one]; exact Commute.one_right _, by rw [aEnd_of_one]; exact Commute.one_right _⟩

theorem rGood.pow (h : rGood t π opE σ τ M X) : ∀ n : ℕ, rGood t π opE σ τ (M ^ n) (X ^ n)
  | 0 => by simpa using rGood.one
  | n + 1 => by rw [pow_succ, pow_succ]; exact (h.pow n).mul h

theorem rGood.rGood_smul_algebraMap {f : k → A} (sec : ∀ c, π (f c) = algebraMap k O c) (c : k)
    (hf : Commute σ (DegreewiseAddEnd.of (f c • (1 : End E))) ∧ Commute τ (DegreewiseAddEnd.of (f c • (1 : End E)))) (h : rGood t π opE σ τ M X) :
    rGood t π opE σ τ (algebraMap k O c • M) (f c • X) := by
  refine ⟨?_, by rw [aEnd_of_smul]; exact hf.1.mul_right h.2.1, by rw [aEnd_of_smul]; exact hf.2.mul_right h.2.2⟩
  have := h.1.smul (f c)
  rwa [sec] at this

theorem rGood.gen (ν : ι₀) (hc : Commute σ (DegreewiseAddEnd.of (opE (t.lift ν))) ∧ Commute τ (DegreewiseAddEnd.of (opE (t.lift ν)))) :
    rGood t π opE σ τ (t.v (t.lift ν)) (opE (t.lift ν)) := ⟨IsPolynomiallyRealised.gen _, hc.1, hc.2⟩

theorem rGood.word (hc : ∀ ν, Commute σ (DegreewiseAddEnd.of (opE (t.lift ν))) ∧ Commute τ (DegreewiseAddEnd.of (opE (t.lift ν)))) :
    ∀ w : List ι₀, rGood t π opE σ τ ((w.map (t.v ∘ t.lift)).prod) ((w.map (opE ∘ t.lift)).prod)
  | [] => by simpa using rGood.one
  | ν :: w => by
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact (rGood.gen ν (hc ν)).mul (rGood.word hc w)

theorem commute_aEnd_of_evp {ι' k' : Type} [Field k'] {f : k' → A} {g : ι' → End E} {ρ : DegreewiseAddEnd E}
    (hg : ∀ ν, Commute ρ (DegreewiseAddEnd.of (g ν))) (hf : ∀ c, Commute ρ (DegreewiseAddEnd.of (f c • (1 : End E)))) (P : List ι' →₀ k') :
    Commute ρ (DegreewiseAddEnd.of (evalWords f g P)) := by
  have hw : ∀ w : List ι', ∀ i v, ρ i (app (w.map g).prod i v) = app (w.map g).prod i (ρ i v) := by
    intro w i v
    induction w with
    | nil => rfl
    | cons ν w ih =>
      have h1 : ρ i (app (g ν) i (app (w.map g).prod i v)) = app (g ν) i (ρ i (app (w.map g).prod i v)) :=
        DFunLike.congr_fun (congrFun (hg ν).eq i) (app (w.map g).prod i v)
      rw [List.map_cons, List.prod_cons, app_mul, app_mul, h1, ih]
  have hc : ∀ c i v, ρ i (f c • v) = f c • ρ i v := fun c i v => DFunLike.congr_fun (congrFun (hf c).eq i) v
  funext i
  refine AddMonoidHom.ext fun v => ?_
  change ρ i (app (evalWords f g P) i v) = app (evalWords f g P) i (ρ i v)
  simp only [evalWords, Finsupp.sum, app_sum, map_sum, app_smul, hc, hw]

theorem rGood.e {f : k → A} (sec : ∀ c, π (f c) = algebraMap k O c)
    (hc : ∀ ν, Commute σ (DegreewiseAddEnd.of (opE (t.lift ν))) ∧ Commute τ (DegreewiseAddEnd.of (opE (t.lift ν))))
    (hf : ∀ c, Commute σ (DegreewiseAddEnd.of (f c • (1 : End E))) ∧ Commute τ (DegreewiseAddEnd.of (f c • (1 : End E)))) :
    rGood t π opE σ τ (evalWords id (t.v ∘ t.lift) t.e) (evalWords f (opE ∘ t.lift) t.e) :=
  ⟨IsPolynomiallyRealised.evalWordPoly_realised sec t.lift t.e, commute_aEnd_of_evp (fun ν => (hc ν).1) (fun c => (hf c).1) t.e,
    commute_aEnd_of_evp (fun ν => (hc ν).2) (fun c => (hf c).2) t.e⟩

end InjectivityGoodPairs
section InjectivityDescent
variable {p : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]
  {t : Table p ι₀ ι k O} {π : A →+* O} {E : Cx A} {opE : ι → End E} {σ τ : DegreewiseAddEnd E} {ϖ : A} {f : k → A}
  {m : ℕ} {a' : Matrix (Fin t.h) (Fin m) O} {b' : Matrix (Fin m) (Fin t.h) O} {ê : End E}

theorem nat_downward_induction {P : ℕ → Prop} (m : ℕ) (top : ∀ n, m ≤ n → P n) (step : ∀ n, P (n + 1) → P n) (n : ℕ) : P n := by
  have key : ∀ d n, m ≤ n + d → P n := by
    intro d
    induction d with
    | zero => intro n h; exact top n (by simpa using h)
    | succ d ih => intro n h; exact step n (ih (n + 1) (by omega))
  exact key m n (by omega)

theorem compression_vanishes_of_top_le_band (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id opE P : End E)))
    (hGe : rGood t π opE σ τ (a' * b') ê) {i : ℤ} {y : E.X i} (hy : y ∈ cyc E (.span {ϖ}) i)
    (hey : app ê i y - y ∈ boundary₂ E (.span {ϖ}) i) {n : ℕ} (hn : m ≤ n) : rKill t π opE σ τ a' b' ϖ ê n i y := by
  intro M X hG hB
  have h0 : b' * M * a' = 0 := vanishesBelowBand.eq_zero hn hB
  have hR : IsPolynomiallyRealised π t.v opE 0 (ê * X * ê) := by
    have := ((hGe.mul hG).mul hGe).1
    have e : a' * b' * M * (a' * b') = 0 := by
      calc a' * b' * M * (a' * b') = a' * (b' * M * a') * b' := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    rwa [e] at this
  have h1 := faith_zero t faith hR hy
  have h2 : app (ê * X) i y - app (ê * X * ê) i y ∈ boundary₂ E (.span {ϖ}) i := by
    rw [app_mul (ê * X) ê, ← map_sub]
    exact app_mem_boundaries _ (by have := neg_mem hey; rwa [neg_sub] at this)
  have := add_mem h2 h1
  rwa [sub_add_cancel] at this

theorem wordSpan_acts_eq_value_mul_pow_mod_band (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ})
    (sec : ∀ c, π (f c) = algebraMap k O c)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id opE P : End E)))
    (hc : ∀ ν, Commute σ (DegreewiseAddEnd.of (opE (t.lift ν))) ∧ Commute τ (DegreewiseAddEnd.of (opE (t.lift ν))))
    (hf : ∀ c, Commute σ (DegreewiseAddEnd.of (f c • (1 : End E))) ∧ Commute τ (DegreewiseAddEnd.of (f c • (1 : End E))))
    {ζ : Fin m → k} (hGe : rGood t π opE σ τ (a' * b') ê) (hba : b' * a' = 1)
    (hcw : ∀ w : List ι₀, (∀ ν ∈ w, ν ∈ t.𝒯) → ∀ i, ∀ j ≤ i,
      (b' * (w.map (t.v ∘ t.lift)).prod * a') i j = if j = i then algebraMap k O (ζ i ^ w.length) * (w.map (t.θ ∘ t.lift)).prod else 0)
    {Lc : Matrix (Fin m) (Fin m) O} {Λ : End E} (hΛ : rGood t π opE σ τ (a' * Lc * b') Λ) (hL0 : vanishesBelowBand 0 Lc)
    (hLd : ∀ i, Lc i i = algebraMap k O (ζ i))
    {i : ℤ} {y : E.X i} (hy : y ∈ cyc E (.span {ϖ}) i) {n : ℕ} (hK : rKill t π opE σ τ a' b' ϖ ê (n + 1) i y)
    {d : ℕ} {x : Matrix (Fin t.h) (Fin t.h) O × O} (hx : x ∈ WordSpanOfDegree (t.v ∘ t.lift) (t.θ ∘ t.lift) ζ t.𝒯 d) :
    (∃ Xp, IsPolynomiallyRealised π t.v opE x.1 Xp) ∧ ∀ (c : A) (Xp : End E), π c = x.2 → IsPolynomiallyRealised π t.v opE x.1 Xp →
      ∀ M X, rGood t π opE σ τ M X → vanishesBelowBand n (b' * M * a') →
        app (ê * X * ê * Xp) i y - c • app (ê * X * Λ ^ d) i y ∈ boundary₂ E (.span {ϖ}) i := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, hl, rfl⟩ := hx
    have hW := rGood.word (π := π) (σ := σ) (τ := τ) hc w
    refine ⟨⟨_, hW.1⟩, fun c Xp hcx hXp M X hG hB => ?_⟩
    simp only at hcx hXp
    have hθw : (w.map (t.θ ∘ t.lift)).prod = algebraMap k O (w.map t.θ₀).prod := by
      rw [map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun ν _ => (t.const ν).2)
    have h1 : app (ê * X * ê * Xp) i y - app (ê * X * ê * (w.map (opE ∘ t.lift)).prod) i y ∈ boundary₂ E (.span {ϖ}) i := by
      rw [app_mul, app_mul (_ * _ * _), ← map_sub]
      exact app_mem_boundaries _ (faith_rel t faith hXp hW.1 hy)
    have hG2 := ((hG.mul hGe).mul hW).sub ((hG.mul (hΛ.pow d)).rGood_smul_algebraMap sec (w.map t.θ₀).prod (hf _))
    have hcmp : b' * (M * (a' * b') * (w.map (t.v ∘ t.lift)).prod
        - algebraMap k O (w.map t.θ₀).prod • (M * (a' * Lc * b') ^ d)) * a'
        = (b' * M * a') * (b' * (w.map (t.v ∘ t.lift)).prod * a' - algebraMap k O (w.map t.θ₀).prod • Lc ^ d) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, compression_mul_pow_eq hba, Matrix.mul_sub,
        Matrix.mul_smul]
      congr 1
      simp only [Matrix.mul_assoc]
    have hB1 : vanishesBelowBand 1 (b' * (w.map (t.v ∘ t.lift)).prod * a' - algebraMap k O (w.map t.θ₀).prod • Lc ^ d) := by
      intro i' l hil
      have hli : l ≤ i' := by rw [Fin.le_iff_val_le_val]; omega
      obtain ⟨p1, p2⟩ := vanishesBelowBand.pow hL0 d
      rw [Matrix.sub_apply, Matrix.smul_apply, hcw w hw i' l hli]
      rcases eq_or_ne l i' with rfl | hne
      · rw [if_pos rfl, p2, hLd, hθw, hl, smul_eq_mul, map_pow]; ring
      · rw [if_neg hne, p1 i' l (by have : l.1 ≠ i'.1 := fun e => hne (Fin.ext e); omega), smul_zero, sub_zero]
    have h2 := hK _ _ hG2 (by rw [hcmp]; exact hB.mul hB1)
    have h3 : (f (w.map t.θ₀).prod - c) • app (ê * X * Λ ^ d) i y ∈ boundary₂ E (.span {ϖ}) i :=
      smul_mem_boundaries_of_map_eq_zero ker (by rw [map_sub, sec, hcx, hθw, sub_self]) _
    have h4 := add_mem (add_mem h1 h2) h3
    convert h4 using 1
    simp only [mul_sub, mul_smul_comm, app_sub, app_smul, mul_assoc, sub_smul]
    abel
  | zero =>
    refine ⟨⟨0, IsPolynomiallyRealised.zero⟩, fun c Xp hcx hXp M X hG hB => ?_⟩
    have h1 : app (ê * X * ê * Xp) i y ∈ boundary₂ E (.span {ϖ}) i := by
      rw [app_mul]; exact app_mem_boundaries _ (faith_zero t faith (by simpa using hXp) hy)
    exact sub_mem h1 (smul_mem_boundaries_of_map_eq_zero ker (by simpa using hcx) _)
  | add x x' _ _ hx hx' =>
    obtain ⟨X1, hX1⟩ := hx.1
    obtain ⟨X2, hX2⟩ := hx'.1
    refine ⟨⟨X1 + X2, hX1.add hX2⟩, fun c Xp hcx hXp M X hG hB => ?_⟩
    obtain ⟨c1, hc1⟩ := su x.2
    have hc2 : π (c - c1) = x'.2 := by rw [map_sub, hcx, hc1, Prod.snd_add, add_sub_cancel_left]
    have a1 := hx.2 c1 X1 hc1 hX1 M X hG hB
    have a2 := hx'.2 (c - c1) X2 hc2 hX2 M X hG hB
    have a3 : app (ê * X * ê * Xp) i y - app (ê * X * ê * (X1 + X2)) i y ∈ boundary₂ E (.span {ϖ}) i := by
      rw [app_mul, app_mul (_ * _ * _), ← map_sub]
      exact app_mem_boundaries _ (faith_rel t faith hXp (hX1.add hX2) hy)
    convert add_mem a3 (add_mem a1 a2) using 1
    rw [mul_add, app_add, sub_smul]; abel
  | smul c0 x _ hx =>
    obtain ⟨c0', hc0'⟩ := su c0
    obtain ⟨X0, hX0⟩ := hx.1
    have hR : IsPolynomiallyRealised π t.v opE (c0 • x).1 (c0' • X0) := by
      have := hX0.smul c0'
      rw [hc0'] at this
      exact this
    refine ⟨⟨_, hR⟩, fun c Xp hcx hXp M X hG hB => ?_⟩
    obtain ⟨c1, hc1⟩ := su x.2
    have a1 := Submodule.smul_mem _ c0' (hx.2 c1 X0 hc1 hX0 M X hG hB)
    have a2 : (c0' * c1 - c) • app (ê * X * Λ ^ d) i y ∈ boundary₂ E (.span {ϖ}) i :=
      smul_mem_boundaries_of_map_eq_zero ker (by rw [map_sub, map_mul, hcx, hc0', hc1, Prod.smul_snd, smul_eq_mul, sub_self]) _
    have a3 : app (ê * X * ê * Xp) i y - app (ê * X * ê * (c0' • X0)) i y ∈ boundary₂ E (.span {ϖ}) i := by
      rw [app_mul, app_mul (_ * _ * _), ← map_sub]
      exact app_mem_boundaries _ (faith_rel t faith hXp hR hy)
    convert add_mem a3 (add_mem a1 a2) using 1
    rw [mul_smul_comm, app_smul, smul_sub, sub_smul, mul_smul]; abel

theorem band_vanishing_of_mul_pow_mem_boundaries (hba : b' * a' = 1) {Lc : Matrix (Fin m) (Fin m) O} {Λ : End E}
    (hΛ : rGood t π opE σ τ (a' * Lc * b') Λ) (hL0 : vanishesBelowBand 0 Lc) {N : ℕ} (hLp : ∀ i, Lc i i ^ N = 1)
    {i : ℤ} {y : E.X i} {n : ℕ} (hK : rKill t π opE σ τ a' b' ϖ ê (n + 1) i y) {q : ℕ} (hq : q ≤ N)
    (H : ∀ M X, rGood t π opE σ τ M X → vanishesBelowBand n (b' * M * a') → app (ê * X * Λ ^ q) i y ∈ boundary₂ E (.span {ϖ}) i) :
    rKill t π opE σ τ a' b' ϖ ê n i y := by
  intro M X hG hB
  have k1 := H (M * (a' * Lc * b') ^ (N - q)) (X * Λ ^ (N - q)) (hG.mul (hΛ.pow _))
    (by rw [compression_mul_pow_eq hba]; simpa using hB.mul (vanishesBelowBand.pow hL0 (N - q)).1)
  have e1 : ê * (X * Λ ^ (N - q)) * Λ ^ q = ê * X * Λ ^ N := by
    simp only [mul_assoc, ← pow_add, Nat.sub_add_cancel hq]
  rw [e1] at k1
  have k2 := hK (M * (a' * Lc * b') ^ N - M) (X * Λ ^ N - X) ((hG.mul (hΛ.pow N)).sub hG) (by
    have e2 : b' * (M * (a' * Lc * b') ^ N - M) * a' = (b' * M * a') * (Lc ^ N - 1) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, compression_mul_pow_eq hba, Matrix.mul_sub, Matrix.mul_one]
    rw [e2]; exact hB.mul (vanishesBelowBand.unip hL0 hLp))
  have e3 : app (ê * X) i y = app (ê * X * Λ ^ N) i y - app (ê * (X * Λ ^ N - X)) i y := by
    simp only [mul_sub, app_sub, mul_assoc]; abel
  rw [e3]; exact sub_mem k1 k2

end InjectivityDescent
section InjectivitySteps
variable {p : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]
  {t : Table p ι₀ ι k O} {π : A →+* O} {E : Cx A} {opE : ι → End E} {σ τ : DegreewiseAddEnd E} {ϖ : A} {f : k → A}
  {m : ℕ} {a' : Matrix (Fin t.h) (Fin m) O} {b' : Matrix (Fin m) (Fin t.h) O} {ê : End E}

theorem bandDescent_step_single (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ})
    (sec : ∀ c, π (f c) = algebraMap k O c)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id opE P : End E)))
    (hc : ∀ ν, Commute σ (DegreewiseAddEnd.of (opE (t.lift ν))) ∧ Commute τ (DegreewiseAddEnd.of (opE (t.lift ν))))
    (hf : ∀ c, Commute σ (DegreewiseAddEnd.of (f c • (1 : End E))) ∧ Commute τ (DegreewiseAddEnd.of (f c • (1 : End E))))
    {ζ : Fin m → k} (hGe : rGood t π opE σ τ (a' * b') ê) (hba : b' * a' = 1)
    (hcw : ∀ w : List ι₀, (∀ ν ∈ w, ν ∈ t.𝒯) → ∀ i, ∀ j ≤ i,
      (b' * (w.map (t.v ∘ t.lift)).prod * a') i j = if j = i then algebraMap k O (ζ i ^ w.length) * (w.map (t.θ ∘ t.lift)).prod else 0)
    {Lc : Matrix (Fin m) (Fin m) O} {Λ : End E} (hΛ : rGood t π opE σ τ (a' * Lc * b') Λ) (hL0 : vanishesBelowBand 0 Lc)
    (hLd : ∀ i, Lc i i = algebraMap k O (ζ i)) {N : ℕ} (hLp : ∀ i, Lc i i ^ N = 1) (hN : 1 ≤ N)
    {Zop : End E} (hZre : IsPolynomiallyRealised π t.v opE (t.v t.Z) Zop)
    (hZt : (t.v t.Z, t.θ t.Z) ∈ WordSpanOfDegree (t.v ∘ t.lift) (t.θ ∘ t.lift) ζ t.𝒯 1) {s : A} (hs : π s = t.θ t.Z)
    (σch : σ.IsChainEndomorphism) (σϖ : Commute σ (DegreewiseAddEnd.of (ϖ • 1)))
    {i : ℤ} {y : E.X i} (hy : y ∈ cyc E (.span {ϖ}) i) (hZ : app Zop i y ∈ boundary₂ E (.span {ϖ}) i)
    (hres : ((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd E)) i y ∈ boundary₂ E (.span {ϖ}) i)
    {n : ℕ} (hK : rKill t π opE σ τ a' b' ϖ ê (n + 1) i y) : rKill t π opE σ τ a' b' ϖ ê n i y := by
  refine band_vanishing_of_mul_pow_mem_boundaries hba hΛ hL0 hLp hK hN fun M X hG hB => ?_
  have hd := (wordSpan_acts_eq_value_mul_pow_mod_band su ker sec faith hc hf hGe hba hcw hΛ hL0 hLd hy hK hZt).2 s Zop hs hZre M X hG hB
  have hsu : s • app (ê * X * Λ ^ 1) i y ∈ boundary₂ E (.span {ϖ}) i := by
    have h1 : app (ê * X * ê * Zop) i y ∈ boundary₂ E (.span {ϖ}) i := by rw [app_mul]; exact app_mem_boundaries _ hZ
    have := sub_mem h1 hd
    rwa [sub_sub_cancel] at this
  have hGK := (hGe.mul hG).mul (hΛ.pow 1)
  have h2 : app (ê * X * Λ ^ 1) i y - σ i (s • app (ê * X * Λ ^ 1) i y) ∈ boundary₂ E (.span {ϖ}) i := by
    have := app_mem_boundaries (ê * X * Λ ^ 1) hres
    have e : app (ê * X * Λ ^ 1) i (((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd E)) i y)
        = app (ê * X * Λ ^ 1) i y - σ i (s • app (ê * X * Λ ^ 1) i y) := by
      show app (ê * X * Λ ^ 1) i (y - σ i (s • y)) = _
      rw [map_sub, ← apply_app_comm_of_commute hGK.2.1, map_smul]
    rwa [e] at this
  have h3 := aEnd_apply_mem_boundaries_of_commute σch σϖ hsu
  have := add_mem h2 h3
  rwa [sub_add_cancel] at this

theorem bandDescent_step_pair (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ})
    (sec : ∀ c, π (f c) = algebraMap k O c)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id opE P : End E)))
    (hc : ∀ ν, Commute σ (DegreewiseAddEnd.of (opE (t.lift ν))) ∧ Commute τ (DegreewiseAddEnd.of (opE (t.lift ν))))
    (hf : ∀ c, Commute σ (DegreewiseAddEnd.of (f c • (1 : End E))) ∧ Commute τ (DegreewiseAddEnd.of (f c • (1 : End E))))
    {ζ : Fin m → k} (hGe : rGood t π opE σ τ (a' * b') ê) (hba : b' * a' = 1)
    (hcw : ∀ w : List ι₀, (∀ ν ∈ w, ν ∈ t.𝒯) → ∀ i, ∀ j ≤ i,
      (b' * (w.map (t.v ∘ t.lift)).prod * a') i j = if j = i then algebraMap k O (ζ i ^ w.length) * (w.map (t.θ ∘ t.lift)).prod else 0)
    {Lc : Matrix (Fin m) (Fin m) O} {Λ : End E} (hΛ : rGood t π opE σ τ (a' * Lc * b') Λ) (hL0 : vanishesBelowBand 0 Lc)
    (hLd : ∀ i, Lc i i = algebraMap k O (ζ i)) {N : ℕ} (hLp : ∀ i, Lc i i ^ N = 1) (hN : 2 ≤ N)
    {Zop ZaL ZsL : End E} (hZre : IsPolynomiallyRealised π t.v opE (t.v t.Z) Zop)
    (hZt : (t.v t.Z, t.θ t.Z) ∈ WordSpanOfDegree (t.v ∘ t.lift) (t.θ ∘ t.lift) ζ t.𝒯 1) {s : A} (hs : π s = t.θ t.Z)
    (hAre : IsPolynomiallyRealised π t.v opE (t.v t.Za * evalLetters id t.v t.ℓ) ZaL)
    (hAt : (t.v t.Za * evalLetters id t.v t.ℓ, t.θ t.Za * evalLetters id t.θ t.ℓ) ∈ WordSpanOfDegree (t.v ∘ t.lift) (t.θ ∘ t.lift) ζ t.𝒯 2)
    (hSre : IsPolynomiallyRealised π t.v opE (t.v t.Zσ * evalLetters id t.v t.ℓ) ZsL)
    (hSt : (t.v t.Zσ * evalLetters id t.v t.ℓ, t.θ t.Zσ * evalLetters id t.θ t.ℓ) ∈ WordSpanOfDegree (t.v ∘ t.lift) (t.θ ∘ t.lift) ζ t.𝒯 2)
    {α γ w : A} (hα : π α = t.θ t.Za * evalLetters id t.θ t.ℓ) (hαu : IsUnit (π α))
    (hw : π (γ * w) = t.θ t.Zσ * evalLetters id t.θ t.ℓ) (hwu : IsUnit (π w))
    (σch : σ.IsChainEndomorphism) (σϖ : Commute σ (DegreewiseAddEnd.of (ϖ • 1))) (τch : τ.IsChainEndomorphism) (τϖ : Commute τ (DegreewiseAddEnd.of (ϖ • 1)))
    (left : ∀ i v, τ i (γ • v) = v)
    {i : ℤ} {x x' : E.X i} (hx : x ∈ cyc E (.span {ϖ}) i) (hx' : x' ∈ cyc E (.span {ϖ}) i)
    (hZx' : app Zop i x' ∈ boundary₂ E (.span {ϖ}) i)
    (hex' : app ê i x' - x' ∈ boundary₂ E (.span {ϖ}) i)
    (h62 : app (ê * ZaL) i x' + app (ê * ZsL) i x ∈ boundary₂ E (.span {ϖ}) i)
    (hγ : ((DegreewiseAddEnd.of ê * (DegreewiseAddEnd.of (γ • 1) * τ) * (1 - σ * DegreewiseAddEnd.of (s • 1)) : DegreewiseAddEnd E)) i x' ∈ boundary₂ E (.span {ϖ}) i)
    {n : ℕ} (hK : rKill t π opE σ τ a' b' ϖ ê (n + 1) i x) (hK' : rKill t π opE σ τ a' b' ϖ ê (n + 1) i x') :
    rKill t π opE σ τ a' b' ϖ ê n i x ∧ rKill t π opE σ τ a' b' ϖ ê n i x' := by
  have H : ∀ M X, rGood t π opE σ τ M X → vanishesBelowBand n (b' * M * a') →
      app (ê * X * Λ ^ 2) i x ∈ boundary₂ E (.span {ϖ}) i ∧ app (ê * X * Λ ^ 2) i x' ∈ boundary₂ E (.span {ϖ}) i := by
    intro M X hG hB
    have hB1 : vanishesBelowBand n (b' * (M * (a' * Lc * b')) * a') := by
      have e := compression_mul_pow_eq hba Lc M 1
      rw [pow_one, pow_one] at e
      rw [e]; simpa using hB.mul hL0
    have d1 := (wordSpan_acts_eq_value_mul_pow_mod_band su ker sec faith hc hf hGe hba hcw hΛ hL0 hLd hx' hK' hZt).2 s Zop hs hZre _ _ (hG.mul hΛ) hB1
    have e1 : ê * (X * Λ) * Λ ^ 1 = ê * X * Λ ^ 2 := by rw [pow_one, sq]; simp only [mul_assoc]
    rw [e1] at d1
    have su' : s • app (ê * X * Λ ^ 2) i x' ∈ boundary₂ E (.span {ϖ}) i := by
      have h1 : app (ê * (X * Λ) * ê * Zop) i x' ∈ boundary₂ E (.span {ϖ}) i := by rw [app_mul]; exact app_mem_boundaries _ hZx'
      have := sub_mem h1 d1
      rwa [sub_sub_cancel] at this
    have dA := (wordSpan_acts_eq_value_mul_pow_mod_band su ker sec faith hc hf hGe hba hcw hΛ hL0 hLd hx' hK' hAt).2 α ZaL hα hAre M X hG hB
    have dS := (wordSpan_acts_eq_value_mul_pow_mod_band su ker sec faith hc hf hGe hba hcw hΛ hL0 hLd hx hK hSt).2 (γ * w) ZsL hw hSre M X hG hB
    have h62' : app (ê * X * ê * ZaL) i x' + app (ê * X * ê * ZsL) i x ∈ boundary₂ E (.span {ϖ}) i := by
      have := app_mem_boundaries (ê * X) h62
      rw [map_add, ← app_mul, ← app_mul] at this
      simpa only [mul_assoc] using this
    have r2 : α • app (ê * X * Λ ^ 2) i x' + (γ * w) • app (ê * X * Λ ^ 2) i x ∈ boundary₂ E (.span {ϖ}) i := by
      have := sub_mem h62' (add_mem dA dS)
      convert this using 1
      abel
    have hGK := ((hGe.mul hG).mul (hΛ.pow 2)).mul hGe
    have hu'' : app (ê * X * Λ ^ 2 * ê) i x' - app (ê * X * Λ ^ 2) i x' ∈ boundary₂ E (.span {ϖ}) i := by
      rw [app_mul, ← map_sub]; exact app_mem_boundaries _ hex'
    have su'' : s • app (ê * X * Λ ^ 2 * ê) i x' ∈ boundary₂ E (.span {ϖ}) i := by
      have := add_mem su' (Submodule.smul_mem _ s hu'')
      rwa [← smul_add, add_sub_cancel] at this
    have g1 : γ • τ i (app (ê * X * Λ ^ 2 * ê) i x' - σ i (s • app (ê * X * Λ ^ 2 * ê) i x')) ∈ boundary₂ E (.span {ϖ}) i := by
      have := app_mem_boundaries (ê * X * Λ ^ 2) hγ
      have e : app (ê * X * Λ ^ 2) i (((DegreewiseAddEnd.of ê * (DegreewiseAddEnd.of (γ • 1) * τ) * (1 - σ * DegreewiseAddEnd.of (s • 1)) : DegreewiseAddEnd E)) i x')
          = γ • τ i (app (ê * X * Λ ^ 2 * ê) i x' - σ i (s • app (ê * X * Λ ^ 2 * ê) i x')) := by
        show app (ê * X * Λ ^ 2) i (app ê i (γ • τ i (x' - σ i (s • x')))) = _
        rw [← app_mul, map_smul, ← apply_app_comm_of_commute hGK.2.2, map_sub, ← apply_app_comm_of_commute hGK.2.1, map_smul]
      rwa [e] at this
    have g2 : γ • τ i (app (ê * X * Λ ^ 2 * ê) i x') ∈ boundary₂ E (.span {ϖ}) i := by
      have h1 : γ • τ i (σ i (s • app (ê * X * Λ ^ 2 * ê) i x')) ∈ boundary₂ E (.span {ϖ}) i :=
        Submodule.smul_mem _ γ (aEnd_apply_mem_boundaries_of_commute τch τϖ (aEnd_apply_mem_boundaries_of_commute σch σϖ su''))
      have := add_mem g1 h1
      rwa [map_sub, smul_sub, sub_add_cancel] at this
    have g3 : γ • τ i (app (ê * X * Λ ^ 2) i x') ∈ boundary₂ E (.span {ϖ}) i := by
      have h1 : γ • (τ i (app (ê * X * Λ ^ 2 * ê) i x') - τ i (app (ê * X * Λ ^ 2) i x')) ∈ boundary₂ E (.span {ϖ}) i :=
        Submodule.smul_mem _ γ (by rw [← map_sub]; exact aEnd_apply_mem_boundaries_of_commute τch τϖ hu'')
      have := sub_mem g2 h1
      rwa [smul_sub, sub_sub_cancel] at this
    obtain ⟨α', hα'⟩ := su (↑hαu.unit⁻¹)
    have hαα : π (α' * α) = 1 := by rw [map_mul, hα']; exact hαu.val_inv_mul
    have r3 : app (ê * X * Λ ^ 2) i x' + γ • ((α' * w) • app (ê * X * Λ ^ 2) i x) ∈ boundary₂ E (.span {ϖ}) i := by
      have h1 := Submodule.smul_mem _ α' r2
      have h2 : (α' * α - 1) • app (ê * X * Λ ^ 2) i x' ∈ boundary₂ E (.span {ϖ}) i :=
        smul_mem_boundaries_of_map_eq_zero ker (by rw [map_sub, hαα, map_one, sub_self]) _
      have := sub_mem h1 h2
      convert this using 1
      simp only [smul_add, smul_smul, sub_smul, one_smul]
      rw [show α' * (γ * w) = γ * (α' * w) by ring]
      abel
    have r4 : (α' * w) • app (ê * X * Λ ^ 2) i x ∈ boundary₂ E (.span {ϖ}) i := by
      have h1 := aEnd_apply_mem_boundaries_of_commute τch τϖ r3
      rw [map_add, left] at h1
      have h2 := Submodule.smul_mem _ γ h1
      rw [smul_add] at h2
      have h3 : γ • ((α' * w) • app (ê * X * Λ ^ 2) i x) ∈ boundary₂ E (.span {ϖ}) i := by
        have := sub_mem h2 g3
        rwa [add_sub_cancel_left] at this
      have := aEnd_apply_mem_boundaries_of_commute τch τϖ h3
      rwa [left] at this
    have hu : app (ê * X * Λ ^ 2) i x ∈ boundary₂ E (.span {ϖ}) i :=
      mem_boundaries_of_isUnit_smul_mem su ker (by rw [map_mul, hα']; exact (Units.isUnit _).mul hwu) r4
    refine ⟨hu, ?_⟩
    have := sub_mem r3 (Submodule.smul_mem _ γ r4)
    rwa [add_sub_cancel_right] at this
  exact ⟨band_vanishing_of_mul_pow_mem_boundaries hba hΛ hL0 hLp hK hN fun M X hG hB => (H M X hG hB).1,
    band_vanishing_of_mul_pow_mem_boundaries hba hΛ hL0 hLp hK' hN fun M X hG hB => (H M X hG hB).2⟩

end InjectivitySteps

end ArtinAllFieldsProofs.PolynomialRealisedMatrices
