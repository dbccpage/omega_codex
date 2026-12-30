import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.ResidueInjectivity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolynomialRealisedMatrices
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂

section RsMat
variable {R : Type*} [CommRing R] {m : ℕ}

def VanishesBelowSuperdiagonal (n : ℕ) (X : Matrix (Fin m) (Fin m) R) : Prop := ∀ i j : Fin m, (j : ℕ) < (i : ℕ) + n → X i j = 0

def IsUpperTriangularWithDiagonal (X : Matrix (Fin m) (Fin m) R) (d : Fin m → R) : Prop :=
  ∀ i j : Fin m, j ≤ i → X i j = if j = i then d i else 0

theorem vanishesBelowSuperdiagonal_mul {n n' : ℕ} {X Y : Matrix (Fin m) (Fin m) R} (hX : VanishesBelowSuperdiagonal n X) (hY : VanishesBelowSuperdiagonal n' Y) :
    VanishesBelowSuperdiagonal (n + n') (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℕ) < (i : ℕ) + n
  · rw [hX i k hk, zero_mul]
  · rw [hY k j (by omega), mul_zero]

theorem vanishesBelowSuperdiagonal_top {X : Matrix (Fin m) (Fin m) R} (hX : VanishesBelowSuperdiagonal m X) : X = 0 := by
  ext i j
  exact hX i j (by have := j.isLt; omega)

theorem vanishesBelowSuperdiagonal_one : VanishesBelowSuperdiagonal 0 (1 : Matrix (Fin m) (Fin m) R) := by
  intro i j hij
  exact Matrix.one_apply_ne (fun h => by rw [h] at hij; omega)

theorem isUpperTriangularWithDiagonal_congr {X : Matrix (Fin m) (Fin m) R} {d d' : Fin m → R} (h : IsUpperTriangularWithDiagonal X d) (hd : ∀ i, d i = d' i) : IsUpperTriangularWithDiagonal X d' := by
  intro i j hij
  rw [h i j hij, hd i]

theorem isUpperTriangularWithDiagonal_sh {X : Matrix (Fin m) (Fin m) R} {d : Fin m → R} (h : IsUpperTriangularWithDiagonal X d) : VanishesBelowSuperdiagonal 0 X := by
  intro i j hij
  rw [h i j (Fin.le_def.2 (by omega)), if_neg (fun e => by rw [e] at hij; omega)]

theorem isUpperTriangularWithDiagonal_sh1 {X : Matrix (Fin m) (Fin m) R} {d : Fin m → R} (h : IsUpperTriangularWithDiagonal X d) (hd : ∀ i, d i = 0) : VanishesBelowSuperdiagonal 1 X := by
  intro i j hij
  rw [h i j (Fin.le_def.2 (by omega))]
  split_ifs
  · exact hd i
  · rfl

theorem isUpperTriangularWithDiagonal_one : IsUpperTriangularWithDiagonal (1 : Matrix (Fin m) (Fin m) R) 1 := by
  intro i j _
  by_cases h : j = i
  · subst h; simp
  · rw [Matrix.one_apply_ne (Ne.symm h), if_neg h]

theorem isUpperTriangularWithDiagonal_mul {X Y : Matrix (Fin m) (Fin m) R} {d d' : Fin m → R} (hX : IsUpperTriangularWithDiagonal X d) (hY : IsUpperTriangularWithDiagonal Y d') :
    IsUpperTriangularWithDiagonal (X * Y) (d * d') := by
  intro i j hij
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [h, Finset.sum_eq_single i]
    · rw [hX i i le_rfl, hY i i le_rfl, if_pos rfl, if_pos rfl, Pi.mul_apply]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [hX i k hk.le, if_neg (ne_of_lt hk), zero_mul]
      · rw [hY k i hk.le, if_neg (ne_of_lt hk), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ i) h'
  · refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k < i
    · rw [hX i k hk.le, if_neg (ne_of_lt hk), zero_mul]
    · have hjk : j < k := lt_of_lt_of_le (lt_of_le_of_ne hij h) (not_lt.1 hk)
      rw [hY k j hjk.le, if_neg (ne_of_lt hjk), mul_zero]

theorem isUpperTriangularWithDiagonal_pow {X : Matrix (Fin m) (Fin m) R} {d : Fin m → R} (hX : IsUpperTriangularWithDiagonal X d) : ∀ n : ℕ, IsUpperTriangularWithDiagonal (X ^ n) (d ^ n)
  | 0 => by rw [pow_zero, pow_zero]; exact isUpperTriangularWithDiagonal_one
  | n + 1 => by rw [pow_succ, pow_succ]; exact isUpperTriangularWithDiagonal_mul (isUpperTriangularWithDiagonal_pow hX n) hX

theorem isUpperTriangularWithDiagonal_sub {X Y : Matrix (Fin m) (Fin m) R} {d d' : Fin m → R} (hX : IsUpperTriangularWithDiagonal X d) (hY : IsUpperTriangularWithDiagonal Y d') :
    IsUpperTriangularWithDiagonal (X - Y) (d - d') := by
  intro i j hij
  rw [Matrix.sub_apply, hX i j hij, hY i j hij]
  split_ifs <;> simp

theorem isUpperTriangularWithDiagonal_smul (c : R) {X : Matrix (Fin m) (Fin m) R} {d : Fin m → R} (hX : IsUpperTriangularWithDiagonal X d) :
    IsUpperTriangularWithDiagonal (c • X) (c • d) := by
  intro i j hij
  rw [Matrix.smul_apply, hX i j hij]
  split_ifs <;> simp

end RsMat

section RsCm
variable {A O ι 𝔄 : Type*} [CommRing A] [CommRing O] [Ring 𝔄] [Algebra A 𝔄] {h m : ℕ}
variable {π : A →+* O} {v : ι → Matrix (Fin h) (Fin h) O} {E : ι → 𝔄}
variable {a : Matrix (Fin h) (Fin m) O} {b : Matrix (Fin m) (Fin h) O} {X Y : Matrix (Fin m) (Fin m) O} {x y : 𝔄}

theorem isPolynomiallyRealised_compress_mul (ba : b * a = 1) (hx : IsPolynomiallyRealised π v E (a * X * b) x) (hy : IsPolynomiallyRealised π v E (a * Y * b) y) :
    IsPolynomiallyRealised π v E (a * (X * Y) * b) (x * y) := by
  have h1 := hx.mul hy
  have h2 : a * X * b * (a * Y * b) = a * (X * Y) * b := by
    calc a * X * b * (a * Y * b) = a * X * (b * a) * Y * b := by simp only [Matrix.mul_assoc]
      _ = a * (X * Y) * b := by rw [ba, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rwa [h2] at h1

theorem isPolynomiallyRealised_compress_smul (c : A) (hx : IsPolynomiallyRealised π v E (a * X * b) x) : IsPolynomiallyRealised π v E (a * (π c • X) * b) (c • x) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact hx.smul c

theorem isPolynomiallyRealised_compress_sub (hx : IsPolynomiallyRealised π v E (a * X * b) x) (hy : IsPolynomiallyRealised π v E (a * Y * b) y) :
    IsPolynomiallyRealised π v E (a * (X - Y) * b) (x - y) := by
  have h1 := hx.add (hy.smul (-1))
  rw [map_neg, map_one, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h1
  rw [Matrix.mul_sub, Matrix.sub_mul]
  exact h1

theorem isPolynomiallyRealised_compress_pow (ba : b * a = 1) (hx : IsPolynomiallyRealised π v E (a * X * b) x) : ∀ n : ℕ, IsPolynomiallyRealised π v E (a * X ^ (n + 1) * b) (x ^ (n + 1))
  | 0 => by simpa using hx
  | n + 1 => by
    have h1 := isPolynomiallyRealised_compress_mul ba (isPolynomiallyRealised_compress_pow ba hx n) hx
    rwa [← pow_succ, ← pow_succ] at h1

end RsCm

section RsSig
variable {A : Type} [CommRing A] {E : Cx A} {ϖ : A} {σ : DegreewiseAddEnd E}

theorem mem_span_singleton_smul_top_iff {M : Type} [AddCommGroup M] [Module A M] {x : M} :
    x ∈ (Ideal.span {ϖ} : Ideal A) • (⊤ : Submodule A M) ↔ ∃ y, ϖ • y = x := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

theorem sig_cyc (ch : σ.IsChainEndomorphism) (hϖ : ∀ i v, σ i (ϖ • v) = ϖ • σ i v) {i : ℤ} {v : E.X i}
    (hv : v ∈ cyc E (.span {ϖ}) i) : σ i v ∈ cyc E (.span {ϖ}) i := by
  have hv' : dif E i (i + 1) v ∈ (Ideal.span {ϖ} : Ideal A) • (⊤ : Submodule A (E.X (i + 1))) := hv
  show dif E i (i + 1) (σ i v) ∈ (Ideal.span {ϖ} : Ideal A) • (⊤ : Submodule A (E.X (i + 1)))
  obtain ⟨y, hy⟩ := mem_span_singleton_smul_top_iff.1 hv'
  rw [← ch i (i + 1) v, ← hy, hϖ]
  exact mem_span_singleton_smul_top_iff.2 ⟨_, rfl⟩

theorem apply_mem_boundaries_of_isCh_map_smul (ch : σ.IsChainEndomorphism) (hϖ : ∀ i v, σ i (ϖ • v) = ϖ • σ i v) {i : ℤ} {v : E.X i}
    (hv : v ∈ boundary₂ E (.span {ϖ}) i) : σ i v ∈ boundary₂ E (.span {ϖ}) i := by
  obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · obtain ⟨w, rfl⟩ := hx
    exact ⟨σ (i - 1) w, (ch (i - 1) i w).symm⟩
  · obtain ⟨y, rfl⟩ := mem_span_singleton_smul_top_iff.1 hz
    rw [hϖ]
    exact mem_span_singleton_smul_top_iff.2 ⟨_, rfl⟩

def RsC (σ : DegreewiseAddEnd E) (S : End E) : Prop := ∀ i v, σ i (app S i v) = app S i (σ i v)

theorem commutesDegreewise_mul {S T : End E} (hS : RsC σ S) (hT : RsC σ T) : RsC σ (S * T) := by
  intro i v; rw [app_mul, app_mul, hS, hT]

theorem commutesDegreewise_sub {S T : End E} (hS : RsC σ S) (hT : RsC σ T) : RsC σ (S - T) := by
  intro i v; rw [app_sub, app_sub, map_sub, hS, hT]

theorem commutesDegreewise_smul {c : A} (hc : ∀ i v, σ i (c • v) = c • σ i v) {S : End E} (hS : RsC σ S) : RsC σ (c • S) := by
  intro i v; rw [app_smul, app_smul, hc, hS]

theorem commutesDegreewise_one : RsC σ (1 : End E) := fun _ _ => rfl

theorem commutesDegreewise_pow {S : End E} (hS : RsC σ S) : ∀ n : ℕ, RsC σ (S ^ n)
  | 0 => by rw [pow_zero]; exact commutesDegreewise_one
  | n + 1 => by rw [pow_succ]; exact commutesDegreewise_mul (commutesDegreewise_pow hS n) hS

theorem commutesDegreewise_wordPolyEval {ι' k' : Type} [Field k'] {f : k' → A} {g : ι' → End E}
    (hg : ∀ ν, RsC σ (g ν)) (hf : ∀ c i v, σ i (f c • v) = f c • σ i v) (P : List ι' →₀ k') : RsC σ (evalWords f g P) := by
  have hw : ∀ w : List ι', ∀ i v, σ i (app (w.map g).prod i v) = app (w.map g).prod i (σ i v) := by
    intro w
    induction w with
    | nil => exact fun _ _ => rfl
    | cons ν w ih =>
      intro i v
      rw [List.map_cons, List.prod_cons, app_mul, app_mul, hg ν, ih]
  intro i v
  simp only [evalWords, Finsupp.sum, app_sum, map_sum, app_smul, hf, hw]

theorem addMonoidEnd_sum_range_apply {M : Type} [AddCommGroup M] (F : ℕ → AddMonoid.End M) (N : ℕ) (z : M) :
    (∑ n ∈ Finset.range N, F n) z = ∑ n ∈ Finset.range N, F n z := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl

end RsSig

variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

theorem compression_surjective_mod_boundaries (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {E : Cx A} {opE : ι → End E}
    (odd : 2 < p) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id opE P : End E)))
    {s : A} {σ : DegreewiseAddEnd E} (σch : σ.IsChainEndomorphism) (right : ∀ i v, s • σ i v = v)
    (σl : ∀ ν, RsC σ (opE (t.lift ν))) (σf : ∀ c i v, σ i (f c • v) = f c • σ i v)
    (σϖ : ∀ i v, σ i (ϖ • v) = ϖ • σ i v)
    (hZ : t.θ t.Z = π s) (hZa : IsUnit (t.θ t.Za)) (j : ℤ) (w : E.X j) (hw : w ∈ cyc E (.span {ϖ}) j) :
    ∃ y ∈ cyc E (.span {ϖ}) j, app (evalWords f (fun ν => opE (t.lift ν)) t.e) j y - y ∈ boundary₂ E (.span {ϖ}) j ∧
      app (evalWords f (fun ν => opE (t.lift ν)) t.e * opE t.Z * evalWords f (fun ν => opE (t.lift ν)) t.e) j (σ j y)
        - app (evalWords f (fun ν => opE (t.lift ν)) t.e) j w ∈ boundary₂ E (.span {ϖ}) j := by
  classical
  obtain ⟨e, he⟩ : ∃ e : End E, e = evalWords f (fun ν => opE (t.lift ν)) t.e := ⟨_, rfl⟩
  rw [← he]
  have hθl : ∀ a, t.θ (t.lift a) = algebraMap k O (t.θ₀ a) := fun a => (t.const a).2
  by_cases h0 : ∃ a₀ ∈ t.𝒯₀, t.θ₀ a₀ ≠ 0
  swap
  · push Not at h0
    have hθ : t.θ t.Za = 0 := by
      have key : ∀ x ∈ Submodule.span O ((fun a => (t.v (t.lift a), t.θ (t.lift a))) '' t.𝒯₀), x.2 = 0 := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨a, ha, rfl⟩ := hx
          simp only [hθl, h0 a ha, map_zero]
        | zero => rfl
        | add x y _ _ hx hy => simp [hx, hy]
        | smul c x _ hx => simp [hx]
      exact key _ (t.span t.Za t.Za.2)
    have h1 : (1 : A) ∈ Ideal.span {ϖ} := by
      rw [← ker, RingHom.mem_ker, map_one]
      rw [hθ] at hZa
      exact (isUnit_zero_iff.1 hZa).symm
    have hall : ∀ z : E.X j, z ∈ boundary₂ E (.span {ϖ}) j := fun z =>
      mem_boundaries_of_mem_ideal_smul (by simpa using Submodule.smul_mem_smul h1 (Submodule.mem_top (x := z)))
    exact ⟨0, Submodule.zero_mem _, hall _, hall _⟩
  obtain ⟨a₀, ha₀, hθa₀⟩ := h0
  obtain ⟨m, a, b, ζ, hab, hba, hζ, htri⟩ := t.idem.tri
  have hv : ∀ ν, (t.v ∘ t.lift) ν = (t.v₀ ν).map (algebraMap k O) := fun ν => (t.const ν).1
  obtain ⟨a', ha'⟩ : ∃ a' : Matrix (Fin t.h) (Fin m) O, a' = a.map (algebraMap k O) := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : Matrix (Fin m) (Fin t.h) O, b' = b.map (algebraMap k O) := ⟨_, rfl⟩
  have hab' : a' * b' = evalWords id (t.v ∘ t.lift) t.e := by
    rw [ha', hb', ← Matrix.map_mul, hab]; exact (wordPolyEval_map_algebraMap hv _).symm
  have hba' : b' * a' = 1 := by
    rw [ha', hb', ← Matrix.map_mul, hba]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hT₀ : ∀ a ∈ t.𝒯₀, a ∈ t.𝒯 := fun a ha => (t.le ha).1
  have cmE : IsPolynomiallyRealised π t.v opE (a' * (1 : Matrix (Fin m) (Fin m) O) * b') e := by
    rw [Matrix.mul_one, hab', he]; exact IsPolynomiallyRealised.evalWordPoly_realised sec t.lift t.e
  have cmW : ∀ ν : ι, IsPolynomiallyRealised π t.v opE (a' * (b' * t.v ν * a') * b') (e * opE ν * e) := by
    intro ν
    have hM : a' * (b' * t.v ν * a') * b' = a' * b' * t.v ν * (a' * b') := by simp only [Matrix.mul_assoc]
    rw [hM, hab', he]
    exact ((IsPolynomiallyRealised.evalWordPoly_realised sec t.lift t.e).mul (IsPolynomiallyRealised.gen ν)).mul (IsPolynomiallyRealised.evalWordPoly_realised sec t.lift t.e)
  have utL : ∀ ν ∈ t.𝒯, IsUpperTriangularWithDiagonal (b' * t.v (t.lift ν) * a') (fun i => algebraMap k O (ζ i * t.θ₀ ν)) := by
    intro ν hν i i' hii'
    have h1 := htri [ν] (by simpa using hν) i i' hii'
    have h2 : b' * t.v (t.lift ν) * a' = (b * t.v₀ ν * a).map (algebraMap k O) := by
      rw [show t.v (t.lift ν) = (t.v₀ ν).map (algebraMap k O) from (t.const ν).1, Matrix.map_mul, Matrix.map_mul, ha', hb']
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.length_singleton,
      pow_one] at h1
    rw [h2, Matrix.map_apply, h1]
    split_ifs <;> simp
  obtain ⟨l, hl, hlc⟩ := (Finsupp.mem_span_image_iff_linearCombination O).1 (t.span t.Z t.Z.2)
  have hlT : ∀ a ∈ l.support, a ∈ t.𝒯 := fun a ha => hT₀ a ((Finsupp.mem_supported O l).1 hl ha)
  have hvZ : t.v t.Z = ∑ a ∈ l.support, l a • t.v (t.lift a) := by
    have h1 := congrArg Prod.fst hlc
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Prod.fst_sum] at h1
    simpa using h1.symm
  have hθZ : t.θ t.Z = ∑ a ∈ l.support, l a * algebraMap k O (t.θ₀ a) := by
    have h1 := congrArg Prod.snd hlc
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Prod.snd_sum] at h1
    simpa [hθl] using h1.symm
  choose c hc using fun a : ι₀ => su (l a)
  obtain ⟨K, hK⟩ : ∃ K : End E, K = f (t.θ₀ a₀)⁻¹ • (e * opE (t.lift a₀) * e) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ι₀ → End E, R = fun a => e * opE (t.lift a) * e - f (t.θ₀ a) • K := ⟨_, rfl⟩
  obtain ⟨CK, hCK⟩ : ∃ CK : Matrix (Fin m) (Fin m) O, CK = algebraMap k O (t.θ₀ a₀)⁻¹ • (b' * t.v (t.lift a₀) * a') :=
    ⟨_, rfl⟩
  obtain ⟨CR, hCR⟩ : ∃ CR : ι₀ → Matrix (Fin m) (Fin m) O,
      CR = fun a => b' * t.v (t.lift a) * a' - algebraMap k O (t.θ₀ a) • CK := ⟨_, rfl⟩
  have rK : IsPolynomiallyRealised π t.v opE (a' * CK * b') K := by
    have h1 := isPolynomiallyRealised_compress_smul (f (t.θ₀ a₀)⁻¹) (cmW (t.lift a₀))
    rw [sec] at h1
    rw [hCK, hK]; exact h1
  have rKp : IsPolynomiallyRealised π t.v opE (a' * CK ^ (p - 2) * b') (K ^ (p - 2)) := by
    have h1 := isPolynomiallyRealised_compress_pow hba' rK (p - 3)
    rwa [show p - 3 + 1 = p - 2 by omega] at h1
  have rR : ∀ a, IsPolynomiallyRealised π t.v opE (a' * CR a * b') (R a) := fun a => by
    have h1 := isPolynomiallyRealised_compress_sub (cmW (t.lift a)) (isPolynomiallyRealised_compress_smul (f (t.θ₀ a)) rK)
    rw [sec] at h1
    rw [hCR, hR]; exact h1
  have hζi : ∀ i, ζ i ^ (p - 1) = 1 := fun i => by simpa using congrFun hζ i
  have uK : IsUpperTriangularWithDiagonal CK (fun i => algebraMap k O (ζ i)) := by
    rw [hCK]
    refine isUpperTriangularWithDiagonal_congr (isUpperTriangularWithDiagonal_smul _ (utL a₀ (hT₀ a₀ ha₀))) fun i => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← map_mul]
    congr 1
    rw [mul_comm (ζ i), ← mul_assoc, inv_mul_cancel₀ hθa₀, one_mul]
  have uKp := isUpperTriangularWithDiagonal_pow uK (p - 2)
  have sh1 : VanishesBelowSuperdiagonal 1 (1 - CK * CK ^ (p - 2)) := by
    refine isUpperTriangularWithDiagonal_sh1 (isUpperTriangularWithDiagonal_sub isUpperTriangularWithDiagonal_one (isUpperTriangularWithDiagonal_mul uK uKp)) fun i => ?_
    simp only [Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Pi.pow_apply]
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, ← map_pow, hζi, map_one, sub_self]
  have shR : ∀ a ∈ t.𝒯, VanishesBelowSuperdiagonal 1 (CR a) := by
    intro a ha
    rw [hCR]
    refine isUpperTriangularWithDiagonal_sh1 (isUpperTriangularWithDiagonal_sub (utL a ha) (isUpperTriangularWithDiagonal_smul (algebraMap k O (t.θ₀ a)) uK)) fun i => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  have shKp : VanishesBelowSuperdiagonal 0 (CK ^ (p - 2)) := isUpperTriangularWithDiagonal_sh uKp
  have cE : RsC σ e := by rw [he]; exact commutesDegreewise_wordPolyEval (fun ν => σl ν) σf t.e
  have cW : ∀ ν, RsC σ (e * opE (t.lift ν) * e) := fun ν => commutesDegreewise_mul (commutesDegreewise_mul cE (σl ν)) cE
  have cK : RsC σ K := by rw [hK]; exact commutesDegreewise_smul (σf _) (cW a₀)
  have cKp : RsC σ (K ^ (p - 2)) := commutesDegreewise_pow cK _
  have cR : ∀ a, RsC σ (R a) := fun a => by rw [hR]; exact commutesDegreewise_sub (cW a) (commutesDegreewise_smul (σf _) cK)
  let Gen : ℕ → Set (E.X j) := fun n => {z | ∃ (S : End E) (X : Matrix (Fin m) (Fin m) O), RsC σ S ∧ VanishesBelowSuperdiagonal n X ∧
      IsPolynomiallyRealised π t.v opE (a' * X * b') S ∧ ∃ y ∈ cyc E (.span {ϖ}) j, z = app S j y}
  let Fil : ℕ → AddSubgroup (E.X j) := fun n => AddSubgroup.closure (Gen n)
  let Θ : AddMonoid.End (E.X j) :=
    { toFun := fun u => app (K * K ^ (p - 2)) j u + ∑ a ∈ l.support, c a • σ j (app (R a * K ^ (p - 2)) j u)
      map_zero' := by simp
      map_add' := by
        intro u u'
        simp only [map_add, smul_add, Finset.sum_add_distrib]
        abel }
  have hstep : ∀ n, ∀ z ∈ Fil n, (1 - Θ) z ∈ Fil (n + 1) := by
    intro n z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨S, X, cS, shX, rS, y, hy, rfl⟩ := hz
      have cT : ∀ a, RsC σ (R a * K ^ (p - 2) * S) := fun a => commutesDegreewise_mul (commutesDegreewise_mul (cR a) cKp) cS
      have e2 : ∀ a, c a • σ j (app (R a * K ^ (p - 2)) j (app S j y)) = app (R a * K ^ (p - 2) * S) j (c a • σ j y) := by
        intro a
        rw [map_smul, ← cT a j y]
        rfl
      have e1 : (1 - Θ) (app S j y) = app (S - K * K ^ (p - 2) * S) j y -
          ∑ a ∈ l.support, app (R a * K ^ (p - 2) * S) j (c a • σ j y) := by
        show app S j y - (app (K * K ^ (p - 2)) j (app S j y) +
          ∑ a ∈ l.support, c a • σ j (app (R a * K ^ (p - 2)) j (app S j y))) = _
        rw [Finset.sum_congr rfl fun a _ => e2 a, app_sub, sub_add_eq_sub_sub]
        rfl
      rw [e1]
      refine sub_mem (AddSubgroup.subset_closure ⟨S - K * K ^ (p - 2) * S, (1 - CK * CK ^ (p - 2)) * X,
        commutesDegreewise_sub cS (commutesDegreewise_mul (commutesDegreewise_mul cK cKp) cS), ?_, ?_, y, hy, rfl⟩)
        (AddSubgroup.sum_mem _ fun a ha => AddSubgroup.subset_closure ⟨R a * K ^ (p - 2) * S, CR a * CK ^ (p - 2) * X,
          cT a, ?_, ?_, c a • σ j y, Submodule.smul_mem _ _ (sig_cyc σch σϖ hy), rfl⟩)
      · have h1 := vanishesBelowSuperdiagonal_mul sh1 shX
        rwa [add_comm] at h1
      · rw [Matrix.sub_mul, Matrix.one_mul]
        exact isPolynomiallyRealised_compress_sub rS (isPolynomiallyRealised_compress_mul hba' (isPolynomiallyRealised_compress_mul hba' rK rKp) rS)
      · have h1 := vanishesBelowSuperdiagonal_mul (vanishesBelowSuperdiagonal_mul (shR a (hlT a ha)) shKp) shX
        rwa [show 1 + 0 + n = n + 1 by omega] at h1
      · exact isPolynomiallyRealised_compress_mul hba' (isPolynomiallyRealised_compress_mul hba' (rR a) rKp) rS
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx
  have hpow : ∀ n, ((1 - Θ) ^ n) (app e j w) ∈ Fil n := by
    intro n
    induction n with
    | zero => exact AddSubgroup.subset_closure ⟨e, 1, cE, vanishesBelowSuperdiagonal_one, cmE, w, hw, rfl⟩
    | succ n ih => rw [pow_succ']; exact hstep n _ ih
  have fcyc : ∀ n, ∀ z ∈ Fil n, z ∈ cyc E (.span {ϖ}) j := by
    intro n z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨S, X, -, -, -, y, hy, rfl⟩ := hz
      exact app_cyc S hy
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | neg x _ hx => exact neg_mem hx
  have ftop : ∀ z ∈ Fil m, z ∈ boundary₂ E (.span {ϖ}) j := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨S, X, -, shX, rS, y, hy, rfl⟩ := hz
      rw [vanishesBelowSuperdiagonal_top shX, Matrix.mul_zero, Matrix.zero_mul] at rS
      exact faith_zero t faith rS hy
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | neg x _ hx => exact neg_mem hx
  obtain ⟨u, hu⟩ : ∃ u, u = (∑ n ∈ Finset.range m, (1 - Θ) ^ n) (app e j w) := ⟨_, rfl⟩
  have hu_cyc : u ∈ cyc E (.span {ϖ}) j := by
    rw [hu, addMonoidEnd_sum_range_apply]
    exact Submodule.sum_mem _ fun n _ => fcyc n _ (hpow n)
  have hΘu : Θ u = app e j w - ((1 - Θ) ^ m) (app e j w) := by
    have h1 := mul_neg_geom_sum (1 - Θ) m
    rw [sub_sub_cancel] at h1
    rw [hu]
    exact congrArg (fun F : AddMonoid.End (E.X j) => F (app e j w)) h1
  refine ⟨app (K ^ (p - 2)) j u, app_cyc _ hu_cyc, ?_, ?_⟩
  · have h1 := isPolynomiallyRealised_compress_mul hba' cmE rKp
    rw [Matrix.one_mul] at h1
    exact faith_rel t faith h1 rKp hu_cyc
  · set y := app (K ^ (p - 2)) j u with hy_def
    have hy : y ∈ cyc E (.span {ϖ}) j := app_cyc _ hu_cyc
    have hσy := sig_cyc σch σϖ hy
    have hMZ : a' * (b' * t.v t.Z * a') * b' = ∑ a ∈ l.support, a' * (π (c a) • (b' * t.v (t.lift a) * a')) * b' := by
      simp only [hvZ, hc, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    have rsum : IsPolynomiallyRealised π t.v opE (a' * (b' * t.v t.Z * a') * b') (∑ a ∈ l.support, c a • (e * opE (t.lift a) * e)) := by
      rw [hMZ]
      exact IsPolynomiallyRealised.sum fun a _ => isPolynomiallyRealised_compress_smul (c a) (cmW (t.lift a))
    have D1 := faith_rel t faith (cmW t.Z) rsum hσy
    have hsplit : ∀ a, e * opE (t.lift a) * e = f (t.θ₀ a) • K + R a := fun a => by rw [hR]; exact (add_sub_cancel _ _).symm
    have D2 : app (∑ a ∈ l.support, c a • (e * opE (t.lift a) * e)) j (σ j y) =
        (∑ a ∈ l.support, c a * f (t.θ₀ a)) • app K j (σ j y) + ∑ a ∈ l.support, c a • σ j (app (R a) j y) := by
      rw [app_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [app_smul, hsplit, app_add, app_smul, smul_add, mul_smul, cR a j y]
    have hs : (∑ a ∈ l.support, c a * f (t.θ₀ a)) - s ∈ Ideal.span {ϖ} := by
      rw [← ker, RingHom.mem_ker, map_sub, map_sum]
      simp only [map_mul, hc, sec]
      rw [← hθZ, hZ, sub_self]
    have D3 : (∑ a ∈ l.support, c a * f (t.θ₀ a)) • app K j (σ j y) - app K j y ∈ boundary₂ E (.span {ϖ}) j := by
      have e3 : (∑ a ∈ l.support, c a * f (t.θ₀ a)) • app K j (σ j y) - app K j y =
          ((∑ a ∈ l.support, c a * f (t.θ₀ a)) - s) • app K j (σ j y) := by
        rw [sub_smul]
        congr 1
        rw [← map_smul, right]
      rw [e3]
      exact mem_boundaries_of_mem_ideal_smul (ideal_smul_mem hs _)
    have D4 : Θ u = app K j y + ∑ a ∈ l.support, c a • σ j (app (R a) j y) := rfl
    have D5 : Θ u - app e j w ∈ boundary₂ E (.span {ϖ}) j := by
      rw [hΘu, sub_sub_cancel_left]
      exact neg_mem (ftop _ (hpow m))
    have key : app (e * opE t.Z * e) j (σ j y) - app e j w =
        (app (e * opE t.Z * e) j (σ j y) - app (∑ a ∈ l.support, c a • (e * opE (t.lift a) * e)) j (σ j y)) +
        ((∑ a ∈ l.support, c a * f (t.θ₀ a)) • app K j (σ j y) - app K j y) + (Θ u - app e j w) := by
      rw [D2, D4]
      abel
    rw [key]
    exact add_mem (add_mem D1 D3) D5


section ResidueSurjBand

theorem vanishesBelowSuperdiagonal_mono {R : Type*} [CommRing R] {m n n' : ℕ} {X : Matrix (Fin m) (Fin m) R} (hX : VanishesBelowSuperdiagonal n' X) (h : n ≤ n') :
    VanishesBelowSuperdiagonal n X :=
  fun i j hij => hX i j (by omega)

theorem vanishesBelowSuperdiagonal_sub {R : Type*} [CommRing R] {m n : ℕ} {X Y : Matrix (Fin m) (Fin m) R} (hX : VanishesBelowSuperdiagonal n X) (hY : VanishesBelowSuperdiagonal n Y) :
    VanishesBelowSuperdiagonal n (X - Y) := by
  intro i j hij; rw [Matrix.sub_apply, hX i j hij, hY i j hij, sub_zero]

theorem mem_cycles_of_mem_boundaries_span {A : Type} [CommRing A] {E : Cx A} {ϖ : A} {j : ℤ} {z : E.X j} (hz : z ∈ boundary₂ E (.span {ϖ}) j) :
    z ∈ cyc E (.span {ϖ}) j := by
  obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
  refine add_mem ?_ ?_
  · obtain ⟨u, rfl⟩ := hx
    show dif E j (j + 1) (dif E (j - 1) j u) ∈ (Ideal.span {ϖ} : Ideal A) • (⊤ : Submodule A (E.X (j + 1)))
    have h0 : dif E j (j + 1) (dif E (j - 1) j u) = 0 := by
      show (E.d j (j + 1)).hom ((E.d (j - 1) j).hom u) = 0
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, E.d_comp_d]
      rfl
    rw [h0]; exact Submodule.zero_mem _
  · obtain ⟨y, rfl⟩ := mem_span_singleton_smul_top_iff.1 hw
    show dif E j (j + 1) (ϖ • y) ∈ (Ideal.span {ϖ} : Ideal A) • (⊤ : Submodule A (E.X (j + 1)))
    rw [map_smul]
    exact mem_span_singleton_smul_top_iff.2 ⟨_, rfl⟩

def BandFiltration (t : Table p ι₀ ι k O) (π : A →+* O) {E : Cx A} (opE : ι → End E) {m : ℕ} (a' : Matrix (Fin t.h) (Fin m) O)
    (b' : Matrix (Fin m) (Fin t.h) O) (σ τ : DegreewiseAddEnd E) (ϖ : A) (j : ℤ) (n : ℕ) : AddSubgroup (E.X j) :=
  AddSubgroup.closure {z | ∃ (S : End E) (X : Matrix (Fin m) (Fin m) O), RsC σ S ∧ RsC τ S ∧ VanishesBelowSuperdiagonal n X ∧
    IsPolynomiallyRealised π t.v opE (a' * X * b') S ∧ ∃ y ∈ cyc E (.span {ϖ}) j, z = app S j y} ⊔ (boundary₂ E (.span {ϖ}) j).toAddSubgroup

def IsBandConstant (t : Table p ι₀ ι k O) (π : A →+* O) {E : Cx A} (opE : ι → End E) {m : ℕ} (a' : Matrix (Fin t.h) (Fin m) O)
    (b' : Matrix (Fin m) (Fin t.h) O) (σ τ : DegreewiseAddEnd E) (n : ℕ) (T : End E) : Prop :=
  RsC σ T ∧ RsC τ T ∧ ∃ X : Matrix (Fin m) (Fin m) O, VanishesBelowSuperdiagonal n X ∧ IsPolynomiallyRealised π t.v opE (a' * X * b') T

variable (t : Table p ι₀ ι k O) (π : A →+* O) {E : Cx A} (opE : ι → End E) {m : ℕ} (a' : Matrix (Fin t.h) (Fin m) O)
  (b' : Matrix (Fin m) (Fin t.h) O) (σ τ : DegreewiseAddEnd E) (ϖ : A) (j : ℤ)

theorem app_mem_bandFiltration {n : ℕ} {S : End E} (hS : IsBandConstant t π opE a' b' σ τ n S) {y : E.X j} (hy : y ∈ cyc E (.span {ϖ}) j) :
    app S j y ∈ BandFiltration t π opE a' b' σ τ ϖ j n := by
  obtain ⟨h1, h2, X, h3, h4⟩ := hS
  exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ⟨S, X, h1, h2, h3, h4, y, hy, rfl⟩)

theorem mem_RsF_of_mem_boundaries {n : ℕ} {z : E.X j} (hz : z ∈ boundary₂ E (.span {ϖ}) j) : z ∈ BandFiltration t π opE a' b' σ τ ϖ j n :=
  AddSubgroup.mem_sup_right hz

theorem bandFiltration_le {n : ℕ} {G : AddSubgroup (E.X j)}
    (hgen : ∀ S : End E, IsBandConstant t π opE a' b' σ τ n S → ∀ y ∈ cyc E (.span {ϖ}) j, app S j y ∈ G)
    (hb : ∀ z ∈ boundary₂ E (.span {ϖ}) j, z ∈ G) : BandFiltration t π opE a' b' σ τ ϖ j n ≤ G := by
  refine sup_le ((AddSubgroup.closure_le G).2 ?_) (fun z hz => hb z hz)
  rintro _ ⟨S, X, h1, h2, h3, h4, y, hy, rfl⟩
  exact hgen S ⟨h1, h2, X, h3, h4⟩ y hy

theorem map_mem_bandFiltration {n n' : ℕ} (φ : E.X j →+ E.X j)
    (hgen : ∀ S : End E, IsBandConstant t π opE a' b' σ τ n S → ∀ y ∈ cyc E (.span {ϖ}) j,
      φ (app S j y) ∈ BandFiltration t π opE a' b' σ τ ϖ j n')
    (hb : ∀ z ∈ boundary₂ E (.span {ϖ}) j, φ z ∈ boundary₂ E (.span {ϖ}) j) {z : E.X j}
    (hz : z ∈ BandFiltration t π opE a' b' σ τ ϖ j n) : φ z ∈ BandFiltration t π opE a' b' σ τ ϖ j n' :=
  bandFiltration_le t π opE a' b' σ τ ϖ j (G := (BandFiltration t π opE a' b' σ τ ϖ j n').comap φ) hgen
    (fun z hz => mem_RsF_of_mem_boundaries t π opE a' b' σ τ ϖ j (hb z hz)) hz

theorem mem_cycles_of_mem_bandFiltration {n : ℕ} {z : E.X j} (hz : z ∈ BandFiltration t π opE a' b' σ τ ϖ j n) : z ∈ cyc E (.span {ϖ}) j :=
  bandFiltration_le t π opE a' b' σ τ ϖ j (G := (cyc E (.span {ϖ}) j).toAddSubgroup) (fun S _ y hy => app_cyc S hy)
    (fun _ hz => mem_cycles_of_mem_boundaries_span hz) hz

theorem mem_boundaries_of_mem_bandFiltration_top (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id opE P : End E))) {z : E.X j}
    (hz : z ∈ BandFiltration t π opE a' b' σ τ ϖ j m) : z ∈ boundary₂ E (.span {ϖ}) j :=
  bandFiltration_le t π opE a' b' σ τ ϖ j (G := (boundary₂ E (.span {ϖ}) j).toAddSubgroup)
    (fun S hS y hy => by
      obtain ⟨-, -, X, hX, hR⟩ := hS
      rw [vanishesBelowSuperdiagonal_top hX, Matrix.mul_zero, Matrix.zero_mul] at hR
      exact faith_zero t faith hR hy) (fun _ hz => hz) hz

theorem bandFiltration_antitone {n n' : ℕ} (h : n ≤ n') {z : E.X j} (hz : z ∈ BandFiltration t π opE a' b' σ τ ϖ j n') :
    z ∈ BandFiltration t π opE a' b' σ τ ϖ j n :=
  bandFiltration_le t π opE a' b' σ τ ϖ j
    (fun S hS y hy => by
      obtain ⟨h1, h2, X, h3, h4⟩ := hS
      exact app_mem_bandFiltration t π opE a' b' σ τ ϖ j ⟨h1, h2, X, vanishesBelowSuperdiagonal_mono h3 h, h4⟩ hy)
    (fun _ hz => mem_RsF_of_mem_boundaries t π opE a' b' σ τ ϖ j hz) hz

theorem sigma_mem_bandFiltration (ch : σ.IsChainEndomorphism) (hϖ : ∀ i v, σ i (ϖ • v) = ϖ • σ i v) {n : ℕ} {z : E.X j}
    (hz : z ∈ BandFiltration t π opE a' b' σ τ ϖ j n) : σ j z ∈ BandFiltration t π opE a' b' σ τ ϖ j n :=
  map_mem_bandFiltration t π opE a' b' σ τ ϖ j (σ j)
    (fun S hS y hy => by
      have h1 := app_mem_bandFiltration t π opE a' b' σ τ ϖ j hS (sig_cyc ch hϖ hy)
      rw [← hS.1 j y] at h1
      exact h1)
    (fun _ hz => apply_mem_boundaries_of_isCh_map_smul ch hϖ hz) hz

theorem tau_mem_bandFiltration (ch : τ.IsChainEndomorphism) (hϖ : ∀ i v, τ i (ϖ • v) = ϖ • τ i v) {n : ℕ} {z : E.X j}
    (hz : z ∈ BandFiltration t π opE a' b' σ τ ϖ j n) : τ j z ∈ BandFiltration t π opE a' b' σ τ ϖ j n :=
  map_mem_bandFiltration t π opE a' b' σ τ ϖ j (τ j)
    (fun S hS y hy => by
      have h1 := app_mem_bandFiltration t π opE a' b' σ τ ϖ j hS (sig_cyc ch hϖ hy)
      rw [← hS.2.1 j y] at h1
      exact h1)
    (fun _ hz => apply_mem_boundaries_of_isCh_map_smul ch hϖ hz) hz

theorem smul_mem_bandFiltration (c : A) {n : ℕ} {z : E.X j} (hz : z ∈ BandFiltration t π opE a' b' σ τ ϖ j n) :
    c • z ∈ BandFiltration t π opE a' b' σ τ ϖ j n :=
  map_mem_bandFiltration t π opE a' b' σ τ ϖ j (DistribSMul.toAddMonoidHom (E.X j) c)
    (fun S hS y hy => by
      show c • app S j y ∈ _
      rw [← map_smul]
      exact app_mem_bandFiltration t π opE a' b' σ τ ϖ j hS (Submodule.smul_mem _ _ hy))
    (fun _ hz => Submodule.smul_mem _ _ hz) hz

theorem app_mem_bandFiltration_add (hba : b' * a' = 1) {n k : ℕ} {T : End E} (hT : IsBandConstant t π opE a' b' σ τ k T) {z : E.X j}
    (hz : z ∈ BandFiltration t π opE a' b' σ τ ϖ j n) : app T j z ∈ BandFiltration t π opE a' b' σ τ ϖ j (k + n) :=
  map_mem_bandFiltration t π opE a' b' σ τ ϖ j (app T j).toAddMonoidHom
    (fun S hS y hy => by
      obtain ⟨h1, h2, X, h3, h4⟩ := hS
      obtain ⟨g1, g2, X', g3, g4⟩ := hT
      exact app_mem_bandFiltration t π opE a' b' σ τ ϖ j (S := T * S) ⟨commutesDegreewise_mul g1 h1, commutesDegreewise_mul g2 h2, X' * X, vanishesBelowSuperdiagonal_mul g3 h3,
        isPolynomiallyRealised_compress_mul hba g4 h4⟩ hy)
    (fun _ hz => app_mem_boundaries T hz) hz

end ResidueSurjBand

theorem isUpperTriangularWithDiagonal_sum {R : Type*} [CommRing R] {m : ℕ} {τ' : Type*} (s : Finset τ') (X : τ' → Matrix (Fin m) (Fin m) R)
    (d : τ' → Fin m → R) (h : ∀ x ∈ s, IsUpperTriangularWithDiagonal (X x) (d x)) : IsUpperTriangularWithDiagonal (∑ x ∈ s, X x) (∑ x ∈ s, d x) := by
  intro i j hij
  rw [Matrix.sum_apply, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun x hx => h x hx i j hij]
  split_ifs <;> simp

theorem isUpperTriangularWithDiagonal_unit {R : Type*} [CommRing R] {m : ℕ} {X : Matrix (Fin m) (Fin m) R} {d : Fin m → R} (h : IsUpperTriangularWithDiagonal X d)
    (hd : ∀ i, IsUnit (d i)) : IsUnit X := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hb : X.BlockTriangular id := fun i j hij => by
    have hij' : j < i := hij
    rw [h i j (le_of_lt hij'), if_neg (ne_of_lt hij')]
  rw [Matrix.det_of_upperTriangular hb]
  refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun i _ => ?_
  rw [h i i le_rfl, if_pos rfl]
  exact hd i

theorem compression_pair_surjective_mod_boundaries (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {E : Cx A} {opE : ι → End E}
    (odd : 2 < p) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id opE P : End E)))
    {s γ : A} {σ τ : DegreewiseAddEnd E} (σch : σ.IsChainEndomorphism) (τch : τ.IsChainEndomorphism) (right : ∀ i v, s • σ i v = v) (left : ∀ i v, τ i (γ • v) = v)
    (στ : ∀ i v, σ i (τ i v) = τ i (σ i v)) (σγ : ∀ i v, σ i (γ • v) = γ • σ i v) (τs : ∀ i v, τ i (s • v) = s • τ i v)
    (σl : ∀ ν, RsC σ (opE (t.lift ν))) (τl : ∀ ν, RsC τ (opE (t.lift ν)))
    (σf : ∀ c i v, σ i (f c • v) = f c • σ i v) (τf : ∀ c i v, τ i (f c • v) = f c • τ i v)
    (σϖ : ∀ i v, σ i (ϖ • v) = ϖ • σ i v) (τϖ : ∀ i v, τ i (ϖ • v) = ϖ • τ i v)
    (hZ : t.θ t.Z = π s) (hZa : IsUnit (t.θ t.Za)) (hZσ : Associated (t.θ t.Zσ) (π γ))
    (j : ℤ) (v : E.X j) (hv : v ∈ cyc E (.span {ϖ}) j) :
    ∃ x ∈ cyc E (.span {ϖ}) j,
      app (evalWords f (fun ν => opE (t.lift ν)) t.e) j x - x ∈ boundary₂ E (.span {ϖ}) j ∧
      app (evalWords f (fun ν => opE (t.lift ν)) t.e * opE t.Z) j x ∈ boundary₂ E (.span {ϖ}) j ∧
      ∀ x' ∈ cyc E (.span {ϖ}) j, app (evalWords f (fun ν => opE (t.lift ν)) t.e) j x' - x' ∈ boundary₂ E (.span {ϖ}) j →
        app (evalWords f (fun ν => opE (t.lift ν)) t.e * opE t.Za * evalLetters f opE t.ℓ) j x' +
          app (evalWords f (fun ν => opE (t.lift ν)) t.e * opE t.Zσ * evalLetters f opE t.ℓ) j x ∈ boundary₂ E (.span {ϖ}) j →
        app (evalWords f (fun ν => opE (t.lift ν)) t.e) j (γ • τ j ((x' - v) - σ j (s • (x' - v)))) ∈ boundary₂ E (.span {ϖ}) j := by
  classical
  obtain ⟨e, he⟩ : ∃ e : End E, e = evalWords f (fun ν => opE (t.lift ν)) t.e := ⟨_, rfl⟩
  obtain ⟨ℓE, hℓE⟩ : ∃ ℓE : End E, ℓE = evalLetters f opE t.ℓ := ⟨_, rfl⟩
  rw [← he, ← hℓE]
  have hθl : ∀ a, t.θ (t.lift a) = algebraMap k O (t.θ₀ a) := fun a => (t.const a).2
  by_cases h0 : ∃ a₀ ∈ t.𝒯₀, t.θ₀ a₀ ≠ 0
  swap
  · push Not at h0
    have hθ : t.θ t.Za = 0 := by
      have key : ∀ x ∈ Submodule.span O ((fun a => (t.v (t.lift a), t.θ (t.lift a))) '' t.𝒯₀), x.2 = 0 := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨a, ha, rfl⟩ := hx
          simp only [hθl, h0 a ha, map_zero]
        | zero => rfl
        | add x y _ _ hx hy => simp [hx, hy]
        | smul c x _ hx => simp [hx]
      exact key _ (t.span t.Za t.Za.2)
    have h1 : (1 : A) ∈ Ideal.span {ϖ} := by
      rw [← ker, RingHom.mem_ker, map_one]
      rw [hθ] at hZa
      exact (isUnit_zero_iff.1 hZa).symm
    have hall : ∀ z : E.X j, z ∈ boundary₂ E (.span {ϖ}) j := fun z =>
      mem_boundaries_of_mem_ideal_smul (by simpa using Submodule.smul_mem_smul h1 (Submodule.mem_top (x := z)))
    exact ⟨0, Submodule.zero_mem _, hall _, hall _, fun _ _ _ _ => hall _⟩
  obtain ⟨a₀, ha₀, hθa₀⟩ := h0
  obtain ⟨m, am, bm, ζ, hab, hba, hζ, htri⟩ := t.idem.tri
  have hv0 : ∀ ν, (t.v ∘ t.lift) ν = (t.v₀ ν).map (algebraMap k O) := fun ν => (t.const ν).1
  obtain ⟨a', ha'⟩ : ∃ a' : Matrix (Fin t.h) (Fin m) O, a' = am.map (algebraMap k O) := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : Matrix (Fin m) (Fin t.h) O, b' = bm.map (algebraMap k O) := ⟨_, rfl⟩
  have hab' : a' * b' = evalWords id (t.v ∘ t.lift) t.e := by
    rw [ha', hb', ← Matrix.map_mul, hab]; exact (wordPolyEval_map_algebraMap hv0 _).symm
  have hba' : b' * a' = 1 := by
    rw [ha', hb', ← Matrix.map_mul, hba]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hT₀ : ∀ a ∈ t.𝒯₀, a ∈ t.𝒯 := fun a ha => (t.le ha).1
  have cmE' : IsPolynomiallyRealised π t.v opE (a' * b') e := by rw [hab', he]; exact IsPolynomiallyRealised.evalWordPoly_realised sec t.lift t.e
  have cmE : IsPolynomiallyRealised π t.v opE (a' * (1 : Matrix (Fin m) (Fin m) O) * b') e := by rw [Matrix.mul_one]; exact cmE'
  have cmW : ∀ ν : ι, IsPolynomiallyRealised π t.v opE (a' * (b' * t.v ν * a') * b') (e * opE ν * e) := by
    intro ν
    have hM : a' * (b' * t.v ν * a') * b' = a' * b' * t.v ν * (a' * b') := by simp only [Matrix.mul_assoc]
    rw [hM]
    exact (cmE'.mul (IsPolynomiallyRealised.gen ν)).mul cmE'
  have cmW2 : ∀ ν ν' : ι, IsPolynomiallyRealised π t.v opE (a' * (b' * (t.v ν * t.v ν') * a') * b') (e * opE ν * opE ν' * e) := by
    intro ν ν'
    have hM : a' * (b' * (t.v ν * t.v ν') * a') * b' = a' * b' * t.v ν * t.v ν' * (a' * b') := by
      simp only [Matrix.mul_assoc]
    rw [hM]
    exact ((cmE'.mul (IsPolynomiallyRealised.gen ν)).mul (IsPolynomiallyRealised.gen ν')).mul cmE'
  have utL : ∀ ν ∈ t.𝒯, IsUpperTriangularWithDiagonal (b' * t.v (t.lift ν) * a') (fun i => algebraMap k O (ζ i * t.θ₀ ν)) := by
    intro ν hν i i' hii'
    have h1 := htri [ν] (by simpa using hν) i i' hii'
    have h2 : b' * t.v (t.lift ν) * a' = (bm * t.v₀ ν * am).map (algebraMap k O) := by
      rw [show t.v (t.lift ν) = (t.v₀ ν).map (algebraMap k O) from (t.const ν).1, Matrix.map_mul, Matrix.map_mul, ha', hb']
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.length_singleton,
      pow_one] at h1
    rw [h2, Matrix.map_apply, h1]
    split_ifs <;> simp
  have utL2 : ∀ ν ∈ t.𝒯, ∀ ν' ∈ t.𝒯, IsUpperTriangularWithDiagonal (b' * (t.v (t.lift ν) * t.v (t.lift ν')) * a')
      (fun i => algebraMap k O (ζ i ^ 2 * (t.θ₀ ν * t.θ₀ ν'))) := by
    intro ν hν ν' hν' i i' hii'
    have h1 := htri [ν, ν'] (by simp [hν, hν']) i i' hii'
    have h2 : b' * (t.v (t.lift ν) * t.v (t.lift ν')) * a' = (bm * (t.v₀ ν * t.v₀ ν') * am).map (algebraMap k O) := by
      rw [show t.v (t.lift ν) = (t.v₀ ν).map (algebraMap k O) from (t.const ν).1,
        show t.v (t.lift ν') = (t.v₀ ν').map (algebraMap k O) from (t.const ν').1, Matrix.map_mul, Matrix.map_mul,
        Matrix.map_mul, ha', hb']
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
    rw [h2, Matrix.map_apply, h1]
    split_ifs <;> simp
  have decS : ∀ x ∈ Submodule.span O ((fun a => (t.v (t.lift a), t.θ (t.lift a))) '' t.𝒯₀), ∃ l : ι₀ →₀ O,
      (∀ a ∈ l.support, a ∈ t.𝒯) ∧ x.1 = ∑ a ∈ l.support, l a • t.v (t.lift a) ∧
      x.2 = ∑ a ∈ l.support, l a * algebraMap k O (t.θ₀ a) := by
    intro x hx
    obtain ⟨l, hl, hlc⟩ := (Finsupp.mem_span_image_iff_linearCombination O).1 hx
    refine ⟨l, fun a ha => hT₀ a ((Finsupp.mem_supported O l).1 hl ha), ?_, ?_⟩
    · have h1 := congrArg Prod.fst hlc
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Prod.fst_sum] at h1
      simpa using h1.symm
    · have h1 := congrArg Prod.snd hlc
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Prod.snd_sum] at h1
      simpa [hθl] using h1.symm
  have hℓspan : (evalLetters id t.v t.ℓ, evalLetters id t.θ t.ℓ) ∈
      Submodule.span O ((fun a => (t.v (t.lift a), t.θ (t.lift a))) '' t.𝒯₀) := by
    have h1 : (evalLetters id t.v t.ℓ, evalLetters id t.θ t.ℓ) = ∑ ν ∈ t.ℓ.support, algebraMap k O (t.ℓ ν) • (t.v ν, t.θ ν) := by
      ext <;> simp [evalLetters, Finsupp.sum, Prod.fst_sum, Prod.snd_sum, algebraMap_smul, Matrix.sum_apply]
    rw [h1]
    exact Submodule.sum_mem _ fun ν hν => Submodule.smul_mem _ _ (t.span ν (t.support_subset₂ hν))
  obtain ⟨l2, hl2T, hvℓ, hθℓ⟩ := decS _ hℓspan
  dsimp only at hvℓ hθℓ
  choose ls hls using su
  have cE : RsC σ e := by rw [he]; exact commutesDegreewise_wordPolyEval (fun ν => σl ν) σf t.e
  have cEτ : RsC τ e := by rw [he]; exact commutesDegreewise_wordPolyEval (fun ν => τl ν) τf t.e
  obtain ⟨K, hK⟩ : ∃ K : End E, K = f (t.θ₀ a₀)⁻¹ • (e * opE (t.lift a₀) * e) := ⟨_, rfl⟩
  obtain ⟨CK, hCK⟩ : ∃ CK : Matrix (Fin m) (Fin m) O, CK = algebraMap k O (t.θ₀ a₀)⁻¹ • (b' * t.v (t.lift a₀) * a') :=
    ⟨_, rfl⟩
  have rK : IsPolynomiallyRealised π t.v opE (a' * CK * b') K := by
    have h1 := isPolynomiallyRealised_compress_smul (f (t.θ₀ a₀)⁻¹) (cmW (t.lift a₀))
    rw [sec] at h1
    rw [hCK, hK]; exact h1
  have hζi : ∀ i, ζ i ^ (p - 1) = 1 := fun i => by simpa using congrFun hζ i
  have uK : IsUpperTriangularWithDiagonal CK (fun i => algebraMap k O (ζ i)) := by
    rw [hCK]
    refine isUpperTriangularWithDiagonal_congr (isUpperTriangularWithDiagonal_smul _ (utL a₀ (hT₀ a₀ ha₀))) fun i => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← map_mul]
    congr 1
    rw [mul_comm (ζ i), ← mul_assoc, inv_mul_cancel₀ hθa₀, one_mul]
  have cK : RsC σ K := by rw [hK]; exact commutesDegreewise_smul (σf _) (commutesDegreewise_mul (commutesDegreewise_mul cE (σl a₀)) cE)
  have cKτ : RsC τ K := by rw [hK]; exact commutesDegreewise_smul (τf _) (commutesDegreewise_mul (commutesDegreewise_mul cEτ (τl a₀)) cEτ)
  have cstK : ∀ n, IsBandConstant t π opE a' b' σ τ 0 (K ^ (n + 1)) := fun n =>
    ⟨commutesDegreewise_pow cK _, commutesDegreewise_pow cKτ _, CK ^ (n + 1), isUpperTriangularWithDiagonal_sh (isUpperTriangularWithDiagonal_pow uK _), isPolynomiallyRealised_compress_pow hba' rK n⟩
  have cstE : IsBandConstant t π opE a' b' σ τ 0 e := ⟨cE, cEτ, 1, vanishesBelowSuperdiagonal_one, cmE⟩
  have hp2 : p - 2 = (p - 3) + 1 := by omega
  have hp4 : 2 * (p - 2) = (2 * p - 5) + 1 := by omega
  have cstKp : IsBandConstant t π opE a' b' σ τ 0 (K ^ (p - 2)) := by rw [hp2]; exact cstK _
  have cstKi : IsBandConstant t π opE a' b' σ τ 0 (K ^ (2 * (p - 2))) := by rw [hp4]; exact cstK _
  have cstK2 : IsBandConstant t π opE a' b' σ τ 0 (K ^ 2) := cstK 1
  have cstK1 : IsBandConstant t π opE a' b' σ τ 0 K := by simpa using cstK 0
  have cstD1 : IsBandConstant t π opE a' b' σ τ 1 (K * K ^ (p - 2) - e) := by
    refine ⟨commutesDegreewise_sub (commutesDegreewise_mul cK (commutesDegreewise_pow cK _)) cE, commutesDegreewise_sub (commutesDegreewise_mul cKτ (commutesDegreewise_pow cKτ _)) cEτ,
      CK * CK ^ (p - 2) - 1, ?_, ?_⟩
    · refine isUpperTriangularWithDiagonal_sh1 (isUpperTriangularWithDiagonal_sub (isUpperTriangularWithDiagonal_mul uK (isUpperTriangularWithDiagonal_pow uK _)) isUpperTriangularWithDiagonal_one) fun i => ?_
      simp only [Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Pi.pow_apply]
      rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, ← map_pow, hζi, map_one, sub_self]
    · refine isPolynomiallyRealised_compress_sub (isPolynomiallyRealised_compress_mul hba' rK ?_) cmE
      rw [hp2]; exact isPolynomiallyRealised_compress_pow hba' rK _
  have cstD2 : IsBandConstant t π opE a' b' σ τ 1 (K ^ 2 * K ^ (2 * (p - 2)) - e) := by
    refine ⟨commutesDegreewise_sub (commutesDegreewise_mul (commutesDegreewise_pow cK _) (commutesDegreewise_pow cK _)) cE,
      commutesDegreewise_sub (commutesDegreewise_mul (commutesDegreewise_pow cKτ _) (commutesDegreewise_pow cKτ _)) cEτ, CK ^ 2 * CK ^ (2 * (p - 2)) - 1, ?_, ?_⟩
    · refine isUpperTriangularWithDiagonal_sh1 (isUpperTriangularWithDiagonal_sub (isUpperTriangularWithDiagonal_mul (isUpperTriangularWithDiagonal_pow uK _) (isUpperTriangularWithDiagonal_pow uK _)) isUpperTriangularWithDiagonal_one) fun i => ?_
      simp only [Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Pi.pow_apply]
      rw [← pow_add, show 2 + 2 * (p - 2) = (p - 1) * 2 by omega, pow_mul, ← map_pow, hζi, map_one, one_pow, sub_self]
    · refine isPolynomiallyRealised_compress_sub (isPolynomiallyRealised_compress_mul hba' (isPolynomiallyRealised_compress_pow hba' rK 1) ?_) cmE
      rw [hp4]; exact isPolynomiallyRealised_compress_pow hba' rK _
  have cst1 : ∀ a ∈ t.𝒯, IsBandConstant t π opE a' b' σ τ 1 (e * opE (t.lift a) * e - f (t.θ₀ a) • K) := by
    intro a ha
    refine ⟨commutesDegreewise_sub (commutesDegreewise_mul (commutesDegreewise_mul cE (σl a)) cE) (commutesDegreewise_smul (σf _) cK),
      commutesDegreewise_sub (commutesDegreewise_mul (commutesDegreewise_mul cEτ (τl a)) cEτ) (commutesDegreewise_smul (τf _) cKτ),
      b' * t.v (t.lift a) * a' - algebraMap k O (t.θ₀ a) • CK, ?_, ?_⟩
    · refine isUpperTriangularWithDiagonal_sh1 (isUpperTriangularWithDiagonal_sub (utL a ha) (isUpperTriangularWithDiagonal_smul _ uK)) fun i => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_mul]; ring
    · have h1 := isPolynomiallyRealised_compress_sub (cmW (t.lift a)) (isPolynomiallyRealised_compress_smul (f (t.θ₀ a)) rK)
      rwa [sec] at h1
  have cst2 : ∀ a ∈ t.𝒯, ∀ a2 ∈ t.𝒯, IsBandConstant t π opE a' b' σ τ 1
      (e * opE (t.lift a) * opE (t.lift a2) * e - f (t.θ₀ a * t.θ₀ a2) • K ^ 2) := by
    intro a ha a2 ha2
    refine ⟨commutesDegreewise_sub (commutesDegreewise_mul (commutesDegreewise_mul (commutesDegreewise_mul cE (σl a)) (σl a2)) cE) (commutesDegreewise_smul (σf _) (commutesDegreewise_pow cK 2)),
      commutesDegreewise_sub (commutesDegreewise_mul (commutesDegreewise_mul (commutesDegreewise_mul cEτ (τl a)) (τl a2)) cEτ) (commutesDegreewise_smul (τf _) (commutesDegreewise_pow cKτ 2)),
      b' * (t.v (t.lift a) * t.v (t.lift a2)) * a' - algebraMap k O (t.θ₀ a * t.θ₀ a2) • CK ^ 2, ?_, ?_⟩
    · refine isUpperTriangularWithDiagonal_sh1 (isUpperTriangularWithDiagonal_sub (utL2 a ha a2 ha2) (isUpperTriangularWithDiagonal_smul _ (isUpperTriangularWithDiagonal_pow uK 2))) fun i => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, map_mul, map_pow]; ring
    · have h1 := isPolynomiallyRealised_compress_sub (cmW2 (t.lift a) (t.lift a2)) (isPolynomiallyRealised_compress_smul (f (t.θ₀ a * t.θ₀ a2)) (isPolynomiallyRealised_compress_pow hba' rK 1))
      rwa [sec] at h1
  let F : ℕ → AddSubgroup (E.X j) := fun n => BandFiltration t π opE a' b' σ τ ϖ j n
  have bF : ∀ {n : ℕ} {z : E.X j}, z ∈ boundary₂ E (.span {ϖ}) j → z ∈ F n := fun hz => mem_RsF_of_mem_boundaries t π opE a' b' σ τ ϖ j hz
  have ms : ∀ (c : A) {n : ℕ} {z : E.X j}, z ∈ F n → c • z ∈ F n := fun c {_} {_} hz => smul_mem_bandFiltration t π opE a' b' σ τ ϖ j c hz
  have m0 : ∀ {T : End E} {n : ℕ} {z : E.X j}, IsBandConstant t π opE a' b' σ τ 0 T → z ∈ F n → app T j z ∈ F n :=
    fun hT hz => by
      have h1 := app_mem_bandFiltration_add t π opE a' b' σ τ ϖ j hba' hT hz
      rwa [zero_add] at h1
  have m1 : ∀ {T : End E} {n : ℕ} {z : E.X j}, IsBandConstant t π opE a' b' σ τ 1 T → z ∈ F n → app T j z ∈ F (n + 1) :=
    fun hT hz => by
      have h1 := app_mem_bandFiltration_add t π opE a' b' σ τ ϖ j hba' hT hz
      rwa [add_comm] at h1
  have DZ : ∃ s' : A, s' - s ∈ Ideal.span {ϖ} ∧ ∃ NZ : E.X j → E.X j, (∀ n w, w ∈ F n → NZ w ∈ F (n + 1)) ∧
      ∀ z ∈ cyc E (.span {ϖ}) j, app (e * opE t.Z * e) j z - (s' • app K j z + NZ z) ∈ boundary₂ E (.span {ϖ}) j := by
    obtain ⟨lZ, hlZT, hvZ, hθZ⟩ := decS _ (t.span t.Z t.Z.2)
    dsimp only at hvZ hθZ
    refine ⟨∑ a ∈ lZ.support, ls (lZ a) * f (t.θ₀ a), ?_,
      fun z => ∑ a ∈ lZ.support, ls (lZ a) • app (e * opE (t.lift a) * e - f (t.θ₀ a) • K) j z, ?_, ?_⟩
    · rw [← ker, RingHom.mem_ker, map_sub, map_sum]
      simp only [map_mul, hls, sec]
      rw [← hθZ, hZ, sub_self]
    · intro n w hw
      exact AddSubgroup.sum_mem _ fun a ha => ms _ (m1 (cst1 a (hlZT a ha)) hw)
    · intro z hz
      have rsum : IsPolynomiallyRealised π t.v opE (a' * (b' * t.v t.Z * a') * b') (∑ a ∈ lZ.support, ls (lZ a) • (e * opE (t.lift a) * e)) := by
        have hMZ : a' * (b' * t.v t.Z * a') * b' =
            ∑ a ∈ lZ.support, a' * (π (ls (lZ a)) • (b' * t.v (t.lift a) * a')) * b' := by
          simp only [hvZ, hls, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [hMZ]
        exact IsPolynomiallyRealised.sum fun a _ => isPolynomiallyRealised_compress_smul (ls (lZ a)) (cmW (t.lift a))
      have D1 := faith_rel t faith (cmW t.Z) rsum hz
      have e2 : app (∑ a ∈ lZ.support, ls (lZ a) • (e * opE (t.lift a) * e)) j z =
          (∑ a ∈ lZ.support, ls (lZ a) * f (t.θ₀ a)) • app K j z +
            ∑ a ∈ lZ.support, ls (lZ a) • app (e * opE (t.lift a) * e - f (t.θ₀ a) • K) j z := by
        rw [app_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [app_smul, app_sub, app_smul, smul_sub, smul_smul]
        abel
      rwa [e2] at D1
  have DL : ∀ μ ∈ t.own, ∃ αμ : A, π αμ = t.θ μ * evalLetters id t.θ t.ℓ ∧ ∃ N : E.X j → E.X j,
      (∀ n w, w ∈ F n → N w ∈ F (n + 1)) ∧ ∀ z ∈ cyc E (.span {ϖ}) j,
        app (e * opE μ * ℓE * e) j z - (αμ • app (K ^ 2) j z + N z) ∈ boundary₂ E (.span {ϖ}) j := by
    intro μ hμ
    obtain ⟨l1, hl1T, hv1, hθ1⟩ := decS _ (t.span μ hμ)
    dsimp only at hv1 hθ1
    refine ⟨∑ a ∈ l1.support, ∑ a2 ∈ l2.support, ls (l1 a) * ls (l2 a2) * f (t.θ₀ a * t.θ₀ a2), ?_,
      fun z => ∑ a ∈ l1.support, ∑ a2 ∈ l2.support, (ls (l1 a) * ls (l2 a2)) •
        app (e * opE (t.lift a) * opE (t.lift a2) * e - f (t.θ₀ a * t.θ₀ a2) • K ^ 2) j z, ?_, ?_⟩
    · simp only [map_sum, map_mul, hls, sec]
      rw [hθ1, hθℓ, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a2 _ => ?_
      ring
    · intro n w hw
      exact AddSubgroup.sum_mem _ fun a ha => AddSubgroup.sum_mem _ fun a2 ha2 =>
        ms _ (m1 (cst2 a (hl1T a ha) a2 (hl2T a2 ha2)) hw)
    · intro z hz
      have hN : IsPolynomiallyRealised π t.v opE (a' * b' * (t.v μ * evalLetters id t.v t.ℓ) * (a' * b')) (e * opE μ * ℓE * e) := by
        rw [hℓE]
        have h1 := ((cmE'.mul (IsPolynomiallyRealised.gen μ)).mul (IsPolynomiallyRealised.evalLinear_realised sec t.ℓ)).mul cmE'
        simpa only [Matrix.mul_assoc] using h1
      have rsum : IsPolynomiallyRealised π t.v opE (a' * b' * (t.v μ * evalLetters id t.v t.ℓ) * (a' * b'))
          (∑ a ∈ l1.support, ∑ a2 ∈ l2.support, (ls (l1 a) * ls (l2 a2)) • (e * opE (t.lift a) * opE (t.lift a2) * e)) := by
        have hM : a' * b' * (t.v μ * evalLetters id t.v t.ℓ) * (a' * b') = ∑ a ∈ l1.support, ∑ a2 ∈ l2.support,
            a' * (π (ls (l1 a) * ls (l2 a2)) • (b' * (t.v (t.lift a) * t.v (t.lift a2)) * a')) * b' := by
          rw [hv1, hvℓ, Finset.sum_mul_sum]
          simp only [Matrix.mul_sum, Matrix.sum_mul, smul_mul_smul_comm, Matrix.mul_smul, Matrix.smul_mul, map_mul, hls,
            Matrix.mul_assoc]
        rw [hM]
        exact IsPolynomiallyRealised.sum fun a _ => IsPolynomiallyRealised.sum fun a2 _ => isPolynomiallyRealised_compress_smul _ (cmW2 (t.lift a) (t.lift a2))
      have D1 := faith_rel t faith hN rsum hz
      have e2 : app (∑ a ∈ l1.support, ∑ a2 ∈ l2.support,
          (ls (l1 a) * ls (l2 a2)) • (e * opE (t.lift a) * opE (t.lift a2) * e)) j z =
          (∑ a ∈ l1.support, ∑ a2 ∈ l2.support, ls (l1 a) * ls (l2 a2) * f (t.θ₀ a * t.θ₀ a2)) • app (K ^ 2) j z +
          ∑ a ∈ l1.support, ∑ a2 ∈ l2.support, (ls (l1 a) * ls (l2 a2)) •
            app (e * opE (t.lift a) * opE (t.lift a2) * e - f (t.θ₀ a * t.θ₀ a2) • K ^ 2) j z := by
        rw [app_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [app_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [app_smul, app_sub, app_smul, smul_sub, smul_smul]
        abel
      rwa [e2] at D1
  obtain ⟨s', hs', NZ, hNZ, hDZ⟩ := DZ
  obtain ⟨αA, hαA, NA, hNA, hDA⟩ := DL t.Za t.Za.2
  obtain ⟨αS, hαS, NS, hNS, hDS⟩ := DL t.Zσ t.Zσ.2
  obtain ⟨uσ, huσ⟩ := hZσ
  have uℓ : IsUnit (evalLetters id t.θ t.ℓ) := t.unit
  obtain ⟨uA, huA⟩ : ∃ uA : Oˣ, (uA : O) = t.θ t.Za * evalLetters id t.θ t.ℓ := ⟨hZa.unit * uℓ.unit, by simp⟩
  obtain ⟨uμ, huμ⟩ : ∃ uμ : Oˣ, (uμ : O) = ↑uσ⁻¹ * ↑uA⁻¹ * evalLetters id t.θ t.ℓ := ⟨uσ⁻¹ * uA⁻¹ * uℓ.unit, by simp⟩
  obtain ⟨αi, hαi'⟩ : ∃ αi : A, αi = ls ↑uA⁻¹ := ⟨_, rfl⟩
  obtain ⟨mu, hmu⟩ : ∃ mu : A, mu = ls ↑uμ := ⟨_, rfl⟩
  obtain ⟨mu', hmu'⟩ : ∃ mu' : A, mu' = ls ↑uμ⁻¹ := ⟨_, rfl⟩
  have hαi : αA * αi - 1 ∈ Ideal.span {ϖ} := by
    rw [← ker, RingHom.mem_ker, map_sub, map_mul, hαi', hls, hαA, map_one, ← huA, Units.mul_inv, sub_self]
  have hθσ : t.θ t.Zσ = π γ * ↑uσ⁻¹ := by rw [← huσ, mul_assoc, Units.mul_inv, mul_one]
  have hμ : αi * αS - γ * mu ∈ Ideal.span {ϖ} := by
    rw [← ker, RingHom.mem_ker, map_sub, map_mul, map_mul, hαi', hmu, hls, hls, hαS, hθσ, huμ]
    ring
  have hμμ : mu * mu' - 1 ∈ Ideal.span {ϖ} := by
    rw [← ker, RingHom.mem_ker, map_sub, map_mul, hmu, hmu', hls, hls, Units.mul_inv, map_one, sub_self]
  have hμμ' : mu' * mu - 1 ∈ Ideal.span {ϖ} := by rw [mul_comm]; exact hμμ
  have hαS2 : αS - αA * (αi * αS) ∈ Ideal.span {ϖ} := by
    have h1 : αS - αA * (αi * αS) = -((αA * αi - 1) * αS) := by ring
    rw [h1]; exact neg_mem (Ideal.mul_mem_right _ _ hαi)
  obtain ⟨P, hP⟩ : ∃ P : E.X j → E.X j, P = fun z => z - σ j (s • z) := ⟨_, rfl⟩
  have Padd : ∀ z w, P (z + w) = P z + P w := by intro z w; simp only [hP, smul_add, map_add]; abel
  have Psub : ∀ z w, P (z - w) = P z - P w := by intro z w; simp only [hP, smul_sub, map_sub]; abel
  have P0 : P 0 = 0 := by simp [hP]
  have PP : ∀ z, P (P z) = P z := by intro z; simp only [hP, smul_sub, right, sub_self, map_zero, sub_zero]
  have Pσ : ∀ z, P (σ j z) = 0 := by intro z; simp only [hP, right, sub_self]
  have sP : ∀ z, s • P z = 0 := by intro z; simp only [hP, smul_sub, right, sub_self]
  have eC : ∀ z, σ j (app e j z) = app e j (σ j z) := cE j
  have eCτ : ∀ z, τ j (app e j z) = app e j (τ j z) := cEτ j
  have eP : ∀ z, app e j (P z) = P (app e j z) := by intro z; simp only [hP, map_sub, ← eC, map_smul]
  have τP : ∀ z, τ j (P z) = P (τ j z) := by intro z; simp only [hP, map_sub, ← στ, τs]
  have Pγ : ∀ z, P (γ • z) = γ • P z := by intro z; simp only [hP, smul_sub, smul_comm s γ, σγ]
  have bσ : ∀ {z : E.X j}, z ∈ boundary₂ E (.span {ϖ}) j → σ j z ∈ boundary₂ E (.span {ϖ}) j := fun hz => apply_mem_boundaries_of_isCh_map_smul σch σϖ hz
  have bτ : ∀ {z : E.X j}, z ∈ boundary₂ E (.span {ϖ}) j → τ j z ∈ boundary₂ E (.span {ϖ}) j := fun hz => apply_mem_boundaries_of_isCh_map_smul τch τϖ hz
  have bs : ∀ (c : A) {z : E.X j}, z ∈ boundary₂ E (.span {ϖ}) j → c • z ∈ boundary₂ E (.span {ϖ}) j :=
    fun c {_} hz => Submodule.smul_mem _ _ hz
  have bP : ∀ {z : E.X j}, z ∈ boundary₂ E (.span {ϖ}) j → P z ∈ boundary₂ E (.span {ϖ}) j := fun hz => by
    rw [hP]; exact sub_mem hz (bσ (bs s hz))
  have bϖ : ∀ {c : A}, c ∈ Ideal.span {ϖ} → ∀ z : E.X j, c • z ∈ boundary₂ E (.span {ϖ}) j :=
    fun hc z => mem_boundaries_of_mem_ideal_smul (ideal_smul_mem hc z)
  have cP : ∀ {z : E.X j}, z ∈ cyc E (.span {ϖ}) j → P z ∈ cyc E (.span {ϖ}) j := fun hz => by
    rw [hP]; exact sub_mem hz (sig_cyc σch σϖ (Submodule.smul_mem _ _ hz))
  have eT : ∀ {T : End E} {n : ℕ}, IsBandConstant t π opE a' b' σ τ n T → ∀ {z : E.X j}, z ∈ cyc E (.span {ϖ}) j →
      app e j (app T j z) - app T j z ∈ boundary₂ E (.span {ϖ}) j := by
    intro T n hT z hz
    obtain ⟨-, -, X, -, hX⟩ := hT
    have h1 := isPolynomiallyRealised_compress_mul hba' cmE hX
    rw [Matrix.one_mul] at h1
    exact faith_rel t faith h1 hX hz
  have eidem : ∀ {z : E.X j}, z ∈ cyc E (.span {ϖ}) j → app e j (app e j z) - app e j z ∈ boundary₂ E (.span {ϖ}) j :=
    fun hz => eT cstE hz
  have mσ : ∀ {n : ℕ} {z : E.X j}, z ∈ F n → σ j z ∈ F n := fun hz => sigma_mem_bandFiltration t π opE a' b' σ τ ϖ j σch σϖ hz
  have mτ : ∀ {n : ℕ} {z : E.X j}, z ∈ F n → τ j z ∈ F n := fun hz => tau_mem_bandFiltration t π opE a' b' σ τ ϖ j τch τϖ hz
  have mP : ∀ {n : ℕ} {z : E.X j}, z ∈ F n → P z ∈ F n := fun hz => by rw [hP]; exact sub_mem hz (mσ (ms s hz))
  have fcyc : ∀ {n : ℕ} {z : E.X j}, z ∈ F n → z ∈ cyc E (.span {ϖ}) j := fun hz => mem_cycles_of_mem_bandFiltration t π opE a' b' σ τ ϖ j hz
  have eτe : ∀ {w : E.X j}, w ∈ cyc E (.span {ϖ}) j →
      app e j (P (τ j (app e j (P w)))) - τ j (app e j (P w)) ∈ boundary₂ E (.span {ϖ}) j := by
    intro w hw
    have h1 : app e j (P (τ j (app e j (P w)))) - τ j (app e j (P w)) =
        τ j (app e j (app e j (P w)) - app e j (P w)) := by
      rw [← τP, ← eP, PP, ← eCτ, map_sub]
    rw [h1]; exact bτ (eidem (cP hw))
  let C : ℕ → Prop := fun n => ∀ t0 g h : E.X j, t0 ∈ F n → g ∈ F n → h ∈ F n →
      app e j g - g ∈ boundary₂ E (.span {ϖ}) j → app e j h - h ∈ boundary₂ E (.span {ϖ}) j →
      ∃ x xs : E.X j, x ∈ F n ∧ xs ∈ F n ∧ app e j x - x ∈ boundary₂ E (.span {ϖ}) j ∧ app e j xs - xs ∈ boundary₂ E (.span {ϖ}) j ∧
        app (e * opE t.Z) j x - h ∈ boundary₂ E (.span {ϖ}) j ∧
        app (e * opE t.Za * ℓE) j xs + app (e * opE t.Zσ * ℓE) j x - g ∈ boundary₂ E (.span {ϖ}) j ∧
        τ j (app e j (P xs)) - τ j (app e j (P t0)) ∈ boundary₂ E (.span {ϖ}) j
  have base : ∀ n, m ≤ n → C n := by
    intro n hn t0 g h ht hg hh _ _
    have top : ∀ {z : E.X j}, z ∈ F n → z ∈ boundary₂ E (.span {ϖ}) j := fun hz =>
      mem_boundaries_of_mem_bandFiltration_top t π opE a' b' σ τ ϖ j faith (bandFiltration_antitone t π opE a' b' σ τ ϖ j hn hz)
    refine ⟨0, 0, zero_mem _, zero_mem _, by simp, by simp, ?_, ?_, ?_⟩
    · simpa using neg_mem (top hh)
    · simpa using neg_mem (top hg)
    · rw [P0]; simpa using neg_mem (bτ (app_mem_boundaries e (bP (top ht))))
  have step : ∀ n, C (n + 1) → C n := by
    intro n ih t0 g h ht hg hh heg heh
    obtain ⟨q, hq⟩ : ∃ q, q = τ j (app e j (P (αi • app (K ^ (2 * (p - 2))) j g))) - τ j (app e j (P t0)) := ⟨_, rfl⟩
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = mu' • (app e j (P q) + σ j (app (K ^ (p - 2)) j (mu • h))) := ⟨_, rfl⟩
    obtain ⟨xs₀, hxs₀⟩ : ∃ xs₀, xs₀ = αi • app (K ^ (2 * (p - 2))) j g - (αi * αS) • x₀ := ⟨_, rfl⟩
    have mq : q ∈ F n := by
      rw [hq]; exact sub_mem (mτ (m0 cstE (mP (ms _ (m0 cstKi hg))))) (mτ (m0 cstE (mP ht)))
    have mx₀ : x₀ ∈ F n := by rw [hx₀]; exact ms _ (add_mem (m0 cstE (mP mq)) (mσ (m0 cstKp (ms _ hh))))
    have mxs₀ : xs₀ ∈ F n := by rw [hxs₀]; exact sub_mem (ms _ (m0 cstKi hg)) (ms _ mx₀)
    have cx₀ := fcyc mx₀
    have cxs₀ := fcyc mxs₀
    have ex₀ : app e j x₀ - x₀ ∈ boundary₂ E (.span {ϖ}) j := by
      have h1 : app e j x₀ - x₀ = mu' • ((app e j (app e j (P q)) - app e j (P q)) +
          σ j (app e j (app (K ^ (p - 2)) j (mu • h)) - app (K ^ (p - 2)) j (mu • h))) := by
        rw [hx₀]; simp only [map_smul, map_add, map_sub, ← eC, smul_sub, smul_add]; abel
      rw [h1]
      exact bs _ (add_mem (eidem (cP (fcyc mq))) (bσ (eT cstKp (fcyc (ms _ hh)))))
    have exs₀ : app e j xs₀ - xs₀ ∈ boundary₂ E (.span {ϖ}) j := by
      have h1 : app e j xs₀ - xs₀ = αi • (app e j (app (K ^ (2 * (p - 2))) j g) - app (K ^ (2 * (p - 2))) j g) -
          (αi * αS) • (app e j x₀ - x₀) := by
        rw [hxs₀]; simp only [map_sub, map_smul, smul_sub]; abel
      rw [h1]; exact sub_mem (bs _ (eT cstKi (fcyc hg))) (bs _ ex₀)
    have hsK : s • app K j x₀ = (mu' * mu) • app (K * K ^ (p - 2)) j h := by
      have h1 : s • x₀ = mu' • app (K ^ (p - 2)) j (mu • h) := by
        rw [hx₀, smul_comm, smul_add, ← map_smul (app e j), sP, map_zero, zero_add, right]
      rw [← map_smul, h1, map_smul, map_smul, map_smul, mul_smul]
      rfl
    have hh' : app (e * opE t.Z) j x₀ - h ∈ F (n + 1) := by
      have key : app (e * opE t.Z) j x₀ - h = (app (e * opE t.Z) j x₀ - app (e * opE t.Z * e) j x₀) +
          (app (e * opE t.Z * e) j x₀ - (s' • app K j x₀ + NZ x₀)) + (s' - s) • app K j x₀ + NZ x₀ +
          (mu' * mu - 1) • app (K * K ^ (p - 2)) j h + app (K * K ^ (p - 2) - e) j h + (app e j h - h) := by
        rw [sub_smul, sub_smul, one_smul, app_sub, ← hsK]; abel
      rw [key]
      refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (bF ?_) (bF (hDZ _ cx₀))) (bF (bϖ hs' _)))
        (hNZ n _ mx₀)) (bF (bϖ hμμ' _))) (m1 cstD1 hh)) (bF heh)
      have h1 : app (e * opE t.Z) j x₀ - app (e * opE t.Z * e) j x₀ = app (e * opE t.Z) j (x₀ - app e j x₀) := by
        rw [map_sub]; rfl
      rw [h1]; exact app_mem_boundaries _ (by simpa using neg_mem ex₀)
    have hg' : app (e * opE t.Za * ℓE) j xs₀ + app (e * opE t.Zσ * ℓE) j x₀ - g ∈ F (n + 1) := by
      have hαK : αA • app (K ^ 2) j xs₀ = (αA * αi) • app (K ^ 2 * K ^ (2 * (p - 2))) j g -
          (αA * (αi * αS)) • app (K ^ 2) j x₀ := by
        rw [hxs₀, map_sub, map_smul, map_smul, smul_sub, smul_smul, smul_smul]; rfl
      have key : app (e * opE t.Za * ℓE) j xs₀ + app (e * opE t.Zσ * ℓE) j x₀ - g =
          (app (e * opE t.Za * ℓE) j xs₀ - app (e * opE t.Za * ℓE * e) j xs₀) +
          (app (e * opE t.Za * ℓE * e) j xs₀ - (αA • app (K ^ 2) j xs₀ + NA xs₀)) +
          (app (e * opE t.Zσ * ℓE) j x₀ - app (e * opE t.Zσ * ℓE * e) j x₀) +
          (app (e * opE t.Zσ * ℓE * e) j x₀ - (αS • app (K ^ 2) j x₀ + NS x₀)) + NA xs₀ + NS x₀ +
          (αA * αi - 1) • app (K ^ 2 * K ^ (2 * (p - 2))) j g + (αS - αA * (αi * αS)) • app (K ^ 2) j x₀ +
          app (K ^ 2 * K ^ (2 * (p - 2)) - e) j g + (app e j g - g) := by
        rw [sub_smul, sub_smul, one_smul, app_sub, hαK]; abel
      rw [key]
      have h1 : app (e * opE t.Za * ℓE) j xs₀ - app (e * opE t.Za * ℓE * e) j xs₀ =
          app (e * opE t.Za * ℓE) j (xs₀ - app e j xs₀) := by rw [map_sub]; rfl
      have h2 : app (e * opE t.Zσ * ℓE) j x₀ - app (e * opE t.Zσ * ℓE * e) j x₀ =
          app (e * opE t.Zσ * ℓE) j (x₀ - app e j x₀) := by rw [map_sub]; rfl
      rw [h1, h2]
      exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
        (bF (app_mem_boundaries _ (by simpa using neg_mem exs₀))) (bF (hDA _ cxs₀))) (bF (app_mem_boundaries _ (by simpa using neg_mem ex₀))))
        (bF (hDS _ cx₀))) (hNA n _ mxs₀)) (hNS n _ mx₀)) (bF (bϖ hαi _))) (bF (bϖ hαS2 _))) (m1 cstD2 hg)) (bF heg)
    have T0 : τ j (app e j (P xs₀)) - τ j (app e j (P t0)) ∈ boundary₂ E (.span {ϖ}) j := by
      have s2 : τ j (app e j (P ((γ * mu) • x₀))) = app e j (P (mu • x₀)) := by
        rw [mul_smul, Pγ, map_smul, left]
      have d1 : τ j (app e j (P ((αi * αS) • x₀))) - τ j (app e j (P ((γ * mu) • x₀))) =
          τ j (app e j (P ((αi * αS - γ * mu) • x₀))) := by
        rw [sub_smul, Psub, map_sub, map_sub]
      have d3 : app e j (P (mu • x₀)) - app e j (P q) = app e j (P ((mu * mu' - 1) • (app e j (P q) +
          σ j (app (K ^ (p - 2)) j (mu • h))))) + (app e j (app e j (P q)) - app e j (P q)) := by
        rw [hx₀, smul_smul, sub_smul, one_smul, Psub, map_sub, Padd, Pσ, add_zero, ← eP, PP]; abel
      have hA : τ j (app e j (P ((αi * αS) • x₀))) - app e j (P q) ∈ boundary₂ E (.span {ϖ}) j := by
        have key : τ j (app e j (P ((αi * αS) • x₀))) - app e j (P q) =
            (τ j (app e j (P ((αi * αS) • x₀))) - τ j (app e j (P ((γ * mu) • x₀)))) +
            (app e j (P (mu • x₀)) - app e j (P q)) := by rw [s2]; abel
        rw [key, d1, d3]
        exact add_mem (bτ (app_mem_boundaries e (bP (bϖ hμ _)))) (add_mem (app_mem_boundaries e (bP (bϖ hμμ _))) (eidem (cP (fcyc mq))))
      have hB : app e j (P q) - (τ j (app e j (P (αi • app (K ^ (2 * (p - 2))) j g))) - τ j (app e j (P t0))) ∈
          boundary₂ E (.span {ϖ}) j := by
        have key : app e j (P q) - (τ j (app e j (P (αi • app (K ^ (2 * (p - 2))) j g))) - τ j (app e j (P t0))) =
            (app e j (P (τ j (app e j (P (αi • app (K ^ (2 * (p - 2))) j g))))) -
              τ j (app e j (P (αi • app (K ^ (2 * (p - 2))) j g)))) -
            (app e j (P (τ j (app e j (P t0)))) - τ j (app e j (P t0))) := by
          rw [hq, Psub, map_sub]; abel
        rw [key]
        exact sub_mem (eτe (Submodule.smul_mem _ _ (app_cyc _ (fcyc hg)))) (eτe (fcyc ht))
      have key : τ j (app e j (P xs₀)) - τ j (app e j (P t0)) =
          -(τ j (app e j (P ((αi * αS) • x₀))) - app e j (P q)) -
          (app e j (P q) - (τ j (app e j (P (αi • app (K ^ (2 * (p - 2))) j g))) - τ j (app e j (P t0)))) := by
        rw [hxs₀, Psub, map_sub, map_sub]; abel
      rw [key]; exact sub_mem (neg_mem hA) hB
    have egg : app e j (g - (app (e * opE t.Za * ℓE) j xs₀ + app (e * opE t.Zσ * ℓE) j x₀)) -
        (g - (app (e * opE t.Za * ℓE) j xs₀ + app (e * opE t.Zσ * ℓE) j x₀)) ∈ boundary₂ E (.span {ϖ}) j := by
      have h1 : app e j (g - (app (e * opE t.Za * ℓE) j xs₀ + app (e * opE t.Zσ * ℓE) j x₀)) -
          (g - (app (e * opE t.Za * ℓE) j xs₀ + app (e * opE t.Zσ * ℓE) j x₀)) = (app e j g - g) -
          (app e j (app e j (app (opE t.Za) j (app ℓE j xs₀))) - app e j (app (opE t.Za) j (app ℓE j xs₀))) -
          (app e j (app e j (app (opE t.Zσ) j (app ℓE j x₀))) - app e j (app (opE t.Zσ) j (app ℓE j x₀))) := by
        simp only [map_sub, map_add, app_mul]; abel
      rw [h1]
      exact sub_mem (sub_mem heg (eidem (app_cyc _ (app_cyc _ cxs₀)))) (eidem (app_cyc _ (app_cyc _ cx₀)))
    have ehh : app e j (h - app (e * opE t.Z) j x₀) - (h - app (e * opE t.Z) j x₀) ∈ boundary₂ E (.span {ϖ}) j := by
      have h1 : app e j (h - app (e * opE t.Z) j x₀) - (h - app (e * opE t.Z) j x₀) =
          (app e j h - h) - (app e j (app e j (app (opE t.Z) j x₀)) - app e j (app (opE t.Z) j x₀)) := by
        simp only [map_sub, app_mul]; abel
      rw [h1]; exact sub_mem heh (eidem (app_cyc _ cx₀))
    have mg' : g - (app (e * opE t.Za * ℓE) j xs₀ + app (e * opE t.Zσ * ℓE) j x₀) ∈ F (n + 1) := by
      rw [← neg_sub]; exact neg_mem hg'
    have mh' : h - app (e * opE t.Z) j x₀ ∈ F (n + 1) := by rw [← neg_sub]; exact neg_mem hh'
    obtain ⟨x₁, xs₁, mx₁, mxs₁, ex₁, exs₁, hZ₁, hR₁, hT₁⟩ := ih 0 _ _ (zero_mem _) mg' mh' egg ehh
    have anti : ∀ {z : E.X j}, z ∈ F (n + 1) → z ∈ F n := fun hz =>
      bandFiltration_antitone t π opE a' b' σ τ ϖ j (Nat.le_succ n) hz
    refine ⟨x₀ + x₁, xs₀ + xs₁, add_mem mx₀ (anti mx₁), add_mem mxs₀ (anti mxs₁), ?_, ?_, ?_, ?_, ?_⟩
    · rw [map_add, add_sub_add_comm]; exact add_mem ex₀ ex₁
    · rw [map_add, add_sub_add_comm]; exact add_mem exs₀ exs₁
    · have key : app (e * opE t.Z) j (x₀ + x₁) - h = app (e * opE t.Z) j x₁ - (h - app (e * opE t.Z) j x₀) := by
        rw [map_add]; abel
      rw [key]; exact hZ₁
    · have key : app (e * opE t.Za * ℓE) j (xs₀ + xs₁) + app (e * opE t.Zσ * ℓE) j (x₀ + x₁) - g =
          app (e * opE t.Za * ℓE) j xs₁ + app (e * opE t.Zσ * ℓE) j x₁ -
            (g - (app (e * opE t.Za * ℓE) j xs₀ + app (e * opE t.Zσ * ℓE) j x₀)) := by
        rw [map_add, map_add]; abel
      rw [key]; exact hR₁
    · have key : τ j (app e j (P (xs₀ + xs₁))) - τ j (app e j (P t0)) =
          (τ j (app e j (P xs₀)) - τ j (app e j (P t0))) + (τ j (app e j (P xs₁)) - τ j (app e j (P 0))) := by
        rw [Padd, map_add, map_add, P0, map_zero, map_zero]; abel
      rw [key]; exact add_mem T0 hT₁
  have claim : ∀ kk n, m ≤ n + kk → C n := by
    intro kk
    induction kk with
    | zero => intro n hn; exact base n (by omega)
    | succ kk ihk =>
      intro n hn
      by_cases hmn : m ≤ n
      · exact base n hmn
      · exact step n (ihk (n + 1) (by omega))
  obtain ⟨x, xs, mx, _, ex, exs, hZx, hRx, hTx⟩ := claim m 0 (by omega) (app e j v) 0 0
    (app_mem_bandFiltration t π opE a' b' σ τ ϖ j cstE hv) (zero_mem _) (zero_mem _) (by simp) (by simp)
  refine ⟨x, fcyc mx, ex, by simpa using hZx, ?_⟩
  intro x' hx' hex' hR'
  obtain ⟨l1, hl1T, hv1, hθ1⟩ := decS _ (t.span t.Za t.Za.2)
  dsimp only at hv1 hθ1
  have hMU : IsUnit (b' * (t.v t.Za * evalLetters id t.v t.ℓ) * a') := by
    have hM : b' * (t.v t.Za * evalLetters id t.v t.ℓ) * a' =
        ∑ a ∈ l1.support, ∑ a2 ∈ l2.support, (l1 a * l2 a2) • (b' * (t.v (t.lift a) * t.v (t.lift a2)) * a') := by
      rw [hv1, hvℓ, Finset.sum_mul_sum]
      simp only [Matrix.mul_sum, Matrix.sum_mul, smul_mul_smul_comm, Matrix.mul_smul, Matrix.smul_mul]
    rw [hM]
    refine isUpperTriangularWithDiagonal_unit (isUpperTriangularWithDiagonal_sum _ _ _ fun a ha => isUpperTriangularWithDiagonal_sum _ _ _ fun a2 ha2 =>
      isUpperTriangularWithDiagonal_smul _ (utL2 a (hl1T a ha) a2 (hl2T a2 ha2))) fun i => ?_
    have hd : (∑ a ∈ l1.support, ∑ a2 ∈ l2.support, (l1 a * l2 a2) •
        fun i => algebraMap k O (ζ i ^ 2 * (t.θ₀ a * t.θ₀ a2))) i =
        algebraMap k O (ζ i) ^ 2 * (t.θ t.Za * evalLetters id t.θ t.ℓ) := by
      rw [hθ1, hθℓ, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow]
      ring
    rw [hd]
    refine IsUnit.mul (IsUnit.pow _ ?_) (by rw [← huA]; exact uA.isUnit)
    refine (isUnit_iff_ne_zero.2 fun h0 => ?_).map (algebraMap k O)
    have h1 := hζi i
    rw [h0, zero_pow (by omega)] at h1
    exact zero_ne_one h1
  have hNa : IsPolynomiallyRealised π t.v opE (a' * b' * (t.v t.Za * evalLetters id t.v t.ℓ) * (a' * b')) (e * opE t.Za * ℓE * e) := by
    rw [hℓE]
    have h1 := ((cmE'.mul (IsPolynomiallyRealised.gen (t.Za : ι))).mul (IsPolynomiallyRealised.evalLinear_realised sec t.ℓ)).mul cmE'
    simpa only [Matrix.mul_assoc] using h1
  obtain ⟨Y, zW, hY, hY1, -⟩ := IsPolynomiallyRealised.corner (fun o => ⟨ls o, hls o⟩) hba' cmE' hNa hMU
  have hd : x' - xs ∈ boundary₂ E (.span {ϖ}) j := by
    have cd : x' - xs ∈ cyc E (.span {ϖ}) j := sub_mem hx' (fcyc ‹xs ∈ F 0›)
    have ed : app e j (x' - xs) - (x' - xs) ∈ boundary₂ E (.span {ϖ}) j := by
      rw [map_sub, sub_sub_sub_comm]; exact sub_mem hex' exs
    have zd : app (e * opE t.Za * ℓE) j (x' - xs) ∈ boundary₂ E (.span {ϖ}) j := by
      have key : app (e * opE t.Za * ℓE) j (x' - xs) = (app (e * opE t.Za * ℓE) j x' + app (e * opE t.Zσ * ℓE) j x) -
          (app (e * opE t.Za * ℓE) j xs + app (e * opE t.Zσ * ℓE) j x - 0) := by rw [map_sub]; abel
      rw [key]; exact sub_mem hR' hRx
    have zed : app (e * opE t.Za * ℓE * e) j (x' - xs) ∈ boundary₂ E (.span {ϖ}) j := by
      have key : app (e * opE t.Za * ℓE * e) j (x' - xs) =
          app (e * opE t.Za * ℓE) j (app e j (x' - xs) - (x' - xs)) + app (e * opE t.Za * ℓE) j (x' - xs) := by
        rw [map_sub (app (e * opE t.Za * ℓE) j) (app e j (x' - xs)), sub_add_cancel]; rfl
      rw [key]; exact add_mem (app_mem_boundaries _ ed) zd
    have h1 := hY.mul hNa
    rw [hY1] at h1
    have h2 := faith_rel t faith h1 cmE' cd
    have h3 : app e j (x' - xs) ∈ boundary₂ E (.span {ϖ}) j := by
      have key : app e j (x' - xs) = app (zW * (e * opE t.Za * ℓE * e)) j (x' - xs) -
          (app (zW * (e * opE t.Za * ℓE * e)) j (x' - xs) - app e j (x' - xs)) := by abel
      rw [key]; exact sub_mem (app_mem_boundaries zW zed) h2
    have key : x' - xs = app e j (x' - xs) - (app e j (x' - xs) - (x' - xs)) := by abel
    rw [key]; exact sub_mem h3 ed
  have hfin : app e j (γ • τ j ((x' - v) - σ j (s • (x' - v)))) =
      app e j (γ • τ j (P (x' - xs))) + γ • (τ j (app e j (P xs)) - τ j (app e j (P (app e j v)))) +
        γ • τ j (app e j (app e j (P v)) - app e j (P v)) := by
    have hPv : (x' - v) - σ j (s • (x' - v)) = P (x' - xs) + P xs - P v := by
      rw [← Padd, sub_add_cancel, ← Psub, hP]
    rw [hPv]
    simp only [map_add, map_sub, map_smul, smul_add, smul_sub, ← eCτ, ← eP]
    abel
  rw [hfin]
  exact add_mem (add_mem (app_mem_boundaries e (bs γ (bτ (bP hd)))) (bs γ hTx)) (bs γ (bτ (eidem (cP hv))))


theorem res_surj (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    (odd : 2 < p) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar) (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E)))
    {s γ : A} {σ τ : DegreewiseAddEnd Y.E}
    (ch : σ.IsChainEndomorphism ∧ τ.IsChainEndomorphism) (right : ∀ i v, s • σ i v = v) (left : ∀ i v, τ i (γ • v) = v) (comm : Commute σ τ)
    (lin : σ.Lin γ ∧ τ.Lin s)
    (const : ∀ g ∈ Set.range (fun ν => (op (t.lift ν)).E) ∪ (· • 1) '' insert ϖ (Set.range f),
      Commute σ (DegreewiseAddEnd.of g) ∧ Commute τ (DegreewiseAddEnd.of g)) (h : t.Zero (π s) (π γ)) :
    ∀ j, ∀ v ∈ cyc Y.E (.span {ϖ}) j, ∃ x ∈ cyc Y.E (.span {ϖ}) j,
      app (evalWords f (fun ν => (op (t.lift ν)).E) t.e) j x - x ∈ boundary₂ Y.E (.span {ϖ}) j ∧ app ((evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (op t.Z).E) j x ∈ boundary₂ Y.E (.span {ϖ}) j ∧
      app (evalWords f (fun ν => (op (t.lift ν)).E) t.e) j (((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd Y.E)) j (x - v)) ∈ boundary₂ Y.E (.span {ϖ}) j := by
  intro j v hv
  have σl : ∀ ν, RsC σ ((fun ν => (op ν).E) (t.lift ν)) := fun ν i w =>
    DFunLike.congr_fun (congrFun (const _ (Or.inl ⟨ν, rfl⟩)).1.eq i) w
  have σf : ∀ c i (w : Y.E.X i), σ i (f c • w) = f c • σ i w := fun c i w =>
    DFunLike.congr_fun (congrFun (const _ (Or.inr ⟨f c, Or.inr ⟨c, rfl⟩, rfl⟩)).1.eq i) w
  have σϖ : ∀ i (w : Y.E.X i), σ i (ϖ • w) = ϖ • σ i w := fun i w =>
    DFunLike.congr_fun (congrFun (const _ (Or.inr ⟨ϖ, Or.inl rfl, rfl⟩)).1.eq i) w
  obtain ⟨y, hy, hey, hZy⟩ := compression_surjective_mod_boundaries t odd su ker sec faith ch.1 right σl σf σϖ h.Z h.Za j
    (app (evalWords f (fun ν => (op (t.lift ν)).E) t.e * (op t.Z).E) j
      (app (evalWords f (fun ν => (op (t.lift ν)).E) t.e) j v -
        σ j (s • app (evalWords f (fun ν => (op (t.lift ν)).E) t.e) j v)))
    (app_cyc _ (sub_mem (app_cyc _ hv) (sig_cyc ch.1 σϖ (Submodule.smul_mem _ _ (app_cyc _ hv)))))
  obtain ⟨e, he⟩ : ∃ e : End Y.E, e = evalWords f (fun ν => (op (t.lift ν)).E) t.e := ⟨_, rfl⟩
  rw [← he] at hey hZy ⊢
  have cE : RsC σ e := by rw [he]; exact commutesDegreewise_wordPolyEval σl σf t.e
  have eidem : ∀ z ∈ cyc Y.E (.span {ϖ}) j, app e j (app e j z) - app e j z ∈ boundary₂ Y.E (.span {ϖ}) j := by
    intro z hz
    have h1 := IsPolynomiallyRealised.evalWordPoly_realised (π := π) (v := t.v) (E := fun ν => (op ν).E) sec t.lift t.e
    have h2 := h1.mul h1
    rw [idem_mat t] at h2
    rw [he]
    exact faith_rel t faith h2 h1 hz
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = app e j v - σ j (s • app e j v) := ⟨_, rfl⟩
  rw [← hx0] at hZy
  have hev := app_cyc e hv
  have hx0c : x0 ∈ cyc Y.E (.span {ϖ}) j := by
    rw [hx0]; exact sub_mem hev (sig_cyc ch.1 σϖ (Submodule.smul_mem _ _ hev))
  refine ⟨x0 - σ j y, sub_mem hx0c (sig_cyc ch.1 σϖ hy), ?_, ?_, ?_⟩
  · have key1 : app e j (x0 - σ j y) - (x0 - σ j y) = (app e j (app e j v) - app e j v) -
        σ j (s • (app e j (app e j v) - app e j v)) - σ j (app e j y - y) := by
      rw [hx0]
      simp only [map_sub, smul_sub, ← cE j, map_smul]
      abel
    rw [key1]
    exact sub_mem (sub_mem (eidem _ hv) (apply_mem_boundaries_of_isCh_map_smul ch.1 σϖ (Submodule.smul_mem _ _ (eidem _ hv))))
      (apply_mem_boundaries_of_isCh_map_smul ch.1 σϖ hey)
  · have t3 : app (e * (op t.Z).E * e) j (σ j y) = app (e * (op t.Z).E) j (σ j (app e j y)) := by
      rw [cE j y]; rfl
    have key2 : app (e * (op t.Z).E) j (x0 - σ j y) =
        -(app e j (app (e * (op t.Z).E) j x0) - app (e * (op t.Z).E) j x0) -
        (app (e * (op t.Z).E * e) j (σ j y) - app e j (app (e * (op t.Z).E) j x0)) +
        app (e * (op t.Z).E) j (σ j (app e j y - y)) := by
      rw [t3]
      simp only [map_sub]
      abel
    rw [key2]
    exact add_mem (sub_mem (neg_mem (eidem _ (app_cyc _ hx0c))) hZy) (app_mem_boundaries _ (apply_mem_boundaries_of_isCh_map_smul ch.1 σϖ hey))
  · have key3 : ((1 - σ * DegreewiseAddEnd.of (s • 1) : DegreewiseAddEnd Y.E)) j (x0 - σ j y - v) =
        (app e j v - v) - σ j (s • (app e j v - v)) := by
      change (x0 - σ j y - v) - σ j (app (s • (1 : End Y.E)) j (x0 - σ j y - v)) = _
      simp only [app_smul, app_one, hx0, smul_sub, right, map_sub]
      abel
    have key4 : app e j ((app e j v - v) - σ j (s • (app e j v - v))) =
        (app e j (app e j v) - app e j v) - σ j (s • (app e j (app e j v) - app e j v)) := by
      simp only [map_sub, smul_sub, ← cE j, map_smul]
    rw [key3, key4]
    exact sub_mem (eidem _ hv) (apply_mem_boundaries_of_isCh_map_smul ch.1 σϖ (Submodule.smul_mem _ _ (eidem _ hv)))

theorem res_surj_pair (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
    (odd : 2 < p) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar) (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E)))
    {s γ : A} {σ τ : DegreewiseAddEnd Y.E}
    (ch : σ.IsChainEndomorphism ∧ τ.IsChainEndomorphism) (right : ∀ i v, s • σ i v = v) (left : ∀ i v, τ i (γ • v) = v) (comm : Commute σ τ)
    (lin : σ.Lin γ ∧ τ.Lin s)
    (const : ∀ g ∈ Set.range (fun ν => (op (t.lift ν)).E) ∪ (· • 1) '' insert ϖ (Set.range f),
      Commute σ (DegreewiseAddEnd.of g) ∧ Commute τ (DegreewiseAddEnd.of g)) (h : t.Zero (π s) (π γ)) :
    ∀ j, ∀ v ∈ cyc Y.E (.span {ϖ}) j, ∃ x ∈ cyc Y.E (.span {ϖ}) j,
      app (evalWords f (fun ν => (op (t.lift ν)).E) t.e) j x - x ∈ boundary₂ Y.E (.span {ϖ}) j ∧ app ((evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (op t.Z).E) j x ∈ boundary₂ Y.E (.span {ϖ}) j ∧
      ∀ x' ∈ cyc Y.E (.span {ϖ}) j, app (evalWords f (fun ν => (op (t.lift ν)).E) t.e) j x' - x' ∈ boundary₂ Y.E (.span {ϖ}) j →
        app ((evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (op t.Za).E * evalLetters f (fun ν => (op ν).E) t.ℓ) j x' + app ((evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (op t.Zσ).E * evalLetters f (fun ν => (op ν).E) t.ℓ) j x
          ∈ boundary₂ Y.E (.span {ϖ}) j →
        ((DegreewiseAddEnd.of (evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (DegreewiseAddEnd.of (γ • 1) * τ) * (1 - σ * DegreewiseAddEnd.of (s • 1)) : DegreewiseAddEnd Y.E)) j (x' - v) ∈ boundary₂ Y.E (.span {ϖ}) j := by
  intro j v hv
  have σl : ∀ ν, RsC σ ((fun ν => (op ν).E) (t.lift ν)) := fun ν i w =>
    DFunLike.congr_fun (congrFun (const _ (Or.inl ⟨ν, rfl⟩)).1.eq i) w
  have σf : ∀ c i (w : Y.E.X i), σ i (f c • w) = f c • σ i w := fun c i w =>
    DFunLike.congr_fun (congrFun (const _ (Or.inr ⟨f c, Or.inr ⟨c, rfl⟩, rfl⟩)).1.eq i) w
  have σϖ : ∀ i (w : Y.E.X i), σ i (ϖ • w) = ϖ • σ i w := fun i w =>
    DFunLike.congr_fun (congrFun (const _ (Or.inr ⟨ϖ, Or.inl rfl, rfl⟩)).1.eq i) w
  have τl : ∀ ν, RsC τ ((fun ν => (op ν).E) (t.lift ν)) := fun ν i w =>
    DFunLike.congr_fun (congrFun (const _ (Or.inl ⟨ν, rfl⟩)).2.eq i) w
  have τf : ∀ c i (w : Y.E.X i), τ i (f c • w) = f c • τ i w := fun c i w =>
    DFunLike.congr_fun (congrFun (const _ (Or.inr ⟨f c, Or.inr ⟨c, rfl⟩, rfl⟩)).2.eq i) w
  have τϖ : ∀ i (w : Y.E.X i), τ i (ϖ • w) = ϖ • τ i w := fun i w =>
    DFunLike.congr_fun (congrFun (const _ (Or.inr ⟨ϖ, Or.inl rfl, rfl⟩)).2.eq i) w
  have στ : ∀ i (w : Y.E.X i), σ i (τ i w) = τ i (σ i w) := fun i w => DFunLike.congr_fun (congrFun comm.eq i) w
  obtain ⟨x, hx, hex, hZx, hall⟩ := compression_pair_surjective_mod_boundaries t odd su ker sec faith ch.1 ch.2 right left στ lin.1 lin.2
    σl τl σf τf σϖ τϖ h.Z h.Za h.Zσ j v hv
  exact ⟨x, hx, hex, hZx, fun x' hx' hex' hR' => hall x' hx' hex' hR'⟩

end ArtinAllFieldsProofs.PolynomialRealisedMatrices
