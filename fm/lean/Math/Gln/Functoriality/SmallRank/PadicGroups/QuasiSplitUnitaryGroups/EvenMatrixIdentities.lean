import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CompactSubgroupsHaarMeasures
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
variable {A B : Type} [CommRing A] [StarRing A] [CommRing B] [StarRing B] {n : ℕ}
  {ι : Type} [Fintype ι] [DecidableEq ι]
theorem unitaryGroup_ext_mat {S : Matrix ι ι A} {g h : UG S} (e : mat g = mat h) : g = h := Subtype.ext (Units.ext e)
@[simp] theorem mat_mul {S : Matrix ι ι A} (g h : UG S) : mat (g * h) = mat g * mat h := rfl
@[simp] theorem mat_one {S : Matrix ι ι A} : mat (1 : UG S) = 1 := rfl
theorem mat_form {S : Matrix ι ι A} (g : UG S) : mat g * S * (mat g)ᴴ = S := g.2
theorem mat_mul_inv {S : Matrix ι ι A} (g : UG S) : mat g * mat g⁻¹ = 1 := g.1.mul_inv
theorem mat_inv_mul {S : Matrix ι ι A} (g : UG S) : mat g⁻¹ * mat g = 1 := g.1.inv_mul
theorem mat_mkUnitary {S : Matrix ι ι A} (hS g h) : mat (mkU (S := S) hS g h) = g := rfl
theorem mat_mapUnitary {S : Matrix ι ι A} {S' : Matrix ι ι B} (f : A →+* B) (hf hS) (g : UG S) :
    mat (unitaryGroupMap (S' := S') f hf hS g) = (mat g).map f := rfl
theorem mem_unitaryRadical_iff {S : Matrix ι ι A} {wt : ι → ℤ} {g : UG S} : g ∈ unitaryUnipotentRadical S wt ↔ Rad wt (mat g) := mem_unipotentRadicalGL
theorem mapUnitary_mem_unitaryRadical {S : Matrix ι ι A} {S' : Matrix ι ι B} (f : A →+* B) (hf hS) {wt} {g : UG S}
    (h : g ∈ unitaryUnipotentRadical S wt) : unitaryGroupMap (S' := S') f hf hS g ∈ unitaryUnipotentRadical S' wt := mem_unitaryRadical_iff.2 ((mem_unitaryRadical_iff.1 h).map f)
theorem mat_siegelLevi₂ (a : GL (Fin n) A) : mat (mH a) = fromBlocks a.val 0 0 (a⁻¹).valᴴ := rfl
theorem mat_siegelUnipotent₃ (b : Skew n A) : mat (nH b) = fromBlocks 1 b.1 0 1 := rfl
theorem mat_blockSwap : mat (wH n A) = fromBlocks 0 1 1 0 := rfl
theorem skew_star (b : Skew n A) : b.1ᴴ = -b.1 := b.2
theorem evenLevi_injective : Function.Injective (mH : GL (Fin n) A → EvenUnitaryGroup n A) := fun _ _ h =>
  Units.ext (fromBlocks_inj.1 (congrArg mat h)).1
@[simp] theorem siegelUnipotent_zero₄ : nH (0 : Skew n A) = 1 := unitaryGroup_ext_mat (by simp [mat_siegelUnipotent₃])
theorem nH_add (b b' : Skew n A) : nH (b + b') = nH b * nH b' :=
  unitaryGroup_ext_mat (by simp [mat_siegelUnipotent₃, fromBlocks_multiply, add_comm])
theorem evenUnipotent_neg (b : Skew n A) : nH (-b) = (nH b)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← nH_add]; simp)
theorem evenUnipotent_comm (b b' : Skew n A) : nH b * nH b' = nH b' * nH b := by rw [← nH_add, add_comm, nH_add]
theorem evenUnipotent_injective : Function.Injective (nH : Skew n A → EvenUnitaryGroup n A) := fun _ _ h =>
  Subtype.ext (fromBlocks_inj.1 (congrArg mat h)).2.1
def skC (a : Matrix (Fin n) (Fin n) A) (b : Skew n A) : Skew n A := ⟨a * b.1 * aᴴ, by
  show (a * b.1 * aᴴ)ᴴ = _
  simp [conjTranspose_mul, skew_star, Matrix.mul_assoc]⟩
@[simp] theorem skewCongruence_val (a : Matrix (Fin n) (Fin n) A) (b : Skew n A) : (skC a b).1 = a * b.1 * aᴴ := rfl
theorem skewCongruence_skewCongruence (a a' : Matrix (Fin n) (Fin n) A) (b : Skew n A) :
    skC a (skC a' b) = skC (a * a') b := Subtype.ext (by simp [Matrix.mul_assoc])
@[simp] theorem skewCongruence_one (b : Skew n A) : skC 1 b = b := Subtype.ext (by simp)
theorem skewCongruence_add (a : Matrix (Fin n) (Fin n) A) (b b' : Skew n A) : skC a (b + b') = skC a b + skC a b' :=
  Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
theorem evenLevi_conj_evenUnipotent (a : GL (Fin n) A) (b : Skew n A) : mH a * nH b * (mH a)⁻¹ = nH (skC a.val b) := by
  rw [← map_inv]
  exact unitaryGroup_ext_mat (by
    simp only [mat_mul, mat_siegelLevi₂, mat_siegelUnipotent₃, fromBlocks_multiply]; simp [← conjTranspose_mul])
theorem evenLevi_mul_evenUnipotent (a : GL (Fin n) A) (b : Skew n A) : mH a * nH b = nH (skC a.val b) * mH a := by
  rw [← evenLevi_conj_evenUnipotent]; group
theorem evenUnipotent_mul_evenLevi (a : GL (Fin n) A) (b : Skew n A) : nH b * mH a = mH a * nH (skC (a⁻¹).val b) := by
  rw [← evenLevi_conj_evenUnipotent, map_inv]; group
theorem mat_siegelLevi_mul_siegelUnipotent (a : GL (Fin n) A) (b : Skew n A) :
    mat (mH a * nH b) = fromBlocks a.val (a.val * b.1) 0 (a⁻¹).valᴴ := by
  simp [mat_siegelLevi₂, mat_siegelUnipotent₃, fromBlocks_multiply]
theorem evenLevi_mul_evenUnipotent_inj {a a' : GL (Fin n) A} {b b' : Skew n A} (h : mH a * nH b = mH a' * nH b') :
    a = a' ∧ b = b' := by
  have h1 := congrArg mat h
  rw [mat_siegelLevi_mul_siegelUnipotent, mat_siegelLevi_mul_siegelUnipotent] at h1
  have ha : a = a' := Units.ext (fromBlocks_inj.1 h1).1
  subst ha
  exact ⟨rfl, evenUnipotent_injective (mul_left_cancel h)⟩
theorem evenLevi_mul_evenUnipotent_mul (a a' : GL (Fin n) A) (b b' : Skew n A) :
    mH a * nH b * (mH a' * nH b') = mH (a * a') * nH (skC (a'⁻¹).val b + b') := by
  rw [map_mul, nH_add, mul_assoc, ← mul_assoc (nH b), evenUnipotent_mul_evenLevi]; group
theorem exists_eq_siegelLevi_mul_siegelUnipotent₂ {g : EvenUnitaryGroup n A} (h : (mat g).toBlocks₂₁ = 0) : ∃ a b, g = mH a * nH b := by
  have h1 := mat_form g⁻¹
  rw [mat_inv evenFormMatrix_mul_self] at h1
  obtain ⟨a, b, c, d, e⟩ : ∃ a b c d, mat g = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  rw [e] at h h1
  have hc : c = 0 := by simpa using h
  subst hc
  simp only [EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_inj] at h1
  obtain ⟨h1, h2, -, -⟩ := h1
  have e1 : dᴴ * a = 1 := by simpa using h2
  have e2 : a * dᴴ = 1 := mul_eq_one_comm.1 e1
  have e3 : (dᴴ * b)ᴴ = -(dᴴ * b) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    simp at h1
    rw [eq_neg_iff_add_eq_zero, ← h1]
  refine ⟨⟨a, dᴴ, e2, e1⟩, ⟨dᴴ * b, e3⟩, unitaryGroup_ext_mat ?_⟩
  rw [mat_siegelLevi_mul_siegelUnipotent, e]
  simp [← Matrix.mul_assoc, e2]
def invConjTranspose (a : GL (Fin n) A) : GL (Fin n) A :=
  ⟨(a⁻¹).valᴴ, a.valᴴ, by rw [← conjTranspose_mul]; simp, by rw [← conjTranspose_mul]; simp⟩
theorem invConjTranspose_val (a : GL (Fin n) A) : (invConjTranspose a).val = (a⁻¹).valᴴ := rfl
theorem invConjTranspose_inv_val (a : GL (Fin n) A) : ((invConjTranspose a)⁻¹).val = a.valᴴ := rfl
theorem invConjTranspose_invConjTranspose (a : GL (Fin n) A) : invConjTranspose (invConjTranspose a) = a := Units.ext (by rw [invConjTranspose_val, invConjTranspose_inv_val]; simp)
theorem invConjTranspose_mul (a b : GL (Fin n) A) : invConjTranspose (a * b) = invConjTranspose a * invConjTranspose b :=
  Units.ext (by simp [invConjTranspose_val, -Matrix.coe_units_inv])
theorem wH_mul_self : wH n A * wH n A = 1 := unitaryGroup_ext_mat evenFormMatrix_mul_self
theorem blockSwap_inv : (wH n A)⁻¹ = wH n A := inv_eq_of_mul_eq_one_left wH_mul_self
theorem wH_mul_evenLevi (a : GL (Fin n) A) : wH n A * mH a = mH (invConjTranspose a) * wH n A := unitaryGroup_ext_mat (by
  simp only [mat_mul, mat_siegelLevi₂, mat_blockSwap, fromBlocks_multiply, invConjTranspose_val, invConjTranspose_inv_val]; simp)
theorem evenLevi_mul_wH (a : GL (Fin n) A) : mH a * wH n A = wH n A * mH (invConjTranspose a) := by rw [wH_mul_evenLevi, invConjTranspose_invConjTranspose]
theorem mat_blockSwap_mul_siegelUnipotent (b : Skew n A) : mat (wH n A * nH b) = fromBlocks 0 1 1 b.1 := by
  simp [mat_blockSwap, mat_siegelUnipotent₃, fromBlocks_multiply]
theorem mat_blockSwap_conj_siegelUnipotent (b : Skew n A) : mat (wH n A * nH b * wH n A) = fromBlocks 1 0 b.1 1 := by
  simp [mat_blockSwap, mat_siegelUnipotent₃, fromBlocks_multiply]
theorem exists_bigcell {g : EvenUnitaryGroup n A} (h : IsUnit (mat g).toBlocks₂₁) : ∃ a b β,
    β.1 = (mat g).toBlocks₂₁⁻¹ * (mat g).toBlocks₂₂ ∧ g = mH a * nH b * wH n A * nH β := by
  obtain ⟨c, hc⟩ := h
  have hs : ((c⁻¹).val * (mat g).toBlocks₂₂)ᴴ = -((c⁻¹).val * (mat g).toBlocks₂₂) := by
    have h1 := mat_form g
    rw [← fromBlocks_toBlocks (mat g)] at h1
    simp only [EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_inj] at h1
    have h4 := h1.2.2.2
    rw [← hc] at h4
    simp at h4
    have h5 : c.val * (mat g).toBlocks₂₂ᴴ = -((mat g).toBlocks₂₂ * c.valᴴ) := by
      rw [eq_neg_iff_add_eq_zero, ← h4]; abel
    have h6 : c.valᴴ * (c⁻¹).valᴴ = 1 := by rw [← conjTranspose_mul]; simp
    rw [conjTranspose_mul]
    calc _ = (c⁻¹).val * (c.val * (mat g).toBlocks₂₂ᴴ) * (c⁻¹).valᴴ := by
          rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = _ := by rw [h5, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, h6, Matrix.mul_one]
  obtain ⟨a, b, hab⟩ := exists_eq_siegelLevi_mul_siegelUnipotent₂ (g := g * nH (-⟨_, hs⟩) * wH n A) (by
    simp only [mat_mul, mat_blockSwap, mat_siegelUnipotent₃]
    show (mat g * fromBlocks 1 (-((c⁻¹).val * (mat g).toBlocks₂₂)) 0 1 * _).toBlocks₂₁ = 0
    generalize hb : (c⁻¹).val * (mat g).toBlocks₂₂ = b
    rw [← fromBlocks_toBlocks (mat g)]
    simp only [fromBlocks_multiply, toBlocks_fromBlocks₂₁, ← hc]
    subst hb
    simp [← Matrix.mul_assoc, -Matrix.coe_units_inv])
  refine ⟨a, b, ⟨_, hs⟩, by rw [← hc, ← Matrix.coe_units_inv], ?_⟩
  rw [← hab, evenUnipotent_neg, mul_assoc _ (wH n A) (wH n A), wH_mul_self]; group
theorem outerInvolution_apply (a : GL (Fin n) A) (i j) : (stU a).val i j = star ((a⁻¹).val j.rev i.rev) := rfl
theorem outerInvolution_inv_apply (a : GL (Fin n) A) (i j) : ((stU a)⁻¹).val i j = star (a.val j.rev i.rev) := rfl
theorem outerInvolution_mul (a b : GL (Fin n) A) : stU (a * b) = stU a * stU b := by simp only [stU, starGL_mul, map_mul]
@[simp] theorem outerInvolution_one : stU (1 : GL (Fin n) A) = 1 := left_eq_mul.1 (by rw [← outerInvolution_mul, one_mul])
def starInverseHom : GL (Fin n) A →* GL (Fin n) A := ⟨⟨stU, outerInvolution_one⟩, outerInvolution_mul⟩
theorem outerInvolution_inv (a : GL (Fin n) A) : stU a⁻¹ = (stU a)⁻¹ := starInverseHom.map_inv a
@[simp] theorem outerInvolution_outerInvolution (a : GL (Fin n) A) : stU (stU a) = a := Units.ext (by
  ext i j; rw [outerInvolution_apply, outerInvolution_inv_apply]; simp)
theorem outerInvolution_eq_antidiag_conj (a : GL (Fin n) A) : stU a = Jn n A * invConjTranspose a * Jn n A := by
  rw [stU, starGL_eq, map_mul, map_mul, map_antidiagonalMatrix]; rfl
theorem invConjTranspose_antidiag : invConjTranspose (Jn n A) = Jn n A := Units.ext (by
  rw [invConjTranspose_val, Jn_inv_eq_self]
  ext i j
  rw [conjTranspose_apply, ← transpose_apply (Jn n A).val, Jn_transpose_eq_self, Jn_val]; split_ifs <;> simp)
theorem det_outerInvolution (a : GL (Fin n) A) : (stU a).val.det = star (a⁻¹).val.det := by
  rw [← starGL_det]; exact ((starRingEnd A).map_det _).symm
theorem outerInvolution_diagonal (t : Fin n → Aˣ) : stU (dg t) = dg fun i => (star (t i.rev))⁻¹ := by
  rw [stU, starGL_diagonalGL, map_diagonalGL₂]; rfl
theorem invConjTranspose_diagonal (t : Fin n → Aˣ) : invConjTranspose (dg t) = dg fun i => (star (t i))⁻¹ := Units.ext (by
  rw [invConjTranspose_val, ← diagonalGL_inv₃, diagonalGL_val, diagonalGL_val, diagonal_conjTranspose]; rfl)
theorem UniT.stU {u : GL (Fin n) A} (h : UniT u) : UniT (stU u) := h.star.map _
theorem superdiagSum_outerInvolution {u : GL (Fin n) A} (h : UniT u) : supA (stU u).val = -star (supA u.val) :=
  (superdiagonalSum_map₂ (starRingEnd A) _).trans (by rw [superdiagonalSum_starGL h, map_neg]; rfl)
theorem mat_w0 : mat (w0 n A) = fromBlocks 0 (Jn n A).val (Jn n A).val 0 := by
  have := congrArg Units.val (invConjTranspose_antidiag (n := n) (A := A))
  rw [invConjTranspose_val] at this
  simp only [w0, mat_mul, mat_siegelLevi₂, mat_blockSwap, fromBlocks_multiply, this]; simp
theorem w0_sq : w0 n A * w0 n A = 1 := by
  rw [w0, mul_assoc, ← mul_assoc (wH n A), wH_mul_evenLevi, invConjTranspose_antidiag, mul_assoc, wH_mul_self, mul_one, ← map_mul, Jn_mul_self_eq_one, map_one]
theorem w0_inv : (w0 n A)⁻¹ = w0 n A := inv_eq_of_mul_eq_one_left w0_sq
theorem antidiagWeyl_mul_siegelLevi (a : GL (Fin n) A) : w0 n A * mH a = mH (stU a) * w0 n A := by
  rw [w0, mul_assoc, wH_mul_evenLevi, outerInvolution_eq_antidiag_conj, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc _ (Jn n A),
    Jn_mul_self_eq_one, mul_one]
theorem evenLevi_mul_w0 (a : GL (Fin n) A) : mH a * w0 n A = w0 n A * mH (stU a) := by rw [antidiagWeyl_mul_siegelLevi, outerInvolution_outerInvolution]
theorem w0_conj (a : GL (Fin n) A) : (w0 n A)⁻¹ * mH a * w0 n A = mH (stU a) := by
  rw [mul_assoc, evenLevi_mul_w0]; group
theorem w0_eq : w0 n A = wH n A * mH (Jn n A) := by rw [wH_mul_evenLevi, invConjTranspose_antidiag]; rfl
def sgU (n : ℕ) (A : Type) [CommRing A] : GL (Fin n) A := dg fun _ => (-1) ^ (n + 1)
theorem centralSign_comm (a : GL (Fin n) A) : sgU n A * a = a * sgU n A := Units.ext (by
  ext i j; simp [sgU, diagonalGL_val, mul_comm])
theorem centralSign_mul_self : sgU n A * sgU n A = 1 := by
  rw [sgU, ← diagonalGL_mul₂]; exact Units.ext (by simp [diagonalGL_val, ← mul_pow])
theorem signDiagonal_mul_outerInvolution : dSign n A * stU (dSign n A) = sgU n A := by
  rw [dSign, outerInvolution_diagonal, ← diagonalGL_mul₂, sgU]
  congr 1; ext i
  simp only [Pi.mul_apply, star_pow, ← inv_pow]
  simp [← pow_add]; congr 1; omega
theorem dualFunction_dualFunction (W : GL (Fin n) A → ℂ) (a) : dualWhittakerFunction₂ (dualWhittakerFunction₂ W) a = W (sgU n A * a) := by
  simp only [dualWhittakerFunction₂, outerInvolution_mul, outerInvolution_outerInvolution, ← mul_assoc, signDiagonal_mul_outerInvolution]
theorem rightTranslate_dualU (a) (W : GL (Fin n) A → ℂ) : rt a (dualWhittakerFunction₂ W) = dualWhittakerFunction₂ (rt (stU a) W) := by
  ext g; simp [rt, dualWhittakerFunction₂, outerInvolution_mul, mul_assoc]
theorem mem_dualFunctionSpace_iff {P : Submodule ℂ (GL (Fin n) A → ℂ)} {W'} : W' ∈ dualWhittakerSpace P ↔ ∃ W ∈ P, dualWhittakerFunction₂ W = W' := Iff.rfl
theorem dual_uni {u : GL (Fin n) A} (h : UniT u) : UniT (dSign n A * stU u * (dSign n A)⁻¹) ∧
    supA (dSign n A * stU u * (dSign n A)⁻¹).val = star (supA u.val) :=
  ⟨(UniT.stU h).conj_diagonalGL _, by rw [superdiagonalSum_signDiagonal_conj, superdiagSum_outerInvolution h, neg_neg]⟩
theorem mem_siegelUnipotentRadical_iff {x : EvenUnitaryGroup n A} : x ∈ SiegelUnipotentRadical n A ↔ ∃ b, x = nH b := by
  rw [mem_unitaryRadical_iff]
  constructor
  · intro h
    obtain ⟨a, b, rfl⟩ := exists_eq_siegelLevi_mul_siegelUnipotent₂ (g := x) (by
      ext i j
      simpa [toBlocks₂₁] using h (Sum.inr i) (Sum.inl j) (by simp [maximalParabolicWeight]))
    have : a = 1 := Units.ext (by
      ext i j
      have := h (Sum.inl i) (Sum.inl j) (by simp [maximalParabolicWeight])
      rw [mat_siegelLevi_mul_siegelUnipotent] at this
      simpa [Matrix.one_apply] using this)
    exact ⟨b, by simp [this]⟩
  · rintro ⟨b, rfl⟩ (a | a) (c | c) h
    · simp [mat_siegelUnipotent₃, Matrix.one_apply]
    · simp [maximalParabolicWeight] at h
    · simp [mat_siegelUnipotent₃]
    · simp [mat_siegelUnipotent₃, Matrix.one_apply]
theorem evenUnipotent_mem_NH (b : Skew n A) : nH b ∈ EvenUnitaryBorelRadical n A := mem_unitaryRadical_iff.2 (by
  rintro (a | a) (c | c) h
  · simp [mat_siegelUnipotent₃, Matrix.one_apply]
  · simp only [wtB, Sum.elim_inl, Sum.elim_inr] at h; omega
  · simp [mat_siegelUnipotent₃]
  · simp [mat_siegelUnipotent₃, Matrix.one_apply])
theorem evenLevi_mem_NH_iff {u : GL (Fin n) A} : mH u ∈ EvenUnitaryBorelRadical n A ↔ UniT u := by
  rw [mem_unitaryRadical_iff]
  constructor
  · intro h i j hij
    have := h (Sum.inl i) (Sum.inl j) (by simp only [wtB, Sum.elim_inl]; omega)
    simpa [mat_siegelLevi₂, Matrix.one_apply] using this
  · rintro h (a | a) (c | c) hac <;> simp only [wtB, Sum.elim_inl, Sum.elim_inr] at hac
    · simpa [mat_siegelLevi₂, Matrix.one_apply] using h a c (by omega)
    · omega
    · simp [mat_siegelLevi₂]
    · rw [mat_siegelLevi₂, fromBlocks_apply₂₂, conjTranspose_apply, h.inv c a (by omega)]
      simp [Matrix.one_apply, eq_comm, apply_ite star]
theorem mem_evenUnitaryBorelRadical_iff {x : EvenUnitaryGroup n A} : x ∈ EvenUnitaryBorelRadical n A ↔ ∃ u b, UniT u ∧ x = mH u * nH b := by
  constructor
  · intro h
    obtain ⟨a, b, rfl⟩ := exists_eq_siegelLevi_mul_siegelUnipotent₂ (g := x) (by
      ext i j
      simpa [toBlocks₂₁] using mem_unitaryRadical_iff.1 h (Sum.inr i) (Sum.inl j)
        (by simp only [wtB, Sum.elim_inl, Sum.elim_inr]; omega))
    refine ⟨a, b, evenLevi_mem_NH_iff.1 ?_, rfl⟩
    simpa using Subgroup.mul_mem _ h (Subgroup.inv_mem _ (evenUnipotent_mem_NH b))
  · rintro ⟨u, b, hu, rfl⟩
    exact Subgroup.mul_mem _ (evenLevi_mem_NH_iff.2 hu) (evenUnipotent_mem_NH b)
theorem mem_NH' {x : EvenUnitaryGroup n A} : x ∈ EvenUnitaryBorelRadical n A ↔ ∃ u b, UniT u ∧ x = nH b * mH u := by
  constructor
  · intro h
    obtain ⟨u, b, hu, rfl⟩ := mem_evenUnitaryBorelRadical_iff.1 h
    exact ⟨u, _, hu, evenLevi_mul_evenUnipotent u b⟩
  · rintro ⟨u, b, hu, rfl⟩
    exact Subgroup.mul_mem _ (evenUnipotent_mem_NH b) (evenLevi_mem_NH_iff.2 hu)
variable (f : A →+* B) (hf : ∀ x, f (star x) = star (f x))
def skMap (b : Skew n A) : Skew n B := ⟨b.1.map f, by
  show (b.1.map f)ᴴ = _
  rw [← conjTranspose_map f hf, skew_star, Matrix.map_neg _ (map_neg f)]⟩
theorem mat_mapEvenUnitary (g : EvenUnitaryGroup n A) : mat (mapH f hf g) = (mat g).map f := rfl
theorem mat_mapOddUnitary (g : GG n A) : mat (oddUnitaryMap f hf g) = (mat g).map f := rfl
theorem mapEvenUnitary_siegelLevi (a : GL (Fin n) A) : mapH f hf (mH a) = mH (GeneralLinearGroup.map f a) := unitaryGroup_ext_mat (by
  rw [mat_mapEvenUnitary, mat_siegelLevi₂, mat_siegelLevi₂, ← map_inv, fromBlocks_map, Matrix.map_zero _ f.map_zero, conjTranspose_map f hf]; rfl)
theorem mapEvenUnitary_siegelUnipotent (b : Skew n A) : mapH f hf (nH b) = nH (skMap f hf b) :=
  unitaryGroup_ext_mat (by simp [mat_mapEvenUnitary, mat_siegelUnipotent₃, fromBlocks_map, skMap])
theorem mapEvenUnitary_blockSwap : mapH f hf (wH n A) = wH n B := unitaryGroup_ext_mat (evenFormMatrix_map f)
theorem mapEvenUnitary_antidiagWeyl : mapH f hf (w0 n A) = w0 n B := by rw [w0, map_mul, mapEvenUnitary_siegelLevi, map_antidiagonalMatrix, mapEvenUnitary_blockSwap, w0]
include hf in
theorem map_outerInvolution (a : GL (Fin n) A) : GeneralLinearGroup.map f (stU a) = stU (GeneralLinearGroup.map f a) :=
  Units.ext (Matrix.ext fun i j => hf _)
end UnitaryLift
