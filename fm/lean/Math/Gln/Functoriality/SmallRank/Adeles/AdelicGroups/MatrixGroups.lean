import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.Defs
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.GeneralLinearDefs
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.LocalHypotheses
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}
section rad
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem Rad.one (wt : ι → ℤ) : Rad wt (1 : Matrix ι ι A) := fun _ _ _ => rfl
theorem Rad.mul {wt : ι → ℤ} {g h : Matrix ι ι A} (hg : Rad wt g) (hh : Rad wt h) : Rad wt (g * h) := by
  intro a b hab
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · rw [hg a a le_rfl, hh a b hab]; simp
  · intro c _ hc
    by_cases h : wt a ≤ wt c
    · rw [hg a c h, Matrix.one_apply_ne hc.symm, zero_mul]
    · have h' : wt c ≤ wt b := by omega
      have : c ≠ b := by rintro rfl; omega
      rw [hh c b h', Matrix.one_apply_ne this, mul_zero]
  · simp
theorem Rad.inv {wt : ι → ℤ} {g h : Matrix ι ι A} (hg : Rad wt g) (e : h * g = 1) : Rad wt h := by
  have key : ∀ k : ℕ, ∀ b, (Finset.univ.filter fun c => wt b < wt c).card ≤ k → ∀ a, wt a ≤ wt b →
      h a b = (1 : Matrix ι ι A) a b := by
    intro k
    induction k with
    | zero =>
      intro b hb a hab
      have := congrFun (congrFun e a) b
      rw [Matrix.mul_apply, Finset.sum_eq_single b] at this
      · rw [hg b b le_rfl] at this; simpa using this
      · intro c _ hc
        have : wt c ≤ wt b := by
          by_contra hh
          have : c ∈ Finset.univ.filter fun c => wt b < wt c := by simp; omega
          rw [Nat.le_zero, Finset.card_eq_zero] at hb
          simp [hb] at this
        rw [hg c b this, Matrix.one_apply_ne hc, mul_zero]
      · simp
    | succ k ih =>
      intro b hb a hab
      have := congrFun (congrFun e a) b
      rw [Matrix.mul_apply, Finset.sum_eq_single b] at this
      · rw [hg b b le_rfl] at this; simpa using this
      · intro c _ hc
        by_cases hcb : wt c ≤ wt b
        · rw [hg c b hcb, Matrix.one_apply_ne hc, mul_zero]
        · have hlt : (Finset.univ.filter fun d => wt c < wt d).card <
              (Finset.univ.filter fun d => wt b < wt d).card := by
            apply Finset.card_lt_card
            refine ⟨fun d => by simp; omega, fun hs => ?_⟩
            have := @hs c (by simp; omega)
            simp at this
          have hac : a ≠ c := by rintro rfl; omega
          rw [ih c (by omega) a (by omega), Matrix.one_apply_ne hac, zero_mul]
      · simp
  exact fun a b hab => key _ b le_rfl a hab
theorem Rad.det {wt : ι → ℤ} {g : Matrix ι ι A} (hg : Rad wt g) : g.det = 1 := by
  have hb : g.BlockTriangular (fun a => -wt a) := by
    intro a b hab
    have hab' : -wt b < -wt a := hab
    have : a ≠ b := by rintro rfl; omega
    rw [hg a b (by omega), Matrix.one_apply_ne this]
  rw [hb.det]
  refine Finset.prod_eq_one fun k _ => ?_
  have : g.toSquareBlock (fun a => -wt a) k = 1 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : -wt a = k := ha
    have hb' : -wt b = k := hb
    simp only [toSquareBlock_def, of_apply]
    rw [hg a b (by omega)]
    simp [Matrix.one_apply]
  rw [this, det_one]
theorem Rad.map {wt : ι → ℤ} {g : Matrix ι ι A} (hg : Rad wt g) (f : A →+* B) : Rad wt (g.map f) := by
  intro a b hab
  rw [Matrix.map_apply, hg a b hab]
  by_cases h : a = b <;> simp [Matrix.one_apply, h]
theorem mem_unipotentRadicalGL {wt : ι → ℤ} {g : GL ι A} : g ∈ unipotentRadicalGL wt A ↔ Rad wt g.val := by
  let S : Subgroup (GL ι A) :=
    { carrier := {g | Rad wt g.val}
      one_mem' := Rad.one wt
      mul_mem' := fun ha hb => Rad.mul ha hb
      inv_mem' := fun {x} ha => Rad.inv ha x.inv_mul }
  exact (SetLike.ext_iff.1 S.closure_eq g)
theorem mem_unipotentRadicalSp {wt : Fin n ⊕ Fin n → ℤ} {g : Sp n A} : g ∈ unipotentRadicalSp wt A ↔ Rad wt g.val := by
  let S : Subgroup (Sp n A) :=
    { carrier := {g | Rad wt g.val}
      one_mem' := Rad.one wt
      mul_mem' := fun ha hb => Rad.mul ha hb
      inv_mem' := fun {x} ha => Rad.inv ha (congrArg Subtype.val (inv_mul_cancel x)) }
  exact (SetLike.ext_iff.1 S.closure_eq g)
end rad
@[simp] theorem spMap_val (f : A →+* B) (g : Sp n A) : (spMap f g).val = g.val.map f := rfl
def symplecticMapHom (f : A →+* B) : Sp n A →* Sp n B where
  toFun := spMap f
  map_one' := Subtype.ext (by simp [spMap])
  map_mul' := fun g h => Subtype.ext (by simp [spMap, Matrix.map_mul])
@[simp] theorem symplecticMapHom_apply (f : A →+* B) (g : Sp n A) : symplecticMapHom f g = spMap f g := rfl
@[simp] theorem spMap_one (f : A →+* B) : spMap f (1 : Sp n A) = 1 := (symplecticMapHom f).map_one
theorem spMap_mul (f : A →+* B) (g h : Sp n A) : spMap f (g * h) = spMap f g * spMap f h :=
  (symplecticMapHom f).map_mul g h
theorem spMap_inv (f : A →+* B) (g : Sp n A) : spMap f g⁻¹ = (spMap f g)⁻¹ := (symplecticMapHom f).map_inv g
theorem spMap_spMap {C : Type} [CommRing C] (f : A →+* B) (f' : B →+* C) (g : Sp n A) :
    spMap f' (spMap f g) = spMap (f'.comp f) g := rfl
theorem spMap_injective {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective (spMap f : Sp n A → Sp n B) := fun _ _ h =>
  Subtype.ext (Matrix.map_injective hf (congrArg Subtype.val h))
theorem spMap_mem_unipotentRadicalSp {wt : Fin n ⊕ Fin n → ℤ} (f : A →+* B) {g : Sp n A} (h : g ∈ unipotentRadicalSp wt A) :
    spMap f g ∈ unipotentRadicalSp wt B := mem_unipotentRadicalSp.2 ((mem_unipotentRadicalSp.1 h).map f)
theorem siegelLevi_val (a : GL (Fin n) A) : (mS a).val = fromBlocks a.val 0 0 (a⁻¹).valᵀ := rfl
theorem siegelUnipotent_val (b : Sym n A) : (nS b).val = fromBlocks 1 b.1 0 1 := rfl
theorem wSp_val : (wSp n A).val = fromBlocks 0 1 (-1) 0 := rfl
theorem wSp_inv_val : ((wSp n A)⁻¹).val = fromBlocks 0 (-1) 1 0 := by
  have : (⟨fromBlocks 0 (-1) 1 0, by
      rw [SymplecticGroup.mem_iff]
      simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply]⟩ : Sp n A) * wSp n A = 1 :=
    Subtype.ext (by simp [wSp, fromBlocks_multiply])
  rw [← eq_inv_of_mul_eq_one_left this]
def siegelLeviHom₂ : GL (Fin n) A →* Sp n A where
  toFun := mS
  map_one' := Subtype.ext (by simp [mS])
  map_mul' := fun a b => Subtype.ext (by simp [mS, fromBlocks_multiply])
@[simp] theorem siegelLeviHom_apply (a : GL (Fin n) A) : siegelLeviHom₂ a = mS a := rfl
@[simp] theorem siegelLevi_one₂ : mS (1 : GL (Fin n) A) = 1 := siegelLeviHom₂.map_one
theorem siegelLevi_mul (a a' : GL (Fin n) A) : mS (a * a') = mS a * mS a' := siegelLeviHom₂.map_mul a a'
theorem siegelLevi_inv (a : GL (Fin n) A) : mS a⁻¹ = (mS a)⁻¹ := siegelLeviHom₂.map_inv a
theorem siegelLevi_injective : Function.Injective (mS : GL (Fin n) A → Sp n A) := fun _ _ h =>
  Units.ext (fromBlocks_inj.1 (congrArg Subtype.val h)).1
@[simp] theorem siegelUnipotent_zero₂ : nS (0 : Sym n A) = 1 := Subtype.ext (by simp [nS])
theorem siegelUnipotent_add₂ (b b' : Sym n A) : nS (b + b') = nS b * nS b' := Subtype.ext (by simp [nS, fromBlocks_multiply, add_comm])
theorem siegelUnipotent_neg₂ (b : Sym n A) : nS (-b) = (nS b)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← siegelUnipotent_add₂]; simp)
theorem siegelUnipotent_injective : Function.Injective (nS : Sym n A → Sp n A) := fun _ _ h =>
  Subtype.ext (fromBlocks_inj.1 (congrArg Subtype.val h)).2.1
def symCongruence (a : Matrix (Fin n) (Fin n) A) (b : Sym n A) : Sym n A := ⟨a * b.1 * aᵀ, by
  have h : b.1ᵀ = b.1 := b.2
  show (a * b.1 * aᵀ)ᵀ = _
  simp [Matrix.transpose_mul, h, Matrix.mul_assoc]⟩
@[simp] theorem symCongruence_val (a : Matrix (Fin n) (Fin n) A) (b : Sym n A) : (symCongruence a b).1 = a * b.1 * aᵀ := rfl
theorem symCongruence_symCongruence (a a' : Matrix (Fin n) (Fin n) A) (b : Sym n A) :
    symCongruence a (symCongruence a' b) = symCongruence (a * a') b := Subtype.ext (by simp [Matrix.mul_assoc])
@[simp] theorem symCongruence_one (b : Sym n A) : symCongruence 1 b = b := Subtype.ext (by simp)
theorem siegelLevi_conj_siegelUnipotent (a : GL (Fin n) A) (b : Sym n A) : mS a * nS b * (mS a)⁻¹ = nS (symCongruence a.val b) := by
  rw [← siegelLevi_inv]
  exact Subtype.ext (by simp [mS, nS, fromBlocks_multiply, ← Matrix.transpose_mul])
theorem siegelLevi_mul_siegelUnipotent (a : GL (Fin n) A) (b : Sym n A) : mS a * nS b = nS (symCongruence a.val b) * mS a := by
  rw [← siegelLevi_conj_siegelUnipotent]; group
theorem siegelUnipotent_mul_siegelLevi (a : GL (Fin n) A) (b : Sym n A) : nS b * mS a = mS a * nS (symCongruence (a⁻¹).val b) := by
  rw [← siegelLevi_conj_siegelUnipotent, siegelLevi_inv]; group
theorem siegelLevi_mul_siegelUnipotent_val (a : GL (Fin n) A) (b : Sym n A) :
    (mS a * nS b).val = fromBlocks a.val (a.val * b.1) 0 (a⁻¹).valᵀ := by
  simp [mS, nS, fromBlocks_multiply]
theorem siegelLevi_mul_siegelUnipotent_inj {a a' : GL (Fin n) A} {b b' : Sym n A} (h : mS a * nS b = mS a' * nS b') :
    a = a' ∧ b = b' := by
  have h1 := congrArg Subtype.val h
  rw [siegelLevi_mul_siegelUnipotent_val, siegelLevi_mul_siegelUnipotent_val] at h1
  have ha : a = a' := Units.ext (fromBlocks_inj.1 h1).1
  subst ha
  exact ⟨rfl, siegelUnipotent_injective (mul_left_cancel h)⟩
theorem exists_eq_siegelLevi_mul_siegelUnipotent {g : Sp n A} (h : g.val.toBlocks₂₁ = 0) : ∃ a b, g = mS a * nS b := by
  obtain ⟨g, hg⟩ := g
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, g = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks g).symm⟩
  have hc : c = 0 := by simpa using h
  subst hc
  have h1 := SymplecticGroup.mem_iff'.1 hg
  simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj] at h1
  obtain ⟨-, h2, h3, h4⟩ := h1
  have e1 : dᵀ * a = 1 := by simpa using h3
  have e2 : a * dᵀ = 1 := mul_eq_one_comm.1 e1
  have e3 : (dᵀ * b)ᵀ = dᵀ * b := by
    simp only [Matrix.transpose_mul, transpose_transpose]
    simp at h4
    rw [← sub_eq_zero, ← neg_eq_zero, ← h4]; abel
  refine ⟨⟨a, dᵀ, e2, e1⟩, ⟨dᵀ * b, e3⟩, Subtype.ext ?_⟩
  rw [siegelLevi_mul_siegelUnipotent_val]
  simp [← Matrix.mul_assoc, e2]
def invTranspose (a : GL (Fin n) A) : GL (Fin n) A := ⟨(a⁻¹).valᵀ, a.valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
theorem weylElement_mul_siegelLevi (a : GL (Fin n) A) : wSp n A * mS a = mS (invTranspose a) * wSp n A := Subtype.ext (by
  simp only [Submonoid.coe_mul, mS, wSp, fromBlocks_multiply]; simp [invTranspose])
theorem wSp_sq : wSp n A * wSp n A = mS (dg fun _ => -1) := Subtype.ext (by
  simp only [Submonoid.coe_mul, mS, wSp, fromBlocks_multiply]
  simp [dg, ← Matrix.diagonal_neg])
theorem exists_bigcell {g : Sp n A} (h : IsUnit g.val.toBlocks₂₁) :
    ∃ a b β, g = mS a * nS b * wSp n A * nS β := by
  obtain ⟨c, hc⟩ := h
  have hs : ((c⁻¹).val * g.val.toBlocks₂₂).IsSymm := by
    have h1 := SymplecticGroup.mem_iff.1 g.2
    rw [← fromBlocks_toBlocks g.val] at h1
    simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj] at h1
    have h4 := h1.2.2.2
    rw [← hc] at h4
    simp at h4
    have h5 : g.val.toBlocks₂₂ * c.valᵀ = c.val * g.val.toBlocks₂₂ᵀ := by
      rw [← sub_eq_zero, ← h4]; abel
    have h6 : c.valᵀ * (c⁻¹).valᵀ = 1 := by rw [← Matrix.transpose_mul]; simp
    show _ᵀ = _
    rw [Matrix.transpose_mul]
    calc _ = (c⁻¹).val * (c.val * g.val.toBlocks₂₂ᵀ) * (c⁻¹).valᵀ := by
          rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = _ := by rw [← h5, Matrix.mul_assoc, Matrix.mul_assoc, h6, Matrix.mul_one]
  obtain ⟨a, b, hab⟩ := @exists_eq_siegelLevi_mul_siegelUnipotent A _ n (g * nS (-⟨_, hs⟩) * (wSp n A)⁻¹) (by
    simp only [Submonoid.coe_mul, wSp_inv_val, siegelUnipotent_val]
    show (g.val * fromBlocks 1 (-((c⁻¹).val * g.val.toBlocks₂₂)) 0 1 * _).toBlocks₂₁ = 0
    generalize hb : (c⁻¹).val * g.val.toBlocks₂₂ = b
    rw [← fromBlocks_toBlocks g.val]
    simp only [fromBlocks_multiply, toBlocks_fromBlocks₂₁, ← hc]
    subst hb
    simp [← Matrix.mul_assoc, -Matrix.coe_units_inv])
  refine ⟨a, b, ⟨_, hs⟩, ?_⟩
  rw [← hab, siegelUnipotent_neg₂]; group
def symMap (f : A →+* B) (b : Sym n A) : Sym n B := ⟨b.1.map f, (show b.1.IsSymm from b.2).map f⟩
@[simp] theorem symMap_val (f : A →+* B) (b : Sym n A) : (symMap f b).1 = b.1.map f := rfl
theorem spMap_siegelLevi (f : A →+* B) (a : GL (Fin n) A) :
    spMap f (mS a) = mS (GeneralLinearGroup.map f a) := Subtype.ext (by
  rw [spMap_val, siegelLevi_val, siegelLevi_val, ← map_inv, fromBlocks_map, Matrix.map_zero _ f.map_zero]; rfl)
theorem spMap_siegelUnipotent (f : A →+* B) (b : Sym n A) : spMap f (nS b) = nS (symMap f b) := Subtype.ext (by simp [nS, fromBlocks_map])
theorem spMap_wSp (f : A →+* B) : spMap f (wSp n A) = wSp n B := Subtype.ext (by simp [wSp, fromBlocks_map, Matrix.map_neg])
theorem diagonalGL_val (t : Fin n → Aˣ) : (dg t).val = diagonal fun i => (t i).val := rfl
def dgH : (Fin n → Aˣ) →* GL (Fin n) A where
  toFun := dg
  map_one' := Units.ext (by simp [dg])
  map_mul' := fun a b => Units.ext (by simp [dg])
@[simp] theorem diagonalGLHom_apply (t : Fin n → Aˣ) : dgH t = dg t := rfl
@[simp] theorem diagonalGL_one₃ : dg (1 : Fin n → Aˣ) = 1 := dgH.map_one
theorem diagonalGL_mul₂ (t t' : Fin n → Aˣ) : dg (t * t') = dg t * dg t' := dgH.map_mul t t'
theorem diagonalGL_inv₃ (t : Fin n → Aˣ) : dg t⁻¹ = (dg t)⁻¹ := dgH.map_inv t
theorem diagonalGL_comm₂ (t t' : Fin n → Aˣ) : dg t * dg t' = dg t' * dg t := by
  rw [← diagonalGL_mul₂, ← diagonalGL_mul₂, mul_comm]
theorem det_diagonalGL₂ (t : Fin n → Aˣ) : (dg t).val.det = ∏ i, (t i).val := by simp [dg]
theorem map_diagonalGL₂ (f : A →+* B) (t : Fin n → Aˣ) :
    GeneralLinearGroup.map f (dg t) = dg fun i => Units.map f.toMonoidHom (t i) := Units.ext (by
  ext i j; by_cases h : i = j <;> simp [dg, diagonal, h])
theorem diagonalGL_conj_val (t : Fin n → Aˣ) (u : GL (Fin n) A) (i j : Fin n) :
    (dg t * u * (dg t)⁻¹).val i j = (t i).val * u.val i j * ((t j)⁻¹).val := by
  rw [← diagonalGL_inv₃]; simp [dg]
theorem starGL_val (a : GL (Fin n) A) (i j : Fin n) : (starGL a).val i j = (a⁻¹).val j.rev i.rev := rfl
def starGLHom : GL (Fin n) A →* GL (Fin n) A where
  toFun := starGL
  map_one' := Units.ext (by ext i j; simp [starGL_val, Matrix.one_apply, eq_comm])
  map_mul' := fun a b => Units.ext (by
    ext i j
    simp only [starGL_val, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply]
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun k => by simp [mul_comm]))
@[simp] theorem starGLHom_apply (a : GL (Fin n) A) : starGLHom a = starGL a := rfl
@[simp] theorem starGL_one : starGL (1 : GL (Fin n) A) = 1 := starGLHom.map_one
theorem starGL_mul (a a' : GL (Fin n) A) : starGL (a * a') = starGL a * starGL a' := starGLHom.map_mul a a'
theorem starGL_inv (a : GL (Fin n) A) : starGL a⁻¹ = (starGL a)⁻¹ := starGLHom.map_inv a
@[simp] theorem starGL_starGL (a : GL (Fin n) A) : starGL (starGL a) = a := Units.ext (by
  ext i j; rw [starGL_val, ← starGL_inv, starGL_val]; simp)
theorem starGL_det (a : GL (Fin n) A) : (starGL a).val.det = (a⁻¹).val.det := by
  show ((a⁻¹).valᵀ.submatrix Fin.revPerm Fin.revPerm).det = _
  rw [det_submatrix_equiv_self, det_transpose]
theorem starGL_diagonalGL (t : Fin n → Aˣ) : starGL (dg t) = dg fun i => (t i.rev)⁻¹ := Units.ext (by
  ext i j; rw [starGL_val, ← diagonalGL_inv₃]; by_cases h : i = j <;> simp [dg, diagonal, h, eq_comm])
theorem map_starGL (f : A →+* B) (a : GL (Fin n) A) :
    GeneralLinearGroup.map f (starGL a) = starGL (GeneralLinearGroup.map f a) := Units.ext (by
  ext i j; rw [starGL_val, ← map_inv]; rfl)
theorem dSign_sq : dSign n A * dSign n A = 1 := by
  rw [dSign, ← diagonalGL_mul₂, ← diagonalGL_one₃]; congr 1; ext i; simp [← mul_pow]
theorem dSign_inv : (dSign n A)⁻¹ = dSign n A := inv_eq_of_mul_eq_one_left dSign_sq
theorem map_dSign (f : A →+* B) : GeneralLinearGroup.map f (dSign n A) = dSign n B := by
  rw [dSign, map_diagonalGL₂]; congr 1; ext i; simp
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}
section uni
variable {ι : Type} [Fintype ι] [LinearOrder ι]
theorem isUnitriangular_iff_radical {wt : ι → ℤ} (hw : StrictAnti wt) {u : GL ι A} : UniT u ↔ Rad wt u.val := ⟨fun h a b hab => h a b (hw.le_iff_ge.1 hab), fun h a b hab => h a b (hw.le_iff_ge.2 hab)⟩
theorem exists_strictAnti (ι : Type) [Fintype ι] [LinearOrder ι] : ∃ wt : ι → ℤ, StrictAnti wt :=
  ⟨fun a => -((monoEquivOfFin ι rfl).symm a : ℕ), fun a b h => by
    have := (monoEquivOfFin ι rfl).symm.strictMono h
    rw [Fin.lt_def] at this
    simp only; omega⟩
theorem UniT.one : UniT (1 : GL ι A) := fun _ _ _ => rfl
theorem UniT.mul {u u' : GL ι A} (h : UniT u) (h' : UniT u') : UniT (u * u') := by
  obtain ⟨wt, hw⟩ := exists_strictAnti ι
  exact (isUnitriangular_iff_radical hw).2 (((isUnitriangular_iff_radical hw).1 h).mul ((isUnitriangular_iff_radical hw).1 h'))
theorem UniT.inv {u : GL ι A} (h : UniT u) : UniT u⁻¹ := by
  obtain ⟨wt, hw⟩ := exists_strictAnti ι
  exact (isUnitriangular_iff_radical hw).2 (((isUnitriangular_iff_radical hw).1 h).inv u.inv_mul)
theorem UniT.det {u : GL ι A} (h : UniT u) : u.val.det = 1 := by
  obtain ⟨wt, hw⟩ := exists_strictAnti ι
  exact ((isUnitriangular_iff_radical hw).1 h).det
theorem UniT.map {u : GL ι A} (h : UniT u) (f : A →+* B) : UniT (GeneralLinearGroup.map f u) := by
  obtain ⟨wt, hw⟩ := exists_strictAnti ι
  exact (isUnitriangular_iff_radical hw).2 (((isUnitriangular_iff_radical hw).1 h).map f)
def unitriangularSubgroup (ι : Type) [Fintype ι] [LinearOrder ι] (A : Type) [CommRing A] : Subgroup (GL ι A) where
  carrier := {u | UniT u}
  one_mem' := UniT.one
  mul_mem' := UniT.mul
  inv_mem' := UniT.inv
theorem mem_unitriangularSubgroup {u : GL ι A} : u ∈ unitriangularSubgroup ι A ↔ UniT u := Iff.rfl
@[simp] theorem superdiagonalSum_one : supA (1 : Matrix ι ι A) = 0 := by
  unfold supA
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exact Matrix.one_apply_ne h.ne
  · rfl
theorem superdiagonalSum_mul {u u' : GL ι A} (h : UniT u) (h' : UniT u') :
    supA (u * u').val = supA u.val + supA u'.val := by
  unfold supA
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_add i j hij.ne]
    · rw [h i i le_rfl, h' j j le_rfl]; simp [add_comm]
    · intro c _ hc
      by_cases hci : c ≤ i
      · rw [h i c hci, Matrix.one_apply_ne hc.1.symm, zero_mul]
      · have : j ≤ c := not_lt.1 (hij.2 (not_le.1 hci))
        rw [h' c j this, Matrix.one_apply_ne hc.2, mul_zero]
    · simp
    · simp
  · simp
theorem superdiagonalSum_inv {u : GL ι A} (h : UniT u) : supA (u⁻¹).val = -supA u.val := by
  have := superdiagonalSum_mul h.inv h
  rw [inv_mul_cancel, Units.val_one, superdiagonalSum_one] at this
  exact eq_neg_of_add_eq_zero_left this.symm
theorem superdiagonalSum_map₂ (f : A →+* B) (u : Matrix ι ι A) : supA (u.map f) = f (supA u) := by
  unfold supA
  simp only [map_sum, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp
end uni
theorem superdiagonalSum_fin (u : Matrix (Fin n) (Fin n) A) :
    supA u = ∑ i : Fin n, ∑ j : Fin n, if (j : ℕ) = i + 1 then u i j else 0 := by
  unfold supA
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : i ⋖ j ↔ (j : ℕ) = i + 1 := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, eq_comm]
  simp only [this]
theorem UniT.conj_diagonalGL {u : GL (Fin n) A} (h : UniT u) (t : Fin n → Aˣ) : UniT (dg t * u * (dg t)⁻¹) := by
  intro i j hij
  rw [diagonalGL_conj_val, h i j hij]
  by_cases e : i = j
  · subst e; simp
  · simp [Matrix.one_apply_ne e]
theorem UniT.star {u : GL (Fin n) A} (h : UniT u) : UniT (starGL u) := by
  intro i j hij
  rw [starGL_val, h.inv _ _ (Fin.rev_le_rev.2 hij)]
  simp [Matrix.one_apply, eq_comm]
theorem superdiagonalSum_starGL {u : GL (Fin n) A} (h : UniT u) : supA (starGL u).val = -supA u.val := by
  rw [← superdiagonalSum_inv h, superdiagonalSum_fin, superdiagonalSum_fin, Finset.sum_comm]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  have : ((j : ℕ) = i + 1) ↔ ((i.rev : ℕ) = j.rev + 1) := by
    simp only [Fin.val_rev]; omega
  simp only [Fin.revPerm_apply, starGL_val, this]
theorem superdiagonalSum_signDiagonal_conj (u : GL (Fin n) A) : supA (dSign n A * u * (dSign n A)⁻¹).val = -supA u.val := by
  rw [superdiagonalSum_fin, superdiagonalSum_fin, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [dSign, diagonalGL_conj_val, h]
    rcases Nat.even_or_odd (i : ℕ) with e | e <;> simp [pow_succ, e.neg_one_pow]
  · simp
theorem lastBasisVector_map (f : A →+* B) : (fun i => f (eA n A i)) = eA n B := by
  ext i; unfold eA; split_ifs <;> simp
theorem lastBasisVector_vecMul {u : GL (Fin n) A} (h : UniT u) : eA n A ᵥ* u.val = eA n A := by
  ext j
  have : (eA n A ᵥ* u.val) j = (eA n A ᵥ* (1 : Matrix _ _ A)) j := by
    simp only [vecMul, dotProduct, eA]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with e
    · rw [h i j (by rw [Fin.le_def]; omega)]
    · simp
  rw [this, vecMul_one]
theorem eA_succ_eq_single_last (m : ℕ) : eA (m + 1) A = Pi.single (Fin.last m) 1 := by
  ext i; simp [eA, Pi.single_apply, Fin.ext_iff]
theorem siegelUnipotent_mem_unipotentRadical_wtB (b : Sym n A) : nS b ∈ unipotentRadicalSp (wtB n) A := mem_unipotentRadicalSp.2 (by
  rintro (a | a) (c | c) h
  · simp [nS, Matrix.one_apply]
  · simp only [wtB, Sum.elim_inl, Sum.elim_inr] at h; omega
  · simp [nS]
  · simp [nS, Matrix.one_apply])
theorem siegelLevi_mem_unipotentRadical_wtB_iff {u : GL (Fin n) A} : mS u ∈ unipotentRadicalSp (wtB n) A ↔ UniT u := by
  rw [mem_unipotentRadicalSp]
  constructor
  · intro h i j hij
    have := h (Sum.inl i) (Sum.inl j) (by simp only [wtB, Sum.elim_inl]; omega)
    simpa [mS, Matrix.one_apply] using this
  · rintro h (a | a) (c | c) hac <;> simp only [wtB, Sum.elim_inl, Sum.elim_inr] at hac
    · simpa [mS, Matrix.one_apply] using h a c (by omega)
    · omega
    · simp [mS]
    · simpa [mS, Matrix.one_apply, eq_comm] using h.inv c a (by omega)
theorem mem_borelRadical_iff_levi_mul_unipotent {x : Sp n A} : x ∈ unipotentRadicalSp (wtB n) A ↔ ∃ u b, UniT u ∧ x = mS u * nS b := by
  constructor
  · intro h
    obtain ⟨a, b, rfl⟩ := @exists_eq_siegelLevi_mul_siegelUnipotent A _ n x (by
      ext i j
      simpa [toBlocks₂₁] using mem_unipotentRadicalSp.1 h (Sum.inr i) (Sum.inl j)
        (by simp only [wtB, Sum.elim_inl, Sum.elim_inr]; omega))
    refine ⟨a, b, siegelLevi_mem_unipotentRadical_wtB_iff.1 ?_, rfl⟩
    simpa using Subgroup.mul_mem _ h (Subgroup.inv_mem _ (siegelUnipotent_mem_unipotentRadical_wtB b))
  · rintro ⟨u, b, hu, rfl⟩
    exact Subgroup.mul_mem _ (siegelLevi_mem_unipotentRadical_wtB_iff.2 hu) (siegelUnipotent_mem_unipotentRadical_wtB b)
theorem mem_borelRadical_iff_unipotent_mul_levi {x : Sp n A} : x ∈ unipotentRadicalSp (wtB n) A ↔ ∃ u b, UniT u ∧ x = nS b * mS u := by
  constructor
  · intro h
    obtain ⟨u, b, hu, rfl⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 h
    exact ⟨u, _, hu, siegelLevi_mul_siegelUnipotent u b⟩
  · rintro ⟨u, b, hu, rfl⟩
    exact Subgroup.mul_mem _ (siegelUnipotent_mem_unipotentRadical_wtB b) (siegelLevi_mem_unipotentRadical_wtB_iff.2 hu)
theorem mem_siegelRadical_iff {x : Sp n A} : x ∈ unipotentRadicalSp (maximalParabolicWeight n n) A ↔ ∃ b, x = nS b := by
  rw [mem_unipotentRadicalSp]
  constructor
  · intro h
    obtain ⟨a, b, rfl⟩ := @exists_eq_siegelLevi_mul_siegelUnipotent A _ n x (by
      ext i j
      simpa [toBlocks₂₁] using h (Sum.inr i) (Sum.inl j) (by simp [maximalParabolicWeight]))
    have : a = 1 := Units.ext (by
      ext i j
      have := h (Sum.inl i) (Sum.inl j) (by simp [maximalParabolicWeight])
      rw [siegelLevi_mul_siegelUnipotent_val] at this
      simpa [Matrix.one_apply] using this)
    exact ⟨b, by simp [this]⟩
  · rintro ⟨b, rfl⟩ (a | a) (c | c) h
    · simp [nS, Matrix.one_apply]
    · simp [maximalParabolicWeight] at h
    · simp [nS]
    · simp [nS, Matrix.one_apply]
theorem maximalParabolicRadical_le_borelRadical (j : ℕ) (hj : j ≤ n) : unipotentRadicalSp (maximalParabolicWeight n j) A ≤ unipotentRadicalSp (wtB n) A := by
  intro x hx
  rw [mem_unipotentRadicalSp] at hx ⊢
  rintro (a | a) (c | c) h <;> apply hx <;>
    simp only [wtB, maximalParabolicWeight, Sum.elim_inl, Sum.elim_inr] at h ⊢ <;> split_ifs <;> omega
theorem diagonal_conj_mem_unipotentRadicalSp {wt : Fin n ⊕ Fin n → ℤ} (t : Fin n → Aˣ) {x : Sp n A} (h : x ∈ unipotentRadicalSp wt A) :
    mS (dg t) * x * (mS (dg t))⁻¹ ∈ unipotentRadicalSp wt A := by
  rw [mem_unipotentRadicalSp] at h ⊢
  have e : ∀ t : Fin n → Aˣ, (mS (dg t)).val =
      diagonal (Sum.elim (fun i => (t i).val) fun i => ((t i)⁻¹).val) := fun t => by
    rw [siegelLevi_val, ← diagonalGL_inv₃, diagonalGL_val, diagonalGL_val, diagonal_transpose, fromBlocks_diagonal]; rfl
  intro a b hab
  rw [← siegelLevi_inv, ← diagonalGL_inv₃, Submonoid.coe_mul, Submonoid.coe_mul, e, e, mul_diagonal, diagonal_mul,
    h a b hab]
  by_cases hh : a = b
  · subst hh; rcases a with a | a <;> simp
  · simp [Matrix.one_apply_ne hh]
theorem genericCharacterArg_siegelLevi_mul_siegelUnipotent (h : A) {u : GL (Fin n) A} (hu : UniT u) (b : Sym n A) :
    genericCharacterArg h (mS u * nS b) = supA u.val + (eA n A ᵥ* b.1) ⬝ᵥ eA n A * h := by
  rw [genericCharacterArg, siegelLevi_mul_siegelUnipotent_val, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, ← vecMul_vecMul, lastBasisVector_vecMul hu]
theorem genericCharacterArg_siegelLevi (h : A) (a : GL (Fin n) A) : genericCharacterArg h (mS a) = supA a.val := by
  simp [genericCharacterArg, mS]
theorem genericCharacterArg_siegelUnipotent (h : A) (b : Sym n A) : genericCharacterArg h (nS b) = (eA n A ᵥ* b.1) ⬝ᵥ eA n A * h := by
  simp [genericCharacterArg, nS]
@[simp] theorem genericCharacterArg_one (h : A) : genericCharacterArg h (1 : Sp n A) = 0 := by
  rw [← siegelLevi_one₂, genericCharacterArg_siegelLevi]; simp
theorem genericCharacterArg_mul (h : A) {x y : Sp n A} (hx : x ∈ unipotentRadicalSp (wtB n) A) (hy : y ∈ unipotentRadicalSp (wtB n) A) :
    genericCharacterArg h (x * y) = genericCharacterArg h x + genericCharacterArg h y := by
  obtain ⟨u, b, hu, rfl⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 hx
  obtain ⟨u', b', hu', rfl⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 hy
  have : mS u * nS b * (mS u' * nS b') = mS (u * u') * nS (symCongruence (u'⁻¹).val b + b') := by
    rw [siegelLevi_mul, siegelUnipotent_add₂, mul_assoc, ← mul_assoc (nS b), siegelUnipotent_mul_siegelLevi]; group
  rw [this, genericCharacterArg_siegelLevi_mul_siegelUnipotent _ (hu.mul hu'), genericCharacterArg_siegelLevi_mul_siegelUnipotent _ hu, genericCharacterArg_siegelLevi_mul_siegelUnipotent _ hu', superdiagonalSum_mul hu hu',
    AddSubgroup.coe_add, vecMul_add, add_dotProduct, symCongruence_val, ← vecMul_vecMul, ← vecMul_vecMul,
    lastBasisVector_vecMul hu'.inv, ← dotProduct_mulVec, mulVec_transpose, lastBasisVector_vecMul hu'.inv]
  ring
theorem genericCharacterArg_inv (h : A) {x : Sp n A} (hx : x ∈ unipotentRadicalSp (wtB n) A) : genericCharacterArg h x⁻¹ = -genericCharacterArg h x := by
  have := genericCharacterArg_mul h (Subgroup.inv_mem _ hx) hx
  rw [inv_mul_cancel, genericCharacterArg_one] at this
  exact eq_neg_of_add_eq_zero_left this.symm
theorem genericCharacterArg_spMap (f : A →+* B) (h : A) (x : Sp n A) : genericCharacterArg (f h) (spMap f x) = f (genericCharacterArg h x) := by
  unfold genericCharacterArg
  rw [map_add, map_mul, ← superdiagonalSum_map₂, ← lastBasisVector_map f]
  congr 2
  simp [vecMul, dotProduct, toBlocks₁₂]
section dict
variable {R : Type} [Field R]
theorem mM_eq_siegelLevi_val (a : GL (Fin n) R) : siegelLeviBlockMatrix a = (mS a).val := rfl
theorem unipotentMatrix_eq_siegelUnipotent_val (b : Sym n R) : siegelUnipotentMatrix b.1 = (nS b).val := rfl
theorem weylMatrix_eq_weylElement_val : symplecticWeylMatrix n R = (wSp n R).val := rfl
theorem eVec_eq : lastBasisVector n R = eA n R := rfl
theorem superdiagSum_eq (ν : Matrix (Fin n) (Fin n) R) : superdiagSum ν = supA ν := (superdiagonalSum_fin ν).symm
theorem upperUni_iff {u : GL (Fin n) R} : UpperUni u.val ↔ UniT u := by
  constructor
  · rintro ⟨h1, h2⟩ i j hij
    rcases hij.eq_or_lt with rfl | h
    · simp [h1]
    · rw [h2 i j h, Matrix.one_apply_ne h.ne']
  · intro h
    exact ⟨fun i => by simp [h i i le_rfl], fun i j hij => by
      rw [h i j hij.le, Matrix.one_apply_ne hij.ne']⟩
theorem inMaximalUnipotent_iff_mem_borelRadical {x : Sp n R} : MemMaximalUnipotent x.val ↔ x ∈ unipotentRadicalSp (wtB n) R := by
  rw [mem_borelRadical_iff_levi_mul_unipotent]
  constructor
  · rintro ⟨u, b, hu, hb, e⟩
    exact ⟨u, ⟨b, hb⟩, upperUni_iff.1 hu, Subtype.ext e⟩
  · rintro ⟨u, b, hu, rfl⟩
    exact ⟨u, b.1, upperUni_iff.2 hu, b.2, rfl⟩
theorem inMaximalUnipotent_iff_exists_mem_borelRadical {x : Mat n R} : MemMaximalUnipotent x ↔ ∃ y ∈ unipotentRadicalSp (wtB n) R, x = y.val := by
  constructor
  · rintro ⟨u, b, hu, hb, e⟩
    exact ⟨mS u * nS ⟨b, hb⟩, mem_borelRadical_iff_levi_mul_unipotent.2 ⟨u, _, upperUni_iff.1 hu, rfl⟩, e⟩
  · rintro ⟨y, hy, rfl⟩
    exact inMaximalUnipotent_iff_mem_borelRadical.2 hy
theorem genericCharacterArg_spMap_half {R' : Type} [Field R'] (f : R →+* R') (x : Sp n R) :
    genericCharacterArg 2⁻¹ (spMap f x) = f (genericCharacterArg 2⁻¹ x) := by
  rw [← genericCharacterArg_spMap, map_inv₀, map_ofNat]
end dict
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
section rt
variable {H X : Type} [Group H]
@[simp] theorem rightTranslate_apply₂ (h : H) (f : H → X) (g : H) : rt h f g = f (g * h) := rfl
@[simp] theorem rightTranslate_one₃ (f : H → X) : rt 1 f = f := by
  ext g; simp
theorem rightTranslate_mul₂ (h h' : H) (f : H → X) : rt (h * h') f = rt h (rt h' f) := by
  ext g; simp [mul_assoc]
theorem rightTranslate_rightTranslate (h h' : H) (f : H → X) : rt h (rt h' f) = rt (h * h') f := (rightTranslate_mul₂ h h' f).symm
@[simp] theorem translate_inv_translate (h : H) (f : H → X) : rt h⁻¹ (rt h f) = f := by
  rw [rightTranslate_rightTranslate]; simp
@[simp] theorem translate_translate_inv (h : H) (f : H → X) : rt h (rt h⁻¹ f) = f := by
  rw [rightTranslate_rightTranslate]; simp
def stab (f : H → X) : Subgroup H where
  carrier := {h | rt h f = f}
  one_mem' := rightTranslate_one₃ f
  mul_mem' := fun {a b} (ha : rt a f = f) (hb : rt b f = f) => show rt (a * b) f = f by rw [rightTranslate_mul₂, hb, ha]
  inv_mem' := fun {a} (ha : rt a f = f) => show rt a⁻¹ f = f by
    conv_lhs => rw [← ha]
    exact translate_inv_translate a f
theorem mem_stab {f : H → X} {h : H} : h ∈ stab f ↔ rt h f = f := Iff.rfl
section top
variable [TopologicalSpace H]
theorem iff_stab {f : H → X} : FSmooth f ↔ IsOpen (stab f : Set H) := Iff.rfl
variable [ContinuousMul H]
theorem smooth_iff_exists_open_subgroup {f : H → X} :
    FSmooth f ↔ ∃ J : Subgroup H, IsOpen (J : Set H) ∧ ∀ j ∈ J, rt j f = f := 
  ⟨fun h => ⟨stab f, h, fun _ hj => hj⟩, fun ⟨J, hJ, h⟩ => Subgroup.isOpen_mono (H₁ := J) (H₂ := stab f) h hJ⟩
theorem smooth_of_eventually_rightTranslate_eq {f : H → X} (h : ∀ᶠ j in nhds (1 : H), rt j f = f) : FSmooth f := 
  (stab f).isOpen_of_mem_nhds (g := 1) h
theorem FSmooth.rt {f : H → X} (hf : FSmooth f) (h : H) : FSmooth (rt h f) := by
  apply smooth_of_eventually_rightTranslate_eq
  have hc : Continuous fun j : H => h⁻¹ * j * h := by fun_prop
  have : ∀ᶠ j in nhds (1 : H), h⁻¹ * j * h ∈ stab f :=
    hc.continuousAt.preimage_mem_nhds (IsOpen.mem_nhds hf (by simp))
  filter_upwards [this] with j hj
  conv_rhs => rw [← mem_stab.1 hj]
  rw [rightTranslate_rightTranslate, rightTranslate_rightTranslate]; congr 1; group
theorem FSmooth.comp {Y : Type} {f : H → X} (hf : FSmooth f) (T : X → Y) : FSmooth (T ∘ f) := by
  obtain ⟨J, hJ, h⟩ := smooth_iff_exists_open_subgroup.1 hf
  exact smooth_iff_exists_open_subgroup.2 ⟨J, hJ, fun j hj => funext fun g => congrArg T (congrFun (h j hj) g)⟩
theorem FSmooth.lt {f : H → X} (hf : FSmooth f) (h : H) : FSmooth fun g => f (h * g) := by
  obtain ⟨J, hJ, e⟩ := smooth_iff_exists_open_subgroup.1 hf
  exact smooth_iff_exists_open_subgroup.2 ⟨J, hJ, fun j hj => funext fun g => by
    simpa [mul_assoc] using congrFun (e j hj) (h * g)⟩
theorem FSmooth.isLocallyConstant {f : H → X} (hf : FSmooth f) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun y : H => x⁻¹ * y := by fun_prop
  have : ∀ᶠ y in nhds x, x⁻¹ * y ∈ stab f :=
    hc.continuousAt.preimage_mem_nhds (IsOpen.mem_nhds hf (by simp))
  filter_upwards [this] with y hy
  simpa using congrFun (mem_stab.1 hy) x
end top
variable [AddCommGroup X] [Module ℂ X]
def rtL (h : H) : (H → X) →ₗ[ℂ] (H → X) where
  toFun := rt h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] theorem rightTranslateLinear_apply (h : H) (f : H → X) : rtL h f = rt h f := rfl
@[simp] theorem rightTranslate_zero (h : H) : rt h (0 : H → X) = 0 := rfl
theorem rightTranslate_add (h : H) (f f' : H → X) : rt h (f + f') = rt h f + rt h f' := rfl
theorem rightTranslate_sub (h : H) (f f' : H → X) : rt h (f - f') = rt h f - rt h f' := rfl
theorem rightTranslate_neg (h : H) (f : H → X) : rt h (-f) = -rt h f := rfl
theorem rightTranslate_smul (h : H) (c : ℂ) (f : H → X) : rt h (c • f) = c • rt h f := rfl
theorem rightTranslate_sum {κ : Type} (h : H) (s : Finset κ) (f : κ → H → X) :
    rt h (∑ i ∈ s, f i) = ∑ i ∈ s, rt h (f i) := map_sum (rtL h) f s
theorem translate_eq_zero_iff {h : H} {f : H → X} : rt h f = 0 ↔ f = 0 := 
  ⟨fun e => by rw [← translate_inv_translate h f, e]; rfl, fun e => by rw [e]; rfl⟩
theorem isRightInvariantSpace_span {S : Set (H → X)} (hS : ∀ h, ∀ f ∈ S, rt h f ∈ Submodule.span ℂ S) :
    IsRightInvariantSpace (Submodule.span ℂ S) := fun h f hf =>
  (Submodule.span_le (p := (Submodule.span ℂ S).comap (rtL h))).2 (fun x hx => hS h x hx) hf
def IsRightInvariantSpace.rep {𝒲 : Submodule ℂ (H → X)} (h : IsRightInvariantSpace 𝒲) : Representation ℂ H 𝒲 where
  toFun g := (rtL g).restrict (h g)
  map_one' := by ext f g; exact congrFun (rightTranslate_one₃ f.1) g
  map_mul' := fun a b => by ext f g; exact congrFun (rightTranslate_mul₂ a b f.1) g
@[simp] theorem IsRightInvariantSpace.rep_val {𝒲 : Submodule ℂ (H → X)} (h : IsRightInvariantSpace 𝒲) (g : H) (f : 𝒲) :
    (h.rep g f).1 = rt g f.1 := rfl
variable [TopologicalSpace H] [ContinuousMul H]
theorem FSmooth.zero : FSmooth (0 : H → X) := smooth_iff_exists_open_subgroup.2 ⟨⊤, isOpen_univ, fun _ _ => rfl⟩
theorem FSmooth.add {f f' : H → X} (h : FSmooth f) (h' : FSmooth f') : FSmooth (f + f') := 
  smooth_iff_exists_open_subgroup.2 ⟨stab f ⊓ stab f', IsOpen.inter h h', fun j hj => by rw [rightTranslate_add, hj.1, hj.2]⟩
theorem FSmooth.smul {f : H → X} (h : FSmooth f) (c : ℂ) : FSmooth (c • f) := h.comp (c • ·)
theorem smooth_of_mem_span {S : Set (H → X)} (hS : ∀ f ∈ S, FSmooth f) {f : H → X}
    (hf : f ∈ Submodule.span ℂ S) : FSmooth f := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact FSmooth.zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c
end rt
section ind
variable {n : ℕ} {β : Blocks n} {A : Type} [CommRing A]
theorem Blocks.HasLeviComponent.one : β.HasLeviComponent (fun _ => 1) (1 : GL (Fin n) A) := 
  ⟨fun a b h => Matrix.one_apply_ne (by rintro rfl; simp at h), fun i a b => by
    simp [Matrix.one_apply, Subtype.ext_iff]⟩
theorem Blocks.HasLeviComponent.mul {l l' : ∀ i, GL (β.B i) A} {p p' : GL (Fin n) A} (h : β.HasLeviComponent l p)
    (h' : β.HasLeviComponent l' p') : β.HasLeviComponent (l * l') (p * p') := by
  constructor
  · intro a b hab
    rw [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : β.blk c < β.blk a
    · rw [h.1 a c hc, zero_mul]
    · rw [h'.1 c b (hab.trans_le (not_lt.1 hc)), mul_zero]
  · intro i a b
    rw [Pi.mul_apply, Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_filter_of_ne (p := fun c => β.blk c = i), ← Finset.sum_subtype_eq_sum_filter]
    · rw [Finset.subtype_univ]
      exact Finset.sum_congr rfl fun c _ => by rw [h.2 i a c, h'.2 i c b]
    · intro c _ hne
      by_contra hc
      rcases lt_or_gt_of_ne hc with e | e
      · exact hne (by rw [h.1 a c (a.2.symm ▸ e), zero_mul])
      · exact hne (by rw [h'.1 c b (b.2.symm ▸ e), mul_zero])
theorem Blocks.HasLeviComponent.unique {l l' : ∀ i, GL (β.B i) A} {p : GL (Fin n) A} (h : β.HasLeviComponent l p)
    (h' : β.HasLeviComponent l' p) : l = l' := funext fun i => Units.ext (by
  ext a b; rw [← h.2 i a b, h'.2 i a b])
theorem Blocks.HasLeviComponent.det {l : ∀ i, GL (β.B i) A} {p : GL (Fin n) A} (h : β.HasLeviComponent l p) :
    p.val.det = ∏ i, (l i).val.det := by
  have hb : p.val.BlockTriangular β.blk := fun a b e => h.1 a b e
  rw [hb.det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  ext a b
  exact h.2 i a b
theorem Blocks.HasLeviComponent.map {B : Type} [CommRing B] (f : A →+* B) {l : ∀ i, GL (β.B i) A} {p : GL (Fin n) A}
    (h : β.HasLeviComponent l p) : β.HasLeviComponent (fun i => GeneralLinearGroup.map f (l i)) (GeneralLinearGroup.map f p) := 
  ⟨fun a b e => by simp [h.1 a b e], fun i a b => by simp [h.2 i a b]⟩
theorem Blocks.exists_hasLeviComponent {p : GL (Fin n) A} (h : ∀ a b, β.blk b < β.blk a → p.val a b = 0) :
    ∃ l, β.HasLeviComponent l p := by
  have hb : p.val.BlockTriangular β.blk := fun a b e => h a b e
  have hu : IsUnit (∏ i, (p.val.toSquareBlock β.blk i).det) := by
    rw [← hb.det_fintype]; exact (Matrix.isUnit_iff_isUnit_det _).1 p.isUnit
  have h1 : ∀ i, IsUnit (p.val.toSquareBlock β.blk i) := fun i =>
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem
      (fun i => (p.val.toSquareBlock β.blk i).det) (Finset.mem_univ i)) hu)
  exact ⟨fun i => (h1 i).unit, h, fun i a b => rfl⟩
theorem Blocks.hasLeviComponent_one_iff {p : GL (Fin n) A} :
    β.HasLeviComponent (fun _ => 1) p ↔ p ∈ unipotentRadicalGL (fun a => -(β.blk a : ℤ)) A := by
  rw [mem_unipotentRadicalGL]
  constructor
  · intro h a b hab
    have hab' : β.blk b ≤ β.blk a := by rw [Fin.le_def]; simp only at hab; omega
    rcases hab'.eq_or_lt with e | e
    · simpa [Matrix.one_apply] using h.2 _ ⟨a, rfl⟩ ⟨b, e⟩
    · rw [h.1 a b e, Matrix.one_apply_ne (by rintro rfl; simp at e)]
  · intro h
    refine ⟨fun a b e => ?_, fun i a b => ?_⟩
    · rw [h a b (by rw [Fin.lt_def] at e; simp only; omega),
        Matrix.one_apply_ne (by rintro rfl; simp at e)]
    · rw [h a b (by simp [a.2, b.2])]; simp [Matrix.one_apply, Subtype.ext_iff]
def Blocks.leviMatrix (β : Blocks n) (l : ∀ i, Matrix (β.B i) (β.B i) A) : Matrix (Fin n) (Fin n) A :=
  fun a b => if h : β.blk b = β.blk a then l (β.blk a) ⟨a, rfl⟩ ⟨b, h⟩ else 0
theorem Blocks.leviMatrix_apply_block (l : ∀ i, Matrix (β.B i) (β.B i) A) (i : Fin β.r) (a b : β.B i) :
    β.leviMatrix l a.1 b.1 = l i a b := by
  obtain ⟨a, rfl⟩ := a
  simp [Blocks.leviMatrix, b.2]
theorem Blocks.leviMatrix_one : β.leviMatrix (fun _ => 1) = (1 : Matrix _ _ A) := by
  ext a b
  unfold Blocks.leviMatrix
  split_ifs with h
  · simp [Matrix.one_apply]
  · exact (Matrix.one_apply_ne (by rintro rfl; exact h rfl)).symm
theorem Blocks.leviMatrix_mul (l l' : ∀ i, Matrix (β.B i) (β.B i) A) :
    β.leviMatrix (fun i => l i * l' i) = β.leviMatrix l * β.leviMatrix l' := by
  ext a b
  rw [Matrix.mul_apply, ← Finset.sum_filter_of_ne (p := fun c => β.blk c = β.blk a)
    (fun c _ hne => by by_contra hc; simp [Blocks.leviMatrix, hc] at hne),
    ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  by_cases h : β.blk b = β.blk a
  · rw [Blocks.leviMatrix_apply_block _ (β.blk a) ⟨a, rfl⟩ ⟨b, h⟩, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ => by
      rw [Blocks.leviMatrix_apply_block _ (β.blk a) ⟨a, rfl⟩ c, Blocks.leviMatrix_apply_block _ (β.blk a) c ⟨b, h⟩]
  · rw [Finset.sum_eq_zero fun c _ => by simp [Blocks.leviMatrix, c.2, h]]
    simp [Blocks.leviMatrix, h]
def Blocks.levi (β : Blocks n) : (∀ i, GL (β.B i) A) →* GL (Fin n) A where
  toFun l := ⟨β.leviMatrix fun i => (l i).val, β.leviMatrix fun i => ((l i)⁻¹).val, by
      rw [← Blocks.leviMatrix_mul]; simp only [Units.mul_inv]; exact Blocks.leviMatrix_one, by
      rw [← Blocks.leviMatrix_mul]; simp only [Units.inv_mul]; exact Blocks.leviMatrix_one⟩
  map_one' := Units.ext Blocks.leviMatrix_one
  map_mul' := fun l l' => Units.ext (Blocks.leviMatrix_mul (fun i => (l i).val) fun i => (l' i).val)
theorem Blocks.levi_val (l : ∀ i, GL (β.B i) A) : (β.levi l).val = β.leviMatrix fun i => (l i).val := rfl
theorem Blocks.hasLeviComponent_levi (l : ∀ i, GL (β.B i) A) : β.HasLeviComponent l (β.levi l) := 
  ⟨fun a b h => by simp [Blocks.levi_val, Blocks.leviMatrix, h.ne], fun i a b =>
    Blocks.leviMatrix_apply_block (fun i => (l i).val) i a b⟩
theorem Blocks.hasLeviComponent_iff_mul_inv_mem {l : ∀ i, GL (β.B i) A} {p : GL (Fin n) A} :
    β.HasLeviComponent l p ↔ p * (β.levi l)⁻¹ ∈ unipotentRadicalGL (fun a => -(β.blk a : ℤ)) A := by
  rw [← Blocks.hasLeviComponent_one_iff, ← map_inv]
  constructor
  · intro h
    have := h.mul (Blocks.hasLeviComponent_levi l⁻¹)
    rwa [mul_inv_cancel] at this
  · intro h
    have := Blocks.HasLeviComponent.mul (l := 1) h (Blocks.hasLeviComponent_levi l)
    simpa using this
theorem Blocks.HasLeviComponent.inv {l : ∀ i, GL (β.B i) A} {p : GL (Fin n) A} (h : β.HasLeviComponent l p) :
    β.HasLeviComponent l⁻¹ p⁻¹ := by
  have h1 := Blocks.hasLeviComponent_one_iff.2 (Subgroup.inv_mem _ (Blocks.hasLeviComponent_iff_mul_inv_mem.1 h))
  simpa [← mul_assoc] using Blocks.HasLeviComponent.mul (l' := 1) (Blocks.hasLeviComponent_levi l⁻¹) h1
variable [TopologicalSpace A] [IsTopologicalRing A] {ab : A → ℝ} {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  {ρ : (∀ i, GL (β.B i) A) → Module.End ℂ Y} {z : Fin β.r → ℂ}
def IndS (β : Blocks n) (ab : A → ℝ) (ρ : (∀ i, GL (β.B i) A) → Module.End ℂ Y) (z : Fin β.r → ℂ) :
    Submodule ℂ (GL (Fin n) A → Y) where
  carrier := Ind β ab ρ z
  zero_mem' := ⟨FSmooth.zero, fun l p g _ => by simp⟩
  add_mem' := fun h h' => ⟨h.1.add h'.1, fun l p g e => by simp [h.2 l p g e, h'.2 l p g e]⟩
  smul_mem' := fun c φ h => ⟨h.1.smul c, fun l p g e => by simp [h.2 l p g e, smul_comm c]⟩
theorem span_Ind : Submodule.span ℂ (Ind β ab ρ z) = IndS β ab ρ z := (IndS β ab ρ z).span_eq
theorem mem_span_Ind {φ : GL (Fin n) A → Y} : φ ∈ Submodule.span ℂ (Ind β ab ρ z) ↔ φ ∈ Ind β ab ρ z := by
  rw [span_Ind]; rfl
theorem Ind.rt {φ : GL (Fin n) A → Y} (h : φ ∈ Ind β ab ρ z) (g : GL (Fin n) A) :
    rt g φ ∈ Ind β ab ρ z := ⟨h.1.rt g, fun l p x e => by simp [mul_assoc, h.2 l p _ e]⟩
end ind
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
section
variable {ι κ μ : Type}
theorem IsIntegralMatrix₃.one [DecidableEq ι] : IsIntegralMatrix₃ v (1 : Matrix ι ι (Fv F v)) := fun i j => by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
theorem IsIntegralMatrix₃.mul [Fintype κ] {g : Matrix ι κ (Fv F v)} {h : Matrix κ μ (Fv F v)} (hg : IsIntegralMatrix₃ v g)
    (hh : IsIntegralMatrix₃ v h) : IsIntegralMatrix₃ v (g * h) := fun i j => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
  rw [norm_mul]; exact mul_le_one₀ (hg i k) (norm_nonneg _) (hh k j)
theorem IsIntegralMatrix₃.add {g h : Matrix ι κ (Fv F v)} (hg : IsIntegralMatrix₃ v g) (hh : IsIntegralMatrix₃ v h) : IsIntegralMatrix₃ v (g + h) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hg i j) (hh i j))
theorem IsIntegralMatrix₃.neg {g : Matrix ι κ (Fv F v)} (hg : IsIntegralMatrix₃ v g) : IsIntegralMatrix₃ v (-g) := fun i j => by
  simpa using hg i j
theorem IsIntegralMatrix₃.transpose {g : Matrix ι κ (Fv F v)} (hg : IsIntegralMatrix₃ v g) : IsIntegralMatrix₃ v gᵀ := fun i j => hg j i
variable [Fintype ι] [DecidableEq ι]
theorem IsIntegralMatrix₃.det {g : Matrix ι ι (Fv F v)} (hg : IsIntegralMatrix₃ v g) : ‖g.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  have : ‖∏ i, g (σ i) i‖ ≤ 1 := by
    rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hg _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simpa [e] using this
theorem IsIntegralMatrix₃.adjugate {g : Matrix ι ι (Fv F v)} (hg : IsIntegralMatrix₃ v g) : IsIntegralMatrix₃ v g.adjugate := fun i j => by
  rw [adjugate_apply]
  refine IsIntegralMatrix₃.det fun a b => ?_
  by_cases h : a = j
  · subst h; rw [updateRow_self]; by_cases e : b = i <;> simp [Pi.single_apply, e]
  · rw [updateRow_ne h]; exact hg a b
theorem mem_integralGLSubgroup {g : GL ι (Fv F v)} : g ∈ IntegralGLSubgroup v ι ↔ IsIntegralMatrix₃ v g.val ∧ IsIntegralMatrix₃ v (g⁻¹).val := by
  let S : Subgroup (GL ι (Fv F v)) :=
    { carrier := {g | IsIntegralMatrix₃ v g.val ∧ IsIntegralMatrix₃ v (g⁻¹).val}
      one_mem' := ⟨IsIntegralMatrix₃.one, IsIntegralMatrix₃.one⟩
      mul_mem' := fun ha hb => ⟨ha.1.mul hb.1, by rw [_root_.mul_inv_rev]; exact hb.2.mul ha.2⟩
      inv_mem' := fun {x} ha => ⟨ha.2, ha.1⟩ }
  exact (SetLike.ext_iff.1 S.closure_eq g)
theorem mem_integralGL_iff_norm_det {g : GL ι (Fv F v)} : g ∈ IntegralGLSubgroup v ι ↔ IsIntegralMatrix₃ v g.val ∧ ‖g.val.det‖ = 1 := by
  rw [mem_integralGLSubgroup]
  refine and_congr_right fun h => ⟨fun h' => ?_, fun h' i j => ?_⟩
  · have e : ‖g.val.det‖ * ‖(g⁻¹).val.det‖ = 1 := by
      rw [← norm_mul, ← det_mul, Units.mul_inv, det_one, norm_one]
    have := h.det; have := h'.det
    nlinarith [norm_nonneg g.val.det, norm_nonneg (g⁻¹).val.det]
  · rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul,
      Ring.inverse_eq_inv', norm_inv, h', inv_one, one_mul]
    exact h.adjugate i j
theorem norm_det_integralGLSubgroup {g : GL ι (Fv F v)} (h : g ∈ IntegralGLSubgroup v ι) : ‖g.val.det‖ = 1 := (mem_integralGL_iff_norm_det.1 h).2
end
theorem mem_integralSp_iff {g : Sp n (Fv F v)} : g ∈ Kv n v ↔ IsIntegralMatrix₃ v g.val := by
  have hJ : IsIntegralMatrix₃ v (Matrix.J (Fin n) (Fv F v)) := by
    rintro (a | a) (b | b) <;> simp [Matrix.J, IsIntegralMatrix₃.one a b]
  let S : Subgroup (Sp n (Fv F v)) :=
    { carrier := {g | IsIntegralMatrix₃ v g.val}
      one_mem' := IsIntegralMatrix₃.one
      mul_mem' := fun ha hb => IsIntegralMatrix₃.mul ha hb
      inv_mem' := fun {x} ha => (hJ.neg.mul (IsIntegralMatrix₃.transpose ha)).mul hJ }
  exact (SetLike.ext_iff.1 S.closure_eq g)
theorem inLocalMaxCompactSp_iff {g : Sp n (Fv F v)} : InLocalMaxCompactSp g.val ↔ g ∈ Kv n v := ⟨fun h => mem_integralSp_iff.2 h.2, fun h => ⟨g.2, mem_integralSp_iff.1 h⟩⟩
theorem siegelLevi_mem_Kv_iff {a : GL (Fin n) (Fv F v)} : mS a ∈ Kv n v ↔ a ∈ IntegralGLSubgroup v (Fin n) := by
  rw [mem_integralSp_iff, mem_integralGLSubgroup]
  refine ⟨fun h => ⟨fun i j => h (Sum.inl i) (Sum.inl j), fun i j => h (Sum.inr j) (Sum.inr i)⟩, ?_⟩
  rintro h (a | a) (b | b)
  exacts [h.1 a b, by simp [mS], by simp [mS], h.2 b a]
theorem siegelUnipotent_mem_Kv_iff {b : Sym n (Fv F v)} : nS b ∈ Kv n v ↔ IsIntegralMatrix₃ v b.1 := by
  rw [mem_integralSp_iff]
  refine ⟨fun h i j => h (Sum.inl i) (Sum.inr j), ?_⟩
  rintro h (a | a) (b | b)
  exacts [IsIntegralMatrix₃.one a b, h a b, by simp [nS], IsIntegralMatrix₃.one a b]
theorem weylElement_mem_integralSp : wSp n (Fv F v) ∈ Kv n v := by
  rw [mem_integralSp_iff]
  rintro (a | a) (b | b)
  exacts [by simp [wSp], IsIntegralMatrix₃.one a b, IsIntegralMatrix₃.one.neg a b, by simp [wSp]]
theorem starGL_mem_integralGLSubgroup {a : GL (Fin n) (Fv F v)} : starGL a ∈ IntegralGLSubgroup v (Fin n) ↔ a ∈ IntegralGLSubgroup v (Fin n) := by
  have : ∀ a ∈ IntegralGLSubgroup v (Fin n), starGL a ∈ IntegralGLSubgroup v (Fin n) := fun a h =>
    mem_integralGLSubgroup.2 ⟨fun i j => (mem_integralGLSubgroup.1 h).2 _ _, fun i j => (mem_integralGLSubgroup.1 h).1 _ _⟩
  exact ⟨fun h => by simpa using this _ h, this a⟩
theorem diagonal_mem_integralGL_iff {t : Fin n → (Fv F v)ˣ} : dg t ∈ IntegralGLSubgroup v (Fin n) ↔ ∀ i, ‖(t i).val‖ = 1 := by
  rw [mem_integralGLSubgroup, ← diagonalGL_inv₃]
  constructor
  · intro h i
    have h1 : ‖(t i).val‖ ≤ 1 := by simpa [dg] using h.1 i i
    have h2 : ‖(t i).val‖⁻¹ ≤ 1 := by simpa [dg] using h.2 i i
    exact le_antisymm h1 ((inv_le_one₀ (norm_pos_iff.2 (t i).ne_zero)).1 h2)
  · intro h
    constructor <;> intro i j <;> by_cases e : i = j <;> simp [dg, diagonal, e, h]
theorem dSign_mem_integralGLSubgroup : dSign n (Fv F v) ∈ IntegralGLSubgroup v (Fin n) := diagonal_mem_integralGL_iff.2 fun i => by simp
@[simp] theorem tμ_zero : tμ n v 0 = 1 := by
  rw [← diagonalGL_one₃]; simp [tμ]; rfl
theorem tμ_add (μ μ' : Fin n → ℤ) : tμ n v (μ + μ') = tμ n v μ * tμ n v μ' := by
  rw [tμ, tμ, tμ, ← diagonalGL_mul₂]; congr 1; funext i; exact _root_.zpow_add _ _ _
theorem tμ_neg (μ : Fin n → ℤ) : tμ n v (-μ) = (tμ n v μ)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← tμ_add]; simp)
theorem tμ_nsmul (m : ℕ) (μ : Fin n → ℤ) : tμ n v (m • μ) = tμ n v μ ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, tμ_add, ih, pow_succ]
theorem tμ_det (μ : Fin n → ℤ) : (tμ n v μ).val.det = (unif v ^ ∑ i, μ i).val := by
  rw [tμ, det_diagonalGL₂, ← Units.coe_prod]
  exact congrArg Units.val (map_prod (zpowersHom _ (unif v)) (fun i => Multiplicative.ofAdd (μ i)) _).symm
theorem starGL_tμ (μ : Fin n → ℤ) : starGL (tμ n v μ) = tμ n v fun i => -μ i.rev := by
  rw [tμ, starGL_diagonalGL, tμ]; simp
theorem Fam.mem_Pi {𝔣 : Fam n v} {z : Fin 𝔣.β.r → ℂ} {ξ : GL (Fin n) (Fv F v) → 𝔣.Y} : ξ ∈ 𝔣.InducedFamilySpace z ↔
    ξ ∈ Ind 𝔣.β (fun x => ‖x‖) (fun l => PiTensorProduct.map fun i => (𝔣.δ i).π (l i)) z := mem_span_Ind
theorem Fam.isRightInvariantSpace_inducedFamilySpace (𝔣 : Fam n v) (z : Fin 𝔣.β.r → ℂ) : IsRightInvariantSpace (𝔣.InducedFamilySpace z) := fun g _ h =>
  Fam.mem_Pi.2 (Ind.rt (Fam.mem_Pi.1 h) g)
theorem Fam.smooth_of_mem_inducedFamilySpace {𝔣 : Fam n v} {z : Fin 𝔣.β.r → ℂ} {ξ : GL (Fin n) (Fv F v) → 𝔣.Y}
    (h : ξ ∈ 𝔣.InducedFamilySpace z) : FSmooth ξ := (Fam.mem_Pi.1 h).1
variable {ψ : AddChar (Fv F v) Circle}
def IsWhittakerFunctionGL (ψ : AddChar (Fv F v) Circle) (W : GL (Fin n) (Fv F v) → ℂ) : Prop :=
  ∀ u, UniT u → ∀ a, W (u * a) = (ψ (supA u.val) : ℂ) * W a
theorem Fam.rInv_whittakerModel (𝔣 : Fam n v) (z : Fin 𝔣.β.r → ℂ) : IsRightInvariantSpace (𝔣.FamilyWhittakerModel ψ z) := by
  refine isRightInvariantSpace_span fun h f hf => Submodule.subset_span ?_
  obtain ⟨Λ, hΛ, ξ, hξ, rfl⟩ := hf
  exact ⟨Λ, hΛ, rt h ξ, 𝔣.isRightInvariantSpace_inducedFamilySpace z h ξ hξ, funext fun a => by simp [rightTranslate_mul₂]⟩
theorem Fam.isWhittakerFunctionGL_of_mem_WM {𝔣 : Fam n v} {z : Fin 𝔣.β.r → ℂ} {W} (h : W ∈ 𝔣.FamilyWhittakerModel ψ z) : IsWhittakerFunctionGL ψ W := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Λ, hΛ, ξ, hξ, rfl⟩ := hx
    intro u hu a
    simp only [rightTranslate_mul₂]
    exact hΛ u hu _ (𝔣.isRightInvariantSpace_inducedFamilySpace z a ξ hξ)
  | zero => intro u _ a; simp
  | add x y _ _ hx hy => intro u hu a; simp [hx u hu a, hy u hu a, mul_add]
  | smul c x _ hx => intro u hu a; simp [hx u hu a, mul_left_comm]
theorem Fam.fSmooth_of_mem_whittakerModel {𝔣 : Fam n v} {z : Fin 𝔣.β.r → ℂ} {W} (h : W ∈ 𝔣.FamilyWhittakerModel ψ z) : FSmooth W := by
  refine smooth_of_mem_span ?_ h
  rintro _ ⟨Λ, -, ξ, hξ, rfl⟩
  obtain ⟨J, hJ, e⟩ := smooth_iff_exists_open_subgroup.1 (Fam.smooth_of_mem_inducedFamilySpace hξ)
  exact smooth_iff_exists_open_subgroup.2 ⟨J, hJ, fun j hj => funext fun a => by simp [rightTranslate_mul₂, e j hj]⟩
theorem IsWhittakerFunctionGL.rt {W : GL (Fin n) (Fv F v) → ℂ} (h : IsWhittakerFunctionGL ψ W) (a) : IsWhittakerFunctionGL ψ (rt a W) := fun u hu x => by
  simp [mul_assoc, h u hu]
theorem IsWhittakerFunctionGL.isWhittakerFunctionGL_dualWhittaker {W : GL (Fin n) (Fv F v) → ℂ} (h : IsWhittakerFunctionGL ψ W) : IsWhittakerFunctionGL ψ (dualWhittaker₂ W) := fun u hu a => by
  have e : dSign n (Fv F v) * starGL (u * a) =
      (dSign n _ * starGL u * (dSign n _)⁻¹) * (dSign n _ * starGL a) := by
    rw [starGL_mul]; group
  have hu' : UniT (dSign n (Fv F v) * starGL u * (dSign n _)⁻¹) := hu.star.conj_diagonalGL _
  unfold SymplecticTransfer.dualWhittaker₂
  rw [e, h _ hu', superdiagonalSum_signDiagonal_conj, superdiagonalSum_starGL hu, neg_neg]
theorem translate_dualW_eq_dualW_starGL (a) (W : GL (Fin n) (Fv F v) → ℂ) : rt a (dualWhittaker₂ W) = dualWhittaker₂ (rt (starGL a) W) := by
  ext x; simp [dualWhittaker₂, starGL_mul, mul_assoc]
def dualWhittakerLinear : (GL (Fin n) (Fv F v) → ℂ) →ₗ[ℂ] (GL (Fin n) (Fv F v) → ℂ) where
  toFun := dualWhittaker₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem mem_dualWhittakerSpace {P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)} {W'} :
    W' ∈ dualP P ↔ ∃ W ∈ P, dualWhittaker₂ W = W' := by
  have : dualP P = P.map dualWhittakerLinear := (P.map dualWhittakerLinear).span_eq
  rw [this]; rfl
theorem IsRightInvariantSpace.dualP {P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)} (h : IsRightInvariantSpace P) : IsRightInvariantSpace (dualP P) := fun a W hW => by
  obtain ⟨W, hW', rfl⟩ := mem_dualWhittakerSpace.1 hW
  exact mem_dualWhittakerSpace.2 ⟨_, h _ W hW', (translate_dualW_eq_dualW_starGL a W).symm⟩
theorem continuous_starGL : Continuous (starGL : GL (Fin n) (Fv F v) → _) := 
  Units.continuous_iff.2
    ⟨continuous_matrix fun i j => Units.continuous_coe_inv.matrix_elem j.rev i.rev,
     continuous_matrix fun i j => Units.continuous_val.matrix_elem j.rev i.rev⟩
theorem FSmooth.smooth_dualWhittaker {W : GL (Fin n) (Fv F v) → ℂ} (h : FSmooth W) : FSmooth (dualWhittaker₂ W) := 
  smooth_iff_exists_open_subgroup.2 ⟨(stab W).comap starGLHom, IsOpen.preimage continuous_starGL h, fun j hj => by
    rw [translate_dualW_eq_dualW_starGL]; exact congrArg SymplecticTransfer.dualWhittaker₂ hj⟩
theorem Mp.proj_lift₂ (M : Mp n v ψ) (g) : M.pr (M.lift g) = g := Function.surjInv_eq _ _
theorem Mp.metaplectic_pr_zz_eq_one (M : Mp n v ψ) : M.pr M.zz = 1 := (M.ker _).2 (Or.inr rfl)
theorem Mp.eq_or_eq_central_mul_of_proj_eq (M : Mp n v ψ) {x y : M.G} (h : M.pr x = M.pr y) : x = y ∨ x = M.zz * y := by
  rcases (M.ker (x * y⁻¹)).1 (by simp [h]) with e | e
  · exact Or.inl (mul_inv_eq_one.1 e)
  · exact Or.inr (mul_inv_eq_iff_eq_mul.1 e)
theorem Mp.central_mul_self (M : Mp n v ψ) : M.zz * M.zz = 1 := by
  rcases (M.ker (M.zz * M.zz)).1 (by simp [M.metaplectic_pr_zz_eq_one]) with e | e
  · exact e
  · rw [mul_eq_left.1 e, mul_one]
theorem weilWhittakerProduct_proj (M : Mp n v ψ) (Φ : SchwartzBruhatSpace n v) {f : M.G → GL (Fin n) (Fv F v) → ℂ}
    (hf : ∀ x, f (M.zz * x) = -f x) (x : M.G) :
    wPhi M Φ f (M.pr x) = (M.ω x Φ).1 (eA n _) * f x 1 := by
  rcases M.eq_or_eq_central_mul_of_proj_eq (M.proj_lift₂ (M.pr x)) with e | e
  · rw [wPhi, e]
  · rw [wPhi, e, map_mul, Module.End.mul_apply, M.weilRep_central_eq_neg, hf]; simp
end loc
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
theorem mem_Kre {n : ℕ} {k : Sp n ℝ} : k ∈ Kre n ↔ k.val * k.valᵀ = 1 := by
  let S : Subgroup (Sp n ℝ) :=
    { carrier := {k | InRealMaxCompactSp k.val}
      one_mem' := ⟨(1 : Sp n ℝ).2, by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨(a * b).2, by
        rw [Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc b.val, hb.2,
          Matrix.one_mul, ha.2]⟩
      inv_mem' := fun {x} ha => ⟨(x⁻¹).2, by
        have e : (x⁻¹).val * x.val = 1 := congrArg Subtype.val (inv_mul_cancel x)
        have : (x⁻¹).val = x.valᵀ := by
          rw [← Matrix.mul_one (x⁻¹).val, ← ha.2, ← Matrix.mul_assoc, e, Matrix.one_mul]
        rw [this, transpose_transpose]
        exact mul_eq_one_comm.1 ha.2⟩ }
  exact (SetLike.ext_iff.1 S.closure_eq k).trans ⟨fun h => h.2, fun h => ⟨k.2, h⟩⟩
theorem inRealMaxCompactSp_iff {n : ℕ} {k : Sp n ℝ} : InRealMaxCompactSp k.val ↔ k ∈ Kre n := ⟨fun h => mem_Kre.2 h.2, fun h => ⟨k.2, mem_Kre.1 h⟩⟩
theorem Rad.of_map {A B ι : Type} [CommRing A] [CommRing B] [DecidableEq ι] {wt : ι → ℤ}
    {g : Matrix ι ι A} {f : A →+* B} (hf : Function.Injective f) (h : Rad wt (g.map f)) : Rad wt g :=
  fun a b hab => hf (by
    have := h a b hab
    rw [Matrix.map_apply] at this
    rw [this]; by_cases e : a = b <;> simp [Matrix.one_apply, e])
theorem gl_det_isUnit {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] (g : GL ι A) :
    IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
section glob
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
@[simp] theorem finiteAdeleEval_toFiniteAdelesAway (v : Pf F S0) (x : F) : finiteAdeleEval v (toFiniteAdelesAway F S0 x) = toV v.1 x := rfl
theorem finiteAdeleEval_comp_toFiniteAdelesAway (v : Pf F S0) : (finiteAdeleEval v).comp (toFiniteAdelesAway F S0) = toV v.1 := rfl
theorem finiteAdelesAway_ext {x y : Af F S0} (h : ∀ v, finiteAdeleEval v x = finiteAdeleEval v y) : x = y := Subtype.ext (funext h)
theorem eventually_norm_finiteAdeleEval_le_one (x : Af F S0) : ∀ᶠ v in cofinite, ‖finiteAdeleEval v x‖ ≤ 1 := by
  filter_upwards [x.2] with v hv
  exact Valued.toNormedField.norm_le_one_iff.2 hv
theorem eventually_norm_finiteAdeleEval_unit_eq_one (x : (Af F S0)ˣ) : ∀ᶠ v in cofinite, ‖finiteAdeleEval v x.val‖ = 1 := by
  filter_upwards [eventually_norm_finiteAdeleEval_le_one x.val, eventually_norm_finiteAdeleEval_le_one (x⁻¹).val] with v h1 h2
  have e : ‖finiteAdeleEval v x.val‖ * ‖finiteAdeleEval v (x⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (finiteAdeleEval v x.val), norm_nonneg (finiteAdeleEval v (x⁻¹).val)]
theorem eventually_isIntegralMatrix_finiteAdeleEval {ι κ : Type} [Finite ι] [Finite κ] (g : Matrix ι κ (Af F S0)) :
    ∀ᶠ v in cofinite, IsIntegralMatrix₃ v.1 (g.map (finiteAdeleEval v)) :=
  eventually_all.2 fun i => eventually_all.2 fun j => eventually_norm_finiteAdeleEval_le_one (g i j)
theorem finiteAdelicAbs_fin {x : Af F S0} (hx : IsUnit x) : (Function.mulSupport fun v => ‖finiteAdeleEval v x‖).Finite := by
  obtain ⟨x, rfl⟩ := hx
  exact eventually_norm_finiteAdeleEval_unit_eq_one x
theorem toSemilocalRing_injective : Function.Injective (toSemilocalRing F S0) := fun _ _ h => by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  exact (re w).injective (congrFun (congrArg Prod.fst h) w)
theorem finiteAdelicSp_ext {x y : FiniteAdelicSymplecticGroup F S0 n} (h : ∀ v, spMap (finiteAdeleEval v) x = spMap (finiteAdeleEval v) y) : x = y := Subtype.ext (by
  ext i j; exact finiteAdelesAway_ext fun v => congrFun (congrFun (congrArg Subtype.val (h v)) i) j)
theorem radical_iff_forall_finiteAdeleEval {ι : Type} [DecidableEq ι] {wt : ι → ℤ} {g : Matrix ι ι (Af F S0)} :
    Rad wt g ↔ ∀ v, Rad wt (g.map (finiteAdeleEval v)) := by
  refine ⟨fun h v a b hab => ?_, fun h a b hab => finiteAdelesAway_ext fun v => ?_⟩
  · rw [Matrix.map_apply, h a b hab]; by_cases e : a = b <;> simp [Matrix.one_apply, e]
  · have := h v a b hab
    rw [Matrix.map_apply] at this
    rw [this]; by_cases e : a = b <;> simp [Matrix.one_apply, e]
theorem eventually_spMap_evf_mem_Kv (g : FiniteAdelicSymplecticGroup F S0 n) : ∀ᶠ v in cofinite, spMap (finiteAdeleEval v) g ∈ Kv n v.1 := by
  filter_upwards [eventually_isIntegralMatrix_finiteAdeleEval g.val] with v hv using mem_integralSp_iff.2 hv
theorem finiteAdelicAbs_one : finiteAdelicAbs F S0 1 = 1 := by simp [finiteAdelicAbs]
theorem finiteAdelicAbs_mul {x y : Af F S0} (hx : IsUnit x) (hy : IsUnit y) :
    finiteAdelicAbs F S0 (x * y) = finiteAdelicAbs F S0 x * finiteAdelicAbs F S0 y := by
  simp only [finiteAdelicAbs, map_mul, norm_mul]
  exact finprod_mul_distrib (finiteAdelicAbs_fin hx) (finiteAdelicAbs_fin hy)
theorem finiteAdelicAbs_pos {x : Af F S0} (hx : IsUnit x) : 0 < finiteAdelicAbs F S0 x := by
  rw [finiteAdelicAbs, finprod_eq_prod _ (finiteAdelicAbs_fin hx)]
  exact Finset.prod_pos fun v _ => norm_pos_iff.2 (hx.map (finiteAdeleEval v)).ne_zero
theorem semilocalAbs_one : semilocalAbs F S0 1 = 1 := by simp [semilocalAbs]
theorem semilocalAbs_mul (x y : RR F S0) : semilocalAbs F S0 (x * y) = semilocalAbs F S0 x * semilocalAbs F S0 y := by
  simp only [semilocalAbs, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, abs_mul, norm_mul, Finset.prod_mul_distrib]
  ring
theorem semilocalAbs_pos {x : RR F S0} (hx : IsUnit x) : 0 < semilocalAbs F S0 x := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have h0 : ∀ x, 0 ≤ semilocalAbs F S0 x := fun x =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  refine (h0 x).lt_of_ne fun e => ?_
  have := semilocalAbs_mul x y
  rw [hy, semilocalAbs_one, ← e, zero_mul] at this
  exact one_ne_zero this
def toLocalProductGroupHom (S0 : Finset (Pl F)) : Sp n F →* SAdicSymplecticGroup F S0 n where
  toFun := toLocalProductGroup
  map_one' := Prod.ext (funext fun _ => spMap_one _) (funext fun _ => spMap_one _)
  map_mul' := fun _ _ => Prod.ext (funext fun _ => spMap_mul _ _ _) (funext fun _ => spMap_mul _ _ _)
@[simp] theorem toLocalProductGroupHom_apply (γ : Sp n F) : toLocalProductGroupHom S0 γ = toLocalProductGroup γ := rfl
def ιGH (S0 : Finset (Pl F)) : Sp n F →* GA F S0 n := (toLocalProductGroupHom S0).prod (symplecticMapHom (toFiniteAdelesAway F S0))
theorem ΓG_eq : ΓG S0 n = (ιGH (F := F) S0).range := (ιGH (F := F) S0).range.closure_eq
theorem rationalSpEmbedding_injective : Function.Injective (ιGH S0 : Sp n F → _) := fun _ _ h => by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  exact spMap_injective (re w).injective (congrFun (congrArg (fun g : GA F S0 n => g.1.1) h) w)
theorem mem_adelicRadicalSp_iff {wt : Fin n ⊕ Fin n → ℤ} {g : GA F S0 n} : g ∈ adelicUnipotentRadicalSp S0 wt ↔
    (∀ w, Rad wt (g.1.1 w).val) ∧ (∀ v, Rad wt (g.1.2 v).val) ∧ Rad wt g.2.val := by
  let S : Subgroup (GA F S0 n) :=
    { carrier := {g | (∀ w, Rad wt (g.1.1 w).val) ∧ (∀ v, Rad wt (g.1.2 v).val) ∧ Rad wt g.2.val}
      one_mem' := ⟨fun _ => Rad.one wt, fun _ => Rad.one wt, Rad.one wt⟩
      mul_mem' := fun ha hb => ⟨fun w => (ha.1 w).mul (hb.1 w), fun w => (ha.2.1 w).mul (hb.2.1 w),
        ha.2.2.mul hb.2.2⟩
      inv_mem' := fun {x} ha => ⟨fun w => mem_unipotentRadicalSp.1 (Subgroup.inv_mem _ (mem_unipotentRadicalSp.2 (ha.1 w))),
        fun w => mem_unipotentRadicalSp.1 (Subgroup.inv_mem _ (mem_unipotentRadicalSp.2 (ha.2.1 w))),
        mem_unipotentRadicalSp.1 (Subgroup.inv_mem _ (mem_unipotentRadicalSp.2 ha.2.2))⟩ }
  exact SetLike.ext_iff.1 S.closure_eq g
theorem mem_adelicRadicalSp_iff_unipotentRadicalSp {wt : Fin n ⊕ Fin n → ℤ} {g : GA F S0 n} : g ∈ adelicUnipotentRadicalSp S0 wt ↔
    (∀ w, g.1.1 w ∈ unipotentRadicalSp wt ℝ) ∧ (∀ v, g.1.2 v ∈ unipotentRadicalSp wt _) ∧ g.2 ∈ unipotentRadicalSp wt _ := by
  simp only [mem_adelicRadicalSp_iff, mem_unipotentRadicalSp]
theorem rationalSp_mem_adelicRadicalSp_iff {wt : Fin n ⊕ Fin n → ℤ} {γ : Sp n F} :
    ιGH S0 γ ∈ adelicUnipotentRadicalSp S0 wt ↔ γ ∈ unipotentRadicalSp wt F := by
  rw [mem_adelicRadicalSp_iff, mem_unipotentRadicalSp]
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  exact ⟨fun h => Rad.of_map (re w).injective (h.1 w), fun h => ⟨fun _ => h.map _, fun _ => h.map _, h.map _⟩⟩
section gl
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
theorem finiteAdelicGL_ext {x y : GL ι (Af F S0)}
    (h : ∀ v, GeneralLinearGroup.map (finiteAdeleEval v) x = GeneralLinearGroup.map (finiteAdeleEval v) y) : x = y := 
  Units.ext (Matrix.ext fun i j => finiteAdelesAway_ext fun v => congrArg (fun g : GL ι (Fv F v.1) => g.val i j) (h v))
theorem eventually_map_finiteAdeleEval_mem_integralGL (g : GL ι (Af F S0)) :
    ∀ᶠ v in cofinite, GeneralLinearGroup.map (finiteAdeleEval v) g ∈ IntegralGLSubgroup v.1 ι := by
  filter_upwards [eventually_isIntegralMatrix_finiteAdeleEval g.val, eventually_isIntegralMatrix_finiteAdeleEval (g⁻¹).val] with v h1 h2 using mem_integralGLSubgroup.2 ⟨h1, h2⟩
def rationalPointsGLHom (S0 : Finset (Pl F)) : GL ι F →* AdelicGL F S0 ι :=
  (GeneralLinearGroup.map (toSemilocalRing F S0)).prod (GeneralLinearGroup.map (toFiniteAdelesAway F S0))
@[simp] theorem rationalPointsGLHom_apply (γ : GL ι F) : rationalPointsGLHom S0 γ = rationalToAdelicGL₃ γ := rfl
theorem rationalGL_one : (rationalToAdelicGL₃ 1 : AdelicGL F S0 ι) = 1 := (rationalPointsGLHom S0).map_one
theorem rationalGL_mul (γ γ' : GL ι F) : (rationalToAdelicGL₃ (γ * γ') : AdelicGL F S0 ι) = rationalToAdelicGL₃ γ * rationalToAdelicGL₃ γ' :=
  (rationalPointsGLHom S0).map_mul γ γ'
theorem rationalGL_inv (γ : GL ι F) : (rationalToAdelicGL₃ γ⁻¹ : AdelicGL F S0 ι) = (rationalToAdelicGL₃ γ)⁻¹ := (rationalPointsGLHom S0).map_inv γ
theorem rationalGL_injective : Function.Injective (rationalToAdelicGL₃ : GL ι F → AdelicGL F S0 ι) := fun _ _ h => Units.ext (by
  ext i j
  exact toSemilocalRing_injective (congrFun (congrFun (congrArg (fun g : AdelicGL F S0 ι => g.1.val) h) i) j))
theorem ΓL_eq : ΓL F S0 ι = (rationalPointsGLHom S0).range := (rationalPointsGLHom (F := F) S0).range.closure_eq
theorem mem_ΓL {g : AdelicGL F S0 ι} : g ∈ ΓL F S0 ι ↔ ∃ γ, rationalToAdelicGL₃ γ = g := by rw [ΓL_eq]; rfl
theorem mem_adelicRadicalGL_iff {wt : ι → ℤ} {g : AdelicGL F S0 ι} :
    g ∈ adelicUnipotentRadicalGL F S0 ι wt ↔ Rad wt g.1.val ∧ Rad wt g.2.val := by
  let S : Subgroup (AdelicGL F S0 ι) :=
    { carrier := {g | Rad wt g.1.val ∧ Rad wt g.2.val}
      one_mem' := ⟨Rad.one wt, Rad.one wt⟩
      mul_mem' := fun ha hb => ⟨ha.1.mul hb.1, ha.2.mul hb.2⟩
      inv_mem' := fun {x} ha => ⟨ha.1.inv x.1.inv_mul, ha.2.inv x.2.inv_mul⟩ }
  exact SetLike.ext_iff.1 S.closure_eq g
theorem rationalGL_mem_adelicRadicalGL_iff {wt : ι → ℤ} {γ : GL ι F} :
    (rationalToAdelicGL₃ γ : AdelicGL F S0 ι) ∈ adelicUnipotentRadicalGL F S0 ι wt ↔ γ ∈ unipotentRadicalGL wt F := by
  rw [mem_adelicRadicalGL_iff, mem_unipotentRadicalGL]
  exact ⟨fun h => Rad.of_map toSemilocalRing_injective h.1, fun h => ⟨h.map _, h.map _⟩⟩
theorem abDet_one : abDet (1 : AdelicGL F S0 ι) = 1 := by
  simp [abDet, semilocalAbs_one, finiteAdelicAbs_one]
theorem abDet_mul (a b : AdelicGL F S0 ι) : abDet (a * b) = abDet a * abDet b := by
  simp only [abDet, Prod.fst_mul, Prod.snd_mul, Units.val_mul, det_mul, semilocalAbs_mul]
  rw [finiteAdelicAbs_mul (gl_det_isUnit a.2) (gl_det_isUnit b.2)]; ring
theorem abDet_pos (a : AdelicGL F S0 ι) : 0 < abDet a := 
  mul_pos (semilocalAbs_pos (gl_det_isUnit a.1)) (finiteAdelicAbs_pos (gl_det_isUnit a.2))
theorem abDet_inv (a : AdelicGL F S0 ι) : abDet a⁻¹ = (abDet a)⁻¹ := 
  eq_inv_of_mul_eq_one_left (by rw [← abDet_mul, inv_mul_cancel, abDet_one])
theorem mem_normOneAdelicGL_iff {a : AdelicGL F S0 ι} : a ∈ G1 F S0 ι ↔ abDet a = 1 := by
  let S : Subgroup (AdelicGL F S0 ι) :=
    { carrier := {a | abDet a = 1}
      one_mem' := abDet_one
      mul_mem' := fun {a b} (ha : abDet a = 1) (hb : abDet b = 1) =>
        show abDet (a * b) = 1 by rw [abDet_mul, ha, hb, one_mul]
      inv_mem' := fun {x} (ha : abDet x = 1) => show abDet x⁻¹ = 1 by rw [abDet_inv, ha, inv_one] }
  exact SetLike.ext_iff.1 S.closure_eq a
theorem adelicRadicalGL_le_normOne (wt : ι → ℤ) : adelicUnipotentRadicalGL F S0 ι wt ≤ G1 F S0 ι := fun g h => by
  rw [mem_normOneAdelicGL_iff, abDet, (mem_adelicRadicalGL_iff.1 h).1.det, (mem_adelicRadicalGL_iff.1 h).2.det, semilocalAbs_one, finiteAdelicAbs_one, one_mul]
theorem EmbAt.unique {v : Pf F S0} {g : GL ι (Fv F v.1)} {h h' : GL ι (Af F S0)} (e : EmbAt v g h)
    (e' : EmbAt v g h') : h = h' := finiteAdelicGL_ext fun w => by
  by_cases hw : w = v
  · subst hw; rw [e.1, e'.1]
  · rw [e.2 w hw, e'.2 w hw]
theorem EmbAt.mul {v : Pf F S0} {g g' : GL ι (Fv F v.1)} {h h' : GL ι (Af F S0)} (e : EmbAt v g h)
    (e' : EmbAt v g' h') : EmbAt v (g * g') (h * h') := 
  ⟨by rw [map_mul, e.1, e'.1], fun w hw => by rw [map_mul, e.2 w hw, e'.2 w hw, mul_one]⟩
end gl
theorem mem_span_IndV {β : Blocks n} {ρ : ∀ i, CuspFin F S0 (β.B i)} {v : Pf F S0}
    {c : ∀ i, LocComp (ρ i) v} {z : Fin β.r → ℂ} {x} :
    x ∈ Submodule.span ℂ (IndV β c z) ↔ x ∈ IndV β c z := mem_span_Ind
end glob
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
section J
variable {n : ℕ} {A : Type} [CommRing A]
theorem Jn_val (i j : Fin n) : (Jn n A).val i j = if j = i.rev then 1 else 0 := by
  have : ∃ g : GL (Fin n) A, ∀ i j, g.val i j = if j = i.rev then 1 else 0 := by
    have e : (Matrix.of fun i j : Fin n => if j = i.rev then (1 : A) else 0) *
        (Matrix.of fun i j : Fin n => if j = i.rev then (1 : A) else 0) = 1 := by
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single i.rev] <;> simp +contextual [Matrix.one_apply, eq_comm]
    exact ⟨⟨_, _, e, e⟩, fun _ _ => rfl⟩
  exact Classical.epsilon_spec this i j
theorem Jn_mul_self_eq_one : Jn n A * Jn n A = 1 := Units.ext (by
  ext i j
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i.rev] <;>
    simp +contextual [Jn_val, Matrix.one_apply, eq_comm])
theorem Jn_inv_eq_self : (Jn n A)⁻¹ = Jn n A := inv_eq_of_mul_eq_one_left Jn_mul_self_eq_one
theorem Jn_transpose_eq_self : (Jn n A).valᵀ = (Jn n A).val := by
  ext i j; simp only [transpose_apply, Jn_val]; congr 1
  exact propext ⟨fun h => by simp [h], fun h => by simp [h]⟩
theorem starGL_eq (a : GL (Fin n) A) : starGL a = Jn n A * invTranspose a * Jn n A := Units.ext (by
  ext i j
  have : ∀ k : Fin n, (j = k.rev) = (k = j.rev) := fun k =>
    propext ⟨fun h => by simp [h], fun h => by simp [h]⟩
  simp [starGL_val, Matrix.mul_apply, Jn_val, invTranspose, this, -Matrix.coe_units_inv])
theorem starGL_antidiagonalMatrix : starGL (Jn n A) = Jn n A := by
  have : invTranspose (Jn n A) = Jn n A := Units.ext (by rw [← Jn_transpose_eq_self]; simp only [invTranspose, Jn_inv_eq_self])
  rw [starGL_eq, this, Jn_mul_self_eq_one, one_mul]
theorem map_antidiagonalMatrix {B : Type} [CommRing B] (f : A →+* B) : GeneralLinearGroup.map f (Jn n A) = Jn n B := Units.ext (by
  ext i j; simp [Jn_val, apply_ite f])
theorem w0_conj (a : GL (Fin n) A) :
    mS (Jn n A) * wSp n A * mS a = mS (starGL a) * (mS (Jn n A) * wSp n A) := by
  rw [mul_assoc, weylElement_mul_siegelLevi, starGL_eq, ← mul_assoc, ← mul_assoc, ← siegelLevi_mul, ← siegelLevi_mul, mul_assoc _ (Jn n A),
    Jn_mul_self_eq_one, mul_one]
end J
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v}
theorem Jn_mem_integralGL : Jn n (Fv F v) ∈ IntegralGLSubgroup v (Fin n) := by
  rw [mem_integralGLSubgroup, Jn_inv_eq_self, and_self]; intro i j; rw [Jn_val]; split_ifs <;> simp
theorem integralIndicator_mem_schwartzBruhat : integralVectorIndicator n v ∈ SchwartzBruhatSpace n v := by
  have hK : IsClopen {x : Fin n → Fv F v | ‖x‖ ≤ 1} := by
    simpa [Metric.closedBall] using IsUltrametricDist.isClopen_closedBall (0 : Fin n → Fv F v) one_ne_zero
  have hc : IsCompact {x : Fin n → Fv F v | ‖x‖ ≤ 1} := by
    simpa [Metric.closedBall] using isCompact_closedBall (0 : Fin n → Fv F v) 1
  refine ⟨?_, HasCompactSupport.intro hc fun x hx => if_neg hx⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : ‖x‖ ≤ 1
  · filter_upwards [hK.isOpen.mem_nhds hx] with y hy
    simp only [integralVectorIndicator, if_pos hx]; exact if_pos hy
  · filter_upwards [hK.compl.isOpen.mem_nhds hx] with y hy
    simp only [integralVectorIndicator, if_neg hx]; exact if_neg hy
def integralIndicatorSchwartz (n : ℕ) (v : Pl F) : SchwartzBruhatSpace n v := ⟨integralVectorIndicator n v, integralIndicator_mem_schwartzBruhat⟩
theorem Mp.metaplectic_zz_ne_one (M : Mp n v ψ) : M.zz ≠ 1 := fun e => by
  have := M.weilRep_central_eq_neg (integralIndicatorSchwartz n v)
  rw [e, map_one, Module.End.one_apply] at this
  have h := congrFun (congrArg Subtype.val this) 0
  simp [integralIndicatorSchwartz, integralVectorIndicator] at h
  norm_num at h
theorem metaplectic_pr_w0_eq : M.pr (w0 M) = mS (Jn n _) * wSp n _ := by
  rw [w0, map_mul, M.proj_auxMap_eq, M.proj_weylLift]
theorem tw_mul (du : Bool) (a a' : GL (Fin n) (Fv F v)) : tw du (a * a') = tw du a * tw du a' := by
  cases du <;> simp [tw, starGL_mul]
@[simp] theorem tw_one (du : Bool) : tw du (1 : GL (Fin n) (Fv F v)) = 1 := by
  cases du <;> simp [tw]
theorem signedDualTwist_mul (du : Bool) (a a' : GL (Fin n) (Fv F v)) : signedDualTwist du (a * a') = signedDualTwist du a * tw du a' := by
  cases du <;> simp [signedDualTwist, tw, starGL_mul, mul_assoc]
theorem tw_mem_integralGLSubgroup {du : Bool} {a : GL (Fin n) (Fv F v)} :
    tw du a ∈ IntegralGLSubgroup v (Fin n) ↔ a ∈ IntegralGLSubgroup v (Fin n) := by
  cases du <;> simp [tw, starGL_mem_integralGLSubgroup]
theorem twd_mem_integralGL {du : Bool} {a : GL (Fin n) (Fv F v)} (h : a ∈ IntegralGLSubgroup v (Fin n)) :
    signedDualTwist du a ∈ IntegralGLSubgroup v (Fin n) := by
  cases du
  · exact h
  · exact Subgroup.mul_mem _ dSign_mem_integralGLSubgroup (starGL_mem_integralGLSubgroup.2 h)
theorem twd_unipotent_mul (du : Bool) {u : GL (Fin n) (Fv F v)} (hu : UniT u) : ∃ u', UniT u' ∧
    supA u'.val = supA u.val ∧ ∀ a, signedDualTwist du (u * a) = u' * signedDualTwist du a := by
  cases du
  · exact ⟨u, hu, rfl, fun _ => rfl⟩
  · refine ⟨dSign n _ * starGL u * (dSign n _)⁻¹, hu.star.conj_diagonalGL _, ?_, fun a => ?_⟩
    · rw [superdiagonalSum_signDiagonal_conj, superdiagonalSum_starGL hu, neg_neg]
    · simp [signedDualTwist, starGL_mul, mul_assoc]
def Mp.compactStabilizer (M : Mp n v ψ) {X : Type} (f : M.G → X) : Subgroup M.K' := (stab f).comap M.s
theorem Mp.coe_compactStabilizer (M : Mp n v ψ) {X : Type} (f : M.G → X) :
    (M.compactStabilizer f : Set M.K') = {k : M.K' | ∀ x, f (x * M.s k) = f x} := by
  ext k; exact funext_iff
theorem Mp.open_of_le (M : Mp n v ψ) {X : Type} {f : M.G → X} {J : Subgroup M.K'}
    (hJ : IsOpen (J : Set M.K')) (h : ∀ k ∈ J, ∀ x, f (x * M.s k) = f x) :
    IsOpen {k : M.K' | ∀ x, f (x * M.s k) = f x} := by
  rw [← M.coe_compactStabilizer]
  have : ContinuousMul M.K' := M.K'.toSubmonoid.continuousMul
  exact Subgroup.isOpen_mono (H₁ := J) (fun k hk => funext (h k hk)) hJ
theorem Mp.open_add (M : Mp n v ψ) {X : Type} [Add X] {f f' : M.G → X}
    (h : IsOpen {k : M.K' | ∀ x, f (x * M.s k) = f x}) (h' : IsOpen {k : M.K' | ∀ x, f' (x * M.s k) = f' x}) :
    IsOpen {k : M.K' | ∀ x, (f + f') (x * M.s k) = (f + f') x} := by
  rw [← M.coe_compactStabilizer] at h h'
  exact M.open_of_le (J := M.compactStabilizer f ⊓ M.compactStabilizer f') (h.inter h') fun k hk x =>
    congrArg₂ (· + ·) (congrFun hk.1 x) (congrFun hk.2 x)
theorem Mp.open_smul (M : Mp n v ψ) {X : Type} [SMul ℂ X] {f : M.G → X}
    (h : IsOpen {k : M.K' | ∀ x, f (x * M.s k) = f x}) (c : ℂ) :
    IsOpen {k : M.K' | ∀ x, (c • f) (x * M.s k) = (c • f) x} := by
  rw [← M.coe_compactStabilizer] at h
  exact M.open_of_le (J := M.compactStabilizer f) h fun k hk x => congrArg (c • ·) (congrFun hk x)
theorem mem_sectionSpace {du : Bool} {z : 𝔣.Z} {f : M.G → 𝔣.Fn} : f ∈ SectionSpace M 𝔣 du z ↔ IsInducedSection M 𝔣 du z f := by
  let S : Submodule ℂ (M.G → 𝔣.Fn) :=
    { carrier := {f | IsInducedSection M 𝔣 du z f}
      zero_mem' := ⟨fun _ => Submodule.zero_mem _, by simp, by simp, by simp⟩
      add_mem' := fun h h' => ⟨fun x => Submodule.add_mem _ (h.1 x) (h'.1 x),
        fun x => by simp [h.2.1 x, h'.2.1 x, add_comm], fun a b x => by
          simp only [Pi.add_apply, h.2.2.1 a b x, h'.2.2.1 a b x, rightTranslate_add, smul_add],
        M.open_add h.2.2.2 h'.2.2.2⟩
      smul_mem' := fun c f h => ⟨fun x => Submodule.smul_mem _ c (h.1 x),
        fun x => by simp [h.2.1 x], fun a b x => by
          simp only [Pi.smul_apply, h.2.2.1 a b x, rightTranslate_smul, smul_comm c],
        M.open_smul h.2.2.2 c⟩ }
  exact SetLike.ext_iff.1 S.span_eq f
theorem IsSec.zero {P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)} {s : ℂ} : IsSec M P s 0 := 
  ⟨fun _ => Submodule.zero_mem _, by simp, by simp, by simp⟩
theorem IsSec.add {P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)} {s : ℂ} {f f'} (h : IsSec M P s f)
    (h' : IsSec M P s f') : IsSec M P s (f + f') := 
  ⟨fun x => Submodule.add_mem _ (h.1 x) (h'.1 x), fun x => by simp [h.2.1 x, h'.2.1 x, add_comm],
    fun a b x => by simp only [Pi.add_apply, h.2.2.1 a b x, h'.2.2.1 a b x, rightTranslate_add, smul_add],
    M.open_add h.2.2.2 h'.2.2.2⟩
theorem IsSec.smul {P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)} {s : ℂ} {f} (h : IsSec M P s f) (c : ℂ) :
    IsSec M P s (c • f) := 
  ⟨fun x => Submodule.smul_mem _ c (h.1 x), fun x => by simp [h.2.1 x],
    fun a b x => by simp only [Pi.smul_apply, h.2.2.1 a b x, rightTranslate_smul, smul_comm c],
    M.open_smul h.2.2.2 c⟩
end loc
end SymplecticTransfer
end
end
