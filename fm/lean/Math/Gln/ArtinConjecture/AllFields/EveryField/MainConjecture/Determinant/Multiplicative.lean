import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Local
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Model
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Position
noncomputable section
namespace ArtinAllFields.EF.MC.Det
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Matrix
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} {ι Λ Λ' A A' G n m M : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [CommRing Λ'] [IsCNL Λ'] [CommRing A] [CommRing A'] {ρ : MatRep F.G ι Λ} {S T : F.Lev}
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [AddCommGroup M] [Module A M]
  [PComplete p Λ] [B.Over F.G] {v : B.PrimesAboveP F.K} {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [IsCNL A]
  {X : Matrix ι ι₁ Λ} {N : Matrix ι₂ ι Λ} {R : Matrix ι₁ ι Λ} {s : Matrix ι ι₂ Λ} {ρ₁ : MatRep F.G ι₁ Λ} {ρ₂ : MatRep F.G ι₂ Λ} {t : Bool} {j : Blk.Unr p →+* Λ}

theorem ne_two (B : Base p) : p ≠ 2 := by have := B.seven_le; omega

theorem of_retract {f : Λ →+* A} (h : ρ.IsRep Λ S.set) (one : R * X = 1) (e : ∀ g, ρ g * X = X * ρ₁ g ∨ ρ₁ g * R = R * ρ g) :
    ρ₁.IsRep Λ S.set ∧ ∀ v : B.PrimesAboveP F.K, AtEdge f (cpt ρ v) → AtEdge f (cpt ρ₁ v) := by
  have pw {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {U : Matrix α α Λ} {V : Matrix β β Λ} {X : Matrix α β Λ} (e : U * X = X * V) (a : Λ) (n : ℕ) :
      (U - a • 1) ^ n * X = X * (V - a • 1) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, ← Matrix.mul_assoc X, ← ih, Matrix.mul_assoc, Matrix.mul_assoc]; congr 1; simp [Matrix.sub_mul, Matrix.mul_sub, e]
  have key (g) (a : Λ) (n : ℕ) : (ρ₁ g - a • 1) ^ n = R * (ρ g - a • 1) ^ n * X := by
    obtain e | e := e g
    · rw [Matrix.mul_assoc, pw e, ← Matrix.mul_assoc, one, Matrix.one_mul]
    · rw [← pw e, Matrix.mul_assoc, one, Matrix.mul_one]
  have eq (g) : ρ₁ g = R * ρ g * X := by simpa using key g 0 1
  have c : ρ₁.Cont Λ := fun i k => by
    simp only [eq]; exact h.cont.isCont.map (entryLinearMap Λ Λ i k ∘ₗ mulRightLinearMap _ Λ X ∘ₗ mulLeftLinearMap _ Λ R)
  have mem {g} {a : Λ} {n : ℕ} (H : ∀ i k, f (((ρ g - a • 1) ^ n) i k) ∈ maximalIdeal A) (i k) : f (((ρ₁ g - a • 1) ^ n) i k) ∈ maximalIdeal A := by
    simp only [← residue_eq_zero_iff] at H ⊢; simp [key, mul_apply, H]
  refine ⟨⟨h.1, c, fun g m => by simp [eq, h.unr g m, one]⟩, fun v k => { k with cont := fun i k => (c i k).comp (B.loc F.K v.emb).continuous, scalar := ?_, finite := ?_ }⟩
  · obtain ⟨χ, a, b, nil, d⟩ := k.scalar
    refine ⟨χ, a, b, fun g => ?_, d⟩
    have iff (U : Matrix ι₁ ι₁ Λ) (n : ℕ) : (∀ i k, f ((U ^ n) i k) ∈ maximalIdeal A) ↔ ((residue A).comp f).mapMatrix U ^ n = 0 := by
      rw [← map_pow, ← Matrix.ext_iff]; exact forall₂_congr fun _ _ => (residue_eq_zero_iff _).symm
    have {U : Matrix ι₁ ι₁ (ResidueField A)} (n : IsNilpotent U) : U ^ Fintype.card ι₁ = 0 := by
      simpa [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent n).eq_zero] using U.aeval_self_charpoly
    exact (iff ..).2 (this ⟨_, (iff ..).1 (mem (nil g))⟩)
  refine k.finite.mono fun g => .imp fun a => ?_
  have := @mem (B.loc F.K v.emb g) a 1
  rwa [pow_one, pow_one] at this

theorem cycle_comp {f : Λ →+* A} (e : ∀ g, ρ g * X = X * ρ₁ g) {d : Form _ ι A} (k : ∀ y, d.val (fun g => (cpt ρ v g).map f *ᵥ y - y) = 0) (y) :
    (d.comp (X.map f)).val (fun g => (cpt ρ₁ v g).map f *ᵥ y - y) = 0 := by
  have e (g) : cpt ρ v g * X = X * cpt ρ₁ v g := e _
  simpa only [val_comp, mulVec_sub, mulVec_mulVec, ← Matrix.map_mul, e] using k (X.map f *ᵥ y)

variable [Algebra Λ A]
local notation "κ" => ResidueField A
local notation "f" => algebraMap Λ A

def vals (c : n → Form G ι A) : (G → ι → κ) →ₗ[κ] n → κ := .pi fun i => formValueLinear ((c i).map (residue A))
theorem vals_eq (c : n → Form G ι A) (z i) : vals c z i = moduleFormValue (c i) z := by
  refine (val_map ..).trans ?_; simp only [moduleFormValue, Algebra.smul_def]; rfl

variable (A) in
abbrev Z1 (ρ : MatRep F.G ι Λ) (v : B.PrimesAboveP F.K) := contCocycles Λ ((cpt ρ v).base κ).lin ∅
variable (A) in
abbrev bd (ρ : MatRep F.G ι Λ) (v : B.PrimesAboveP F.K) := cobd ((cpt ρ v).base κ).lin
variable (A) in
def lin (X : Matrix ι ι₁ Λ) := (X.map (algebraMap Λ κ)).mulVecLin

theorem lin_lin (y) : lin A N (lin A X y) = lin A (N * X) y := by simp only [lin, mulVecLin_apply, mulVec_mulVec, Matrix.map_mul]
theorem lin_act (e : ∀ g, ρ g * X = X * ρ₁ g) (g y) : lin A X (((cpt ρ₁ v).base κ).lin g y) = ((cpt ρ v).base κ).lin g (lin A X y) := by
  show lin A X (lin A (ρ₁ _) y) = lin A (ρ _) _
  rw [lin_lin, lin_lin, e]
theorem lin_mem (e : ∀ g, ρ g * X = X * ρ₁ g) {z} (m : z ∈ Z1 A ρ₁ v) : lin A X ∘ z ∈ Z1 A ρ v :=
  ⟨fun g k => by simp only [Function.comp, m.1, map_add, lin_act e], m.2.map ((lin A X).restrictScalars Λ), by simp⟩
theorem lin_bd (e : ∀ g, ρ g * X = X * ρ₁ g) (y) : lin A X ∘ bd A ρ₁ v y = bd A ρ v (lin A X y) :=
  funext fun g => by simp only [Function.comp, cobd_apply, map_sub, lin_act e]
theorem bd_mem (h : ρ.IsRep Λ S.set) (y) : bd A ρ v y ∈ Z1 A ρ v :=
  ⟨fun g k => by simp only [cobd_apply, map_mul, map_sub, Module.End.mul_apply]; abel, ((h.base κ).cobd y).2.comp (B.loc F.K v.emb).continuous, by simp⟩

theorem vals_bd {c : n → Form _ ι A} (k : IsCond f (cpt ρ v) c) (y) : vals c (bd A ρ v y) = 0 := funext fun i => by
  obtain ⟨y, rfl⟩ := (residue_surjective (R := A)).comp_left y
  have := congrArg (residue A) (k.cycle i y)
  simp only [map_val, Pi.sub_apply, map_sub, RingHom.map_mulVec] at this; exact this

theorem vals_onto {c : n → Form _ ι A} (k : IsCond f (cpt ρ v) c) (x) : ∃ z ∈ Z1 A ρ v, vals c z = x := by
  obtain ⟨z, u⟩ := k.indep
  obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.2 (((isUnit_iff_isUnit_det _).2 u).map (residue A).mapMatrix) x
  refine ⟨∑ l, y l • fun g => algebraMap Λ κ ∘ (z l).1 g, sum_mem fun l _ => Submodule.smul_mem _ _
    ⟨fun g k => funext fun i => ?_, (z l).2.2.map ((Algebra.linearMap Λ κ).compLeft ι), by simp⟩, funext fun i => ?_⟩
  · simp only [Function.comp, (z l).2.1, Pi.add_apply, map_add, MatRep.lin_apply, RingHom.map_mulVec]; rfl
  simp only [map_sum, map_smul, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => (mul_comm ..).trans (congrArg (· * y l) (map_val (c i) (residue A) fun g => f ∘ (z l).1 g).symm)

theorem bd_inj (e : AtEdge f (cpt ρ v)) : Function.Injective (bd A ρ v) := (injective_iff_map_eq_zero _).2 fun y z => by
  obtain ⟨y, rfl⟩ := (residue_surjective (R := A)).comp_left y
  refine funext fun i => (residue_eq_zero_iff _).2 (e.regular.zero y (fun g i => (residue_eq_zero_iff _).1 ?_) i)
  simp only [Pi.sub_apply, map_sub, RingHom.map_mulVec]; exact congrFun₂ z g i

theorem exists_compl (h : ρ.IsRep Λ S.set) (e : AtEdge f (cpt ρ v)) {c : n → Form _ ι A} (k : IsPos t j f (cpt ρ v) c) :
    ∃ c' : n → _, IsPos (!t) j f (cpt ρ v) c' ∧ (∀ x, ∃ z ∈ Z1 A ρ v, vals c z = x ∧ vals c' z = 0) ∧
      ∀ z ∈ Z1 A ρ v, vals c z = 0 → vals c' z = 0 → ∃ y, bd A ρ v y = z := by
  obtain ⟨c', k'⟩ := e.exists_pos n (!t) j (ne_two B) k.card
  have C := k.compl k' (ne_two B) e
  refine ⟨c', k', fun x => (vals_onto C (Sum.elim x 0)).imp fun z h => ⟨h.1, funext fun i => congrFun h.2 (.inl i), funext fun i => congrFun h.2 (.inr i)⟩, fun z m a b => ?_⟩
  obtain ⟨_, le⟩ := finrank_le h e.regular
  let φ := (vals (Sum.elim c c')).domRestrict (Z1 A ρ v)
  have r := φ.finrank_range_add_finrank_ker.trans_le le
  rw [LinearMap.range_eq_top.2 fun x => let ⟨z, m, e⟩ := vals_onto C x; ⟨⟨z, m⟩, e⟩, finrank_top, Module.finrank_pi, Fintype.card_sum, add_mul, ← k.card] at r
  have : ((bd A ρ v).codRestrict _ (bd_mem h)).range = φ.ker := Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨y, rfl⟩; exact vals_bd C y)
    (by rw [LinearMap.finrank_range_of_inj fun _ _ x => bd_inj e (congrArg Subtype.val x), Module.finrank_pi]; omega)
  exact (this.ge (x := ⟨z, m⟩) (funext (Sum.forall.2 ⟨congrFun a, congrFun b⟩))).imp fun _ => congrArg Subtype.val

theorem exists_nat (h : ρ₁.IsRep Λ S.set) (e : AtEdge f (cpt ρ v)) (e₁ : AtEdge f (cpt ρ₁ v)) (hX : ∀ g, ρ g * X = X * ρ₁ g) {c : n → Form _ ι A} {c₁ : m → Form _ ι₁ A}
    (k : IsPos t j f (cpt ρ v) c) (k₁ : IsPos t j f (cpt ρ₁ v) c₁) : ∃ P : Matrix n m A,
    (∀ i, ((c i).comp (X.map f)).on f (cpt ρ₁ v) = ∑ l, P i l • (c₁ l).on f (cpt ρ₁ v)) ∧ ∀ z ∈ Z1 A ρ₁ v, vals c (lin A X ∘ z) = P.map (residue A) *ᵥ vals c₁ z := by
  choose P H using fun i => (k₁.isForm_iff (ne_two B) e₁).1 ((k.form i).comp (ne_two B) e e₁ (X := X) fun _ => hX _)
  refine ⟨of P, H, fun z m => funext fun i => .trans ?_ ((mval_eq_sum_of_on_eq_sum h e₁.regular (isContCocycle_base.1 m) (H i)).trans ?_)⟩
  · rw [vals_eq]
    show _ = Finsupp.linearCombination A (Function.uncurry z) _
    simp only [Form.comp, map_finsuppSum, map_sum, Finsupp.linearCombination_single, mul_smul, ← Finset.smul_sum]
    simp only [moduleFormValue, Algebra.smul_def]; rfl
  · simp only [← vals_eq, Algebra.smul_def]; rfl

theorem exists_adapted (h : ρ.IsRep Λ S.set) (e : AtEdge f (cpt ρ v)) (sp : Split X N R s) (hX : ∀ g, ρ g * X = X * ρ₁ g) (hN : ∀ g, ρ₂ g * N = N * ρ g)
    {c : n × ι → Form _ ι A} {c₁ : n × ι₁ → Form _ ι₁ A} {c₂ : n × ι₂ → Form _ ι₂ A} (k : IsPos t j f (cpt ρ v) c) (k₁ : IsPos t j f (cpt ρ₁ v) c₁)
    (k₂ : IsPos t j f (cpt ρ₂ v) c₂) : ∃ (d : n × ι → Form _ ι A) (W : Matrix (n × ι) (n × ι) A) (W₁ : Matrix (n × ι₁) (n × ι₁) A), IsUnit W.det ∧ IsUnit W₁.det ∧
    (∀ i y, (d i).val (fun g => (cpt ρ v g).map f *ᵥ y - y) = 0) ∧ (∀ i, (d i).on f (cpt ρ v) = ∑ l, W i l • (c l).on f (cpt ρ v)) ∧
    (∀ i, (Form.comp (mvec (kr n f R) d i) (X.map f)).on f (cpt ρ₁ v) = ∑ l, W₁ i l • (c₁ l).on f (cpt ρ₁ v)) ∧ ∀ i, mvec (kr n f N) d i = (c₂ i).comp (N.map f) := by
  obtain ⟨h₁, e₁⟩ := (of_retract h sp.RX fun g => .inl (hX g)).imp_right (· v e)
  obtain ⟨h₂, e₂⟩ := (of_retract h sp.Ns fun g => .inr (hN g)).imp_right (· v e)
  obtain ⟨c', k', onto, ker⟩ := exists_compl h e k
  obtain ⟨c₁', k₁', onto₁, -⟩ := exists_compl h₁ e₁ k₁
  obtain ⟨c₂', k₂', -, ker₂⟩ := exists_compl h₂ e₂ k₂
  obtain ⟨P, oP, hP⟩ := exists_nat h₁ e e₁ hX k k₁
  obtain ⟨P', -, hP'⟩ := exists_nat h₁ e e₁ hX k' k₁'
  obtain ⟨Q, oQ, hQ⟩ := exists_nat h e₂ e hN k₂ k
  obtain ⟨Q', -, hQ'⟩ := exists_nat h e₂ e hN k₂' k'
  have inj : Function.Injective (lin A X) := Function.LeftInverse.injective (g := lin A R) fun y => by rw [lin_lin, sp.RX]; simp [lin]
  have mid {y} (z : lin A N y = 0) : lin A X (lin A R y) = y := by
    rw [lin_lin, eq_sub_of_add_eq sp.sum]
    simp only [lin, mulVecLin_apply] at z ⊢
    rw [Matrix.map_sub _ (map_sub _), sub_mulVec, Matrix.map_mul, ← mulVec_mulVec, z]; simp
  obtain ⟨a, ha⟩ := exists_minor (D := (P.map (residue A))ᵀ) fun x z => by
    obtain ⟨b, m, rfl, o⟩ := onto₁ x
    obtain ⟨y, hy⟩ := ker _ (lin_mem hX m) (by rwa [hP b m, ← vecMul_transpose]) (by rw [hP' b m, o, mulVec_zero])
    have : lin A N y = 0 := bd_inj e₂ (by rw [← lin_bd hN, hy, map_zero]; ext1; simp only [Function.comp, lin_lin, sp.NMulX]; simp [lin])
    rw [← mid this, ← lin_bd hX] at hy
    rw [← inj.comp_left hy, vals_bd k₁.1]
  replace ha : ((P.submatrix a id).map (residue A)).det ≠ 0 := by rw [← det_transpose]; exact ha
  have K := sp.kr n f
  obtain ⟨d, ed⟩ : ∃ d : n × ι → Form _ ι A, d = DetForm.act (kr n f X) (c ∘ a) + DetForm.act (kr n f s) fun i => (c₂ i).comp (N.map f) := ⟨_, rfl⟩
  have vd (i z) : (d i).val z = ∑ l, kr n f X i l * (c (a l)).val z + ∑ l, kr n f s i l * ((c₂ l).comp (N.map f)).val z := by simp [ed, val_eq, DetForm.act_apply]
  obtain ⟨dR, dN⟩ : mvec (kr n f R) d = c ∘ a ∧ mvec (kr n f N) d = fun i => (c₂ i).comp (N.map f) := by
    constructor <;> show DetForm.act _ _ = _ <;> simp only [ed, map_add, ← DetForm.act_mul, K.1, K.2, K.3, K.4, DetForm.act_one] <;> ext1 <;> simp [DetForm.act_apply]
  obtain ⟨W, eW⟩ : ∃ W, W = kr n f X * (1 : Matrix (n × ι) (n × ι) A).submatrix a id + kr n f s * Q := ⟨_, rfl⟩
  refine ⟨d, W, P.submatrix a id, (residue_ne_zero_iff_isUnit _).1 fun z => ?_, (residue_ne_zero_iff_isUnit _).1 (by rwa [RingHom.map_det]),
    fun i y => by simp [vd, k.cycle, fun l => cycle_comp hN (k₂.cycle l)], fun i => ?_, fun i => dR ▸ oP (a i), congrFun dN⟩
  swap
  · show _ = DetForm.act W (fun l => (c l).on f (cpt ρ v)) i
    rw [eW, DetForm.act_add, DetForm.act_mul, DetForm.act_mul]
    simp only [Pi.add_apply, DetForm.act_apply, ← oQ]
    ext z; simp [Form.on, vd, one_apply]
  obtain ⟨x, nx, z⟩ := exists_mulVec_eq_zero_iff.2 (((residue A).map_det _).symm.trans z)
  have z₁ := congrArg ((kr n f R).map (residue A) *ᵥ ·) z
  have z₂ := congrArg ((kr n f N).map (residue A) *ᵥ ·) z
  simp only [RingHom.mapMatrix_apply, mulVec_mulVec, ← Matrix.map_mul, eW, Matrix.mul_add, ← Matrix.mul_assoc, K.1, K.2, K.3, K.4,
    Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, mulVec_zero] at z₁ z₂
  obtain ⟨b, m, o, rfl⟩ : ∃ b ∈ Z1 A ρ v, (∀ g, lin A N (b g) = 0) ∧ vals c b = x := by
    obtain ⟨b, m, rfl, o⟩ := onto x
    obtain ⟨y, hy⟩ := ker₂ _ (lin_mem hN m) (by rwa [hQ b m]) (by rw [hQ' b m, o, mulVec_zero])
    rw [← show lin A N (lin A s y) = y by rw [lin_lin, sp.Ns]; simp [lin], ← lin_bd hN] at hy
    exact ⟨_, sub_mem m (bd_mem h (lin A s y)), fun g => (map_sub ..).trans (sub_eq_zero.2 (congrFun hy g).symm), by rw [map_sub, vals_bd k.1, sub_zero]⟩
  have := hP (lin A R ∘ b) ⟨fun g k => inj (by simp only [Function.comp, map_add, lin_act hX, mid (o _)]; exact m.1 g k), m.2.map ((lin A R).restrictScalars Λ), by simp⟩
  rw [show lin A X ∘ lin A R ∘ b = b from funext fun g => mid (o g)] at this
  refine nx (this.trans ?_)
  rw [eq_zero_of_mulVec_eq_zero ha (v := vals c₁ (lin A R ∘ b)) (funext fun i => (congrFun this (a i)).symm.trans ?_), mulVec_zero]
  simpa [mulVec, dotProduct, one_apply] using congrFun z₁ i

end ArtinAllFields.EF.MC.Det
