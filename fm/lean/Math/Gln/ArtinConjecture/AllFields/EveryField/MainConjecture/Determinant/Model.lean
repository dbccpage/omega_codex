import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Basic
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.Koszul
noncomputable section
namespace ArtinAllFields.EF.MC.Det
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Matrix
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} {ι Λ Λ' A A' G n m M : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [CommRing Λ'] [IsCNL Λ'] [CommRing A] [CommRing A'] {ρ : MatRep F.G ι Λ} {S T : F.Lev}
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [AddCommGroup M] [Module A M]
open scoped Kronecker

abbrev ev (ρ : MatRep F.G ι Λ) : MonoidAlgebra Λ F.G →ₐ[Λ] Matrix ι ι Λ := MonoidAlgebra.lift Λ _ _ ρ

variable (Λ S) in
structure BundledMatRep : Type 1 where
  {ι : Type} [fin : Fintype ι] [dec : DecidableEq ι] (ρ : MatRep F.G ι Λ) (h : ρ.IsRep Λ S.set)
attribute [instance] BundledMatRep.fin BundledMatRep.dec

def big (f : Λ →+* A) (ρ : MatRep F.G ι Λ) (D : n → m → MonoidAlgebra Λ F.G) (y : F.G → m → MonoidAlgebra Λ F.G) (c : Conds B F ι A) :
    Matrix (n ⊕ Σ v : B.PrimesAboveP F.K, Half v) m (Matrix ι ι A)
  | .inl a, b => (ev ρ (D a b)).map f
  | .inr a, b => of fun i l => (c a.1 (a.2, i)).val fun g k => f (ev ρ (y (B.loc F.K a.1.emb g) b) k l)

variable [B.Over F.G] (ne : (tames S).Nonempty)

variable (B) in
include ne in
open Net Model Selmer in
theorem exists_univ (r : m → BundledMatRep Λ S) : ∃ (n : ℕ) (D : Fin n → _) (y : _), ∀ i, ∃ w : Λˣ, ∀ {A : Type} [CommRing A] (f : Λ →+* A) (c : Conds B F _ A),
    Cyc f (r i).ρ c → xi f (r i).ρ S c = f w * (comp _ _ _ _ _ (big f (r i).ρ D y c)).det := by
  obtain _ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty m; · exact ⟨0, 0, 0, isEmptyElim⟩
  obtain ⟨z, hz⟩ := ne
  have : Nonempty (Place p) := ⟨z⟩
  have d := defect B hz
  have hp := (r i₀).h.p_mem
  obtain ⟨H, hH, hε, hI, le⟩ : ∃ H : Subgroup F.G, QuotientIsVirtuallyProP p H ∧ H ≤ (epsOn F.G).ker ∧ inertiaOff F.G S.set ⊆ H ∧ ∀ i, H ≤ MonoidHom.ker (r i).ρ := by
    have hc : (directSum₂ fun i => (r i).ρ).Cont Λ := fun ⟨i, a⟩ ⟨j, b⟩ => by
      by_cases h : i = j
      · subst h; simpa [directSum_apply_eq_blockDiagonal] using (r i).h.cont a b
      · simpa [directSum_apply_eq_blockDiagonal, blockDiagonal'_apply, h] using IsCont.const _
    have hk (g) : directSum₂ (fun i => (r i).ρ) g = 1 ↔ ∀ i, (r i).ρ g = 1 := by rw [directSum_apply_eq_blockDiagonal, ← blockDiagonal'_one, blockDiagonal'_inj, funext_iff]; rfl
    exact ⟨_, virtProP_inf_eps (hc.virtProP hp) (hc.isCont.isClosed_eq (.const 1)) continuous_epsOn, inf_le_right,
      inertiaOff_le (K := F.K) d.level.2 fun g m => (hk g).2 fun i => (r i).h.unr g m, fun i g m => (hk g).1 m.1 i⟩
  obtain ⟨n, D, u, -, P, -⟩ := (C.Gal.Koszul₄.counts d hI).exists_model hH continuous_epsOn hε
  have lim (x : Stage H → _) : ∃ y, ∀ i, ev (r i).ρ y = (r i).ρ.lim Λ (stages H) x := by
    have := Tends.sum .univ fun i => ((r i).h.cont.tends_lim hp (stages H) x).map (LinearMap.single Λ (fun i => Matrix (r i).ι (r i).ι Λ) i)
    simp only [LinearMap.coe_single, Finset.univ_sum_single] at this
    refine (this.mem (P := (LinearMap.pi fun i => (ev (r i).ρ).toLinearMap).range) (.of_forall fun s => ?_)).imp fun _ => congrFun
    induction x s using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]; exact zero_mem _
    | add a b ha hb => simp only [map_add]; exact add_mem ha hb
    | single g n => exact ⟨.single g n, funext fun i => by rw [alg_single]; exact MonoidAlgebra.lift_single ..⟩
  choose l hl using lim
  generalize ea : n + (F.K.toSubgroup.index / 2 - F.G.index / 2) = a, eb : n + (F.G.index / 2 + _) = b at D u P
  obtain ⟨e⟩ : Nonempty ((Fin a ⊕ Σ v : B.PrimesAboveP F.K, Half v) ≃ Fin b) := Fintype.card_eq.1 (by simp only [Fintype.card_sum, card_halves, Fintype.card_fin]; omega)
  refine ⟨a, fun i k => l (D · i (e k)), fun g k => l (u · (z, g • z) (e k)), fun i => ?_⟩
  let d' := (Equiv.sumProdDistrib (Fin a) _ (r i).ι).trans ((Equiv.refl _).sumCongr (Equiv.sigmaProdDistrib (Half (B := B) (F := F)) _))
  have sol {R : Type} [CommRing R] [Algebra Λ R] (ρ : MatRep F.G (r i).ι R) (M : Type) [AddCommGroup M] [Module R M] [Module Λ M] [IsScalarTower Λ R M] (b) :
    (Eqns.symbol (inertiaOff F.G S.set) (tames S)).Sol Λ (fun g => ρ.tensor M g) b ↔ b ∈ ρ.H1 Λ S.set (tames S) M := Eqns.sol_symbol
  refine (model_eq (B := B) (r i).h ((P.presents (bounded_of_primeSet _ (C.Gal.Koszul₄.primeSet d)) (r i).h.cont hp (le i)
    (F := (r i).ρ.H1 Λ S.set (tames S)) (sol _)).reindex (.refl _) (d'.symm.trans (e.prodCongr (.refl _)))) hz).imp fun w h A _ f c cyc => ?_
  rw [h f c cyc, ← det_submatrix_equiv_self d']
  refine congrArg (f w * det ·) ?_
  ext ⟨x | x, _⟩ ⟨y | y, _⟩ <;> simp only [comp_apply, big, hl] <;> rfl

variable {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

structure Split (X : Matrix ι ι₁ A) (N : Matrix ι₂ ι A) (R : Matrix ι₁ ι A) (s : Matrix ι ι₂ A) : Prop where
  RX : R * X = 1
  Rs : R * s = 0
  NMulX : N * X = 0
  Ns : N * s = 1
  sum : X * R + s * N = 1

variable (n) in
def kr {α β : Type} (f : Λ →+* A) (X : Matrix α β Λ) : Matrix (n × α) (n × β) A := 1 ⊗ₖ X.map f

variable {X : Matrix ι ι₁ Λ} {N : Matrix ι₂ ι Λ} {R : Matrix ι₁ ι Λ} {s : Matrix ι ι₂ Λ} {ρ₁ : MatRep F.G ι₁ Λ} {ρ₂ : MatRep F.G ι₂ Λ} {f : Λ →+* A}

variable (n f) in
theorem Split.kr (h : Split X N R s) : Split (kr n f X) (kr n f N) (kr n f R) (kr n f s) := by
  constructor <;> simp only [Det.kr, ← mul_kronecker_mul, ← Matrix.map_mul, ← kronecker_add, ← Matrix.map_add f f.map_add, h.1, h.2, h.3, h.4, h.5] <;> simp

theorem exists_split (inj : Function.Injective X.mulVec) (ex : Function.Exact X.mulVec N.mulVec) (surj : Function.Surjective N.mulVec) : ∃ R s, Split X N R s := by
  obtain ⟨s, Ns⟩ := mulVec_surjective_iff_exists_right_inverse.1 surj
  have NX : N * X = 0 := ext_iff_mulVec.2 fun y => by simpa using ex.apply_apply_eq_zero y
  have z : N * (1 - s * N) = 0 := by simp [Matrix.mul_sub, ← Matrix.mul_assoc, Ns]
  choose R hR using fun k => (ex ((1 - s * N : Matrix ι ι Λ) · k)).1 (funext fun i => congrFun₂ z i k)
  obtain ⟨R, e⟩ : ∃ R : Matrix ι₁ ι Λ, X * R = 1 - s * N := ⟨(of R)ᵀ, Matrix.ext fun i k => congrFun (hR k) i⟩
  have can {α : Type} {U V : Matrix ι₁ α Λ} (e : X * U = X * V) : U = V :=
    Matrix.ext fun i k => congrFun (@inj (U · k) (V · k) (funext fun i => congrFun₂ e i k)) i
  refine ⟨R, s, can ?_, can ?_, NX, Ns, by simp [e]⟩ <;> rw [← Matrix.mul_assoc, e] <;> simp [Matrix.sub_mul, Matrix.mul_assoc, NX, Ns]

theorem ev_mul (h : ∀ g, ρ g * X = X * ρ₁ g) (y) : ev ρ y * X = X * ev ρ₁ y := by
  induction y using MonoidAlgebra.induction_linear <;> simp [Matrix.add_mul, Matrix.mul_add, *]

omit [DecidableEq ι] in
theorem formVal_mulVec_eq_sum {α : Type} (W : Matrix α n A) (c : n → Form G ι A) (i z) : Form.val (mvec W c i) z = ∑ k, W i k * (c k).val z := by simp [val_eq, mvec]

include ne in
theorem xi_split (h : ρ.IsRep Λ S.set) (h₁ : ρ₁.IsRep Λ S.set) (h₂ : ρ₂.IsRep Λ S.set) (sp : Split X N R s) (hX : ∀ g, ρ g * X = X * ρ₁ g)
    (hN : ∀ g, ρ₂ g * N = N * ρ g) {c : Conds B F ι A} {c₁ c₂} (k : Cyc f ρ c) (k₁ : Cyc (B := B) f ρ₁ c₁) (k₂ : Cyc (B := B) f ρ₂ c₂)
    (e₁ : ∀ v i, c₁ v i = Form.comp (mvec (kr _ f R) (c v) i) (X.map f)) (e₂ : ∀ v i, mvec (kr _ f N) (c v) i = (c₂ v i).comp (N.map f)) :
    Associated (xi f ρ S c) (xi f ρ₁ S c₁ * xi f ρ₂ S c₂) := by
  obtain ⟨n, D, y, H⟩ := exists_univ B ne ![⟨ρ, h⟩, ⟨ρ₁, h₁⟩, ⟨ρ₂, h₂⟩]
  choose w H using H
  replace H := fun i c k => (Associated.of_eq (H i f c k)).trans (associated_unit_mul_left _ _ ((w i).isUnit.map f))
  refine ((H 0 c k).trans (.of_eq ?_)).trans ((H 1 c₁ k₁).mul_mul (H 2 c₂ k₂)).symm
  show (comp _ _ _ _ _ (big f ρ D y c)).det = (comp _ _ _ _ _ (big f ρ₁ D y c₁)).det * (comp _ _ _ _ _ (big f ρ₂ D y c₂)).det
  have tri {m : Type} [Fintype m] [DecidableEq m] {U : Matrix m m (Matrix ι ι A)} {U₁ : Matrix m m (Matrix ι₁ ι₁ A)} {U₂ : Matrix m m (Matrix ι₂ ι₂ A)}
      (a : ∀ i k, U₁ i k = R.map f * U i k * X.map f) (b : ∀ i k, N.map f * U i k = U₂ i k * N.map f) :
      (comp _ _ _ _ _ U).det = (comp _ _ _ _ _ U₁).det * (comp _ _ _ _ _ U₂).det := by
    have K := sp.kr m f
    have a : kr m f R * comp _ _ _ _ _ U * kr m f X = comp _ _ _ _ _ U₁ := by ext; simp [kr, mul_apply, Fintype.sum_prod_type, one_apply, a]
    have b : kr m f N * comp _ _ _ _ _ U = comp _ _ _ _ _ U₂ * kr m f N := by
      ext i k; simpa [kr, mul_apply, Fintype.sum_prod_type, one_apply] using congrFun₂ (b i.1 k.1) i.2 k.2
    rw [← det_conj_of_mul_eq_one (M := fromRows (kr m f R) (kr m f N)) (M' := fromCols (kr m f X) (kr m f s))
      (by rw [fromRows_mul_fromCols, K.1, K.2, K.3, K.4, fromBlocks_one]) (by rw [fromCols_mul_fromRows, K.5]), fromRows_mul, fromRows_mul_fromCols, a, b]
    simp only [Matrix.mul_assoc, K.3, K.4, Matrix.mul_zero, Matrix.mul_one, det_fromBlocks_zero₂₁]
  have right {G α β : Type} [Fintype α] [Fintype β] (d : Form G α A) {U : G → Matrix α α Λ} {V : G → Matrix β β Λ} {X : Matrix α β Λ} (e : ∀ g, U g * X = X * V g) (l) :
      (d.comp (X.map f)).val (fun g k => f (V g k l)) = ∑ a, d.val (fun g k => f (U g k a)) * f (X a l) := by
    refine (val_comp ..).trans (.trans (congrArg (moduleFormValue (M := A) d) (a₁ := fun g => X.map f *ᵥ fun k => f (V g k l)) (funext₂ fun g k => ?_)) (mval_mvec_eq_sum_smul d (fun g => (U g).map f) fun a => f (X a l)))
    simpa [mul_apply, mvec, mulVec, dotProduct] using congrArg f (congrFun₂ (e g).symm k l)
  apply tri <;> rintro (a | ⟨v, a⟩) b <;> simp only [big]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.mul_assoc, ev_mul hX, ← Matrix.mul_assoc, sp.1, Matrix.one_mul]
  · ext i l
    rw [of_apply, e₁, right _ fun _ => ev_mul hX _]
    simp [formVal_mulVec_eq_sum, kr, mul_apply, Fintype.sum_prod_type, one_apply]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, ev_mul hN]
  · ext i l
    refine .trans ?_ (right (c₂ v (a, i)) (fun g => ev_mul hN (y (B.loc F.K v.emb g) b)) l)
    simp [← e₂, formVal_mulVec_eq_sum, kr, mul_apply, Fintype.sum_prod_type, one_apply]

variable (ι) in
def each (c : Conds B F Unit A) : Conds B F ι A := fun v i => (c v (i.1, ())).comp (of fun _ => Pi.single i.2 1)

omit [B.Over F.G] in
theorem val_each (c : Conds B F Unit A) (v i z) : (each ι c v i).val z = (c v (i.1, ())).val fun g _ => z g i.2 := by
  rw [each, val_comp]; congr 1; ext; simp [mulVec]

include ne in
theorem xi_prod (h : ρ.IsRep Λ S.set) {r : ι → MatRep F.G Unit Λ} (hr : ∀ i, (r i).IsRep Λ S.set)
    (e : ∀ g, (ρ g).charpolyRev = (diagonal fun i => r i g () ()).charpolyRev) {c : Conds B F Unit A} (k : Cyc f ρ (each ι c)) (k' : ∀ i, Cyc f (r i) c) :
    ∃ w : Λˣ, ∏ i, xi f (r i) S c = f w * xi f ρ S (each ι c) := by
  obtain ⟨n, D, y, H⟩ := exists_univ B ne fun i : Option ι => i.elim ⟨ρ, h⟩ fun i => ⟨r i, hr i⟩
  choose w H using H
  have H₀ : xi f ρ S _ = _ * (comp _ _ _ _ _ (big f ρ D y (each ι c))).det := H none f _ k
  have H₁ (i) : xi f (r i) S _ = _ * (comp _ _ _ _ _ (big f (r i) D y c)).det := H (some i) f c (k' i)
  refine ⟨(∏ i, w (some i)) * (w none)⁻¹, ?_⟩
  simp only [H₀, H₁, ← mul_assoc, ← f.map_mul, Units.val_mul, Units.inv_mul_cancel_right, Finset.prod_mul_distrib, Units.coe_prod, map_prod]
  let χ : F.G →* Matrix ι ι Λ := ⟨⟨fun g => diagonal fun i => r i g () (), by simp⟩, by simp [mul_apply]⟩
  have eχ (x) : ev χ x = diagonal fun i => ev (r i) x () () := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single g n => simp [χ, ← diagonal_smul]
  let φ (ρ : MatRep F.G ι Λ) := MonoidAlgebra.lift A _ _ (ρ.map f)
  have up (x) : ∃ x', ∀ ρ, φ ρ x' = (ev ρ x).map f := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb => obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro ha hb; exact ⟨a + b, by simp [ha, hb, Matrix.map_add]⟩
    | single g n => exact ⟨.single g (f n), fun ρ => by ext; simp [φ]⟩
  choose up hu using up
  have U (a b) : ∃ x, ∀ ρ, φ ρ x = big f ρ D y (each ι c) a b := by
    obtain a | ⟨v, a⟩ := a; · exact ⟨_, hu _⟩
    refine ⟨(c v (a, ())).sum fun g t => t • up (y (B.loc F.K v.emb g.1) b), fun ρ => ?_⟩
    ext; simp only [big, val_each]; simp [Finsupp.sum, hu, Form.val, Matrix.sum_apply]
  choose U hU using U
  replace hU (ρ) : (of U).map (φ ρ).toRingHom = _ := Matrix.ext (hU · · ρ)
  rw [← hU]
  refine congrArg _ (((Amitsur.compare (φ ρ).toRingHom (φ χ).toRingHom fun x => ?_).2 (of U)).trans ?_).symm
  · induction x using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single g n =>
      have map (X : Matrix ι ι Λ) : (X.map f).charpolyRev = X.charpolyRev.map f := by
        rw [charpolyRev, charpolyRev, ← Polynomial.coe_mapRingHom, RingHom.map_det, map_sub, map_one]; congr 2; ext1; simp
      refine AddSubmonoid.subset_closure (?_ : _ = _)
      simp [φ, Amitsur.charpolyRev_smul, MatRep.map, map, e, χ, -diagonal_map]
  show (comp _ _ _ _ _ ((of U).map (φ χ).toRingHom)).det = _
  rw [hU, Finset.prod_congr rfl fun i _ => (det_submatrix_equiv_self (Equiv.prodPUnit _).symm _).symm, ← det_blockDiagonal]
  refine congrArg det ?_
  ext ⟨a | a, i⟩ ⟨b, l⟩ <;> by_cases h : i = l <;> simp [big, val_each, eχ, blockDiagonal_apply, h] <;> simp [Form.val]

end ArtinAllFields.EF.MC.Det
