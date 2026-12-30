import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.DualTwist.RepresentationExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.DualTwistP4
open ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc Matrix

variable {p N d : ℕ} {E : CharactersWithLocalConditions.Fld} [NumberField E]

def TwistedContragredient (X : Side p E) (Φ : GA E N →* Matrix (Fin d) (Fin d) ℂ) : GA E N →* Matrix (Fin d) (Fin d) ℂ where
  toFun g := (Φ (X.nat g)⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by rw [map_mul X.nat, _root_.mul_inv_rev, map_mul, transpose_mul]

def Reg (h : ((E →+* ℂ) → GL (Fin N) ℂ) → ℂ) : Prop :=
  ∃ (M : ℕ) (Q : MvPolynomial ((E →+* ℂ) × Fin N × Fin N) ℂ),
    ∀ x : (E →+* ℂ) → GL (Fin N) ℂ, h x * (∏ τ, (x τ).val.det) ^ M = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) Q

def determinantProductPolynomial : MvPolynomial ((E →+* ℂ) × Fin N × Fin N) ℂ :=
  ∏ τ : E →+* ℂ, (Matrix.of fun a b => MvPolynomial.X (τ, a, b)).det

omit [NumberField E] in
theorem eval_det (τ : E →+* ℂ) (x : (E →+* ℂ) → GL (Fin N) ℂ) :
    MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (Matrix.of fun a b => MvPolynomial.X (τ, a, b)).det = (x τ).val.det := by
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp

theorem eval_determinantProductPolynomial₂ (x : (E →+* ℂ) → GL (Fin N) ℂ) :
    MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) determinantProductPolynomial = ∏ τ, (x τ).val.det := by
  simp only [determinantProductPolynomial, map_prod, eval_det]

theorem Reg.const (c : ℂ) : Reg (N := N) (E := E) fun _ => c := ⟨0, .C c, by simp⟩

theorem Reg.raise {h : ((E →+* ℂ) → GL (Fin N) ℂ) → ℂ} {M M' : ℕ} (le : M ≤ M') {Q}
    (e : ∀ x : (E →+* ℂ) → GL (Fin N) ℂ, h x * (∏ τ, (x τ).val.det) ^ M = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) Q)
    (x : (E →+* ℂ) → GL (Fin N) ℂ) :
    h x * (∏ τ, (x τ).val.det) ^ M' = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (Q * determinantProductPolynomial ^ (M' - M)) := by
  rw [map_mul, map_pow, ← e, eval_determinantProductPolynomial₂, mul_assoc, ← pow_add, Nat.add_sub_cancel' le]

theorem Reg.add {f g : ((E →+* ℂ) → GL (Fin N) ℂ) → ℂ} : Reg f → Reg g → Reg fun x => f x + g x :=
  fun ⟨M, Q, h⟩ ⟨M', Q', h'⟩ => ⟨max M M', _, fun x => by
    rw [add_mul, Reg.raise (le_max_left M M') h, Reg.raise (le_max_right M M') h', ← map_add]⟩

theorem Reg.mul {f g : ((E →+* ℂ) → GL (Fin N) ℂ) → ℂ} : Reg f → Reg g → Reg fun x => f x * g x :=
  fun ⟨M, Q, h⟩ ⟨M', Q', h'⟩ => ⟨M + M', Q * Q', fun x => by rw [map_mul, ← h, ← h', pow_add]; ring⟩

theorem Reg.pow {f : ((E →+* ℂ) → GL (Fin N) ℂ) → ℂ} (h : Reg f) : ∀ n : ℕ, Reg fun x => f x ^ n
  | 0 => by simpa using Reg.const 1
  | n + 1 => by simpa only [pow_succ] using (h.pow n).mul h

theorem Reg.prod {α : Type} (s : Finset α) {f : α → ((E →+* ℂ) → GL (Fin N) ℂ) → ℂ} (h : ∀ i ∈ s, Reg (f i)) :
    Reg fun x => ∏ i ∈ s, f i x := by
  induction s using Finset.induction with
  | empty => simpa using Reg.const 1
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (h i (s.mem_insert_self i)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Reg.eval {κ : Type} {f : κ → ((E →+* ℂ) → GL (Fin N) ℂ) → ℂ} (h : ∀ i, Reg (f i)) (q : MvPolynomial κ ℂ) :
    Reg fun x => MvPolynomial.eval (fun i => f i x) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa using Reg.const c
  | add a b ha hb => simpa only [map_add] using ha.add hb
  | mul_X a i ha => simpa only [map_mul, MvPolynomial.eval_X] using ha.mul (h i)

theorem Reg.entry (τ : E →+* ℂ) (a b : Fin N) : Reg fun x => (x τ).val a b :=
  ⟨0, .X (τ, a, b), fun x => by simp⟩

theorem Reg.det (τ : E →+* ℂ) : Reg (N := N) fun x => (x τ).val.det :=
  ⟨0, _, fun x => by rw [pow_zero, mul_one]; exact (eval_det τ x).symm⟩

theorem Reg.detInv (τ : E →+* ℂ) : Reg (N := N) fun x => ((x τ).val.det)⁻¹ := by
  refine ⟨1, ∏ τ' ∈ Finset.univ.erase τ, (Matrix.of fun a b => MvPolynomial.X (τ', a, b)).det, fun x => ?_⟩
  simp only [map_prod, eval_det, pow_one]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ τ), inv_mul_cancel_left₀ (isUnits_det_units (x τ)).ne_zero]

omit [NumberField E] in
theorem eval_adj (τ : E →+* ℂ) (x : (E →+* ℂ) → GL (Fin N) ℂ) (a b : Fin N) :
    MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) ((Matrix.of fun a b => MvPolynomial.X (τ, a, b)).adjugate a b) =
      (x τ).val.adjugate a b := by
  have h2 := congrFun (congrFun (RingHom.map_adjugate (MvPolynomial.eval fun z => (x z.1).val z.2.1 z.2.2)
    (Matrix.of fun a b => MvPolynomial.X (τ, a, b))) a) b
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply] at h2
  refine h2.trans ?_
  congr 1
  ext i j
  simp

omit [NumberField E] in
theorem inv_entry (τ : E →+* ℂ) (x : (E →+* ℂ) → GL (Fin N) ℂ) (a b : Fin N) :
    (x τ)⁻¹.val a b = ((x τ).val.det)⁻¹ * (x τ).val.adjugate a b := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]

theorem Reg.adj (τ : E →+* ℂ) (a b : Fin N) : Reg fun x => (x τ).val.adjugate a b :=
  ⟨0, (Matrix.of fun a b => MvPolynomial.X (τ, a, b)).adjugate a b, fun x => by rw [pow_zero, mul_one, eval_adj]⟩

theorem Reg.invEntry (τ : E →+* ℂ) (a b : Fin N) : Reg fun x => (x τ)⁻¹.val a b :=
  (funext fun x => inv_entry τ x a b : (fun x : (E →+* ℂ) → GL (Fin N) ℂ => (x τ)⁻¹.val a b) = _) ▸
    (Reg.detInv τ).mul (Reg.adj τ a b)

theorem dense {κ : Type} (Q : MvPolynomial ((E →+* ℂ) × κ) ℂ)
    (h : ∀ u : κ → E, MvPolynomial.eval (fun z => z.1 (u z.2)) Q = 0) (x : (E →+* ℂ) × κ → ℂ) :
    MvPolynomial.eval x Q = 0 := by
  let B := NumberField.canonicalEmbedding.latticeBasis E
  let e := fun l => NumberField.integralBasis E l
  let Q' : MvPolynomial (κ × Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers E)) ℂ :=
    MvPolynomial.bind₁ (fun z => ∑ l, MvPolynomial.C (z.1 (e l)) * MvPolynomial.X (z.2, l)) Q
  have ev' : ∀ c, MvPolynomial.eval c Q' = MvPolynomial.eval (fun z => ∑ l, z.1 (e l) * c (z.2, l)) Q := fun c => by
    show MvPolynomial.eval₂Hom (RingHom.id ℂ) c (MvPolynomial.bind₁ _ Q) = _
    rw [MvPolynomial.eval₂Hom_bind₁]
    show MvPolynomial.eval _ Q = _
    congr 2
    funext z
    simp [map_sum]
  have zero : Q' = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℤ → ℂ)) (fun _ => Set.infinite_range_of_injective Int.cast_injective) fun c hc => ?_
    choose n hn using fun i => hc i (Set.mem_univ i)
    rw [map_zero, ev', ← h fun z => ∑ l, (n (z, l) : E) * e l]
    congr 2
    funext z
    simp [← hn, mul_comm]
  have hx : x = fun z => ∑ l, z.1 (e l) * (B.repr fun τ => x (τ, z.2)) l := by
    funext z
    have := congrFun (B.sum_repr fun τ => x (τ, z.2)) z.1
    rw [Finset.sum_apply] at this
    refine this.symm.trans (Finset.sum_congr rfl fun l _ => ?_)
    simp [B, e, mul_comm]
  rw [hx, ← ev' fun i => (B.repr fun τ => x (τ, i.1)) i.2, zero, map_zero]

theorem Reg.zero_of_rat {f : ((E →+* ℂ) → GL (Fin N) ℂ) → ℂ} (hf : Reg f)
    (h : ∀ γ : GL (Fin N) E, f (fun τ => GeneralLinearGroup.map τ γ) = 0) (x : (E →+* ℂ) → GL (Fin N) ℂ) : f x = 0 := by
  obtain ⟨M, Q, hQ⟩ := hf
  have := dense (Q * determinantProductPolynomial) (fun u => ?_) fun z => (x z.1).val z.2.1 z.2.2
  · rw [map_mul, eval_determinantProductPolynomial₂, ← hQ, mul_eq_zero, mul_eq_zero] at this
    have ne : (∏ τ, (x τ).val.det) ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ => (isUnits_det_units (x τ)).ne_zero
    rcases this with (h | h) | h
    · exact h
    · exact absurd h (pow_ne_zero _ ne)
    · exact absurd h ne
  · rcases eq_or_ne (Matrix.of fun a b => u (a, b)).det 0 with hd | hd
    · rw [map_mul, determinantProductPolynomial, map_prod]
      refine mul_eq_zero_of_right _ ?_
      refine Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary (E →+* ℂ))) ?_
      rw [RingHom.map_det]
      refine Eq.trans ?_ ((congrArg (Classical.arbitrary (E →+* ℂ)) hd).trans (map_zero _))
      rw [RingHom.map_det]
      congr 1
      ext a b
      simp
    · let γ := GeneralLinearGroup.mkOfDetNeZero _ hd
      have := hQ fun τ => GeneralLinearGroup.map τ γ
      rw [h, zero_mul] at this
      rw [map_mul, mul_eq_zero]
      exact .inl this.symm

theorem Reg.sum {α : Type} (s : Finset α) {f : α → ((E →+* ℂ) → GL (Fin N) ℂ) → ℂ} (h : ∀ i ∈ s, Reg (f i)) :
    Reg fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.induction with
  | empty => simpa using Reg.const 0
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (s.mem_insert_self i)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Reg.comp {f : ((E →+* ℂ) → GL (Fin N) ℂ) → ℂ} (hf : Reg f)
    (φ : ((E →+* ℂ) → GL (Fin N) ℂ) → ((E →+* ℂ) → GL (Fin N) ℂ))
    (h : ∀ τ a b, Reg fun x => (φ x τ).val a b) (hd : ∀ τ, Reg fun x => ((φ x τ).val.det)⁻¹) : Reg fun x => f (φ x) := by
  obtain ⟨M, Q, hQ⟩ := hf
  have e : ∀ x, MvPolynomial.eval (fun z => (φ x z.1).val z.2.1 z.2.2) Q * (∏ τ, ((φ x τ).val.det)⁻¹) ^ M = f (φ x) := fun x => by
    have ne : (∏ τ, (φ x τ).val.det) ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ => (isUnits_det_units (φ x τ)).ne_zero
    rw [← hQ (φ x), Finset.prod_inv_distrib, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ne), mul_one]
  have h1 : Reg fun x => MvPolynomial.eval (fun z => (φ x z.1).val z.2.1 z.2.2) Q :=
    Reg.eval (f := fun z : (E →+* ℂ) × Fin N × Fin N => fun x => (φ x z.1).val z.2.1 z.2.2) (fun z => h z.1 z.2.1 z.2.2) Q
  have h2 : Reg fun x => (∏ τ, ((φ x τ).val.det)⁻¹) ^ M :=
    Reg.pow (f := fun x => ∏ τ, ((φ x τ).val.det)⁻¹) (Reg.prod (f := fun τ x => ((φ x τ).val.det)⁻¹) Finset.univ fun τ _ => hd τ) M
  exact (funext e) ▸ h1.mul h2

theorem Reg.mulLeft {f : ((E →+* ℂ) → GL (Fin N) ℂ) → ℂ} (hf : Reg f) (y : (E →+* ℂ) → GL (Fin N) ℂ) :
    Reg fun x => f (y * x) :=
  hf.comp _ (fun τ a b => by
      simpa [Matrix.mul_apply] using Reg.sum Finset.univ fun c _ => (Reg.const ((y τ).val a c)).mul (Reg.entry τ c b))
    fun τ => by simpa [mul_comm] using (Reg.const ((y τ).val.det)⁻¹).mul (Reg.detInv τ)

theorem Reg.mulRight {f : ((E →+* ℂ) → GL (Fin N) ℂ) → ℂ} (hf : Reg f) (y : (E →+* ℂ) → GL (Fin N) ℂ) :
    Reg fun x => f (x * y) :=
  hf.comp _ (fun τ a b => by
      simpa [Matrix.mul_apply] using Reg.sum Finset.univ fun c _ => (Reg.entry τ a c).mul (Reg.const ((y τ).val c b)))
    fun τ => by simpa [mul_comm] using (Reg.const ((y τ).val.det)⁻¹).mul (Reg.detInv τ)

theorem mul_of_rat {R : ((E →+* ℂ) → GL (Fin N) ℂ) → Matrix (Fin d) (Fin d) ℂ} (hR : ∀ a c, Reg fun x => R x a c)
    (h : ∀ γ δ : GL (Fin N) E, R (fun τ => GeneralLinearGroup.map τ (γ * δ)) =
      R (fun τ => GeneralLinearGroup.map τ γ) * R (fun τ => GeneralLinearGroup.map τ δ))
    (x y : (E →+* ℂ) → GL (Fin N) ℂ) : R (x * y) = R x * R y := by
  have half : ∀ (δ : GL (Fin N) E) x, R (x * fun τ => GeneralLinearGroup.map τ δ) =
      R x * R (fun τ => GeneralLinearGroup.map τ δ) := fun δ x => Matrix.ext fun a c => by
    let yδ : (E →+* ℂ) → GL (Fin N) ℂ := fun τ => GeneralLinearGroup.map τ δ
    refine sub_eq_zero.1 (Reg.zero_of_rat (f := fun x => R (x * yδ) a c - (R x * R yδ) a c) ?_ (fun γ => ?_) x)
    · simpa [sub_eq_add_neg, Matrix.mul_apply] using ((hR a c).mulRight yδ).add ((Reg.const (-1)).mul
        (Reg.sum Finset.univ fun e _ => (hR a e).mul (Reg.const (R yδ e c))))
    · have e := h γ δ
      simp only [map_mul] at e
      exact sub_eq_zero.2 (congrFun (congrFun e a) c)
  refine Matrix.ext fun a c => sub_eq_zero.1 (Reg.zero_of_rat (f := fun y => R (x * y) a c - (R x * R y) a c) ?_ (fun δ => ?_) y)
  · simpa [sub_eq_add_neg, Matrix.mul_apply] using ((hR a c).mulLeft x).add ((Reg.const (-1)).mul
      (Reg.sum Finset.univ fun e _ => (Reg.const (R x a e)).mul (hR e c)))
  · exact sub_eq_zero.2 (congrFun (congrFun (half δ x) a) c)

variable {m : ℕ} {T : Set (Pl E)} (τ : Fin m → (Af E →+* ℂ)) (X : Side p E)

def diagonalComplexEmbedding (i : Fin m) : E →+* ℂ := (τ i).comp (algebraMap E (Af E))

variable (T) in
def comp' (x : (E →+* ℂ) → GL (Fin N) ℂ) (i : Fin m) : GL (Fin N) ℂ :=
  if τ i (idem T) = 0 then 1 else if τ i (idem X.P) = 0 then (x (diagonalComplexEmbedding τ i))⁻¹
    else GeneralLinearGroup.mkOfDetNeZero ((x (diagonalComplexEmbedding τ i)).val)ᵀ (by rw [det_transpose]; exact (isUnits_det_units _).ne_zero)

theorem tau_idem (i : Fin m) (S : Set (Pl E)) : τ i (idem S) = 0 ∨ τ i (idem S) = 1 := by
  rcases eq_or_ne (τ i (idem S)) 0 with h | h
  · exact .inl h
  · refine .inr (mul_left_cancel₀ h ?_)
    rw [← map_mul, idem_sq, mul_one]

theorem tau_compl (i : Fin m) (S : Set (Pl E)) : τ i (idem Sᶜ) = 1 - τ i (idem S) := by
  rw [eq_sub_iff_add_eq, ← map_add, ← map_one (τ i)]
  exact congrArg (τ i) (ArtinSoluble.Z.K.Ad.ev_ext fun w => by by_cases h : w ∈ S <;> simp [ArtinSoluble.Z.K.Ad.ev_idem, h])

theorem val_nat' (g : GA E N) : (X.nat g).val = idem X.P • (g⁻¹.val)ᵀ + idem X.Pᶜ • g.val := by
  simp [Side.nat, val_mix, contra]

theorem comp'_rat (γ : GeneralLinearOver E N) : (fun i => (comp' T τ X (fun t => GeneralLinearGroup.map t γ) i).val) =
    mats T τ (X.emb γ)⁻¹ := by
  funext i
  rw [mats_eq]
  simp only [val_part']
  rcases tau_idem τ i T with h | h
  · rw [comp', if_pos h]
    ext a b
    obtain rfl | n := eq_or_ne a b <;> simp [*]
  · rw [comp', if_neg (h ▸ one_ne_zero)]
    have e : (1 + idem T • ((X.emb γ)⁻¹.val - 1)).map (τ i) = ((X.emb γ)⁻¹.val).map (τ i) := by
      ext a b
      obtain rfl | n := eq_or_ne a b <;> simp [*]
    rw [e, show X.emb γ = X.nat (rat γ) from rfl, ← map_inv, ← map_inv, val_nat']
    rcases tau_idem τ i X.P with k | k
    · rw [if_pos k]
      ext a b
      simp [k, tau_compl, diagonalComplexEmbedding, rat, -Matrix.coe_units_inv, -map_inv]
      rw [← map_inv]
      rfl
    · rw [if_neg (k ▸ one_ne_zero)]
      ext a b
      simp [k, tau_compl, diagonalComplexEmbedding, rat]

variable (k : ℕ) (P : Fin d → Fin d → MvPolynomial (Fin m × Fin N × Fin N) ℂ)

theorem coefficientRep_algebraic (Φ : GA E N →* Matrix (Fin d) (Fin d) ℂ) (hΦ : ∀ g, Φ g = ExtendedRepMatrix (T := T) τ k P g) :
    ArtinGalois.RCt.IsAlgebraicRepresentationGL ((TwistedContragredient X Φ).comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N)) := by
  let R (x : (E →+* ℂ) → GL (Fin N) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
    ((((∏ i, (comp' T τ X x i).val.det) ^ k)⁻¹) • PolynomialMatrixEval P fun i => (comp' T τ X x i).val)ᵀ
  have hc : ∀ z : Fin m × Fin N × Fin N, Reg fun x => (comp' T τ X x z.1).val z.2.1 z.2.2 := fun z => by
    unfold comp'
    split_ifs
    · simpa using Reg.const _
    · exact Reg.invEntry _ _ _
    · simpa using Reg.entry (diagonalComplexEmbedding τ z.1) z.2.2 z.2.1
  have hd : ∀ i, Reg fun x => ((comp' T τ X x i).val.det)⁻¹ := fun i => by
    unfold comp'
    split_ifs
    · simpa using Reg.const 1
    · have e : ∀ x : (E →+* ℂ) → GL (Fin N) ℂ, ((x (diagonalComplexEmbedding τ i))⁻¹.val.det)⁻¹ = (x (diagonalComplexEmbedding τ i)).val.det := fun x => by
        rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_inv]
      convert Reg.det (N := N) (diagonalComplexEmbedding τ i) using 1
      funext x
      exact e x
    · simpa using Reg.detInv (diagonalComplexEmbedding τ i)
  have hR : ∀ a c, Reg fun x => R x a c := fun a c => by
    have := (Reg.pow (Reg.prod Finset.univ fun i _ => hd i) k).mul (Reg.eval hc (P c a))
    simpa [R, PolynomialMatrixEval, MvPolynomial.aeval_eq_eval, inv_pow, Finset.prod_inv_distrib] using this
  have hW : ∀ γ : GeneralLinearOver E N, (TwistedContragredient X Φ) (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N γ) = R fun t => GeneralLinearGroup.map t γ := fun γ => by
    show (Φ (X.nat (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N γ))⁻¹)ᵀ = _
    rw [hΦ, show X.nat (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N γ) = X.emb γ from rfl]
    simp only [R, ExtendedRepMatrix, DetProduct₄]
    rw [← comp'_rat (T := T) τ X γ]
  let R' : ((E →+* ℂ) → GL (Fin N) ℂ) →* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := R
      map_one' := by
        rw [show (1 : (E →+* ℂ) → GL (Fin N) ℂ) = fun t => GeneralLinearGroup.map t (1 : GeneralLinearOver E N) from funext fun t => (map_one _).symm,
          ← hW, map_one, map_one]
      map_mul' := mul_of_rat hR fun γ δ => by rw [← hW, ← hW, ← hW, map_mul, map_mul] }
  choose M Q hQ using id hR
  let M₀ := Finset.univ.sup fun z : Fin d × Fin d => M z.1 z.2
  refine ⟨R', M₀, fun a c => Q a c * determinantProductPolynomial ^ (M₀ - M a c), fun x a c => ?_, fun γ => hW γ⟩
  exact Reg.raise (h := fun x => R x a c) (Finset.le_sup (f := fun z : Fin d × Fin d => M z.1 z.2) (Finset.mem_univ (a, c))) (hQ a c) x

end ArtinAllFieldsProofs.EfAuto.DualTwistP4
