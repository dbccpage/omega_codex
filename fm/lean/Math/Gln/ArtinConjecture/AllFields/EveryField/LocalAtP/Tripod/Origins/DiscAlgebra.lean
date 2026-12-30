import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.ExponentAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Operations
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.NilpotentBases
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.TripodOrigins
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J J' : Type} [Fintype J] [Fintype J'] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)}
  {π : Equiv.Perm (Fin (n + 1))} {a : J}
variable {R R' Λ : Type} [CommRing R] [CommRing R'] [CommRing Λ] [Algebra Λ R] {τ : Fin n ⊕ J → R} {P : Pl D J n R} {I : Ideal R}

def re (τ : Fin n ⊕ J' → R) (P : Pl D J n R) : Pl D J' n R := ⟨{ P.toSol with t := τ ∘ .inl }, τ ∘ .inr, P.r⟩
variable (J') in
def unl (P : Pl D J n R) : Pl D J' n R := ⟨P.toSol, 0, P.r⟩
theorem prm_re_eq (τ : Fin n ⊕ J' → R) : parameters₂ (re τ P) = τ := Sum.elim_comp_inl_inr τ
theorem comp_prm_eq_prm_map (f : R → R') : f ∘ parameters₂ P = parameters₂ (P.map f) := Sum.comp_elim ..
theorem unl_map_comm (f : R →+* R') : (unl J' P).map f = unl J' (P.map f) := congrArg (Pl.mk _ · _) (funext fun _ => f.map_zero)
theorem unl_co_mem (m : ∀ a, P.co a ∈ I) : ∀ a, (unl J' P).co a ∈ I
  | .inl a => m (.inl a)
  | .inr (.inl _) => I.zero_mem
  | .inr (.inr a) => m (.inr (.inr a))

theorem scaledStructureConst_sq (ok : d.Ok) (ha : d a = disc n ()) {l : J → R} (z : l a = 0) (t i m k) : scaledStructureConst d t l i m k = if i = m ∨ m = k then 1 else 0 := by
  split_ifs with h
  · obtain rfl | rfl := h <;> simp [scaledStructureConst, ok.self]
  · rw [scaledStructureConst, Finset.prod_eq_zero (Finset.mem_univ a), mul_zero]
    rw [z, zero_pow]; simp only [ha, disc]; split_ifs <;> first | tauto | omega

theorem isPl_re_of_l_eq_zero {d' : Exp J' n} {a'} (s : IsPlainSolution d H Λ S P) (ok : d.Ok) (ok' : d'.Ok) (ha : d a = disc n ()) (ha' : d' a' = disc n ()) (z : P.l a = 0)
    (τ : Fin n ⊕ J' → R) (z' : τ (.inr a') = 0) : IsPlainSolution d' H Λ S (re τ P) := by
  have h : scaledMul d' (re τ P).t (re τ P).l = scaledMul d P.t P.l := by ext; simp only [dmul_apply_eq_sum, scaledStructureConst_sq ok ha z, scaledStructureConst_sq ok' ha' (l := (re τ P).l) z']
  have st : star D d' (re τ P).t (re τ P).l = star D d P.t P.l := by unfold star; rw [h]
  refine ⟨⟨s.δ_mul, s.δ_cont, s.δ_tors, s.c_e, s.c_one, ?_, s.c_cont, ?_⟩, s.junk, ?_, s.cont, s.x, s.unr, ?_, s.η_zero, s.j_e, ?_, ?_⟩ <;> simp only [Pl.mul, h, st]
  exacts [s.c_mul, s.link, s.mul, s.chart, s.frame, s.j_link]

theorem of_chart (ok : d.Ok) (t : Fin n → R) (l y) (η : Fin (n + 1) → R) :
    ScaledMatrixAlgebra.of ok t l (∑ i, η i • (scaledMul d t l y)^[i] 1) = Polynomial.aeval (ScaledMatrixAlgebra.of ok t l y) (poly η) := by
  simp only [poly, Polynomial.C_mul', map_sum, map_smul, ScaledMatrixAlgebra.of_iterate, map_pow, Polynomial.aeval_X]

theorem isPl_push_modByMonic_charpoly (s : IsPlainSolution d H Λ S P) {d' : Exp J' k} (ok : d.Ok) (ok' : d'.Ok) (u : P.Units d) (f : Mat n R →ₗ[R] Mat k R) (e) {t l} {χ : TamePrime D.K → Polynomial R}
    (one : f 1 = 1) (mul : ∀ x y, f (scaledMul d P.t P.l x y) = scaledMul d' t l (f x) (f y)) (tr : ∀ g ∈ H, g ∉ D.E.E → ∀ y, (f y)ᵀ = f yᵀ)
    (ch : ∀ v, χ v = (toMat t (scale d' l (f (P.r (frob v.1) - 1)))).charpoly) : IsPlainSolution d' H Λ S (P.push f e t l fun v i => (poly (P.η v) %ₘ χ v).coeff i) := by
  refine s.push ok ok' u f e one mul tr (fun v => ?_) fun v z => by ext; simp [z, poly]
  let φ : ScaledMatrixAlgebra ok P.t P.l →ₐ[R] ScaledMatrixAlgebra ok' t l := .ofLinearMap ((ScaledMatrixAlgebra.of ok' t l).toLinearMap ∘ₗ f ∘ₗ (ScaledMatrixAlgebra.of ok P.t P.l).symm.toLinearMap) one mul
  have k (y) : ScaledMatrixAlgebra.of ok' t l (f y) = φ (ScaledMatrixAlgebra.of ok P.t P.l y) := rfl
  rw [s.chart, map_add, one, add_right_inj, ← (ScaledMatrixAlgebra.of ok' t l).injective.eq_iff, k, of_chart, of_chart, ch, (Summands₂.mon_charpoly _).poly_mod,
    ← Polynomial.aeval_algHom_apply, ← k, f.map_sub, one, Polynomial.aeval_modByMonic_eq_self_of_root (TwistedMatrixFreeness.cayley ..)]

theorem red_map (f : R →+* R') {χ : Polynomial R} (m : χ.Monic) (η : Fin (n + 1) → R) (i) : f ((poly η %ₘ χ).coeff i) = (poly (f ∘ η) %ₘ χ.map f).coeff i := by
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic _ m, Summands₂.map_poly]
theorem red_mem {χ : Polynomial R} (m : χ.Monic) {η : Fin (n + 1) → R} (h : ∀ i, η i ∈ I) (i) : (poly η %ₘ χ).coeff i ∈ I := by
  simp only [← Ideal.Quotient.eq_zero_iff_mem] at h ⊢
  rw [red_map _ m]; simp [poly, h]

theorem along_map (f : R →+* R') : (P.along e).map f = (P.map f).along e := by
  rw [Pl.along, Pl.push_map f (f := (·.submatrix e e)) (f' := (·.submatrix e e)) fun _ => rfl]
  refine congrArg₂ (Pl.push _ _ _ · _ ·) (funext fun _ => f.map_zero) (funext₂ fun v i => (red_map f (Polynomial.monic_prod_X_sub_C _ _) _ _).trans ?_)
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, f.map_sub, f.map_one]; rfl
theorem along_mem (inj : Injective e) (m : ∀ a, P.co a ∈ I) : ∀ a, (P.along e).co a ∈ I :=
  Pl.push_mem m (fun y h i j => by simpa [Matrix.one_apply, inj.eq_iff] using h (e i) (e j)) (fun _ => I.zero_mem) (fun a => m (.inr (.inl a)))
    fun v _ => red_mem (Polynomial.monic_prod_X_sub_C _ _) (fun i => m (.inl (.η v i))) _

theorem isPl_along_of_injective {P : Pl D Unit n R} (s : IsPlainSolution (disc n) H Λ S P) (u : P.Units (disc n)) (z : P.l () = 0) (inj : Injective e) : IsPlainSolution (disc k) H Λ S (P.along e) := by
  refine isPl_push_modByMonic_charpoly s disc_ok disc_ok u ⟨⟨(·.submatrix e e), fun _ _ => rfl⟩, fun _ _ => rfl⟩ e (Matrix.submatrix_one e inj) (fun x y => ?_) (fun _ _ _ _ => rfl) fun v => ?_
  · ext i j
    have c {n} := scaledStructureConst_sq (n := n) disc_ok rfl z
    show scaledMul (disc n) P.t P.l x y (e i) (e j) = scaledMul (disc k) 0 P.l (x.submatrix e e) (y.submatrix e e) i j
    simp only [Matrix.submatrix_apply, dmul_apply_eq_sum, c]
    refine (Fintype.sum_of_injective e inj _ _ (fun m h => ?_) (by simp only [inj.eq_iff, implies_true])).symm
    rw [if_neg (by rintro (rfl | rfl) <;> exact h ⟨_, rfl⟩), zero_mul, zero_mul]
  · show _ = (toMat 0 (scale (disc k) P.l ((P.r (frob v.1) - 1).submatrix e e))).charpoly
    rw [← Matrix.charpoly_diagonal]
    congr 1; ext i j; by_cases h : i = j <;> simp [toMat_apply, scale, disc, h, z]

theorem toK_push {f : Mat n R → Mat k R} (one : f 1 = 1) (e t) (l : J' → R) (η) : P.toK.push f e t l η = (P.push f e t l η).toK := by
  refine congrArg (Pl.mk _ _) (funext fun g => ?_)
  by_cases h : g ∈ D.K.G
  · exact (congrArg f (dif_pos h)).trans (Eq.symm (dif_pos h))
  · exact ((congrArg f (dif_neg h)).trans one).trans (Eq.symm (dif_neg h))

theorem toK_r (x : ∀ g, P.x g = ⟨P.r g, 0⟩) (g : D.K.G) : P.toK.r g = P.r g := (dif_pos g.2).trans (congrArg El.y (x g))

theorem toK_along (x : ∀ g, P.x g = ⟨P.r g, 0⟩) (inj : Injective e) : P.toK.along e = (P.along e).toK := by
  simp only [Pl.along, toK_r x]; exact toK_push (Matrix.submatrix_one e inj) ..

theorem flagged_push_toLoc (h : Flagged π P.toLoc) (mo : StrictMono (π.symm ∘ e)) (c : Fin (k + 1) → Fin (k + 1) → R) (one : ∀ i, c i i = 1) {t η} {l : J' → R} :
    Flagged 1 (P.push (fun y => .of fun i j => c i j * y (e i) (e j)) e t l η).toLoc := by
  refine ⟨h.w, fun v g i j o => mul_eq_zero_of_right (c i j) ?_, fun v g i => (congrArg₂ (· * ·) (one i) (h.chr v g (e i))).trans (one_mul _)⟩
  simpa using h.tri v g ((π.symm ∘ e) i) ((π.symm ∘ e) j) (by simpa only [Out, mo.lt_iff_lt] using o)

variable (d Q e τ a P) in
def unscaledFigure : Pl D Unit k R := P.push (figureMatrix d Q e (update τ (.inr a) 1)) e (figureParam d Q e τ) (fun _ => τ (.inr a))
  fun v i => (poly (P.η v) %ₘ (figureMatrix d ∅ e τ (P.x (frob v.1)).y - 1).charpoly).coeff i

theorem unscaledFigure_map (f : R →+* R') : (unscaledFigure d Q e a τ P).map f = unscaledFigure d Q e a (f ∘ τ) (P.map f) := by
  rw [unscaledFigure, Pl.push_map f (map_figureMatrix f), map_figureParam, comp_update, f.map_one]
  refine congrArg (Pl.push _ _ _ _ _) (funext₂ fun v i => (red_map f (Matrix.charpoly_monic _) _ _).trans ?_)
  rw [← Matrix.charpoly_map, Matrix.map_sub _ f.map_sub, map_figureMatrix, Matrix.map_one _ f.map_zero f.map_one]; rfl

theorem prod_update (τ : Fin n ⊕ J → R) (a : J) (c : _ → ℕ) : ∏ q, τ q ^ c q = τ (.inr a) ^ c (.inr a) * ∏ q, update τ (.inr a) 1 q ^ c q := by
  simp only [Fintype.prod_eq_mul_prod_compl (.inr a : Fin n ⊕ J), update_self, one_pow, one_mul]
  exact congrArg _ (Finset.prod_congr rfl fun q h => by rw [update_of_ne (by simpa using h)])

variable (h : IsFigure d Q Z e)
include h

theorem figureParam_mem (z : ∀ q ∈ Q, τ q ∈ I) (j) : figureParam d Q e τ j ∈ I := let ⟨q, m, l⟩ := h.pos j; I.mem_of_dvd (dvd_figureParam m l) (z q m)
theorem figureParam_zero (z : ∀ q ∈ Q, τ q = 0) : figureParam d Q e τ = 0 := funext (figureParam_mem (I := ⊥) h z)

theorem unscaledFigure_mem (m : ∀ a, P.co a ∈ I) (z : ∀ q ∈ insert (.inr a) Q, τ q ∈ I) : ∀ b, (unscaledFigure d Q e a τ P).co b ∈ I :=
  Pl.push_mem m (fun y k i j => by rw [figureMatrix_sub h.ok h.inj]; exact I.mul_mem_left _ (k _ _)) (figureParam_mem h fun q m => z q (.inr m)) (fun _ => z _ (.inl rfl))
    fun v _ => red_mem (Matrix.charpoly_monic _) (fun i => m (.inl (.η v i))) _

variable (ha : d a = disc n ())
include ha

theorem ex_disc (i j) : ex d (.inr a) (e i) (e j) = disc k () i j := by simp only [ex, Sum.elim_inr, ha, disc, h.inj.eq_iff]

theorem unscaledFigure_along (x : ∀ g, P.x g = ⟨P.r g, 0⟩) (z : ∀ q ∈ insert (.inr a) Q, τ q = 0) (o : ∀ q ∉ insert (.inr a) Q, q ∉ Z → τ q = 1) :
    unscaledFigure d Q e a τ P = (unl Unit P).along e := by
  have m : figureMatrix d Q e (update τ (.inr a) 1) = (·.submatrix e e) := by
    ext y i j
    rw [figureMatrix_apply, mon, Finset.prod_eq_one, one_mul]; · rfl
    intro q m
    replace m : q ∉ Q := by simpa using m
    by_cases b : q = .inr a; · simp [b]
    by_cases c : q ∈ Z
    · rw [h.unit q c m, pow_zero]
    · rw [update_of_ne b, o q (not_or_intro b m) c, one_pow]
  have c (y) : figureMatrix d ∅ e τ y - 1 = .diagonal fun i => y (e i) (e i) - 1 := by
    ext i j; by_cases b : i = j
    · simp [figureMatrix_apply, b, mon_self h.ok]
    have : τ (.inr a) ∣ mon d .univ τ (e i) (e j) := dvd_mon trivial (by simp [ex_disc h ha, disc, b])
    rw [z _ (.inl rfl), zero_dvd_iff] at this
    simp [figureMatrix_apply, b, this]
  simp only [unscaledFigure, m, c, Matrix.charpoly_diagonal, figureParam_zero h fun q m => z q (.inr m), z _ (.inl rfl), x]; rfl

variable (hQ : .inr a ∉ Q)
include hQ

theorem scale_figureMatrix_update (y) : scale (disc k) (fun _ => τ (.inr a)) (figureMatrix d Q e (update τ (.inr a) 1) y) = figureMatrix d Q e τ y := by
  ext i j
  simp only [scale, Matrix.of_apply, figureMatrix_apply, mon_eq, Fintype.prod_unique]
  rw [prod_update τ a, Set.indicator_of_mem (s := Qᶜ) hQ, ex_disc h ha, mul_assoc]

theorem unscaledFigure_toChain : (unscaledFigure d Q e a (parameters₂ P) P).toChain (disc k) = figureAux d Q e P := by
  rw [figureAux, ← show _ = figureMatrix d Q e (parameters₂ P) from funext (scale_figureMatrix_update h ha hQ)]; rfl

theorem isPl_unscaledFigure (hZ : .inr a ∉ Z) (s : IsPlainSolution d H Λ S P) (u : P.Units d) (z : ∀ q ∈ Z, parameters₂ P q = 0) (sy : H = D.K.G ∨ Symm d Q) :
    IsPlainSolution (disc k) H Λ S (unscaledFigure d Q e a (parameters₂ P) P) := by
  refine isPl_push_modByMonic_charpoly s h.ok disc_ok u (figureLinearMap d Q e _) e h.one (fun x y => ?_) (fun g m n y => ?_) fun v => ?_
  · ext i j
    have t : figureParam d Q e (update (parameters₂ P) (.inr a) 1) = figureParam d Q e (parameters₂ P) := by
      have this (i j) : mon d Q (update (parameters₂ P) (.inr a) 1) i j = mon d Q (parameters₂ P) i j :=
        Finset.prod_congr rfl fun q m => by rw [update_of_ne (ne_of_mem_of_not_mem (by simpa using m) hQ)]
      ext; simp only [figureParam, this]
    have := congrFun₂ (h.mul (t := update (parameters₂ P) (.inr a) 1 ∘ .inl) (l := update (parameters₂ P) (.inr a) 1 ∘ .inr)
      (fun q m => by rw [Sum.elim_comp_inl_inr, update_of_ne (ne_of_mem_of_not_mem m hZ), z q m])
      (.of fun b m => parameters₂ P (.inr a) ^ (ex d (.inr a) b m + ex d (.inr a) m (e j) - ex d (.inr a) b (e j)) * x b m) y) i j
    simp only [figureLinearMap_apply, figureMatrix_apply, dmul_apply_eq_sum, orderMul_apply, scaledStructureConst_eq (d := d), Sum.elim_comp_inl_inr, t, Matrix.of_apply] at this ⊢
    refine .trans (congrArg _ (Finset.sum_congr rfl fun m _ => ?_)) (this.trans (Finset.sum_congr rfl fun m _ => ?_))
    · rw [← parameters₂, prod_update (parameters₂ P) a]; ring
    · simp only [ex_disc h ha, scaledStructureConst, Fintype.prod_unique]; ring
  · ext i j
    exact congrArg (· * y (e j) (e i)) (Finset.prod_congr rfl fun q k => by rw [sy.resolve_left (fun c => n (D.K.le (c.le m))) q (by simpa using k)])
  · rw [figureLinearMap_apply, scale_figureMatrix_update h ha hQ, h.charpoly_eq, figureMatrix_sub h.ok h.inj, s.x]

end ArtinAllFields.EF.LocalAtP.TripodSolutions.TripodOrigins
