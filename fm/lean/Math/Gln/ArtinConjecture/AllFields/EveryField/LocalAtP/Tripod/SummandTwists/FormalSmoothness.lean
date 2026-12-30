import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SummandTwists.ComplementaryJets
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.SummandTwists
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
open LocalAtP.Smo (prt partMatrix_partMatrix)
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O J B B' Λ : Type} [CommRing O] {D : Setting p} {A : D.Cls} {n k k' : ℕ} {S : D.K.Lev} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)}
  {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {e' : Fin (k' + 1) → Fin (n + 1)} {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} [CommRing B] [CommRing B'] [CommRing Λ]
  {I : Set (Fin (n + 1))} {t : Fin n → B} {l : J → B} {τ : Fin n ⊕ J → B}

theorem trace_mul {ν a a' : B} (hν : ν * (k + 1) = 1) {y w y' w' : Mat k B} (u : IsUnit w.det) (u' : IsUnit w'.det) (f : B →+* B')
    (sq : ∀ a b, f a = 0 → f b = 0 → a * b = 0) (h : ∀ i j, f ((y - a • w) i j) = 0) (h' : ∀ i j, f ((y' - a' • w') i j) = 0) :
    f (ν * (y * w⁻¹).trace) = f a ∧ ν * (y * w⁻¹).trace * (ν * (y' * w'⁻¹).trace) = ν * (y * y' * (w * w')⁻¹).trace := by
  obtain ⟨m, z, e⟩ : ∃ m : Mat k B, (∀ i j, f (m i j) = 0) ∧ w⁻¹ * y = a • 1 + m :=
    ⟨w⁻¹ * (y - a • w), by simp [Matrix.mul_apply, h, -Matrix.sub_apply], by simp [mul_sub, u]⟩
  obtain ⟨m', z', e'⟩ : ∃ m : Mat k B, (∀ i j, f (m i j) = 0) ∧ y' * w'⁻¹ = a' • 1 + m :=
    ⟨(y' - a' • w') * w'⁻¹, by simp [Matrix.mul_apply, h', -Matrix.sub_apply], by simp [sub_mul, u']⟩
  have mm : m * m' = 0 := by ext; simp [Matrix.mul_apply, sq _ _ (z _ _) (z' _ _)]
  have t : f m.trace = 0 := by simp [Matrix.trace, z]
  have tt := sq _ m'.trace t (by simp [Matrix.trace, z'])
  rw [Matrix.mul_inv_rev, ← mul_assoc (y * y'), mul_assoc y, Matrix.trace_mul_cycle, Matrix.trace_mul_comm y, e, e']
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, mm, add_zero, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_succ]
  exact ⟨by rw [mul_add, mul_left_comm, hν]; simp [t], by grind⟩

theorem Two.exists_proj (h : Two d Q Z e e') [Algebra Λ B] (z : ∀ q ∈ Z, Sum.elim t l q = 0) (u : IsUnit (k' + 1 : B)) (f : B →+* B') (o : Surjective f)
    (sq : ∀ a b, f a = 0 → f b = 0 → a * b = 0) : ∃ (π : Mat n B → Mat n B → Mat n B) (G : Mat n B → Mat n B → Prop),
    (∀ {y w}, IsScaledMulUnit d t l w → (∃ a, prt (.range e') 1 (y.map f) = prt (.range e') a (w.map f)) → G y w) ∧
    (∀ {x y w}, (∃ a, x = prt (.range e') a (π y w)) → ∃ a, x = prt (.range e') a w) ∧
    (∀ a {w}, IsScaledMulUnit d t l w → π (prt (.range e') a w) w = prt (.range e') a w) ∧ (∀ {y w}, G y w → (π y w).map f = prt (.range e') 1 (y.map f)) ∧
    (∀ {y w y' w'}, G y w → G y' w' → scaledMul d t l (π y w) (π y' w') = π (scaledMul d t l y y') (scaledMul d t l w w')) ∧
    ∀ {T : Type} [TopologicalSpace T] {y w v : T → Mat n B}, (∀ g, scaledMul d t l (w g) (v g) = 1) → (∀ i j, IsCont Λ (y · i j)) → (∀ i j, IsCont Λ (w · i j)) →
      (∀ i j, IsCont Λ (v · i j)) → ∀ i j, IsCont Λ fun g => π (y g) (w g) i j := by
  obtain ⟨ν, hν⟩ := u.exists_left_inv
  obtain ⟨ρ, c, ent, one, mul⟩ : ∃ (ρ : Mat n B → Mat k' B) (c : Fin (k' + 1) → Fin (k' + 1) → B), (∀ y i j, ρ y i j = c i j * y (e' i) (e' j)) ∧ ρ 1 = 1 ∧
      ∀ x y, ρ (scaledMul d t l x y) = ρ x * ρ y :=
    ⟨fun y => toMat (figureParam d Q e' (Sum.elim t l)) (figureMatrix d Q e' (Sum.elim t l) y), _, fun _ _ _ => (mul_assoc _ _ _).symm, by simp [h.right.one], by simp [h.right.mul z, toMat_orderMul]⟩
  have inv {w v} (e : scaledMul d t l w v = 1) : ρ w * ρ v = 1 := by rw [← mul, e, one]
  have un {w} : IsScaledMulUnit d t l w → IsUnit (ρ w).det := fun ⟨v, e⟩ => Matrix.isUnit_det_of_right_inverse (inv e)
  have sm {y w : Mat n B} {a} (e : prt (.range e') 1 (y.map f) = prt (.range e') (f a) (w.map f)) (i j) : f ((ρ y - a • ρ w) i j) = 0 := by
    have := congrFun₂ e (e' i) (e' j)
    simp [prt] at this; simp [ent, this, mul_left_comm]
  refine ⟨fun y w => prt (.range e') (ν * (ρ y * (ρ w)⁻¹).trace) w, fun y w => IsUnit (ρ w).det ∧ ∃ a, prt (.range e') 1 (y.map f) = prt (.range e') (f a) (w.map f),
    fun u e => ⟨un u, o.exists.1 e⟩, fun ⟨a, e⟩ => ⟨_, e.trans partMatrix_partMatrix⟩, fun a w u => ?_, fun ⟨u, a, e⟩ => ?_, fun ⟨u, a, e⟩ ⟨u', a', k⟩ => ?_, fun e y w v i j => ?_⟩ <;> dsimp only
  · rw [show ρ (prt (.range e') a w) = a • ρ w by ext; simp [ent, prt, mul_left_comm]]
    simp [un u, mul_left_comm ν, hν]
  · rw [map_partMatrix, (trace_mul hν u u f sq (sm e) (sm e)).1, e]
  · rw [(h.split z).mul, (trace_mul hν u u' f sq (sm e) (sm k)).2, mul, mul]
  · simp only [Matrix.inv_eq_right_inv (inv (e _)), prt, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, ent]
    split_ifs
    exacts [.mul (.mul (.const _) (.sum _ fun _ _ => .sum _ fun _ _ => .mul (.mul (.const _) (y _ _)) (.mul (.const _) (v _ _)))) (w i j), .mul (.const _) (w i j), .const _]

variable (I) in
def auxiliaryLocalDatum₂ (χ : WildPrime D.K → D.K.G → B) (L : RankInduction₂.Loc D.K n B) : RankInduction₂.Loc D.K n B :=
  ⟨⟨L.w, fun v g i => (if i ∈ I then χ v g else 1) * L.δ v g i⟩, L.t, fun v g => ⟨prt I (χ v g) (L.c v g).y, (L.c v g).e⟩⟩

theorem twistLocal_map (f : B →+* B') (χ) (L : RankInduction₂.Loc D.K n B) : (auxiliaryLocalDatum₂ I χ L).map f = auxiliaryLocalDatum₂ I (fun v g => f (χ v g)) (L.map f) :=
  RankInduction₂.Loc.ext rfl (by ext; simp [auxiliaryLocalDatum₂, apply_ite f]) rfl (funext₂ fun _ _ => El.ext (map_partMatrix f _ _) rfl)

variable (Λ) in
structure Chars [Algebra Λ B] (χ : WildPrime D.K → D.K.G → B) : Prop where
  one : ∀ v, χ v 1 = 1
  mul : ∀ v a b, χ v (a * b) = χ v a * χ v b
  cont : ∀ v, IsCont Λ (χ v)
  tors : ∀ v, ∀ g ∈ Tors v.1, χ v g = 1

theorem Chars.isPlLoc [Algebra Λ B] {χ : WildPrime D.K → D.K.G → B} (c : Chars Λ χ) {L : RankInduction₂.Loc D.K n B} (s : IsPlainLocalData d D.K.G Λ L l) (sp : LocalAtP.Smo.Split d I L.t l) :
    IsPlainLocalData d D.K.G Λ (auxiliaryLocalDatum₂ I χ L) l := by
  have ct (v : WildPrime D.K) (i) : IsCont Λ fun g : Dec v.1 => if i ∈ I then χ v g else 1 := by split; exacts [(c.cont v).comp continuous_subtype_val, .const _]
  refine ⟨fun v a b i => ?_, fun v i => (ct v i).mul (s.δ_cont v i), fun v g i m => by simp [auxiliaryLocalDatum₂, s.δ_tors v g i m, c.tors v g m], s.c_e,
    fun v => by simp [auxiliaryLocalDatum₂, s.c_one, c.one, prt_one_one], fun v a b => by simp [auxiliaryLocalDatum₂, s.c_mul, c.mul, sp.mul], fun v i j => ?_, fun v m => ?_⟩
  · simp only [auxiliaryLocalDatum₂, s.δ_mul, Subgroup.coe_mul, c.mul]; split <;> ring
  · simp only [auxiliaryLocalDatum₂, prt, Matrix.of_apply]; split; exacts [(ct v i).mul (s.c_cont v i j), .const _]
  · have u := (carry_spec v).1
    have b := base_eq_of_carry m
    rw [show carry D v = 1 from if_pos b]
    generalize base D v = w at u b
    subst b
    intro g h e
    obtain rfl : g = h := by simpa using e
    simp [u, star_of_mem (D := D) (one_mem _)]

variable (d Q e e') in
@[mk_iff] structure TwistedSecondSummand (f c : PlainUniversalRing O D J n → B) (χ : WildPrime D.K → D.K.G → B) : Prop where
  loc : ((uP O D J n).map f).toLoc = auxiliaryLocalDatum₂ (.range e') χ ((uP O D J n).map c).toLoc
  l : ((uP O D J n).map f).l = ((uP O D J n).map c).l
  r : ∀ g, ∃ a, prt (.range e') 1 (((uP O D J n).map f).r g) = prt (.range e') a (((uP O D J n).map c).r g)
  j : ∀ v, ∃ a, prt (.range e') 1 (((uP O D J n).map f).j v).y = prt (.range e') a (((uP O D J n).map c).j v).y
  figureAux : ∀ a, f (figureAlgHom O D d Q e a) = c (figureAlgHom O D d Q e a)

theorem Two.exists_pre (h : Two d Q Z e e') [Algebra Λ B] {Y C : Pl D J n B} (z : ∀ q ∈ Z, parameters₂ C q = 0) (u : IsUnit (k' + 1 : B)) (f : B →+* B') (o : Surjective f)
    (sq : ∀ a b, f a = 0 → f b = 0 → a * b = 0) {χ} (y : Pre Λ S d D.K.G (auxiliaryLocalDatum₂ (.range e') χ C.toLoc) C.l Y.r fun v => (Y.j v).y) (s : IsPlainSolution d D.K.G Λ S C) (un : C.Units d)
    (r : ∀ g, ∃ a, prt (.range e') 1 ((Y.r g).map f) = prt (.range e') a ((C.r g).map f))
    (j : ∀ v, ∃ a, prt (.range e') 1 ((Y.j v).y.map f) = prt (.range e') a ((C.j v).y.map f)) : ∃ r j, Pre Λ S d D.K.G (auxiliaryLocalDatum₂ (.range e') χ C.toLoc) C.l r j ∧
    (∀ g, (r g).map f = prt (.range e') 1 ((Y.r g).map f) ∧ ∀ {x}, (∃ a, x = prt (.range e') a (r g)) → ∃ a, x = prt (.range e') a (C.r g)) ∧
    ∀ v, (j v).map f = prt (.range e') 1 ((Y.j v).y.map f) ∧ ∀ {x}, (∃ a, x = prt (.range e') a (j v)) → ∃ a, x = prt (.range e') a (C.j v).y := by
  obtain ⟨π, G, mk, tw, fix, res, mul, cont⟩ := h.exists_proj (Λ := Λ) z u f o sq
  replace r (g) := mk (un.r g) (r g)
  replace j (v) := mk (un.j v) (j v)
  have one : π 1 1 = 1 := by simpa only [prt_one_one] using fix 1 h.left.ok.unit_one
  have c := pre h.left.ok s
  refine ⟨fun g => π (Y.r g) (C.r g), fun v => π (Y.j v).y (C.j v).y, ⟨y.loc, fun g m => by rw [y.junk g m, c.junk g m, one], fun a i b k => ?_,
    cont (v := fun g : D.K.G => C.r ↑g⁻¹) (fun g => (s.mul_K le_rfl g g⁻¹).symm.trans (c.junk _ (by simp))) y.cont c.cont fun i k => (c.cont i k).comp continuous_inv,
    fun g m => by rw [y.unr g m, c.unr g m, one], fun v => ?_, fun v g => ?_, fun v m => ?_⟩, fun g => ⟨res (r g), tw⟩, fun v => ⟨res (j v), tw⟩⟩
  · simp only [y.mul a i b k, c.mul a i b k, star_of_mem (D.K.le i), auxiliaryLocalDatum₂, mul (r a) (r b)]
  · dsimp only [auxiliaryLocalDatum₂]; rw [mul (r _) (r _), mul (r _) (r _)]; exact congrArg₂ π (y.comm v) (c.comm v)
  · dsimp only [auxiliaryLocalDatum₂]
    rw [← fix _ (un.c v g), mul (r _) (j v), mul (j v) (mk (un.c v g) ⟨1 * f (χ v g), by rw [map_partMatrix, partMatrix_partMatrix]⟩)]; exact congrArg₂ π (y.frame v g) (c.frame v g)
  · rw [y.j_link v m, c.j_link v m]; simp only [star_of_mem (D.K.le m), auxiliaryLocalDatum₂, mul (r _) (j _)]

variable [IsScal p O] (x : Tay E (PlainUniversalRing O D J n) R') (loc : IsLocalHom x.pt) (hx : plainSolutionIdeal O d D.K.G S ≤ x.ker) (lev : D.IsLevel A.set S) (g : Good S d x.prime)
  {f : R →ₐ[E.κ] R'} (o : Surjective f)
include loc hx lev g o

theorem lift_loc (ok : d.Ok) {L : RankInduction₂.Loc D.K n R} {l : J → R} (s : IsPlainLocalData d D.K.G E.Λ L l) (eL : L.map f = x.sol.toLoc) (el : f ∘ l = x.sol.l) :
    ∃ y : Tay E (PlainUniversalRing O D J n) R, y.map f = x ∧ plainSolutionIdeal O d D.K.G S ≤ y.ker ∧ y.sol.toLoc = L ∧ y.sol.l = l := by
  have st : Std D d D.K.G := ⟨ok, .inl rfl⟩
  have co {R} (x : Tay E (PlainUniversalRing O D J n) R) (a) : x.f (plainLocalToUniversal O D J n (Ser.X O a)) = Sum.elim x.sol.toLoc.co x.sol.l a := by
    rw [plainLocalToUniversal, Ser.ev_X (by exact fun | .inl a => Pl.uP_mem' (.inl (.loc a)) | .inr a => Ser.X_mem _)]
    obtain a | a := a; exacts [(Pl.co_map x.f (uP O D J n) (.inl (.loc a))).symm, rfl]
  have eq (a) : f (Sum.elim L.co l a) = x.f (plainLocalToUniversal O D J n (Ser.X O a)) := by rw [co, ← eL, ← el]; cases a <;> simp [RankInduction₂.Rep.loc_co_map]
  have i := RealPair.loc_comp loc (plainLocalToUniversal O D J n)
  obtain ⟨u, ⟨pt, hu⟩, -⟩ := Tay.existsUnique (x.pt.comp (plainLocalToUniversal O D J n)) (fun a => by rw [← Lat.r_map f, eq]; exact x.res _) s.fg
  rw [← pt] at i
  obtain ⟨y, le, m, rfl⟩ := x.lift (FreeAt.smoothAt st lev g.prime g.mem g.sep g.free) hx o
    ((st.jet_loc_iff u).2 (by simpa only [uQ, RankInduction₂.Rep.loc_map_of, hu, Sum.elim_inl, Sum.elim_inr, RankInduction₂.Rep.loc_of_co] using s)) (RealPair.jet_ext i fun a => (congrArg f (hu a)).trans (eq a))
  exact ⟨y, m, le, LeftInverse.injective RankInduction₂.Rep.loc_of_co (funext fun a => (co y (.inl a)).symm.trans (hu (.inl a))), funext fun a => (co y (.inr a)).symm.trans (hu (.inr a))⟩

theorem Two.step (h : Two d Q Z e e') (fr : FreeAcross d D.K.G S (.range e') x.prime) (sq : ∀ a b, f a = 0 → f b = 0 → a * b = 0)
    (c : Tay E (PlainUniversalRing O D J n) R) (_ : IsLocalHom c.pt) (hc : plainSolutionIdeal O d D.K.G S ≤ c.ker) (z : ∀ q ∈ Z, parameters₂ c.sol q = 0) {χ : WildPrime D.K → D.K.G → R} (ch : Chars E.Λ χ)
    (T : TwistedSecondSummand d Q e e' x.f (fun a => f (c.f a)) fun v g => f (χ v g)) : ∃ y : Tay E (PlainUniversalRing O D J n) R, y.map f = x ∧ plainSolutionIdeal O d D.K.G S ≤ y.ker ∧ TwistedSecondSummand d Q e e' y.f c.f χ := by
  have ok := h.left.ok
  have st : Std D d D.K.G := ⟨ok, .inl rfl⟩
  have s := (st.jet_iff c).1 hc
  have un : c.sol.Units d := (ok.units Pl.uP_mem').map c.f.toRingHom
  have eL : (auxiliaryLocalDatum₂ (.range e') χ c.sol.toLoc).map f = x.sol.toLoc := (twistLocal_map f.toRingHom χ _).trans T.loc.symm
  have el : f ∘ c.sol.l = x.sol.l := T.l.symm
  obtain ⟨w, rfl, hw, wL, wl⟩ := lift_loc x loc hx lev g o ok (ch.isPlLoc s.1 (h.split z)) eL el
  have : IsLocalHom w.pt := loc
  obtain ⟨r, j, P, hr, hj⟩ := h.exists_pre (Y := w.sol) (χ := χ) z (Lat.unit_iff_r.2 (by simpa using Nat.cast_add_one_ne_zero k')) f.toRingHom o sq
    (by rw [← wL, ← wl]; exact pre ok ((st.jet_iff w).1 hw)) s un T.r T.j
  obtain ⟨y, m, hy, yL, yl, yr, yj⟩ := h.lift (.inl rfl) _ loc hx g.sep lev fr o P z eL el (fun g => (hr g).1) fun v => (hj v).1
  replace yr (g) := (hr g).2 (yr g)
  replace yj (v) := (hj v).2 (yj v)
  refine ⟨y, m, hy, yL, yl, yr, yj, fun a => congrArg (·.f a) (?_ : y.comp (figureAlgHom O D d Q e) = c.comp (figureAlgHom O D d Q e))⟩
  have pr : parameters₂ y.sol = parameters₂ c.sol := by rw [parameters₂, yL, yl]; rfl
  rw [← m] at loc g
  apply h.comp_eq (.inl rfl) y loc hy g.sep (pr ▸ z) <;> rw [show (c.comp (figureAlgHom O D d Q e)).sol = figureAux d Q e c.sol from h.left.map_eq c.f]
  · exact h.left.isPlainSolution_figure s un z (.inl rfl)
  all_goals generalize y.sol = Y, c.sol = C at pr yL yr yj
  all_goals simp [figureAux, Pl.push, pr, yL, auxiliaryLocalDatum₂, h.figureMatrix_prt_left, comp_def, h.ne', h.figureMatrix_eq_of_prt_eq (yr _), h.figureMatrix_eq_of_prt_eq (yj _)]
end ArtinAllFields.EF.LocalAtP.TripodSolutions.SummandTwists
