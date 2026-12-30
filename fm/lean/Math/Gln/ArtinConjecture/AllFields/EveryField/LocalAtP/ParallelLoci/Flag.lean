import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.AlgebraUnits
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {𝔠 : Cond D.K} {v : WildPrime D.K}

structure IsPar (𝔠 : Cond D.K) (n : ℕ) : Prop extends 𝔠.Valid n where
  wt : ∀ v i, 𝔠.wt v i = (𝔠.wt (base D v) i).map ((if up v.1 then 1 else -1) * ·)
  cut : ∀ v, 𝔠.cut v = 𝔠.cut (base D v)
  mem : ∀ v, v ∈ 𝔠.tie ↔ base D v ∈ 𝔠.tie

theorem IsPar.diag (h : IsPar 𝔠 n) : IsPar 𝔠.diag n := ⟨⟨h.gap, h.tie⟩, h.wt, fun _ => rfl, h.mem⟩

namespace Lo

theorem base_mem (v : WildPrime D.K) : up (base D v).1 ∧ (base D v).1.place ∈ v.1.place.prime D.F := by
  obtain ⟨g, hg, m⟩ : ∃ g ∈ D.F, g • v.1.place ∈ D.E.P := by
    by_cases h : v.1.place ∈ D.E.P
    exacts [⟨1, one_mem _, by rwa [one_smul]⟩, ⟨_, D.c_mem, (D.E.smul_mem_P fun k => D.c_notMem ⟨D.c_mem, k⟩).2 ⟨v.2, h⟩⟩]
  have := (D.E.isPrimeSet_P D.K.le).stable _ (D.K.mover_mem (g • v.1.place)) _ m
  rw [D.K.mover_smul] at this
  exact Classical.epsilon_spec (p := fun u : WildPrime D.K => up u.1 ∧ u.1.place ∈ v.1.place.prime D.F)
    ⟨⟨_, D.E.P_subset this⟩, decide_eq_true this, _, D.F.mul_mem (D.K_le_F (D.K.mover_mem (g • v.1.place))) hg, by rw [mul_smul, D.K.mover_smul]⟩

theorem up_base (v : WildPrime D.K) : up (base D v).1 := (base_mem v).1

theorem carry_spec (v : WildPrime D.K) : carry D v ∈ D.F ∧ carry D v • (base D v).1.place = v.1.place := by
  unfold carry; split_ifs with h
  · exact ⟨one_mem _, by rw [h, one_smul]⟩
  obtain ⟨g, hg, e⟩ := (base_mem v).2
  exact Classical.epsilon_spec (p := fun g => g ∈ D.F ∧ g • (base D v).1.place = v.1.place) ⟨g⁻¹, D.F.inv_mem hg, by rw [← e, inv_smul_smul]⟩

theorem base_base (v : WildPrime D.K) : base D (base D v) = base D v := by
  obtain ⟨g, hg, e⟩ := (base_mem v).2
  have : (base D v).1.place.prime D.F = v.1.place.prime D.F := Set.ext fun w =>
    ⟨fun ⟨a, ha, k⟩ => ⟨a * g, mul_mem ha hg, by rwa [mul_smul, e]⟩, fun ⟨a, ha, k⟩ => ⟨a * g⁻¹, mul_mem ha (inv_mem hg), by rwa [mul_smul, ← e, inv_smul_smul]⟩⟩
  rw [base, this, base]

theorem base_mem_VV_iff (v : WildPrime D.K) : base D v ∈ DistinguishedWildPrimes D ↔ v ∈ DistinguishedWildPrimes D := by
  have : IsStable D.F D.V := by
    rintro g hg _ ⟨a, ha, rfl⟩
    exact ⟨a * g⁻¹, by simpa [D.sgn_F g hg] using ha, by simp [ArtinSoluble.L.Base.place, mul_smul]⟩
  exact (this.smul_mem_iff (carry_spec v).1).symm.trans (by rw [(carry_spec v).2]; rfl)

theorem carry_E (v : WildPrime D.K) : carry D v ∈ D.E.E ↔ up v.1 := by
  have m : (base D v).1.place ∈ D.E.P := of_decide_eq_true (up_base v)
  rw [up, decide_eq_true_iff, ← (carry_spec v).2]
  exact ⟨fun h => (D.E.isPrimeSet_P le_rfl).stable _ h _ m, fun h => by_contra fun k => ((D.E.smul_mem_P k).1 h).2 m⟩

theorem pull_mem {g : 𝔾 p} (h : g ∈ v.1.D) : (carry D v)⁻¹ * g * carry D v ∈ (base D v).1.D := by
  obtain ⟨m, e⟩ := carry_spec v
  have : (carry D v)⁻¹ * g * carry D v ∈ (base D v).1.place.D := Place.mem_D_smul.1 (by rw [e]; exact h.1)
  refine ⟨this, D.L_le_K (D.split (base D v).2 ?_)⟩
  exact ⟨this, D.F.mul_mem (D.F.mul_mem (D.F.inv_mem m) (D.K_le_F h.2)) m⟩

def pull (v : WildPrime D.K) : Dec v.1 →* Dec (base D v).1 :=
  .mk' (fun g => ⟨⟨(carry D v)⁻¹ * g.1.1 * carry D v, (pull_mem ⟨g.2, g.1.2⟩).2⟩, (pull_mem ⟨g.2, g.1.2⟩).1⟩) fun a b =>
    Subtype.ext (Subtype.ext (by simp [mul_assoc]))

theorem pull_val (g) : (pull v g).1.1 = (carry D v)⁻¹ * g.1.1 * carry D v := rfl
theorem pull_iff {g h} : pull v g = h ↔ g.1.1 * carry D v = carry D v * h.1.1 := by
  rw [Subtype.ext_iff, Subtype.ext_iff, pull_val, mul_assoc, inv_mul_eq_iff_eq_mul]
theorem pull_cont : Continuous (pull v) :=
  (((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const).subtype_mk _).subtype_mk _
theorem pull_ε (g) : D.K.ε (pull v g).1 = D.K.ε g.1 := show eps p (pull v g).1.1 = eps p g.1.1 by simp [pull_val]
theorem pull_I {g : Dec v.1} (h : g.1.1 ∈ v.1.place.I) : (pull v g).1.1 ∈ (base D v).1.place.I := Place.mem_I_smul.1 (by rwa [(carry_spec v).2])

theorem pull_onto : Function.Surjective (pull v) := fun g => by
  obtain ⟨m, e⟩ := carry_spec v
  have : carry D v * g.1.1 * (carry D v)⁻¹ ∈ v.1.place.D := by rw [← e]; exact Place.conj_mem_D_smul.2 g.2
  refine ⟨⟨⟨carry D v * g.1.1 * (carry D v)⁻¹, D.L_le_K (D.split v.2 ?_)⟩, this⟩, pull_iff.2 (inv_mul_cancel_right _ _)⟩
  exact ⟨this, D.F.mul_mem (D.F.mul_mem m (D.K_le_F g.1.2)) (D.F.inv_mem m)⟩

theorem pull_tors {g : Dec v.1} (h : g.1 ∈ Tors v.1) : (pull v g).1 ∈ Tors (base D v).1 := by
  have k : ∀ x ∈ v.1.D, (carry D v)⁻¹ * x * (carry D v)⁻¹⁻¹ ∈ (base D v).1.D := fun x hx => by rw [inv_inv]; exact pull_mem hx
  have : IsOfFinOrder (Cl.conj (S := .univ) (T := .univ) _ k (fun _ _ => Set.mem_univ _) _) := MonoidHom.isOfFinOrder _ h.2
  rw [Cl.conj_cl _ _ (show g.1.1 ∈ v.1.D from ⟨g.2, g.1.2⟩), inv_inv] at this
  exact ⟨(pull v g).2, this⟩

theorem inv_tors {g : Dec v.1} (h : g.1 ∈ Tors v.1) : g⁻¹.1 ∈ Tors v.1 := by
  have := h.2.inv
  rw [cl_of_mem (show g.1.1 ∈ v.1.D from ⟨g.2, g.1.2⟩), ← map_inv, ← cl_coe] at this
  exact ⟨g⁻¹.2, this⟩

variable {O Λ R R' : Type} [CommRing O] [PComplete p O] [CommRing Λ] [CommRing R] [CommRing R'] [Algebra O R] [Algebra Λ R]

variable (D n R) in
abbrev TriangularComponentFamily : Type := ∀ v : WildPrime D.K, Dec v.1 → Mat n R
def ys (P : Loc D.K n R) : TriangularComponentFamily D n R := fun v g => (P.c v g).y
def flag (t : Fin n → R) (y : TriangularComponentFamily D n R) : Loc D.K n R := ⟨⟨0, fun v g i => y v g i i⟩, t, fun v g => ⟨y v g, 0⟩⟩
def par (y : TriangularComponentFamily D n R) : TriangularComponentFamily D n R := fun v g => if up v.1 then y _ (pull v g) else (y _ (pull v g⁻¹))ᵀ
def parLoc (P : Loc D.K n R) : Loc D.K n R := flag P.t (par (ys P))

variable {t : Fin n → R} {y : TriangularComponentFamily D n R} {P : Loc D.K n R} {l : Empty → R}

omit [CommRing R] in
theorem par_base (e : base D v = v) (g) : par y v g = y v g := by
  have : ∀ (u : WildPrime D.K) (h : Dec u.1), u = v → h.1.1 = g.1.1 → y u h = y v g := by
    rintro _ h rfl e; rw [Subtype.ext (Subtype.ext e)]
  rw [par, if_pos (by rw [← e]; exact up_base v)]
  exact this _ _ e (by rw [pull_val, carry, if_pos e]; simp)

omit [CommRing R] in
theorem par_par : par (par y) = par y := by funext v g; rw [par, par_base (base_base v), par_base (base_base v)]; rfl

theorem parLoc_map (f : R → R') (z : f 0 = 0) : (parLoc P).map f = parLoc (P.map f) := by
  have : par (ys (P.map f)) = fun v g => (par (ys P) v g).map f := by funext v g; unfold par; split <;> rfl
  rw [parLoc, parLoc, this]
  simp [flag, Loc.map, Par.map, El.map, z]

variable (O Λ 𝔠 v) in
structure At (y : Dec v.1 → Mat n R) : Prop where
  tri : ∀ g, y g ∈ tri n R (up v.1)
  one : y 1 = 1
  mul : ∀ g h, y (g * h) = y g * y h
  cont : ∀ i k, IsCont Λ fun g => y g i k
  tors : ∀ (g : Dec v.1) i, g.1 ∈ Tors v.1 → y g i i = 1
  wt : ∀ (g : Dec v.1) (i : Fin (n + 1)) h, 𝔠.wt v i = some h → g.1.1 ∈ v.1.place.I → y g i i = epow O g.1 h
  cut : ∀ g (i k : Fin (n + 1)), Across (𝔠.cut v) i k → y g i k = 0
  half : ∀ g (i k : Fin (n + 1)), v ∈ 𝔠.tie → Across {n / 2} i k → y g i k = 0
  tie : ∀ g (i k : Fin (n / 2 + 1)), v ∈ 𝔠.tie → y g (sh 0 i) (sh 0 k) = y g (sh (n / 2 + 1) i) (sh (n / 2 + 1) k)

variable (O Λ 𝔠 t y) in
structure Flag : Prop where
  zero : ∀ j : Fin n, j.1 ∈ 𝔠.zero → t j = 0
  modp : ∀ a : O, 𝔠.modp → ¬ IsUnit a → algebraMap O R a = 0
  loc : ∀ v, At 𝔠 v O Λ (y v)

theorem across_symm {Z i k} (h : Across Z i k) : Across Z k i := h.imp fun j a => ⟨a.1, by omega⟩

theorem At.map_mul_eq_omul {y : Dec v.1 → Mat n R} (h : At 𝔠 v O Λ y) (t a b) : y (a * b) = triangularAlgebraMul t (y a) (y b) := by rw [triangularAlgebraMul_eq_mul_of_triangular t (h.tri a) (h.tri b), h.mul]
theorem At.diag {y : Dec v.1 → Mat n R} (h : At 𝔠 v O Λ y) (a b i) : y (a * b) i i = y a i i * y b i i := by
  rw [h.map_mul_eq_omul 0, (triangularAlgebraMul_mem_triangular (t := 0) (h.tri a) (h.tri b)).2]

theorem flag_of (z : 𝔠.ideal O P = ⊥) (one : ∀ v, (P.c v 1).y = 1) (mul : ∀ v g h, (P.c v (g * h)).y = triangularAlgebraMul P.t (P.c v g).y (P.c v h).y)
    (cont : ∀ v i k, IsCont Λ fun g => (P.c v g).y i k) (tors : ∀ (v : WildPrime D.K) (g : Dec v.1) i, g.1 ∈ Tors v.1 → P.δ v g i = 1) : Flag 𝔠 O Λ P.t (ys P) := by
  have z : ∀ {r}, 𝔠.Eqn O P r → r = 0 := Ideal.span_eq_bot.1 z _
  have tr (v g) : (P.c v g).y ∈ tri n R (up v.1) := fun i k o => z (.tri v g i k o)
  exact ⟨fun j h => z (.zero j h), fun a h k => z (.modp a h k), fun v => ⟨tr v, one v, fun g h => (mul v g h).trans (triangularAlgebraMul_eq_mul_of_triangular _ (tr v g) (tr v h)), cont v,
    fun g i h => (sub_eq_zero.1 (z (.chr v g i))).trans (tors v g i h), fun g i h a b => (sub_eq_zero.1 (z (.chr v g i))).trans (sub_eq_zero.1 (z (.wt v g i h a b))),
    fun g i k h => z (.cut v g i k h), fun g i k a b => z (.half v g i k a b), fun g i k a => sub_eq_zero.1 (z (.tie v g i k a))⟩⟩

theorem of_isLoc (h : IsLoc P) (z : 𝔠.ideal O P = ⊥) : Flag 𝔠 O R P.t (ys P) :=
  flag_of z (fun v => congrArg El.y (h.comp v).one) (fun v a b => congrArg El.y ((h.comp v).mul a b))
    (fun v i k => by simpa [ElementCoordinate.val] using ((h.comp v).cont (.y i k)).add (.const ((1 : Mat n R) i k))) fun v g i => (h.chr v i).tors g

theorem Flag.isLoc (h : Flag 𝔠 O R t y) : IsLoc (flag t y) where
  chr v i := ⟨fun a b => (h.loc v).diag a b i, (h.loc v).cont i i, fun g => (h.loc v).tors g i⟩
  comp v := ⟨El.ext (h.loc v).one rfl, fun a b => El.ext ((h.loc v).map_mul_eq_omul t a b) (funext fun j => by
      simp [flag, groupLaw₂, defect_tri (t := t) ((h.loc v).tri a) ((h.loc v).tri b)]), fun
    | .y i k => by simpa [ElementCoordinate.val, flag, sub_eq_add_neg] using ((h.loc v).cont i k).add (.const (-(1 : Mat n R) i k))
    | .e _ => .const 0⟩
  tors v g m := by
    simp [flag, El.a, Matrix.det_eq_sign_charpoly_coeff, charpoly_tri (t := t) ((h.loc v).tri g), minor_tri (t := t) ((h.loc v).tri g), (h.loc v).tors g _ m,
      Polynomial.coeff_zero_eq_eval_zero, ← mul_pow]

namespace Flag
variable (h : Flag 𝔠 O Λ t y)
include h

theorem ideal : 𝔠.ideal O (flag t y) = ⊥ := Ideal.span_eq_bot.2 fun r (e : 𝔠.Eqn O _ r) => by
  cases e with
  | w | tors => rfl
  | tri v g i k o => exact (h.loc v).tri g i k o
  | chr => exact sub_self _
  | wt v g i k a b => exact sub_eq_zero.2 ((h.loc v).wt g i k a b)
  | zero j a => exact h.zero j a
  | cut v g i k a => exact (h.loc v).cut g i k a
  | half v g i k a b => exact (h.loc v).half g i k a b
  | tie v g i k a => exact sub_eq_zero.2 ((h.loc v).tie g i k a)
  | modp a b c => exact h.modp a b c

theorem star_eq (v g) : star D 0 t l (carry D v) (y _ (pull v g)) = par y v g := by
  unfold par; split_ifs with u
  · exact star_of_mem ((carry_E v).2 u)
  · exact isAssociativeExponents_zero.star_eq (mt (carry_E v).1 u) (by rw [dmul_zero_exp_eq_omul, ← orderMul_transpose, ← (h.loc _).map_mul_eq_omul, map_inv, inv_mul_cancel, (h.loc _).one, Matrix.transpose_one])

theorem isPlLoc (e : par y = y) : IsPlainLocalData 0 D.F Λ (flag t y) l := by
  refine ⟨fun v => (h.loc v).diag, fun v i => (h.loc v).cont i i, fun v => (h.loc v).tors, fun _ _ => rfl, fun v => (h.loc v).one,
    fun v => by rw [dmul_zero_exp_eq_omul]; exact (h.loc v).map_mul_eq_omul t, fun v => (h.loc v).cont, fun v _ g a k => ?_⟩
  obtain rfl := pull_iff.2 k
  have e := congrFun₂ e v g
  refine ⟨((h.star_eq v g).trans e).symm, ?_⟩
  simp only [flag, ← e, par, map_inv]; split <;> rfl

theorem parallel (c : IsPar 𝔠 n) : Flag 𝔠 O Λ t (par y) := by
  refine ⟨h.zero, h.modp, fun v => ?_⟩
  have b := h.loc (base D v)
  have tr := b.tri
  have w := c.wt v
  rw [up_base] at tr
  unfold par
  by_cases u : up v.1
  · simp only [if_pos u] at w ⊢
    exact ⟨fun g => by rw [u]; exact tr _, by rw [map_one, b.one], fun _ _ => by rw [map_mul, b.mul], fun i k => (b.cont i k).comp pull_cont,
      fun g i m => b.tors _ i (pull_tors m), fun g i k e m => by rw [b.wt _ i k (by simpa [w] using e) (pull_I m), epow, pull_ε, epow],
      fun g i k a => b.cut _ i k (c.cut v ▸ a), fun g i k m => b.half _ i k ((c.mem v).1 m), fun g i k m => b.tie _ i k ((c.mem v).1 m)⟩
  · simp only [if_neg u] at w ⊢
    exact ⟨fun g i k o => tr _ k i (by simpa [Out, u] using o), by simp [b.one], fun _ _ => by simp [b.mul], fun i k => (b.cont k i).comp (pull_cont.comp continuous_inv),
      fun g i m => b.tors _ i (pull_tors (inv_tors m)), fun g i k e m => by
        rw [Matrix.transpose_apply, b.wt _ i (-k) (by simpa [w, neg_eq_iff_eq_neg] using e) (pull_I (g := g⁻¹) (v.1.place.I.inv_mem m)), epow, pull_ε, epow]; simp,
      fun g i k a => b.cut _ k i (across_symm (c.cut v ▸ a)), fun g i k m a => b.half _ k i ((c.mem v).1 m) (across_symm a), fun g i k m => b.tie _ k i ((c.mem v).1 m)⟩
end Flag

theorem of_isPlLoc (h : IsPlainLocalData 0 D.F Λ P l) (z : 𝔠.ideal O P = ⊥) : Flag 𝔠 O Λ P.t (ys P) ∧ par (ys P) = ys P ∧ flag P.t (ys P) = P := by
  have f := flag_of z h.c_one (by simpa only [dmul_zero_exp_eq_omul] using h.c_mul) h.c_cont h.δ_tors
  have z : ∀ {r}, 𝔠.Eqn O P r → r = 0 := Ideal.span_eq_bot.1 z _
  exact ⟨f, funext₂ fun v g => ((h.link v (carry_spec v).1 g _ (pull_iff.1 rfl)).1.trans (f.star_eq v g)).symm,
    Loc.ext (z .w).symm (funext₃ fun v g i => sub_eq_zero.1 (z (.chr v g i))) rfl (funext₂ fun v g => El.ext rfl (h.c_e v g).symm)⟩

end Lo
end ArtinAllFields.EF.LocalAtP
