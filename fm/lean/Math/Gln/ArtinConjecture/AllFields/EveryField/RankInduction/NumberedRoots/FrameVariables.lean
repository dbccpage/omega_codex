import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.NumberedRoots
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Fr
open Pat (OO ultraLimitHom StageIndex₂)
open Sh (Tame Datum)
variable {p n N : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {W A B σ ι : Type} [CommRing W] [CommRing A] [CommRing B]
open Polynomial

def sP (n : ℕ) (q : A[X]) (i : Fin (n + 1)) : A := (-1) ^ (i.1 + 1) * ((q.comp (X - 1)).reflect (n + 1)).coeff (i + 1)
def qOf (a : Fin (n + 1) → A) : A[X] := X ^ (n + 1) + poly a
def rt (r : Fin (n + 1) → A) : A[X] := ∏ i, (X - Polynomial.C (r i - 1))

theorem map_qOf (f : A →+* B) (a : Fin (n + 1) → A) : (qOf a).map f = qOf fun i => f (a i) := by simp [qOf, poly, Polynomial.map_sum]
theorem map_rootPolynomial (f : A →+* B) (a : Fin (n + 1) → A) : (rt a).map f = rt fun i => f (a i) := by simp [rt, Polynomial.map_prod]
theorem map_auxCoefficient (f : A →+* B) (q i) : f (sP n q i) = sP n (q.map f) i := by
  rw [sP, map_mul, ← coeff_map, ← reflect_map, Polynomial.map_comp]; simp [sP]

theorem coeff_qOf (a : Fin (n + 1) → A) (i : Fin (n + 1)) : (qOf a).coeff i = a i := by simp [qOf, poly, coeff_X_pow, i.2.ne, Fin.val_inj]

theorem monic_qOf [Nontrivial A] (a : Fin (n + 1) → A) : (qOf a).IsMonicOfDegree (n + 1) := (isMonicOfDegree_X_pow A _).add_right <|
  Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le ..).trans i.is_le)

theorem isMonicOfDegree_rt [Nontrivial A] (a : Fin (n + 1) → A) : (rt a).IsMonicOfDegree (n + 1) :=
  ⟨by rw [rt, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp only [natDegree_X_sub_C]; simp, monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _⟩

theorem qOf_coeff {q : A[X]} (h : q.IsMonicOfDegree (n + 1)) : (qOf fun i : Fin (n + 1) => q.coeff i) = q := by
  conv_rhs => rw [h.2.as_sum, h.1, Finset.sum_range]
  rfl

theorem eq_of_sP_eq_of_isMonicOfDegree [Nontrivial A] {q r : A[X]} (a : q.IsMonicOfDegree (n + 1)) (b : r.IsMonicOfDegree (n + 1)) (e : sP n q = sP n r) : q = r := by
  have mo {q : A[X]} (a : q.IsMonicOfDegree (n + 1)) : (q.comp (X - 1)).IsMonicOfDegree (n + 1) := by simpa using a.comp one_ne_zero (isMonicOfDegree_X_sub_one (1 : A))
  suffices q.comp (X - 1) = r.comp (X - 1) by
    rw [show (X - 1 : A[X]) = X + Polynomial.C (-1) by rw [C_neg, C_1]; ring] at this
    exact taylor_injective (-1) this
  ext k
  rcases le_or_gt (n + 1) k with h | h
  · exact (mo a).coeff_eq (mo b) h
  have := (isUnit_neg_one.pow _).mul_left_cancel (congrFun e ⟨n - k, by omega⟩)
  dsimp only at this
  rwa [coeff_reflect, coeff_reflect, revAt_le (by omega), show n + 1 - (n - k + 1) = k by omega] at this

theorem sP_rt_eq_esym (r : Fin (n + 1) → A) : sP n (rt r) = Sh.esym r := funext fun i => by
  have : (rt r).comp (X - 1) = ∏ i, (X + Polynomial.C (-r i)) := by simp [rt, Polynomial.prod_comp, ← sub_eq_add_neg]
  rw [sP, this, coeff_reflect, revAt_le i.2, Finset.prod_X_add_C_coeff _ _ (by simp; omega), Finset.card_fin, Nat.sub_sub_self i.2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I m => ?_
  rw [Finset.prod_neg, (Finset.mem_powersetCard.1 m).2, ← mul_assoc, ← mul_pow]; simp

theorem root_mem {a r : Fin (n + 1) → A} (e : qOf a = rt r) {P : Ideal A} (pr : P.IsPrime) (m : ∀ i, a i ∈ P) (i) : r i - 1 ∈ P := by
  have : (qOf a).eval (r i - 1) = 0 := by rw [e, rt, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  simp only [← Ideal.Quotient.eq_zero_iff_mem] at m ⊢
  simpa [qOf, poly, eval_finsetSum, m] using congr(Ideal.Quotient.mk P $this)

theorem const_inj [IsCNL A] {a : A} (h : Fr.const A a = 0) : a = 0 :=
  (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top).le <| Ideal.mem_iInf.2 fun k =>
    let ⟨_, h⟩ := ((UltraRing.mk_eq_zero (A := UltraRing A)).1 h k).exists
    (UltraRing.mk_mem_pow.1 h).exists.choose_spec

variable [IsScal p W] (𝔣 : RankInduction₂.Frame W n S)

def inc : 𝔣.Λ →+* 𝕋 (OO W) F n := 𝔣.ι.comp (Fr.const _)

theorem inc_X (k) : inc 𝔣 (.X k) = Ser.X _ (𝔣.var k) := 𝔣.ι_X k

theorem inc_rel {a b} (h : inc 𝔣 a - inc 𝔣 b ∈ rel₀ (OO W) n S) : a = b := sub_eq_zero.1 (const_inj (𝔣.inj.le (by rwa [← map_sub] at h)))

theorem inc_inj : Injective (inc 𝔣) := fun _ _ e => inc_rel 𝔣 (by simp [e])

theorem var_inj : Injective 𝔣.var := fun a b e => MvPowerSeries.X_inj.1 (inc_inj 𝔣 (by rw [inc_X, inc_X, e]))

theorem inc_ext [IsLocalRing B] [Algebra (OO W) B] [AnalyticLocalRing (OO W) B] (f g : 𝕋 (OO W) F n →ₐ[OO W] B) (l : ∀ c, f (Ser.X _ c) ∈ maximalIdeal B)
    (h : ∀ k, f (Ser.X _ (𝔣.var k)) = g (Ser.X _ (𝔣.var k))) (a) : f (𝔣.ι a) = g (𝔣.ι a) := by
  obtain ⟨e, k⟩ := frame_equiv 𝔣
  have x := Ser.ev_X (O := OO W) fun k => Ser.X_mem (O := OO W) (𝔣.var k)
  generalize (Ser.ev (OO W) fun k => Ser.X (OO W) (𝔣.var k)) = j at k x
  have := (Ser.isLocalHom_iff (f.comp j)).2 fun i => by rw [AlgHom.comp_apply, x]; exact l _
  rw [k]; exact AlgHom.congr_fun (Ser.hom_ext (f.comp j) (g.comp j) (by simp [x, h])) _

theorem var_δ {k v g i} (h : 𝔣.var k = .par (.δ v g i)) : (𝔣.y.δ i (S.loc v.1.place g.1)).1 = 1 + .X k :=
  inc_rel 𝔣 (by rw [map_add, map_one, inc_X, h]; exact 𝔣.δ v g i)

theorem exists_var (x : Tame S × Fin (n + 1)) : (∃ k, 𝔣.var k = .η ⟨x.1.1.1, x.1.2⟩ x.2) ∧ ∃ k, 𝔣.var k = .a ⟨x.1.1.1, x.1.2⟩ x.2 := by
  obtain ⟨κ, h⟩ := AnalyticLocalRing.ex (O := OO W) (fun c : TCo F n => Ser.X (OO W) (if ∃ k, 𝔣.var k = c then c else 𝔣.var 𝔣.w)) fun _ => Ser.X_mem _
  have fix (a) : κ.toRingHom (𝔣.ι a) = 𝔣.ι a := (inc_ext 𝔣 (.id _ _) κ Ser.X_mem (by simp [h]) a).symm
  have var (c) (e : κ (Ser.X _ c) = Ser.X _ c) : ∃ k, 𝔣.var k = c := by
    by_contra no
    rw [h, if_neg no] at e
    obtain ⟨f, x⟩ := AnalyticLocalRing.ex (O := OO W) (fun d => if d = c then (p : OO W) else 0) fun _ => by split_ifs; exacts [IsScal.p_mem, zero_mem _]
    replace e := congrArg f e
    rw [x, x, if_pos rfl, if_neg fun e => no ⟨_, e⟩] at e
    exact NeZero.ne _ e.symm
  have fix {a b} (e : 𝔣.ι a = b) : κ.toRingHom b = b := e ▸ fix a
  refine ⟨var _ (fix (𝔣.η x.1 x.2)), var _ ?_⟩
  have := eq_of_sP_eq_of_isMonicOfDegree (monic_qOf fun i => κ.toRingHom ((uT _ F n).a ⟨x.1.1.1, x.1.2⟩ i)) (monic_qOf ((uT _ F n).a ⟨x.1.1.1, x.1.2⟩))
    (funext fun i => by rw [← map_qOf, ← map_auxCoefficient]; exact fix (𝔣.s x.1 i))
  replace := congr(($this).coeff x.2)
  rwa [coeff_qOf, coeff_qOf] at this

def ke (x : Tame S × Fin (n + 1)) : Fin 𝔣.r := (exists_var 𝔣 x).1.choose
def ka (x : Tame S × Fin (n + 1)) : Fin 𝔣.r := (exists_var 𝔣 x).2.choose
@[simp] theorem var_etaIndex (x) : 𝔣.var (ke 𝔣 x) = .η ⟨x.1.1.1, x.1.2⟩ x.2 := (exists_var 𝔣 x).1.choose_spec
@[simp] theorem var_aIndex (x) : 𝔣.var (ka 𝔣 x) = .a ⟨x.1.1.1, x.1.2⟩ x.2 := (exists_var 𝔣 x).2.choose_spec

theorem ke_injective : Injective (ke 𝔣) := fun a b e => by simpa [Prod.ext_iff, Subtype.val_inj] using congr(𝔣.var $e)
theorem ka_injective₂ : Injective (ka 𝔣) := fun a b e => by simpa [Prod.ext_iff, Subtype.val_inj] using congr(𝔣.var $e)

theorem mem_range_ka_or_var_ne (k) : (∃ x, ka 𝔣 x = k) ∨ ∀ v i, 𝔣.var k ≠ .a v i :=
  or_iff_not_imp_left.2 fun h v i e => h ⟨(⟨⟨v, 𝔣.mem k v i e⟩, v.2⟩, i), var_inj 𝔣 (by rw [var_aIndex, e])⟩

theorem y_η (v i) : 𝔣.y.η v i = .X (ke 𝔣 (v, i)) := inc_inj 𝔣 (by rw [inc_X, var_etaIndex]; exact 𝔣.η v i)

theorem y_s (f : 𝔣.Λ →+* A) (v) : (𝔣.y.map f).s v = sP n (qOf fun i => f (.X (ka 𝔣 (v, i)))) := funext fun i => by
  rw [← map_qOf, ← map_auxCoefficient]
  exact congrArg f (inc_inj 𝔣 (by simp only [map_auxCoefficient, map_qOf, inc_X, var_aIndex]; exact 𝔣.s v i))

theorem wild_gens (i) (K : Subgroup S.H) (c : IsClosed (K : Set S.H)) (t : ∀ a, IsOfFinOrder a → a ∈ K)
    (h : ∀ k v g, 𝔣.var k = .par (.δ v g i) → S.loc v.1.place g.1 ∈ K) (v : WildPrime F) (g : Dec v.1) : S.loc v.1.place g.1 ∈ K := by
  have : PComplete p (OO W) := .of_mem (maximalIdeal _) IsScal.p_mem
  obtain ⟨B, _, _, _, _, χ, sm, ker⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : Algebra (OO W) B) (_ : IsLocalHom (algebraMap (OO W) B)) (χ : S.H →* Bˣ),
      (∀ a, (χ a).1 - 1 ∈ maximalIdeal B) ∧ ∀ a, (χ a).1 = 1 ↔ a ∈ K := by
    have : IsFiniteZpModule p (S.H ⧸ K) := by first | infer_instance | exact?
    refine ⟨Iwasawa (OO W) (S.H ⧸ K), inferInstance, ⟨⟩, inferInstance, ⟨fun a u => by simpa using u.map (Iwasawa.aug _ _)⟩,
      ((Iwasawa.of _).comp (QuotientGroup.mk' K)).toHomUnits, fun a u => by simpa using u.map (Iwasawa.aug _ _), fun a => ?_⟩
    exact (map_eq_one_iff _ Iwasawa.of_injective).trans (QuotientGroup.eq_one_iff a)
  have hp : (p : B) ∈ maximalIdeal B := map_natCast (algebraMap (OO W) B) p ▸ map_nonunit _ _ IsScal.p_mem
  have pt (ψ : Fin (n + 1) → S.H →* Bˣ) (sm : ∀ j a, (ψ j a).1 - 1 ∈ maximalIdeal B) (t : ∀ j a, IsOfFinOrder a → (ψ j a).1 = 1) : ∃ f : 𝕋 (OO W) F n →ₐ[OO W] B,
      (∀ c, f (Ser.X _ c) ∈ maximalIdeal B) ∧ (∀ c, f (Ser.X _ c) = Dat.co ⟨⟨0, fun v g j => (ψ j (S.loc v.1.place g.1)).1⟩, 0, 0⟩ c) ∧
      f (inc 𝔣 (𝔣.y.δ i (S.loc v.1.place g.1)).1) = ψ i (S.loc v.1.place g.1) := by
    set P : Dat F n B := ⟨⟨0, fun v g j => (ψ j (S.loc v.1.place g.1)).1⟩, 0, 0⟩
    have m : ∀ a, P.co a ∈ maximalIdeal B := by rintro ((_ | _) | _ | _); exacts [zero_mem _, sm _ _, zero_mem _, zero_mem _]
    have x (c) : P.hom (OO W) (Ser.X _ c) = P.co c := Ser.ev_X m c
    have d (v g j) : P.hom (OO W) ((uT _ F n).δ v g j) = ψ j (S.loc v.1.place g.1) := congr($(Dat.map_hom (O := OO W) m).δ v g j)
    have := (Ser.isLocalHom_iff (P.hom (OO W))).2 fun c => x c ▸ m c
    refine ⟨_, fun c => (x c).symm ▸ m c, x, ((RingHom.sub_mem_ker_iff _).1 ((rel₀_le_ker (S := S) (P.hom (OO W))).2 ⟨fun v j => ?_, fun v _ j => x (.η v j)⟩ (𝔣.δ v g i))).trans (d ..)⟩
    let q : Dec v.1 →ₜ* v.1.H := (toCl v.1.D .univ).comp ⟨.mk' (fun g => ⟨g.1.1, g.2, g.1.2⟩) fun _ _ => rfl, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have hq (a : Dec v.1) : cl v.1.D .univ a.1.1 = q a := cl_of_mem _
    simp only [d, S.loc_place, hq]
    refine ⟨by simp, ((isCont_char_iff (χ := ψ j)).2 fun r => ?_).comp (map_continuous ((S.incl v.1).comp q)), fun a o => t _ _ ((S.incl v.1).toMonoidHom.isOfFinOrder (hq a ▸ o.2))⟩
    obtain ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem hp (sm j) r
    exact Filter.mem_of_superset U.mem_nhds_one hU
  obtain ⟨f, l, x, e⟩ := pt (fun j => if j = i then χ else 1) (fun j a => by split_ifs; exacts [sm a, by simp]) fun j a o => by split_ifs; exacts [(ker a).2 (t a o), rfl]
  obtain ⟨f', -, x', e'⟩ := pt 1 (by simp) fun _ _ _ => rfl
  rw [if_pos rfl] at e
  refine (ker _).1 (e.symm.trans ((inc_ext 𝔣 f f' l (fun k => ?_) _).trans e'))
  rw [x, x']
  rcases c : 𝔣.var k with (_ | ⟨v, g, j⟩) | _ | _
  rotate_left
  · refine congrArg (· - (1 : B)) ?_
    dsimp only; split_ifs with e
    exacts [(ker _).2 (h k v g (e ▸ c)), rfl]
  all_goals rfl

end ArtinAllFields.EF.RankInduction₂.NumberedRoots
