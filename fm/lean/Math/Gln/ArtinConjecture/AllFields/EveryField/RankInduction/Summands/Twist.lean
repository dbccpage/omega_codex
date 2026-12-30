import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.Summand
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Summands₂
open ArtinSoluble ArtinSoluble.CA Gal Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O R B : Type} [CommRing O] [CommRing R] [CommRing B]
  {δ : DerivationAlong R B} {ψ : F.G → B} {w : B} {r s : R}

theorem homs_cont [IsLocalRing B] (hp : (p : B) ∈ maximalIdeal B) (h : ψ ∈ S.homs B) : IsCont B ψ := by
  obtain ⟨f, e⟩ := S.mem_homs_iff.1 h
  refine isCont_self_iff.2 fun m g => ?_
  have o := (IsFiniteZpModule.isOpen_range_pow (p := p) (G := S.LevelClassGroup) m).preimage (f := fun x => S.toCl x / S.toCl g) ((map_continuous S.toCl).div' continuous_const)
  filter_upwards [o.mem_nhds (x := g) ⟨1, by simp⟩] with x ⟨y, (hy : y ^ p ^ m = _ / _)⟩
  rw [e, e, ← toAdd_div, ← _root_.map_div, ← hy, map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp _)
theorem homs_tors [IsDomain B] [CharZero B] (h : ψ ∈ S.homs B) {v : F.Prime} {g} (t : g ∈ Tors v) : ψ g = 0 := by
  obtain ⟨f, e⟩ := S.mem_homs_iff.1 h
  let m : Cl v.D .univ →* S.LevelClassGroup := (Cl.map (inf_le_right : v.D ≤ F.G) S.set.subset_univ).toMonoidHom
  have : m (cl v.D .univ g) = S.toCl g := by
    rw [cl, dif_pos ⟨t.1, g.2⟩]
    exact congrArg S.toCl (Subtype.ext (show 1 * g.1 * 1⁻¹ = _ by simp))
  rw [e, ← this, (f.isOfFinOrder (m.isOfFinOrder t.2)).eq_one', toAdd_one]
theorem homs_unr (h : ψ ∈ S.homs B) : ∀ g ∈ inertiaOff F.G S.set, ψ g = 0 :=
  fun g ⟨w, a, b⟩ => h.2 g (Subgroup.mem_sInf.2 fun _ h => h.2.2.2 w a b)

theorem wt_pol {a} {P : R[X]} : HasDerivationWeight (δ.pol a) (C w) P ↔ ∀ i, ((δ.pol a).d P).coeff i = w * (P.map δ.f).coeff i :=
  ⟨fun h i => by rw [h.1, coeff_C_mul, DerivationAlong.pol_f], fun h => ⟨by ext; rw [h, coeff_C_mul, DerivationAlong.pol_f]⟩⟩
theorem wt_chart {η : TamePrime F → Fin (n + 1) → R} (h : (fun v => δ.d ∘ η v) = twChart ψ fun v => δ.f ∘ η v) (v : TamePrime F) :
    HasDerivationWeight (δ.pol (ψ (frob v.1))) (C (ψ (tau v.1))) (1 + poly (η v)) := wt_pol.2 fun i => by
  by_cases a : n < i
  · rw [δ.coeff_pol]; simp [coeff_one, coeff_poly_of_lt _ a, coeff_poly_of_lt _ (Nat.lt_succ_of_lt a), show i ≠ 0 by omega]
  lift i to Fin (n + 1) using by omega
  have := congrFun₂ h v i
  simp only [Function.comp_apply, twChart] at this
  rw [DerivationAlong.pol_d, Polynomial.map_add, map_poly]
  simp [coeff_poly, this, coeff_one, apply_ite δ.d, δ.one, mul_add]
theorem wt_Q (P : Dat F n R) (v : TamePrime F) :
    HasDerivationWeight (δ.pol (ψ (frob v.1))) (C ((n + 1) * ψ (frob v.1))) (P.Q v) ↔ ∀ i, δ.d (P.a v i) = ((P.map δ.f).tw ψ).a v i := by
  have c (i : Fin (n + 1)) : (P.Q v).coeff i = P.a v i := by simp [Dat.Q, coeff_poly, i.2.ne]
  have k (i : Fin (n + 1)) : ((δ.pol (ψ (frob v.1))).d (P.Q v)).coeff i = (n + 1) * ψ (frob v.1) * ((P.Q v).map δ.f).coeff i ↔
      δ.d (P.a v i) = ((P.map δ.f).tw ψ).a v i := by
    simp only [DerivationAlong.pol_d, Dat.tw, Q_map, coeff_add, coeff_sub, coeff_smul, coeff_C_mul, DerivationAlong.coeff_coeffwiseDerivation, c]
    rw [nsmul_eq_mul, Nat.cast_succ]
    constructor <;> intro h <;> linear_combination h
  refine wt_pol.trans ⟨fun h i => (k i).1 (h i), fun h i => ?_⟩
  by_cases a : n < i
  · rw [δ.coeff_pol, coeff_map, (mon_Q P v).coeff (i := i + 1) (by omega), if_neg (by omega), (mon_Q P v).coeff a]
    split_ifs with e <;> simp [e, δ.one, mul_comm]
  · exact (k ⟨i, by omega⟩).2 (h _)
theorem isHomogeneousElement_of_map_eq {g : El n R} (h : g.map δ.d = scalarTwistElement w (g.map δ.f)) : IsHomogeneousElement δ w g :=
  ⟨fun i k => ⟨congrArg (·.y i k) h⟩, fun j => ⟨congrArg (·.e j) h⟩⟩

theorem wt_tr {P : Dat F n R} (h : P.map δ.d = (P.map δ.f).tw ψ) (m : ∀ g h, ψ (g * h) = ψ g + ψ h) (μ : Mark F) : HasDerivationWeight δ (ψ μ.el) (μ.tr P) := by
  cases μ with
  | wild v g => exact .sum fun i => ⟨congrArg (·.δ v g i) h⟩
  | tame v a b =>
    have q := (wt_Q P v).2 fun i => congrArg (·.a v i) h
    have pw (g) (a : ℕ) : ψ (g ^ a) = a • ψ g := (MonoidHom.mk' (G := Multiplicative B) ψ m).map_pow g a
    rw [tr_tame]
    refine HasDerivationWeight.res ((q.deriv.mul ((HasDerivationWeight.var.pow _).mul ((wt_chart (η := P.η) (congrArg Dat.η h) v).pow _))).cast ?_) q (mon_Q P v)
    simp [Mark.el, m, pw]; ring

def DerivationAlong.lift (δ : DerivationAlong R B) : R →+* DualNumber B where
  toFun r := .inl (δ.f r) + .inr (δ.d r)
  map_one' := by simp [δ.one]
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [δ.mul, mul_comm]
theorem HasDerivationWeight.lift (h : HasDerivationWeight δ w r) : δ.lift r = δ.f r • (1 + w • DualNumber.eps) := by ext <;> simp [DerivationAlong.lift, h.1, mul_comm]
theorem HasDerivationWeight.congr (a : HasDerivationWeight δ w r) (b : HasDerivationWeight δ w s) (e : δ.f r = δ.f s) : δ.lift r = δ.lift s := by rw [a.lift, b.lift, e]
theorem HasDerivationWeight.eq_one (a : HasDerivationWeight δ w r) (z : w = 0) (e : δ.f r = 1) : δ.lift r = 1 := by simp [a.lift, z, e]
theorem IsHomogeneousElement.congr {g h : El n R} (a : IsHomogeneousElement δ w g) (b : IsHomogeneousElement δ w h) (e : g.map δ.f = h.map δ.f) : g.map δ.lift = h.map δ.lift :=
  El.ext (Matrix.ext fun i k => (a.y i k).congr (b.y i k) (congrArg (·.y i k) e)) (funext fun j => (a.e j).congr (b.e j) (congrArg (·.e j) e))
theorem IsHomogeneousElement.eq_one {g : El n R} (a : IsHomogeneousElement δ w g) (z : w = 0) (e : g.map δ.f = 1) : g.map δ.lift = 1 := by
  simpa using (a.cast z).congr .one (by simpa)

scoped instance dual_local [IsLocalRing B] : IsLocalRing (DualNumber B) := .of_isUnit_or_isUnit_one_sub_self fun a => by
  simpa [TrivSqZeroExt.isUnit_iff_isUnit_fst] using isUnit_or_isUnit_one_sub_self a.fst
scoped instance dual_isCompleteNoetherianLocal [IsCNL B] : IsCNL (DualNumber B) :=
  isCNL_of_finite_of_isLocalRing (algebraMap B _) (RingHom.finite_algebraMap.2 (inferInstanceAs (Module.Finite B (B × B))))

section
variable [IsLocalRing B] {G : Type} [TopologicalSpace G] {χ : G → B} (c : IsCont B χ)
include c
theorem lift_cont {x : G → R} (a : ∀ g, HasDerivationWeight δ (χ g) (x g)) (b : IsCont B fun g => δ.f (x g)) : IsCont (DualNumber B) fun g => δ.lift (x g) :=
  have : IsLocalHom (algebraMap B (DualNumber B)) := ⟨fun _ => TrivSqZeroExt.isUnit_inl_iff.1⟩
  ((b.smul ((IsCont.const 1).add (c.smul (.const DualNumber.eps)))).congr fun g => (a g).lift.symm).extend (IsCont.jacobson_le _)
theorem lift_hom [Group G] (m : ∀ g h, χ (g * h) = χ g + χ h) {t : Fin n → R} (ht : ∀ j, HasDerivationWeight δ 0 (t j)) {x : G → El n R}
    (a : ∀ g, IsHomogeneousElement δ (χ g) (x g)) (H : IsHom (δ.f ∘ t) fun g => (x g).map δ.f) : IsHom (δ.lift ∘ t) fun g => (x g).map δ.lift where
  one := (a 1).eq_one (by simpa using m 1 1) H.one
  mul g h := (((a _).cast (m g h)).congr ((a g).mul ht (a h)) ((H.mul g h).trans (map_groupMul ..).symm)).trans (map_groupMul ..)
  cont
    | .y i k => (lift_cont c (fun g => (a g).y i k) (((H.cont (.y i k)).add (.const ((1 : Mat n B) i k))).congr fun _ => sub_add_cancel ..)).sub (.const _)
    | .e j => lift_cont ((IsCont.const _).mul c) (fun g => (a g).e j) (H.cont (.e j))
end

variable (δ ψ) in
def IsTwistDerivation (P : Sol F n R) : Prop := P.map δ.d = (P.map δ.f).tw ψ
namespace IsTwistDerivation
variable {P : Sol F n R} (h : IsTwistDerivation δ ψ P)
include h
protected theorem w : HasDerivationWeight δ 0 P.w := .of_zero (congrArg (·.w) h)
theorem t (j) : HasDerivationWeight δ 0 (P.t j) := .of_zero (congrArg (·.t j) h)
theorem chr (v : WildPrime F) (g : Dec v.1) (i) : HasDerivationWeight δ (ψ g) (P.δ v g i) := ⟨congrArg (·.δ v g i) h⟩
theorem c (v : WildPrime F) (g : Dec v.1) : IsHomogeneousElement δ (ψ g) (P.c v g) := isHomogeneousElement_of_map_eq (congrArg (·.c v g) h)
theorem x (g) : IsHomogeneousElement δ (ψ g) (P.x g) := isHomogeneousElement_of_map_eq (congrArg (·.x g) h)
theorem j (v) : IsHomogeneousElement δ 0 (P.j v) := isHomogeneousElement_of_map_eq ((congrArg (·.j v) h).trans (by ext <;> simp [Sol.tw, scalarTwistElement]))
theorem dat : P.dat.map δ.d = (P.dat.map δ.f).tw ψ := Dat.ext (congrArg (·.w) h :) (congrArg (·.δ) h :) (congrArg Sol.η h :)
  (funext₂ fun v => (wt_Q P.dat v).1 (Q_dat P v ▸ .charpoly (.toMat h.t (h.x _).y)))

theorem isSol [IsLocalRing B] (hp : (p : B) ∈ maximalIdeal B) (m : ψ ∈ S.homs B) (z : ∀ v, ∀ g ∈ Tors v, ψ g = 0) (s : IsSol S (P.map δ.f)) :
    IsSol S (P.map δ.lift) where
  chr v i := ⟨fun a b => (((h.chr v (a * b) i).cast (m.1 a b)).congr ((h.chr v a i).mul (h.chr v b i))
      (((s.chr v i).mul a b).trans (map_mul δ.f ..).symm)).trans (map_mul ..),
    lift_cont ((homs_cont hp m).comp continuous_subtype_val) (fun g => h.chr v g i) (s.chr v i).cont,
    fun g a => (h.chr v g i).eq_one (z _ _ a) ((s.chr v i).tors g a)⟩
  comp v := lift_hom ((homs_cont hp m).comp continuous_subtype_val) (fun a b => m.1 a b) h.t (h.c v) (s.comp v)
  tors v g a := by
    have d {B : Type} [CommRing B] (f : R →+* B) : (toMat (P.map f).t ((P.map f).c v g).y).det = f (toMat P.t (P.c v g).y).det :=
      ((f.map_det _).trans (congrArg _ (map_toMat ..))).symm
    have e {B : Type} [CommRing B] (f : R →+* B) (j) : ((P.map f).c v g).a (P.map f).t j = f ((P.c v g).a P.t j) := by
      simp [El.a, map_minor, Loc.map]
    have H := s.tors v g a
    simp only [d, e] at H ⊢
    have c := (h.c v g).cast (z _ _ a)
    exact ⟨(HasDerivationWeight.det (.toMat h.t c.y)).eq_one (mul_zero _) H.1, fun j => ((HasDerivationWeight.minor h.t c.y j).sub ((h.t j).mul₀ (c.e j))).eq_one (mul_zero _) (H.2 j)⟩
  rep := lift_hom (homs_cont hp m) m.1 h.t h.x s.rep
  unr g a := (h.x g).eq_one (homs_unr m g a) (s.unr g a)
  chart v := by
    have e {B : Type} [CommRing B] (f : R →+* B) : 1 + orderPolyShift (P.map f).t ((P.map f).η v) ((P.map f).x (frob v.1)).y =
        (orderPolyEval P.t ((P.x (frob v.1)).y - 1) (1 + poly (P.η v))).map f := by
      rw [orderPolyEval_add, orderEval_one, ← orderPolyShift_eq, Matrix.map_add _ f.map_add, map_orderPolyShift, Matrix.map_one _ f.map_zero f.map_one]; rfl
    rw [e]
    exact Matrix.ext fun i k => ((h.x _).y i k).congr (.weight_orderPolyEval h.t (h.x _).y (wt_chart (η := P.η) (congrArg Sol.η h) v) i k)
      (congrFun₂ ((s.chart v).trans (e _)) i k)
  η_zero v a := funext fun i => by
    have f : δ.f (P.η v i) = 0 := congrFun (s.η_zero v a) i
    have d : δ.d (P.η v i) = twChart ψ (P.map δ.f).η v i := congrArg (·.η v i) h
    rw [twChart, s.η_zero v a, homs_unr m _ ⟨_, mt S.mem_primes.2 a, (isTau_tau v.2).1.1.1⟩] at d
    simp [DerivationAlong.lift, f, d, poly]
  frame v g := by
    have := ((h.x g).mul h.t (h.j v)).congr (((h.j v).mul h.t (h.c v g)).cast (add_comm ..))
    simp only [map_groupMul] at this
    exact this (s.frame v g)
end IsTwistDerivation

theorem tw_map (f : R →+* B) (ψ : F.G → R) (P : Sol F n R) : (P.tw ψ).map f = (P.map f).tw (f ∘ ψ) := by
  have this (v i) : f (twChart ψ P.η v i) = twChart (f ∘ ψ) (P.map f).η v i := by
    simp only [twChart, ← coeff_map, Polynomial.map_sub, Polynomial.map_smul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, map_X,
      ← derivative_map, map_poly]; rfl
  ext <;> simp [Sol.tw, Par.tw, scalarTwistElement, this]

def dv [Algebra O R] [Algebra O B] {f : R →ₐ[O] B} {s d} (hd : d ∈ Tan f s) : DerivationAlong R B := ⟨f, d, hd.1⟩

theorem stable_sup [Algebra O R] {d} (hd : d ∈ Tan (.id O R) ∅) {I : Ideal R} (h : ∀ r ∈ I, d r ∈ I) {s : Set R} (w : ∀ r ∈ s, ∃ w, HasDerivationWeight (dv hd) w r) :
    ∀ r ∈ I ⊔ .span s, d r ∈ I ⊔ .span s := by
  intro r m
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 m
  rw [map_add]
  refine Submodule.add_mem_sup (h a ha) ?_
  clear m
  induction hb using Submodule.span_induction with
  | mem r m => obtain ⟨w, ⟨e : d r = w * r⟩⟩ := w r m; exact e ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span m)
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul _ _ a b => rw [smul_eq_mul, hd.1]; exact add_mem (Ideal.mul_mem_left _ _ b) (Ideal.mul_mem_right _ _ a)

theorem exists_map_derivation_eq (Q : Sol F n B) : ∃ y : SCo F n → B, ∀ (δ : DerivationAlong R B) x, (∀ a, δ.d (x a) = y a) → (Sol.of x).map δ.d = Q := by
  let e (g : El n B) : El n B := ⟨g.y + 1, g.e⟩
  refine ⟨Sol.co ⟨⟨⟨Q.w, fun v g i => Q.δ v g i + 1⟩, Q.t, fun v g => e (Q.c v g)⟩, fun g => e (Q.x g), Q.η, fun v => e (Q.j v)⟩, fun δ x h => ?_⟩
  ext <;> simp [Sol.of, Loc.of, Par.of, ElementCoordinate.of, h, Sol.co, Loc.co, Par.co, ElementCoordinate.val, e, δ.one, Matrix.one_apply, apply_ite δ.d]

end ArtinAllFields.EF.RankInduction₂.Summands₂
