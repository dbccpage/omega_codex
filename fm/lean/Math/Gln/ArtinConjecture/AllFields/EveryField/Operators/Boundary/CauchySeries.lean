import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.DoubleSeriesDual
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.UnitDistributions
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CoefficientsPole
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Twist
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Stage
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.Cauchy
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.BoundaryKatz
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.Op.BoundaryOperators
open Filter Finset Ch _root_.ArtinAllFields.Cx
open MC (LaurentRing₃)
open MC.Th (stageThetaOperator zop_smul_add ch_zop_eq_coeff push_zop_eq_zop_comp)
open scoped ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
open Sh (Oper)
open DualOperator (BdSer)
variable {p n n' : ℕ} [Fact p.Prime] [NeZero n] [NeZero n'] {K R B J G : Type} [Field K] [NumberField K] [CommRing R] [CommRing B] [CommGroup G] [Finite G]

theorem sum_getD {M : Type} [AddCommMonoid M] (s : Finset J) (d : J) (f : J → M) : ∑ a ∈ range s.toList.length, f (s.toList.getD a d) = ∑ x ∈ s, f x := by
  rw [← s.sum_map_toList]
  induction s.toList with
  | nil => rfl
  | cons a l ih => simp only [List.length_cons, sum_range_succ', List.getD_cons_succ, ih, List.getD_cons_zero, List.map_cons, List.sum_cons, add_comm (f a)]

variable (G) in
def win (N : ℕ) : Finset (G × ℤ) := (Set.finite_univ (α := G)).toFinset ×ˢ Icc (-N : ℤ) N
def rest (x i j : G × ℤ) : G × ℤ := (x.1 / (i.1 * j.1), x.2 - (i.2 + j.2))
variable (R G) in
abbrev LaurentMonoidAlgebra := MonoidAlgebra (LaurentRing₃ R) G
def cf (x : G × ℤ) : LaurentMonoidAlgebra R G →ₗ[R] R :=
  ⟨⟨fun m => MC.LaurentRing₃.coeff x.2 (m.coeff x.1), by simp⟩, fun r m => HahnSeries.coeff_single_zero_mul (r := r) (x := m.coeff x.1) (a := x.2)⟩

theorem laurentMonoidCoeff_apply (x) (m : LaurentMonoidAlgebra R G) : cf x m = MC.LaurentRing₃.coeff x.2 (m.coeff x.1) := rfl

theorem cauchy (u x y : LaurentMonoidAlgebra R G) (l) : ∀ᶠ N in atTop, cf l (u * (x * y)) = ∑ i ∈ win G N, ∑ j ∈ win G N, cf (rest l i j) u * cf i x * cf j y := by
  have lau (x u : LaurentSeries R) (b : ℤ) : ∀ᶠ N : ℕ in atTop, ∀ k ≤ b, (x * u).coeff k = ∑ i ∈ Icc (-N : ℤ) N, x.coeff i * u.coeff (k - i) := by
    refine (eventually_ge_atTop (max (-x.order) (b - u.order)).toNat).mono fun N big k le => HahnSeries.coeff_mul.trans (sum_bij_ne_zero (fun i _ _ => i.1) ?_ ?_ ?_ ?_)
    · intro i m _
      obtain ⟨a, b, e⟩ := mem_addAntidiagonal.1 m
      have := HahnSeries.order_le_of_coeff_ne_zero a
      have := HahnSeries.order_le_of_coeff_ne_zero b
      rw [mem_Icc]; omega
    · exact fun i m _ j m' _ e => Prod.ext e (by have := (mem_addAntidiagonal.1 m).2.2; have := (mem_addAntidiagonal.1 m').2.2; omega)
    · exact fun i _ ne => ⟨(i, k - i), mem_addAntidiagonal.2 ⟨left_ne_zero_of_mul ne, right_ne_zero_of_mul ne, by simp⟩, ne, rfl⟩
    · exact fun i m _ => by rw [← (mem_addAntidiagonal.1 m).2.2, add_sub_cancel_left]
  have one (x u : LaurentMonoidAlgebra R G) (b : ℤ) : ∀ᶠ N in atTop, ∀ l : G × ℤ, l.2 ≤ b → cf l (x * u) = ∑ i ∈ win G N, cf i x * cf (l.1 / i.1, l.2 - i.2) u := by
    refine (eventually_all.2 fun g : G × G => lau (x.coeff g.1) (u.coeff g.2) b).mono fun N h l le => ?_
    change MC.LaurentRing₃.coeff l.2 ((x * u).coeff l.1) = _
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_of_support_subset _ (s := Set.finite_univ.toFinset) (by simp) _ (by simp), map_sum, win, sum_product]
    exact sum_congr rfl fun g _ => by rw [inv_mul_eq_div]; exact h (g, _) _ le
  obtain ⟨b, z⟩ := (eventually_all.2 fun g => MC.MainConjecturePropagation.ThetaPropagation.eventually_atBot_lau_coeff_eq_zero (x.coeff g)).exists
  filter_upwards [one x (y * u) l.2, one y u (l.2 - b)] with N e e'
  rw [mul_rotate', e l le_rfl]
  refine sum_congr rfl fun i _ => ?_
  by_cases lt : i.2 < b
  · simp [show cf i x = 0 from z _ _ lt]
  rw [e' _ (by dsimp only; omega), mul_sum]
  exact sum_congr rfl fun j _ => by simp only [rest, div_div, sub_sub]; ring

variable [Algebra ℤ_[p] R] [Algebra ℤ_[p] B] {X : Side p K} {L M : Set (Pl K)} {b : Bool} {𝒵₁ 𝒵₂ : Set ((Af K)ˣ × R)} {T : Oper (n + n') R X L}

theorem lin_smul {V : Type} [AddCommGroup V] [Module B V] (r : R) (Z : Oper n R X L) (φ : R →+* B) (π : Submodule B (GA K n → V)) :
    ((r • Z).push φ L).lin π ∅ = φ r • (Z.push φ L).lin π ∅ := by
  have e : (r • Z).push φ L = φ r • Z.push φ L := by
    rw [Algebra.smul_def, Algebra.smul_def, ← Sh.Oper.push_algebraMap φ le_rfl]; exact (Sh.Oper.pushHom φ le_rfl).map_mul _ _
  rw [e, DualOperator.lin_eq _ DualOperator.empty_supp, DualOperator.lin_eq _ DualOperator.empty_supp, map_smul]; rfl

def listCauchySeries (s : Finset J) (d : J × J) (r : J → J → R) (T₁ : J → Oper n R X L) (T₂ : J → Oper n' R X L) : Sh.BdVal n n' R X L :=
  let z (a : ℕ) := (s ×ˢ s).toList.getD a d
  ((s ×ˢ s).toList.length, fun a => r (z a).1 (z a).2 • T₁ (z a).1, fun a => T₂ (z a).2)

theorem psum_eq {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (s : ℕ → Finset J) (d r) (f : J → Module.End R V) (g : J → Module.End R W) (N) :
    letI z (a : ℕ) := (s N ×ˢ s N).toList.getD a d
    DualOperator.psum s r f g N = ∑ a ∈ range (s N ×ˢ s N).toList.length, TensorProduct.map (r (z a).1 (z a).2 • f (z a).1) (g (z a).2) := by
  rw [sum_getD _ d fun x => TensorProduct.map (r x.1 x.2 • f x.1) (g x.2)]
  simp only [DualOperator.psum, sum_product, TensorProduct.map_smul_left]

theorem hasBdLoc {I : Type} {s : ℕ → Finset J} {r T₁ T₂} (H : BdSer b T s r T₁ T₂ false 𝒵₁ 𝒵₂) (t : ℕ → Finset I) (e : I → J) (bij : ∀ N, Set.BijOn e (t N) (s N)) (d) :
    T.HasBdLoc b 𝒵₁ 𝒵₂ (atTop.map fun N => listCauchySeries (t N) d (fun i j => r (e i) (e j)) (fun i => T₁ (e i)) fun i => T₂ (e i)) := by
  rintro A W W₁ W₂ _ _ _ _ _ _ _ _ φ π σ μ π₀ π₁ π₂ _ h k std rfl t' z₁ z₂ _ _ F hF
  have H := H A φ ⟨h, k⟩ std π₀ ⟨t', z₁, z₂⟩
  dsimp only at H
  rw [DualOperator.tf_ep_natCast_eq] at H
  refine (H F hF).imp fun G => And.imp_right fun st c => eventually_map.2 ((st c).mono fun N eq => .trans (LinearMap.congr_fun ?_ c) eq)
  have sm {M : Type} [AddCommMonoid M] (f : J → M) : ∑ j ∈ s N, f j = ∑ i ∈ t N, f (e i) := (sum_nbij e (bij N).1 (bij N).2.1 (bij N).2.2 fun _ _ => rfl).symm
  simp only [listCauchySeries, lin_smul, DualOperator.psum, sm]
  exact (psum_eq t d (fun i j => φ (r (e i) (e j))) (fun i => ((T₁ (e i)).push φ L).lin π₀ ∅) (fun i => ((T₂ (e i)).push φ L).lin π₂ ∅) N).symm

theorem hasBd_congr {T₁ U₁ : Oper n R X L} {T₂ U₂ : Oper n' R X L} (H : T.HasBd b 𝒵₁ 𝒵₂ 1 (fun _ => T₁) fun _ => T₂) (a : (T₁ - U₁).Null) (c : (T₂ - U₂).Null) :
    T.HasBd b 𝒵₁ 𝒵₂ 1 (fun _ => U₁) fun _ => U₂ := by
  rintro A W W₁ W₂ _ _ _ _ _ _ _ _ φ π σ μ π₀ π₁ π₂ _ h k rfl t z₁ z₂ e _ F hF
  have ht {N} {V : Type} [AddCommGroup V] [Module A V] {T U : Oper N R X L} (a : (T - U).Null) (π : Submodule A (GA K N → V)) :
      Htpy A 0 ((T.push φ L).lin π ∅) ((U.push φ L).lin π ∅) := by
    have : (Sh.Oper.pushHom φ le_rfl _).Null := Sh.Oper.push_null φ le_rfl _ a
    rw [map_sub, Sh.Oper.null_iff, map_sub] at this
    obtain ⟨H, -, e⟩ := this
    rw [DualOperator.lin_eq _ DualOperator.empty_supp, DualOperator.lin_eq _ DualOperator.empty_supp]
    exact ⟨_, e ⟨V, π, ∅, DualOperator.empty_supp⟩⟩
  refine (H A W W₁ W₂ φ π σ μ π₀ π₁ π₂ _ h k rfl t z₁ z₂ F hF).trans ?_
  rw [sum_range_one, sum_range_one]
  exact ((Bd.BoundaryCoefficients.htpy_tensor X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (DualOperator.isHom_lin _ DualOperator.empty_supp) (DualOperator.isHom_lin _ DualOperator.empty_supp) (ht a π₀) (ht c π₂)).right
    (h.isEquiv_faceMap k t b).1).cast (add_zero _)

variable {χ : Kˣ →* LaurentRing₃ R} {t : (Af K)ˣ → LaurentRing₃ R} (cl : (Af K)ˣ →* G)

variable (X L M t) in
def letter (c : Ker n n K (LaurentRing₃ R)) (x : G × ℤ) : Oper n R X L := stageThetaOperator X L M c (fun a => if cl a = x.1 then t a else 0) (MC.LaurentRing₃.coeff x.2)
variable (G) in
abbrev up : LaurentRing₃ R →+* LaurentMonoidAlgebra R G := MonoidAlgebra.singleOneRingHom
variable (t) in
def taut : (Af K)ˣ → LaurentMonoidAlgebra R G := (fun a => MonoidAlgebra.of _ _ (cl a)) * up G ∘ t
variable (X L M t) in
abbrev whole (c : Ker n n K (LaurentRing₃ R)) : Oper n (LaurentMonoidAlgebra R G) X L := Sh.Oper.zeta X L M (up G ∘ c ·) (taut t cl)

variable {cl} (hc : IsClassFn M cl)
include hc

theorem zeta_mul {χ t} {c : Ker n n K B} (z : IsZeta X M χ c t) (f : G → B) : IsZeta X M χ c ((fun a => f (cl a)) * t) :=
  ⟨z.lev, z.nil, z.ker, (hc.smooth.comp f).mul z.cls.smooth, fun x u => by simp only [Pi.mul_apply, hc.princ, z.cls.princ, mul_left_comm],
    fun x u h => by simp only [Pi.mul_apply, hc.unram x u h, z.cls.unram x u h]⟩

theorem zeta_cut {χ t} {c : Ker n n K B} (z : IsZeta X M χ c t) (q) : IsZeta X M χ c fun a => if cl a = q then t a else 0 := by
  simpa [Pi.mul_def] using zeta_mul hc z fun g => if g = q then 1 else 0

theorem zeta_taut {c : Ker n n K (LaurentRing₃ R)} (z : IsZeta X M χ c t) : IsZeta X M ((up G).toMonoidHom.comp χ) (up G ∘ c ·) (taut t cl) := zeta_mul hc (z.map _) _

variable (le : L ⊆ M)
include le

omit hc in
theorem zetaOperator_map {A : Type} [CommRing A] [Algebra ℤ_[p] A] {χ t} {c : Ker n n K A} (z : IsZeta X M χ c t) (φ : A →+* B) (ℓ : B →+ R) :
    stageThetaOperator X L M (φ ∘ c ·) (φ ∘ t) ℓ = stageThetaOperator X L M c t (ℓ.comp φ.toAddMonoidHom) :=
  congrArg (Sh.Oper.of X L) (funext fun C => z.coeff_map (Sh.ExactFreeChains.isOrd le z.lev C) φ ℓ)

theorem letter_map {χ t} {c : Ker n n K B} (z : IsZeta X M χ c t) (φ : B →+* LaurentRing₃ R) (x) :
    letter X L M (φ ∘ t) cl (φ ∘ c ·) x = stageThetaOperator X L M c (fun a => if cl a = x.1 then t a else 0) ((MC.LaurentRing₃.coeff x.2).comp φ.toAddMonoidHom) := by
  rw [← zetaOperator_map le (zeta_cut hc z _)]; simp only [letter, Function.comp_def, apply_ite φ, map_zero]

theorem zetaOperator_tautological_eq_sum [Fintype G] {c : Ker n n K (LaurentRing₃ R)} (z : IsZeta X M χ c t) (ℓ : LaurentMonoidAlgebra R G →+ B) :
    stageThetaOperator X L M (up G ∘ c ·) (taut t cl) ℓ = ∑ q, stageThetaOperator X L M c (fun a => if cl a = q then t a else 0) (ℓ.comp (MonoidAlgebra.singleAddHom q)) := by
  have z' := zeta_mul hc (z.map (up G))
  let F : (G → LaurentMonoidAlgebra R G) →+ Oper n B X L := .mk' (fun f => stageThetaOperator X L M (up G ∘ c ·) ((fun a => f (cl a)) * up G ∘ t) ℓ) fun f g => by
    have := zop_smul_add (z' f) le ℓ (z' g).cls 1
    rwa [one_smul, ← add_mul, show ℓ.comp (.mulLeft 1) = ℓ from AddMonoidHom.ext (by simp)] at this
  refine ((congrArg F (univ_sum_single (MonoidAlgebra.of (LaurentRing₃ R) G))).symm.trans (map_sum F _ _)).trans (sum_congr rfl fun q _ => ?_)
  have := (MC.Th.zop_smul_eq_comp_mulLeft ((zeta_cut hc z q).map (up G)) le ℓ (MonoidAlgebra.of _ _ q)).trans (zetaOperator_map le (zeta_cut hc z q) _ _)
  refine .trans (congrArg (stageThetaOperator X L M _ · ℓ) (funext fun a => ?_)) (this.trans (congrArg _ (AddMonoidHom.ext (by simp))))
  by_cases e : cl a = q <;> simp [e]

theorem coeffOp_cf_eq_letter {c : Ker n n K (LaurentRing₃ R)} (z : IsZeta X M χ c t) (x) : Bd.BoundaryCoefficients.coeffOp X L M (up G ∘ c ·) (taut t cl) (cf x).toAddMonoidHom = letter X L M t cl c x := by
  have := Fintype.ofFinite G
  exact (zetaOperator_tautological_eq_sum hc le z _).trans ((Fintype.sum_eq_single x.1 fun q ne => .trans (congrArg _ (AddMonoidHom.ext (by simp [laurentMonoidCoeff_apply, ne])))
    (MC.Th.isLinearMap_zop (zeta_cut hc z q) le).map_zero).trans (congrArg _ (AddMonoidHom.ext (by simp [laurentMonoidCoeff_apply]))))

theorem whole_congr {c c' : Ker n n K (LaurentRing₃ R)} (z : IsZeta X M χ c t) (z' : IsZeta X M χ c' t) (ex : (zetaSite n X M χ).IsExact (c - c')) :
    (whole X L M t cl c - whole X L M t cl c').Null := by
  have := Fintype.ofFinite G
  have e {c : Ker n n K (LaurentRing₃ R)} (z : IsZeta X M χ c t) : whole X L M t cl c = _ := (Bd.BoundaryCoefficients.zeta_eq (zeta_taut hc z) le).trans (zetaOperator_tautological_eq_sum hc le z _)
  rw [e z, e z', ← sum_sub_distrib]
  have key {B : Type} [CommRing B] [Algebra ℤ_[p] B] {t} (z : IsZeta X M χ c t) (z' : IsZeta X M χ c' t) (ℓ : LaurentRing₃ R →+ B) : (stageThetaOperator X L M c t ℓ - stageThetaOperator X L M c' t ℓ).Null := by
    have := Sh.Oper.push_null (.id B) le (stageThetaOperator X M M c t ℓ - stageThetaOperator X M M c' t ℓ) (by rw [Sh.Oper.null_sub, ch_zop_eq_coeff z le_rfl, ch_zop_eq_coeff z' le_rfl]; exact z.congr_nat _ z' ex)
    have e (Z : Oper n B X M) : Sh.Oper.pushHom (.id B) le Z = Z.push (.id B) L := rfl
    rwa [← e, map_sub, e, e, push_zop_eq_zop_comp z le_rfl _ _ le, push_zop_eq_zop_comp z' le_rfl _ _ le] at this
  exact sum_induction _ Sh.Oper.Null (fun _ _ => .add) Sh.Oper.null_zero fun q _ => key (zeta_cut hc z q) (zeta_cut hc z' q) _

omit hc in
theorem ser_coeff [Algebra R B] (d : J × J) {χ t c} {c₁ : Ker n n K B} {c₂ : Ker n' n' K B} (z : IsZeta X M χ c t) (z₁ : IsZeta X M χ c₁ t) (z₂ : IsZeta X M χ c₂ t) {u : B}
    (H : (Sh.Oper.zeta X L M c t).HasBd b (Prod.map id (algebraMap R B) '' 𝒵₁) (Prod.map id (algebraMap R B) '' 𝒵₂) 1 (fun _ => u • Sh.Oper.zeta X L M c₁ t)
      fun _ => Sh.Oper.zeta X L M c₂ t) (ℓ : J → B →ₗ[R] R) (l) {s : ℕ → Finset J} {r : J → J → R}
    (eq : ∀ x y, ∀ᶠ N in atTop, ℓ l (u * (x * y)) = ∑ i ∈ s N, ∑ j ∈ s N, r i j * ℓ i x * ℓ j y) : BdSer b (Bd.BoundaryCoefficients.coeffOp X L M c t (ℓ l).toAddMonoidHom) s r
      (fun i => Bd.BoundaryCoefficients.coeffOp X L M c₁ t (ℓ i).toAddMonoidHom) (fun i => Bd.BoundaryCoefficients.coeffOp X L M c₂ t (ℓ i).toAddMonoidHom) true 𝒵₁ 𝒵₂ := by
  intro A _ _ φ P ex π₀ fit F hF
  rw [DualOperator.tf_ep_natCast_eq]
  let e (N a : ℕ) := (s N ×ˢ s N).toList.getD a d
  obtain ⟨G, ht, st⟩ := Bd.BoundaryCoefficients.Pack.Extends.loc le z (fun _ => z₁) (fun _ => z₂) H (𝔊 := atTop) (ℓ := ℓ l) (m := fun N => (s N ×ˢ s N).toList.length)
    (ℓ₁ := fun N _ a => r (e N a).1 (e N a).2 • (ℓ (e N a).1).toAddMonoidHom) (ℓ₂ := fun N _ a => (ℓ (e N a).2).toAddMonoidHom)
    (fun _ _ x y => (eq x y).mono fun N h => by rw [h, ← sum_product', ← sum_getD _ d]; rfl) φ ex fit F hF
  refine ⟨G, ht, fun y => (st y).mono fun N h => .trans (LinearMap.congr_fun ?_ y) h⟩
  rw [psum_eq _ d, one_mul]
  have sm (r : R) (ℓ : B →+ R) : Bd.BoundaryCoefficients.coeffOp X L M c₁ t (r • ℓ) = r • Bd.BoundaryCoefficients.coeffOp X L M c₁ t ℓ := (MC.Th.isLinearMap_zop z₁ le).map_smul r ℓ
  exact sum_congr rfl fun a m => by rw [Nat.mod_eq_of_lt (mem_range.1 m), sm, lin_smul]

theorem ser_whole {c} {c₁ : Ker n n K (LaurentRing₃ R)} {c₂ : Ker n' n' K (LaurentRing₃ R)} (z : IsZeta X M χ c t) (z₁ : IsZeta X M χ c₁ t) (z₂ : IsZeta X M χ c₂ t) {u : LaurentMonoidAlgebra R G}
    (H : (whole (n := n + n') X L M t cl c).HasBd b (Prod.map id (algebraMap R _) '' 𝒵₁) (Prod.map id (algebraMap R _) '' 𝒵₂) 1 (fun _ => u • whole X L M t cl c₁)
      fun _ => whole X L M t cl c₂) (r : G × ℤ → R) (e : ∀ x, cf x u = r x) (x) :
    BdSer b (letter X L M t cl c x) (win G) (fun i j => r (rest x i j)) (letter X L M t cl c₁) (letter X L M t cl c₂) true 𝒵₁ 𝒵₂ := by
  simpa only [coeffOp_cf_eq_letter hc le z, coeffOp_cf_eq_letter hc le z₁, coeffOp_cf_eq_letter hc le z₂, e] using ser_coeff le 1 (zeta_taut hc z) (zeta_taut hc z₁) (zeta_taut hc z₂) H cf x (cauchy u · · x)

omit hc le
variable (L M cl n) in
def katz (κ : X.KroneckerData B) (g : B →+* R) (x : G × ℤ) : Oper n R X L := Sh.Oper.zeta X L M (g ∘ ArtinAllFields.Zeta.kernel κ n n ·) fun a => if x.2 = 0 ∧ cl a = x.1 then 1 else 0

theorem zeta_katz (κ : X.KroneckerData B) (g : B →+* R) (lev : IsLev p M) (nil : IsNilpotent (p : R)) : IsZeta X M 1 (g ∘ ArtinAllFields.Zeta.kernel κ n n ·) 1 :=
  ⟨lev, nil, Bd.CentralCharacter₄.cocycle_map (ArtinAllFields.Zeta.isKernel κ n n) ⟨g, EndMap.map_padic nil g⟩, .one, by simp, by simp⟩

include hc le in
theorem push_katz {A : Type} [CommRing A] [Algebra ℤ_[p] A] (κ : X.KroneckerData B) (g : B →+* A) (φ : A →+* R) (lev : IsLev p M) (nil : IsNilpotent (p : A)) (x) :
    (katz n L M cl κ g x).push φ L = katz n L M cl κ (φ.comp g) x := by
  have := Sh.PatchedKunneth.Bd.zeta_push (zeta_mul hc (zeta_katz (n := n) κ g lev nil) fun q => if x.2 = 0 ∧ q = x.1 then 1 else 0) le φ le_rfl
  rw [mul_one] at this
  exact this.trans (congrArg (Sh.Oper.zeta X L M _) (funext (by simp)))

variable (n n') in
theorem ser_katz (κ : X.KroneckerData B) : ∃ (w : B) (u : Bool → ℤ_[p]ˣ), ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (g : B →+* R), IsNilpotent (p : R) → IsUnit (g w) ∧
    ∀ (G : Type) [CommGroup G] [Finite G] {L M} {cl : (Af K)ˣ →* G}, IsClassFn M cl → L ⊆ M → IsLev p M → ∀ b 𝒵₁ 𝒵₂ x, BdSer b (katz (n + n') L M cl κ g x) (win G)
      (fun i j => algebraMap _ R (u b).1 * g w * if (rest x i j).1 = 1 ∧ (rest x i j).2 = 0 then 1 else 0) (katz n L M cl κ g) (katz n' L M cl κ g) true 𝒵₁ 𝒵₂ := by
  obtain ⟨w, u, H⟩ := Sh.Oper.hasBd_katz n n' κ
  refine ⟨w, u, fun R _ _ g nil => ⟨(H R g nil).1, fun G _ _ L M cl hc le lev b 𝒵₁ 𝒵₂ => ?_⟩⟩
  have z (n) [NeZero n] := zeta_katz (n := n) κ g lev nil
  have co (k) (r : R) : MC.LaurentRing₃.coeff k (lC r) = if k = 0 then r else 0 := HahnSeries.coeff_single.trans (by congr)
  have e (n) [NeZero n] : katz n L M cl κ g = letter X L M (lC ∘ 1) cl fun s => lC ∘ g ∘ ArtinAllFields.Zeta.kernel κ n n s := funext fun x => by
    have := Bd.BoundaryCoefficients.zeta_eq (zeta_mul hc (z n) fun q => if x.2 = 0 ∧ q = x.1 then 1 else 0) le
    rw [mul_one] at this
    rw [letter_map hc le (z n)]
    refine this.trans (.trans (congrArg (stageThetaOperator X L M _ · _) ?_) ((MC.Th.zop_smul_eq_comp_mulLeft (zeta_cut hc (z n) x.1) le (.id R) (if x.2 = 0 then 1 else 0)).trans (congrArg _ ?_))) <;>
      ext <;> by_cases h : x.2 = 0 <;> simp [co, h]
  rw [e, e, e]
  have c : IsClassFn M (taut (lC ∘ (1 : (Af K)ˣ → R)) cl) := ArtinAllFields.Pat.cls_comp hc fun q => MonoidAlgebra.of (LaurentRing₃ R) G q * up G (lC 1)
  refine ser_whole hc le ((z _).map lC) ((z _).map lC) ((z _).map lC) ((H (LaurentMonoidAlgebra R G) ((algebraMap R _).comp g) (zeta_taut hc ((z n).map lC)).nil).2 b _ _ L M lev le _ 1 _ _
    c (fun _ => ⟨c, c⟩) (by simp [taut])) (fun x => _ * if x.1 = 1 ∧ x.2 = 0 then 1 else 0) fun x => ?_
  rw [Algebra.smul_def, ← Bd.BoundaryCoefficients.map_padic nil (algebraMap R _), RingHom.comp_apply, ← map_mul]
  generalize _ * g w = r
  change MC.LaurentRing₃.coeff x.2 (Finsupp.single 1 (lC r) x.1) = _
  by_cases h : x.1 = 1 <;> simp [h, co]

end ArtinAllFields.EF.Op.BoundaryOperators
