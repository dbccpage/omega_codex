import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Partition
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PerfectComplexes.StepFunctionsDense
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.KoszulRetract
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Eigenvalue
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Dictionary
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.BlockStep₂.SheetValues
open CategoryTheory IsLocalRing Sh ArtinSoluble.CA
open RankInduction₂ (Vec)
open ArtinAllFields.OperatorCalculus (Htpy)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S T : F.Lev} {W A C L : Type} [CommRing A] [CommRing C] [Field L]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {y y' : Datum (n + 1) (StageRingProduct R) S}

theorem vec_of_part {M : Type*} [Monoid M] {K Y : ArtinAllFields.OperatorCalculus.Cx L} {j} (w : Vec K j) {a : M → (Y ⟶ Y)} (one : a 1 = 𝟙 _) (mul : ∀ T U, a (T * U) = a U ≫ a T)
    {g : C →+* L} {e val} (h : PerfectComplexOperators.Part K a g e val) {s : Set M} (su : ∀ T ∈ e.support, T ∈ Submonoid.closure s) :
    ∃ c : Vec Y j, ∀ U v, val U v → c.val (a U) = g v ∧ ((∀ T ∈ s, Htpy (a (U * T)) (a (T * U))) →
      ∀ T, c.val (a (T * U)) = g v * c.val (a T) ∧ c.val (a (U * T)) = g v * c.val (a T)) := by
  obtain ⟨ι, π, r, pr, H⟩ := h
  obtain ⟨c, hc⟩ : ∃ c : Vec Y j, ∀ f, c.val f = w.val (ι ≫ f ≫ π) :=
    ⟨⟨_, _, RankInduction₂.InductionComplexes.cyc w ι, RankInduction₂.InductionComplexes.cocyc w π, (MC.OperatorDuality.vec_htpy w r.some).trans w.one⟩, fun _ => rfl⟩
  refine ⟨c, fun U v m => ?_⟩
  replace H := H U v m
  simp only [hc]
  refine ⟨(AutomorphicLocus.val_htpy w H).trans ((congrArg _ w.one).trans (mul_one _)), fun cm T => And.imp (AutomorphicLocus.val_htpy w) (AutomorphicLocus.val_htpy w) ?_⟩
  simp only [AutomorphicLocus.htpy_iff, mul, Functor.map_comp, Functor.map_smul, CategoryTheory.Functor.map_id, Finsupp.sum, Functor.map_sum] at r pr H cm ⊢
  set Q := HomotopyCategory.quotient (ModuleCat.{0} L) (ComplexShape.up ℤ)
  have this (T) (m : T ∈ Submonoid.closure s) : Q.map (a T) ≫ Q.map (a U) = Q.map (a U) ≫ Q.map (a T) := by
    induction m using Submonoid.closure_induction with
    | mem T m => exact cm T m
    | one => simp [one]
    | mul _ _ _ _ x y => simp only [mul, Functor.map_comp, Category.assoc, x, reassoc_of% y]
  have k : (Q.map π ≫ Q.map ι) ≫ Q.map (a U) = Q.map (a U) ≫ Q.map π ≫ Q.map ι := by
    rw [pr, Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun T m => by rw [Linear.smul_comp, Linear.comp_smul, this T (su T m)]
  have x : Q.map ι ≫ Q.map (a U) = g v • Q.map ι := by simpa [reassoc_of% r, reassoc_of% H] using Q.map ι ≫= k
  have z : Q.map (a U) ≫ Q.map π = g v • Q.map π := by simpa [r, H] using k.symm =≫ Q.map π
  simp [reassoc_of% x, z]

theorem rev_map [Nontrivial C] (u : C →+* L) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) C) (k) : (M.map u).charpolyRev.coeff k = u (M.charpolyRev.coeff k) := by
  simp only [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim]
  rw [Matrix.charpoly_map, Polynomial.coeff_map]

theorem eig_dual {G : Type*} [Monoid G] {val : G → L} {h : ℕ → G} {M M' : Matrix (Fin (n + 1)) (Fin (n + 1)) L}
    (e : ∀ k U, val (U * h k) = M'.charpolyRev.coeff k * val U ∧ val (h k * U) = M'.charpolyRev.coeff k * val U) (Φ : G →* G) (ff : ∀ U, Φ (Φ U) = U)
    (rel : ∀ k ≤ n + 1, Φ (h k) * h (n + 1) = h (n + 1 - k)) (zero : ∀ V, val (Φ (h 0) * V) = val V) {k}
    (big : n + 1 < k → ∀ U V, val (U * Φ (h k) * V) = val (U * h k * V)) (inv : M' * M = 1) (U) :
    val (U * Φ (h k)) = M.charpolyRev.coeff k * val U ∧ val (Φ (h k) * U) = M.charpolyRev.coeff k * val U := by
  obtain l | l := lt_or_ge (n + 1) k
  · have z (M : Matrix (Fin (n + 1)) (Fin (n + 1)) L) : M.charpolyRev.coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (M.reverse_charpoly ▸ (Polynomial.reverse_natDegree_le _).trans_lt (by simpa))
    simpa [e, z] using And.intro (big l U 1) (big l 1 U)
  have r (k) (l : k ≤ n + 1) : val (Φ (h k) * U) = M'.charpolyRev.coeff (n + 1 - k) * val (Φ (h (n + 1)) * U) := by
    rw [← (e _ _).2, ← mul_assoc, ← ff (h (n + 1 - k)), ← Φ.map_mul, rel _ (Nat.sub_le ..), Nat.sub_sub_self l]
  refine ⟨mul_left_cancel₀ (right_ne_zero_of_mul_eq_one ((MC.OperatorDuality.rev_inv inv le_rfl).trans (by simp [Polynomial.coeff_zero_eq_eval_zero]))) ?_, ?_⟩
  · rw [← (e _ _).1, mul_assoc, rel k l, (e _ _).1, ← MC.OperatorDuality.rev_inv inv l]; ring
  · rw [← zero U, r k l, r 0 (Nat.zero_le _), ← MC.OperatorDuality.rev_inv inv l, mul_assoc]; rfl

theorem exists_val_patF_map_eq (x : StageRingProduct R →+* L) {Y Y' : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (f : ∀ i, Y i ≅ Y' i) {j} (c : Vec ((patchingFunctor x).obj Y') j) : ∃ z : Vec ((patchingFunctor x).obj Y) j,
    ∀ (a : Y ⟶ Y) (b : Y' ⟶ Y'), (∀ i, a i ≫ (f i).hom = (f i).hom ≫ b i) → z.val ((patchingFunctor x).map a) = c.val ((patchingFunctor x).map b) :=
  (MC.OperatorDuality.vec_iso c ((patchingFunctor x).mapIso (Pi.isoMk f))).imp fun _ h a b e => h _ _ (by
    rw [Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]; exact congrArg _ (funext e))

variable (y) in
structure HasLine (x : StageRingProduct R →+* L) (M : F.Prime → Matrix (Fin (n + 1)) (Fin (n + 1)) L) (val : D.Ops (n + 1) S R → L) : Prop where
  eig : ∀ v ∉ S.primes, ∀ k U, val (U * D.hecke _ S R v k) = (M v).charpolyRev.coeff k * val U ∧ val (D.hecke _ S R v k * U) = (M v).charpolyRev.coeff k * val U
  vec : ∃ c : Vec (D.patchedFlagComplex x ⊥ y) (Sh.top (n + 1) D.K), ∀ U, c.val (D.patchedOperatorEnd x ⊥ U y) = val U

theorem isSupp_bot (m) : D.X.IsSupp (D.lev S m) ((⊥ : ℕ → Set _) m) := fun _ h _ _ => h

theorem htpy_oop_of_sub_null {x : StageRingProduct R →+* L} (ae : FactorsThroughGerm x) {U V : D.Ops (n + 1) S R} (h : ∀ i, (U i - V i).Null) : Htpy (D.patchedOperatorEnd x ⊥ U y) (D.patchedOperatorEnd x ⊥ V y) :=
  ae.map_htpy (.of_forall fun i => by
    obtain ⟨h, -⟩ := h i
    simp only [Oper.on, dif_pos (isSupp_bot D i.2)]
    exact ⟨Homotopy.equivSubZero.symm (h _)⟩)

variable {D} in
theorem HasLine.congr {x : StageRingProduct R →+* L} {M val} (h : HasLine D y x M val) (ae : FactorsThroughGerm x) {U V : D.Ops (n + 1) S R} (e : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, U i = V i) : val U = val V := by
  obtain ⟨c, k⟩ := h.vec
  rw [← k, ← k, show D.patchedOperatorEnd x ⊥ U y = D.patchedOperatorEnd x ⊥ V y from ae.map_congr (e.mono fun i e => congrArg (Oper.on · _ _) e)]

theorem chr_inv (χ : S.H →* Aˣ) (m) : D.chr χ⁻¹ m = (D.chr χ m)⁻¹ := by
  have k {χ : S.H →* Aˣ} {ψ} (h : D.IsChr χ m ψ) : D.IsChr χ⁻¹ m ψ⁻¹ := ⟨fun a => congrArg Inv.inv (h.at_ a),
    h.order.imp fun _ e => (inv_pow ψ _).trans (inv_eq_one.2 e), fun a => congrArg Inv.inv (h.wild a), fun a => congrArg Inv.inv (h.ϖ a), fun a => congrArg Inv.inv (h.τ a)⟩
  by_cases h : ∃ ψ, D.IsChr χ m ψ
  · obtain ⟨ψ, h⟩ := h; rw [FixedFieldPlaces.chr_eq h, FixedFieldPlaces.chr_eq (k h)]
  · rw [Num.chr, Num.chr, dif_neg h, dif_neg fun ⟨ψ, a⟩ => h ⟨ψ⁻¹, k a⟩]; rfl

attribute [local irreducible] patchingFunctor Oper.flip Oper.on in
theorem vec_dual (x : StageRingProduct R →+* L) (ok : y.Ok) (e : ∀ i, y'.δ i = (y.δ i.rev)⁻¹) {j} : ∀ c : Vec (D.patchedFlagComplex x ⊥ y') j, ∃ z : Vec (D.patchedFlagComplex x ⊥ y) j,
    ∀ U, z.val (D.patchedOperatorEnd x ⊥ U y) = c.val (D.patchedOperatorEnd x ⊥ (fun i => (U i).flip) y') := by
  have this (i : StageIndex₂) := MC.OperatorDuality.exists_iso (X := D.X) (δ := D.stageCharacter₂ y i) (δ' := D.stageCharacter₂ y' i) (D.isLev S i.2) (ok.ring i.1).nil fun k => by
    rw [Num.stageCharacter₂, Num.stageCharacter₂, ← chr_inv]
    exact congrArg (D.chr · _) (MonoidHom.ext fun a => by simp only [Datum.at_, Datum.map, e]; rfl)
  choose f hf using this
  rw [show (⊥ : ℕ → Set (ArtinAllFields.Cx.Pos D.K)) = fun _ => ∅ from rfl]
  unfold Num.patchedOperatorEnd Num.patchedFlagComplex
  refine fun c => (exists_val_patF_map_eq x f c).imp fun z hz U => hz _ _ fun i => ?_
  have := hf i (U i).flip
  rwa [Oper.flip_flip _ (D.isLev S _) (ok.ring _).nil] at this

attribute [local irreducible] Oper.flip Oper.hecke in
variable {D} in
theorem HasLine.dual {x : StageRingProduct R →+* L} {M M' : F.Prime → Matrix (Fin (n + 1)) (Fin (n + 1)) L} {val} (h : HasLine D y' x M' val) (ok : y.Ok) (ae : FactorsThroughGerm x) (e : ∀ i, y'.δ i = (y.δ i.rev)⁻¹) (inv : ∀ v, M' v * M v = 1) :
    HasLine D y x M fun U => val fun i => (U i).flip := by
  refine ⟨fun v nv k U => ?_, ?_⟩
  · have out : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, D.pl v i.2 ∉ D.lev S i.2 := Pat.StageUltrafilter₃.of_forall fun _ => (D.mem_lev S v).mono fun m e => mt e.1 nv
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : D.Ops (n + 1) S R →* D.Ops (n + 1) S R, ∀ U : D.Ops (n + 1) S R, (fun i => (U i).flip) = Φ U :=
      ⟨⟨⟨fun U i => (U i).flip, funext fun _ => map_one _⟩, fun _ _ => funext fun _ => map_mul _ _ _⟩, fun _ => rfl⟩
    have same (k) (e : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (D.hecke (n + 1) S R v k i).flip = D.hecke (n + 1) S R v k i) (U V) :
        val (U * Φ (D.hecke _ S R v k) * V) = val (U * D.hecke _ S R v k * V) := h.congr ae (e.mono fun i e => by simp only [← hΦ, Pi.mul_apply, e])
    have ff (U) : Φ (Φ U) = U := by simp only [← hΦ]; exact funext fun i => Oper.flip_flip _ (D.isLev S _) (ok.ring _).nil
    have rel (k) (l : k ≤ n + 1) : Φ (D.hecke _ S R v k) * D.hecke _ S R v (n + 1) = D.hecke _ S R v (n + 1 - k) := by
      rw [← hΦ]; exact funext fun i => Oper.flip_hecke (D.isLev S _) (ok.ring _).nil _ l
    have zero (V) : val (Φ (D.hecke _ S R v 0) * V) = val V := h.congr ae (out.mono fun i m => by
      simp only [← hΦ, Pi.mul_apply, Num.hecke, MC.OperatorDuality.hecke_zero (D.isLev S _) m, map_one, one_mul])
    have big (l : n + 1 < k) := same k (out.mono fun i m => by simp only [Num.hecke, MC.OperatorDuality.hecke_big (D.isLev S _) m l, map_zero])
    rw [hΦ U, hΦ (U * D.hecke _ S R v k), hΦ (D.hecke _ S R v k * U), Φ.map_mul, Φ.map_mul]
    exact eig_dual (h.eig v nv) Φ ff rel zero big (inv v) _
  obtain ⟨c, k⟩ := h.vec
  exact (vec_dual D x ok e c).imp fun _ z U => (z U).trans (k _)

open Polynomial in
theorem exists_chart (φ τ : Fin (n + 1) → Aˣ) {P : A[X]} (e : ∀ i, (τ i).1 = 1 + P.eval ((φ i).1 - 1)) (m : ℕ) :
    ∃ c : Fin (n + 1) → A, ∀ i, ∑ k, c k * ((φ i)⁻¹.1 - 1) ^ k.1 = ((φ i).1 - 1) ^ m * -(τ i)⁻¹.1 := by
  nontriviality A
  let B := (aeval (R := A) fun i => (φ i)⁻¹.1 - 1).range
  have inv (u : Fin (n + 1) → Aˣ) (h : (fun i => (u i).1) ∈ B) : (fun i => (u i)⁻¹.1) ∈ B := by
    have : B.val.toRingHom.IsIntegral := .tower_top (algebraMap A B) _ (Algebra.IsIntegral.of_finite A (Fin (n + 1) → A)).1
    obtain ⟨b, e⟩ := ((this.isLocalHom Subtype.val_injective).1 ⟨_, h⟩ (Pi.isUnit_iff.2 fun i => (u i).isUnit)).exists_right_inv
    exact (congrArg (· ∈ B) (funext fun i => Units.inv_eq_of_mul_eq_one_right (u := u i) (congrArg (·.1 i) e))).mpr b.2
  obtain ⟨Q, q⟩ := inv (fun i => (φ i)⁻¹) ⟨X + 1, by ext; simp⟩
  replace q (i) : Q.eval ((φ i)⁻¹.1 - 1) = φ i := by simpa using congrFun q i
  obtain ⟨V, v⟩ := inv τ ⟨1 + P.comp (Q - 1), by ext; simp [q, e]⟩
  replace v (i) : V.eval ((φ i)⁻¹.1 - 1) = (τ i)⁻¹ := by simpa using congrFun v i
  refine ⟨fun k => (((Q - 1) ^ m * -V) %ₘ Lagrange.nodal .univ fun i => (φ i)⁻¹.1 - 1).coeff k, fun i => ?_⟩
  rw [sum_fin (fun k a => a * ((φ i)⁻¹.1 - 1) ^ k) (by simp) ((degree_modByMonic_lt _ Lagrange.nodal_monic).trans_le (by simp)), ← eval_eq_sum,
    Polynomial.eval, eval₂_modByMonic_eq_self_of_root (Lagrange.eval_nodal_at_node (v := fun i => (φ i)⁻¹.1 - 1) (Finset.mem_univ i))]
  simp [q, v]

theorem exists_datum (ok : y.Ok) (nb : y.Numbered) : ∃ y' : Datum (n + 1) (StageRingProduct R) S, y'.Ok ∧ y'.Numbered ∧ ∀ i, y'.δ i = (y.δ i.rev)⁻¹ := by
  choose c hc using fun v : Tame S => exists_chart (y.δ · v.φ) (y.δ · v.τ) (nb.τ v)
  refine ⟨⟨fun i => (y.δ i.rev)⁻¹, fun v k => ∑ m, y.η v m * c v m k, fun v => esym fun i => (y.δ i.rev v.φ)⁻¹.1⟩, ⟨ok.deep, ok.ring, fun i => ⟨fun k a u => ?_, fun v k => ?_⟩⟩,
    ⟨fun _ => rfl, fun v i => ?_⟩, fun _ => rfl⟩
  · exact (ok.small i).δ k.rev a⁻¹ (by rw [map_inv]; exact u)
  · refine (FixedFieldPlaces.nil_iff (ok.ring _) _).1 ?_
    simp only [Datum.map, Function.comp, map_sum, map_mul]
    exact isNilpotent_sum fun m _ => (Commute.all _ _).isNilpotent_mul_right ((FixedFieldPlaces.nil_iff (ok.ring _) _).2 ((ok.small i).η v m))
  have := nb.τ v i.rev
  simp only [Datum.poly, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul, MonoidHom.inv_apply] at this ⊢
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, hc]
  simp only [← mul_assoc, ← Finset.sum_mul]
  linear_combination (y.δ i.rev v.τ).mul_inv - (y.δ i.rev v.τ)⁻¹.1 * this

theorem disc_dual (e : ∀ i, y'.δ i = (y.δ i.rev)⁻¹) (f : StageRingProduct R →+* C) (h : IsUnit (f y.disc)) : IsUnit (f y'.disc) := by
  simp only [Datum.disc, Sh.disc, map_prod, IsUnit.prod_iff, e, MonoidHom.inv_apply] at h ⊢
  have this (a b : (StageRingProduct R)ˣ) : a⁻¹.1 - b⁻¹.1 ∣ a.1 - b.1 := ⟨-a * b, by linear_combination b.1 * a.mul_inv - a.1 * b.mul_inv⟩
  exact fun v m i k => isUnit_of_dvd_unit (map_dvd f (this _ _)) (h v m (i.1.rev, i.2.rev) (by simpa using k))

variable [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [∀ j, Algebra W (R j)] (𝒪 : OrdTh E W) {U : OpenSubgroup T.LevelClassGroup}

variable (n S R) in
def mass (q : T.LevelClassGroup ⧸ U.toSubgroup) : D.Ops (n + 1) S R := D.katz (n + 1) S (D.kr 𝒪) T fun i a => if MC.Th.cls D U i.2 a = q then 1 else 0

theorem std {la : _ → A} {m} (nil : IsNilpotent (p : A)) [Algebra ℤ_[p] A] [Algebra W A] (h : ArtinAllFields.Cx.IsClassFn (D.lev T m) la) :
    D.X.IsStdZ (D.lev T m) (StageRingComparison.ker (n + 1) A (D.kr 𝒪 m)) la := ArtinAllFields.Cx.Side.isStdZ (D.isLev T _) nil (StageRingComparison.isKernel _ nil) h

theorem push_mass {R' : ℕ → Type} [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)] [∀ j, Algebra W (R' j)] (le : S ≤ T) (q : T.LevelClassGroup ⧸ U.toSubgroup) (i : StageIndex₂)
    (nil : IsNilpotent (p : R i.1)) (φ : R i.1 →+* R' i.1) (e : ∀ a, φ (algebraMap W _ a) = algebraMap W _ a) : (mass n D S R 𝒪 q i).push φ _ = mass n D S R' 𝒪 q i :=
  (Oper.zeta_push (std D 𝒪 nil (Pat.cls_comp (MC.Th.cls_fn D U i.2) fun a => if a = q then 1 else 0)) (D.lev_mono S le _) φ subset_rfl).trans
    (congrArg₂ (Oper.zeta _ _ _) (funext₂ fun _ _ => e _) (funext (by simp)))

variable [IsCNL A] [IsCNL C] {x : StageRingProduct R →+* A} (lm : Pat.IsLim StageUltrafilter₃ x)
include lm

theorem approx (q : T.LevelClassGroup ⧸ U.toSubgroup) : D.Approx x (PerfectComplexOperators.cell A q) fun i a => if MC.Th.cls D U i.2 a = q then 1 else 0 := by
  refine ⟨fun i => Pat.cls_comp (MC.Th.cls_fn D U i.2) fun a => if a = q then 1 else 0, fun a => ?_⟩
  have t := tendsto_nhds_limUnder (f := (ArtinSoluble.NatHyperfilter : Filter ℕ)) (g := fun j => D.limCl T fun m => a (j, m)) ⟨_, (ArtinSoluble.NatHyperfilter.map _).le_nhds_lim⟩
  generalize Filter.limUnder (ArtinSoluble.NatHyperfilter : Filter ℕ) (fun j => D.limCl T fun m => a (j, m)) = g at t ⊢
  rw [← PerfectComplexOperators.comp_cell q x]
  have : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, MC.Th.cls D U i.2 (a i) = g := Filter.eventually_curry_iff.2 ((t.eventually ((ArtinAllFields.Cx.GlobalReciprocity.smooth_mk U.isOpen').eventually_eq g)).mono fun j e =>
    (MC.Th.cls_lim D U fun m => a (j, m)).mono fun _ h => h.trans e)
  exact lm.congr (this.mono fun i e => by simp only [e, PerfectComplexOperators.cell]; split_ifs <;> rfl)

attribute [local irreducible] patchingFunctor in
theorem exists_line [∀ j, Module.Finite W (R j)] {δ : ArtinAllFields.Pt (OO W) (S.Tor (n + 1)) A} {f : A →+* C} (large : S.Large) (ok : y.Ok) (nb : y.Numbered) (un : y.Under x δ)
    (on : 𝒪.Th.IsPointOfSheet (δ.map f)) (tf : tors (OO W) _ ≤ RingHom.ker δ) (disc : IsUnit (f (x y.disc))) {P : Gal.GPt F n C} (ma : 𝒪.Th.Matches (δ.map f) P) (u : C →+* L)
    (hp : (p : L) ≠ 0) (int : S.IsInterior ((δ.map f).map u).chr) : ∃ (val : _) (θ : S.BoundedMeasures (δ.map f).centre), 𝒪.Th.IsKatz θ ∧ 𝒪.Th.Extends θ ∧
    HasLine D y ((u.comp f).comp x) (fun v => (P.mat (Gal.frob v)).map u) val ∧ ∀ T, S.DeepLE T → ∀ (U : OpenSubgroup T.LevelClassGroup) q,
      val (mass n D S R 𝒪 q) = u ((ArtinSoluble.Iwasawa.proj U (θ.val T ((δ.map f).germ T.LevelClassGroup))).coeff q) := by
  obtain ⟨r, e, v, θ, sp, K, ex, H, su, -, -, -, hk, kz⟩ := D.hasPart 𝒪 large ok nb lm un on.near.seed (fun a m => (congrArg f (tf m)).trans f.map_zero) disc
  replace kz := kz.1
  simp only [on.eq_bot, Ideal.mem_bot, sub_eq_zero] at sp hk kz
  have ae : FactorsThroughGerm ((u.comp f).comp x) := fun a e => (congrArg (u.comp f) (factorsThroughGerm_of_isLim lm a e)).trans (map_zero _)
  obtain ⟨c, k, ca, i⟩ := D.compare_ord ok ae (.inl rfl) nb
  obtain ⟨w⟩ := AutomorphicLocus.kos_vec (j := Sh.top (n + 1) D.K) (r := u ∘ r) fun i => (congrArg u (sp.le (Ideal.subset_span ⟨i, rfl⟩))).trans u.map_zero
  have part := H L u _ rfl hp.isUnit (fun I c => int I ⟨c.1, fun a m => Units.ext ((residue L).injective (.trans (by
    refine (congrArg ((residue L).comp (u.comp f)) (PerfectComplexOperators.under_chr un _)).trans ?_
    rw [map_prod, Units.coe_prod]; rfl) (congrArg Units.val (c.2 a m))))⟩) ⊥ (.inl rfl)
  have a := PerfectComplexOperators.act_apply D (x := (u.comp f).comp x) (y := y) (isSupp_bot D)
  obtain ⟨c, hc⟩ := vec_of_part w (a := fun U => D.patchedOperatorEnd ((u.comp f).comp x) ⊥ U y) ((a _).symm.trans (MonoidHom.map_one _))
    (fun _ _ => by rw [← a, ← a, ← a]; exact (PerfectComplexOperators.act D y _ (isSupp_bot D)).map_mul _ _) (PerfectComplexOperators.Part.eqv part (.of_isHomotopyEquivalence (i.isHomotopyEquivalence_of_isog_of_isUnit ((disc.map u).pow k)) ca) (.refl _)) su
  refine ⟨fun U => c.val (D.patchedOperatorEnd _ ⊥ U y), θ, K, ex, ⟨fun w nw k => ?_, c, fun _ => rfl⟩, fun T le U q => ?_⟩
  · have m := ma w.place (mt S.mem_primes.2 nw) _ (Gal.isFrob_frob w)
    rw [show F.prime w.place = w by simp] at m
    have : ((P.mat (Gal.frob w)).map u).charpolyRev.coeff k = u (v (D.hecke _ S R w k)) := by rw [hk w nw, m, rev_map]
    rw [this]
    refine (hc _ _ ⟨rfl, .inr (.inl ⟨w, nw, k, rfl⟩)⟩).2 ?_
    rintro _ ⟨l, la, -, ap, rfl⟩
    exact htpy_oop_of_sub_null D ae fun i => Oper.hecke_zeta (std D 𝒪 (ok.ring _).nil (ap.cls i)) _ _
  · refine (hc _ _ ⟨rfl, .inr (.inr ⟨T, _, _, le, PerfectComplexOperators.letter_cell q, approx D lm q, rfl⟩)⟩).1.trans (congrArg u ?_)
    rw [kz T _ _ le (by rw [PerfectComplexOperators.comp_cell]; exact PerfectComplexOperators.letter_cell q) (approx D lm q), PerfectComplexOperators.comp_cell, PerfectComplexOperators.integ_cell]

end ArtinAllFields.EF.BlockStep₂.SheetValues
