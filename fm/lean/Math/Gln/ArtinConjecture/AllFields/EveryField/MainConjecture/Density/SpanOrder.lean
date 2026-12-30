import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.SpanAlgebra
import Gln.ForMathlib.Compatibility.ReindexedBasis
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Lemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
noncomputable section
open scoped Matrix Classical
namespace ArtinAllFields.EF.MC.ParallelDensity.CommutatorSpan₂
open ArtinSoluble ArtinSoluble.CA IsLocalRing Submodule
open Gal (Mat triangularAlgebraMul toMat tri Ot orderMul_apply cst_zero)
variable {p n : ℕ} [hp : Fact p.Prime] {K B X : Type} [Field K] [CommRing B]

abbrev Ent (n : ℕ) : Type := Fin (n + 1) × Fin (n + 1)
def powerMinor (y : Ent n → Mat n B) : B := (Matrix.of fun b a : Ent n => y a b.1 b.2).det

theorem map_mnr_eq_mnr_map {C : Type} [CommRing C] (φ : B →+* C) (y : Ent n → Mat n B) : φ (powerMinor y) = powerMinor fun a => (y a).map φ := φ.map_det _

theorem minor_smul_mem {y : Ent n → Mat n B} {U : Submodule B (Mat n B)} (h : ∀ a, y a ∈ U) (z) : powerMinor y • z ∈ U := by
  convert sum_mem fun a (_ : a ∈ Finset.univ) => U.smul_mem ((Matrix.of fun b a : Ent n => y a b.1 b.2).cramer (fun b => z b.1 b.2) a) (h a)
  ext i k
  simpa [Matrix.sum_apply, Matrix.mulVec, dotProduct, mul_comm, powerMinor, -Matrix.mulVec_cramer] using
    (congrFun ((Matrix.of fun b a : Ent n => y a b.1 b.2).mulVec_cramer fun b => z b.1 b.2) (i, k)).symm

theorem exists_minor_ne_zero_of_span {f : X → Mat n K} (h : ∀ y, y ∈ span K (.range f)) : ∃ w : Ent n → X, powerMinor (fun a => f (w a)) ≠ 0 := by
  have h : ⊤ ≤ span K (.range f) := fun y _ => h y
  let s := Matrix.stdBasis K (Fin (n + 1)) (Fin (n + 1))
  let b := Module.Basis.ofSpan h
  choose w e using fun a => Module.Basis.ofSpan_subset h ⟨(b.indexEquiv s).symm a, rfl⟩
  refine ⟨w, ?_⟩
  convert (s.isUnit_det (b.reindex (b.indexEquiv s))).ne_zero
  rw [s.det_apply, powerMinor]; congr 1; ext
  simp [e, Module.Basis.toMatrix_apply, s, b, Matrix.stdBasis]

theorem isUnit_zero {y : Mat n K} : IsUnit (Ot.of 0 y) ↔ ∀ i, y i i ≠ 0 := by
  rw [Gal.Ot.isUnit_iff, Matrix.det_of_upperTriangular]
  · simp [Finset.prod_eq_zero_iff, Gal.toMat_apply]
  · intro i k (l : k.1 < i.1)
    rw [Gal.toMat_apply, Gal.wt, Finset.prod_eq_zero (i := (⟨k, by omega⟩ : Fin n)), zero_mul] <;> simp [l]

theorem exists_eigen {y : Mat n K} (inj : Function.Injective fun i => y i i) (j) :
    ∃ v : Fin (n + 1) → K, v j ≠ 0 ∧ ∀ i, ∑ m, Gal.cst 0 i m j * y i m * v m = y j j * v i := by
  obtain ⟨v, ne, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 <| Matrix.det_eq_zero_of_row_eq_zero (A := (Matrix.of fun i m => Gal.cst 0 i m j * y i m) - y j j • (1 : Mat n K)) j fun m => by
    simp only [Matrix.sub_apply, Matrix.of_apply, cst_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, or_self, ← le_antisymm_iff]; grind
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at e
  replace e (i) : ∑ m, Gal.cst 0 i m j * y i m * v m = y j j * v i := congrFun e i
  refine ⟨v, fun z => ne (funext fun i => ?_), e⟩
  induction d : i.1 - j + (j.1 - i) using Nat.strong_induction_on generalizing i with | _ r ih
  have := e i
  rw [Fintype.sum_eq_single i, Gal.cst_left, one_mul, mul_eq_mul_right_iff] at this
  · exact this.elim (fun k => inj k ▸ z) id
  · intro m k
    rw [cst_zero]; split_ifs
    · exact mul_eq_zero_of_right _ (ih _ (by omega) m rfl)
    · simp

theorem mem_of_conj {A : Subalgebra K (Ot (0 : Fin n → K))} {y : Mat n K} (inj : Function.Injective fun i => y i i) (h : (Ot (0 : Fin n → K))ˣ) (m : Ot.of 0 y ∈ A)
    (m' : h.1 * Ot.of 0 y * h⁻¹.1 ∈ A) : h.1 ∈ A := by
  have dl (f) (x : Mat n K) (i k) : triangularAlgebraMul 0 (.diagonal f) x i k = f i * x i k := by simp [orderMul_apply, Matrix.diagonal_apply]
  have dr (f) (x : Mat n K) (i k) : triangularAlgebraMul 0 x (.diagonal f) i k = x i k * f k := by simp [orderMul_apply, Matrix.diagonal_apply]
  obtain ⟨δ, hδ⟩ : ∃ δ : (Fin (n + 1) → K) →ₐ[K] Ot (0 : Fin n → K), ∀ f, δ f = Ot.of 0 (.diagonal f) :=
    ⟨.ofLinearMap ((Ot.of 0).toLinearMap ∘ₗ Matrix.diagonalLinearMap _ K K) rfl fun f g =>
      show Matrix.diagonal (f * g) = triangularAlgebraMul 0 (.diagonal f) (.diagonal g) by ext; simp [dl, Matrix.diagonal_apply], fun _ => rfl⟩
  choose v ne e using exists_eigen inj
  obtain ⟨U, hU⟩ := (isUnit_zero (y := .of fun i j => v j i)).2 ne
  have e : Ot.of 0 y = U.1 * δ (fun i => y i i) * U⁻¹.1 := by
    rw [Units.eq_mul_inv_iff_mul_eq, hδ, hU, ← Ot.of_algebraMul, ← Ot.of_algebraMul]
    exact congrArg _ (Matrix.ext fun i j => by rw [dr, mul_comm]; exact e j i)
  have all (V : (Ot (0 : Fin n → K))ˣ) (m : V.1 * δ (fun i => y i i) * V⁻¹.1 ∈ A) (f) : V.1 * δ f * V⁻¹.1 ∈ A := by
    have : f = Polynomial.aeval (fun i => y i i) (Lagrange.interpolate .univ (fun i => y i i) f) := funext fun i => by
      rw [Polynomial.aeval_fn_apply]; exact (Lagrange.eval_interpolate_at_node f inj.injOn (Finset.mem_univ i)).symm
    rw [this]
    exact Algebra.adjoin_singleton_le (S := A.comap ((MulSemiringAction.toAlgHom K _ (ConjAct.toConjAct V)).comp δ)) m (Polynomial.aeval_mem_adjoin_singleton K _)
  have one (j) : (h * U).1 * δ (Pi.single j 1) * U⁻¹.1 ∈ A := by
    obtain ⟨x, hx⟩ := (Ot.of 0).surjective ((h * U)⁻¹ * U).1
    have c : x j j • δ (Pi.single j 1) = δ (Pi.single j 1) * ((h * U)⁻¹ * U).1 * δ (Pi.single j 1) := by
      rw [← hx, hδ, ← Ot.of_algebraMul, ← Ot.of_algebraMul, ← map_smul]
      refine congrArg _ (Matrix.ext fun i k => ?_)
      simp only [dr, dl, Matrix.smul_apply, Matrix.diagonal_apply, Pi.single_apply, smul_eq_mul]; split_ifs <;> simp_all only [mul_one, one_mul, mul_zero, zero_mul, not_true]
    refine (A.toSubmodule.smul_mem_iff (isUnit_zero.1 ⟨_, hx.symm⟩ j)).1 ?_
    rw [← smul_mul_assoc, ← mul_smul_comm, c]
    simpa [mul_assoc] using mul_mem (all (h * U) (by simpa [e, mul_assoc] using m') (Pi.single j 1)) (all U (e ▸ m) (Pi.single j 1))
  have := sum_mem fun j (_ : j ∈ Finset.univ) => one j
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, Finset.univ_sum_single fun _ => (1 : K), ← Pi.one_def, map_one] at this
  simpa using this

variable {D : Setting p} [IsCNL B] {T : Set (Place p)} {Z : Rep p n B} (h : IsRep D.E D.K.G T Z)
include h

theorem isResiduallyTrivialRep_point : IsResiduallyTrivialRep D.K.G T Z.t Z.x := ⟨h.x_mem, h.mul, h.cont, h.unr⟩

def hom (φ : B →+* K) {t} (e : φ ∘ Z.t = t) : D.K.G →* Ot t :=
  ⟨⟨fun g => Ot.of t ((Z.x g).map φ), by simp [DensityLemmas.apply_one_of_isResiduallyTrivialRep (isResiduallyTrivialRep_point h)]⟩, fun a b => by simp [h.mul _ a.2 _ b.2, Gal.map_orderMul, e]⟩

variable (D n) in
def pows : Submonoid D.K.G := .closure (.range (· ^ (Fintype.card (Fin (n + 1))).factorial))

theorem exists_pows (φ : B →+* K) (t : φ ∘ Z.t = 0) (sp : ∀ y, y ∈ span K (.range fun g : D.K.G => (Z.x g).map φ)) (g : D.K.G)
    (inj : ∀ m : ℕ, m ≠ 0 → Function.Injective fun i => φ (Z.x g i i) ^ m) : ∃ w : Ent n → pows n D, powerMinor (fun a => Z.x (w a).1) ≠ 0 := by
  let ρ := hom h φ t
  have dg (m : ℕ) (i) : (Z.x (g ^ m).1).map φ i i = φ (Z.x g i i) ^ m := by
    induction m with
    | zero => simp [DensityLemmas.apply_one_of_isResiduallyTrivialRep (isResiduallyTrivialRep_point h)]
    | succ m ih => rw [pow_succ, pow_succ, ← ih, Subgroup.coe_mul, h.mul _ (g ^ m).2 _ g.2, Gal.map_orderMul, t]; simp [orderMul_apply, cst_zero, ← le_antisymm_iff]
  have pw (a : D.K.G) : ρ (a ^ (Fintype.card (Fin (n + 1))).factorial) ∈ Algebra.adjoin K ((pows n D).map ρ : Set _) :=
    Algebra.subset_adjoin ⟨_, Submonoid.subset_closure ⟨a, rfl⟩, rfl⟩
  refine (exists_minor_ne_zero_of_span (f := fun a : pows n D => (Z.x a.1).map φ) fun y => span_le.2 ?_ (sp y)).imp fun w ne z => ne (by rw [← map_mnr_eq_mnr_map, z, map_zero])
  rintro _ ⟨a, rfl⟩
  have := mem_of_conj (y := (Z.x (g ^ (Fintype.card (Fin (n + 1))).factorial).1).map φ) (by simpa only [dg] using inj _ (Nat.factorial_ne_zero _)) (ρ.toHomUnits a) (pw g)
    (by have := pw (a * g * a⁻¹); rwa [conj_pow, map_mul, map_mul] at this)
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq, Submonoid.coe_map, Set.image_eq_range] at this
  exact this

variable [Algebra ℤ_[p] B]

theorem exists_regular {e} (al : IsAlg D.E D.K.G e Z) (φ : B →+* K) (L : Subgroup D.K.G) [L.FiniteIndex] : ∃ g ∈ L, ∃ s : ℤ, s ≠ 0 ∧ ∀ i : Fin (n + 1),
    (Ot.mat _ (hom h φ rfl g)).charpoly.IsRoot ((1 + p) ^ (s * (2 * i.1 - n))) := by
  obtain ⟨w, hw⟩ : ∃ w, w ∈ pPlaces p := ⟨_, D.B.place_mem 1⟩
  obtain ⟨a, ha⟩ : IsUnit (1 + p : ℤ_[p]) := by simpa using isUnit_one_sub_self_of_mem_nonunits (-p : ℤ_[p]) (by simpa using PadicInt.p_nonunit)
  obtain ⟨g₀, mi, ea⟩ := exists_mem_I_eps_eq hw a
  obtain ⟨m, pos, -, g, mL, (eg : g.1 = _)⟩ := (L.map D.K.G.subtype).exists_pow_mem_of_index_ne_zero
    (by rw [Subgroup.index_map_subtype]; exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero) g₀
  have gi : g.1 ∈ w.I := eg ▸ pow_mem mi m
  refine ⟨g ^ p ^ e, pow_mem mL _, -(m * p ^ e * if w ∈ D.E.P then 1 else -1), by split_ifs <;> simp [pos.ne', hp.1.ne_zero], fun i => ?_⟩
  obtain ⟨b, tr, eb, d⟩ := h.flag w hw g g.2
  obtain ⟨J, hJ⟩ : IsUnit (toMat Z.t (Z.j w)) := (Matrix.isUnit_iff_isUnit_det _).2 <| .of_map (residue B) _ <| by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Gal.map_toMat, DensityLemmas.near_iff.1 (h.j_mem w hw)]; simp
  replace eb := congrArg (toMat Z.t) eb
  rw [show g.1 • w = w from w.I_le_D gi, Gal.toMat_orderMul, Gal.toMat_orderMul, ← hJ, ← Units.eq_mul_inv_iff_mul_eq] at eb
  have r : (toMat Z.t (Z.x g)).charpoly.IsRoot (Z.δ w g i) := by
    rw [eb, Matrix.charpoly_mul_comm, Units.inv_mul_cancel_left, Gal.charpoly_tri (hy := tr), Polynomial.IsRoot, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [d (w.I_le_D gi)])
  replace r := r.map (f := φ)
  rw [← Matrix.charpoly_map, Gal.map_toMat, ← Matrix.mem_spectrum_iff_isRoot_charpoly] at r
  have k := congrArg φ ((al w g ⟨gi, g.2⟩).2 hw i)
  have z (s : ℤ) : φ (algebraMap ℤ_[p] B (a ^ s).1) = (1 + p) ^ s := by
    have := congrArg Units.val (map_zpow (Units.map (φ.comp (algebraMap ℤ_[p] B)).toMonoidHom) a s)
    rw [Units.val_zpow_eq_zpow_val] at this
    exact this.trans (by simp [ha])
  rw [show ArtinSoluble.eps p g.1 = a ^ (m : ℤ) by rw [eg, map_pow, ea, zpow_natCast], ← zpow_mul, map_pow, map_mul, z, map_one, mul_pow] at k
  replace r := spectrum.pow_mem_pow _ (p ^ e) r
  rw [eq_inv_of_mul_eq_one_left k, ← zpow_natCast (_ : K), ← zpow_mul, ← zpow_neg] at r
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, map_pow, map_pow]
  exact Set.mem_of_eq_of_mem (by congr 1; split_ifs <;> push_cast <;> ring) r

variable [IsDomain B] [IsDiscreteValuationRing B] [CharZero B] (t0 : ∀ j, Z.t j ≠ 0) (mp : (p : B) ∈ maximalIdeal B)
include t0 mp

theorem spans {e} (al : IsAlg D.E D.K.G e Z) {w : Ent n → pows n D} (ne : powerMinor (fun a => Z.x (w a).1) ≠ 0) (M : LimitField p) :
    ∃ c : ℕ, ∀ y : Mat n B, (p : B) ^ c • y ∈ span B (Z.x '' (D.K.G ⊓ M.toSubgroup ⊓ epsKer p : Subgroup _)) := by
  obtain ⟨K, _, _, φ, inj⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (φ : B →+* K), Function.Injective φ :=
    ⟨FractionRing B, inferInstance, inferInstance, _, IsFractionRing.injective B _⟩
  let ρ := (Ot.mat _).toMonoidHom.comp (hom h φ rfl)
  let L := (M.toSubgroup.subgroupOf D.K.G).normalCore
  let N := L ⊓ (epsKer p).subgroupOf D.K.G
  obtain ⟨g, mL, s, s0, root⟩ := exists_regular h al φ L
  have ti : Function.Injective (Gal.toMatLin (φ ∘ Z.t)) := fun x y e => Matrix.ext fun i k =>
    mul_left_cancel₀ (a := Gal.wt (φ ∘ Z.t) i k) (Finset.prod_ne_zero_iff.2 fun j _ => by split_ifs <;> simp [map_eq_zero_iff φ inj, t0]) congr($e i k)
  have q0 : (1 + p : K) ≠ 0 := by norm_cast; omega
  have qi {a b : ℤ} (e : (1 + p : K) ^ (s * a) = (1 + p) ^ (s * b)) : a = b := mul_left_cancel₀ s0 <|
    zpow_right_injective₀ (a := (1 + p : ℚ)) (by positivity) (by simp [hp.1.ne_zero]) (Rat.cast_injective (α := K) (by simpa using e))
  have top := of_roots (ρ := ρ) (by
      refine top_unique fun y _ => ?_
      obtain ⟨y, rfl⟩ := LinearMap.surjective_of_injective ti y
      rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← MonoidHom.map_mclosure, ← mem_comap, ← smul_mem_iff _ ((map_ne_zero_iff φ inj).2 ne), map_mnr_eq_mnr_map]
      exact minor_smul_mem (fun a => mem_comap.2 (by exact subset_span ⟨_, (w a).2, rfl⟩)) y)
    L N (fun g a k b => ⟨mul_mem (mul_mem (mul_mem a b) (L.inv_mem a)) (L.inv_mem b), show ArtinSoluble.eps p _ = 1 by simp⟩) mL (a := Fin.last n) (b := 0)
    (fun i k e => by have := qi e; omega) (fun _ => zpow_ne_zero _ q0)
    (fun i k e => by simp only [← zpow_sub₀ q0, ← mul_sub] at e; have := qi e; simp only [Fin.ext_iff, Fin.val_last, Fin.val_zero] at this ⊢; omega) root
  obtain ⟨v, ne⟩ := exists_minor_ne_zero_of_span (f := fun a : N => (Z.x a.1).map φ) fun y => (apply_mem_span_image_iff_mem_span ti).1 <|
    span_mono (by rintro _ ⟨g, m, rfl⟩; exact ⟨_, ⟨⟨g, m⟩, rfl⟩, rfl⟩) (top.ge trivial)
  rw [← map_mnr_eq_mnr_map, map_ne_zero_iff φ inj] at ne
  obtain ⟨π, irr⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨c, as⟩ := IsDiscreteValuationRing.associated_pow_irreducible ne irr
  obtain ⟨r, e⟩ := as.dvd.trans (pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.1 (irr.maximalIdeal_eq.le mp)) c)
  exact ⟨c, fun y => by rw [e, mul_smul]; exact minor_smul_mem (fun a => by exact subset_span ⟨_, ⟨⟨(v a).1.2, (M.toSubgroup.subgroupOf D.K.G).normalCore_le (v a).2.1⟩, (v a).2.2⟩, rfl⟩) _⟩

theorem stout {w : Ent n → pows n D} (ne : powerMinor (fun a => Z.x (w a).1) ≠ 0) : Stout D Z := by
  obtain ⟨e, nm⟩ := not_forall.1 (mt DensityLemmas.eq_of_cong ne)
  let q := Ideal.Quotient.mk (maximalIdeal B ^ e)
  have fin {g} (m : g ∈ pows n D) : ∀ᶠ s : Finset D.K.G in .atTop, g ∈ Submonoid.closure ((· ^ (Fintype.card (Fin (n + 1))).factorial) '' (s : Set D.K.G)) := by
    induction m using Submonoid.closure_induction with
    | mem _ m => exact m.elim fun g e => (Filter.eventually_ge_atTop {g}).mono fun s l => Submonoid.subset_closure ⟨g, l (by simp), e⟩
    | one => exact .of_forall fun _ => one_mem _
    | mul _ _ _ _ a b => exact (a.and b).mono fun _ k => mul_mem k.1 k.2
  obtain ⟨s, hs⟩ := (Filter.eventually_all.2 fun a => fin (w a).2).exists
  refine ⟨s, e, fun Z' T a h' t al ap => ?_⟩
  let U : Submonoid (D.K.G × D.K.G) := ⟨⟨{g | (Z'.x g.2).map q = (Z.x g.1).map q}, fun {a b} (x : _ = _) (y : _ = _) => by
    simp [h.mul _ a.1.2 _ b.1.2, h'.mul _ a.2.2 _ b.2.2, Gal.map_orderMul, x, y, t]⟩, by simp [DensityLemmas.apply_one_of_isResiduallyTrivialRep (isResiduallyTrivialRep_point h), DensityLemmas.apply_one_of_isResiduallyTrivialRep (isResiduallyTrivialRep_point h')]⟩
  have ex (a) : (w a).1 ∈ (U ⊓ (pows n D).comap (.snd _ _ : D.K.G × D.K.G →* _)).map (MonoidHom.fst _ _) := Submonoid.closure_le.2 (by
    rintro _ ⟨g, m, rfl⟩
    obtain ⟨k, m, c⟩ := ap g m
    exact ⟨(g, ⟨k, m⟩) ^ (Fintype.card (Fin (n + 1))).factorial, ⟨U.pow_mem (x := (g, ⟨k, m⟩)) (DensityLemmas.cong_iff.1 c) _, Submonoid.subset_closure ⟨⟨k, m⟩, rfl⟩⟩, rfl⟩) (hs a)
  choose v m ev using ex
  refine spans h' (t ▸ t0) mp al (w := fun a => ⟨(v a).2, (m a).2⟩) fun z => nm (Ideal.Quotient.eq.1 ?_)
  rw [← z, map_mnr_eq_mnr_map, map_mnr_eq_mnr_map]
  exact congrArg _ (funext fun a => ev a ▸ (m a).1.symm)

end ArtinAllFields.EF.MC.ParallelDensity.CommutatorSpan₂
