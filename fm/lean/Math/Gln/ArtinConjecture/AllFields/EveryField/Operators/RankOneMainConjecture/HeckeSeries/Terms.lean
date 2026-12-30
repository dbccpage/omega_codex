import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.GaussianSeries.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.TameWildComponents
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.KuhnCube
noncomputable section
open scoped Classical
open Matrix Filter Topology Function
namespace ArtinAllFields.EF.Op.EulerCycleRatio.GaussianSeries₂.RankOneHeckeSeries
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Weight IsCc ext0 algHom)
open ArtinSoluble.L.Op (Quad Idx AllEmbeddings Good subs tup)
open Kron (IsTest kuhn)
attribute [-simp] coe_units_inv
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} (𝔰 : Stage Q K F)
  {S : Set (Pl K)} {Y : Set (Mat K 1 1)} {h h' : Mat K 1 1 → ℂ_[p]}
  {𝒱 : Weight 1} {w : AllEmbeddings 𝒦 → ℤ}

variable (h) in
def cut (l : K) (y : Mat K 1 1) : ℂ_[p] := if ∀ v ∈ wild p K, ArtinSoluble.Z.K.Ad.val v (y 0 0) = 1 then
  h (Matrix.scalar _ (idem (wild p K) * algebraMap _ _ l + idem (wild p K)ᶜ * y 0 0)) else 0

variable (h) in
def tm (l : K) : ℂ_[p] := integ (fun Y => (𝔰.fourier (N := 1) Y (Matrix.scalar _ l) : ℂ_[p])) (cut h l)

def sph (v : P) : Set (GL (Fin 1) (𝒦 v)) := {g | Valued.v ((𝔰.X.iso v).symm (g.1 0 0)) = 1}

theorem ext₁ {A : Type} {a b : Matrix (Fin 1) (Fin 1) A} (e : a 0 0 = b 0 0) : a = b := Matrix.ext (by simpa)

theorem unit_of {v} {M : Matrix (Fin 1) (Fin 1) (𝒦 v)} (e : Valued.v ((𝔰.X.iso v).symm (M 0 0)) = 1) : IsUnit M := by
  rw [isUnit_iff_isUnit_det, det_fin_one, isUnit_iff_ne_zero]; intro z; simp [z] at e

theorem test_sph (v) : IsTest .univ (sph 𝔰 v) := by
  obtain ⟨e, he⟩ := isHomeomorph_iff_exists_homeomorph.1 (𝔰.X.homeo v)
  have sy (x) : (𝔰.X.iso v).symm x = e.symm x := e.injective (by rw [e.apply_symm_apply, he]; simp)
  let f : Matrix (Fin 1) (Fin 1) (𝒦 v) ≃ₜ _ := ((Homeomorph.funUnique (Fin 1) _).trans (Homeomorph.funUnique (Fin 1) _)).trans e.symm
  have o : IsClopen {x : (𝔰.X.pl v).adicCompletion K | Valued.v x = 1} := by simpa using Valued.isClopen_sphere ((𝔰.X.pl v).adicCompletion K) one_ne_zero
  have c := (isCompact_iff_compactSpace.2 (inferInstance : CompactSpace ((𝔰.X.pl v).adicCompletionIntegers K))).of_isClosed_subset o.1 fun _ e => le_of_eq e
  rw [show sph 𝔰 v = Units.val ⁻¹' (f ⁻¹' {x | Valued.v x = 1}) by simp only [sph, sy]; rfl]
  have em : IsEmbedding (Units.val : GL (Fin 1) (𝒦 v) → _) := Units.isEmbedding_val_mk' (f := Inv.inv)
    (fun M u => (continuousAt_matrix_inv M (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ ((isUnit_iff_isUnit_det M).1 u).ne_zero)).continuousWithinAt) fun u => (coe_units_inv u).symm
  exact ⟨em.isInducing.isCompact_preimage' (f.isCompact_preimage.2 c) fun M m => unit_of 𝔰 (by rw [sy]; exact m), (o.2.preimage f.continuous).preimage Units.continuous_val, Set.subset_univ _⟩

theorem mem_box {y} : y ∈ 𝔰.box Y (sph 𝔰) ↔ (∀ v ∈ wild p K, ArtinSoluble.Z.K.Ad.val v (y 0 0) = 1) ∧ KernelInterpolation.sl p y ∈ Y := by
  have e (v) : ArtinSoluble.Z.K.Ad.val (𝔰.X.pl v) (y 0 0) = Valued.v ((𝔰.X.iso v).symm (y.map (𝔰.X.π v) 0 0)) := by rw [map_apply, KernelInterpolation.π_ev, RingEquiv.symm_apply_apply]; rfl
  simp only [KernelInterpolation.wild_iff 𝔰, forall_exists_index, forall_apply_eq_imp_iff, e]
  exact and_comm.trans (and_congr_left' (forall_congr' fun v => ⟨fun ⟨g, m, e⟩ => by rw [e]; exact m, fun m => ⟨(unit_of 𝔰 m).unit, m, rfl⟩⟩))

theorem cut_fn (W : WildTestFunctions 𝒦 𝒱) (l) : cut (fn 𝔰 w Y W) l = fun y => if y ∈ 𝔰.box Y (sph 𝔰) then ∏ v, ext0 (fun g => mc 𝒱 w v (W.Φ v g) g) ((Matrix.scalar _ l).map (Tm.lo 𝔰.X v)) else 0 := by
  funext y
  rw [cut, fn_apply, ← ite_and]
  refine if_congr (.trans (and_congr_right' (iff_of_eq (congrArg (· ∈ Y) (ext₁ (ArtinSoluble.Z.K.Ad.ev_ext fun u => ?_))))) (mem_box 𝔰).symm) (Fintype.prod_congr _ _ fun v => congrArg _ (ext₁ ?_)) rfl
  · by_cases m : u ∈ wild p K <;> simp [sl, KernelInterpolation.sl, ArtinSoluble.Z.K.Ad.ev_idem, m]
  simp [LocallyAlgebraicSpan.π_idem, LocallyAlgebraicSpan.place_mem_wild, Tm.lo]

theorem isDist (l : SquareMatrix₁₃ 1 K) : Kron.IsDist (dom p 𝔰.j K 1) fun Y => (𝔰.fourier Y l : ℂ_[p]) := fun _ _ a b c => congrArg Subtype.val (congrFun (𝔰.isDist_fourier 1 _ _ a b c) l)

theorem empty (l : SquareMatrix₁₃ 1 K) : (𝔰.fourier ∅ l : ℂ_[p]) = 0 := congrArg Subtype.val (fourier_null 𝔰 fun _ => id)

theorem tm_fn_eq_fourier_mul_prod (W : WildTestFunctions 𝒦 𝒱) (l) : tm 𝔰 (fn 𝔰 w Y W) l = 𝔰.fourier Y (Matrix.scalar _ l) * ∏ v, ext0 (fun g => mc 𝒱 w v (W.Φ v g) g) ((Matrix.scalar _ l).map (Tm.lo 𝔰.X v)) := by
  rw [tm, cut_fn, Lc.integ_ite (by exact empty 𝔰 _), smul_eq_mul, fourier_congr 𝔰 (Y' := Y) fun ξ => ?_]
  have one (u) (m : u ∈ wild p K) : ev u (𝔰.pt (Matrix.scalar _ l) ξ 0 0) = 1 := by
    have n : u ∉ wild 𝔰.j K := Ideal.IsPrime.notMem_of_isCoprime_of_mem ((Fact.out : p.Prime).coprime_iff_not_dvd.2 𝔰.coprime).cast m
    simp [Stage.pt, ArtinSoluble.Z.K.Ad.ev_idem, MayerVietoris₅.wild_mul, m, n]
  generalize 𝔰.pt _ ξ = y at one
  rw [mem_box, show KernelInterpolation.sl p y = y from ext₁ (ArtinSoluble.Z.K.Ad.ev_ext fun u => by by_cases m : u ∈ wild p K <;> simp [KernelInterpolation.sl, ArtinSoluble.Z.K.Ad.ev_idem, m, one])]
  exact and_iff_right fun u m => (congrArg Valued.v (one u m)).trans (_root_.map_one _)

theorem cut_add (l) : cut (h + h') l = fun y => cut h l y + cut h' l y := funext fun _ => ite_add_zero
theorem cut_smul (c : ℂ_[p]) (l) : cut (c • h) l = fun y => c • cut h l y := funext fun _ => by rw [cut, cut, smul_ite_zero]; rfl
theorem cut_zero (l : K) : cut (p := p) 0 l = fun _ => 0 := funext fun _ => ite_self _
theorem heckeTerm_zero (l) : tm 𝔰 0 l = 0 := by rw [tm, cut_zero]; exact Lc.integ_zero (empty 𝔰 _)

def gm : Kˣ →* GeneralLinearOver K 1 × GeneralLinearOver K 1 := (MonoidHom.inr _ _).comp (GeneralLinearGroup.scalar _)

theorem gm_mul (g : Kˣ) (l : K) : (gm g).2.1 * Matrix.scalar _ l * (gm g).1⁻¹.1 = Matrix.scalar _ (g * l) := (mul_one _).trans (RingHom.map_mul ..).symm

theorem prism_eq {V V' : Type} (f g : V' → V) (s a) (c : List V → ℂ_[p]) (R : List V' → ℂ_[p]) (e : ∀ r a (t : List V'), c (r.map f ++ g a :: t.map g) = if t = [] then R r else 0) :
    ArtinSoluble.Z.K.prism f g c (a :: s) = (-1) ^ s.length * R (a :: s) := by
  induction s generalizing a c R with
  | nil => simpa [ArtinSoluble.Z.K.prism] using e [a] a []
  | cons b s ih =>
    rw [ArtinSoluble.Z.K.prism, ih b _ (fun r => R (a :: r)) fun r => e (a :: r)]
    simpa [pow_succ] using e [a] a (b :: s)

def wt (n : ℕ) (σ : AllEmbeddings 𝒦) : ℤ := if ArtinSoluble.L.side σ.2 = 𝔰.s then n else 0

theorem isLop {n} (big : 20 ≤ n) : IsCriticalRigidDominant .one (wt 𝔰 n) 𝔰.s :=
  have z (i) : Weight.one.wt i = 0 := rfl
  ⟨fun σ i => by rw [z, wt]; grind, fun σ σ' i j e => by rw [z, z, wt, wt, if_pos e]; grind⟩

theorem one_ρ {R : Type} [CommRing R] (A : SquareMatrix₁₃ 1 R) (a b) : Weight.one.ρ A a b = 1 := (_root_.map_one (ArtinSoluble.L.Loc.evalMat A) :)
theorem one_shift : Weight.one.shift = 0 := rfl

theorem mc_one (v a b c g) : mc .one w v (single a b c) g = c * (algHom (w ⟨v, ·⟩) g.det).1⁻¹ := by
  rw [mc, trace_single_mul]; simp [Weight.twist, Weight.tens, Weight.rep, one_ρ, one_shift]

open ArtinSoluble.L.Op.ThetaComparison (tp oo EmbeddingMatrix₄)

def sg (i : Idx F 1) : K →+* ℂ := 𝔰.X.emb (oo F 1 𝔰.s i).1

theorem prod_eq_prod_dite_mem_type (f : tp 𝒦 𝔰.s × Fin 1 × Fin 1 → ℂ) : ∏ i, f (oo F 1 𝔰.s i) = ∏ σ, if m : σ ∈ tp 𝒦 𝔰.s then f (⟨σ, m⟩, 0, 0) else 1 := by
  rw [Equiv.prod_comp]; simp [Fintype.prod_prod_type, Finset.prod_attach_eq_prod_dite]

theorem tm_mul_sg_pow_eq_fourier_mul_prod (n) (E : Ent 𝒦 .one) (l) : tm 𝔰 (fn 𝔰 (wt 𝔰 n) Y (E.wl Q.ι)) l * Q.ι ((∏ i, sg 𝔰 i l) ^ n) =
    𝔰.fourier Y (Matrix.scalar _ l) * Q.ι (∏ v, ext0 (E.Φ v) ((Matrix.scalar _ l).map (Tm.lo 𝔰.X v))) := by
  rw [tm_fn_eq_fourier_mul_prod, mul_assoc]; refine congrArg _ ?_
  obtain rfl | ⟨l, rfl⟩ := GroupWithZero.eq_zero_or_unit l
  · have := (Tm.nonempty_idx F 1 𝔰.X).map Sigma.fst
    simp [extendByZero_of_not_isUnit₅]
  have e (v) : (Matrix.scalar (Fin 1) l.1).map (Tm.lo 𝔰.X v) = (lg 𝔰 v (gm l).2).1 := rfl
  have al : Q.ι ((∏ i, sg 𝔰 i l) ^ n) = ∏ v, (algHom (wt 𝔰 n ⟨v, ·⟩) (lg 𝔰 v (gm l).2).det).1 := by
    rw [← Finset.prod_pow, show ∏ i, sg 𝔰 i l ^ n = _ from prod_eq_prod_dite_mem_type 𝔰 fun x => 𝔰.X.emb x.1 l ^ n, map_prod, Fintype.prod_sigma]
    refine Fintype.prod_congr _ _ fun v => ?_
    have d : (lg 𝔰 v (gm l).2).det.1 = Tm.lo 𝔰.X v l := det_fin_one _
    generalize (lg 𝔰 v (gm l).2).det = x at d
    let f : ((𝒦 v)ˣ →ₜ* ℂ_[p]ˣ) →* ℂ_[p] := ⟨⟨fun χ => χ x, rfl⟩, fun _ _ => rfl⟩
    change _ = f (algHom _)
    rw [algHom, map_prod]
    refine Fintype.prod_congr _ _ fun σ => ?_
    rw [map_zpow, show f _ = Q.ι (𝔰.X.emb ⟨v, σ⟩ l) from ?_]
    · by_cases s : ArtinSoluble.L.side σ = 𝔰.s <;> simp [wt, tp, s]
    exact congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) ((congrArg σ d).trans (𝔰.X.j_emb ⟨v, σ⟩ l).symm)
  simp only [e, extendByZero_val₄, Ent.wl, mc_one, al, map_prod, ← Finset.prod_mul_distrib]
  exact Fintype.prod_congr _ _ fun v => inv_mul_cancel_right₀ (Units.ne_zero _) _

theorem symbol {n} (big : 20 ≤ n + 1) : ∃ A : Matrix (Idx F 1) (Idx F 1) ℂ, IsUnit A.det ∧ (∀ l, A *ᵥ pos 𝔰 (Matrix.scalar _ l) = (sg 𝔰 · l)) ∧ ∀ E : Ent 𝒦 .one,
    ∃ x : ArtinSoluble.L.Op.Ker.Data p (Idx F 1) (Fintype.card (Idx F 1) * n) 0, 𝔈.pull (𝔰.chart 1) (vec 𝔰 (wt 𝔰 (n + 1)) (E.wl Q.ι)) = x.vec Q 𝔰.s ∧
      ∀ l u, x.fn (Q.e ∘ (𝔰.basis 1).equivFun l) u (star (pos 𝔰 l)) = A.det⁻¹ * ((∏ v, ext0 (E.Φ v) (l.map (Tm.lo 𝔰.X v))) * (∏ i, (u ᵥ* A⁻¹) i) ^ n) := by
  obtain ⟨Z, hB, hC⟩ : ∃ Z : ArtinSoluble.L.Op.Zeta F 1 𝔰.𝔭 𝔰.X, Z.basis = 𝔰.basis 1 ∧ Z.chart = 𝔰.chart 1 := by
    obtain ⟨Z⟩ := ArtinSoluble.L.Op.nonempty_zeta (F := F) (NeZero.pos 1) 𝔰.𝔭 𝔰.X
    exact ⟨⟨Z.pos, 𝔰.basis 1, (𝔰.ρ 1).comp ((MonoidHom.snd _ _).prod (.fst _ _)), fun γ => 𝔰.ρ_eq 1 γ.swap,
      Z.U.comap ((𝔰.basis 1).equivFun.symm ≪≫ₗ Z.basis.equivFun).toLinearMap,
      fun l => by rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Z.mem_U],
      Z.κ, Z.isKernel, Z.fund, Z.isFund, Z.hasEigen⟩, rfl, rfl⟩
  refine ⟨_, (isUnit_iff_isUnit_det _).1 (ArtinSoluble.L.Op.ThetaComparison.isUnit_Em Z 𝔰.s), fun l => ?_, fun E => ?_⟩
  · rw [pos, ← hB, ArtinSoluble.L.Op.ThetaComparison.Em_mulVec]; exact funext fun i => congrArg (sg 𝔰 i) (if_pos (Subsingleton.elim _ _))
  obtain ⟨d, d', x, he, he', ⟨W, h1, h2⟩, h3⟩ := ArtinSoluble.L.Op.ThetaComparison.exists_entry Z (isLop 𝔰 big).crit E.cc E.a E.b
  have dg (w) : ArtinSoluble.L.Op.ThetaComparison.deg .one w = w := by simp [ArtinSoluble.L.Op.ThetaComparison.deg, one_shift]; rfl
  obtain rfl : d' = 0 := Nat.cast_eq_zero.1 (he'.trans (Finset.sum_eq_zero (by simp +contextual [dg, tp, wt])))
  obtain rfl : d = Fintype.card (Idx F 1) * n := Nat.cast_injective (he.trans (by
    rw [Finset.sum_eq_card_nsmul (b := (n : ℤ)) (by simp +contextual [dg, tp, wt]), Fintype.card_congr (oo F 1 𝔰.s)]; simp only [Fintype.card_prod, Fintype.card_coe]; simp))
  rw [hC] at h1; rw [hB] at h3
  refine ⟨x, .trans (congrArg _ (DFunLike.ext _ _ fun α => ?_)) h1, fun l u => (h3 l u).trans (congrArg _ (congrArg₂ _ rfl ?_))⟩
  · refine .trans ?_ (h2 α).symm
    rw [vec_apply]
    refine Finset.prod_congr rfl fun v _ => DFunLike.congr_fun (g := (F v).tM 𝔰.s .one (algHom (wt 𝔰 (n + 1) ⟨v, ·⟩)) (Q.ι ∘ E.Φ v) (E.a ⟨v, ·⟩) (E.b ⟨v, ·⟩)) ?_ _
    simpa [Ent.wl, single_apply, ite_and, ite_smul] using ArtinSoluble.L.Vec.TwoAux.tf_sum_smul_eq_sum_tM (posOn (isLop 𝔰 big) v) (T := {()}) (A := fun _ => Q.ι ∘ E.Φ v)
      (fun _ _ => ⟨(E.cc v).1.comp _, (E.cc v).2.comp_left Q.ι.map_zero⟩) fun _ => single (E.b ⟨v, ·⟩) (E.a ⟨v, ·⟩) 1
  generalize u ᵥ* (EmbeddingMatrix₄ Z 𝔰.s)⁻¹ = u
  have := prod_eq_prod_dite_mem_type 𝔰 fun x => u ((oo F 1 𝔰.s).symm x) ^ n
  simp only [Equiv.symm_apply_apply] at this
  rw [← Finset.prod_pow, this]
  refine Fintype.prod_congr _ _ fun σ => ?_
  by_cases s : ArtinSoluble.L.side σ.2 = 𝔰.s <;> simp [ArtinSoluble.L.Op.ThetaComparison.mem_embeddingsOfSide, wt, s, ArtinSoluble.L.Op.ThetaComparison.fin, ArtinSoluble.L.Op.ThetaComparison.offTypeSymbol, one_ρ, one_shift]

variable {𝔰} (hS : 𝔰.IsModulus S)
include hS

theorem isSch (l) : ∀ h ∈ alg 𝔰 S 𝒱 w, Lc.IsSch (dom p 𝔰.j K 1) (cut h l) := by
  refine alg_ind hS (fun Y t W => ?_) (by rw [cut_zero]; exact .zero) (fun _ _ a b => by rw [cut_add]; exact a.add b) fun c _ a => by rw [cut_smul]; exact a.comp (c • ·) (smul_zero c)
  rw [cut_fn]; exact .ite (KernelInterpolation.isTest_box 𝔰 (test_dom hS t) (test_sph 𝔰)) _

theorem heckeTerm_add (m : h ∈ alg 𝔰 S 𝒱 w) (m' : h' ∈ alg 𝔰 S 𝒱 w) (l) : tm 𝔰 (h + h') l = tm 𝔰 h l + tm 𝔰 h' l := by
  rw [tm, cut_add]; exact Lc.integ_add (isDist 𝔰 _) (isSch hS l _ m) (isSch hS l _ m')

theorem heckeTerm_smul (m : h ∈ alg 𝔰 S 𝒱 w) (c : ℂ_[p]) (l) : tm 𝔰 (c • h) l = c * tm 𝔰 h l := by
  rw [tm, cut_smul]; exact Lc.integ_smul (isDist 𝔰 _) (isSch hS l _ m) c

theorem heckeTerm_mul_of_invariant (m : h ∈ alg 𝔰 S 𝒱 w) {g : Kˣ} (inv : ∀ y, h (algebraMap K (Af K) g • y) = h y) (l) : tm 𝔰 h (g * l) = tm 𝔰 h l := by
  have su : Surjective (move (wild p K)ᶜ (gm g)) := (Units.mulRight_bijective _).2.comp (Units.mulLeft_bijective _).2
  rw [tm, ← Lc.integ_image su]
  refine (congrArg _ (funext fun y => ?_)).trans (Lc.integ_congr (isSch hS l _ m) fun U t _ => by rw [← gm_mul, 𝔰.fourier_move t])
  have e (u) : ev u (move (wild p K)ᶜ (gm g) y 0 0) = (if u ∈ wild p K then 1 else ev u (algebraMap K (Af K) g)) * ev u (y 0 0) := by
    rw [move, show (gm g).1⁻¹ = 1 from inv_one, _root_.map_one, _root_.map_one, Units.val_one, mul_one, ← map_apply (f := ev u), Matrix.map_mul, Lc.map_part, Matrix.mul_apply, Fin.sum_univ_one]
    by_cases m : u ∈ wild p K <;> simp only [Set.mem_compl_iff, m, not_true, not_false_iff, if_true, if_false] <;> rfl
  generalize move _ _ y = z at e
  have e' : idem (wild p K)ᶜ * z 0 0 = algebraMap K (Af K) g * (idem (wild p K)ᶜ * y 0 0) := ArtinSoluble.Z.K.Ad.ev_ext fun u => by
    rw [RingHom.map_mul, RingHom.map_mul, RingHom.map_mul, e, ArtinSoluble.Z.K.Ad.ev_idem]; by_cases m : u ∈ wild p K <;> simp [m]
  refine if_congr (forall₂_congr fun u m => Eq.congr_left (congrArg Valued.v ((e u).trans (by rw [if_pos m]; exact one_mul _))))
    (.trans (congrArg h (ext₁ ?_)) (inv _)) rfl
  simp only [Matrix.smul_apply, smul_eq_mul, scalar_apply, diagonal_apply_eq, _root_.map_mul, e']; ring

def vx (U : Submodule k (SquareMatrix₁₃ 1 K)) (g : Kˣ) : MatrixSiteVertex k K 1 := (gm g, U)

theorem J_eq (hY : IsTest (invOn 1 S) Y) (r : List Kˣ) (a) (t : List Kˣ) :
    𝔰.J 1 (r.map (vx ⊥) ++ vx ⊤ a :: t.map (vx ⊤)) Y = if t = [] then 𝔰.curveCocycle (r.map (vx ⊥)) (𝔰.fourier Y) else 0 := by
  have e (U g) : (vx (k := k) (K := K) U g).2 = U := rfl
  rw [(𝔰.isJ 1).eq _ _ (test_dom hS hY), Stage.flag, susp, List.dropLast_append_cons]
  · cases t
    · rw [if_pos ⟨by simp [-Prod.forall, e], vx ⊤ a, by simp, rfl⟩]; simp
    rw [if_neg fun h => h.1 (vx ⊤ a) (by simp) rfl]; simp
  · simp [-Prod.forall, List.pairwise_append, List.pairwise_map, e, List.pairwise_of_forall]
  · simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, e]; simp

end ArtinAllFields.EF.Op.EulerCycleRatio.GaussianSeries₂.RankOneHeckeSeries
