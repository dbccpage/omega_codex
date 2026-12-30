import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.HeckeSeries.Terms
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.HeckeSeries.GaussianTerm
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
open MC.RankOneMainConjecture.HeckeSeriesUnfolding (Coord)
open ArtinSoluble.Z.K (gauss)
open ArtinSoluble.C.Zeta.MixedLevelCochains (GlobalUnits)

section
variable {K J L : Type} [Field K] [NumberField K] [Algebra k K] [Fintype J] [DecidableEq J] [Field L] (ι : ℂ →+* L) (C : Coord k K J) (n : ℕ) (u : J → Kˣ)

def graph : Submodule L ((K → L) × L) := .span L ((fun f => (ι ∘ f, ι (gauss (C.gaussianMetricMatrix ∘ u) (C.fr n f)))) '' {f | C.IsAdmissibleInCoordinates f})

theorem of_graph (z : C.IsAdmissibleInCoordinates 0) {f y} (m : (ι ∘ f, y) ∈ graph ι C n u) : C.IsAdmissibleInCoordinates f ∧ y = ι (gauss (C.gaussianMetricMatrix ∘ u) (C.fr n f)) := by
  let _ := ι.toAlgebra
  have e (ℓ : L →ₗ[ℂ] ℂ) (c) : ℓ (ι c) = ℓ 1 * c := (congrArg ℓ (Algebra.algebraMap_eq_smul_one c)).trans (by simp [mul_comm])
  have pure {f} (h : C.IsAdmissibleInCoordinates f) (ℓ : L →ₗ[ℂ] ℂ) : C.IsAdmissibleInCoordinates (ℓ ∘ ι ∘ f) ∧ gauss (C.gaussianMetricMatrix ∘ u) (C.fr n (ℓ ∘ ι ∘ f)) = ℓ (ι (gauss (C.gaussianMetricMatrix ∘ u) (C.fr n f))) := by
    rw [show ℓ ∘ ι ∘ f = ℓ 1 • f from funext fun _ => e ℓ _, e]
    exact ⟨h.map (.mulLeft (ℓ 1)), by simpa using C.gauss_lin n h h u (ℓ 1) 0⟩
  have key {x} (m : x ∈ graph ι C n u) (ℓ : L →ₗ[ℂ] ℂ) : C.IsAdmissibleInCoordinates (ℓ ∘ x.1) ∧ gauss (C.gaussianMetricMatrix ∘ u) (C.fr n (ℓ ∘ x.1)) = ℓ x.2 := by
    induction m using Submodule.span_induction generalizing ℓ with
    | mem x m => obtain ⟨f, h, rfl⟩ := m; exact pure h ℓ
    | zero => simpa [z] using C.gauss_lin n z z u 0 0
    | add x y _ _ a b =>
      rw [show ℓ ∘ (x + y).1 = ℓ ∘ x.1 + ℓ ∘ y.1 from funext fun _ => ℓ.map_add ..]
      exact ⟨(a ℓ).1.add (b ℓ).1, by simpa [a ℓ, b ℓ] using C.gauss_lin n (a ℓ).1 (b ℓ).1 u 1 1⟩
    | smul c x _ a => exact a (ℓ ∘ₗ .mulLeft ℂ c)
  obtain ⟨ℓ, one⟩ := Module.Projective.exists_dual_eq_one ℂ (one_ne_zero (α := L))
  have h : C.IsAdmissibleInCoordinates f := by simpa [comp_def, e, one] using (key m ℓ).1
  exact ⟨h, Module.eval_apply_injective ℂ (LinearMap.ext fun ℓ => (key m ℓ).2.symm.trans (pure h ℓ).2)⟩
end

def co : K ≃ₗ[k] Idx F 1 → k := (⟨⟨⟨Matrix.scalar _, RingHom.map_add _⟩, fun _ _ => ext₁ rfl⟩, (· 0 0), fun _ => rfl, fun _ => ext₁ rfl⟩ : K ≃ₗ[k] SquareMatrix₁₃ 1 K) ≪≫ₗ (𝔰.basis 1).equivFun

theorem vx_unit_mul (g a : Kˣ) : vx (k := k) ⊥ (g * a) = MatrixSiteVertex.act (gm g) (vx ⊥ a) := by simp only [vx, MatrixSiteVertex.act, MonoidHom.map_mul, Submodule.map_bot]

variable {𝔰} (hS : 𝔰.IsModulus S) {n : ℕ} (big : 20 ≤ n + 1)
include hS big

set_option maxHeartbeats 800000 in
theorem curveCocycle_eq {R : List Kˣ → (Mat K 1 1 → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    (hR : ∀ t Y, IsTest (invOn 1 S) Y → ∀ W : WildTestFunctions 𝒦 .one, R t (fn 𝔰 (wt 𝔰 (n + 1)) Y W) = Tm.val (vec 𝔰 (wt 𝔰 (n + 1)) W) (𝔰.curveCocycle (t.map (vx ⊥)) (𝔰.fourier Y))) :
    ∃ (C : Coord k K (Idx F 1)) (b : (K → ℂ) → List Kˣ → ℂ_[p]), (∀ f, b f [] = 0) ∧ (∀ f (g : Kˣ), (∀ l, f (g * l) = C.nm g ^ (n + 1) * f l) → ∀ t, b f (t.map (g * ·)) = b f t) ∧
      ∀ h ∈ alg 𝔰 S .one (wt 𝔰 (n + 1)), ∀ f : K → ℂ, (∀ l, tm 𝔰 h l * Q.ι (C.nm l ^ (n + 1)) = Q.ι (f l)) → ∀ u : Idx F 1 → Kˣ, C.IsAdmissibleInCoordinates f ∧
        ((𝔰.𝔭.Ω 𝔰.s : ℂ_[p]) ^ (n + 1)) ^ Fintype.card (Idx F 1) * R (tup u) h - cob (b f) (tup u) = Q.ι (gauss (C.gaussianMetricMatrix ∘ u) (C.fr n f)) := by
  have := Tm.nonempty_idx F 1 𝔰.X
  obtain ⟨A, un, eq, sy⟩ := symbol 𝔰 big
  let C : Coord k K (Idx F 1) := ⟨_, Q.rank, ArtinSoluble.L.Op.Ker.not_real Q 𝔰.s, co 𝔰, sg 𝔰,
    𝔰.X.emb.injective.comp (Subtype.val_injective.comp (Prod.fst_injective.comp (Equiv.injective _))), A, un, eq⟩
  have mv (g : Kˣ) (l) : (rc 𝔰 (gm g)).1 *ᵥ C.τ ∘ C.e l = C.τ ∘ C.e (g * l) := funext fun i => by
    have := congrArg (fun z => Q.emb 𝔰.s (z i)) (𝔰.ρ_eq 1 (gm g) (Matrix.scalar _ l))
    simp only [gm_mul, RingHom.map_mulVec] at this; exact this
  have bot (g) : (Tm.vx (𝔰.basis 1) (𝔰.ρ 1) (vx ⊥ g)).U = ⊥ := Submodule.map_bot _
  have met (g) := C.herm_met_mul_mulVec (mv g)
  have push (g f) := C.push_fr n (f := f) (mv g)
  have val (g) : (rc 𝔰 (gm g)).1 = ((𝔰.ρ 1).comp gm g).1.map (Q.emb 𝔰.s) := rfl
  let _ : MulAction Kˣ Kˣ := Monoid.toMulAction _
  obtain ⟨β, ch, -, cmp⟩ := (Tm.isK 1 𝔰).exists_cob (I := Kˣ) 𝔰.eis ((𝔰.ρ 1).comp gm) (fun γ i e => mul_eq_right.1 e)
    (v := fun i => Tm.vx (𝔰.basis 1) (𝔰.ρ 1) (vx ⊥ i)) (fun γ i => by rw [smul_eq_mul, vx_unit_mul, vertex_act, MonoidHom.comp_apply])
    (H := C.gaussianMetricMatrix) (fun i => by rw [bot]; exact C.isForm i) (fun γ i => by rw [smul_eq_mul, ← val]; exact met γ i) (Fintype.card (Idx F 1) * n) 0
  simp only [bot] at cmp
  have one : ((𝔰.𝔭.Ω 𝔰.s : ℂ_[p]) ^ (n + 1)) ^ Fintype.card (Idx F 1) * Q.per (𝔰.𝔭.Ω 𝔰.s) (Fintype.card (Idx F 1) * n + Fintype.card (Idx F 1)) 0 = 1 := by
    rw [Quad.per, pow_zero, ← pow_mul']; exact mul_one_div_cancel (pow_ne_zero _ 𝔰.eis.ne)
  generalize Q.per _ _ _ = per at cmp one
  generalize ((𝔰.𝔭.Ω 𝔰.s : ℂ_[p]) ^ (n + 1)) ^ Fintype.card (Idx F 1) = Ω at one
  choose L hL using fun t => exists_extend Q.ι ((β t).comp (C.fr n))
  have cb (t f) : cob L t (Q.ι ∘ f) = cob (β · (C.fr n f)) t := by simp only [cob_lin, hL, LinearMap.comp_apply]
  refine ⟨C, fun f t => β t (C.fr n f), fun f => LinearMap.congr_fun ch.nil _, fun f g i t => (congrArg (β _) (push g f i).symm).trans (ch.smul g t _), fun h m f e u => ?_⟩
  have good {Y} (t : IsTest (invOn 1 S) Y) : Good 𝔰.cut (subs Prod.snd ((tup u).map (vx (k := k) ⊥))) (𝔰.fourier Y) :=
    (𝔰.good_fourier (test_dom hS t) (𝒰 := {⊥}) Set.subsingleton_singleton.isChain fun _ => .inl).mono le_rfl (Set.forall_mem_image.2 (List.forall_mem_map.2 fun _ _ => rfl))
  have g' {ψ : _ → ℤ} (g : Good 𝔰.cut (subs ArtinSoluble.L.Op.FramedVertex.U (((tup u).map (vx ⊥)).map (Tm.vx (𝔰.basis 1) (𝔰.ρ 1)))) ψ) : Good 𝔰.cut (.range fun _ : Idx F 1 => (⊥ : Submodule k _)) ψ :=
    g.mono le_rfl (Set.range_subset_iff.2 fun j => ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (List.mem_ofFn.2 ⟨Fintype.equivFin _ j, rfl⟩)), bot _⟩)
  refine of_graph Q.ι C n u ((ArtinSoluble.L.Op.Ker.thetaAdmissible_mul_component Q (g' (ψ := 0) .zero).thetaAdmissible_of_good (Ψ := 0) ⟨.const _, .zero⟩).map (0 : ℂ →+ ℂ)) ?_
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Mat K 1 1 → ℂ_[p]) → K → ℂ_[p], ∀ h l, Φ h l = tm 𝔰 h l * Q.ι (C.nm l ^ (n + 1)) := ⟨_, fun _ _ => rfl⟩
  rw [← cb, ← show Φ h = Q.ι ∘ f from funext fun l => (hΦ h l).trans (e l)]
  refine (ent_ind hS (C := fun h => h ∈ alg 𝔰 S .one (wt 𝔰 (n + 1)) ∧ (Φ h, Ω * R (tup u) h - cob L (tup u) (Φ h)) ∈ graph Q.ι C n u)
    (fun Y t E => ⟨?_, ?main⟩) ⟨zero_mem _, ?_⟩ (fun f g a b => ⟨add_mem a.1 b.1, ?_⟩) (fun c f a => ⟨Submodule.smul_mem _ c a.1, ?_⟩) h m).2
  case main =>
    obtain ⟨x, x1, x2⟩ := sy E
    obtain ⟨m, ψ, r, gψ, e⟩ := ArtinSoluble.L.Op.ZetaOperatorConstruction.exists_rep (Tm.good_map_vertex_basis (good t) (𝔰.basis 1) (𝔰.ρ 1))
    have tp : ((tup u).map (vx ⊥)).map (Tm.vx (𝔰.basis 1) (𝔰.ρ 1)) = tup ((fun i => Tm.vx (𝔰.basis 1) (𝔰.ρ 1) (vx ⊥ i)) ∘ u) := by simp only [tup, List.map_ofFn]; rfl
    obtain ⟨φ, a, b⟩ : ∃ φ : K → ℂ, (∀ l, Φ (fn 𝔰 (wt 𝔰 (n + 1)) Y (E.wl Q.ι)) l = 𝔰.fourier Y (Matrix.scalar _ l) * Q.ι (φ l)) ∧
        ∀ l u, x.fn (Q.e ∘ C.e l) u (star (C.τ ∘ C.e l)) = C.A.det⁻¹ * (φ l * (∏ i, (u ᵥ* C.A⁻¹) i) ^ n) := ⟨_, fun l => (hΦ _ l).trans (tm_mul_sg_pow_eq_fourier_mul_prod 𝔰 _ E l), fun l => x2 (Matrix.scalar _ l)⟩
    have sum : Φ (fn 𝔰 (wt 𝔰 (n + 1)) Y (E.wl Q.ι)) = ∑ i, (r i : ℂ_[p]) • Q.ι ∘ fun l => ψ i (C.e l) * φ l := funext fun l => by
      rw [a, (congrArg (𝔰.fourier Y) ((𝔰.basis 1).equivFun.symm_apply_apply (Matrix.scalar _ l))).symm.trans (congrFun e (C.e l))]
      simp [Finset.sum_mul, mul_assoc, mul_left_comm]
    have fr (ψ) : x.fr Q 𝔰.s ψ = C.fr n fun l => ψ (C.e l) * φ l := funext₂ fun z u => by
      obtain ⟨l, rfl⟩ | no := em (∃ l, C.τ ∘ C.e l = z)
      · refine ((ArtinSoluble.L.Op.Ker.Data.fr_apply ..).trans (congrArg _ (b l u))).trans ?_
        rw [C.fr_apply, C.ext_at]; ring
      rw [C.fr_apply, C.ext_off _ no, zero_mul]; exact x.fr_eq_zero Q 𝔰.s ψ (by rwa [C.e.surjective.exists]) u
    have fair (i) : C.IsAdmissibleInCoordinates fun l => ψ i (C.e l) * φ l := by
      refine (congrArg (ArtinSoluble.L.Op.IsThetaAdmissible 1 _) (funext (C.e.surjective.forall.2 fun l => ?_))).mp
        ((ArtinSoluble.L.Op.Ker.thetaAdmissible_mul_component Q (g' (gψ i)).thetaAdmissible_of_good x.cc).map (.mulRight (x.P.eval (1 ᵥ* C.A) * x.R.coeff 0 * C.A.det)))
      have := b l (1 ᵥ* C.A)
      rw [vecMul_vecMul, mul_nonsing_inv _ C.un, ArtinSoluble.L.Op.Ker.Data.fn, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 x.hR.totalDegree_le), eq_inv_mul_iff_mul_eq₀ C.un.ne_zero] at this
      simp only [vecMul_one, Pi.one_apply, Finset.prod_const_one, one_pow, mul_one, MvPolynomial.eval_C] at this
      simp only [Function.comp_apply, C.e.symm_apply_apply, ← this, AddMonoidHom.coe_mulRight]; ring
    refine (congrArg (· ∈ graph Q.ι C n u) ?_).mpr ((graph Q.ι C n u).sum_smul_mem (t := .univ) (fun i => (r i : ℂ_[p])) fun i _ => Submodule.subset_span (Set.mem_image_of_mem _ (fair i)))
    rw [sum, hR _ _ t, Tm.curveCocycle_eq 𝔰 (good t), e, Tm.val_ex (Tm.isK 1 𝔰).1 (Tm.isUnit_matrixInBasis_coordVector F 𝔰.X _) gψ, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, tp,
      show Tm.mx (Tm.cv F 𝔰.X) (𝔰.basis 1) = 𝔰.chart 1 from rfl, x1, prod_mk_sum]
    refine Fintype.sum_congr _ _ fun i => Prod.ext rfl ?_
    have : ArtinSoluble.C.Rec.M.pair _ (x.vec Q 𝔰.s) = per * (Q.ι (gauss (C.gaussianMetricMatrix ∘ u) (x.fr Q 𝔰.s (ψ i))) + cob (β · (x.fr Q 𝔰.s (ψ i))) (tup u)) := cmp u _ (g' (gψ i)) _ x.cc _ _ x.hP x.hR
    simp only [this, fr, _root_.map_smul, cb, Prod.smul_snd, smul_eq_mul]
    clear * - one; grind
  · rw [alg_eq 𝔰 (isLev hS)]; exact Submodule.subset_span ⟨Y, t, _, (E.wl Q.ι).cc, rfl⟩
  · rw [show Φ 0 = 0 from funext fun l => by simp [hΦ, heckeTerm_zero], _root_.map_zero, _root_.map_zero, mul_zero, sub_zero]; exact zero_mem _
  · rw [show Φ (f + g) = Φ f + Φ g from funext fun l => by simp only [Pi.add_apply, hΦ, heckeTerm_add hS a.1 b.1, add_mul], _root_.map_add, _root_.map_add, mul_add, add_sub_add_comm]; exact add_mem a.2 b.2
  · rw [show Φ (c • f) = c • Φ f from funext fun l => by simp only [Pi.smul_apply, hΦ, heckeTerm_smul hS a.1, smul_eq_mul, mul_assoc], _root_.map_smul, _root_.map_smul, mul_smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ c a.2

open NumberField.Units (torsionOrder) in
theorem main {u : Fin (NumberField.Units.rank K) → Kˣ} (hu : ArtinSoluble.C.Zeta.MixedLevelCochains.IsFund u) : ∃ (T : List (MatrixSiteVertex k K 1) → _) (s : ℤˣ), (∀ r, IsVal 𝔰 S .one (wt 𝔰 (n + 1)) r (T r)) ∧
    ∀ h ∈ alg 𝔰 S .one (wt 𝔰 (n + 1)), ∀ f : K → ℂ, (∀ l : Kˣ, Q.ι (f l) = tm 𝔰 h l) → (∀ g ∈ GlobalUnits K, ∀ x, f (g * x) = f x) → ∃ z, HasSum (fun x : Kˣ ⧸ GlobalUnits K => f x.out) z ∧
      (s : ℤ) * kuhn (T · h) (fun I => vx (if 0 ∈ I then ⊤ else ⊥) (∏ i, if i.succ ∈ I then u i else 1)) =
        torsionOrder K * (n.factorial / (𝔰.𝔭.Ω 𝔰.s : ℂ_[p]) ^ (n + 1)) ^ Module.finrank k K * Q.ι z := by
  obtain ⟨T, hT, -⟩ := exists_val hS (isLop 𝔰 big)
  obtain ⟨R, hR⟩ : ∃ R : List Kˣ → _, ∀ t, R t = T (t.map (vx ⊥) ++ vx ⊤ 1 :: [].map (vx ⊤)) := ⟨_, fun _ => rfl⟩
  obtain ⟨C, b, nil, eqv, H⟩ := curveCocycle_eq hS big (R := R) fun t Y hY W => by rw [hR, hT _ _ hY, J_eq hS hY, if_pos rfl]
  rw [C.e.finrank_eq, Module.finrank_pi]
  obtain ⟨o, ho⟩ : ∃ o : Fin (NumberField.Units.rank K + 1) ≃ Idx F 1, ∀ v : _ → Kˣ, tup (fun a => v (o.symm a)) = .ofFn v := by
    rw [← C.card]; exact ⟨(Fintype.equivFin _).symm, fun v => by simp only [tup, Equiv.symm_apply_apply]⟩
  rw [C.card] at H ⊢
  have ne : (𝔰.𝔭.Ω 𝔰.s : ℂ_[p]) ^ (n + 1) ≠ 0 := pow_ne_zero _ 𝔰.eis.ne
  generalize (𝔰.𝔭.Ω 𝔰.s : ℂ_[p]) ^ (n + 1) = Ω at ne H
  generalize NumberField.Units.rank K = r at *
  obtain ⟨s, cube⟩ := C.cube n hu o (by omega)
  refine ⟨T, ((-1) ^ r * s)⁻¹, fun r Y t Φ cc => (congrArg (HasSum _ ·) (hT r Y t ⟨Φ, cc⟩)).mpr (hasSum_val (vec 𝔰 _ ⟨Φ, cc⟩) _), fun h m f e inv => ?_⟩
  replace H := H h m (fun l => f l * C.nm l ^ (n + 1)) fun l => by
    obtain rfl | ⟨l, rfl⟩ := GroupWithZero.eq_zero_or_unit l
    · rw [show C.nm 0 = 0 from Finset.prod_eq_zero (Finset.mem_univ (o 0)) (RingHom.map_zero _)]; simp
    rw [Q.ι.map_mul, e]
  replace cube := cube f inv (H 1).1
  replace eqv (g : GlobalUnits K) := eqv (fun l => f l * C.nm l ^ (n + 1)) g fun l => by rw [inv g g.2, C.heckeNorm_mul]; ring
  refine ⟨_, (C.summable _ (by omega) (H 1).1).hasSum, ?_⟩
  generalize (fun l => f l * C.nm l ^ (n + 1)) = φ at H cube eqv
  have a : kuhn (T · h) (fun I => vx (if 0 ∈ I then ⊤ else ⊥) (∏ i, if i.succ ∈ I then u i else 1)) = (-1) ^ r * kuhn (R · h) (∏ i ∈ ·, u i) := by
    rw [Kron.kuhn_succ (f := vx ⊥) (g := vx ⊤) (w := (∏ i ∈ ·, u i)) (hf := by simp) (hg := by simp), ← Kron.kuhn_const_mul]
    refine Kron.kuhn_congr fun t l _ => ?_
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_length_eq_add_one l
    rw [prism_eq _ _ t a _ (R · h) fun r a t => ?_, Nat.succ.inj l]
    have : T (r.map (vx ⊥) ++ vx ⊤ a :: t.map (vx ⊤)) h = (if t = [] then R r else 0) h :=
      alg_ind hS (C := fun h => T _ h = (if t = [] then R r else 0) h) (fun Y hY W => by
        rw [hT _ _ hY, J_eq hS hY]; split_ifs
        · rw [hR, hT _ _ hY, J_eq hS hY, if_pos rfl]
        simp) (by simp) (by simp +contextual) (by simp +contextual) h m
    rw [this]; split_ifs <;> rfl
  have z : kuhn (cob (b φ)) (∏ i ∈ ·, u i) = 0 := by
    have := Kron.KroneckerKatzMeasure.kuhn_inv (b := fun t : List (GlobalUnits K) => b φ (t.map (GlobalUnits K).subtype)) (nil φ) (fun g t => by rw [← eqv g (t.map _), List.map_map, List.map_map]; rfl) fun i => ⟨u i, hu.un i⟩
    rw [show cob _ = fun t : List (GlobalUnits K) => cob (b φ) (t.map (GlobalUnits K).subtype) from funext fun t => (ArtinSoluble.Z.K.cob_map ..).symm, Kron.kuhn_map] at this
    simpa using this
  have c : Ω ^ (r + 1) * kuhn (R · h) (∏ i ∈ ·, u i) - kuhn (cob (b φ)) (∏ i ∈ ·, u i) = _ := .trans (by
    rw [← Kron.kuhn_const_mul, ← Kron.kuhn_sub, kuhn, map_sum]
    refine Fintype.sum_congr _ _ fun π => ?_
    rw [← ho, (H _).2, zsmul_eq_mul, Q.ι.map_mul, _root_.map_intCast]
    simp only [comp_def, ArtinSoluble.C.Zeta.kuhn, Pi.zero_apply, zero_add, Finset.prod_filter, pow_ite, zpow_one, zpow_zero]) (congrArg Q.ι cube)
  rw [z, sub_zero, ← eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ ne)] at c
  rw [a, c, Int.units_inv_eq_self]
  simp only [Q.ι.map_mul, _root_.map_intCast, _root_.map_natCast, Q.ι.map_pow]
  clear * -
  obtain rfl | rfl := Int.units_eq_one_or s <;> obtain e | e := r.even_or_odd <;> simp [e.neg_one_pow] <;> ring

end ArtinAllFields.EF.Op.EulerCycleRatio.GaussianSeries₂.RankOneHeckeSeries
