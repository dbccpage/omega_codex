import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ObstructionCocycle.SetTheoreticLift
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.SquareZeroExtension.Continuity
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ChartLift.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CorrectedLiftSolution
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

section
variable {E₁ : ImagQuad p} {F : Fld E₁}

theorem mul_lift (L : Dom E) (c : Cmp F n L) (hc : ∀ v, IsLift (c v)) (S : F.Lev) [ArtinSoluble.CA.IsCNL (U c S)]
    (𝔓 : Ideal (U c S)) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S)
    {t : MvPowerSeries (Fin m) L → U c S ⧸ 𝔓}
    {x : F.G → Mat n (MvPowerSeries (Fin m) L)} {jj : WildPrime F → Mat n (MvPowerSeries (Fin m) L)}
    {η : TamePrime F → Fin (n + 1) → MvPowerSeries (Fin m) L} (hx : LiftData L c S π x jj η)
    (u : U c S ⧸ 𝔓) {B : Type} [CommRing B] (ψ : MvPowerSeries (Fin m) L →+* B) (ι : (U c S ⧸ 𝔓) →+ B)
    (hsm : ∀ r a, ψ r * ι a = ι (Ideal.Quotient.mk 𝔓 (π r) * a)) (hK : ∀ y, π y = 0 → ψ y = ι (u * t y))
    (hsq : ∀ a b, ι a * ι b = 0) (k : F.G → Mat n (U c S ⧸ 𝔓))
    (hkf : ∀ g h, u • (liftProductDefect x g h).map t = k (g * h) - ((uSol c S).x g).map (Ideal.Quotient.mk 𝔓) * k h -
      k g * ((uSol c S).x h).map (Ideal.Quotient.mk 𝔓)) (g h : F.G) :
    (x (g * h)).map ψ + (k (g * h)).map ι = ((x g).map ψ + (k g).map ι) * ((x h).map ψ + (k h).map ι) := by
  classical
  simp only [← RingHom.mapMatrix_apply, ← AddMonoidHom.mapMatrix_apply]
  obtain ⟨hUm, -, -⟩ := uSol_alg L c hc S
  have hρ : ∀ g, (x g).map ((Ideal.Quotient.mk 𝔓).comp π) = ((uSol c S).x g).map (Ideal.Quotient.mk 𝔓) := fun g => by
    rw [← hx.x_map, Matrix.map_map]; rfl
  have hF : ∀ i k, liftProductDefect x g h i k ∈ RingHom.ker π := by
    intro i k
    rw [RingHom.mem_ker]
    have e : (liftProductDefect x g h).map π = 0 := by
      rw [← RingHom.mapMatrix_apply, liftProductDefect, map_sub, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, hx.x_map, hx.x_map, hx.x_map, ← hUm, sub_self]
    have := congrFun (congrFun e i) k
    simpa using this
  have LA : ∀ (M : Mat n (MvPowerSeries (Fin m) L)) (N : Mat n (U c S ⧸ 𝔓)), ψ.mapMatrix M * ι.mapMatrix N = ι.mapMatrix (M.map ((Ideal.Quotient.mk 𝔓).comp π) * N) := by
    intro M N; ext i k
    simp only [RingHom.mapMatrix_apply, AddMonoidHom.mapMatrix_apply, Matrix.mul_apply, Matrix.map_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => hsm _ _
  have LA' : ∀ (N : Mat n (U c S ⧸ 𝔓)) (M : Mat n (MvPowerSeries (Fin m) L)), ι.mapMatrix N * ψ.mapMatrix M = ι.mapMatrix (N * M.map ((Ideal.Quotient.mk 𝔓).comp π)) := by
    intro N M; ext i k
    simp only [RingHom.mapMatrix_apply, AddMonoidHom.mapMatrix_apply, Matrix.mul_apply, Matrix.map_apply, map_sum,
      RingHom.comp_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, hsm, mul_comm]
  have LB : ∀ (N N' : Mat n (U c S ⧸ 𝔓)), ι.mapMatrix N * ι.mapMatrix N' = 0 := by
    intro N N'; ext i k
    simp [Matrix.mul_apply, hsq]
  have LC : ψ.mapMatrix (liftProductDefect x g h) = ι.mapMatrix (u • (liftProductDefect x g h).map t) := by
    ext i k
    simp only [RingHom.mapMatrix_apply, AddMonoidHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    exact hK _ (RingHom.mem_ker.1 (hF i k))
  have hxx : x g * x h = x (g * h) + liftProductDefect x g h := by simp [liftProductDefect]
  rw [add_mul, mul_add, mul_add, ← map_mul, hxx, map_add, LC, LA, LA', LB, add_zero, hρ, hρ,
    add_assoc, add_assoc, ← map_add, ← map_add, hkf]
  congr 2
  abel

theorem frame_lift (L : Dom E) (c : Cmp F n L) (hc : ∀ v, IsLift (c v)) (S : F.Lev) [ArtinSoluble.CA.IsCNL (U c S)]
    (𝔓 : Ideal (U c S)) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S)
    (hπC : ∀ a, π (MvPowerSeries.C a) = algebraMap L (U c S) a)
    {t : MvPowerSeries (Fin m) L → U c S ⧸ 𝔓}
    {x : F.G → Mat n (MvPowerSeries (Fin m) L)} {jj : WildPrime F → Mat n (MvPowerSeries (Fin m) L)}
    {η : TamePrime F → Fin (n + 1) → MvPowerSeries (Fin m) L} (hx : LiftData L c S π x jj η)
    (u : U c S ⧸ 𝔓) {B : Type} [CommRing B] [Algebra L B] (ψ : MvPowerSeries (Fin m) L →+* B) (ι : (U c S ⧸ 𝔓) →+ B)
    (hψC : ∀ a, ψ (MvPowerSeries.C a) = algebraMap L B a)
    (hsm : ∀ r a, ψ r * ι a = ι (Ideal.Quotient.mk 𝔓 (π r) * a)) (hK : ∀ y, π y = 0 → ψ y = ι (u * t y))
    (hsq : ∀ a b, ι a * ι b = 0) (k : F.G → Mat n (U c S ⧸ 𝔓)) (v : WildPrime F) (mm : Mat n (U c S ⧸ 𝔓))
    (hkw : ∀ g : Dec v.1, u • (wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g).map t =
      -(k ↑g * ((uSol c S).j v).map (Ideal.Quotient.mk 𝔓) + ((uSol c S).x ↑g).map (Ideal.Quotient.mk 𝔓) * mm -
        mm * ((uSol c S).c v g).map (Ideal.Quotient.mk 𝔓))) (g : Dec v.1) :
    ((x ↑g).map ψ + (k ↑g).map ι) * ((jj v).map ψ + mm.map ι) =
      ((jj v).map ψ + mm.map ι) * (c v g).map (algebraMap L B) := by
  classical
  obtain ⟨-, -, hUf⟩ := uSol_alg L c hc S
  have hcC : ∀ M : Mat n L, (M.map (MvPowerSeries.C (σ := Fin m) (R := L))).map π = M.map (algebraMap L (U c S)) :=
    fun M => by ext i k; simp only [Matrix.map_apply, hπC]
  have hcB : (c v g).map (algebraMap L B) = ((c v g).map (MvPowerSeries.C (σ := Fin m) (R := L))).map ψ := by
    ext i k; simp only [Matrix.map_apply, hψC]
  have mm' : ∀ M : Mat n (MvPowerSeries (Fin m) L), M.map ((Ideal.Quotient.mk 𝔓).comp π) =
      (M.map π).map (Ideal.Quotient.mk 𝔓) := fun M => by rw [Matrix.map_map]; rfl
  have hW : wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g =
      x ↑g * jj v - jj v * ((c v g).map (MvPowerSeries.C (σ := Fin m) (R := L))) := by
    simp only [wildFrameDefect, dif_pos g.2, cmpMap]
  have hF : ∀ i k, wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g i k ∈ RingHom.ker π := by
    intro i k
    rw [RingHom.mem_ker]
    have e : (wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g).map π = 0 := by
      rw [hW, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, hx.x_map, hx.j_map, hcC, hUf v g]
      exact sub_self _
    have := congrFun (congrFun e i) k
    simpa using this
  rw [hcB]
  simp only [← RingHom.mapMatrix_apply, ← AddMonoidHom.mapMatrix_apply]
  have LA : ∀ (M : Mat n (MvPowerSeries (Fin m) L)) (N : Mat n (U c S ⧸ 𝔓)), ψ.mapMatrix M * ι.mapMatrix N =
      ι.mapMatrix (M.map ((Ideal.Quotient.mk 𝔓).comp π) * N) := by
    intro M N; ext i k
    simp only [RingHom.mapMatrix_apply, AddMonoidHom.mapMatrix_apply, Matrix.mul_apply, Matrix.map_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => hsm _ _
  have LA' : ∀ (N : Mat n (U c S ⧸ 𝔓)) (M : Mat n (MvPowerSeries (Fin m) L)), ι.mapMatrix N * ψ.mapMatrix M =
      ι.mapMatrix (N * M.map ((Ideal.Quotient.mk 𝔓).comp π)) := by
    intro N M; ext i k
    simp only [RingHom.mapMatrix_apply, AddMonoidHom.mapMatrix_apply, Matrix.mul_apply, Matrix.map_apply, map_sum,
      RingHom.comp_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, hsm, mul_comm]
  have LB : ∀ (N N' : Mat n (U c S ⧸ 𝔓)), ι.mapMatrix N * ι.mapMatrix N' = 0 := by
    intro N N'; ext i k
    simp [Matrix.mul_apply, hsq]
  have LC : ψ.mapMatrix (wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g) =
      ι.mapMatrix (u • (wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g).map t) := by
    ext i k
    simp only [RingHom.mapMatrix_apply, AddMonoidHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    exact hK _ (RingHom.mem_ker.1 (hF i k))
  have hxj : x ↑g * jj v = jj v * ((c v g).map (MvPowerSeries.C (σ := Fin m) (R := L))) +
      wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g := by rw [hW]; abel
  rw [add_mul, mul_add, mul_add, ← map_mul, hxj, map_add, LC, LA, LA', LB, add_zero, add_mul, ← map_mul, LA']
  rw [show (MvPowerSeries.C (σ := Fin m) (R := L)).mapMatrix (c v g) = (c v g).map MvPowerSeries.C from rfl]
  rw [mm', mm', mm', hx.x_map, hx.j_map, hcC]
  rw [add_assoc, add_assoc, ← map_add, ← map_add, hkw]
  congr 2
  show _ = mm * ((uSol c S).c v g).map (Ideal.Quotient.mk 𝔓)
  abel

theorem cont_sum (L : Dom E) (c : Cmp F n L) (S : F.Lev) [ArtinSoluble.CA.IsCNL (U c S)]
    (𝔓 : Ideal (U c S)) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S) (hπ : Function.Surjective π)
    {t : MvPowerSeries (Fin m) L → U c S ⧸ 𝔓} (u : U c S ⧸ 𝔓) {B : Type} [CommRing B] [Algebra L B] [ArtinSoluble.CA.IsCNL B] [IsLocalHom (algebraMap L B)]
    (q : B →ₐ[L] U c S) (ψ : MvPowerSeries (Fin m) L →ₐ[L] B) (ι : (U c S ⧸ 𝔓) →+ B)
    (hB : IsExt π (Ideal.Quotient.mk 𝔓) t u q ψ ι) {X : F.G → Mat n B} (hX : IsCont B X)
    {k : F.G → Mat n (U c S ⧸ 𝔓)} (hk : IsCont (U c S ⧸ 𝔓) k) : IsCont B (fun g => X g + (k g).map ι) :=
  ArtinAllFieldsProofs.SquareZeroMatrixContinuity.cont_add ((Ideal.Quotient.mk 𝔓).comp (q : B →+* U c S)) (Ideal.Quotient.mk_surjective.comp hB.onto) ι
    (ArtinAllFieldsProofs.SquareZeroMatrixContinuity.ext_linear hB hπ) hX hk

theorem cont_alg (L : Dom E) {B : Type} [CommRing B] [Algebra L B] [ArtinSoluble.CA.IsCNL B] [IsLocalHom (algebraMap L B)]
    {G : Type} [TopologicalSpace G] (c' : G → Mat n L) (h : IsCont L c') :
    IsCont B (fun g => (c' g).map (algebraMap L B)) := by
  obtain ⟨N, -, hN, hc⟩ := h
  have hJ : (Ring.jacobson L).map (algebraMap L B) ≤ Ring.jacobson B := by
    rw [ringJacobson_eq_maximalIdeal L, ringJacobson_eq_maximalIdeal B, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => ((IsLocalRing.mem_maximalIdeal _).1 ha) (IsLocalHom.map_nonunit _ hu)
  have key : ∀ (k : ℕ), ∀ y ∈ Ring.jacobson L ^ k • N, y.map (algebraMap L B) ∈ Ring.jacobson B ^ k • (⊤ : Submodule B (Mat n B)) := by
    intro k y hy
    refine Submodule.smul_induction_on (p := fun y => y.map (algebraMap L B) ∈ Ring.jacobson B ^ k • (⊤ : Submodule B (Mat n B)))
      hy ?_ ?_
    · intro a ha m _
      rw [show (a • m).map (algebraMap L B) = algebraMap L B a • m.map (algebraMap L B) from by
        ext i j; simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]]
      refine Submodule.smul_mem_smul (Ideal.pow_right_mono hJ k ?_) Submodule.mem_top
      rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha
    · intro y₁ y₂ h₁ h₂
      rw [show (y₁ + y₂).map (algebraMap L B) = y₁.map (algebraMap L B) + y₂.map (algebraMap L B) from by
        ext i j; simp [Matrix.map_apply, map_add]]
      exact Submodule.add_mem _ h₁ h₂
  refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun k t => (hc k t).mono fun t' ht' => ?_⟩
  have := key k _ ht'
  rwa [show (c' t' - c' t).map (algebraMap L B) = (c' t').map (algebraMap L B) - (c' t).map (algebraMap L B) from by
    ext i j; simp [Matrix.map_apply, map_sub]] at this

theorem chart_lift (L : Dom E) (c : Cmp F n L) (hc : ∀ v, IsLift (c v)) (S : F.Lev) [ArtinSoluble.CA.IsCNL (U c S)]
    (𝔓 : Ideal (U c S)) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S)
    (hπC : ∀ a, π (MvPowerSeries.C a) = algebraMap L (U c S) a)
    {t : MvPowerSeries (Fin m) L → U c S ⧸ 𝔓} (ht : Smo.Fn ((Ideal.Quotient.mk 𝔓).comp π) (RingHom.ker π) t)
    {x : F.G → Mat n (MvPowerSeries (Fin m) L)} {jj : WildPrime F → Mat n (MvPowerSeries (Fin m) L)}
    {η : TamePrime F → Fin (n + 1) → MvPowerSeries (Fin m) L} (hx : LiftData L c S π x jj η)
    (u : U c S ⧸ 𝔓) {B : Type} [CommRing B] (ψ : MvPowerSeries (Fin m) L →+* B) (ι : (U c S ⧸ 𝔓) →+ B)
    (hsm : ∀ r a, ψ r * ι a = ι (Ideal.Quotient.mk 𝔓 (π r) * a)) (hK : ∀ y, π y = 0 → ψ y = ι (u * t y))
    (hsq : ∀ a b, ι a * ι b = 0) (k : F.G → Mat n (U c S ⧸ 𝔓)) (hku : UnrOff S k)
    (hkf : ∀ g h, u • (liftProductDefect x g h).map t = k (g * h) - ((uSol c S).x g).map (Ideal.Quotient.mk 𝔓) * k h -
      k g * ((uSol c S).x h).map (Ideal.Quotient.mk 𝔓))
    (δ : TamePrime F → Fin (n + 1) → U c S ⧸ 𝔓)
    (hδ : ∀ v : TamePrime F, v.1 ∈ S.primes → u • (tameChartDefect x η v).map t + k (tau v.1) -
      chartLin (((uSol c S).x (frob v.1)).map (Ideal.Quotient.mk 𝔓)) (fun i => Ideal.Quotient.mk 𝔓 ((uSol c S).η v i))
        (δ v) (k (frob v.1)) = 0)
    (hδ0 : ∀ v : TamePrime F, v.1 ∉ S.primes → δ v = 0) (v : TamePrime F) :
    (x (tau v.1)).map ψ + (k (tau v.1)).map ι =
      1 + ∑ i, (ψ (η v i) + ι (δ v i)) • ((x (frob v.1)).map ψ + (k (frob v.1)).map ι - 1) ^ i.1 := by
  classical
  by_cases hv : v.1 ∈ S.primes
  · have hρx : ∀ g, ((Ideal.Quotient.mk 𝔓).comp π).mapMatrix (x g) =
        ((uSol c S).x g).map (Ideal.Quotient.mk 𝔓) := fun g => by
      rw [RingHom.mapMatrix_apply, ← hx.x_map, Matrix.map_map]; rfl
    have hE0 : π.mapMatrix (tameChartDefect x η v) = 0 := by
      have hs : ∀ i : Fin (n + 1), π.mapMatrix (η v i • (x (frob v.1) - 1) ^ i.1) =
          (uSol c S).η v i • ((uSol c S).x (frob v.1) - 1) ^ i.1 := fun i => by
        rw [ArtinAllFieldsProofs.ChartEquationLift.mapMatrix_smul, map_pow, map_sub, map_one, RingHom.mapMatrix_apply, hx.x_map, hx.η_map]
      rw [tameChartDefect, map_sub, map_sub, map_one, map_sum, Finset.sum_congr rfl fun i _ => hs i, RingHom.mapMatrix_apply,
        hx.x_map, ArtinAllFieldsProofs.ChartEquationLift.uSol_chart L c hc S v]
      abel
    have LC : ψ.mapMatrix (tameChartDefect x η v) = ι.mapMatrix (u • (tameChartDefect x η v).map t) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, AddMonoidHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul]
      apply hK
      have := congrFun (congrFun hE0 i) j
      simpa using this
    have hxt : x (tau v.1) = 1 + ∑ i, η v i • (x (frob v.1) - 1) ^ i.1 + tameChartDefect x η v := by rw [tameChartDefect]; abel
    have hY : (x (frob v.1)).map ψ + (k (frob v.1)).map ι - 1 =
        ψ.mapMatrix (x (frob v.1) - 1) + ι.mapMatrix (k (frob v.1)) := by
      rw [map_sub, map_one, RingHom.mapMatrix_apply, AddMonoidHom.mapMatrix_apply]; abel
    have hψs : ∀ i : Fin (n + 1), ψ.mapMatrix (η v i • (x (frob v.1) - 1) ^ i.1) =
        ψ (η v i) • (ψ.mapMatrix (x (frob v.1) - 1)) ^ i.1 := fun i => by
      rw [ArtinAllFieldsProofs.ChartEquationLift.mapMatrix_smul, map_pow]
    have hCL : chartLin (((Ideal.Quotient.mk 𝔓).comp π).mapMatrix (x (frob v.1) - 1) + 1)
        (fun i => ((Ideal.Quotient.mk 𝔓).comp π) (η v i)) (δ v) (k (frob v.1)) =
        chartLin (((uSol c S).x (frob v.1)).map (Ideal.Quotient.mk 𝔓))
          (fun i => Ideal.Quotient.mk 𝔓 ((uSol c S).η v i)) (δ v) (k (frob v.1)) := by
      rw [map_sub, map_one, sub_add_cancel, hρx]
      congr 1
      funext i
      rw [RingHom.comp_apply, hx.η_map]
    rw [hY, ArtinAllFieldsProofs.ChartEquationLift.chart_sum ψ ((Ideal.Quotient.mk 𝔓).comp π) ι hsm hsq, hCL,
      ← sub_eq_zero.1 (hδ v hv)]
    show ψ.mapMatrix (x (tau v.1)) + ι.mapMatrix (k (tau v.1)) = _
    rw [hxt, map_add, map_add, map_one, map_sum, Finset.sum_congr rfl fun i _ => hψs i, LC, map_add]
    abel
  · have hmem := ArtinAllFieldsProofs.ChartEquationLift.tau_mem_inertiaOff S v.1 hv
    have h1 : x (tau v.1) = 1 := hx.one_off _ hmem
    have hk1 : k (tau v.1) = k 1 := by simpa using hku 1 _ hmem
    have hρ1 : ((uSol c S).x 1).map (Ideal.Quotient.mk 𝔓) = 1 := by
      rw [← hx.x_map, hx.one, Matrix.map_map, ← RingHom.coe_comp, ← RingHom.mapMatrix_apply, map_one]
    have ht0 : t 0 = 0 := by simpa using ht.mul 0 0 (RingHom.ker π).zero_mem
    have hF1 : (liftProductDefect x 1 1).map t = 0 := by
      ext i j; simp [liftProductDefect, hx.one, ht0]
    have := hkf 1 1
    change u • (liftProductDefect x 1 1).map t = k (1 * 1) - ((uSol c S).x 1).map (Ideal.Quotient.mk 𝔓) * k 1 -
      k 1 * ((uSol c S).x 1).map (Ideal.Quotient.mk 𝔓) at this
    rw [hF1, smul_zero, hρ1] at this
    simp only [mul_one, one_mul] at this
    have hk0 : k 1 = 0 := by
      have e : k 1 - k 1 - k 1 = -k 1 := by abel
      rw [e] at this
      exact neg_eq_zero.1 this.symm
    rw [h1, hk1, hk0, hx.η_zero v hv, hδ0 v hv]
    ext i j
    simp [Matrix.one_apply]


theorem res1_map_local {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') [IsLocalHom f] {M : Mat n R}
    (h : IsResiduallyTrivial M) : IsResiduallyTrivial (M.map f) := by
  intro i k hu
  apply h i k
  have e : (M.map f - 1) i k = f ((M - 1) i k) := by
    rw [← RingHom.mapMatrix_apply, ← map_one f.mapMatrix, ← map_sub, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [e] at hu
  exact IsLocalHom.map_nonunit _ hu

theorem exists_sol (L : Dom E) (c : Cmp F n L) (hc : ∀ v, IsLift (c v)) (S : F.Lev) [ArtinSoluble.CA.IsCNL (U c S)]
    (𝔓 : Ideal (U c S)) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S) (hπ : Function.Surjective π)
    (hπC : ∀ a, π (MvPowerSeries.C a) = algebraMap L (U c S) a)
    {t : MvPowerSeries (Fin m) L → U c S ⧸ 𝔓} (ht : Smo.Fn ((Ideal.Quotient.mk 𝔓).comp π) (RingHom.ker π) t)
    {x : F.G → Mat n (MvPowerSeries (Fin m) L)} {jj : WildPrime F → Mat n (MvPowerSeries (Fin m) L)}
    {η : TamePrime F → Fin (n + 1) → MvPowerSeries (Fin m) L} (hx : LiftData L c S π x jj η)
    (hψc : ∀ (B : Type) [CommRing B] [Algebra L B] [ArtinSoluble.CA.IsCNL B] (ψ : MvPowerSeries (Fin m) L →ₐ[L] B),
        IsLocalHom (ψ : MvPowerSeries (Fin m) L →+* B) → IsCont B (fun g => (x g).map ψ))
    (u : U c S ⧸ 𝔓) (B : Type) [CommRing B] [Algebra L B] [ArtinSoluble.CA.IsCNL B] [IsLocalHom (algebraMap L B)]
    (q : B →ₐ[L] U c S) (ψ : MvPowerSeries (Fin m) L →ₐ[L] B) (ι : (U c S ⧸ 𝔓) →+ B)
    (hB : IsExt π (Ideal.Quotient.mk 𝔓) t u q ψ ι)
    (hK : Killed S (Base.of ((uSol c S).map (Ideal.Quotient.mk 𝔓))) u (fun g h => (liftProductDefect x g h).map t)
      (fun v g => (wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v g).map t)
      (fun v => (tameChartDefect x η v).map t)) :
    ∃ P : Sol F n B, IsSol S P ∧ P.c = cmpMap (algebraMap L B) c ∧ P.map q = uSol c S := by
  classical
  obtain ⟨k, hkc, hku, hkf, hkw, hke⟩ := hK
  choose mv hmv using hkw
  obtain ⟨hRx, hRη, hRj⟩ := uSol_res L c hc S
  have hsm : ∀ r a, (ψ : MvPowerSeries (Fin m) L →+* B) r * ι a = ι (Ideal.Quotient.mk 𝔓 (π r) * a) := hB.smul
  have hK' : ∀ y, π y = 0 → (ψ : MvPowerSeries (Fin m) L →+* B) y = ι (u * t y) := fun y hy => hB.onK y hy
  have hψC : ∀ a, (ψ : MvPowerSeries (Fin m) L →+* B) (MvPowerSeries.C a) = algebraMap L B a := fun a => ψ.commutes a
  have hq0 : ∀ a, q (ι a) = 0 := fun a => (hB.ker _).2 ⟨a, rfl⟩
  have hπl : IsLocalHom π := Function.Surjective.isLocalHom π hπ
  have hψl : IsLocalHom (ψ : MvPowerSeries (Fin m) L →+* B) :=
    ⟨fun r hr => hπl.map_nonunit r (by rw [← hB.comp r]; exact hr.map q)⟩
  let δ : TamePrime F → Fin (n + 1) → U c S ⧸ 𝔓 := fun v => if h : v.1 ∈ S.primes then Classical.choose (hke v h) else 0
  have hδ : ∀ v : TamePrime F, v.1 ∈ S.primes → u • (tameChartDefect x η v).map t + k (tau v.1) -
      chartLin (((uSol c S).x (frob v.1)).map (Ideal.Quotient.mk 𝔓)) (fun i => Ideal.Quotient.mk 𝔓 ((uSol c S).η v i))
        (δ v) (k (frob v.1)) = 0 := fun v h => by
    simp only [δ, dif_pos h]; exact Classical.choose_spec (hke v h)
  have hδ0 : ∀ v : TamePrime F, v.1 ∉ S.primes → δ v = 0 := fun v h => by simp only [δ, dif_neg h]
  have hxq : ∀ g, ((x g).map ψ + (k g).map ι).map q = (uSol c S).x g := fun g => by
    rw [← hx.x_map]; ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, map_add, hq0, add_zero]
    exact hB.comp _
  have hjq : ∀ v, ((jj v).map ψ + (mv v).map ι).map q = (uSol c S).j v := fun v => by
    rw [← hx.j_map]; ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, map_add, hq0, add_zero]
    exact hB.comp _
  refine ⟨⟨fun g => (x g).map ψ + (k g).map ι, fun v i => ψ (η v i) + ι (δ v i),
    fun v => (jj v).map ψ + (mv v).map ι, cmpMap (algebraMap L B) c⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
  · exact fun g h => mul_lift L c hc S 𝔓 π hx u (ψ : MvPowerSeries (Fin m) L →+* B) ι hsm hK' hB.sq k hkf g h
  · exact cont_sum L c S 𝔓 π hπ u q ψ ι hB (hψc B ψ hψl) hkc
  · intro g
    refine res1_of_map (q : B →+* U c S) ?_
    have := hxq g
    rw [show ((x g).map ψ + (k g).map ι).map (q : B →+* U c S) = ((x g).map ψ + (k g).map ι).map q from rfl, this]
    exact hRx g
  · intro v
    refine ⟨fun g h => ?_, cont_alg L (c v) (hc v).cont, fun g => res1_map_local (algebraMap L B) ((hc v).res g)⟩
    show (c v (g * h)).map _ = (c v g).map _ * (c v h).map _
    rw [(hc v).mul, Matrix.map_mul]
  · intro g hg
    have h1 : x g = 1 := hx.one_off g hg
    have hk1 : k g = k 1 := by simpa using hku 1 g hg
    have hρ1 : ((uSol c S).x 1).map (Ideal.Quotient.mk 𝔓) = 1 := by
      rw [← hx.x_map, hx.one, Matrix.map_map, ← RingHom.coe_comp, ← RingHom.mapMatrix_apply, map_one]
    have ht0 : t 0 = 0 := by simpa using ht.mul 0 0 (RingHom.ker π).zero_mem
    have hF1 : (liftProductDefect x 1 1).map t = 0 := by
      ext i j; simp [liftProductDefect, hx.one, ht0]
    have := hkf 1 1
    change u • (liftProductDefect x 1 1).map t = k (1 * 1) - ((uSol c S).x 1).map (Ideal.Quotient.mk 𝔓) * k 1 -
      k 1 * ((uSol c S).x 1).map (Ideal.Quotient.mk 𝔓) at this
    rw [hF1, smul_zero, hρ1] at this
    simp only [mul_one, one_mul] at this
    have hk0 : k 1 = 0 := by
      have e : k 1 - k 1 - k 1 = -k 1 := by abel
      rw [e] at this
      exact neg_eq_zero.1 this.symm
    show (x g).map ψ + (k g).map ι = 1
    rw [h1, hk1, hk0]
    ext i j
    simp [Matrix.one_apply]
  · exact chart_lift L c hc S 𝔓 π hπC ht hx u (ψ : MvPowerSeries (Fin m) L →+* B) ι hsm hK' hB.sq k hku hkf δ hδ hδ0
  · intro v i hu
    apply hRη v i
    have := hu.map q
    rwa [map_add, hq0, add_zero, hB.comp, hx.η_map] at this
  · intro v hv
    funext i
    simp [hx.η_zero v hv, hδ0 v hv]
  · intro v
    refine res1_of_map (q : B →+* U c S) ?_
    rw [show ((jj v).map ψ + (mv v).map ι).map (q : B →+* U c S) = ((jj v).map ψ + (mv v).map ι).map q from rfl, hjq v]
    exact hRj v
  · intro v g
    exact frame_lift L c hc S 𝔓 π hπC hx u (ψ : MvPowerSeries (Fin m) L →+* B) ι hψC hsm hK' hB.sq k v (mv v) (hmv v) g
  · refine Sol.ext ?_ ?_ ?_ ?_
    · funext g; exact hxq g
    · funext v i
      show q (ψ (η v i) + ι (δ v i)) = _
      rw [map_add, hq0, add_zero, hB.comp, hx.η_map]
    · funext v; exact hjq v
    · funext v g
      ext i j
      simp [cmpMap, Matrix.map_apply, uSol, solOf]
end

end ArtinAllFieldsProofs.CorrectedLiftSolution
