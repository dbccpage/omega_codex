import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ObstructionCocycle.TameTriviality
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CorrectedLiftSolution
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

section lin
variable {R D : Type} [CommRing R] [CommRing D] {φ : R →+* D} {K : Ideal R} {t : R → D}

theorem t_zero (ht : Smo.Fn φ K t) : t 0 = 0 := by
  have := ht.mul 0 0 K.zero_mem
  simpa using this

theorem t_sub (ht : Smo.Fn φ K t) {a b : R} (ha : a ∈ K) (hb : b ∈ K) : t (a - b) = t a - t b := by
  have := ht.add (a - b) (K.sub_mem ha hb) b hb
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem t_sum (ht : Smo.Fn φ K t) {ι : Type} (s : Finset ι) (a : ι → R) (ha : ∀ i ∈ s, a i ∈ K) :
    t (∑ i ∈ s, a i) = ∑ i ∈ s, t (a i) := by
  classical
  revert ha
  refine Finset.induction_on s ?_ ?_
  · intro _; simp only [Finset.sum_empty]; exact t_zero ht
  · intro i s hi ih ha
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ht.add _ (ha i (Finset.mem_insert_self i s)) _ (K.sum_mem fun j hj => ha j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => ha j (Finset.mem_insert_of_mem hj)]

variable {n : ℕ}

theorem mem_mul_left {M : Mat n R} (N : Mat n R) (hM : ∀ i k, M i k ∈ K) : ∀ i k, (M * N) i k ∈ K := by
  intro i k
  rw [Matrix.mul_apply]
  exact K.sum_mem fun j _ => K.mul_mem_right _ (hM i j)

theorem mem_mul_right (N : Mat n R) {M : Mat n R} (hM : ∀ i k, M i k ∈ K) : ∀ i k, (N * M) i k ∈ K := by
  intro i k
  rw [Matrix.mul_apply]
  exact K.sum_mem fun j _ => K.mul_mem_left _ (hM j k)

theorem matrix_map_mul_of_left_mem (ht : Smo.Fn φ K t) {M : Mat n R} (N : Mat n R) (hM : ∀ i k, M i k ∈ K) :
    (M * N).map t = M.map t * N.map φ := by
  ext i k
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [t_sum ht _ _ (fun j _ => K.mul_mem_right _ (hM i j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, ht.mul _ _ (hM i j), mul_comm]

theorem matrix_map_mul_of_right_mem (ht : Smo.Fn φ K t) (N : Mat n R) {M : Mat n R} (hM : ∀ i k, M i k ∈ K) :
    (N * M).map t = N.map φ * M.map t := by
  ext i k
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [t_sum ht _ _ (fun j _ => K.mul_mem_left _ (hM j k))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ht.mul _ _ (hM j k)]

theorem matrix_map_add_of_mem (ht : Smo.Fn φ K t) {M M' : Mat n R} (hM : ∀ i k, M i k ∈ K) (hM' : ∀ i k, M' i k ∈ K) :
    (M + M').map t = M.map t + M'.map t := by
  ext i k
  simp only [Matrix.map_apply, Matrix.add_apply]
  exact ht.add _ (hM i k) _ (hM' i k)

theorem matrix_map_sub_of_mem (ht : Smo.Fn φ K t) {M M' : Mat n R} (hM : ∀ i k, M i k ∈ K) (hM' : ∀ i k, M' i k ∈ K) :
    (M - M').map t = M.map t - M'.map t := by
  ext i k
  simp only [Matrix.map_apply, Matrix.sub_apply]
  exact t_sub ht (hM i k) (hM' i k)

theorem mem_of_map {R' : Type} [CommRing R'] {π : R →+* R'} {M : Mat n R} (h : M.map π = 0) :
    ∀ i k, M i k ∈ RingHom.ker π := by
  intro i k
  rw [RingHom.mem_ker]
  have := congrFun (congrFun h i) k
  simpa using this
end lin

theorem isObs {D : Setting p} {j : ℕ} {y : Arc p n} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hN : ¬ p ∣ n + 1)
    (hj : 0 < j) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) (hS : S₀.1 ≤ S) (hSA : D.IsLevel A.set S) (hg : Good S₀.1 S y) (hl : S.L1) (L : Dom E) (c : Cmp D.K n L)
    (hc : ∀ v, IsLift (c v)) (hd : DetTrivialOnTorsion c) [ArtinSoluble.CA.IsCNL (U c S)] (f : U c S →+* Kb p) (hf : IsPowerSeriesPoint y (uSol c S) f)
    (hm : ∀ a ∈ maximalIdeal L, f (algebraMap L (U c S) a) = 0) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S)
    (hπ : Function.Surjective π) (hπC : ∀ a, π (MvPowerSeries.C a) = algebraMap L (U c S) a)
    {t : MvPowerSeries (Fin m) L → U c S ⧸ RingHom.ker f}
    (ht : Smo.Fn ((Ideal.Quotient.mk (RingHom.ker f)).comp π) (RingHom.ker π) t)
    {x : D.K.G → Mat n (MvPowerSeries (Fin m) L)} {jj : WildPrime D.K → Mat n (MvPowerSeries (Fin m) L)}
    {η : TamePrime D.K → Fin (n + 1) → MvPowerSeries (Fin m) L} (hx : LiftData L c S π x jj η)
    (hxc : IsCont (MvPowerSeries (Fin m) L) x)
    (hcont : IsCont (U c S ⧸ RingHom.ker f) (fun gh : D.K.G × D.K.G => (liftProductDefect x gh.1 gh.2).map t))
    (hcontW : ∀ v : WildPrime D.K, IsCont (U c S ⧸ RingHom.ker f) fun g : Dec v.1 =>
      (wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g).map t) :
    IsLiftObstruction S (Base.of ((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f)))) (fun g h => (liftProductDefect x g h).map t)
      (fun v g => (wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v g).map t)
      (fun v => (tameChartDefect x η v).map t) := by
  classical
  obtain ⟨hUm, hUu, hUf⟩ := uSol_alg L c hc S
  have mm : ∀ M : Mat n (MvPowerSeries (Fin m) L), M.map ((Ideal.Quotient.mk (RingHom.ker f)).comp π) =
      (M.map π).map (Ideal.Quotient.mk (RingHom.ker f)) := fun M => by rw [Matrix.map_map]; rfl
  have hρ : ∀ g, (x g).map ((Ideal.Quotient.mk (RingHom.ker f)).comp π) =
      ((uSol c S).x g).map (Ideal.Quotient.mk (RingHom.ker f)) := fun g => by rw [mm, hx.x_map]
  have hF : ∀ g h, ∀ i k, liftProductDefect x g h i k ∈ RingHom.ker π := fun g h => mem_of_map (by
    rw [← RingHom.mapMatrix_apply, liftProductDefect, map_sub, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, hx.x_map, hx.x_map, hx.x_map, ← hUm, sub_self])
  have hxu : ∀ a, ∀ u ∈ inertiaOff D.K.G S.set, (uSol c S).x (a * u) = (uSol c S).x a := fun a u hu => by
    rw [hUm, hUu u hu, mul_one]
  refine ⟨hcont, hcontW, ?_, ?_, ?_, ?_, ?_⟩
  · intro h a u hu
    show (liftProductDefect x (a * u) h).map t = (liftProductDefect x a h).map t
    have e1 : x (a * u) = x a := by simpa using hx.unr a 1 u hu
    have e2 : x (a * u * h) = x (a * h) := hx.unr a h u hu
    simp only [liftProductDefect, e1, e2]
  · intro g a u hu
    show (liftProductDefect x g (a * u)).map t = (liftProductDefect x g a).map t
    have e1 : x (a * u) = x a := by simpa using hx.unr a 1 u hu
    have e2 : x (g * (a * u)) = x (g * a) := by simpa [mul_assoc] using hx.unr (g * a) 1 u hu
    simp only [liftProductDefect, e1, e2]
  · intro g h l
    have key : liftProductDefect x (g * h) l + liftProductDefect x g h * x l = x g * liftProductDefect x h l + liftProductDefect x g (h * l) := by
      simp only [liftProductDefect, mul_assoc, sub_mul, mul_sub]; abel
    have : (liftProductDefect x (g * h) l + liftProductDefect x g h * x l).map t = (x g * liftProductDefect x h l + liftProductDefect x g (h * l)).map t := by rw [key]
    rw [matrix_map_add_of_mem ht (hF _ _) (mem_mul_left _ (hF _ _)), matrix_map_mul_of_left_mem ht _ (hF _ _),
      matrix_map_add_of_mem ht (mem_mul_right _ (hF _ _)) (hF _ _), matrix_map_mul_of_right_mem ht _ (hF _ _), hρ, hρ] at this
    exact this
  · intro v g h
    have hcC : ∀ M : Mat n L, (M.map (MvPowerSeries.C (σ := Fin m) (R := L))).map π = M.map (algebraMap L (U c S)) :=
      fun M => by ext i k; simp only [Matrix.map_apply, hπC]
    have hC : ∀ g : Dec v.1, wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g =
        x ↑g * jj v - jj v * ((c v g).map (MvPowerSeries.C (σ := Fin m) (R := L))) := fun g => by
      simp only [wildFrameDefect, dif_pos g.2, cmpMap]
    have hW : ∀ g : Dec v.1, ∀ i k, wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g i k ∈ RingHom.ker π :=
      fun g => mem_of_map (by
        rw [hC, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
          RingHom.mapMatrix_apply, hx.x_map, hx.j_map, hcC, hUf v g]
        exact sub_self _)
    have key : wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑(g * h) =
        x ↑g * wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑h +
        wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g * (c v h).map (MvPowerSeries.C (σ := Fin m) (R := L)) -
        liftProductDefect x ↑g ↑h * jj v := by
      rw [hC, hC, hC, liftProductDefect, (hc v).mul g h, Matrix.map_mul, Subgroup.coe_mul]
      simp only [mul_sub, sub_mul, mul_assoc]; abel
    have hsum : ∀ i k, (x ↑g * wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑h +
        wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v ↑g * (c v h).map (MvPowerSeries.C (σ := Fin m) (R := L))) i k ∈
        RingHom.ker π := fun i k => by
      rw [Matrix.add_apply]; exact (RingHom.ker π).add_mem (mem_mul_right _ (hW h) i k) (mem_mul_left _ (hW g) i k)
    have := congrArg (fun M => Matrix.map M t) key
    rw [matrix_map_sub_of_mem ht hsum (mem_mul_left _ (hF _ _)), matrix_map_add_of_mem ht (mem_mul_right _ (hW h)) (mem_mul_left _ (hW g)),
      matrix_map_mul_of_right_mem ht _ (hW h), matrix_map_mul_of_left_mem ht _ (hW g), matrix_map_mul_of_left_mem ht _ (hF _ _), hρ] at this
    have hcb : ((c v h).map (MvPowerSeries.C (σ := Fin m) (R := L))).map ((Ideal.Quotient.mk (RingHom.ker f)).comp π) =
        ((uSol c S).c v h).map (Ideal.Quotient.mk (RingHom.ker f)) := by rw [mm, hcC]; rfl
    have hjb : (jj v).map ((Ideal.Quotient.mk (RingHom.ker f)).comp π) = ((uSol c S).j v).map (Ideal.Quotient.mk (RingHom.ker f)) := by
      rw [mm, hx.j_map]
    rw [hcb, hjb] at this
    show (wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v (↑g * ↑h)).map t = _
    rw [← Subgroup.coe_mul]
    exact this
  · intro v hv
    exact tame S₀ hN hj hy hS hSA hg hl L c hc hd f hf hm π hπ hπC ht hx hxc v hv
