import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.TangentVectors
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.DetectingPrimes
noncomputable section
namespace ArtinAllFields.EF.Sh.RegularPoints
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {O B k : Type} [CommRing O] [IsScal p O] [CommRing B] [IsCNL B]
  [Algebra O B] [Field k] [CharP k p] [Algebra B k] [IsFractionRing B k] {P : Sol D.K n B}
open Gal.Det

def KillsSq (Q : GPt D.K n k) (θ : D.K.G → k) : Prop := ∀ u u' : D.K.ε.ker →₀ k, (u.sum fun g c => c • (Q.x g).y) = 0 →
  (u'.sum fun g c => c • (Q.x g).y) = 0 → (u.sum fun g c => u'.sum fun g' c' => c * c' * θ (g * g')) = 0

theorem far_cocycle {X : D.K.G →* MatrixVectorAlgebra n k} (cx : IsCont B X) (unr : ∀ g ∈ inertiaOff D.K.G S.set, X g = 1) (pX : ProP S X) {Q : GPt D.K n k}
    (eQ : ∀ g, (Q.x g).y = (X g).y) (sep : ∀ v : D.K.Prime, v.place ∈ A.set → Function.Injective fun i => Q.χ i (frob v))
    {θ} (hθ : IsCls S B θ) (pθ : ProP S θ) (no : ¬ KillsSq Q θ) : ∀ᶠ T in far A, S ≤ T → ∃ H M η, IsFlow S T B X H M η ∧ ∃ c : D.K.Prime → k,
      (∀ w ∉ S.primes, (H (tau w)).y = c w • (X (frob w)).y) ∧ ∑ w ∈ T.primes \ S.primes, c w * θ (frob w) = 1 := by
  obtain ⟨a⟩ := nonempty_adj (CharP.cast_eq_zero k p) cx unr
  have co := a.isCo cx
  have pD (y c) : ProP S fun g => a.D g y c := fun x m g => by
    have z (c) : ProP S fun g => a.D g y (X g⁻¹ * c) :=
      proP_of_diff (A := B) (by
        simp only [a.D_apply, ← mul_assoc, ← map_mul, mul_inv_cancel]
        exact IsCont.sum _ fun i _ => (IsCont.const _).mul (IsContCocycle.cont y.2 |>.apply i))
        (fun x g => a.D x y (X x⁻¹ * X g⁻¹ * c * X g)) (fun g x => by simp only [(co y).mul, ← mul_assoc, ← map_mul, mul_inv_rev, mul_inv_cancel, one_mul])
        (fun x m => by simp [(co y).unr x m]) fun _ x m g => by simp only [pX x m g, pX.inv x m g]
    have one (c) : a.D 1 y c = 0 := by simpa using (co y).mul 1 1 c
    replace z (c) : a.D x y c = 0 := by simpa [one, pX.inv.one m] using (z c).one m
    simp [(co y).mul, z, pX.one m]
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : D.K.G → a.Z × k →ₗ[k] k, ∀ g y, Θ g y = a.D g y.1 1 + y.2 * θ g :=
    ⟨fun g => .coprod ((a.D g).flip 1) (.mulRight k (θ g)), fun _ _ => rfl⟩
  have cls (y) : IsCls S B fun g => Θ g y := by
    have c := (co y.1).isCls unr (c := 1) (by simp)
    simp only [hΘ]
    exact ⟨c.cont.add ((IsCont.const _).mul hθ.cont), fun g h => by simp only [c.conj g h, hθ.conj g h], fun g h m => by simp only [c.unr g h m, hθ.unr g h m]⟩
  have key (y) (e1 : ∀ g, D.K.ε g = 1 → Θ g y = 0) (ez : ∀ j g, D.K.ε g = 1 → a.D g y.1 (.z j) = 0) : y.2 = 0 := by
    have K (u : D.K.ε.ker →₀ k) (h : (u.sum fun g c => c • (Q.x g).y) = 0) (g : D.K.ε.ker) : ∑ x ∈ u.support, u x * a.D g y.1 (X x) = 0 := by
      simp only [eQ] at h
      simpa using MatrixVectorAlgebra.mem_of_z (W := LinearMap.ker (a.D g y.1)) (fun j => ez j g g.2) (a := ∑ x ∈ u.support, u x • X x) ((MatrixVectorAlgebra.sum_y ..).trans h)
    refine by_contra fun ne => no fun u u' h h' => (mul_eq_zero_iff_left ne).1 ?_
    have E (g g' : D.K.ε.ker) : y.2 * (u g * u' g' * θ (g * g')) = -u g * (u' g' * a.D g y.1 (X g')) + -u' g' * (u g * a.D g' y.1 (X g)) := by
      have := e1 (g * g') (g * g').2
      rw [hΘ, (co y.1).mul, mul_one, one_mul] at this
      linear_combination u g * u' g' * this
    simp only [Finsupp.sum, Finset.mul_sum, E]
    simp only [Finsupp.sum, Finset.sum_add_distrib, ← Finset.mul_sum, K u' h', mul_zero, zero_add]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, K u h, mul_zero, Finset.sum_const_zero]
  filter_upwards [far_isLevel, (detects_far A).cls Θ cls fun y x m g => by simp only [hΘ, pD _ _ x m g, pθ x m g], eventually_all.2 fun j : Fin n =>
    (detects_far A).cls (fun g => (a.D g).flip (.z j)) (fun y => (co y).isCls unr (MatrixVectorAlgebra.central (a := .z j) rfl)) fun y => pD y (.z j)] with T lev e1 ez l
  have mem {w} (m : w ∈ T.primes \ S.primes) : w.place ∈ A.set :=
    (lev.1.mem _ (T.mem_primes.1 (Finset.mem_sdiff.1 m).1)).resolve_left fun h => (Finset.mem_sdiff.1 m).2 (Wild.mem h S)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : D.K.Prime → k × (Fin n → k) →ₗ[k] a.Z × k →ₗ[k] k, ∀ w u y, Φ w u y = u.1 * Θ (frob w) y + a.D (frob w) y.1 (.mk 0 u.2) :=
    ⟨fun w => .coprod (.toSpanSingleton _ _ (Θ (frob w))) ((a.D (frob w)).flip.compl₁₂ (MatrixVectorAlgebra.equiv.toLinearMap ∘ₗ .inr _ _ _) (.fst _ _ _)), fun _ _ _ => rfl⟩
  obtain ⟨u, u0, u1⟩ := exists_solution (T.primes \ S.primes) Φ (.snd _ _ _) fun y H =>
    key y (e1 y fun w m => by simpa [hΦ, show MatrixVectorAlgebra.mk 0 0 = (0 : MatrixVectorAlgebra n k) from rfl] using H w m (1, 0))
      fun j => ez j y.1 fun w m => by simpa [hΦ, MatrixVectorAlgebra.z] using H w m (0, Pi.single j 1)
  obtain ⟨H, tan, hM, hτ⟩ := a.exists_tan cx unr l (fun w m => fresh_of_mem (mem m) (Finset.mem_sdiff.1 m).2) (fun w => (u w).1 • 1 + .mk 0 (u w).2)
    (fun w c => by simp [mul_add, add_mul, MatrixVectorAlgebra.central (a := .mk 0 (u w).2) rfl c]) fun y => by simpa [hΦ, hΘ] using u1 (y, 0)
  have τ (w) (m : w ∉ S.primes) : (H (tau w)).y = (u w).1 • (X (frob w)).y := by
    by_cases c : w ∈ T.primes
    · simp [hτ w (by simp [c, m]), orderMul_smul]
    · simp [u0 w (by simp [c]), tan.unr _ (tau_unr c)]
  choose! M hM using hM
  choose! η hη using fun w m => exists_poly (X (frob w)) 1 (by simpa only [pow_one, GPt.χ, eQ] using sep w (mem m))
  refine ⟨H, M, fun w => (u w).1 • η w, ⟨tan.mul, tan.cont, tan.unr, hM, fun w m => by simp [u0 w m], fun w m => ?_⟩, _, τ, by simpa [hΦ, hΘ] using u1 (0, 1)⟩
  rw [τ w m, ← MatrixVectorAlgebra.poly_y]
  by_cases c : w ∈ T.primes \ S.primes
  · conv_lhs => rw [← hη w c]
    simp [MatrixVectorAlgebra.poly, Finset.smul_sum, mul_smul]
  · simp [MatrixVectorAlgebra.poly, u0 w c]

theorem far_flow (f : 𝒰 O D.K n →ₐ[O] B) [IsLocalHom f] (eP : (uS O D.K n).map f = P) (hP : IsSol S P) (t : P.t = 0)
    (pP : ∀ x : D.K.G, ↑x ∈ EisensteinLadder.pKer S → P.x x = 1) {Q} (eQ : (gp P).map (algebraMap B k) = Q)
    (sep : ∀ v : D.K.Prime, v.place ∈ A.set → Function.Injective fun i => Q.χ i (frob v)) {θ} (hθ : IsCls S B θ) (pθ : ProP S θ) (no : ¬ KillsSq Q θ) :
    ∀ᶠ T in far A, S ≤ T → ∃ d ∈ Tan f (sols O n T), (∀ a, d (toLoc O D.K n a) = 0) ∧
      (∀ v ∈ S.primes, ∀ i, d ((gp (uS O D.K n)).η v i) = 0 ∧ ∀ g ∈ Dec v, d ((gp (uS O D.K n)).χ i g) = 0) ∧ ∃ c : D.K.Prime → k,
      (∀ w ∉ S.primes, ∀ i, algebraMap B k (d ((gp (uS O D.K n)).χ i (tau w))) = c w * Q.χ i (frob w)) ∧ ∑ w ∈ T.primes \ S.primes, c w * θ (frob w) ≠ 0 := by
  obtain ⟨X, cx, el, one⟩ := exists_rep hP t
  obtain ⟨ι, hι⟩ := exists_lgMap (n := n) (B := B) (k := k)
  obtain ⟨X', hX⟩ : ∃ X' : D.K.G →* MatrixVectorAlgebra n k, ⇑X' = fun g => ι (X g) := ⟨.comp ι X, rfl⟩
  have ey (g) : (Q.x g).y = (X' g).y := by simp [← eQ, gp, ← el, hX, hι]
  filter_upwards [far_cocycle (X := X') (hX ▸ cx.map ι.toLinearMap) (fun g m => by simp [hX, one g (hP.unr g m)])
    (fun x m g => by simp [hX, one x (pP x m)]) ey sep hθ pθ no] with T h l
  obtain ⟨H₀, _, _, fl, c, τ, sum⟩ := h l
  simp only [hX, hι] at fl
  obtain ⟨u, ne, H, M, η, fl, eH⟩ := fl.clear
  obtain ⟨d, hd, loc, dx, dη⟩ := fl.exists_tan f eP hP t l cx el fun g m => one g (hP.unr g m)
  refine ⟨d, hd, loc, fun v m i => ⟨?_, fun g hg => (dx g i).trans ?_⟩, fun w => algebraMap B k u * c w, fun w m i => ?_, ?_⟩
  · by_cases w : Wild v <;> simp [gp, w, dη, fl.zero v (by simp [m])]
  · simp [fl.old v m g hg, Gal.Det.triangularAlgebraMul_zero_apply_diag, mul_comm]
  · have : algebraMap B k ((H (tau w)).y i i) = u • (c w * (X' (frob w)).y i i) := by simpa [τ w m] using congrArg (·.y i i) (eH (tau w))
    simp only [GPt.χ, gp, dx, this, ey, Algebra.smul_def, mul_assoc]
  · simpa [mul_assoc, ← Finset.mul_sum, sum] using ne

end ArtinAllFields.EF.Sh.RegularPoints
