import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RankOneTwistCoordinates
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Polynomial IsLocalRing ArtinAllFieldsProofs.TwoBlockLinking

section
variable {m : ℕ} {R : Type} [CommRing R]

theorem scale_one_left (g : El m R) : scale₃ 1 g = g := El.ext (one_smul _ _) (funext fun j => by simp [scale₃])

theorem scl_map_ringHom {R' : Type} [CommRing R'] (f : R →+* R') (c : R) (g : El m R) : (scale₃ c g).map f = scale₃ (f c) (g.map f) :=
  El.ext (by ext i k; simp [scale₃]) (funext fun j => by simp [scale₃])

theorem card_gt (j : Fin m) : Fintype.card {i : Fin (m + 1) // j.1 < i.1} = m - j.1 := by
  have := Fintype.card_congr (α := {i : Fin (m + 1) // j.1 < i.1}) (β := Fin (m - j.1))
    ⟨fun i => ⟨i.1.1 - j.1 - 1, by omega⟩, fun k => ⟨⟨k.1 + j.1 + 1, by omega⟩, by (try simp) <;> omega⟩,
     fun i => by ext; (try simp) <;> omega, fun k => by ext; (try simp) <;> omega⟩
  simpa using this

theorem minor_smul (t : Fin m → R) (j : Fin m) (c : R) (y : Mat m R) : minor t j (c • y) = c ^ (m - j.1) * minor t j y := by
  have : blk t j (c • y) = c • blk t j y := by ext i k; simp [Gal.blk, toMat_apply]; ring
  rw [minor, minor, this, Matrix.det_smul, card_gt]

theorem a_scale_eq_pow_mul (t : Fin m → R) (c : R) (g : El m R) (j : Fin m) : (scale₃ c g).a t j = c ^ (m - j.1) * g.a t j := by
  simp only [El.a, scale₃, minor_smul]; ring

theorem gmul_scl_scl (t : Fin m → R) (c d : R) (g h : El m R) : groupLaw₂ t (scale₃ c g) (scale₃ d h) = scale₃ (c * d) (groupLaw₂ t g h) := by
  obtain ⟨D, _, _, f, s, hs, rfl, hf, H⟩ := exists_generic t
  obtain ⟨g, rfl⟩ := H g; obtain ⟨h, rfl⟩ := H h; obtain ⟨c, rfl⟩ := hf c; obtain ⟨d, rfl⟩ := hf d
  rw [← scl_map_ringHom, ← scl_map_ringHom, ← map_groupMul, ← map_mul, ← map_groupMul, ← scl_map_ringHom]
  congr 1
  refine El.ext_a s hs ?_ fun j => ?_
  · simp only [scale₃, groupMul_y_eq_algebraMul, smul_orderMul, orderMul_smul, smul_smul, mul_comm]
  · simp only [a_groupMul, a_scale_eq_pow_mul, mul_pow]; ring

theorem gmul_y_zero_zero (t : Fin 0 → R) (g h : El 0 R) : (groupLaw₂ t g h).y 0 0 = g.y 0 0 * h.y 0 0 := by
  simp [groupMul_y_eq_algebraMul, orderMul_apply]
end

section
variable {m : ℕ} {R : Type} [CommRing R]

theorem poly_natDegree (η : Fin (m + 1) → R) : (poly η).natDegree ≤ m := by
  unfold poly
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem poly_of_coeff (G : R[X]) (h : G.natDegree ≤ m) : poly (fun i : Fin (m + 1) => G.coeff i) = G := by
  ext k
  simp only [poly, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k < m + 1
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun b _ hb => if_neg fun e => hb (Fin.ext e.symm)) (by simp)]; simp
  · rw [Finset.sum_eq_zero fun b _ => if_neg (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem poly_twChartBy (a b : R) (η : Fin (m + 1) → R) :
    poly (twChartBy a b η) = C b * (1 + (poly η).comp (C a * (X + 1) - 1)) - 1 := by
  unfold twChartBy
  refine poly_of_coeff _ ?_
  have h1 : (C a * (X + 1) - 1 : R[X]).natDegree ≤ 1 := by compute_degree
  have h2 : ((poly η).comp (C a * (X + 1) - 1)).natDegree ≤ m :=
    natDegree_comp_le.trans ((Nat.mul_le_mul (poly_natDegree η) h1).trans (by simp))
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans
    (max_le (by simp) h2))) (by simp))

theorem orderPolyShift_eq (t : Fin m → R) (η : Fin (m + 1) → R) (y : Mat m R) :
    orderPolyShift t η y = (Ot.of t).symm (aeval (Ot.of t (y - 1)) (poly η)) := by
  rw [orderPolyShift, poly, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul]
  rfl

theorem chart_tw (t : Fin m → R) (η : Fin (m + 1) → R) (Y : Mat m R) (a b c : R) (h : a * c = 1) :
    b • (1 + orderPolyShift t η Y) = 1 + orderPolyShift t (twChartBy a b η) (c • Y) := by
  have hY : aeval (Ot.of t (c • Y - 1)) (C a * (X + 1) - 1) = Ot.of t (Y - 1) := by
    rw [map_sub, map_mul, aeval_C, map_add, aeval_X, map_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      ← Ot.of_one, ← map_add, sub_add_cancel, ← map_smul, smul_smul, h, one_smul, ← map_sub]
  apply (Ot.of t).injective
  rw [orderPolyShift_eq, orderPolyShift_eq, poly_twChartBy, map_smul, map_add, map_add, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, Ot.of_one, ← hY, ← aeval_comp]
  simp only [map_sub, map_mul, aeval_C, map_add, map_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  abel
end

section
variable {B G : Type} [CommRing B] [IsLocalRing B] [TopologicalSpace G]

theorem isCont_const' (c : B) : IsCont B fun _ : G => c :=
  isCont_self_iff.2 fun _ _ => .of_forall fun _ => by simp

theorem isCont_add' {f g : G → B} (hf : IsCont B f) (hg : IsCont B g) : IsCont B fun x => f x + g x := by
  rw [isCont_self_iff] at *
  intro k x
  filter_upwards [hf k x, hg k x] with y a b
  rw [add_sub_add_comm]; exact add_mem a b

theorem isCont_mul' {f g : G → B} (hf : IsCont B f) (hg : IsCont B g) : IsCont B fun x => f x * g x := by
  rw [isCont_self_iff] at *
  intro k x
  filter_upwards [hf k x, hg k x] with y a b
  have e : f y * g y - f x * g x = f y * (g y - g x) + (f y - f x) * g x := by ring
  rw [e]; exact add_mem (Ideal.mul_mem_left _ _ b) (Ideal.mul_mem_right _ _ a)

theorem isCont_pow' {f : G → B} (hf : IsCont B f) (k : ℕ) : IsCont B fun x => f x ^ k := by
  induction k with
  | zero => simpa using isCont_const' (G := G) (1 : B)
  | succ k ih => simpa [pow_succ] using isCont_mul' ih hf
end

section
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {m : ℕ} {B : Type} [CommRing B] [IsLocalRing B]

omit [IsLocalRing B] in
theorem twBy_toLoc (P : Sol F m B) (Q : Sol F 0 B) (hδ : ∀ v g, Q.δ v g 0 = 1) (hc : ∀ v g, Q.c v g = 1) :
    (twBy P Q).toLoc = P.toLoc := by
  obtain ⟨⟨⟨w, δ⟩, t, c⟩, x, η, j⟩ := P
  simp [twBy, hδ, hc, scale_one_left]

theorem isSol_twBy {P : Sol F m B} {Q : Sol F 0 B} (hP : IsSol S P) (hQ : IsSol S Q) (hδ : ∀ v g, Q.δ v g 0 = 1)
    (hc : ∀ v g, Q.c v g = 1) (hu : ∀ g, IsUnit ((Q.x g).y 0 0)) : IsSol S (twBy P Q) := by
  have hL := twBy_toLoc P Q hδ hc
  have χmul : ∀ g h, (Q.x (g * h)).y 0 0 = (Q.x g).y 0 0 * (Q.x h).y 0 0 := fun g h => by
    rw [hQ.rep.mul, gmul_y_zero_zero]
  have χunr : ∀ g ∈ inertiaOff F.G S.set, (Q.x g).y 0 0 = 1 := fun g hg => by simp [hQ.unr g hg]
  refine { toIsLoc := ?_, rep := ?_, unr := ?_, chart := ?_, η_zero := ?_, frame := ?_ }
  · rw [hL]; exact hP.toIsLoc
  · refine ⟨?_, fun g h => ?_, fun a => ?_⟩
    · show scale₃ _ (P.x 1) = 1
      rw [hQ.rep.one, hP.rep.one]; simpa using scale_one_left (1 : El m B)
    · show scale₃ _ (P.x (g * h)) = groupLaw₂ P.t (scale₃ _ (P.x g)) (scale₃ _ (P.x h))
      rw [gmul_scl_scl, χmul, hP.rep.mul]
    · have u := hQ.rep.cont (.y 0 0)
      have v := hP.rep.cont a
      cases a with
      | y i k =>
        have e : (fun g => (ElementCoordinate.y i k).val ((twBy P Q).x g)) = fun g =>
            ((ElementCoordinate.y 0 0).val (Q.x g) + 1) * ((ElementCoordinate.y i k).val (P.x g) + (1 : Mat m B) i k) + -(1 : Mat m B) i k := by
          funext g; simp [ElementCoordinate.val, twBy, scale₃, sub_eq_add_neg]
        rw [e]
        exact isCont_add' (isCont_mul' (isCont_add' u (isCont_const' _)) (isCont_add' v (isCont_const' _))) (isCont_const' _)
      | e j =>
        have e : (fun g => (ElementCoordinate.e j).val ((twBy P Q).x g)) = fun g =>
            ((ElementCoordinate.y 0 0).val (Q.x g) + 1) ^ (m - j.1) * (ElementCoordinate.e j).val (P.x g) := by
          funext g; simp [ElementCoordinate.val, twBy, scale₃]
        rw [e]
        exact isCont_mul' (isCont_pow' (isCont_add' u (isCont_const' _)) _) v
  · intro g hg
    show scale₃ _ (P.x g) = 1
    rw [χunr g hg, hP.unr g hg, scale_one_left]
  · intro v
    show (scale₃ _ (P.x (tau v.1))).y = 1 + orderPolyShift P.t (twChartBy _ _ (P.η v)) (scale₃ _ (P.x (frob v.1))).y
    have sy : ∀ (c : B) (g : El m B), (scale₃ c g).y = c • g.y := fun _ _ => rfl
    simp only [sy]
    rw [hP.chart v]
    exact chart_tw _ _ _ _ _ _ (Ring.inverse_mul_cancel _ (hu _))
  · intro v hv
    show twChartBy _ _ (P.η v) = 0
    rw [hP.η_zero v hv, χunr _ ⟨v.1.place, mt S.mem_primes.2 hv, (isTau_tau v.2).1.1.1⟩]
    funext i
    simp [twChartBy, poly]
  · intro v g
    show groupLaw₂ P.t (scale₃ _ (P.x g)) (scale₃ _ (P.j v)) = groupLaw₂ P.t (scale₃ _ (P.j v)) (scale₃ _ (P.c v g))
    rw [gmul_scl_scl, gmul_scl_scl, hP.frame v g]
    congr 1
    have := congrArg (fun x : El 0 B => x.y 0 0) (hQ.frame v g)
    simpa only [gmul_y_zero_zero, hc, El.one_y, Matrix.one_apply_eq] using this
end

end ArtinAllFieldsProofs.RankOneTwistCoordinates
