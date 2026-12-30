import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NoPoleAtZeros
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.EF.BlockStep₂
variable {p h : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O k : Type} [CommRing O] [CA.IsCNL O] [PComplete p O] [Field k]
  [IsDomain O] [Algebra O k] [IsFractionRing O k]

section eulerMeasAux
variable {B G H : Type} [CommRing B] [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [TotallyDisconnectedSpace H]

def eulerMeasInt (l : LocallyConstant G ℤ) : Iwasawa B G →ₗ[B] B where
  toFun y := integral y l
  map_add' y z := by
    obtain ⟨U, hU⟩ := Integral.exists_inv l
    simp only [integral_eq hU, map_add]
  map_smul' b y := by
    change integral (b • y) l = b • integral y l
    rw [Algebra.smul_def, smul_eq_mul]
    exact integral_map (AddMonoidHom.mulLeft b) (fun U g => coeff_proj_algebraMap_mul b y U g) l

theorem eulerMeasInt_apply (l : LocallyConstant G ℤ) (y : Iwasawa B G) : eulerMeasInt l y = integral y l := rfl

theorem eulerMeas_integral_of_mul (l : LocallyConstant G ℤ) (g : G) (y : Iwasawa B G) :
    integral (of B g * y) l = integral y (Integral.shift l g) := by
  obtain ⟨U, hU⟩ := Integral.exists_inv l
  rw [integral_mul hU, proj_of, Integral.lev_single', mul_one]
  exact congrArg _ (LocallyConstant.ext fun t => hU (_ * t) (g * t) (by simp))

theorem eulerMeas_integral_push (φ : G →ₜ* H) (y : Iwasawa B G) (l : LocallyConstant H ℤ) :
    integral (push B φ y) l = integral y (l.comap (φ : C(G, H))) := by
  obtain ⟨V, hV⟩ := Integral.exists_inv l
  have hU : Integral.Inv (V.comap φ.toMonoidHom φ.continuous) (l.comap (φ : C(G, H))) := by
    intro g g' e
    rw [QuotientGroup.eq] at e
    simp only [LocallyConstant.coe_comap, Function.comp_apply]
    exact hV _ _ (QuotientGroup.eq.2 (by simpa using e))
  rw [integral_eq hV, integral_eq hU, proj_push φ _ V (mem_of_mem_comap φ V)]
  induction proj (V.comap φ.toMonoidHom φ.continuous) y using Level.induction with
  | single g a => rw [levelMap_single, Integral.lev_single hV, Integral.lev_single hU]; simp
  | add x y hx hy => simp only [map_add, hx, hy]

end eulerMeasAux

theorem euler_meas {Z : ZetaOperators h F O} {ℋ : Set (Matrix (Fin h) (Fin h) k)}
    (hℋ : ∀ T, IsDeepModulus S T → ∀ w ∉ T, IsDeepModulus S (T.add w) → ∀ φ : F.G, w.IsFrob F.G φ → ∃ (n : ℕ) (a : Fin (n + 1) → ℋ), (a 0).1 = 1 ∧
        ∀ (l : LocallyConstant (ClassGroupModTorsion (T.add w)) ℤ) (l' : Fin (n + 1) → LocallyConstant (ClassGroupModTorsion T) ℤ), (∀ i g, l' i (toG _ g) = l (toG _ (g * φ ^ i.1))) →
          Z.at_ (algebraMap O k) l = ∑ i, (a i).1 * Z.at_ (algebraMap O k) (l' i))
    {T : F.Lev} (hT : IsDeepModulus S T) {w : Place p} (hw : w ∉ T) (hTw : IsDeepModulus S (T.add w)) {φ : F.G} (fr : w.IsFrob F.G φ)
    {π : ClassGroupModTorsion (T.add w) →ₜ* ClassGroupModTorsion T} (hπ : ∀ g, π (toG _ g) = toG T g) :
    ∃ (n : ℕ) (a : Fin (n + 1) → ℋ), (a 0).1 = 1 ∧ ∀ (A : Type) [CommRing A] (j : k →+* A) (x : Iwasawa O (ClassGroupModTorsion T) →+* A),
      (∀ a, x (algebraMap O _ a) = j (algebraMap O k a)) →
        (Z (T.add w)).map (fun y => x (push O π y)) = (∑ i, x (of O (toG T φ)) ^ i.1 • (a i).1.map j) * (Z T).map x := by
  classical
  obtain ⟨n, a, ha0, hrel⟩ := hℋ T hT w hw hTw φ fr
  refine ⟨n, a, ha0, ?_⟩
  intro A _ j x hx
  have key : ∀ (l₀ : LocallyConstant (ClassGroupModTorsion T) ℤ) (r c : Fin h),
      algebraMap O k (integral (push O π (Z (T.add w) r c)) l₀) =
        ∑ i, ∑ m, (a i).1 r m * algebraMap O k (integral (of O (toG T φ) ^ i.1 * Z T m c) l₀) := by
    intro l₀ r c
    have h1 := hrel (l₀.comap (π : C(_, _))) (fun i => Integral.shift l₀ (toG T φ ^ i.1)) (by
      intro i g
      change l₀ (toG T φ ^ i.1 * toG T g) = l₀ (π (toG _ (g * φ ^ i.1)))
      rw [hπ, map_mul (toG T), map_pow (toG T), mul_comm])
    have h2 := congrFun (congrFun h1 r) c
    simp only [ZetaOperators.at_, Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply] at h2
    rw [eulerMeas_integral_push, h2]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    rw [← map_pow (of O) (toG T φ), eulerMeas_integral_of_mul]
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
    (Finset.univ.image fun t : Fin (n + 1) × Fin h × Fin h => (a t.1).1 t.2.1 t.2.2)
  have ha : ∀ i r m, ∃ y : O, algebraMap O k y = (d : O) • (a i).1 r m := fun i r m =>
    RingHom.mem_rangeS.1 (hd _ (Finset.mem_image.2 ⟨(i, r, m), Finset.mem_univ _, rfl⟩))
  choose a' ha' using ha
  have hD : algebraMap O k (d : O) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  have keyO : ∀ (l₀ : LocallyConstant (ClassGroupModTorsion T) ℤ) (r c : Fin h),
      (d : O) * integral (push O π (Z (T.add w) r c)) l₀ =
        ∑ i, ∑ m, a' i r m * integral (of O (toG T φ) ^ i.1 * Z T m c) l₀ := by
    intro l₀ r c
    apply IsFractionRing.injective O k
    rw [map_mul, key l₀ r c]
    simp only [map_mul, map_sum, ha', Algebra.smul_def, Finset.mul_sum, mul_assoc]
  have hN : ∀ r c, algebraMap O (Iwasawa O (ClassGroupModTorsion T)) (d : O) * push O π (Z (T.add w) r c) =
      ∑ i, ∑ m, algebraMap O (Iwasawa O (ClassGroupModTorsion T)) (a' i r m) * (of O (toG T φ) ^ i.1 * Z T m c) := by
    intro r c
    rw [← sub_eq_zero]
    apply integral_bijective.1
    ext l₀
    rw [integral_zero, AddMonoidHom.zero_apply, ← eulerMeasInt_apply, map_sub, map_sum]
    simp only [map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul, eulerMeasInt_apply, keyO, sub_self]
  have hu : IsUnit (j (algebraMap O k (d : O))) := (IsUnit.mk0 _ hD).map j
  ext r c
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply hu.mul_left_cancel
  have hx' := congrArg x (hN r c)
  simp only [map_mul, map_sum, map_pow, hx, ha', Algebra.smul_def] at hx'
  rw [hx', Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end ArtinAllFieldsProofs.NoPoleAtZeros
