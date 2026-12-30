import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.TestFunctionInvariance
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open WhittakerUnfolding B2
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ} {I : Type} [Fintype I]
variable (om ψ pi) in
def ZetaIntegrandSum (T : Finset (P ka K)) (y₀ : I → AdelicMatrixFamily ka K k) (D : Fin k → Fin k → B.HDiv ka K) (U : I → AdelicMatrixFamily ka K k) (c : I → Om) (f : I → Fam ka K k → Om) (s : ℤˣ)
    (b g y : Fam ka K k) : Om := if IsAdelicFamily y then ∑ i, c i * LatticeCosetTestFunction om ψ pi T (y₀ i) D (U i) (vl s (b * y)) * f i (g * (b * y)) else 0
variable (pi) in
def IsHeckeEigenfunctionOutside (T : Finset (P ka K)) (s : ℤˣ) (la : P ka K → ℕ → Om) (f : Fam ka K k → Om) : Prop := ∀ V ∉ T, ∀ n g, IsAdelicFamily g →
  ∑ᶠ (c : GL (Fin k) K ⧸ Kx k V) (_ : Lo.Len V.1 (pi V) (c.out ^ (s : ℤ)) n), f (g * Pi.mulSingle V c.out) = la V n * f g
def RestrictedCosetSum (T : Finset (P ka K)) (J : Subgroup (Fam ka K k)) (Λ : ℤ → Om) (H : Fam ka K k → Om) : Om := CosetSum₅ J fun y => if ∀ V ∉ T, y V ∈ Kx k V then Λ (dg y) * H y else 0
namespace HeckeEigenvalueFrame
variable (E : HeckeEigenvalueFrame gen K0 om ψ pi)
include E
theorem side {T : Finset (P ka K)} {y₀ U : I → AdelicMatrixFamily ka K k} {D : Fin k → Fin k → B.HDiv ka K} {D₀ N : B.HDiv ka K} (h0 : ∀ i, ∀ V ∉ T, y₀ i V = 0) (hU : ∀ i, ∀ V ∉ T, U i V = 0)
    (hD : ∀ V ∉ T, ∀ a b, D a b V = D₀ V) (hN : 0 ≤ N) {c : I → Om} {s : ℤˣ} {e : ℤ} (hk : ∀ i, Ker N e fun y => c i * LatticeCosetCharacter om ψ (y₀ i) D (U i) (vl s y))
    {f : I → Fam ka K k → Om} (hf : ∀ i, IsCuspFormWithoutCentralCharacter N (f i)) {la} (he : ∀ i, IsHeckeEigenfunctionOutside pi T s la (f i)) {J : P ka K → Subgroup (GL (Fin k) K)} (hJ : ∀ V ∉ T, J V = Kx k V) (hJ' : ∀ V, J V ≤ Kx k V)
    (hJN : AdelicCongruenceSubgroup k N ≤ Subgroup.pi Set.univ J) {b g : Fam ka K k} (ab : IsAdelicFamily b) (ag : IsAdelicFamily g)
    (hb : ∀ V ∉ T, ∀ y : GL (Fin k) K, MatrixEntriesDivisibleByPow V.1 (pi V) ((b V * y) ^ (s : ℤ)).val (-D₀ V) ↔ Lo.Int V.1 (y ^ (s : ℤ)))
    (hH : IsRightInvariantUnder₆ (Subgroup.pi Set.univ J) (ZetaIntegrandSum om ψ pi T y₀ D U c f s b g)) :
    ∑ i, KernelConvolution₃ N e (fun y => c i * LatticeCosetCharacter om ψ (y₀ i) D (U i) (vl s y)) (f i) g =
      ix (AdelicCongruenceSubgroup k N) (Subgroup.pi Set.univ J) * RestrictedCosetSum T (Subgroup.pi Set.univ J) (fun d => EulerProductCoefficient T la (s * (e - dg b - d))) (ZetaIntegrandSum om ψ pi T y₀ D U c f s b g) := by
  have := E.fr.2.2.1
  obtain ⟨f1, s1⟩ := Sm_finset_sum Finset.univ fun i => E.fi_cut_mul_translate (hk i) (hf i) ag
  obtain ⟨s2, f2⟩ := Sm_comp_mul_left _ f1.1 b
  have f3 := f2 f1
  have e1 : (fun y => ∑ i, cut e (fun y => c i * LatticeCosetCharacter om ψ (y₀ i) D (U i) (vl s y)) (b * y) * f i (g * (b * y))) =
      fun y => if IsAdelicFamily y ∧ dg y = e - dg b ∧ ∀ V ∉ T, Lo.Int V.1 (y V ^ (s : ℤ)) then ZetaIntegrandSum om ψ pi T y₀ D U c f s b g y else 0 := funext fun y => by
    have q : (∀ V ∉ T, MatrixEntriesDivisibleByPow V.1 (pi V) (vl s (b * y) V) (-D₀ V)) ↔ ∀ V ∉ T, Lo.Int V.1 (y V ^ (s : ℤ)) := forall₂_congr fun V a => hb V a _
    simp only [E.cut_eq, E.Ph_eq_ite_latticeCosetTestFunction (h0 _) hD, ad_mul_iff' ab, ZetaIntegrandSum, q]
    by_cases a : IsAdelicFamily y
    · have : dg (b * y) = e ↔ dg y = e - dg b := by rw [E.dg_mul_of_isAdelicFamily ab a]; omega
      simp only [a, this, true_and, if_true]
      by_cases a1 : dg y = e - dg b
      · simp only [a1, true_and, if_true]
        split_ifs <;> simp
      · simp [a1]
    · simp [a]
  rw [e1] at s2 f3
  have r : IsRightInvariantUnder₆ (Subgroup.pi Set.univ J) fun y => if IsAdelicFamily y ∧ dg y = e - dg b ∧ ∀ V ∉ T, Lo.Int V.1 (y V ^ (s : ℤ)) then ZetaIntegrandSum om ψ pi T y₀ D U c f s b g y else 0 :=
    fun y h hh => if_congr (E.IO_mul_iff_of_mem_Kx fun V => hJ' V (hh V trivial)) (hH y h hh) rfl
  obtain ⟨f4, s4⟩ := (Sm_eq_ix_mul_Sm E.kf.1 E.kf.2.2.1 hJN (fun a => E.relIndex_JN_pi_Kx_ne_zero hN (Subgroup.relIndex_eq_zero_of_le_right (K := Subgroup.pi Set.univ J) (fun _ a V _ => hJ' V (a V trivial)) a)) r).1 f3
  refine s1.symm.trans (s2.symm.trans (s4.trans (congrArg _ ?_)))
  have := E.euler T hJ hJ' s la hH (fun V hV n y => ?_) (e - dg b) (by convert f4 using 2; exact if_congr Iff.rfl rfl rfl)
  · refine Eq.trans ?_ this
    congr 1; funext y; exact if_congr Iff.rfl rfl rfl
  simp only [ZetaIntegrandSum, ad_mul_iff (ad_single V _)]
  split_ifs with a
  swap
  · simp
  have p : ∀ i (m : GL (Fin k) K), LatticeCosetTestFunction om ψ pi T (y₀ i) D (U i) (vl s (b * (y * Pi.mulSingle V m))) = LatticeCosetTestFunction om ψ pi T (y₀ i) D (U i) (vl s (b * y)) := fun i m =>
    pt_congr (hU i) fun W hW => by simp [vl, Pi.mulSingle_eq_of_ne (show W ≠ V from fun e => hV (e ▸ hW))]
  simp only [p]
  refine (finsum_mem_eq_finite_toFinset_sum _ (E.len_fin s V n)).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, ← he i V hV n _ (adelic_mul ag (adelic_mul ab a))]
  congr 1
  simp only [mul_assoc]
  exact (finsum_mem_eq_finite_toFinset_sum _ (E.len_fin s V n)).symm

theorem exists_level_ri_hh (T : Finset (P ka K)) (y₀ : I → AdelicMatrixFamily ka K k) (D : Fin k → Fin k → B.HDiv ka K) {U : I → AdelicMatrixFamily ka K k} (hU : ∀ i, ∀ V ∉ T, U i V = 0) : ∃ M : ℕ,
    ∀ N : B.HDiv ka K, 0 ≤ N → (∀ V ∈ T, (M : ℤ) ≤ N V) → ∀ c f s b g, (∀ i, IsCuspFormWithoutCentralCharacter N (f i)) → IsAdelicFamily b → IsAdelicFamily g → IsRightInvariantUnder₆ (AdelicCongruenceSubgroup k N) (ZetaIntegrandSum om ψ pi T y₀ D U c f s b g) := by
  choose M _ hM using fun i => E.pt_inv T (y₀ i) D (hU i)
  obtain ⟨M', hM'⟩ := Finite.exists_le M
  refine ⟨M', fun N hN h c f s b g hf ab ag y u hu => ?_⟩
  have a := (E.jn hN).1 hu
  refine if_ctx_congr (ad_mul_iff (ad_of_forall_mem_Kx fun V => (a V).1)) (fun ay => Finset.sum_congr rfl fun i _ => ?_) fun _ => rfl
  have := hM i N hN (fun V hV => le_trans (by exact_mod_cast hM' i) (h V hV)) (vl s (b * y))
  rw [← mul_assoc b, ← mul_assoc g, (hf i).2.2.1 _ _ (adelic_mul ag (adelic_mul ab ay)) a]
  congr 2
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [← this 1 u (one_mem_level_congruence N) a]; congr 1; funext V; simp [vl]
  · rw [← this u⁻¹ 1 ((E.jn hN).1 (inv_mem hu)) (one_mem_level_congruence N)]; congr 1; funext V; simp [vl]

theorem main (v : P ka K) (hι : Nonempty (Om ≃+* ℂ)) (D : Fin (k + 1) → Fin (k + 1) → B.HDiv ka K) : ∃ c₀ : Om, c₀ ≠ 0 ∧ ∀ (I : Type) [Fintype I] (T : Finset (P ka K))
    (y₀ : AdelicMatrixFamily ka K (k + 1)) (U : I → AdelicMatrixFamily ka K (k + 1)), (∀ V ∉ T, y₀ V = 0) → (∀ i, ∀ V ∉ T, U i V = 0) → (∀ V ∉ T, ∀ a b, D a b V = 0) →
    ∃ M : ℕ, ∀ N : B.HDiv ka K, 0 ≤ N → (∀ V ∈ T, (M : ℤ) ≤ N V) → ∀ (f : I → Fam ka K (k + 1) → Om) (la la' : P ka K → ℕ → Om), (∀ i, IsCuspFormWithoutCentralCharacter N (f i)) →
      (∀ i, IsHeckeEigenfunctionOutside pi T 1 la (f i)) → (∀ i, IsHeckeEigenfunctionOutside pi T (-1) la' (f i)) →
      (∀ i, 2 ≤ k + 1 ∨ ∃ (z : Fam ka K (k + 1)) (c : Om), c ≠ 1 ∧ (∀ V, z V ∈ Kx _ V) ∧ (∀ g, g * z = z * g) ∧ ∀ g, IsAdelicFamily g → f i (g * z) = c * f i g) →
      ∀ J : P ka K → Subgroup (GL (Fin (k + 1)) K), (∀ V ∉ T, J V = Kx _ V) → (∀ V, J V ≤ Kx _ V) → AdelicCongruenceSubgroup _ N ≤ Subgroup.pi Set.univ J →
      ∀ b g : Fam ka K (k + 1), (∀ V ∉ T, b V = pD pi _ K0 V) → IsAdelicFamily g →
      IsRightInvariantUnder₆ (Subgroup.pi Set.univ J) (ZetaIntegrandSum om ψ pi T (fun _ => y₀) D U 1 f 1 1 g) →
      IsRightInvariantUnder₆ (Subgroup.pi Set.univ J) (ZetaIntegrandSum om ψ pi T (-U) (fun a b => K0 - D b a) (fun _ => y₀) (fun i => c₀ * bi om ψ y₀ (U i)) f (-1) b g) → ∀ e : ℤ,
      RestrictedCosetSum T (Subgroup.pi Set.univ J) (fun d => EulerProductCoefficient T la (e - d)) (ZetaIntegrandSum om ψ pi T (fun _ => y₀) D U 1 f 1 1 g) = (Nat.card ka : Om) ^ ((k + 1) * e) *
        RestrictedCosetSum T (Subgroup.pi Set.univ J) (fun d => EulerProductCoefficient T la' (dg b + d - e)) (ZetaIntegrandSum om ψ pi T (-U) (fun a b => K0 - D b a) (fun _ => y₀) (fun i => c₀ * bi om ψ y₀ (U i)) f (-1) b g) := by
  have := E.fr.2.2.1
  obtain ⟨c₀, c0, ft⟩ := E.ft D
  refine ⟨c₀, c0, fun I _ T y₀ U h0 hU hD => ?_⟩
  have hU' : ∀ i, ∀ V ∉ T, (-U) i V = 0 := fun i V a => by simp [hU i V a]
  have hD' : ∀ V ∉ T, ∀ a b, (K0 - D b a) V = K0 V := fun V a _ _ => by simp [hD V a]
  choose M1 k1 using fun i => E.Ph_biinvariant_and_ker (D₀ := 0) h0 (hU i) hD
  choose M2 k2 using fun i => E.Ph_biinvariant_and_ker (D := fun a b => K0 - D b a) (hU' i) h0 hD'
  obtain ⟨M, hM⟩ := Finite.exists_le (M1 + M2)
  refine ⟨M, fun N hN h f la la' hf e1 e2 hc J hJ hJ' hJN b g hb ag r1 r2 e => ?_⟩
  have k1 := fun i => k1 i N hN fun V a => by have := h V a; have := hM i; simp only [Pi.add_apply] at this; omega
  have k2 := fun i => k2 i N hN fun V a => by have := h V a; have := hM i; simp only [Pi.add_apply] at this; omega
  have ab : IsAdelicFamily b := (T.finite_toSet.union (isAdelicFamily_pD (pi := pi) (k := k + 1) K0)).subset fun V hV => by
    by_cases a : V ∈ T
    · exact .inl a
    · exact .inr (by rw [Set.mem_ofPred_eq, ← hb V a]; exact hV)
  have s1 := E.side (D₀ := 0) (c := 1) (b := 1) (fun _ => h0) hU hD hN (fun i => (k1 i).2 _ 1 e) hf e1 hJ hJ' hJN (ad_of_forall_mem_Kx fun _ => one_mem _) ag
    (fun V _ y => by simpa using md0) r1
  have s2 := E.side hU' (fun _ => h0) hD' hN (fun i => (k2 i).2 _ (-1) e) hf e2 hJ hJ' hJN ab ag (fun V a y => by
    rw [md_neg_iff_int_scalar_mul, hb V a, pD, pw_const_mul_eq_mul_pw_const]; simp [mul_assoc]) r2
  have n0 : (ix (AdelicCongruenceSubgroup (k + 1) N) (Subgroup.pi Set.univ J) : Om) ≠ 0 := Nat.cast_ne_zero.2 (ix_ne_zero_of_relIndex_ne_zero hJN
    fun a => E.relIndex_JN_pi_Kx_ne_zero hN (Subgroup.relIndex_eq_zero_of_le_right (K := Subgroup.pi Set.univ J) (fun _ a V _ => hJ' V (a V trivial)) a))
  have v1 : ∀ y : Fam ka K (k + 1), vl 1 y = fun V => (y V).val := fun y => funext fun V => by simp [vl]
  have v2 : ∀ y : Fam ka K (k + 1), vl (-1) y = fun V => (y V)⁻¹.val := fun y => funext fun V => by simp [vl]
  have z : (fun d => EulerProductCoefficient T la' (((-1 : ℤˣ) : ℤ) * (e - dg b - d))) = fun d => EulerProductCoefficient T la' (dg b + d - e) := funext fun d => by congr 1; simp; ring
  rw [z] at s2
  simp only [E.family_degree_one, Units.val_one, one_mul, sub_zero, Pi.one_apply, v1] at s1
  refine mul_left_cancel₀ n0 ?_
  rw [mul_left_comm, ← s1, ← s2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := E.godementJacquet_functional_equation_at_point (e := e) v hι (hf i) (ft y₀ (U i) (E.exists_inAdelicMatrixLattice_of_finite_support h0) (E.exists_inAdelicMatrixLattice_of_finite_support (hU i))) (k1 i).1 (by simpa only [v1, one_mul] using (k1 i).2 1 1 e)
    (by simpa only [v2, Pi.neg_apply] using (k2 i).2 _ (-1) e) (hc i) ag
  simpa only [v2, Pi.neg_apply, Nat.cast_add, Nat.cast_one] using this
end HeckeEigenvalueFrame
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
