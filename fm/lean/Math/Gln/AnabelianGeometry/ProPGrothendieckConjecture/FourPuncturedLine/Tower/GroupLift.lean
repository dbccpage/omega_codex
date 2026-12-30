import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.FunctionFieldTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.Part03
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles
theorem b0_lift {A B C : Type} [Group A] [TopologicalSpace A] [CompactSpace A] [Group B] [TopologicalSpace B] [T2Space B] [Group C] [TopologicalSpace C]
    (j : A →* B) (c : Continuous j) (s : Function.Surjective j) (r : A →* C) (cr : Continuous r) (k : ∀ a, j a = 1 → r a = 1) : ∃ f : B →ₜ* C, ∀ a, f (j a) = r a := by
  let g := j.liftOfRightInverse _ (Function.rightInverse_surjInv s) ⟨r, k⟩
  have e : ∀ a, g (j a) = r a := fun a => j.liftOfRightInverse_comp_apply _ _ _ a
  exact ⟨⟨g, (c.isClosedMap.isQuotientMap c s).continuous_iff.2 ((funext e : g ∘ j = r) ▸ cr)⟩, e⟩
variable {p : ℕ} [Fact p.Prime] {B Q G E H : Type} [Group B] [TopologicalSpace B] [Group Q] [TopologicalSpace Q] [Pf Q] [Group G] [TopologicalSpace G] [Pf G]
  [Group E] [TopologicalSpace E] [Pf E] [Group H] [TopologicalSpace H] [Pf H]
omit [Pf Q] in
theorem b0_ker (c : Multiplicative ℤ_[p] →ₜ* Q) (φ : Q →ₜ* G) (k : (φ.toMonoidHom.ker : Set Q) = closure (Subgroup.normalClosure {c (ofAdd 1)} : Set Q))
    (κ : Q →* Q) (hc : Continuous κ) (a : ℤ_[p]) (w : Q) (e : κ (c (ofAdd 1)) = w * c (ofAdd a) * w⁻¹) (d : Q) (o : φ d = 1) : φ (κ d) = 1 := by
  have h1 : φ (c (ofAdd 1)) = 1 := k.ge (subset_closure (Subgroup.subset_normalClosure rfl))
  have h2 : φ (c (ofAdd a)) = 1 := by
    simpa using map_apply_ofAdd_eq_conj_of_one c 1 φ.toMonoidHom φ.continuous_toFun 0 1 (by simpa using h1) a
  have : (Subgroup.normalClosure {c (ofAdd 1)} : Set Q) ⊆ (φ.toMonoidHom.comp κ).ker := Subgroup.normalClosure_le_normal (by
    rintro _ rfl
    show φ (κ _) = 1
    rw [e, map_mul, map_mul, h2, map_inv, mul_one, mul_inv_cancel])
  exact closure_minimal this (isClosed_singleton.preimage (φ.continuous_toFun.comp hc)) (k.le o)
theorem exists_generators_eq_cusps_of_three_punctured (S : CuspidalExtension.ProPSurfaceGroup p 0 3 G) : ∃ A : FreePair₂ p G, A.x = S.c 0 ∧ A.y = S.c 1 := by
  refine free_pair_existence_holds p G _ _ ⟨S.pro, fun D _ _ h u v => ?_⟩
  obtain ⟨t, ⟨a, -, -, b⟩, c⟩ := S.univ D h Fin.elim0 Fin.elim0 ![u, v, (u * v)⁻¹] (by simp [CuspidalExtension.rel, List.ofFn_succ])
  refine ⟨t, ⟨a, b 0, b 1⟩, fun s ⟨x, y, z⟩ => c s ⟨x, (·.elim0), (·.elim0), fun i => ?_⟩⟩
  have o := congrArg s S.one
  simp only [CuspidalExtension.rel, List.ofFn_succ, List.ofFn_zero, List.prod_nil, List.prod_cons, one_mul, mul_one, map_mul, map_one] at o
  fin_cases i
  · exact y
  · exact z
  · exact eq_inv_of_mul_eq_one_right (by rw [← y, ← z, mul_assoc]; exact o)
theorem b0_grp (χ : B →* ℤ_[p]ˣ) (S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q) (S₀ : CuspidalExtension.ProPSurfaceGroup p 0 3 G) (φ : Q →ₜ* G) (mj : G →ₜ* E) (π : E →ₜ* B) (i : Q →* H) (ρ f : H →* E) (μ : H →* MulAut Q)
    (φs : Function.Surjective φ) (φk : (φ.toMonoidHom.ker : Set Q) = closure (Subgroup.normalClosure {S.c 3 (ofAdd 1)} : Set Q)) (φc : ∀ l a, φ (S.c l.castSucc a) = S₀.c l a)
    (mi : Function.Injective mj) (πs : Function.Surjective π) (ex : ∀ e, π e = 1 ↔ ∃ q, mj q = e) (ic : Continuous i) (ii : Function.Injective i) (ρc : Continuous ρ) (fc : Continuous f)
    (cj : ∀ x q, i (μ x q) = x * i q * x⁻¹) (fi : ∀ q, f (i q) = mj (φ q)) (ba : ∀ x, π (f x) = π (ρ x)) (ρi : ∀ q, ρ (i q) = 1) (a1 : ∀ x, ρ x = 1 → ∃ q, μ (i q) = μ x)
    (mk : ∀ x l, ∃ w, μ x (S.c l (ofAdd 1)) = w * S.c l (ofAdd (χ (π (ρ x)) : ℤ_[p])) * w⁻¹)
    (pt : ∀ e, ∃ x, ρ x = e ∧ f x = e ∧ μ x (S.c 3 (ofAdd 1)) = S.c 3 (ofAdd (χ (π e) : ℤ_[p]))) :
    ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : Pf D) (M : Mx χ 0 3 G E) (A : AddedCusp M (MonoidHom.id E) Q D) (m : H →* D), M.S = S₀ ∧ M.j = mj ∧ M.π = π ∧ A.N.S = S ∧
      Function.Surjective m ∧ (∀ x q, A.N.j (μ x q) = m x * A.N.j q * (m x)⁻¹) ∧ ∀ x, A.N.π (m x) = ρ x := by
  have fc' : ∀ x q, mj (φ (μ x q)) = f x * mj (φ q) * (f x)⁻¹ := fun x q => by rw [← fi, ← fi, cj, map_mul, map_mul, map_inv]
  let M : Mx χ 0 3 G E := ⟨S₀, mj, π, mi, πs, ex, fun e σ h => ⟨fun l => ⟨l, by
    obtain ⟨x, a, b, -⟩ := pt e
    obtain ⟨w, c⟩ := mk x l.castSucc
    refine isConj_iff.2 ⟨φ w, mi ?_⟩
    rw [h, ← φc, ← φc, ← map_inv, ← map_mul, ← map_mul, ← a, ← c, fc', a, b]⟩, fun _ _ _ _ => by simp [ProPSurfaceGroup.om]⟩⟩
  let Z := μ.ker ⊓ ρ.ker
  have mz : ∀ x, μ x = 1 ↔ ∀ q, x * i q * x⁻¹ = i q := fun x => ⟨fun h q => by rw [← cj, h]; rfl, fun h => MulEquiv.ext fun q => ii ((cj x q).trans (h q))⟩
  have cZ : IsClosed (Z : Set H) := IsClosed.inter (by
    show IsClosed (μ.ker : Set H)
    rw [show (μ.ker : Set H) = ⋂ q, {x | x * i q * x⁻¹ = i q} from Set.ext fun x => (mz x).trans (by rw [Set.mem_iInter]; rfl)]
    exact isClosed_iInter fun q => isClosed_eq (by fun_prop) continuous_const) (isClosed_singleton.preimage ρc)
  have := AbsoluteGrothendieck.CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ Z cZ
  have : Pf (H ⧸ Z) := {}
  let m := QuotientGroup.mk' Z
  have ms : Function.Surjective m := QuotientGroup.mk'_surjective Z
  have mc : Continuous m := QuotientGroup.continuous_mk
  have m1 : ∀ x, m x = 1 ↔ μ x = 1 ∧ ρ x = 1 := fun x => QuotientGroup.eq_one_iff x
  obtain ⟨ρ', hρ⟩ := b0_lift m mc ms ρ ρc fun x h => ((m1 x).1 h).2
  obtain ⟨f', hf⟩ := b0_lift m mc ms f fc fun x h => Mx_eq_one_of_centralizes_j M (unitriangular_CU_holds p 0 3 G S₀ (by omega)).1 _ ((ba x).trans (by rw [((m1 x).1 h).2, map_one])) (φs.forall.2 fun q =>
    (fc' x q).symm.trans (by rw [((m1 x).1 h).1]; rfl))
  let J : Q →ₜ* H ⧸ Z := ⟨m.comp i, mc.comp ic⟩
  have Jc : ∀ x q, J (μ x q) = m x * J q * (m x)⁻¹ := fun x q => by
    show m (i _) = m x * m (i q) * _
    rw [cj, map_mul, map_mul, map_inv]
  have Ji : Function.Injective J := (injective_iff_map_eq_one J).2 fun q h => (unitriangular_CU_holds p 0 4 Q S (by omega)).1.le (Subgroup.mem_center_iff.2 fun y => ii (by
    rw [map_mul, map_mul]
    exact (mul_inv_eq_iff_eq_mul.1 ((mz _).1 ((m1 _).1 h).1 y)).symm))
  let N : Mx (χ.comp (M.π.toMonoidHom.comp (MonoidHom.id E))) 0 4 Q (H ⧸ Z) := ⟨S, J, ρ', Ji, fun e => (pt e).elim fun x h => ⟨m x, (hρ x).trans h.1⟩,
    ms.forall.2 fun x => ⟨fun h => by
      rw [hρ] at h
      obtain ⟨q, e⟩ := a1 x h
      refine ⟨q, mul_inv_eq_one.1 ?_⟩
      show m (i q) * _ = 1
      rw [← map_inv, ← map_mul, m1, map_mul, map_mul, map_inv, map_inv, e, h, ρi]
      simp, fun ⟨q, e⟩ => e ▸ (hρ _).trans (ρi q)⟩,
    ms.forall.2 fun x σ h => ⟨fun l => ⟨l, by
      obtain ⟨w, c⟩ := mk x l
      refine isConj_iff.2 ⟨w, Ji ?_⟩
      rw [h, ← Jc, c, hρ]
      rfl⟩, fun _ _ _ _ => by simp [ProPSurfaceGroup.om]⟩⟩
  refine ⟨_, _, _, this, M, ⟨N, f', φ, fun q => (hf _).trans (fi q), ms.forall.2 fun x => ?_, φs, φk, fun l => (φc l _).symm ▸ .refl _, fun _ _ _ _ => by simp [ProPSurfaceGroup.om], fun e => ?_⟩,
    m, rfl, rfl, rfl, rfl, ms, Jc, hρ⟩
  · show π (f' _) = π (ρ' _)
    rw [hf, hρ, ba]
  · obtain ⟨x, a, b, c⟩ := pt e
    exact ⟨m x, (hρ x).trans a, (hf x).trans b, (Jc x _).symm.trans (congrArg J c)⟩
end ProPGrothendieck.FourPuncturedLine.G
