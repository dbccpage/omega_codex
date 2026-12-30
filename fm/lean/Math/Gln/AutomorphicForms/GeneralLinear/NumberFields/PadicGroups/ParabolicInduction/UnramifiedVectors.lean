import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.SphericalHeckeOperators

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection.SatakeLc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ} (h : m + m' = n) {π : Adm v n} {τ : Irr v m} {τ' : Irr v m'} {ℓ : π.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V}

def join (s : Fin m → ℂ) (s' : Fin m' → ℂ) (j : Fin n) : ℂ := Sum.elim s s' ((blockIndexEquiv₂ h).symm j)
theorem join_lo (s : Fin m → ℂ) (s' : Fin m' → ℂ) (i) : join h s s' (lo h i) = s i := congrArg (Sum.elim s s') ((blockIndexEquiv₂ h).symm_apply_apply (.inl i))
theorem join_hi (s : Fin m → ℂ) (s' : Fin m' → ℂ) (i) : join h s s' (hi h i) = s' i := congrArg (Sum.elim s s') ((blockIndexEquiv₂ h).symm_apply_apply (.inr i))
theorem prod_lo_hi (f : Fin n → ℂ) : ∏ a, f a = (∏ i, f (lo h i)) * ∏ j, f (hi h j) := by rw [← (blockIndexEquiv₂ h).prod_comp, Fintype.prod_sum_type]; rfl
theorem absPow_det (z : ℂ) (t : Fin n → (kv v)ˣ) : absPow z (GeneralLinearGroup.det (dg t)) = ∏ j, absPow z (t j) := by
  rw [show GeneralLinearGroup.det (dg t) = ∏ j, t j from Units.ext (by simp [dg])]
  exact map_prod (absHom z) _ _
theorem pair_map {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {l : Module.Dual ℂ V} {l' : Module.Dual ℂ W} {f : V →ₗ[ℂ] V} {f' : W →ₗ[ℂ] W} {c c' : ℂ}
    (a : ∀ x, l (f x) = c * l x) (b : ∀ x, l' (f' x) = c' * l' x) (y : V ⊗[ℂ] W) : l (contractRight l' (TensorProduct.map f f' y)) = c * c' * l (contractRight l' y) := by
  rw [contractRight_map, a, contract_comm, contract_comm, LinearMap.comp_apply, b, mul_assoc]
variable {h}
theorem Borel.ne {s l} (B : Borel τ.ρ s l) : ∃ x, l x ≠ 0 := by
  by_contra! c
  obtain ⟨x, a⟩ := exists_ne (0 : τ.V)
  exact a (B.sep x fun g => c _)
theorem Borel.step {s s' l l'} (B : Borel τ.ρ s l) (B' : Borel τ'.ρ s' l') (J : π.IsJacquet h τ τ' ℓ) (sep : ∀ x ≠ 0, ∃ g, ℓ (π.ρ g x) ≠ 0) :
    Borel π.ρ (join h s s') (l ∘ₗ contractRight l' ∘ₗ ℓ) where
  uni u x hu := by
    obtain ⟨a, b, H⟩ := exists_blocks h (parab_of_upperTri m (upperTri_of_uni hu))
    have ⟨c, d⟩ := H.uni_iff.1 hu
    simp only [LinearMap.comp_apply]
    rw [J _ _ _ _ H, levi_unit _ _ (by simp [Pairs.uni_det c]) (by simp [Pairs.uni_det d]),
      pair_map (c := 1) (c' := 1) (fun x => by rw [B.uni _ _ c, one_mul]) (fun x => by rw [B'.uni _ _ d, one_mul]), one_mul, one_mul]
  torus t x := by
    simp only [LinearMap.comp_apply]
    rw [diagonal_eq_blockDiagonal h, J _ _ _ _ (blocks_bd ..), levi_eq, LinearMap.smul_apply, map_smul, map_smul, pair_map (B.torus _) (B'.torus _), smul_eq_mul, ← mul_assoc, sqrtDelta_eq, absPow_det, absPow_det,
      mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, prod_lo_hi h]
    subst h
    simp only [← absPow_add, join_lo, join_hi, lo_val, hi_val]
    congr 3 <;> ext j <;> congr 1 <;> push_cast <;> ring
  sep x c := by
    by_contra d
    obtain ⟨g, e⟩ := sep x d
    obtain ⟨y, a⟩ := B.ne
    obtain ⟨y', a'⟩ := B'.ne
    have := tensor_eq_top τ τ' (S := LinearMap.ker (l ∘ₗ contractRight l')) e fun a b => by
      rw [← J _ _ _ _ (blocks_bd h a b), ← rep_mul]; exact c _
    have := LinearMap.congr_fun (LinearMap.ker_eq_top.1 this) (y ⊗ₜ y')
    simp [contractRight, a, a'] at this
theorem normalisedLeviAction_of_mem_maximalCompact {a b} (ha : a ∈ KO v m) (hb : b ∈ KO v m') : levi τ τ' a b = TensorProduct.map (τ.ρ a) (τ'.ρ b) := levi_unit _ _ (Pairs.mem_integralGL_iff_norm_det_eq_one.1 ha).2 (Pairs.mem_integralGL_iff_norm_det_eq_one.1 hb).2
theorem down (J : π.IsJacquet h τ τ' ℓ) {x g} (f : Fixed π.ρ (KO v n) x) (e : ℓ (π.ρ g x) ≠ 0) : (∃ y ≠ 0, Fixed τ.ρ (KO v m) y) ∧ ∃ y ≠ 0, Fixed τ'.ρ (KO v m') y := by
  obtain ⟨y, a, b, H, κ, c, rfl⟩ := iwasawa_blocks h g
  have ne : ℓ x ≠ 0 := fun d => e (by rw [rep_mul, f _ c, J _ _ _ _ H, d, map_zero])
  have fx {a b} (ha : a ∈ KO v m) (hb : b ∈ KO v m') : TensorProduct.map (τ.ρ a) (τ'.ρ b) (ℓ x) = ℓ x := by
    rw [← normalisedLeviAction_of_mem_maximalCompact ha hb, ← J _ _ _ _ (blocks_bd h a b), f _ (blockDiagonal_mem_maximalCompact_iff₂.2 ⟨ha, hb⟩)]
  obtain ⟨l, i⟩ := exists_contractRight ne
  obtain ⟨l', i'⟩ := exists_contractLeft ne
  refine ⟨⟨_, i, fun a ha => ?_⟩, _, i', fun a ha => ?_⟩
  · conv_rhs => rw [← fx ha (one_mem _), contractRight_map, map_one]
    rfl
  · conv_rhs => rw [← fx (one_mem _) ha, contractLeft_map, map_one]
    rfl
theorem up (H : π.IsInduced h τ τ' ℓ) {y y'} (f : Fixed τ.ρ (KO v m) y) (f' : Fixed τ'.ρ (KO v m') y') (a : y ≠ 0) (a' : y' ≠ 0) : ∃ x ≠ 0, Fixed π.ρ (KO v n) x := by
  choose P A B b κ c e using iwasawa_blocks (v := v) h
  have val {g y₁ a₁ b₁ κ₁} (b' : Blocks h y₁ a₁ b₁) (c' : κ₁ ∈ KO v n) (e' : g = y₁ * κ₁) : levi τ τ' (A g) (B g) (y ⊗ₜ y') = levi τ τ' a₁ b₁ (y ⊗ₜ y') := by
    have k := (b'.inv.mul (b g)).blocks_mem_maximalCompact (by
      rw [show y₁⁻¹ * P g = κ₁ * (κ g)⁻¹ by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e', eq_mul_inv_iff_mul_eq, ← e]]
      exact mul_mem c' (inv_mem (c g)))
    rw [← mul_inv_cancel_left a₁ (A g), ← mul_inv_cancel_left b₁ (B g), levi_mul, Module.End.mul_apply, normalisedLeviAction_of_mem_maximalCompact k.1 k.2, TensorProduct.map_tmul, f _ k.1, f' _ k.2]
  have right {o} (ho : o ∈ KO v n) (g) := val (g := g * o) (b g) (mul_mem (c g) ho) (by rw [← mul_assoc, ← e])
  obtain ⟨d⟩ := Level.nonempty v
  obtain ⟨x, hx⟩ := H.exists_vector (e := d) (f := fun g => levi τ τ' (A g) (B g) (y ⊗ₜ y'))
    (fun y₁ a₁ b₁ g b' => (val (b'.mul (b g)) (c g) (by rw [mul_assoc, ← e])).trans (by rw [levi_mul]; rfl)) fun o ho => right ho.1
  refine ⟨x, fun z => ?_, H.fixed_iff.2 fun o ho g => by rw [hx, hx, right ho]⟩
  have := hx 1
  rw [z, map_zero, map_zero] at this
  exact tmul_ne_zero a a' ((levi_bijective ..).1 (this.symm.trans (map_zero _).symm))
theorem twist_fixed {σ σ' : Irr v n} {z : ℂ} (T : σ.Twist σ' (absPow z)) : (∃ x ≠ 0, Fixed σ.ρ (KO v n) x) → ∃ x ≠ 0, Fixed σ'.ρ (KO v n) x := fun ⟨x, a, f⟩ =>
  T.elim fun e b => ⟨e x, by simpa using a, fun κ c => by rw [b, absPow_det_of_mem_maximalCompact _ c, f _ c, one_smul]⟩
theorem borel_one {σ : Irr v 1} {z : ℂ} (e : ∀ u x, σ.ρ (blockScalarDiagonal 1 u) x = absPow z u • x) : (∃ l, Borel σ.ρ (fun _ => z) l) ∧ ∃ x ≠ 0, Fixed σ.ρ (KO v 1) x := by
  have d (g : GLv v 1) : blockScalarDiagonal 1 (GeneralLinearGroup.det g) = g := Units.ext (Matrix.ext fun a b => by simp [blockScalarDiagonal, Subsingleton.elim a 0, Subsingleton.elim b 0])
  have e' (g x) : σ.ρ g x = absPow z (GeneralLinearGroup.det g) • x := by rw [← e, d]
  obtain ⟨x, a⟩ := exists_ne (0 : σ.V)
  obtain ⟨l, -, b⟩ := σ.exists_smooth_functional a
  refine ⟨⟨l, fun u x c => ?_, fun t x => ?_, fun y c => by_contra fun i => ?_⟩, x, a, fun κ c => by rw [e', absPow_det_of_mem_maximalCompact _ c, one_smul]⟩
  · rw [e', show GeneralLinearGroup.det u = 1 from Units.ext (Pairs.uni_det c), absPow_one, one_smul]
  · simp [e', absPow_det]
  · exact (σ.exists_apply_ne (ℓ := l) (by rintro rfl; simp at b) i).elim fun g j => j (c g)

end GeneralLinearForms.LocalBijection.SatakeLc
