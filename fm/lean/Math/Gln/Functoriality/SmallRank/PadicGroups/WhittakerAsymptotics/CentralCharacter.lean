import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.SupportAndBounds
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.LB
open AdelicSymplecticBasics
theorem tens_adm {ι : Type} [Fintype ι] [DecidableEq ι] {G V : ι → Type} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (π : ∀ i, Representation ℂ (G i) (V i)) (hs : ∀ i, Smooth (π i))
    (J : ∀ i, Subgroup (G i)) (hJ : ∀ i, IsCompact (J i : Set (G i)))
    (hf : ∀ i, FiniteDimensional ℂ (fx (π i) (J i))) : ∃ S : Submodule ℂ (⨂[ℂ] i, V i),
      FiniteDimensional ℂ S ∧ ∀ y, (∀ l : ∀ i, G i, (∀ i, l i ∈ J i) →
        PiTensorProduct.map (fun i => π i (l i)) y = y) → y ∈ S := by
  let ρ : Representation ℂ (∀ i, G i) (⨂[ℂ] i, V i) :=
    { toFun := fun l => PiTensorProduct.map fun i => π i (l i)
      map_one' := by simpa using PiTensorProduct.map_one
      map_mul' := fun a b => by simpa using PiTensorProduct.map_mul _ _ }
  have ρt : ∀ l x, ρ l (PiTensorProduct.tprod ℂ x) = PiTensorProduct.tprod ℂ fun i => π i (l i) (x i) :=
    fun l x => PiTensorProduct.map_tprod _ _
  have hρ : Smooth ρ := fun y => by
    refine Subgroup.isOpen_of_mem_nhds (MulAction.stabilizer (Module.End ℂ _)ˣ y |>.comap ρ.asGroupHom) (g := 1) ?_
    change ∀ᶠ l in 𝓝 1, ρ l y = y
    induction y using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      have : ∀ᶠ l : ∀ i, G i in 𝓝 1, ∀ i, π i (l i) (x i) = x i := eventually_all.2 fun i =>
        (continuous_apply i).continuousAt.eventually_mem ((hs i (x i)).mem_nhds (by simp))
      filter_upwards [this] with l hl
      simp [ρt, hl]
    | add x y hx hy =>
      filter_upwards [hx, hy] with l a b
      rw [map_add, a, b]
  obtain ⟨E, hE, hE'⟩ := exists_proj hρ (J := Subgroup.pi Set.univ J) (isCompact_univ_pi hJ)
  choose e he he' using fun i x => mean (hs i) (hJ i) x fun j hj => ⟨j, hj, rfl⟩
  have step : ∀ x i, E (PiTensorProduct.tprod ℂ (Function.update x i (e i (x i)))) =
      E (PiTensorProduct.tprod ℂ x) := fun x i => by
    have := coinvariantsKer_le₂ (S := LinearMap.ker (E ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap x i)) (fun j hj ξ => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, map_sub]
      refine hE' _ ?_
      have hm : Pi.mulSingle i j ∈ Subgroup.pi Set.univ J := (Subgroup.mem_pi _).2 fun k _ => by
        by_cases h : k = i
        · subst h; simpa using hj
        · simp [h]
      convert action_sub_mem_coinvariantsKer (π := ρ) hm (PiTensorProduct.tprod ℂ (Function.update x i ξ)) using 2
      · rw [ρt, MultilinearMap.toLinearMap_apply]
        congr 1; funext k
        by_cases h : k = i
        · subst h; simp
        · simp [h]
      all_goals rfl) (he' i (x i))
    simpa [sub_eq_zero] using this
  have all : ∀ x (s : Finset ι), E (PiTensorProduct.tprod ℂ fun i => if i ∈ s then e i (x i) else x i) =
      E (PiTensorProduct.tprod ℂ x) := fun x s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [← ih, ← step (fun i => if i ∈ s then e i (x i) else x i) a]
      congr 2; funext k
      by_cases h : k = a
      · subst h; simp [ha]
      · simp [h]
  refine ⟨LinearMap.range (PiTensorProduct.map fun i => (fx (π i) (J i)).subtype), inferInstance, fun y hy => ?_⟩
  have h1 : (E y).1 = y := congrArg Subtype.val (hE ⟨y, fun l hl => hy l fun i => hl i trivial⟩)
  rw [← h1]
  clear h1 hy
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    rw [map_smul, ← all x Finset.univ]
    simp only [Finset.mem_univ, if_true]
    rw [hE ⟨_, fun l hl => by rw [ρt]; congr 1; funext i; exact he i _ _ (hl i trivial)⟩]
    exact Submodule.smul_mem _ _ ⟨PiTensorProduct.tprod ℂ fun i => ⟨e i (x i), he i _⟩, by simp⟩
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {𝔣 : Fam n v}
theorem fd_adm {H V : Type} [Group H] [TopologicalSpace H] [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ H V} (h : Admis π) {J : Subgroup H} (hJ : IsOpen (J : Set H)) :
    FiniteDimensional ℂ (fx π J) := by
  obtain ⟨W, hW, h⟩ := h.2 J hJ
  exact Submodule.finiteDimensional_of_le (S₂ := W) fun x hx => h x hx
theorem Pi_adm (hA : InAdm 𝔣) (z) {m : ℕ} (hm : 0 < m) :
    FiniteDimensional ℂ (fx (𝔣.isRightInvariantSpace_inducedFamilySpace z).rep (PrincipalCongruenceSubgroupGL v (Fin n) m)) := by
  obtain ⟨S, hS, h⟩ := tens_adm (fun i => (𝔣.δ i).π) (fun i => (hA i).1) (fun i => PrincipalCongruenceSubgroupGL v _ m)
    (fun i => principalCongruenceSubgroupGL_compact m) fun i => fd_adm (hA i) (principalCongruenceSubgroupGL_open m)
  obtain ⟨T, hT, hT'⟩ := cover_cosets (principalCongruenceSubgroupGL_open (v := v) (ι := Fin n) m) integralGLSubgroup_compact
  have inv : ∀ x : fx (𝔣.isRightInvariantSpace_inducedFamilySpace z).rep (PrincipalCongruenceSubgroupGL v (Fin n) m), ∀ g, ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m,
      x.1.1 (g * j) = x.1.1 g := fun x g j hj => congrFun (congrArg Subtype.val (x.2 j hj)) g
  refine FiniteDimensional.of_injective (V₂ := T → S) (LinearMap.pi fun t =>
    (LinearMap.proj t.1 ∘ₗ (𝔣.InducedFamilySpace z).subtype ∘ₗ (fx _ _).subtype).codRestrict S fun x => h _ fun l hl => ?_) ?_
  · have h1 : 𝔣.β.levi l ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := (mem_principalCongruenceSubgroupGL_pos hm).2 fun a b => by
      by_cases e : 𝔣.β.blk b = 𝔣.β.blk a
      · simpa [Blocks.levi_val, Blocks.leviMatrix, e, one_apply] using (hl _).1 ⟨a, rfl⟩ ⟨b, e⟩
      · have : a ≠ b := by rintro rfl; exact e rfl
        simpa [Blocks.levi_val, Blocks.leviMatrix, e, this] using (pow_pos (inv_residueCard_pos₂ v) m).le
    have h2 := (Fam.mem_Pi.1 x.1.2).2 l _ t.1 (Blocks.hasLeviComponent_levi l)
    have h3 := inv x t.1 _ (principalCongruenceSubgroupGL_conj (inv_mem (hT t.1 t.2)) h1)
    simp only [norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ m (hl _)), Complex.ofReal_one, Complex.one_cpow, Finset.prod_const_one,
      one_smul] at h2
    rw [show t.1 * (t.1⁻¹ * 𝔣.β.levi l * t.1⁻¹⁻¹) = 𝔣.β.levi l * t.1 by group, h2] at h3
    exact h3
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine Subtype.ext (Subtype.ext (funext fun g => ?_))
    obtain ⟨l, p, k, hk, hp, rfl⟩ := LA.exists_parabolic_mul_integral 𝔣.β g
    obtain ⟨t, ht, e⟩ := hT' k hk
    have h1 : x.1.1 t = 0 := congrArg Subtype.val (congrFun hx ⟨t, ht⟩)
    have h2 := inv x t _ e
    rw [mul_inv_cancel_left, h1] at h2
    rw [(Fam.mem_Pi.1 x.1.2).2 l p k hp, h2]; simp
theorem sq_cen {ι : Type} [Fintype ι] [DecidableEq ι] (δ : SqInt v ι) (ha : Admis δ.π) {g}
    (hg : ∀ h, h * g = g * h) : ∃ χ : ℂ, ‖χ‖ = 1 ∧ ∀ x, δ.π g x = χ • x := by
  have := δ.irr.1
  obtain ⟨x₁, hx₁⟩ := exists_ne (0 : δ.V)
  let J := (MulAction.stabilizer (Module.End ℂ _)ˣ x₁).comap δ.π.asGroupHom
  have := fd_adm ha (J := J) (ha.1 x₁)
  have : Nontrivial (fx δ.π J) := ⟨⟨x₁, fun _ h => h⟩, 0, fun h => hx₁ (congrArg Subtype.val h)⟩
  have hm : ∀ x ∈ fx δ.π J, δ.π g x ∈ fx δ.π J := fun x hx j hj => by
    rw [← pi_mul, hg, pi_mul, hx j hj]
  obtain ⟨χ, hχ⟩ := Module.End.exists_eigenvalue ((δ.π g).restrict hm)
  obtain ⟨⟨x₀, _⟩, hx⟩ := hχ.exists_hasEigenvector
  have e : δ.π g x₀ = χ • x₀ := congrArg Subtype.val hx.apply_eq_smul
  have h0 : x₀ ≠ 0 := fun h => hx.2 (Subtype.ext h)
  refine ⟨χ, ?_, fun x => ?_⟩
  · have h1 := δ.ip_inv g x₀ x₀
    have h2 : δ.ip x₀ x₀ ≠ 0 := fun h => by simpa [h] using δ.ip_pos x₀ h0
    rw [e] at h1
    simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] at h1
    have h3 : χ * starRingEnd ℂ χ = 1 := mul_right_cancel₀ h2 (by rw [one_mul]; linear_combination h1)
    have := congrArg norm h3
    simp only [norm_mul, RCLike.norm_conj, norm_one] at this
    nlinarith [norm_nonneg χ]
  · have := (δ.irr.2 (Module.End.eigenspace (δ.π g) χ) fun h ξ hξ => by
      rw [Module.End.mem_eigenspace_iff] at hξ ⊢
      rw [← pi_mul, ← hg, pi_mul, hξ, map_smul]).resolve_left fun h =>
        h0 ((Submodule.eq_bot_iff _).1 h x₀ (Module.End.mem_eigenspace_iff.2 e))
    exact Module.End.mem_eigenspace_iff.1 (this ▸ Submodule.mem_top)
theorem rho_sum (β : Blocks n) : ∑ a, β.rho (β.blk a) = 0 := by
  simp only [Blocks.rho, Finset.card_filter, ← Finset.sum_div, Finset.sum_sub_distrib]
  push_cast
  rw [Finset.sum_comm, sub_self, zero_div]
theorem t_cen (s : ℤ) (g : GL (Fin n) (Fv F v)) : g * tμ n v (fun _ => s) = tμ n v (fun _ => s) * g := by
  rw [eq_comm, ← mul_inv_eq_iff_eq_mul]
  exact Units.ext (by rw [t_conj]; exact Matrix.ext fun a b => by simp [Cj])
theorem exists_central_scalar_induced (hA : InAdm 𝔣) (z) : ∃ κ : ℂ, ‖κ‖ = qv v ^ (-∑ a, (z (𝔣.β.blk a)).re) ∧
    ∀ ξ ∈ 𝔣.InducedFamilySpace z, rt (tμ n v fun _ => 1) ξ = κ • ξ := by
  let l : ∀ i, GL (𝔣.β.B i) (Fv F v) := fun i => Units.map (scalar _).toMonoidHom (unif v)
  choose χ h1 h2 using fun i => sq_cen (𝔣.δ i) (hA i) (g := l i) fun h => Units.ext
    (scalar_commute _ (fun _ => .all _ _) _).symm.eq
  have hQ : 𝔣.β.HasLeviComponent l (tμ n v fun _ => 1) := ⟨fun a b h => by
    have : a ≠ b := by rintro rfl; simp at h
    simp [tμ, diagonalGL_val, this], fun i a b => by simp [tμ, diagonalGL_val, l, diagonal_apply, Subtype.ext_iff]⟩
  have hp := residueCard_pos₃ v
  refine ⟨(∏ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ^ (z i + 𝔣.β.rho i)) * ∏ i, χ i, ?_, fun ξ hξ => funext fun g => ?_⟩
  · have e : ∀ i, ‖((‖(l i).val.det‖ : ℝ) : ℂ) ^ (z i + 𝔣.β.rho i)‖ =
        qv v ^ (-∑ a : 𝔣.β.B i, (z (𝔣.β.blk a) + 𝔣.β.rho (𝔣.β.blk a)).re) := fun i => by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 (l i).det_ne_zero)]
      have : ‖(l i).val.det‖ = qv v ^ (-(Fintype.card (𝔣.β.B i) : ℝ)) := by
        simp [l, norm_unif, Real.rpow_neg hp.le]
      rw [this, ← Real.rpow_mul hp.le, Finset.sum_congr rfl fun a _ => by rw [a.2]]
      simp; ring_nf
    rw [norm_mul, norm_prod, norm_prod]
    simp only [e, h1, Finset.prod_const_one, mul_one]
    rw [← Real.rpow_sum_of_pos hp, Finset.sum_neg_distrib,
      Fintype.sum_fiberwise 𝔣.β.blk fun a => (z (𝔣.β.blk a) + 𝔣.β.rho (𝔣.β.blk a)).re,
      ← Complex.re_sum, Finset.sum_add_distrib, rho_sum, add_zero, Complex.re_sum]
  · rw [rightTranslate_apply₂, t_cen, (Fam.mem_Pi.1 hξ).2 l _ g hQ, Pi.smul_apply, mul_smul]
    congr 1
    induction ξ g using PiTensorProduct.induction_on with
    | smul_tprod c x => simp [h2, MultilinearMap.map_smul_univ, smul_comm c]
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
theorem Pi_cen (hA : InAdm 𝔣) (z) (s : ℤ) : ∃ κ : ℂ, ‖κ‖ = qv v ^ (-((s : ℝ) * ∑ a, (z (𝔣.β.blk a)).re)) ∧
    ∀ ξ ∈ 𝔣.InducedFamilySpace z, rt (tμ n v fun _ => s) ξ = κ • ξ := by
  obtain ⟨κ, h1, h2⟩ := exists_central_scalar_induced hA z
  have hp := residueCard_pos₃ v
  have h0 : κ ≠ 0 := norm_pos_iff.1 (by rw [h1]; positivity)
  refine ⟨κ ^ s, by rw [norm_zpow, h1, ← Real.rpow_mul_intCast hp.le]; ring_nf, fun ξ hξ => ?_⟩
  induction s using Int.induction_on with
  | zero => rw [zpow_zero, one_smul]; exact (congrArg (rt · ξ) tμ_zero).trans (rightTranslate_one₃ ξ)
  | succ k ih =>
    rw [show (fun _ => (k : ℤ) + 1) = (fun _ => (k : ℤ)) + fun _ : Fin n => (1 : ℤ) from rfl, tμ_add, rightTranslate_mul₂, h2 ξ hξ,
      rightTranslate_smul, ih, smul_smul, zpow_add_one₀ h0, mul_comm]
  | pred k ih =>
    rw [show (fun _ => -(k : ℤ)) = (fun _ => -(k : ℤ) - 1) + fun _ : Fin n => (1 : ℤ) from funext (by simp),
      tμ_add, rightTranslate_mul₂, h2 ξ hξ, rightTranslate_smul] at ih
    rw [zpow_sub_one₀ h0, mul_comm, mul_smul, ← ih, smul_smul, inv_mul_cancel₀ h0, one_smul]
end SymplecticTransfer.LB
