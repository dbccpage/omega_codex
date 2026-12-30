import Gln.Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.RightTranslationTrace
open scoped NumberField Classical Topology
open NumberField IsDedekindDomain Filter Matrix
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (RP CP reE rationalToAdelicGL₄)
open SimpleTraceFormula (cp)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.SpectralTestFunctions
variable {F : Type} [Field F] [NumberField F]
theorem localComponent_inclusion_self (v : Pl F) (x : GLv (Fin 2) v) : cp v (localToFiniteAdelicGL2 v x) = x := by
  ext a b; simp [SimpleTraceFormula.cp, localToFiniteAdelicGL2, AutomorphicRepresentationsGL.jM, AutomorphicRepresentationsGL.ev_update_self]
theorem localComponent_inclusion_of_ne {u v : Pl F} (h : u ≠ v) (x : GLv (Fin 2) v) : cp u (localToFiniteAdelicGL2 v x) = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show AutomorphicRepresentationsGL.ev u (AutomorphicRepresentationsGL.upd v ((1 : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) a b) (x.val a b)) = (1 : Matrix (Fin 2) (Fin 2) (Fv F u)) a b
  rw [AutomorphicRepresentationsGL.ev_update_ne h]
  simp only [Matrix.one_apply]; split_ifs <;> simp
theorem localComponent_awayFrom_self (v : Pl F) (g : FiniteAdelicGL2 F) : cp v (off v g) = 1 := by
  simp [off, localComponent_inclusion_self]
theorem localComponent_awayFrom_of_ne {u v : Pl F} (h : u ≠ v) (g : FiniteAdelicGL2 F) : cp u (off v g) = cp u g := by
  simp [off, localComponent_inclusion_of_ne h]
theorem component_mem_integralGL2_of_mem_level {k : FiniteAdelicGL2 F} (hk : k ∈ IntegralLevelAwayFrom (∅ : Finset (Pl F))) (u : Pl F) : cp u k ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 2) := by
  simp only [IntegralLevelAwayFrom, productLevelSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap, Subgroup.mem_inf] at hk
  exact (hk u).2
theorem localComponent_diagonalUnit_val (u : Pl F) (x y : Fˣ) :
    (cp u (rationalToAdelicGL₄ F (Fin 2) (diagonalUnit₄ x y)).2).val = !![toV u (x : F), 0; 0, toV u (y : F)] := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl
theorem dia_integralGLSubgroup (u : Pl F) (x y : Fˣ) (hx : ‖toV u (x : F)‖ = 1) (hy : ‖toV u (y : F)‖ = 1) :
    cp u (rationalToAdelicGL₄ F (Fin 2) (diagonalUnit₄ x y)).2 ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 2) := by
  refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩
  · rw [localComponent_diagonalUnit_val]; fin_cases a <;> fin_cases b <;> simp [hx, hy]
  · rw [localComponent_diagonalUnit_val, det_fin_two_of, norm_sub_rev]; simp [hx, hy]
theorem cp_ratG_dia_mem_principalCongruenceSubgroup (u : Pl F) (m : ℕ) (hm : 0 < m) (x y : Fˣ) (hx : ‖toV u (x : F) - 1‖ ≤ (SymplecticTransfer.qv u ^ m)⁻¹)
    (hy : ‖toV u (y : F) - 1‖ ≤ (SymplecticTransfer.qv u ^ m)⁻¹) : cp u (rationalToAdelicGL₄ F (Fin 2) (diagonalUnit₄ x y)).2 ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin 2) m := by
  refine (SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos hm).2 fun a b => ?_
  have q0 : 0 ≤ SymplecticTransfer.qv u ^ m := pow_nonneg (SymplecticTransfer.residueCard_pos₃ u).le _
  rw [localComponent_diagonalUnit_val]
  fin_cases a <;> fin_cases b <;> simp [inv_pow] at hx hy ⊢ <;> first | exact hx | exact hy | exact q0
theorem conj_mem (v : Pl F) (K : Subgroup (FiniteAdelicGL2 F)) (S : Finset (Pl F)) (V : ∀ u : Pl F, Set (GLv (Fin 2) u))
    (hV : ∀ u, V u ∈ 𝓝 1) (hK : ∀ g, (∀ u ∈ S, cp u g ∈ V u) → (∀ u ∉ S, cp u g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 2)) → g ∈ K)
    (M : Pl F → ℕ) (hM : ∀ u ∈ S, ∀ k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin 2) (M u), k ∈ V u) (d : FiniteAdelicGL2 F)
    (h1 : ∀ u, u ≠ v → cp u d ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 2)) (h2 : ∀ u ∈ S, u ≠ v → cp u d ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin 2) (M u))
    (k : FiniteAdelicGL2 F) (hk : k ∈ IntegralLevelAwayFrom (∅ : Finset (Pl F))) : k * off v d * k⁻¹ ∈ K := by
  refine hK _ (fun u hu => ?_) (fun u hu => ?_)
  · by_cases e : u = v
    · subst e; simp only [map_mul, map_inv, localComponent_awayFrom_self, mul_one, mul_inv_cancel]; exact mem_of_mem_nhds (hV u)
    · simp only [map_mul, map_inv, localComponent_awayFrom_of_ne e]
      exact hM u hu _ (SymplecticTransfer.principalCongruenceSubgroupGL_conj (component_mem_integralGL2_of_mem_level hk u) (h2 u hu e))
  · have hk' := component_mem_integralGL2_of_mem_level hk u
    by_cases e : u = v
    · subst e; simp only [map_mul, map_inv, localComponent_awayFrom_self, mul_one, mul_inv_cancel]; exact one_mem _
    · simp only [map_mul, map_inv, localComponent_awayFrom_of_ne e]
      exact mul_mem (mul_mem hk' (h1 u e)) (inv_mem hk')
end QuaternionJacquetLanglands.SpectralTestFunctions
namespace QuaternionJacquetLanglands
open QuaternionJacquetLanglands.SpectralTestFunctions
theorem alpha (hS : SimpleTraceFormula.AdelicGroupProperties) : ExistsPositiveLevelElement := by
  intro F _ _ _ v K hK
  have s := hS F 2
  obtain ⟨S, V, hV, hnhd⟩ := s.nhd K (hK.mem_nhds K.one_mem)
  choose M hM using fun u => SymplecticTransfer.exists_principalCongruenceSubgroupGL (v := u) (ι := Fin 2) (hV u)
  set N := 1 + ∑ u ∈ S, M u with hN
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  obtain ⟨a, h, a0, h0, hpos, hv, hu, hc, hw⟩ := exists_alpha v S N ⟨w, IsTotallyReal.isReal w⟩
  obtain ⟨α, rfl⟩ : ∃ α : Fˣ, (α : F) = a := ⟨Units.mk0 a a0, rfl⟩
  have hMN : ∀ u ∈ S, SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin 2) N ≤ SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin 2) (M u) := fun u hu =>
    SymplecticTransfer.principalCongruenceSubgroupGL_anti (by have := Finset.single_le_sum (fun u _ => Nat.zero_le (M u)) hu; omega)
  have one : ∀ u : Pl F, ‖toV u ((1 : Fˣ) : F) - 1‖ ≤ (SymplecticTransfer.qv u ^ N)⁻¹ := fun u => by
    simp only [Units.val_one, map_one, sub_self, norm_zero]; exact inv_nonneg.2 (pow_nonneg (SymplecticTransfer.residueCard_pos₃ u).le _)
  have one' : ∀ u : Pl F, ‖toV u ((1 : Fˣ) : F)‖ = 1 := fun u => by simp
  have N0 : 0 < N := by omega
  refine ⟨α, h, h0, fun f hf => ⟨hpos, hv, hu, fun k hk g => ⟨hf _ ?_ g, hf _ ?_ g⟩⟩,
    fun x y hab hx hy => eval_ne v α h ⟨w, IsTotallyReal.isReal w⟩ h0 hpos hv hu hw x y hab hx hy⟩
  · exact conj_mem v K S V hV (fun g p q => hnhd g p q) M (fun u _ => hM u) _
      (fun u e => dia_integralGLSubgroup u α 1 (hu u e) (one' u))
      (fun u hu' e => hMN u hu' (cp_ratG_dia_mem_principalCongruenceSubgroup u N N0 α 1 (hc u hu' e) (one u))) k hk
  · exact conj_mem v K S V hV (fun g p q => hnhd g p q) M (fun u _ => hM u) _
      (fun u e => dia_integralGLSubgroup u 1 α (one' u) (hu u e))
      (fun u hu' e => hMN u hu' (cp_ratG_dia_mem_principalCongruenceSubgroup u N N0 1 α (one u) (hc u hu' e))) k hk
end QuaternionJacquetLanglands
