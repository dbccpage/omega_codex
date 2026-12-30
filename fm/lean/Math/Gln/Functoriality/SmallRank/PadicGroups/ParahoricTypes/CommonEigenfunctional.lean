import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.CentralCharacter
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
section

open Module

namespace TameTaylorWilesSystems.ParahoricBlocks
noncomputable section

theorem eig_vec {ι : Type} (lam : ι → ℂ) : ∀ (n : ℕ) (P : Type) [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    (T : ι → Module.End ℂ P) (φ : P →ₗ[ℂ] ℂ), finrank ℂ P ≤ n → (∀ i j, T i * T j = T j * T i) → φ ≠ 0 →
    (∀ i z, φ (T i z) = lam i * φ z) → ∃ g : P, g ≠ 0 ∧ ∀ i, T i g = lam i • g := by
  intro n
  induction n with
  | zero =>
    intro P _ _ _ T φ hn _ h0 _
    have : Subsingleton P := (finrank_zero_iff (R := ℂ)).1 (by omega)
    exact (h0 (Subsingleton.elim _ _)).elim
  | succ n ih =>
    intro P _ _ _ T φ hn hc h0 hφ
    by_cases hs : ∀ i z, T i z = lam i • z
    · obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := by
        by_contra h; push Not at h; exact h0 (LinearMap.ext h)
      exact ⟨g, fun e => hg (by simp [e]), fun i => hs i g⟩
    push Not at hs
    obtain ⟨i0, z0, hz0⟩ := hs
    set S : Module.End ℂ P := T i0 - lam i0 • 1 with hS
    have hSz : S z0 ≠ 0 := by simpa [hS, sub_eq_zero] using hz0
    have cS : ∀ i z, T i (S z) = S (T i z) := fun i z => by
      have := LinearMap.congr_fun (hc i i0) z
      simp only [Module.End.mul_apply] at this
      simp [hS, this]
    have φS : ∀ z, φ (S z) = 0 := fun z => by simp [hS, hφ]
    by_cases hA : ∃ k ∈ LinearMap.ker S, φ k ≠ 0
    ·
      obtain ⟨k, hk, hk0⟩ := hA
      have st : ∀ i, ∀ x ∈ LinearMap.ker S, T i x ∈ LinearMap.ker S := fun i x hx => by
        rw [LinearMap.mem_ker] at hx ⊢; rw [← cS, hx, map_zero]
      have lt : finrank ℂ (LinearMap.ker S) < finrank ℂ P :=
        Submodule.finrank_lt (fun e => hSz (by
          have : z0 ∈ LinearMap.ker S := by rw [e]; trivial
          exact this))
      obtain ⟨g, g0, hg⟩ := ih (LinearMap.ker S) (fun i => (T i).restrict (st i)) (φ ∘ₗ (LinearMap.ker S).subtype)
        (by omega) (fun i j => LinearMap.ext fun x => Subtype.ext (by
          have := LinearMap.congr_fun (hc i j) x.1
          simp only [Module.End.mul_apply] at this
          exact this))
        (fun e => hk0 (by simpa using LinearMap.congr_fun e ⟨k, hk⟩))
        (fun i z => by simpa using hφ i z.1)
      exact ⟨g.1, fun e => g0 (Subtype.ext e), fun i => by simpa using congrArg Subtype.val (hg i)⟩
    · push Not at hA
      have nsurj : ¬ Function.Surjective S := fun h => h0 (LinearMap.ext fun z => by
        obtain ⟨w, rfl⟩ := h z; simp [φS])
      have ninj : ¬ Function.Injective S := fun h => nsurj (LinearMap.injective_iff_surjective.1 h)
      have st : ∀ i, ∀ x ∈ LinearMap.range S, T i x ∈ LinearMap.range S := fun i x hx => by
        obtain ⟨w, rfl⟩ := hx; exact ⟨T i w, (cS i w).symm⟩
      have lt : finrank ℂ (LinearMap.range S) < finrank ℂ P := Submodule.finrank_lt (fun e => nsurj
        (LinearMap.range_eq_top.1 e))
      let ψ0 : (P ⧸ LinearMap.ker S) →ₗ[ℂ] ℂ := (LinearMap.ker S).liftQ φ fun x hx => LinearMap.mem_ker.2 (hA x hx)
      let ψ : LinearMap.range S →ₗ[ℂ] ℂ := ψ0 ∘ₗ S.quotKerEquivRange.symm.toLinearMap
      have ψS : ∀ z, ψ ⟨S z, z, rfl⟩ = φ z := fun z => by
        have : S.quotKerEquivRange.symm ⟨S z, z, rfl⟩ = Submodule.Quotient.mk z := by
          rw [LinearEquiv.symm_apply_eq]; rfl
        simp only [ψ, ψ0, LinearMap.comp_apply, LinearEquiv.coe_coe, this]
        simp
      obtain ⟨g, g0, hg⟩ := ih (LinearMap.range S) (fun i => (T i).restrict (st i)) ψ (by omega)
        (fun i j => LinearMap.ext fun x => Subtype.ext (by
          have := LinearMap.congr_fun (hc i j) x.1
          simp only [Module.End.mul_apply] at this
          exact this))
        (fun e => h0 (LinearMap.ext fun z => by simpa [ψS] using LinearMap.congr_fun e ⟨S z, z, rfl⟩))
        (fun i z => by
          obtain ⟨_, w, rfl⟩ := z
          have e : (T i).restrict (st i) ⟨S w, w, rfl⟩ = ⟨S (T i w), T i w, rfl⟩ := Subtype.ext (cS i w)
          rw [e, ψS, ψS, hφ])
      exact ⟨g.1, fun e => g0 (Subtype.ext e), fun i => by simpa using congrArg Subtype.val (hg i)⟩

theorem eig_lin {ι E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (T : ι → Module.End ℂ E)
    (lam : ι → ℂ) (hc : ∀ i j, T i * T j = T j * T i) {w : E} (hw : w ≠ 0) (h : ∀ i, T i w = lam i • w) :
    ∃ f : E →ₗ[ℂ] ℂ, f ≠ 0 ∧ ∀ i z, f (T i z) = lam i * f z := by
  obtain ⟨g, g0, hg⟩ := eig_vec lam _ (Module.Dual ℂ E) (fun i => (T i).dualMap) (Module.Dual.eval ℂ E w) le_rfl
    (fun i j => LinearMap.ext fun f => LinearMap.ext fun z => by
      have := LinearMap.congr_fun (hc j i) z
      simp only [Module.End.mul_apply] at this
      simp [this])
    (fun e => hw ((Module.forall_dual_apply_eq_zero_iff ℂ w).1 fun f => by simpa using LinearMap.congr_fun e f))
    (fun i z => by simp [h i])
  exact ⟨g, g0, fun i z => by simpa using LinearMap.congr_fun (hg i) z⟩

open LocalHarmonicAnalysis.Jac SymplecticTransfer SymplecticTransfer.LB in
theorem eig_fun {L Q : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [AddCommGroup Q] [Module ℂ Q]
    (σ : Representation ℂ L Q) (ha : Admis σ) (hcomm : ∀ a b : L, a * b = b * a) {J : Subgroup L}
    (hJo : IsOpen (J : Set L)) (hJ : IsCompact (J : Set L)) {w : Q} (hw : w ≠ 0) (hwJ : w ∈ fx σ J) (lam : L → ℂ)
    (hl : ∀ l, σ l w = lam l • w) : ∃ f : Q →ₗ[ℂ] ℂ, f ≠ 0 ∧ ∀ l z, f (σ l z) = lam l * f z := by
  have := fd_adm ha hJo
  have hs := ha.1
  have st : ∀ l, ∀ x ∈ fx σ J, σ l x ∈ fx σ J := fun l x hx j hj => by
    rw [← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply, hx j hj]
  obtain ⟨f, f0, hf⟩ := eig_lin (E := fx σ J) (fun l => (σ l).restrict (st l)) lam
    (fun a b => LinearMap.ext fun x => Subtype.ext (by
      simp only [Module.End.mul_apply, LinearMap.coe_restrict_apply]
      rw [← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply]))
    (w := ⟨w, hwJ⟩) (fun e => hw (congrArg Subtype.val e)) (fun l => Subtype.ext (by simpa using hl l))
  have ec : ∀ l x, ej hs hJ (σ l x) = σ l (ej hs hJ x) := fun l x => by
    refine ej_eq_of_mem_fx_of_sub_mem_cv hs hJ (st l _ (ej_mem_fx hs hJ x)) ?_
    rw [← map_sub]
    exact action_mem_coinvariantsKer_of_conj (fun a ha => by rwa [hcomm l a, mul_inv_cancel_right]) (ej_sub_mem_cv hs hJ x)
  let E : Q →ₗ[ℂ] fx σ J := LinearMap.codRestrict _ (ej hs hJ) (ej_mem_fx hs hJ)
  refine ⟨f ∘ₗ E, fun e => f0 (LinearMap.ext fun x => ?_), fun l z => ?_⟩
  · have : E x.1 = x := Subtype.ext (ej_eq_self_of_mem_fx hs hJ x.2)
    simpa [this] using LinearMap.congr_fun e x.1
  · have : E (σ l z) = (σ l).restrict (st l) (E z) := Subtype.ext (ec l z)
    simp only [LinearMap.comp_apply, this, hf]
end
end TameTaylorWilesSystems.ParahoricBlocks
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain

namespace TameTaylorWilesSystems
noncomputable section
namespace ParahoricBlocks
open IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅
open SymplecticTransfer.LB (cv fx action_sub_mem_coinvariantsKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

def ns (a : ℕ) : Fin a → ℤ := ∑ j ∈ Finset.range (a + 1), nj a j

theorem ns_antitone (a : ℕ) : Antitone (ns a) := fun i k h => by
  simp only [ns, Finset.sum_apply]
  exact Finset.sum_le_sum fun j _ => nj_antitone a j h

theorem ns_add_one_le_of_lt {i k : Fin a} (h : i < k) : ns a k + 1 ≤ ns a i := by
  have h' : i.val < k.val := h
  have e : ∑ j ∈ Finset.range (a + 1), (nj a j i - nj a j k) = ns a i - ns a k := by
    simp only [ns, Finset.sum_apply, Finset.sum_sub_distrib]
  have hv : nj a k.val i - nj a k.val k = 1 := by simp [nj, firstS_mem, h']
  have : (1 : ℤ) ≤ ns a i - ns a k := by
    rw [← e, ← hv]
    exact Finset.single_le_sum (f := fun j => nj a j i - nj a j k) (s := Finset.range (a + 1))
      (fun j _ => sub_nonneg.2 (nj_antitone a j h.le)) (Finset.mem_range.2 (Nat.lt_succ_of_lt k.2))
  omega

theorem conj_val' (ϖ : (Fv v)ˣ) (n : Fin a → ℤ) (g : Gv v a) (i k : Fin a) :
    (uniformiserDiagonal₂ ϖ n * g * (uniformiserDiagonal₂ ϖ n)⁻¹).val i k = ((ϖ ^ (n i - n k) : (Fv v)ˣ) : Fv v) * g.val i k := by
  have e0 := dia_neg_inv_eq_dia ϖ (-n)
  rw [neg_neg] at e0
  have := conj_val ϖ (-n) g i k
  rw [dia_neg_inv_eq_dia, ← e0] at this
  rw [this]
  congr 3
  simp only [Pi.neg_apply]; ring

theorem v_zpow {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) (m : ℤ) :
    Valued.v ((ϖ ^ m : (Fv v)ˣ) : Fv v) = WithZero.exp (-m) := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul]
  simp

theorem exists_bd (u : Matrix (Fin a) (Fin a) (Fv v)) : ∃ M : ℕ, ∀ i k, Valued.v (u i k) ≤ WithZero.exp (M : ℤ) := by
  obtain ⟨M, hM⟩ := ((Finset.univ : Finset (Fin a × Fin a)).image
    fun p => (WithZero.log (Valued.v (u p.1 p.2))).toNat).exists_le
  refine ⟨M, fun i k => ?_⟩
  have := hM _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, k)))
  by_cases h0 : Valued.v (u i k) = 0
  · rw [h0]; exact zero_le
  · rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
    simp only at this
    omega

theorem eventually_UT_dia_conj {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {u : Gv v a} (h1 : ∀ i k : Fin a, k ≤ i → u.val i k = (1 : Matrix _ _ (Fv v)) i k) :
    ∃ k0 : ℕ, ∀ k ≥ k0, IsIntegralUnitriangular (uniformiserDiagonal₂ ϖ (k • ns a) * u * (uniformiserDiagonal₂ ϖ (k • ns a))⁻¹).val := by
  obtain ⟨M, hM⟩ := exists_bd u.val
  refine ⟨M, fun k hk => ⟨fun i l h => ?_, fun i => ?_, fun i l => ?_⟩⟩
  · rw [conj_val', h1 i l h.le, Matrix.one_apply_ne (fun e => by simp [e] at h), mul_zero]
  · rw [conj_val', h1 i i le_rfl, Matrix.one_apply_eq]; simp
  · rw [conj_val']
    rcases lt_or_ge i l with h | h
    · rw [map_mul, v_zpow hϖ]
      refine (mul_le_mul_right (hM i l) _).trans ?_
      rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
      have g := ns_add_one_le_of_lt h
      simp only [Pi.smul_apply, nsmul_eq_mul]
      have hk' : (M : ℤ) ≤ k := by exact_mod_cast hk
      nlinarith
    · rw [h1 i l h]
      by_cases e : i = l
      · subst e; simp
      · rw [Matrix.one_apply_ne e, mul_zero, map_zero]; exact zero_le

abbrev UpperUnipotentGroup₃ (v : HeightOneSpectrum (𝓞 K)) (a : ℕ) : Subgroup (Gv v a) := SymplecticTransfer.unipotentRadicalGL (ns a) (Fv v)

theorem unipotent_entry_eq_one_of_le {u : Gv v a} (hu : u ∈ UpperUnipotentGroup₃ v a) (i k : Fin a) (h : k ≤ i) :
    u.val i k = (1 : Matrix _ _ (Fv v)) i k := SymplecticTransfer.mem_unipotentRadicalGL.1 hu i k (ns_antitone a h)

theorem conj_big {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {u : Gv v a} (hu : u ∈ UpperUnipotentGroup₃ v a) :
    ∃ k0 : ℕ, ∀ k ≥ k0, uniformiserDiagonal₂ ϖ (k • ns a) * u * (uniformiserDiagonal₂ ϖ (k • ns a))⁻¹ ∈ (IntegralUnitriangularGroup : Subgroup (Gv v a)) := by
  obtain ⟨k1, h1⟩ := eventually_UT_dia_conj hϖ (unipotent_entry_eq_one_of_le hu)
  obtain ⟨k2, h2⟩ := eventually_UT_dia_conj hϖ (unipotent_entry_eq_one_of_le (inv_mem hu))
  refine ⟨max k1 k2, fun k hk => ⟨h1 k (le_of_max_le_left hk), ?_⟩⟩
  have := h2 k (le_of_max_le_right hk)
  convert this using 2
  group

theorem fin_conj {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) (S : Finset (Gv v a)) (hS : (S : Set (Gv v a)) ⊆ UpperUnipotentGroup₃ v a) :
    ∃ k : ℕ, ∀ u ∈ S, uniformiserDiagonal₂ ϖ (k • ns a) * u * (uniformiserDiagonal₂ ϖ (k • ns a))⁻¹ ∈ (IntegralUnitriangularGroup : Subgroup (Gv v a)) := by
  have : ∀ u : Gv v a, ∃ k0 : ℕ, u ∈ UpperUnipotentGroup₃ v a → ∀ k ≥ k0,
      uniformiserDiagonal₂ ϖ (k • ns a) * u * (uniformiserDiagonal₂ ϖ (k • ns a))⁻¹ ∈ (IntegralUnitriangularGroup : Subgroup (Gv v a)) := fun u => by
    by_cases h : u ∈ UpperUnipotentGroup₃ v a
    · obtain ⟨k, hk⟩ := conj_big hϖ h; exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun e => (h e).elim⟩
  choose k0 hk0 using this
  exact ⟨S.sup k0, fun u hu => hk0 u (hS hu) _ (Finset.le_sup hu)⟩

theorem exists_finset_mem_coinvariantKernel {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V} {U : Subgroup G}
    {x : V} (hx : x ∈ cv π U) :
    ∃ S : Finset G, (S : Set G) ⊆ U ∧ ∀ J : Subgroup G, (S : Set G) ⊆ J → x ∈ cv π J := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨a, ha, ξ, rfl⟩ := h; exact ⟨{a}, by simpa, fun J h => action_sub_mem_coinvariantsKer (by simpa using h) ξ⟩
  | zero => exact ⟨∅, by simp, fun _ _ => zero_mem _⟩
  | add x y _ _ a b =>
    obtain ⟨S, h1, h2⟩ := a; obtain ⟨S', h3, h4⟩ := b
    exact ⟨S ∪ S', by simp [h1, h3], fun J h => by
      rw [Finset.coe_union, Set.union_subset_iff] at h; exact add_mem (h2 J h.1) (h4 J h.2)⟩
  | smul c x _ a => obtain ⟨S, h1, h2⟩ := a; exact ⟨S, h1, fun J h => Submodule.smul_mem _ c (h2 J h)⟩

theorem nle (x : Fv v) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := Valued.toNormedField.norm_le_one_iff

theorem Nn_eq : ((IntegralUnitriangularGroup : Subgroup (Gv v a)) : Set (Gv v a)) =
    ((LocalHarmonicAnalysis.Jac.glD v (Fin a)).K : Set (Gv v a)) ∩ ((LocalHarmonicAnalysis.Jac.glD v (Fin a)).U (ns a) : Set (Gv v a)) := by
  ext g
  constructor
  · intro h
    refine ⟨SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i k => (nle _).2 (h.1.2.2 i k), fun i k => (nle _).2 (h.2.2.2 i k)⟩,
      SymplecticTransfer.mem_unipotentRadicalGL.2 fun i k hik => ?_⟩
    by_cases e : i = k
    · subst e; rw [Matrix.one_apply_eq]; exact h.1.2.1 i
    · rw [Matrix.one_apply_ne e]
      refine h.1.1 i k (lt_of_le_of_ne ?_ (Ne.symm e))
      by_contra c
      exact absurd (ns_add_one_le_of_lt (not_le.1 c)) (by omega)
  · rintro ⟨h1, h2⟩
    have h1' := SymplecticTransfer.mem_integralGLSubgroup.1 h1
    have h2 : g ∈ UpperUnipotentGroup₃ v a := h2
    have ut : ∀ g : Gv v a, g ∈ UpperUnipotentGroup₃ v a → (∀ i k, ‖g.val i k‖ ≤ 1) → IsIntegralUnitriangular g.val := fun g hg hi =>
      ⟨fun i k h => by rw [unipotent_entry_eq_one_of_le hg i k h.le, Matrix.one_apply_ne (fun e => by simp [e] at h)],
        fun i => by rw [unipotent_entry_eq_one_of_le hg i i le_rfl, Matrix.one_apply_eq], fun i k => (nle _).1 (hi i k)⟩
    exact ⟨ut g h2 h1'.1, ut g⁻¹ (inv_mem h2) h1'.2⟩

theorem Nn_cpt : IsCompact ((IntegralUnitriangularGroup : Subgroup (Gv v a)) : Set (Gv v a)) := by
  rw [Nn_eq]
  exact (LocalHarmonicAnalysis.Jac.glD v (Fin a)).K_cpt.inter_right ((LocalHarmonicAnalysis.Jac.glD v (Fin a)).U_closed (ns a))
end ParahoricBlocks
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain

namespace TameTaylorWilesSystems
noncomputable section
namespace ParahoricBlocks
open IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅
open SymplecticTransfer.LB (cv fx action_sub_mem_coinvariantsKer)
open LocalHarmonicAnalysis.Jac (ej ej_mem_fx ej_eq_self_of_mem_fx ej_eq_zero_of_mem_cv)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (Gv v a) V}

abbrev ps (v : HeightOneSpectrum (𝓞 K)) (χ : Fin a → Fv v → ℂ) : Gv v a → ℂ := chB v (fun i => i.val) χ

theorem le_unipotentSubgroup : (IntegralUnitriangularGroup : Subgroup (Gv v a)) ≤ UpperUnipotentGroup₃ v a := fun _ h => by
  have : _ ∈ ((IntegralUnitriangularGroup : Subgroup (Gv v a)) : Set (Gv v a)) := h
  rw [Nn_eq] at this
  exact this.2

theorem nsmul_ns_antitone (k : ℕ) : Antitone (k • ns a) := fun i l h => by
  simp only [Pi.smul_apply, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (ns_antitone a h) (Nat.cast_nonneg k)

section
variable (hF : T.FinIdx)
include hF

theorem chI {χ : Fin a → Fv v → ℂ} (hχ : ∀ j, IsTameChar v (χ j)) : ChI (IwahoriSubgroup₃ v a) (ps v χ) :=
  have hI := hF K v a (fun i => i.val) (fun i => i.val) 1
  ⟨(hI.2.2 ℂ a χ hχ).1, (hI.2.2 ℂ a χ hχ).2.1⟩

theorem chT {χ : Fin a → Fv v → ℂ} (hχ : ∀ j, IsTameChar v (χ j)) (ϖ : (Fv v)ˣ) (n : Fin a → ℤ) :
    ChT (IwahoriSubgroup₃ v a) (ps v χ) (uniformiserDiagonal₂ ϖ n) :=
  ((hF K v a (fun i => i.val) (fun i => i.val) 1).2.2 ℂ a χ hχ).2.2 ϖ n

theorem not_mem_coinvariantKernel_of_eigen (hs : SymplecticTransfer.Smooth ρ) {χ : Fin a → Fv v → ℂ} (hχ : ∀ j, IsTameChar v (χ j)) {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ)
    {y : V} (hy : y ∈ Iso ρ (IwahoriSubgroup₃ v a) (ps v χ)) (y0 : y ≠ 0)
    (hE : ∀ k : ℕ, ∃ c : ℂ, c ≠ 0 ∧ hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) (ps v χ) (uniformiserDiagonal₂ ϖ (k • ns a)) y = c • y) :
    y ∉ cv ρ (UpperUnipotentGroup₃ v a) := by
  intro hc
  obtain ⟨S, hS, hS2⟩ := exists_finset_mem_coinvariantKernel hc
  obtain ⟨k, hk⟩ := fin_conj hϖ S hS
  set t := uniformiserDiagonal₂ ϖ (k • ns a) with ht
  obtain ⟨c, c0, hcy⟩ := hE k
  let C : Subgroup (Gv v a) := (IntegralUnitriangularGroup : Subgroup (Gv v a)).map (MulAut.conj t⁻¹).toMonoidHom
  have mC : ∀ n ∈ (IntegralUnitriangularGroup : Subgroup (Gv v a)), t⁻¹ * n * t ∈ C := fun n hn =>
    ⟨n, hn, by simp⟩
  have hCc : IsCompact (C : Set (Gv v a)) := by
    have := (LocalHarmonicAnalysis.Jac.glD v (Fin a)).tg
    exact (Nn_cpt (v := v) (a := a)).image (by
      show Continuous fun g : Gv v a => t⁻¹ * g * t⁻¹⁻¹
      fun_prop)
  have yC : y ∈ cv ρ C := hS2 C fun u hu => by
    have := mC _ (hk u hu)
    simpa [mul_assoc] using this
  obtain ⟨X, hX, hN⟩ := reps_N hF hϖ (nsmul_ns_antitone (a := a) k)
  have ch := chI (v := v) hF hχ
  have ct := chT hF hχ ϖ (k • ns a)
  have hW := heckeOp_mem_isotypic ρ ch ct hX hy
  have eW := heckeOp_eq_sum_reps ρ ch ct hX hy
  set W := hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) (ps v χ) (uniformiserDiagonal₂ ϖ (k • ns a)) y with hWd
  have eW' : W = ∑ x ∈ X, ρ (x * t) y := by
    rw [eW]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h1 : ps v χ x⁻¹ = 1 := blockChar_eq_one_of_unitriangular hχ (inv_mem (hN x hx)).1
    rw [h1, one_smul]
  set Z := ρ t⁻¹ W with hZ
  have fZ : Z ∈ fx ρ C := by
    rintro _ ⟨n, hn, rfl⟩
    have e1 : ρ n W = W := by
      have := (mem_Iso ρ).1 hW n (Nn_le hF hn)
      rwa [show ps v χ n = 1 from blockChar_eq_one_of_unitriangular hχ hn.1, one_smul] at this
    show ρ (t⁻¹ * n * t⁻¹⁻¹) (ρ t⁻¹ W) = ρ t⁻¹ W
    rw [← Module.End.mul_apply, ← map_mul, show t⁻¹ * n * t⁻¹⁻¹ * t⁻¹ = t⁻¹ * n by group, map_mul,
      Module.End.mul_apply, e1]
  have eZ : Z = ∑ x ∈ X, ρ (t⁻¹ * x * t) y := by
    rw [hZ, eW', map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Module.End.mul_apply, ← map_mul, mul_assoc]
  have cZ : Z ∈ cv ρ C := by
    rw [eZ]
    refine sum_mem fun x hx => ?_
    have := action_sub_mem_coinvariantsKer (π := ρ) (mC x (hN x hx)) y
    simpa using add_mem this yC
  have Z0 : Z = 0 := by
    rw [← ej_eq_self_of_mem_fx hs hCc fZ]; exact ej_eq_zero_of_mem_cv hs hCc cZ
  have W0 : W = 0 := by
    have : ρ t Z = W := by
      rw [hZ, ← Module.End.mul_apply, ← map_mul]; simp
    rw [← this, Z0, map_zero]
  rw [hcy] at W0
  exact y0 ((smul_eq_zero.1 W0).resolve_left c0)

theorem exists_ne_zero_hecke_eigenvalue_nsmul {χ : Fin a → Fv v → ℂ} (hχ : ∀ j, IsTameChar v (χ j)) {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ)
    {y : V} (hy : y ∈ Iso ρ (IwahoriSubgroup₃ v a) (ps v χ)) {u : ℕ → ℂ}
    (hu : ∀ j ≤ a, u j ≠ 0 ∧ hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) (ps v χ) (diagonalPowerOnSet ϖ (firstS a j)) y = u j • y) (k : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) (ps v χ) (uniformiserDiagonal₂ ϖ (k • ns a)) y = c • y := by
  let E : (Fin a → ℤ) → Prop := fun n => Antitone n ∧
    ∃ c : ℂ, c ≠ 0 ∧ hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) (ps v χ) (uniformiserDiagonal₂ ϖ n) y = c • y
  have add : ∀ n n', E n → E n' → E (n + n') := fun n n' ⟨h1, c, c0, hc⟩ ⟨h2, c', c0', hc'⟩ =>
    ⟨h1.add h2, c * c', mul_ne_zero c0 c0', by
      rw [← (uComm hF K v a ℂ V ρ χ ϖ n n' hχ hϖ h1 h2 y hy).2, hc', map_smul, hc, smul_smul, mul_comm]⟩
  have e1 : ∀ j ≤ a, E (nj a j) := fun j hj => ⟨nj_antitone a j, u j, (hu j hj).1, (hu j hj).2⟩
  have e2 : ∀ m ≤ a, E (∑ j ∈ Finset.range (m + 1), nj a j) := fun m => by
    induction m with
    | zero => intro _; rw [Finset.sum_range_one]; exact e1 0 (Nat.zero_le _)
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      exact add _ _ (ih (by omega)) (e1 _ hm)
  have e0 : E 0 := by
    have : nj a 0 = 0 := funext fun i => by simp [nj, firstS_mem]
    rw [← this]; exact e1 0 (Nat.zero_le _)
  have e3 : ∀ k : ℕ, E (k • ns a) := fun k => by
    induction k with
    | zero => rw [zero_smul]; exact e0
    | succ k ih => rw [succ_nsmul]; exact add _ _ ih (e2 a le_rfl)
  exact (e3 k).2

theorem eigen_sub_mem_coinvariantKernel {χ : Fin a → Fv v → ℂ} (hχ : ∀ j, IsTameChar v (χ j)) {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {j : ℕ} (hj : j ≤ a)
    {y : V} (hy : y ∈ Iso ρ (IwahoriSubgroup₃ v a) (ps v χ)) {c : ℂ}
    (hc : hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) (ps v χ) (diagonalPowerOnSet ϖ (firstS a j)) y = c • y) :
    c • y - ((Ideal.absNorm v.asIdeal : ℂ) ^ (j * (a - j))) • ρ (diagonalPowerOnSet ϖ (firstS a j)) y ∈ cv ρ (UpperUnipotentGroup₃ v a) := by
  obtain ⟨X, hX, hN, hcard⟩ := reps_first hF hϖ hj
  have hX' : Reps (IwahoriSubgroup₃ v a) (uniformiserDiagonal₂ ϖ (nj a j)) X := hX
  have e : hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) (ps v χ) (uniformiserDiagonal₂ ϖ (nj a j)) y = _ :=
    heckeOp_eq_sum_reps ρ (chI (v := v) hF hχ) (chT hF hχ ϖ _) hX' hy
  rw [← hc, show diagonalPowerOnSet ϖ (firstS a j) = uniformiserDiagonal₂ ϖ (nj a j) from rfl, e]
  have : ((Ideal.absNorm v.asIdeal : ℂ) ^ (j * (a - j))) • ρ (uniformiserDiagonal₂ ϖ (nj a j)) y =
      ∑ _x ∈ X, ρ (uniformiserDiagonal₂ ϖ (nj a j)) y := by
    rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℂ]; push_cast; rfl
  rw [this, ← Finset.sum_sub_distrib]
  refine sum_mem fun x hx => ?_
  have h1 : ps v χ x⁻¹ = 1 := blockChar_eq_one_of_unitriangular hχ (inv_mem (hN x hx)).1
  rw [h1, one_smul, map_mul, Module.End.mul_apply]
  exact action_sub_mem_coinvariantsKer (le_unipotentSubgroup (hN x hx)) _
end
end ParahoricBlocks
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain

namespace TameTaylorWilesSystems
noncomputable section
namespace ParahoricBlocks
open IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅
open SymplecticTransfer.LB (cv fx action_sub_mem_coinvariantsKer action_mem_coinvariantsKer_of_conj)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem nlt (x : Fv v) : ‖x‖ < 1 ↔ Valued.v x < 1 := Valued.toNormedField.norm_lt_one_iff

def od (t : (Fv v)ˣ) : ℤ := - WithZero.log (Valued.v (t : Fv v))

theorem v_ne (t : (Fv v)ˣ) : Valued.v (t : Fv v) ≠ 0 := (Valuation.ne_zero_iff _).2 t.ne_zero

theorem valued_eq_exp_neg_order (t : (Fv v)ˣ) : Valued.v (t : Fv v) = WithZero.exp (- od t) := by
  rw [od, neg_neg, WithZero.exp_log (v_ne t)]

theorem order_mul₂ (s t : (Fv v)ˣ) : od (s * t) = od s + od t := by
  simp only [od, Units.val_mul, map_mul]
  rw [WithZero.log_mul (v_ne s) (v_ne t)]; ring

def up (ϖ : (Fv v)ˣ) (t : (Fv v)ˣ) : (Fv v)ˣ := t * ϖ ^ (- od t)

theorem up_mul (ϖ s t : (Fv v)ˣ) : up ϖ (s * t) = up ϖ s * up ϖ t := by
  simp only [up, order_mul₂, neg_add, zpow_add]
  exact mul_mul_mul_comm _ _ _ _

theorem v_up {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) (t : (Fv v)ˣ) : Valued.v (up ϖ t : Fv v) = 1 := by
  rw [up, Units.val_mul, map_mul, valued_eq_exp_neg_order, v_zpow hϖ, ← WithZero.exp_add]; simp

theorem od_eq_zero_of_valued_eq_one {t : (Fv v)ˣ} (h : Valued.v (t : Fv v) = 1) : od t = 0 := by
  simp [od, h]

theorem order_uniformiser {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) : od ϖ = 1 := by
  unfold Unif at hϖ
  rw [od, hϖ, WithZero.log_exp]; simp

theorem up_unit (ϖ : (Fv v)ˣ) {t : (Fv v)ˣ} (h : Valued.v (t : Fv v) = 1) : up ϖ t = t := by
  simp [up, od_eq_zero_of_valued_eq_one h]

theorem tame_ne {χ : Fv v → ℂ} (hχ : IsTameChar v χ) {t : (Fv v)ˣ} (h : Valued.v (t : Fv v) = 1) : χ t ≠ 0 := fun e => by
  have := hχ.2.1 t (t⁻¹ : (Fv v)ˣ) h (by
    rw [Units.val_inv_eq_inv_val, map_inv₀, h, inv_one])
  rw [e, zero_mul, Units.mul_inv, hχ.1] at this
  exact one_ne_zero this

theorem mkChr {χ : Fv v → ℂ} (hχ : IsTameChar v χ) {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {c : ℂ} (c0 : c ≠ 0) :
    ∃ Ξ : (Fv v)ˣ →* ℂˣ, Continuous Ξ ∧ (∀ t : (Fv v)ˣ, Valued.v (t : Fv v) = 1 → (Ξ t : ℂ) = χ t) ∧ (Ξ ϖ : ℂ) = c := by
  let f : (Fv v)ˣ →* ℂ :=
    { toFun := fun t => c ^ od t * χ (up ϖ t)
      map_one' := by
        have h1 : Valued.v ((1 : (Fv v)ˣ) : Fv v) = 1 := by simp
        rw [od_eq_zero_of_valued_eq_one h1, up_unit ϖ h1]; simp [hχ.1]
      map_mul' := fun s t => by
        rw [order_mul₂, up_mul, zpow_add₀ c0, Units.val_mul, hχ.2.1 _ _ (v_up hϖ s) (v_up hϖ t)]; ring }
  have fv : ∀ t, f t = c ^ od t * χ (up ϖ t) := fun _ => rfl
  refine ⟨f.toHomUnits, ?_, fun t ht => ?_, ?_⟩
  · refine continuous_of_continuousAt_one _ ((continuousAt_const (y := 1)).congr ?_)
    have ho : IsOpen {t : (Fv v)ˣ | Valued.v ((t : Fv v) - 1) < 1} := by
      have : IsOpen {x : Fv v | Valued.v x < 1} := by
        have e : {x : Fv v | Valued.v x < 1} = {x : Fv v | ‖x‖ < 1} :=
          Set.ext fun x => (nlt x).symm
        rw [e]; exact isOpen_lt continuous_norm continuous_const
      exact this.preimage (Units.continuous_val.sub continuous_const)
    filter_upwards [ho.mem_nhds (by simp)] with t ht
    have h1 : Valued.v (t : Fv v) = 1 := by
      have := Valuation.map_one_add_of_lt (v := Valued.v) ht
      simpa using this
    ext
    rw [MonoidHom.coe_toHomUnits, fv, od_eq_zero_of_valued_eq_one h1, up_unit ϖ h1, hχ.2.2 _ ht]; simp
  · rw [MonoidHom.coe_toHomUnits, fv, od_eq_zero_of_valued_eq_one ht, up_unit ϖ ht]; simp
  · have e : up ϖ ϖ = 1 := by simp [up, order_uniformiser hϖ]
    rw [MonoidHom.coe_toHomUnits, fv, order_uniformiser hϖ, e]; simp [hχ.1]

def dgU (d : Fin a → (Fv v)ˣ) : Gv v a :=
  ⟨Matrix.diagonal fun i => (d i : Fv v), Matrix.diagonal fun i => (((d i)⁻¹ : (Fv v)ˣ) : Fv v),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩

theorem localDiagonal_val (d : Fin a → (Fv v)ˣ) : (dgU d).val = Matrix.diagonal fun i => (d i : Fv v) := rfl
theorem localDiagonal_inv_val (d : Fin a → (Fv v)ˣ) : ((dgU d)⁻¹).val = Matrix.diagonal fun i => (((d i)⁻¹ : (Fv v)ˣ) : Fv v) := rfl
theorem localDiagonal_mul (d e : Fin a → (Fv v)ˣ) : dgU (d * e) = dgU d * dgU e := Units.ext (by
  simp [localDiagonal_val, Matrix.diagonal_mul_diagonal])
theorem uniformiserDiagonal_eq (ϖ : (Fv v)ˣ) (n : Fin a → ℤ) : uniformiserDiagonal₂ ϖ n = dgU fun i => ϖ ^ n i := Units.ext rfl

theorem blockCharacter_localDiagonal {χ : Fin a → Fv v → ℂ} (d : Fin a → (Fv v)ˣ) :
    chB v (fun i => i.val) χ (dgU d) = ∏ i, χ i (d i) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  have : Subsingleton {k : Fin a // k.val = i.val} := ⟨fun p q => Subtype.ext (Fin.ext (p.2.trans q.2.symm))⟩
  rw [blockDet, Matrix.det_eq_elem_of_subsingleton _ (⟨i, rfl⟩ : {k : Fin a // k.val = i.val})]
  simp [localDiagonal_val]

section
variable (hF : T.FinIdx)
include hF
theorem localDiagonal_mem_iwahoriSubgroup {e : Fin a → (Fv v)ˣ} (h : ∀ i, Valued.v (e i : Fv v) = 1) : dgU e ∈ IwahoriSubgroup₃ v a := by
  refine (memIw hF).2 ⟨fun i k => ⟨?_, ?_⟩, fun i k hik => ?_⟩
  · by_cases c : i = k
    · subst c; simp [localDiagonal_val, h]
    · rw [localDiagonal_val, Matrix.diagonal_apply_ne _ c, map_zero]; exact zero_le
  · by_cases c : i = k
    · subst c
      rw [localDiagonal_inv_val, Matrix.diagonal_apply_eq, Units.val_inv_eq_inv_val, map_inv₀, h, inv_one]
    · rw [localDiagonal_inv_val, Matrix.diagonal_apply_ne _ c, map_zero]; exact zero_le
  · rw [localDiagonal_val, Matrix.diagonal_apply_ne _ hik.ne', map_zero]; exact zero_lt_one
end
end ParahoricBlocks
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain

namespace TameTaylorWilesSystems
noncomputable section
namespace ParahoricBlocks
open IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅
open SymplecticTransfer.LB (cv fx action_sub_mem_coinvariantsKer action_mem_coinvariantsKer_of_conj)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (Gv v a) V}

theorem ns_injective : Function.Injective (ns a) := fun i k e => by
  rcases lt_trichotomy i k with h | h | h
  · have := ns_add_one_le_of_lt h; omega
  · exact h
  · have := ns_add_one_le_of_lt h; omega

theorem localDiagonal_conj_mem_unipotent (d : Fin a → (Fv v)ˣ) {u : Gv v a} (hu : u ∈ UpperUnipotentGroup₃ v a) : dgU d * u * (dgU d)⁻¹ ∈ UpperUnipotentGroup₃ v a :=
  (LocalHarmonicAnalysis.Jac.glD v (Fin a)).conj_mem_unipotentRadical₂ (ns a) (dgU d) (fun i k h => by
    show (dgU d).val i k = 0
    rw [localDiagonal_val, Matrix.diagonal_apply_ne _ (fun e => by simp [e] at h)]) u hu

theorem localDiagonal_apply_mem_coinvariantKernel (d : Fin a → (Fv v)ˣ) {z : V} (hz : z ∈ cv ρ (UpperUnipotentGroup₃ v a)) : ρ (dgU d) z ∈ cv ρ (UpperUnipotentGroup₃ v a) :=
  action_mem_coinvariantsKer_of_conj (fun u hu => localDiagonal_conj_mem_unipotent d hu) hz

theorem dia_apply_mem_cv (ϖ : (Fv v)ˣ) (n : Fin a → ℤ) {z : V} (hz : z ∈ cv ρ (UpperUnipotentGroup₃ v a)) : ρ (uniformiserDiagonal₂ ϖ n) z ∈ cv ρ (UpperUnipotentGroup₃ v a) := by
  rw [uniformiserDiagonal_eq]; exact localDiagonal_apply_mem_coinvariantKernel _ hz

theorem nj_succ_eq_single_add (i : Fin a) : nj a (i.val + 1) = Pi.single i 1 + nj a i.val := by
  funext k
  simp only [nj, firstS_mem, Pi.add_apply, Pi.single_apply]
  by_cases e : k = i
  · subst e; simp
  · have : k.val ≠ i.val := fun h => e (Fin.ext h)
    by_cases h : k.val < i.val
    · rw [if_pos (by omega), if_pos h, if_neg e]; simp
    · rw [if_neg (by omega), if_neg h, if_neg e]; simp

theorem Q_single {ϖ : (Fv v)ˣ} {y : V} {τ : ℕ → ℂ} (h0 : ∀ j ≤ a, τ j ≠ 0)
    (hτ : ∀ j ≤ a, ρ (uniformiserDiagonal₂ ϖ (nj a j)) y - τ j • y ∈ cv ρ (UpperUnipotentGroup₃ v a)) (i : Fin a) :
    ρ (uniformiserDiagonal₂ ϖ (Pi.single i 1)) y - (τ (i.val + 1) / τ i.val) • y ∈ cv ρ (UpperUnipotentGroup₃ v a) := by
  have hi : i.val ≤ a := i.2.le
  have A := hτ (i.val + 1) i.2
  have B := dia_apply_mem_cv ϖ (Pi.single i 1) (hτ i.val hi)
  have e : ρ (uniformiserDiagonal₂ ϖ (nj a (i.val + 1))) y = ρ (uniformiserDiagonal₂ ϖ (Pi.single i 1)) (ρ (uniformiserDiagonal₂ ϖ (nj a i.val)) y) := by
    rw [nj_succ_eq_single_add, dia_add_eq_mul, map_mul, Module.End.mul_apply]
  have C := Submodule.smul_mem _ (τ i.val)⁻¹ (sub_mem A B)
  convert C using 1
  rw [e, map_sub, map_smul]
  have := h0 _ hi
  simp only [smul_sub, smul_smul, div_eq_mul_inv, mul_comm (τ (i.val + 1)), inv_mul_cancel₀ this, one_smul]
  abel

def ph (c : Fin a → ℂ) (n : Fin a → ℤ) : ℂ := ∏ i, c i ^ n i

theorem cocharacterMonomial_add {c : Fin a → ℂ} (c0 : ∀ i, c i ≠ 0) (n m : Fin a → ℤ) : ph c (n + m) = ph c n * ph c m := by
  simp only [ph, Pi.add_apply, zpow_add₀ (c0 _), Finset.prod_mul_distrib]

theorem cocharacterMonomial_zero (c : Fin a → ℂ) : ph c 0 = 1 := by simp [ph]

theorem ph_neg_mul_ph {c : Fin a → ℂ} (c0 : ∀ i, c i ≠ 0) (n : Fin a → ℤ) : ph c (-n) * ph c n = 1 := by
  rw [← cocharacterMonomial_add c0, neg_add_cancel, cocharacterMonomial_zero]

theorem uniformiserDiagonal_zero₂ (ϖ : (Fv v)ˣ) : uniformiserDiagonal₂ ϖ (0 : Fin a → ℤ) = 1 := Units.ext (by
  simp [uniformiserDiagonal₂])

theorem Q_all {ϖ : (Fv v)ˣ} {y : V} {c : Fin a → ℂ} (c0 : ∀ i, c i ≠ 0)
    (h : ∀ i, ρ (uniformiserDiagonal₂ ϖ (Pi.single i 1)) y - c i • y ∈ cv ρ (UpperUnipotentGroup₃ v a)) (n : Fin a → ℤ) :
    ρ (uniformiserDiagonal₂ ϖ n) y - ph c n • y ∈ cv ρ (UpperUnipotentGroup₃ v a) := by
  let S : AddSubgroup (Fin a → ℤ) :=
    { carrier := {n | ρ (uniformiserDiagonal₂ ϖ n) y - ph c n • y ∈ cv ρ (UpperUnipotentGroup₃ v a)}
      zero_mem' := by simp [uniformiserDiagonal_zero₂, cocharacterMonomial_zero]
      add_mem' := fun {n m} hn hm => by
        have := add_mem (dia_apply_mem_cv ϖ n hm) (Submodule.smul_mem _ (ph c m) hn)
        show ρ (uniformiserDiagonal₂ ϖ (n + m)) y - ph c (n + m) • y ∈ cv ρ (UpperUnipotentGroup₃ v a)
        convert this using 1
        rw [dia_add_eq_mul, map_mul, Module.End.mul_apply, map_sub, map_smul, cocharacterMonomial_add c0, smul_sub, mul_comm, mul_smul]
        abel
      neg_mem' := fun {n} hn => by
        have := Submodule.smul_mem _ (- ph c (-n)) (dia_apply_mem_cv ϖ (-n) hn)
        show ρ (uniformiserDiagonal₂ ϖ (-n)) y - ph c (-n) • y ∈ cv ρ (UpperUnipotentGroup₃ v a)
        convert this using 1
        have e : ρ (uniformiserDiagonal₂ ϖ (-n)) (ρ (uniformiserDiagonal₂ ϖ n) y) = y := by
          rw [← Module.End.mul_apply, ← map_mul, ← dia_add_eq_mul, neg_add_cancel, uniformiserDiagonal_zero₂, map_one]; rfl
        rw [map_sub, e, map_smul, smul_sub, smul_smul, neg_mul, ph_neg_mul_ph c0]
        simp only [neg_smul, one_smul]
        abel }
  have gen : ∀ i, (Pi.single i 1 : Fin a → ℤ) ∈ S := fun i => by
    show _ ∈ cv ρ (UpperUnipotentGroup₃ v a)
    have : ph c (Pi.single i 1) = c i := by
      rw [ph, Finset.prod_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [this]; exact h i
  have : n ∈ S := by
    rw [← Finset.univ_sum_single n]
    refine sum_mem fun i _ => ?_
    have : (Pi.single i (n i) : Fin a → ℤ) = n i • Pi.single i 1 := by
      funext k; simp [Pi.single_apply]
    rw [this]
    exact zsmul_mem (gen i) _
  exact this

theorem diag_all (hF : T.FinIdx) {χ : Fin a → Fv v → ℂ} (hχ : ∀ j, IsTameChar v (χ j)) {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ)
    {y : V} (hy : y ∈ Iso ρ (IwahoriSubgroup₃ v a) (ps v χ)) {c : Fin a → ℂ} (c0 : ∀ i, c i ≠ 0)
    (h : ∀ i, ρ (uniformiserDiagonal₂ ϖ (Pi.single i 1)) y - c i • y ∈ cv ρ (UpperUnipotentGroup₃ v a)) (Ξ : Fin a → (Fv v)ˣ →* ℂˣ)
    (h1 : ∀ i (t : (Fv v)ˣ), Valued.v (t : Fv v) = 1 → (Ξ i t : ℂ) = χ i t) (h2 : ∀ i, (Ξ i ϖ : ℂ) = c i)
    (d : Fin a → (Fv v)ˣ) : ρ (dgU d) y - ((∏ i, Ξ i (d i) : ℂˣ) : ℂ) • y ∈ cv ρ (UpperUnipotentGroup₃ v a) := by
  let n : Fin a → ℤ := fun i => od (d i)
  let e : Fin a → (Fv v)ˣ := fun i => up ϖ (d i)
  have he : ∀ i, Valued.v (e i : Fv v) = 1 := fun i => v_up hϖ _
  have hd : dgU d = uniformiserDiagonal₂ ϖ n * dgU e := by
    rw [uniformiserDiagonal_eq, ← localDiagonal_mul]
    congr 1
    funext i
    simp [e, n, up]
  have e1 : ρ (dgU e) y = (∏ i, χ i (e i)) • y := by
    rw [(mem_Iso ρ).1 hy _ (localDiagonal_mem_iwahoriSubgroup hF he), ps, blockCharacter_localDiagonal]
  have e2 : ((∏ i, Ξ i (d i) : ℂˣ) : ℂ) = (∏ i, χ i (e i)) * ph c n := by
    rw [Units.coe_prod, ph, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : d i = ϖ ^ n i * e i := by simp [e, n, up]
    rw [this, map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val, h2, h1 i _ (he i), mul_comm]
  have := Submodule.smul_mem _ (∏ i, χ i (e i)) (Q_all c0 h n)
  convert this using 1
  rw [hd, map_mul, Module.End.mul_apply, e1, map_smul, e2, smul_sub, smul_smul]
end ParahoricBlocks
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain

namespace TameTaylorWilesSystems
noncomputable section
namespace ParahoricBlocks
open IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅
open SymplecticTransfer.LB (cv fx action_sub_mem_coinvariantsKer action_mem_coinvariantsKer_of_conj)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (Gv v a) V}

theorem exists_localDiagonal_of_mem_levi {g : Gv v a} (hg : g ∈ LocalHarmonicAnalysis.Jac.weightLeviGL v (ns a)) : ∃ d : Fin a → (Fv v)ˣ, g = dgU d := by
  have h1 := LocalHarmonicAnalysis.Jac.mem_weightLeviGL.1 hg
  have e : g.val = Matrix.diagonal fun i => g.val i i := Matrix.ext fun i k => by
    by_cases c : i = k
    · subst c; simp
    · rw [Matrix.diagonal_apply_ne _ c]; exact h1 i k fun e => c (ns_injective e)
  have hd : ∏ i, g.val i i ≠ 0 := by
    rw [← Matrix.det_diagonal, ← e]; exact g.det_ne_zero
  have ne : ∀ i, g.val i i ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 hd i (Finset.mem_univ i)
  exact ⟨fun i => Units.mk0 _ (ne i), Units.ext (by rw [localDiagonal_val]; exact e)⟩

theorem localDiagonal_inj {d e : Fin a → (Fv v)ˣ} (h : dgU d = dgU e) : d = e := funext fun i => Units.ext (by
  have := congrArg (fun g : Gv v a => g.val i i) h
  simpa [localDiagonal_val] using this)

theorem ex_fun (hs : SymplecticTransfer.Smooth ρ) (hi : SymplecticTransfer.Irred ρ) {y : V} (hy : y ∉ cv ρ (UpperUnipotentGroup₃ v a)) (lam : (Fin a → (Fv v)ˣ) → ℂ)
    (h1 : ∀ d, ρ (dgU d) y - lam d • y ∈ cv ρ (UpperUnipotentGroup₃ v a))
    (h2 : ∀ d : Fin a → (Fv v)ˣ, (∀ i, Valued.v ((d i : Fv v) - 1) < 1) → ρ (dgU d) y = y) :
    ∃ l : V →ₗ[ℂ] ℂ, l ≠ 0 ∧ (∀ u ∈ UpperUnipotentGroup₃ v a, ∀ z, l (ρ u z) = l z) ∧ ∀ d z, l (ρ (dgU d) z) = lam d * l z := by
  let D := LocalHarmonicAnalysis.Jac.glD v (Fin a)
  have hμ : ns a ∈ D.Λ := trivial
  have eU : D.U (ns a) = UpperUnipotentGroup₃ v a := Subgroup.comap_id _
  have ha := D.jac_adm (D.irr_adm hs hi) hμ
  choose dd hdd using fun l : D.L (ns a) => exists_localDiagonal_of_mem_levi (v := v) (a := a) l.2
  have hcomm : ∀ p q : D.L (ns a), p * q = q * p := fun p q => Subtype.ext (by
    show p.1 * q.1 = q.1 * p.1
    rw [hdd p, hdd q, ← localDiagonal_mul, ← localDiagonal_mul, mul_comm])
  have hw : (Submodule.Quotient.mk y : V ⧸ cv ρ (D.U (ns a))) ≠ 0 := fun e => hy (by
    rw [← eU]; exact (Submodule.Quotient.mk_eq_zero _).1 e)
  have hwJ : (Submodule.Quotient.mk y : V ⧸ cv ρ (D.U (ns a))) ∈ fx (D.jac ρ (ns a)) ((D.levi (ns a) hμ).J 1) := by
    intro l hl
    rw [LocalHarmonicAnalysis.Jac.JD.jac_mk]
    congr 1
    have hl' : l.1 ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) 1 := hl
    rw [hdd l]
    refine h2 _ fun i => ?_
    have := hl'.1 i i
    rw [hdd l, localDiagonal_val, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, pow_one] at this
    exact (nlt _).1 (this.trans_lt (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v)))
  obtain ⟨f, f0, hf⟩ := eig_fun (D.jac ρ (ns a)) ha hcomm ((D.levi (ns a) hμ).J_open 1) ((D.levi (ns a) hμ).J_cpt 1)
    hw hwJ (fun l => lam (dd l)) fun l => by
      rw [LocalHarmonicAnalysis.Jac.JD.jac_mk, ← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq, ← neg_mem_iff, neg_sub, eU, hdd l]
      exact h1 _
  refine ⟨f ∘ₗ (cv ρ (D.U (ns a))).mkQ, fun e => f0 (LinearMap.ext fun z => ?_), fun u hu z => ?_, fun d z => ?_⟩
  · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    exact LinearMap.congr_fun e z
  · simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
    congr 1
    rw [Submodule.Quotient.eq]
    exact action_sub_mem_coinvariantsKer (eU ▸ hu) z
  · have hl : dgU d ∈ D.L (ns a) := LocalHarmonicAnalysis.Jac.mem_weightLeviGL.2 fun i k c => by
      show (dgU d).val i k = 0
      rw [localDiagonal_val, Matrix.diagonal_apply_ne _ (fun e => c (congrArg _ e))]
    have e : dd ⟨_, hl⟩ = d := localDiagonal_inj (hdd ⟨_, hl⟩).symm
    have := hf ⟨_, hl⟩ (Submodule.Quotient.mk z)
    rw [LocalHarmonicAnalysis.Jac.JD.jac_mk, e] at this
    exact this
end ParahoricBlocks
end
end TameTaylorWilesSystems
end
