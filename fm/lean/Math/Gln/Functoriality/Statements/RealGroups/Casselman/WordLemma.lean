import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.CasselmanWordLemma
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath
open LocalHarmonicAnalysis.Lr.C (mono_ind totalDegree_mul_le_add newton ex_ev sub_prA_mem_of_skew_of_single prA DiagonalMatrixUnit hD HH_eq_hD_single sum_prA_basis_eq_sum_HH trL)
structure AbMod (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] where
  D : Mx 𝕜 n →ₗ[ℝ] Module.End ℂ V
  br : ∀ X Y, D Y * D X = D (Y * X - X * Y) + D X * D Y
  ρ : GL (Fin n) 𝕜 → Module.End ℂ V
  DK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ Y v, ρ k (D Y v) = D (Ad k Y) (ρ k v)
  W : Submodule ℂ V
  fd : FiniteDimensional ℂ W
  W0 : W ≠ ⊥
  StableUnitary : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ w ∈ W, ρ k w ∈ W
  StableSkewHermitian : ∀ Y : Mx 𝕜 n, Yᴴ = -Y → ∀ w ∈ W, D Y w ∈ W
  irr : ∀ P : Submodule ℂ V, (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ w ∈ P, ρ k w ∈ P) → (∀ Y, ∀ w ∈ P, D Y w ∈ P) → P ≠ ⊥ → P = ⊤
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] (σ : AbMod 𝕜 n V)
def Kst (W : Submodule ℂ V) : Prop := ∀ Y : Mx 𝕜 n, Yᴴ = -Y → ∀ w ∈ W, σ.D Y w ∈ W
theorem sup_st {ι : Type} (p : ι → Submodule ℂ V) (T : Module.End ℂ V) (h : ∀ i, ∀ w ∈ p i, T w ∈ ⨆ i, p i) :
    ∀ w ∈ ⨆ i, p i, T w ∈ ⨆ i, p i := fun w hw => (iSup_le (a := (⨆ i, p i).comap T) h) hw
def PPd (D : Mx 𝕜 n →ₗ[ℝ] Module.End ℂ V) : ℕ → Mx 𝕜 n →ₗ[ℝ] Module.End ℂ V
  | 0 => trL.smulRight 1
  | k + 1 => ∑ i, LinearMap.mulLeft ℝ (D (bb i)) ∘ₗ PPd D k ∘ₗ LinearMap.mulRight ℝ (bb i)ᴴ
abbrev AbMod.PP := PPd σ.D
theorem tracePowerOfAction_succ (D : Mx 𝕜 n →ₗ[ℝ] Module.End ℂ V) (k Z) : PPd D (k + 1) Z = ∑ i, D (bb i) * PPd D k (Z * (bb i)ᴴ) := by simp [PPd]
theorem tracePower_succ (k Z) : σ.PP (k + 1) Z = ∑ i, (σ.D (bb i) : Module.End ℂ V) * σ.PP k (Z * (bb i)ᴴ) := tracePowerOfAction_succ _ _ _
def UUm : Submodule ℂ (Module.End ℂ V) := Submodule.span ℂ (insert 1 (range fun i => (σ.D (bb i) : Module.End ℂ V)))
theorem one_U : 1 ∈ UUm σ := Submodule.subset_span (.inl rfl)
theorem D_U (X) : (σ.D X : Module.End ℂ V) ∈ UUm σ := by
  rw [← sum_traceForm_smul_basis X, map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul]; exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (.inr ⟨i, rfl⟩))
theorem U_ind {d} (P : Submodule ℂ (Module.End ℂ V)) (h1 : UUm σ ^ d ≤ P) (h2 : ∀ X, ∀ T ∈ UUm σ ^ d, (σ.D X : Module.End ℂ V) * T ∈ P) :
    UUm σ ^ (d + 1) ≤ P := by
  rw [show UUm σ ^ (d + 1) = UUm σ * UUm σ ^ d from pow_succ' (UUm σ) d, Submodule.mul_le]
  intro A hA T hT
  refine (Submodule.span_le (p := P.comap (LinearMap.mulRight ℂ T))).2 ?_ hA
  rintro _ (rfl | ⟨i, rfl⟩)
  exacts [by simpa using h1 hT, h2 _ _ hT]
theorem U_zero (P : Submodule ℂ (Module.End ℂ V)) (h : 1 ∈ P) : UUm σ ^ 0 ≤ P := by
  rw [pow_zero, Submodule.one_eq_span]; exact Submodule.span_le.2 (by simpa)
theorem U_mul {i j} {S T} (h : S ∈ UUm σ ^ i) (h' : T ∈ UUm σ ^ j) : S * T ∈ UUm σ ^ (i + j) :=
  pow_add (UUm σ) i j ▸ Submodule.mul_mem_mul h h'
theorem U_D {j} (X) {T} (h' : T ∈ UUm σ ^ j) : (σ.D X : Module.End ℂ V) * T ∈ UUm σ ^ (j + 1) :=
  pow_succ' (UUm σ) j ▸ Submodule.mul_mem_mul (D_U σ X) h'
theorem U_mono : Monotone fun d : ℕ => UUm σ ^ d := monotone_nat_of_le_succ fun d T h => by
  have := Submodule.mul_mem_mul (one_U σ) h
  rw [one_mul] at this
  exact (show UUm σ ^ (d + 1) = UUm σ * UUm σ ^ d from pow_succ' (UUm σ) d).ge this
theorem U_one (d) : 1 ∈ UUm σ ^ d := U_mono σ (Nat.zero_le d) (by
  exact (show UUm σ ^ 0 = 1 from pow_zero (UUm σ)).ge <| Submodule.one_le.1 le_rfl)
theorem br (X Y) : (σ.D Y : Module.End ℂ V) * σ.D X = σ.D (Y * X - X * Y) + σ.D X * σ.D Y := σ.br X Y
theorem commutator_mem_filtration_pow (X) (d) : ∀ T ∈ UUm σ ^ d, T * σ.D X - σ.D X * T ∈ UUm σ ^ d := by
  change ∀ T ∈ UUm σ ^ d, T ∈ (UUm σ ^ d).comap (LinearMap.mulRight ℂ (σ.D X : Module.End ℂ V) - LinearMap.mulLeft ℂ (σ.D X : Module.End ℂ V))
  induction d with
  | zero => exact U_zero σ _ (by simp)
  | succ d ih =>
    refine U_ind σ _ (fun T h => U_mono σ d.le_succ (ih T h)) fun Y T h => ?_
    have := add_mem (U_D σ Y (show T * σ.D X - σ.D X * T ∈ _ from ih T h)) (U_D σ (Y * X - X * Y) h)
    rw [eq_sub_of_add_eq (br σ X Y).symm] at this
    show (σ.D Y : Module.End ℂ V) * T * σ.D X - σ.D X * (σ.D Y * T) ∈ UUm σ ^ (d + 1)
    convert this using 1
    simp only [mul_sub, sub_mul, mul_assoc]; abel
theorem tracePower_mem_filtration_pow (k) : ∀ Z, σ.PP k Z ∈ UUm σ ^ k := by
  induction k with
  | zero => exact fun Z => Submodule.smul_of_tower_mem _ (trL Z) (U_one σ 0)
  | succ k ih => exact fun Z => tracePower_succ σ k Z ▸ Submodule.sum_mem _ fun i _ => U_D σ _ (ih _)
set_option maxHeartbeats 1000000 in
open MvPolynomial in
theorem fin_cl (exists_PP_one_eq_smul : ∀ k, ∃ c : ℂ, ∀ v, σ.PP k 1 v = c • v) (cl : Submodule ℂ (V) → Submodule ℂ (V)) (c1 : ∀ U, U ≤ cl U) (c2 : ∀ U U', U ≤ cl U' → cl U ≤ cl U')
    (c3 : ∀ U, Kst σ U → ∀ i j c, i < j → ∀ y ∈ U, σ.D (single i j c) y ∈ cl U) :
    ∃ U0 : Submodule ℂ (V), FiniteDimensional ℂ U0 ∧ cl U0 = ⊤ := by
  let W := σ.W
  have fd : FiniteDimensional ℂ W := σ.fd
  have hW := σ.StableUnitary
  obtain ⟨u, uW, u0⟩ := (Submodule.ne_bot_iff _).1 σ.W0
  let F : ℕ → Submodule ℂ (V) := fun d => Submodule.map₂ LinearMap.id (UUm σ ^ d) W
  have Fm : ∀ {d T w}, T ∈ UUm σ ^ d → w ∈ W → T w ∈ F d := fun h h' => Submodule.apply_mem_map₂ _ h h'
  have Fi : ∀ {d} (P : Submodule ℂ (V)), (∀ T ∈ UUm σ ^ d, ∀ w ∈ W, T w ∈ P) → F d ≤ P := fun P h => Submodule.map₂_le.2 h
  have Fk : ∀ d, Kst σ (F d) := fun d Y hY => Fi (Submodule.comap (σ.D Y) _) fun T hT w hw => by
    have := sub_mem (Fm hT (σ.StableSkewHermitian Y hY w hw)) (Fm (commutator_mem_filtration_pow σ Y d T hT) hw)
    simpa using this
  let C : ℕ → Submodule ℂ (Module.End ℂ V) := fun d => ⨅ w : W, (cl (F d)).comap (LinearMap.applyₗ w.1)
  have mC : ∀ {d T}, T ∈ C d ↔ ∀ w ∈ W, T w ∈ cl (F d) := by simp [C]
  have UC : ∀ {d e T}, T ∈ UUm σ ^ d → d ≤ e → T ∈ C e := fun h l => mC.2 fun w hw => c1 _ (Fm (U_mono σ l h) hw)
  have kc : ∀ {i j e S T} X, S ∈ UUm σ ^ i → T ∈ UUm σ ^ j → i + j ≤ e → S * σ.D (X - prA X) * T ∈ C e :=
    fun {i j e S T} X hS hT l => by
      have a : (σ.D (X - prA X) : Module.End ℂ V) * (S * T) ∈ C e := mC.2 fun w hw =>
        sub_prA_mem_of_skew_of_single (((cl (F e)).restrictScalars ℝ).comap ((σ.D).flip ((S * T) w)))
          (fun Y hY => c1 _ (Fk e Y hY _ (Fm (U_mono σ l (U_mul σ hS hT)) hw)))
          (fun a b c h => c3 _ (Fk e) a b c h _ (Fm (U_mono σ l (U_mul σ hS hT)) hw)) X
      convert add_mem a (UC (U_mul σ (commutator_mem_filtration_pow σ (X - prA X) i S hS) hT) l) using 1
      simp only [mul_sub, sub_mul, mul_assoc]; abel
  obtain ⟨ev, he⟩ := ex_ev (A := Module.End ℂ V) (fun a => σ.D (DiagonalMatrixUnit 𝕜 a)) fun a b => by
    rw [br, show DiagonalMatrixUnit 𝕜 a * DiagonalMatrixUnit 𝕜 b - DiagonalMatrixUnit 𝕜 b * DiagonalMatrixUnit 𝕜 a = 0 by simp [HH_eq_hD_single, hD, diagonal_mul_diagonal, mul_comm], map_zero, zero_add]
  have eU : ∀ {j h}, totalDegree h ≤ j → ev h ∈ UUm σ ^ j := fun {j h} hh =>
    mono_ind ((UUm σ ^ j).comap ev.toLinearMap) (fun s hs => U_mono σ hs (by
      show ev (monomial s 1) ∈ UUm σ ^ ∑ a, s a
      clear hs
      induction s using Finsupp.induction_linear with
      | zero => exact (show ev (monomial 0 1) = 1 from map_one ev) ▸ U_one σ _
      | add s t a b =>
        have := U_mul σ a b
        rw [← map_mul, monomial_mul, one_mul] at this
        simpa only [Finsupp.add_apply, Finset.sum_add_distrib] using this
      | single a k =>
        rw [← X_pow_eq_monomial, map_pow, he]
        simpa [Finsupp.single_apply] using Submodule.pow_mem_pow _ (D_U σ (DiagonalMatrixUnit 𝕜 a)) k)) hh
  have tX : ∀ {j} {h : MvPolynomial (Fin n) ℂ} (a), totalDegree h ≤ j → totalDegree (h * X a) ≤ j + 1 :=
    fun a hh => totalDegree_mul_le_add hh (totalDegree_X a).le
  have ps : ∀ e k j h Z, totalDegree h ≤ j → j + k ≤ e + 1 →
      ev h * σ.PP k Z - ∑ a, (RCLike.re (Z a a) : ℝ) • ev (h * X a ^ k) ∈ C e := fun e k => by
    induction k with
    | zero => intro j h Z _ _; simp [PPd, trL, Finset.sum_smul, Finset.mul_sum]
    | succ k ih =>
      intro j h Z hh l
      have e1 := sum_prA_basis_eq_sum_HH ((LinearMap.mul ℝ (Module.End ℂ V)).compl₁₂ (σ.D) (σ.PP k ∘ₗ LinearMap.mulLeft ℝ Z))
      simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply, LinearMap.mulLeft_apply] at e1
      have a := (C e).sum_mem (t := Finset.univ) fun i _ => kc (bb i) (eU hh) (tracePower_mem_filtration_pow σ k (Z * (bb i)ᴴ)) (e := e) (by omega)
      have b := (C e).sum_mem (t := Finset.univ) fun a _ => ih (j + 1) _ (Z * DiagonalMatrixUnit 𝕜 a) (tX a hh) (by omega)
      convert add_mem a b using 1
      simp only [map_sub, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, e1, tracePower_succ, map_mul, he]
      rw [sub_add_sub_cancel]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a (fun b _ x => by simp [DiagonalMatrixUnit, mul_single_apply_of_ne, x]) (by simp)]
      simp [DiagonalMatrixUnit, pow_succ', he]
  have nw := fun e (l : n * n ≤ e) p => newton (fun e => (C e).comap ev.toLinearMap) (fun e p h => UC (eU h) le_rfl)
    (fun k j h hh => by
      obtain ⟨c, hc⟩ := exists_PP_one_eq_smul (k + 1)
      have := ps (j + k) (k + 1) j h 1 hh le_rfl
      rw [show σ.PP (k + 1) 1 = c • 1 from LinearMap.ext hc, mul_smul_comm, mul_one] at this
      have := sub_mem ((C _).smul_mem c (UC (eU hh) (Nat.le_add_right j k))) this
      simpa [psum, Finset.mul_sum] using this) l (p := p)
  have wd : ∀ e, n * n ≤ e → ∀ d j h, totalDegree h ≤ j → j + d ≤ e + 1 →
      UUm σ ^ d ≤ (C e).comap (LinearMap.mulLeft ℂ (ev h)) := fun e l d => by
    induction d with
    | zero => exact fun j h hh l' => U_zero σ _ (by simpa using nw e l h (hh.trans l'))
    | succ d ih =>
      refine fun j h hh l' => U_ind σ _ (ih j h hh (by omega)) fun Y T hT => ?_
      have b := (C e).sum_mem (t := Finset.univ) fun a _ => (C e).smul_of_tower_mem (RCLike.re (Y a a))
        (show ev (h * X a) * T ∈ C e from ih (j + 1) _ (tX a hh) (by omega) hT)
      show ev h * (σ.D Y * T) ∈ C e
      convert add_mem (kc Y (eU hh) hT (e := e) (by omega)) b using 1
      simp [prA, map_sum, he, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have all : ∀ d, F d ≤ cl (F (n * n)) := fun d => by
    induction d with
    | zero => exact Fi _ fun T hT w hw => c1 _ (Fm (U_mono σ (Nat.zero_le _) hT) hw)
    | succ d ih =>
      by_cases l : n * n ≤ d
      · refine Fi _ fun T hT w hw => c2 _ _ ih (mC.1 ?_ w hw)
        simpa using wd d l (d + 1) 0 1 (by simp) (by omega) hT
      · exact Fi _ fun T hT w hw => c1 _ (Fm (U_mono σ (by omega) hT) hw)
  refine ⟨F (n * n), Module.Finite.iff_fg.2 (Submodule.FG.map₂ _ (Submodule.FG.pow
    (Submodule.fg_span ((finite_range _).insert _)) _) (Module.Finite.iff_fg.1 fd)), eq_top_iff.2 ?_⟩
  have FK : ∀ d k (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)), UUm σ ^ d ≤ ⨅ w : W, (F d).comap (σ.ρ k ∘ₗ LinearMap.applyₗ w.1) := fun d k hk => by
    induction d with
    | zero => exact U_zero σ _ ((Submodule.mem_iInf _).2 fun w => show σ.ρ k w ∈ F 0 from by have := Fm (U_one σ 0) (hW k hk w w.2); exact this)
    | succ d ih =>
      have le : F d ≤ F (d + 1) := Fi _ fun T hT w hw => Fm (U_mono σ d.le_succ hT) hw
      refine U_ind σ _ (ih.trans (iInf_mono fun w => Submodule.comap_mono le)) fun Y T hT => (Submodule.mem_iInf _).2 fun w => ?_
      show σ.ρ k (σ.D Y (T w)) ∈ F (d + 1)
      rw [σ.DK k hk]
      exact Fi (Submodule.comap (σ.D (Ad k Y)) (F (d + 1))) (fun T hT w hw => by have := Fm (U_D σ (Ad k Y) hT) hw; exact this) ((Submodule.mem_iInf _).1 (ih hT) w)
  have FD : ∀ {d} Y, F d ≤ (F (d + 1)).comap (σ.D Y) := fun {d} Y => Fi _ fun T hT w hw => by
    have := Fm (U_D σ Y hT) hw
    exact this
  rw [← σ.irr (⨆ d, F d) (fun k hk => sup_st _ (σ.ρ k) fun d w hw => Submodule.mem_iSup_of_mem d
      (Fi ((F d).comap (σ.ρ k)) (fun T hT w hw => (Submodule.mem_iInf _).1 (FK d k hk hT) ⟨w, hw⟩) hw))
    (fun Y => sup_st _ (σ.D Y) fun d w hw => Submodule.mem_iSup_of_mem (d + 1) (FD Y hw))
    ((Submodule.ne_bot_iff _).2 ⟨u, Submodule.mem_iSup_of_mem 0 (Fm (U_one σ 0) uW), u0⟩)]
  exact iSup_le all
end AutomorphicRepComparison.CasselmanWordLemma
end
