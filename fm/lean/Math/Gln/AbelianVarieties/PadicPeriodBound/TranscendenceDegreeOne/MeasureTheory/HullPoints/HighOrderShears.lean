import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ParameterGrid
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShearsOfJets
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.SmallPolynomials

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc variableMap₂ FunOf Indep)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.N (mx Tri)
open PeriodBoundJetGap (Fld)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {c : Rc A 𝕂 k ℛ 𝒞}
open JetTheory.FiniteVariables U Rc HullContext MvPolynomial
namespace To
variable {V σ σ' P : Type} [Fintype V] [Fintype σ] [Fintype σ'] [Fintype P] {h : HullContext c V} {ν : ExponentialSizeIndexSets c.b} {G : Nam V σ} {𝒯 : HullAuxiliaryType V} {H : ℕ → ℕ}
theorem prod_eq {K : Type} [CommRing K] {e : V → ℕ} (n : K) (w : V → K) (s m : ExponentBox₅ e) :
    ∏ u, (n * w u + n * (s u : ℕ)) ^ (m u : ℕ) * n ^ (e u - m u) = (∏ u, n ^ e u) * ∏ u, (w u + (s u : ℕ)) ^ (m u : ℕ) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun u _ => by rw [← mul_add, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (m u).2.le]
variable (h) in
def tm (N : ∀ j, 𝓞 (c.F.L j)) (a : ∀ j, ν.ι j → V → 𝓞 (c.F.L j)) : Mat (fun j => 𝓞 (c.F.L j)) (((one c.b).mul ν).mul h.e.ix) ((c.O h.e).mul ν) := fun j y x =>
  if y.1.2 = x.2 then ∏ u, (a j y.1.2 u + N j * (y.2 u : ℕ)) ^ (x.1.2 u : ℕ) * N j ^ (h.e.e j u - x.1.2 u) else 0
variable {N : ∀ j, 𝓞 (c.F.L j)} {a : ∀ j, ν.ι j → V → 𝓞 (c.F.L j)} {ψ : PolynomialModuleFamily c.F.L V ν}
theorem shear_evaluation_of_diagonal (X : h.HullReadingLaws) (e : ∀ j F, ψ j F = diagonal fun p => aeval (fun u => (N j : c.F.L j)⁻¹ * a j p u) F) (l : ∀ᶠ j in c.UU, N j ≠ 0 ∧ True) {x} (m : x ∈ h.Eqv 𝒯) :
    IsQuasiIsomorphism₂ (k := c.F.L) (fun j => PeriodBoundConeSystems.up (tm h N a j)) ∧ c.K.S.op (fun j => PeriodBoundConeSystems.up (tm h N a j)) (c.K.S.cp 1 x) = c.K.S.cp (ν := h.e.ix) (fun j s => 𝒯 j (s ·)) (h.vl ψ x) := by
  let t : Mat c.F.L (((one c.b).mul ν).mul h.e.ix) ((c.O h.e).mul ν) := fun j y x => ψ j (∏ u, (.X u + (y.2 u : ℕ)) ^ (x.1.2 u : ℕ)) y.1.2 x.2
  obtain ⟨q, ev⟩ := X.ev ν ψ 𝒯 t fun _ _ _ => rfl
  have n0 : ∀ᶠ j in c.UU, (∏ u, (N j : c.F.L j) ^ h.e.e j u) ≠ 0 := l.mono fun j l => Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (by simpa using l.1)
  have q₁ := (IsQuasiIsomorphism₂.unit (θ := fun j => (∏ u, (N j : c.F.L j) ^ h.e.e j u) • 1) (n0.mono fun j n => (n.isUnit.map (algebraMap _ _)).imp fun _ z =>
    z.trans (Algebra.algebraMap_eq_smul_one _))).mul q
  simp only [smul_mul, Matrix.one_mul] at q₁
  have nr := IsNearMatrix.of_eq (θ := fun j => (∏ u, (N j : c.F.L j) ^ h.e.e j u) • t j) (θ' := fun j => PeriodBoundConeSystems.up (tm h N a j)) (l.mono fun j l => Matrix.ext fun y x => show (∏ u, (N j : c.F.L j) ^ h.e.e j u) *
      ψ j (∏ u, (.X u + (y.2 u : ℕ)) ^ (x.1.2 u : ℕ)) y.1.2 x.2 = _ by
    have n : (N j : c.F.L j) ≠ 0 := by simpa using l.1
    rw [e, diagonal_apply]
    change _ = algebraMap (𝓞 (c.F.L j)) (c.F.L j) (ite _ _ _)
    split_ifs
    · simp only [map_prod, map_mul, map_pow, map_add, map_natCast, aeval_X]
      exact (prod_eq _ (fun u => (N j : c.F.L j)⁻¹ * a j y.1.2 u) y.2 x.1.2).symm.trans (by simp only [mul_inv_cancel_left₀ n])
    · rw [mul_zero, map_zero])
  exact ⟨q₁.nr nr, (congrFun ((c.K.S.op_nr _ _ q₁ nr).trans (c.K.S.op_smul _ _ q n0)) _).trans (ev x m)⟩
theorem eventually_house_shearMatrix_le (C : ℕ) (l : ∀ᶠ j in c.UU, N j ≠ 0 ∧ c.sc 1 j ≤ 1 * H j ∧ ∃ m : ℝ, 0 ≤ m ∧ c.sc 2 j * m ≤ C * H j ∧ ∀ s : c.F.L j →+* ℂ, ‖s (N j)‖ ≤ Real.exp m ∧
      ∀ p u, ∀ i ≤ c.Q j, ‖s (a j p u + N j * i : 𝓞 (c.F.L j))‖ ≤ Real.exp m) : ∀ᶠ j in c.UU, HasEntriesOfHouseLe ((card V * C : ℕ) * c.hb H j) (tm h N a j) := by
    filter_upwards [l, h.sq, h.e_eq] with j ⟨_, _, m, m0, b, l⟩ sq e y x s
    have b := b.trans (mul_le_mul_of_nonneg_left (le_max_right (c.b.H₀ j ^ 2) _) C.cast_nonneg)
    change ‖(s.comp (algebraMap (𝓞 (c.F.L j)) _)) (ite _ _ _)‖ ≤ _
    split_ifs
    · rw [map_prod, norm_prod, Nat.cast_mul, mul_assoc, Real.exp_nat_mul, ← Finset.card_univ, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun u _ => le_trans ?_ (Real.exp_le_exp.2 b)
      rw [map_mul, map_pow, map_pow, norm_mul, norm_pow, norm_pow, Real.exp_nat_mul, ← e u, ← pow_mul_pow_sub (Real.exp m) (x.1.2 u).2.le]
      gcongr
      exacts [(l s).2 _ _ _ ((y.2 u).2.le.trans (sq u)), (l s).1]
    · rw [map_zero, norm_zero]; positivity
theorem shearMatrix_reduction (cv : h.CvG) {o d} (hd : DepthCondition k d) (g : c.Gd G) {v} (i : c.WindowInRange v) (q₃ : IsQuasiIsomorphism₂ (k := (c.pl v).K) fun j => (tm h N a j).map (v j).ρ) {y} (s : IntegerPointFamily V ((one c.b).mul ν))
    (r : (c.pl v).S.op (evG _ h.e) y = (c.pl v).S.par (ι := c.O h.e) fun j s => nameJetAtPlace v (dp o d) G j fun u => (s.2 u : ℕ))
    (hs : ∀ᶠ j in c.UU, ∀ p u, (v j).ρ (a j p.2 u) = (v j).ρ (N j) * ((s j p u : ℤ) : (v j).k)) : (c.pl v).S.op (fun j => (tm h N a j).map (v j).ρ) ((c.pl v).S.cp 1 y) =
      zp v (dp o d) (ι := ((one c.b).mul ν).mul h.e.ix) fun j r => taylorCoeffAt₂ (k := k) (G j) fun u => s j r.1 u + (r.2 u : ℕ) := by
  obtain ⟨ti, cv⟩ := cv v σ o d G i hd (g.1 v i)
  have n : ∀ᶠ j in c.UU, (c.D₁ ^ 2) j ≠ 0 := D₁_pos.mono fun _ p => (pow_pos p 2).ne'
  have un : ∀ᶠ j in c.UU, IsUnit (evG (c.pl v).K h.e j ⊗ₖ (1 : Matrix (ν.ι j) _ _)) := (i.vd h.sq).mono fun _ e => Matrix.IsUnit.kronecker (isUnit_gridEval_of_vandermonde e) isUnit_one
  have q' := q₃.mul (IsQuasiIsomorphism₂.unit (ι := (c.O h.e).mul ν) (un.mono fun _ => isUnit_nonsing_inv_iff.2))
  have z := cv _ _ _ _ _ q' (twI_ev (ι := (c.O h.e).mul ν) (κ := ((one c.b).mul ν).mul h.e.ix) n (w := fun j y u => (y.1.2 u : ℕ)) (w' := fun j y u => s j y.1 u + (y.2 u : ℕ)) (g := fun j y r => if y.2 = r then 1 else 0)
    (g' := fun j y r => if y.1.2 = r then ∏ u, (v j).ρ (N j) ^ h.e.e j u else 0) (fun j => ⟨fun y => (y.2, y.1.2), fun y => (((), y.2), y.1), fun _ => rfl, fun _ => rfl⟩)
    ((un.and hs).mono fun j e => ⟨e.1, fun y z => by simp [evG, one_apply], fun y z => by
      simp only [tm, map_apply, apply_ite (v j).ρ, map_prod, map_mul, map_pow, map_add, map_natCast, e.2, map_zero, prod_eq, Equiv.coe_fn_mk, ite_mul, zero_mul,
        Int.cast_add, Int.cast_natCast]⟩) fun ε e => by
    filter_upwards [h.e_eq, (c.sc_sc c.C (r := 0) (i := 3) (i' := 2) (by omega) (by have := c.E_pos; omega)).real ε⁻¹] with j z l u
    exact ⟨BoxSides.pos _ _ _, z u ▸ (inv_mul_le_iff₀ e).1 (by simpa [D₁] using l)⟩)
  refine Eq.trans ?_ ((congrArg _ (((copy_operator_comm _ (i.admissible_gridEvaluation h.sq) 1 _).symm.trans (congrArg _ r)).trans (((c.pl v).S.partition_copy 1 _ (ti _ _)).trans (congrArg _ (funext₂ fun _ _ => one_smul Ren _))))).trans z)
  rw [← Sys.op_mul _ _ _ q' (.unit un)]
  exact (congrFun (Sys.op_nr _ _ _ q₃ (.of_eq (un.mono fun j e => (nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 e)).symm))) _).symm
theorem copies_mem_untwisted {ι μ : ExponentialSizeIndexSets c.b} {s : RenamingFamily μ} {z : c.K.S.X ι} (m : c.K.S.cp s z ∈ c.BoundedElements₂ H _) : c.K.S.cp (ν := μ) 1 z ∈ c.BoundedElements₂ H _ :=
  (congrArg _ (c.K.S.rename_one₂ 1 (.of_forall fun _ => rfl) z)).subst (motive := (· ∈ c.BoundedElements₂ H _)) ((twist_copy (S := c.g.m.ms) s⁻¹ s 1 1 (fun _ _ => by simp) z).subst (motive := (· ∈ c.BoundedElements₂ H _))
    (c.g.toGlobalLocalConeSystem.gr_mem _ _ _ _ (c.heightBound_admissible H) (fb (ι := ι.mul μ) (G := fun _ => GG Name) (f := fun _ a => a.2) s⁻¹) _ m))
theorem read (X : h.HullReadingLaws) (u : h.Hul) (cv : h.CvG) {o d} (hd : DepthCondition k d) (g : c.Gd G) (t : c.Sft 𝒯 G)
    (e : ∀ j F, ψ j F = diagonal fun p => aeval (fun u => (N j : c.F.L j)⁻¹ * a j p u) F) (mo : c.most ≤ Most c.b c.F (c.hb H)) (C : ℕ)
    (l : ∀ᶠ j in c.UU, N j ≠ 0 ∧ c.sc 1 j ≤ 1 * H j ∧ ∃ m : ℝ, 0 ≤ m ∧ c.sc 2 j * m ≤ C * H j ∧ ∀ s : c.F.L j →+* ℂ, ‖s (N j)‖ ≤ Real.exp m ∧
      ∀ p u, ∀ i ≤ c.Q j, ‖s (a j p u + N j * i : 𝓞 (c.F.L j))‖ ≤ Real.exp m) :
    c.K.S.cp (ν := h.e.ix) 1 (h.vl ψ (h.hp o d G)) ∈ c.BoundedElements₂ H _ ∧ ∀ᶠ v in c.most, ∀ s : IntegerPointFamily V ((one c.b).mul ν),
      (∀ᶠ j in c.UU, ∀ p u, (v j).ρ (a j p.2 u) = (v j).ρ (N j) * ((s j p u : ℤ) : (v j).k)) → c.red v (h.vl ψ (h.hp o d G)) = zp v (dp o d) fun j r => taylorCoeffAt₂ (k := k) (G j) (s j r) := by
  obtain ⟨q, ev⟩ := shear_evaluation_of_diagonal X e (l.mono fun _ l => ⟨l.1, trivial⟩) (u.eqv o d G 𝒯 hd g t)
  obtain ⟨m, -, r⟩ := (u.ex o d G hd g).1
  refine ⟨copies_mem_untwisted (ev.subst (motive := (· ∈ c.BoundedElements₂ H _)) ((c.g.toGlobalLocalConeSystem.int_mem _ _ _ _ _ (c.heightBound_admissible H) q (eventually_house_shearMatrix_le C l) _).2
    (c.g.toGlobalLocalConeSystem.cp_mem _ _ _ 1 (c.heightBound_admissible H) _ (boundedElements_mono 1 (l.mono fun _ l => l.2.1) _ m)))), ?_⟩
  filter_upwards [r, most_in, mo (quasiIso_for_most_places (c.heightBound_admissible H) q (eventually_house_shearMatrix_le C l))] with v r i q₃ s hs
  refine ((c.pl v).S.cp_iso (ν := h.e.ix) fun j x => 𝒯 j (x ·)).1.injective (Eq.trans ?_ ((shearMatrix_reduction cv hd g i q₃ s r hs).trans (copies_twisted_eq_jets_shifted i g t h.sq s).symm))
  exact (c.g.toGlobalLocalConeSystem.red_cp _ _ _ _ _).symm.trans ((congrArg (c.red v) ev).symm.trans ((c.g.toGlobalLocalConeSystem.red_int v _ _ _ q₃ _).trans (congrArg _ (c.g.toGlobalLocalConeSystem.red_cp _ _ _ _ _))))
open TE
theorem exists_common_shift_of_disjoint (M : c.Nms V) {N : c.PartialDegreeName V σ} {N' : c.PartialDegreeName V σ'} (dj : c.DisjointNames N.I N'.I) : ∃ T, c.Sft T N.G ∧ c.Sft T N'.G := by
  obtain ⟨T, s₁, r₁⟩ := M.tw N
  obtain ⟨T', s₂, r₂⟩ := M.tw N'
  have t₁ : c.Sft (T * T') N.G := fun s l ε p => ((s₁ s l ε p).and dj).mono fun j a => by
    have : vm (fun j => (T * T') j (s j)) N.G j = vm (fun j => T j (s j)) N.G j := congrArg (variableMap₂ (T j (s j))) (JetTheory.Renaming.varMove_eq_of_disjoint (r₂ j (s j)) a.2.symm ((M.lo N).2 j))
    rw [this]; exact a.1
  have t₂ : c.Sft (T * T') N'.G := fun s l ε p => ((s₂ s l ε p).and dj).mono fun j a => by
    have : variableMap₂ (T j (s j)) (shiftName s N'.G j) = shiftName s N'.G j := JetTheory.Renaming.varMove_eq_of_disjoint (r₁ j (s j)) a.2 fun _ _ e => _root_.funext fun p =>
      congrArg (aeval _) (congrFun ((M.lo N').2 j e) p)
    refine ⟨a.1.1.variableMap₅ (T j (s j)), a.1.2.1, le_of_eq_of_le ?_ a.1.2.2⟩
    rw [← JetTheory.prob_renameVar (T j (s j)) (JetTheory.Vars.loc₂ a.1.1 a.1.2.1 (· ≠ ·))]
    exact congrArg _ (_root_.funext fun ω => congrArg (_ ≠ ·) (congrFun this ω).symm)
  exact ⟨_, t₁, t₂⟩
theorem nz_most (h : HullContext c V) (z : Cen c V P) (mo : c.most ≤ Most c.b c.F (c.hb fun j => c.Q j / c.τ j)) :
    ∀ᶠ v in c.most, ∀ᶠ j in c.UU, (v j).ρ (z.N j) ≠ 0 := have l := low h z; Eventually.mono (mo (quasiIso_for_most_places (ι := one c.b) (κ := one c.b) (θ := fun j _ _ => z.N j) (C := 1) (c.heightBound_admissible _)
    (.unit (l.mono fun j l => (isUnit_iff_isUnit_det _).2 (by rw [det_unique]; exact (RingOfIntegers.coe_ne_zero_iff.2 l.1).isUnit))) ((l.and ((c.sc_top (i := 2) (by omega)).eventually_gt_atTop 0)).mono
      fun j ⟨⟨_, _, m, a, b, l⟩, p⟩ _ _ s => (l s).1.trans (Real.exp_le_exp.2 ((le_mul_of_one_le_left a (Nat.one_le_cast.2 p)).trans (b.trans (by simp [hb])))))))
    fun v q => (ExponentialSizeIndexSets.Lil.iff.1 q 1 one_pos).mono fun j q n => by
      have : Matrix.map (fun _ _ : (one c.b).ι j => z.N j) (v j).ρ = 0 := Matrix.ext fun _ _ => n
      simp only [this] at q; norm_num at q
theorem cr {b : Base} {F K : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (K j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b K) {ι μ : ExponentialSizeIndexSets b} (r) (x : S.X ι) :
    S.ren r (S.cp (ν := μ) 1 x) = S.cp 1 (S.ren r x) := by
  have o := fun ι => S.rename_one₂ (ι := ι) 1 (.of_forall fun _ => rfl)
  rw [← o _ (S.cp _ (S.ren _ _)), S.rename_copies_rename₂, ← o _ x, S.rename_copies_rename₂, o]; simp
theorem shear (M : c.Nms V) (z : Cen c V P) {N : c.PartialDegreeName V σ} {N' : c.PartialDegreeName V σ'} {g : NameMap₂ V σ σ'} {R o d d'} (hd : DepthCondition k d) (hd' : DepthCondition k d') (dj : c.DisjointNames N.I N'.I) (fit : N.Fit (g.ap N'.G + R))
    (ord : ∀ᶠ j in c.UU, ∀ p, (∀ p', Ord (z.w j) false (d p - d' p') (g j p p')) ∧ ∀ ω, Ord (z.w j) o (d p) (R j ω p)) {v} (I : c.WindowInRange v) (s : IntegerPointFamily V ((one c.b).mul (lev c P).ix))
    (hs : ∀ᶠ j in c.UU, ∀ p (F : PolynomialsIn V), aeval (fun u => (z.N j : c.F.L j)⁻¹ * (eval (fun i => ((p.2 i : ℕ) : 𝓞 (c.F.L j))) (z.a j u) : 𝓞 (c.F.L j))) F = 0 →
      ((eval (s j p) F : ℤ) : ZMod (pw v (2 * k) j)) = 0) :
    (c.pl v).S.ren (N.add (g.ap N'.G + R)) (zp v (dp o d) (fun j r => taylorCoeffAt₂ (k := k) (N.G j) (s j r)) ⊞₂ zp v (dp false d') fun j r => taylorCoeffAt₂ (k := k) (N'.G j) (s j r)) =
      zp v (dp o d) (fun j r => taylorCoeffAt₂ (k := k) (N.G j) (s j r)) ⊞₂ zp v (dp false d') fun j r => taylorCoeffAt₂ (k := k) (N'.G j) (s j r) := by
  have g₁ : c.Gd N.G := by simpa using (M.gd N 0 (fit_zero N)).1
  have g₂ : c.Gd N'.G := by simpa using (M.gd N' 0 (fit_zero N')).1
  obtain ⟨g₃, ae⟩ := M.gd N _ fit
  have eψ := grid_eq z
  rw [(Sys.rename_iso _ _).box,
    rename_integerPoint_eq_of_nearlyEq I (hq I g₁ s) (hq I g₃ s) _ (.refl _) (fun α _ => ⟨α, rfl⟩) (nq I (fun ε p => (ae ε p).mono fun _ a _ => a) s),
    rename_integerPoint_eq_of_nearlyEq I (hq I g₂ s) (hq I g₂ s) _ (.refl _) (fun α _ => ⟨α, rfl⟩) (nq I (fun ε p => (ae_eq ((rename_eq_of_on_of_free (M.add N _ _ fit.1 fit.1).1
      (fr_of (.of_forall (M.lo N').2) (namesDisjoint_symm dj))).mono fun j a => ⟨a ▸ ⟨_, (M.lo N').2 j⟩, a⟩) ε p).mono fun _ a _ => a) s)]
  refine (integerPoint_box_shear I (hq I g₁ s) (hq I g₂ s) (hq I g₃ s) (by rintro (y | y) <;> simp only [dp, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
      first | omega | exact (Nat.sub_le _ _).trans (by first | exact hd _ | exact hd' _))
    (ae_all (dj.mono fun j a r => (JetTheory.indep_of_disjoint ((M.lo N').2 j) ((M.lo N).2 j) a.symm).mono (fun _ _ e => by simp only [taylorCoeffAt₂, e]) fun _ _ e => by simp only [taylorCoeffAt₂, e]))
    (fun j r y x => ((if x.2 ≤ y.2 then eval (s j r) (MumfordTateTateForms.AS.hd (mon y.2 - mon x.2) (g j y.1 x.1)) else 0 : ℤ) : ZMod _)) (ae_all ((hs.and ord).mono fun j ⟨a, f⟩ r y => ?_)))
  have z0 : ∀ F : PolynomialsIn V, aeval (z.w j) F = 0 → ((eval (s j r) F : ℤ) : ZMod (pw v (2 * k) j)) = 0 := fun F e => a r F (by
    have := congrFun₂ (eψ j (MvPolynomial.map (algebraMap ℤ _) F)) r.2 r.2
    rw [diagonal_apply_eq, aeval_map_algebraMap, pull, AlgHom.comp_apply, aeval_map_algebraMap, e, map_zero] at this
    exact this.symm)
  have dg : ∀ α : V → Fin (2 * k), (mon α).degree = ∑ u, (α u : ℕ) := fun α => Finsupp.degree_eq_sum _
  refine ⟨fun x n => ?_, fun n ω => ?_⟩
  · have le : x.2 ≤ y.2 := by_contra fun e => n (by simp only [if_neg e, Int.cast_zero])
    have := not_lt.1 fun l => n (by simpa only [if_pos le] using z0 _ ((f y.1).1 x.1 _ l (by simp)))
    have e := congrArg Finsupp.degree (tsub_add_cancel_of_le (show mon x.2 ≤ mon y.2 from le))
    rw [map_add, dg, dg] at e
    simp only [dp]; split_ifs <;> first | omega | simp_all
  · have := z0 _ ((f y.1).2 ω (mon y.2) (by rw [dg]; simp only [dp] at n; split_ifs at n <;> omega) fun a e => n (if_pos ⟨a, by rw [← dg, e, map_zero]⟩))
    have e : taylorCoeffAt₂ (k := k) ((N.G + (g.ap N'.G + R)) j) (s j r) y ω = taylorCoeffAt₂ (N.G j) (s j r) y ω + (∑ p, eval (s j r) (MumfordTateTateForms.AS.hd (mon y.2) (g j y.1 p * N'.G j ω p)) +
        eval (s j r) (MumfordTateTateForms.AS.hd (mon y.2) (R j ω y.1))) := by simp [taylorCoeffAt₂, MumfordTateTateForms.AS.hd, NameMap₂.ap, mulVec, dotProduct, coeff_sum]
    simp only [e, taylorCoeff_mul₃, Int.cast_add, this, add_zero, Int.cast_sum, Int.cast_mul, sum_prod_type]; rfl
end To
open To TE
theorem high_order_shears_along_centre : HullPointSecondProperty := fun k A _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ c _ _ _ _ V _ h M cv u X P σ σ' _ _ _ z ν ψ N N' g R o d d' y hd hd' dj fit ord e => by
  have g₁ : c.Gd N.G := by simpa using (M.gd N 0 (fit_zero N)).1
  have g₂ : c.Gd N'.G := by simpa using (M.gd N' 0 (fit_zero N')).1
  obtain ⟨T, t₁, t₂⟩ := exists_common_shift_of_disjoint M dj
  have m₁ := u.eqv o d _ _ hd g₁ t₁
  have m₂ := u.eqv false d' _ _ hd' g₂ t₂
  have b := fun ν (ψ : PolynomialModuleFamily c.F.L V ν) => (((X.vl ν ψ).eqv _).2 _ m₁ _ m₂).2
  rw [e, ← b]
  refine to_all X z ψ ((X.cn _).1.box m₁ m₂) _ ?_
  rw [b]
  have mo : c.most ≤ Most c.b c.F (c.hb fun j => c.Q j / c.τ j) := placeFilter_le_most_bound 1 (.of_forall fun _ => le_rfl) (.of_forall fun _ => by simpa using Nat.div_mul_le_self _ _)
  have eψ := grid_eq z
  have l := low h z
  obtain ⟨k₁, p₁⟩ := read X u cv (o := o) hd g₁ t₁ eψ mo 1 l
  obtain ⟨k₂, p₂⟩ := read X u cv (o := false) hd' g₂ t₂ eψ mo 1 l
  have k₃ := (c.isCone_boundCone _ _).box k₁ k₂
  have nz := nz_most h z mo
  obtain ⟨v, dv, I, nz, p₁, p₂, bx, ds⟩ := (h.deg.and_eventually (most_in.and (nz.and (p₁.and (p₂.and ((red_box mo k₁ k₂).and
    (red_iso mo (c.g.toGlobalLocalConeSystem.rename_mem₂ _ _ (N.add (g.ap N'.G + R)) _ k₃) k₃))))))).exists
  obtain ⟨s, hs⟩ := Filter.skolem.1 ((dv.and nz).mono fun j a => Classical.skolem.1 fun p : ((one c.b).mul (lev c P).ix).ι j =>
    lift (v j) a.1 (w := 2 * k) (by have := c.pos; omega) a.2 fun u => eval (fun i => ((p.2 i : ℕ) : 𝓞 _)) (z.a j u))
  refine (c.K.S.cp_iso (ν := h.e.ix) 1).1.injective ((cr c.K.S _ _).symm.trans ?_)
  have bx := bx.trans (congrArg₂ _ ((c.g.toGlobalLocalConeSystem.red_cp _ _ _ _ _).trans (congrArg _ (p₁ s (hs.mono fun _ a p => (a p).1))))
    ((c.g.toGlobalLocalConeSystem.red_cp _ _ _ _ _).trans (congrArg _ (p₂ s (hs.mono fun _ a p => (a p).1))))) |>.trans (((c.pl v).S.cp_iso 1).box _ _).symm
  have e := ((c.K.S.cp_iso (ν := h.e.ix) 1).box (h.vl (pull z.w (grid c P)) (h.hp o d N.G)) (h.vl (pull z.w (grid c P)) (h.hp false d' N'.G)))
  exact (congrArg _ e).trans ((dist_eq_zero.1 (ds.symm.trans (dist_eq_zero.2 ((c.g.toGlobalLocalConeSystem.reduce_rename₂ _ _ _ _).trans ((congrArg _ bx).trans ((cr (c.pl v).S _ _).trans
    ((congrArg _ (shear M z hd hd' dj fit ord I s (hs.mono fun _ a p => (a p).2))).trans bx.symm))))))).trans e.symm)

end TranscendenceDegreeOne.E
