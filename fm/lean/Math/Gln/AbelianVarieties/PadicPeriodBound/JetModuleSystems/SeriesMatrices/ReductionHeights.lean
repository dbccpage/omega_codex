import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.SeriesReduction
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.OperatorAlgebra
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.FoundationStatement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PeriodBoundJetGap (Fld)

theorem rank_rows {k α β σ : Type} [Field k] [Fintype α] [Fintype β] [Fintype σ] (θ : Matrix β α k) (M : Matrix (α ⊕ β) σ k) {A B}
    (a : A = M.toRows₁) (c : B = M.toRows₂) : M.rank ≤ A.rank + (θ * A - B).rank := by
  rw [show M = fromRows (1 : Matrix α α k) θ * A + fromRows 0 (-1 : Matrix β β k) * (θ * A - B) by
    rw [fromRows_mul, fromRows_mul, a, c]; ext (i | i) c <;> simp]
  exact (MumfordTateTateForms.N.rk_add _ _).trans (add_le_add (rank_mul_le_right _ _) (rank_mul_le_right _ _))
theorem R0.red {L V ι κ : Type} [Field L] [Fintype V] [Fintype ι] [Fintype κ] {s : Option V → ℕ} {w u w' u' : ℝ}
    [NumberField L] (v : Plc L) {φ : Matrix κ ι (LL V L)} {θ : Matrix (κ × Box s) (ι × Box s) L} {φ' : Matrix κ ι (LL V v.k)}
    {θ' : Matrix (κ × Box s) (ι × Box s) v.k} (r : R0 s w u φ θ) (r' : R0 s w' u' φ' θ')
    (m : ∀ a' a, (φ a' a, φ' a' a) ∈ SeriesReductionSubring V v.ρ (RingOfIntegers.coe_injective (K := L))) :
    ∃ (A : Matrix _ (ι × Box s) (𝓞 L)) (B : Matrix _ _ (𝓞 L)), θ * PeriodBoundConeSystems.up A = PeriodBoundConeSystems.up B ∧ (θ' * A.map v.ρ - B.map v.ρ).rank ≤ u' + (w' + w) * bv s ∧
      (card (ι × Box s) : ℝ) - (A.map v.ρ).rank ≤ u + (u' + (w' + w) * bv s) := by
  obtain ⟨W, U, a, c, -, e⟩ := r
  obtain ⟨W', U', a', c', -, e'⟩ := r'
  have d : finrank L (U.map (fromRows (1 : Matrix (ι × Box s) (ι × Box s) L) θ).mulVecLin) = finrank L U := (Submodule.equivMapOfInjective _ (fun x y z => by
    simpa [fromRows_mulVec] using congrArg (· ∘ Sum.inl) z) U).finrank_eq.symm
  obtain ⟨M, p, q⟩ := sat (σ := ι × Box s) v _ (d.trans_le ((Submodule.finrank_le _).trans_eq (finrank_fintype_fun_eq_card _)))
  have g : ∀ c, (fun i => (M (.inl i) c : L)) ∈ U ∧ (θ *ᵥ fun i => (M (.inl i) c : L)) = fun i => (M (.inr i) c : L) := fun c => by
    obtain ⟨x, hx, z⟩ := p c
    rw [mulVecLin_apply, fromRows_mulVec, one_mulVec] at z
    obtain rfl : x = fun i => (M (.inl i) c : L) := congrArg (· ∘ Sum.inl) z
    exact ⟨hx, congrArg (· ∘ Sum.inr) z⟩
  obtain ⟨W₁, a₁, l⟩ := exists_small_reduction_mem_lattice_sup (g' := fun c => emb (fun i => v.ρ (M (.inr i) c)) - φ' *ᵥ emb fun i => v.ρ (M (.inl i) c)) _ (fun c i => by
    rw [(g c).2]; exact sub_mem_seriesReduction (embedding_pair_mem_seriesReductionGraph _ _ i) (sum_mem_seriesReduction _ fun a _ => mul_mem_seriesReduction (m i a) (embedding_pair_mem_seriesReductionGraph _ _ a))) a fun c => e _ (g c).1
  have e₁ : ∀ c, M.toRows₁.map v.ρ *ᵥ Pi.single c 1 = fun i => v.ρ (M (.inl i) c) := fun c => mulVec_single_one _ c
  have e₂ : ∀ c, M.toRows₂.map v.ρ *ᵥ Pi.single c 1 = fun i => v.ρ (M (.inr i) c) := fun c => mulVec_single_one _ c
  have t : ∀ z, emb (M.toRows₂.map v.ρ *ᵥ z) - φ' *ᵥ emb (M.toRows₁.map v.ρ *ᵥ z) ∈ Lat V _ κ (s none) ⊔ W₁ := fun z => by
    induction (Pi.basisFun v.k _).mem_span z using Submodule.span_induction with
    | mem _ y => obtain ⟨c, rfl⟩ := y; rw [Pi.basisFun_apply, e₁, e₂]; exact l c
    | zero => simp [emb_zero]
    | add x y _ _ a c => simp only [mulVec_add, emb_add, add_sub_add_comm]; exact add_mem a c
    | smul c x _ a => rw [mulVec_smul, mulVec_smul, emb_smul, emb_smul, show φ' *ᵥ _ = _ from (mK φ').map_smul _ _, ← smul_sub]; exact Submodule.smul_mem _ _ a
  have y : ((θ' * M.toRows₁.map v.ρ - M.toRows₂.map v.ρ).rank : ℝ) ≤ _ := (rank_le_cod (U := U'.comap (M.toRows₁.map v.ρ).mulVecLin)
      (U' := pre s (Lat V _ κ (s none) ⊔ (W' ⊔ W₁))) fun x hx => by
    have z := sub_mem (memL (e' (_ *ᵥ x) hx)) (memR (t x))
    rw [sub_sub_sub_cancel_right, mulVec_mulVec, ← emb_sub, ← sub_mulVec] at z
    exact z).trans
    (add_le_add ((cod_comap _ _).trans c') (pre_le (a'.sup a₁)))
  refine ⟨M.toRows₁, M.toRows₂, Matrix.ext fun i c => congrFun (g c).2 i, y, ?_⟩
  have := (Nat.cast_le (α := ℝ)).2 (d.ge.trans (q.trans (rank_rows θ' (M.map v.ρ) (A := M.toRows₁.map v.ρ) (B := M.toRows₂.map v.ρ) rfl rfl)))
  rw [Nat.cast_add] at this; rw [cod] at c; linarith
theorem ev_choice {l : Filter ℕ} {P : ℕ → Type} [∀ j, Nonempty (P j)] {r : ∀ j, P j → Prop} (h : ∀ᶠ j in l, ∃ y, r j y) : ∃ f : ∀ j, P j, ∀ᶠ j in l, r j (f j) :=
  ⟨fun j => epsilon (r j), h.mono fun _ => epsilon_spec⟩
theorem MapsOrderModulo.red {O L k V ι κ : Type} [CommRing O] [Field L] [Field k] [Fintype V] [Fintype ι] [Fintype κ] {f : O →+* L} {f' : O →+* k} (h : Function.Injective f)
    {φ : Matrix κ ι _} {φ' : Matrix κ ι _} (g : ∀ a' a, (φ a' a, φ' a' a) ∈ SeriesReductionSubring V f' h) {m n w W} (a : IsSmallSubspace w W) (p : MapsOrderModulo m n φ W) : ∃ W', IsSmallSubspace w W' ∧ MapsOrderModulo m n φ' W' := by
  obtain ⟨P, q⟩ := ex_ge fun a : κ × ι => φ' a.1 a.2
  have z : ∀ {K : Type} [Field K] i (r : ℤ) j, SeriesOrderGe r ((Pi.single i (HahnSeries.single r 1) : ι → LL V K) j) := fun i r j => by
    rw [Pi.single_apply]; split_ifs; exacts [.single 1, .zero]
  obtain ⟨W', a', l⟩ := exists_small_reduction_mem_lattice_sup (g' := fun c : ι × Fin (P + n) => φ' *ᵥ Pi.single c.1 (HahnSeries.single (m + c.2 : ℤ) 1)) h (fun c i => sum_mem_seriesReduction h fun j _ =>
    mul_mem_seriesReduction (g i j) (by simp only [Pi.single_apply]; split_ifs; exacts [single_mem_seriesReduction h (one_mem _) _, zero_mem_seriesReduction])) a
    fun c => p (Pi.single c.1 (HahnSeries.single (m + c.2 : ℤ) 1)) fun j => (z _ _ j).le (by omega)
  refine ⟨W', a', mapsOrderModulo_of_monomials fun i r hr => (lt_or_ge (r - m) (P + n)).elim (fun y => ?_) fun y => Submodule.mem_sup_left fun j =>
    (ge_mulVec (fun a' a => q (a', a)) (z i r) j).le (by omega)⟩
  rw [show (r : ℤ) = m + (r - m : ℕ) by omega]; exact l (i, ⟨_, y⟩)
theorem deg_map {O L V : Type} [CommRing O] [CommRing L] (f : O →+* L) (p : MvPolynomial V O) (v) : (MvPolynomial.map f p).degreeOf v ≤ p.degreeOf v := by
  rw [degreeOf_eq_sup, degreeOf_eq_sup]; exact Finset.sup_mono (support_map_subset f p)
theorem mulCoeffMatrix_map {O L V ι κ : Type} [CommRing O] [CommRing L] [Fintype V] [DecidableEq V] (f : O →+* L) {e e' : V → ℕ} (t : Matrix κ ι (MvPolynomial V O)) :
    truncatedMulMatrix e' e (t.map (MvPolynomial.map f)) = (truncatedMulMatrix e' e t).map f := by
  ext y x; simp only [truncatedMulMatrix, map_apply, ← coeff_map, map_mul, map_monomial, map_one]
variable {b : Base} {V : Type} [Fintype V] {A : Arith} {F : Fld} (W : GlobalLocalConeSystem A b F) {ι κ μ ν : ExponentialSizeIndexSets b} {a a' : MonomialBoxLevel b V} {v : Win F} {H : ℕ → ℝ}
abbrev kv (v : Win F) (j : ℕ) := (v j).k
abbrev OO (F : Fld) (j : ℕ) := 𝓞 (F.L j)
def IsReductionModPrime (v : Win F) (φ : LaurentMatrixFamily V F.L κ ι) (φ' : LaurentMatrixFamily V (kv v) κ ι) : Prop :=
  ∀ᶠ j in (b.U : Filter ℕ), ∀ i' i, (φ j i' i, φ' j i' i) ∈ SeriesReductionSubring V (v j).ρ (RingOfIntegers.coe_injective (K := F.L j))
variable {φ : LaurentMatrixFamily V F.L κ ι} {φ' : LaurentMatrixFamily V (kv v) κ ι}
theorem LevelSeriesMatrixCondition.red {m} (h : LevelSeriesMatrixCondition a m φ) (r : IsReductionModPrime v φ φ') : LevelSeriesMatrixCondition a m φ' := let ⟨w, p, h⟩ := h; ⟨w, p, (h.and r).mono fun _ ⟨⟨_, c, d⟩, r⟩ => d.red _ r c⟩
theorem IsReductionModPrime.mul {χ : LaurentMatrixFamily V F.L μ κ} {χ'} (h' : IsReductionModPrime v χ χ') (h : IsReductionModPrime v φ φ') : IsReductionModPrime v (fun j => χ j * φ j) fun j => χ' j * φ' j :=
  (h'.and h).mono fun _ c _ _ => sum_mem_seriesReduction _ fun _ _ => mul_mem_seriesReduction (c.1 _ _) (c.2 _ _)
theorem IsReductionModPrime.kron {χ : LaurentMatrixFamily V F.L μ ν} {χ'} (h : IsReductionModPrime v φ φ') (h' : IsReductionModPrime v χ χ') : IsReductionModPrime v (ι := ι.mul ν) (κ := κ.mul μ) (fun j => φ j ⊗ₖ χ j) fun j => φ' j ⊗ₖ χ' j :=
  (h.and h').mono fun _ c _ _ => mul_mem_seriesReduction (c.1 _ _) (c.2 _ _)
theorem IsReductionModPrime.one : IsReductionModPrime (V := V) v (ι := ι) (κ := ι) (fun _ => 1) fun _ => 1 := .of_forall fun _ _ _ => by
  simp only [one_apply]; split_ifs; exacts [one_mem_seriesReduction, zero_mem_seriesReduction]
theorem IsReductionModPrime.mx (e : ∀ j, ι.ι j → κ.ι j) : IsReductionModPrime (V := V) v (fun j => mx _ (e j)) fun j => mx _ (e j) := .of_forall fun _ _ _ => by
  simp only [MumfordTateTateForms.N.mx]; split_ifs; exacts [one_mem_seriesReduction, zero_mem_seriesReduction]
theorem quasiIso_lift {θ : Mat (OO F) κ ι} (h : IsQuasiIsomorphism₂ (k := kv v) fun j => (θ j).map (v j).ρ) : IsQuasiIsomorphism₂ (k := F.L) fun j => PeriodBoundConeSystems.up (θ j) :=
  h.of_rank (.of_forall fun _ => rank_red RingOfIntegers.coe_injective _ _)
theorem reduction_representative_operator {θ θ'} (r : IsReductionModPrime v φ φ') (p : RepresentsSeriesMatrix a φ θ) (p' : RepresentsSeriesMatrix a φ' θ') (q' : IsQuasiIsomorphism₂ θ') :
    IsQuasiIsomorphism₂ θ ∧ ∀ y, W.red v (W.S.op θ y) = (W.Z v).op θ' (W.red v y) := by
  obtain ⟨w, u, l₁, l₂, p⟩ := RepresentsSeriesMatrix.iff.1 p
  obtain ⟨w', u', l₃, l₄, p'⟩ := RepresentsSeriesMatrix.iff.1 p'
  obtain ⟨M, h⟩ := ev_choice ((r.and (p.and p')).mono fun j c => R0.red (v j) c.2.1 c.2.2 c.1)
  obtain ⟨N, h⟩ := ev_choice h
  have l := (l₄.add (l₃.add l₁)).congr (f := fun j => u' j + (w' j + w j) * bv (a.s j)) fun _ => by ring
  have n : IsNearMatrix (k := kv v) (ι := amb ι a) (κ := amb κ a) (fun j => θ' j * (M j).map (v j).ρ) fun j => (N j).map (v j).ρ :=
    l.of_le (h.mono fun _ c => ⟨Nat.cast_nonneg _, c.2.1⟩)
  have qM : IsQuasiIsomorphism₂ (k := kv v) (ι := amb ι a) (κ := amb ι a) fun j => (M j).map (v j).ρ :=
    IsQuasiIsomorphism₂.iff.2 ⟨.refl _, (l₂.add l).of_le (h.mono fun _ c => ⟨sub_nonneg.2 (Nat.cast_le.2 (rank_le_card_width _)), c.2.2⟩)⟩
  have qN := (q'.mul qM).nr n
  have q : IsQuasiIsomorphism₂ θ := (IsQuasiIsomorphism₂.of_mul ((quasiIso_lift qN).nr (.of_eq (h.mono fun _ c => c.1.symm))) (.refl _)).1
  refine ⟨q, (op_bij W.S (quasiIso_lift qM)).2.forall.2 fun y => ?_⟩
  rw [← W.S.op_mul _ _ q (quasiIso_lift qM), op_congr W.S (quasiIso_lift qN) (h.mono fun _ c => c.1.symm), W.red_int _ _ _ _ qN, W.red_int _ _ _ _ qM,
    ← (W.Z v).op_mul _ _ q' qM, (W.Z v).op_nr _ _ (q'.mul qM) n]
theorem red_mv (r : IsReductionModPrime v φ φ') (o : LaurentMatrixAdmissible a φ) (o' : LaurentMatrixAdmissible a φ') (y) : W.red v (mv W.S a φ y) = mv (W.Z v) a φ' (W.red v y) :=
  (reduction_representative_operator W r o.spec.2 o'.spec.2 o'.spec.1).2 y
theorem reduction_leftQuotient {χ : LaurentMatrixFamily V F.L κ μ} {χ'} (r : IsReductionModPrime v φ φ') (o : LaurentMatrixAdmissible a φ) (o' : LaurentMatrixAdmissible a φ') (s : IsReductionModPrime v χ χ') (p : LaurentMatrixAdmissible a χ) (p' : LaurentMatrixAdmissible a χ') (y) :
    W.red v (gate W.S a φ χ y) = gate (W.Z v) a φ' χ' (W.red v y) :=
  ((leftQuotient_eq _ o').2 (by rw [← red_mv W r o o', move_leftQuotient _ o, red_mv W s p p'])).symm
theorem red_ite {P : ∀ j, κ.ι j → ι.ι j → Prop} {_ : ∀ j y x, Decidable (P j y x)} (q : IsQuasiIsomorphism₂ (k := kv v) fun j y x => if P j y x then 1 else 0) (x) :
    W.red v (W.S.op (fun j y x => if P j y x then 1 else 0) x) = (W.Z v).op (fun j y x => if P j y x then 1 else 0) (W.red v x) := by
  have e : ∀ {k : ℕ → Type} [∀ j, Field (k j)] (f : ∀ j, OO F j →+* k j), (fun j => Matrix.map (fun y x => if P j y x then 1 else 0) (f j) : Mat k κ ι) =
      fun j y x => if P j y x then 1 else 0 := fun f => by
    funext j y x; exact (apply_ite (f j) _ _ _).trans (by simp)
  have := W.red_int v ι κ (fun j y x => if P j y x then 1 else 0) ((e fun j => (v j).ρ).symm.subst q) x
  rwa [e fun j => (v j).ρ, e fun j => algebraMap _ (F.L j)] at this
theorem mem_ite {P : ∀ j, κ.ι j → ι.ι j → Prop} {_ : ∀ j y x, Decidable (P j y x)} (h : Bud b H) (q : IsQuasiIsomorphism₂ (k := F.L) fun j y x => if P j y x then 1 else 0) (x) :
    W.S.op (fun j y x => if P j y x then 1 else 0) x ∈ W.K H κ ↔ x ∈ W.K H ι := by
  have e : (fun j => PeriodBoundConeSystems.up (fun y x => if P j y x then 1 else 0) : Mat F.L κ ι) = fun j y x => if P j y x then 1 else 0 := by
    funext j y x; exact (apply_ite (algebraMap (OO F j) (F.L j)) (P j y x) 1 0).trans (by simp)
  have := W.int_mem H ι κ (fun j y x => if P j y x then 1 else 0) 0 h (e.symm.subst q) (.of_forall fun j y x σ => by
    by_cases c : P j y x <;> simp [c]) x
  rwa [e] at this
section
variable {f : ∀ j, ι.ι j × ν.ι j → κ.ι j} (i : ∀ᶠ j in (b.U : Filter ℕ), (f j).Injective) (s : (ι.mul ν).Sim κ) (ρ : RenamingFamily ν)
include i s
theorem red_cop (x) : W.red v (cop W.S ν f ρ x) = cop (W.Z v) ν f ρ (W.red v x) :=
  (red_ite W (ι := ι.mul ν) (IsQuasiIsomorphism₂.mx i s) _).trans (congrArg _ (W.red_cp _ _ _ _ _))
theorem cop_mem (h : Bud b H) {x} (m : x ∈ W.K H ι) : cop W.S ν f ρ x ∈ W.K H κ := (mem_ite W (ι := ι.mul ν) h (IsQuasiIsomorphism₂.mx i s) _).2 (W.cp_mem _ _ _ _ h _ m)
end
theorem reduction_widen (x : W.S.X (amb ι a)) : W.red v (wid W.S a ν x) = wid (W.Z v) a ν (W.red v x) :=
  red_cop W (.of_forall fun _ => (sw _ _ _).injective) (quasiIso_swap₂ (k := F.L)).sim _ x
theorem widen_mem₂ (h : Bud b H) {x} (m : x ∈ W.K H (amb ι a)) : wid W.S a ν x ∈ W.K H _ :=
  cop_mem W (.of_forall fun _ => (sw _ _ _).injective) (quasiIso_swap₂ (k := F.L)).sim _ h m
theorem red_tw (f : ∀ j, ι.ι j → ν.ι j) (ρ : RenamingFamily ν) (h : Bud b H) {x} (m : x ∈ W.K H ι) :
    tw W.S f ρ x ∈ W.K H ι ∧ ∀ᶠ v in Most b F H, W.red v (tw W.S f ρ x) = tw (W.Z v) f ρ (W.red v x) :=
  have z : Fib _ fun j x => ρ j (f j x) := fun j _ _ e => congrArg (ρ j) ((equivFin _).injective (Fin.ext e))
  ⟨W.gr_mem _ _ _ _ h z x m, W.red_gr _ _ _ _ h z x m⟩
theorem red_tw_split (g : ModuleSystemFoundation A b F) (f : ∀ j, ι.ι j → ν.ι j) (ρ : RenamingFamily ν) {x} (e : tw g.toGlobalLocalConeSystem.S f 1 x = x) :
    g.toGlobalLocalConeSystem.red v (tw g.toGlobalLocalConeSystem.S f ρ x) = tw (g.toGlobalLocalConeSystem.Z v) f ρ (g.toGlobalLocalConeSystem.red v x) :=
  (g.r.hD v).tw ι _ (fun j x => ρ j (f j x)) x (fun j _ _ e => congrArg (ρ j) ((equivFin _).injective (Fin.ext e))) e
theorem quasiIso_for_most_places {θ : Mat (OO F) κ ι} {C : ℝ} (h : Bud b H) (q : IsQuasiIsomorphism₂ (k := F.L) fun j => PeriodBoundConeSystems.up (θ j)) (s : ∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C * H j) (θ j)) :
    ∀ᶠ v in Most b F H, IsQuasiIsomorphism₂ (k := kv v) fun j => (θ j).map (v j).ρ := by
  obtain ⟨c, l⟩ := ι.small
  refine (most_rank θ H _ ι.pos (|C| + |c|) ((s.and l).mono fun j ⟨s, l⟩ => ?_)).mono fun v m =>
    IsQuasiIsomorphism₂.iff.2 ⟨q.sim, ((IsQuasiIsomorphism₂.iff.1 q).2.add m).congr fun _ => by ring⟩
  obtain ⟨p, p'⟩ := GK.H_le h j
  refine ⟨0, fun _ => |C| * H j, fun _ => le_rfl, fun _ => by positivity, fun x y σ => (s x y σ).trans (Real.exp_le_exp.2 (by
    simpa using mul_le_mul_of_nonneg_right (le_abs_self C) p')), ?_⟩
  have := mul_le_mul_of_nonneg_left (l.trans (mul_le_mul (le_abs_self c) p (zero_le_one.trans (b.ge j)) (abs_nonneg c))) (ι.pos j).le
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.zero_apply, mul_zero]; linarith
def HasCoeffHouseBound {L σ : Type} [Field L] (h : ℝ) (p : MvPolynomial σ (𝓞 L)) : Prop := ∀ m (τ : L →+* ℂ), ‖τ (p.coeff m)‖ ≤ Real.exp h
theorem height_mulCoeffMatrix {L σ ι κ : Type} [Field L] [Fintype σ] [DecidableEq σ] {h} {t : Matrix κ ι (MvPolynomial σ (𝓞 L))} (p : ∀ i' i, HasCoeffHouseBound h (t i' i)) {e e'} :
    HasEntriesOfHouseLe h (truncatedMulMatrix e' e t) := fun y x τ => by
  rw [truncatedMulMatrix, coeff_mul_monomial']; split_ifs; exacts [by simpa using p _ _ _ τ, by simpa using Real.exp_nonneg _]
structure Low (a : MonomialBoxLevel b V) (H : ℕ → ℝ) (φ : LaurentMatrixFamily V F.L κ ι) (D : ∀ j, MvPolynomial (Option V) (OO F j)) (t : PM (OO F) (Option V) κ ι) : Prop where
  ne : ∀ᶠ j in (b.U : Filter ℕ), D j ≠ 0
  deg : ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), (∀ v, ((D j).degreeOf v : ℝ) ≤ ε * a.s j v) ∧
    ∀ i' i v, ((t j i' i).degreeOf (some v) : ℝ) ≤ ε * a.s j (some v)
  ht : ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), HasCoeffHouseBound (C * H j) (D j) ∧ ∀ i' i, HasCoeffHouseBound (C * H j) (t j i' i)
  eq : Nul (k := F.L) a fun j => pl V _ (MvPolynomial.map (algebraMap _ (F.L j)) (D j)) • φ j - ((t j).map (MvPolynomial.map (algebraMap _ (F.L j)))).map (pl V _)
namespace Low
variable {D : ∀ j, MvPolynomial (Option V) (OO F j)} {t : PM (OO F) (Option V) κ ι} (h : Low a H φ D t)
include h
theorem rat {E k : ℕ → Type} [∀ j, Field (E j)] [∀ j, Field (k j)] {P : ∀ j, LeveledPartitionPartyModel (E j)} (S : Sys P b k) (f : ∀ j, OO F j →+* k j) {χ : LaurentMatrixFamily V k κ ι}
    (n : ∀ᶠ j in (b.U : Filter ℕ), MvPolynomial.map (f j) (D j) ≠ 0) 
    (z : Nul (k := k) a fun j => pl V _ (MvPolynomial.map (f j) (D j)) • χ j - ((t j).map (MvPolynomial.map (f j))).map (pl V _)) :
    IsQuasiIsomorphism₂ (ι := amb κ a) (κ := amb κ a) (fun j => (truncatedMulMatrix _ _ (scale₃ κ D j)).map (f j)) ∧ (LaurentMatrixAdmissible a χ ↔ IsQuasiIsomorphism₂ (ι := amb ι a) (κ := amb κ a) fun j => (truncatedMulMatrix _ _ (t j)).map (f j)) ∧
      (LaurentMatrixAdmissible a χ → ∀ x, S.op (fun j => (truncatedMulMatrix _ _ (scale₃ κ D j)).map (f j)) (mv S a χ x) = S.op (κ := amb κ a) (fun j => (truncatedMulMatrix _ _ (t j)).map (f j)) x) := by
  have d : Den a fun j => MvPolynomial.map (f j) (D j) := ⟨n, fun ε e => (h.deg ε e).mono fun _ c v => (Nat.cast_le.2 (deg_map _ _ _)).trans (c.1 v)⟩
  simp only [← mulCoeffMatrix_map, diagonal_map (map_zero _)]
  exact ⟨d.qi, mv_rat S d z fun ε e => (h.deg ε e).mono fun _ c _ _ v => (Nat.cast_le.2 (deg_map _ _ _)).trans (c.2 _ _ v)⟩
theorem hs : ∃ C : ℝ, (∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C * H j) (truncatedMulMatrix (a.s j) (a.s j) (scale₃ κ D j))) ∧ ∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C * H j) (truncatedMulMatrix (a.s j) (a.s j) (t j)) :=
  h.ht.imp fun _ c => ⟨c.mono fun _ c => height_mulCoeffMatrix fun _ _ => by
    rw [scale₃, diagonal_apply]; split_ifs; exacts [c.1, fun _ _ => by simpa using Real.exp_nonneg _], c.mono fun _ c => height_mulCoeffMatrix c.2⟩
theorem ne' : ∀ᶠ j in (b.U : Filter ℕ), MvPolynomial.map (algebraMap _ (F.L j)) (D j) ≠ 0 :=
  h.ne.mono fun _ => (map_ne_zero_iff _ (map_injective _ RingOfIntegers.coe_injective)).2
theorem mem (u : Bud b H) (o : LaurentMatrixAdmissible a φ) (x) : mv W.S a φ x ∈ W.K H _ ↔ x ∈ W.K H _ := by
  obtain ⟨q, i, e⟩ := h.rat W.S _ h.ne' h.eq
  obtain ⟨C, s, s'⟩ := h.hs
  rw [← W.int_mem H _ _ _ C u q s, e o, W.int_mem H _ _ _ C u (i.1 o) s']
theorem null_of_reductionModPrime (r : IsReductionModPrime v φ φ') : Nul (k := kv v) a fun j => pl V _ (MvPolynomial.map (v j).ρ (D j)) • φ' j - ((t j).map (MvPolynomial.map (v j).ρ)).map (pl V _) :=
  h.eq.red (r.mono fun _ r _ _ => sub_mem_seriesReduction (mul_mem_seriesReduction (polynomial_pair_mem_seriesReductionGraph _ _) (r _ _)) (polynomial_pair_mem_seriesReductionGraph _ _))
theorem red (n : ∀ᶠ j in (b.U : Filter ℕ), MvPolynomial.map (v j).ρ (D j) ≠ 0)
    (z : Nul (k := kv v) a fun j => pl V _ (MvPolynomial.map (v j).ρ (D j)) • φ' j - ((t j).map (MvPolynomial.map (v j).ρ)).map (pl V _)) (o' : LaurentMatrixAdmissible a φ') :
    LaurentMatrixAdmissible a φ ∧ ∀ x, W.red v (mv W.S a φ x) = mv (W.Z v) a φ' (W.red v x) := by
  obtain ⟨-, i, e⟩ := h.rat W.S _ h.ne' h.eq
  obtain ⟨q', i', e'⟩ := h.rat (W.Z v) _ n z
  have o := i.2 (quasiIso_lift (i'.1 o'))
  exact ⟨o, fun x => (op_bij _ q').1 (by rw [e' o', ← W.red_int _ _ _ _ q', e o, W.red_int _ _ _ _ (i'.1 o')])⟩
theorem most (u : Bud b H) (o : LaurentMatrixAdmissible a φ) : ∀ᶠ v in Most b F H, (∀ᶠ j in (b.U : Filter ℕ), MvPolynomial.map (v j).ρ (D j) ≠ 0) ∧ ∀ φ' : LaurentMatrixFamily V (kv v) κ ι,
    (Nul (k := kv v) a fun j => pl V _ (MvPolynomial.map (v j).ρ (D j)) • φ' j - ((t j).map (MvPolynomial.map (v j).ρ)).map (pl V _)) →
      LaurentMatrixAdmissible a φ' ∧ ∀ x, W.red v (mv W.S a φ x) = mv (W.Z v) a φ' (W.red v x) := by
  obtain ⟨q, i, -⟩ := h.rat W.S _ h.ne' h.eq
  obtain ⟨C, s, s'⟩ := h.hs
  filter_upwards [quasiIso_for_most_places u q s, quasiIso_for_most_places u (i.1 o) s'] with v q q'
  have n : ∀ᶠ j in (b.U : Filter ℕ), MvPolynomial.map (v j).ρ (D j) ≠ 0 := (ExponentialSizeIndexSets.Lil.iff.1 (IsQuasiIsomorphism₂.iff.1 q).2 _ one_half_pos).mono fun j c z => by
    rw [show (truncatedMulMatrix _ _ (scale₃ κ D j)).map (v j).ρ = 0 by rw [← mulCoeffMatrix_map, diagonal_map (map_zero _)]; ext; simp [z, truncatedMulMatrix], rank_zero] at c
    linarith [(abs_le.1 c).2, (amb κ a).pos j, Nat.cast_zero (R := ℝ)]
  exact ⟨n, fun φ' z => have o' := (h.rat (W.Z v) _ n z).2.1.2 q'; ⟨o', (h.red W n z o').2⟩⟩
theorem reduction_move_for_most_places (u : Bud b H) (o : LaurentMatrixAdmissible a φ) : ∀ᶠ v in Most b F H, ∀ φ', IsReductionModPrime v φ φ' → LaurentMatrixAdmissible a φ' ∧ ∀ x, W.red v (mv W.S a φ x) = mv (W.Z v) a φ' (W.red v x) :=
  (h.most W u o).mono fun _ c φ' r => c.2 φ' (h.null_of_reductionModPrime r)
theorem pairOperator_mem_iff {χ : LaurentMatrixFamily V F.L κ μ} {D' t'} (h' : Low a H χ D' t') (u : Bud b H) (o : LaurentMatrixAdmissible a φ) (p : LaurentMatrixAdmissible a χ) (x) :
    gate W.S a φ χ x ∈ W.K H _ ↔ x ∈ W.K H _ := by rw [← h.mem W u o, move_leftQuotient _ o, h'.mem W u p]
end Low

end JetModuleSystems.S
