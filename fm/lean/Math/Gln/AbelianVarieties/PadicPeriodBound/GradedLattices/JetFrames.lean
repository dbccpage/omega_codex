import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.RationalRowsInFrames
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.WordsOnRows

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open MumfordTateTateForms MumfordTateTateForms.Q Setup PeriodBoundGradedLattices.Arena HeightLimitLattices.Ca Tower.Sight
namespace Ca
variable {K : IntermediateField ℚ ℂ} {nn : ℕ} {Δ : Cusped K nn} {J : Type} [Fintype J] {j : J → ℕ} {Cr : Carrier nn j} {s : ℕ}
variable {A : Arith} {E : Big A Δ Cr s} (O : E.Eye) {Lk : E.Ar.Lk O.V}
open Classical

def Ph : O.V.Mat := fun i p => ((E.dat i).Φ (O.γ i p)).1
def Pi' : O.V.Mat := fun i p => ((E.dat i).Φ (O.γ i p))⁻¹.1
def JetFrameMatrix₂ (E : Big A Δ Cr s) (i : Cr.ι) (a : Fin E.X.nu) : E.Ar.X.reg.tower.Mat := fun n => (E.dat n).Θ i a
abbrev P0 (E : Big A Δ Cr s) : E.Ar.Pl.Y := E.Ar.Pl.pt (kap E.D.R₁ 1)
variable {O}
theorem tame_m {t : O.V.Mat} {C : ℝ} (h : ∀ᶠ i in (E.S.U : Filter ℕ), ∀ p, IsTwoSidedBounded (C * E.m i) (t i p)) : Tame t :=
  tame_iff.2 ⟨|C|, abs_nonneg _, h.mono fun i a p => (a p).mono
    (mul_le_mul (le_abs_self _) (O.et i).2 (Nat.cast_nonneg _) (abs_nonneg _))⟩
def Fx (Lk : E.Ar.Lk O.V) (t : O.V.Mat) : Prop := Tame t ∧ Lk.act t (Lk.φ.fam fun _ => P0 E) = Lk.φ.fam fun _ => P0 E
theorem Fx.mul {t t' t'' : O.V.Mat} (a : Fx Lk t) (b : Fx Lk t') (e : ∀ i p, t'' i p = t i p * t' i p) : Fx Lk t'' :=
  ⟨Wb.tame_mul a.1 b.1 (.of_forall e), by rw [Lk.act_mul _ _ _ a.1 b.1 (.of_forall e), b.2, a.2]⟩
theorem basePlace_mem : P0 E ∈ E.Ar.Pl.K := ((kapStmt E.Ar.Pl).kap E.D.R₁ 1 (one_dvd' (E := E.toLow))).2.1
theorem P0_sh {r₁ r₂} (h : r₂ ∈ E.D.R₁) : ShFix E.Ar.Pl (P0 E) r₁ r₂ := fun e z hz => by
  have ne : ∀ {r r'}, r ∈ E.D.R₁ → r' ∉ E.D.R₁ → r ≠ r' := fun a b e => b (e ▸ a)
  refine (kapStmt E.Ar.Pl).full _ _ _ (Subgroup.subset_closure (.inr ⟨r₁, r₂, e, z, hz, rfl⟩)) fun n r hr =>
    ⟨rfl, rfl, fun r' h' => ⟨Matrix.one_apply_ne (ne hr h'), ?_⟩⟩
  change (1 + Matrix.single r₁ r₂ (z n) : Matrix _ _ ℤ) r r' = 0
  rw [Matrix.add_apply, Matrix.one_apply_ne (ne hr h'), Matrix.single_apply_of_col_ne _ _ (ne h h'), add_zero]
theorem fixes_block_family (e) : Fx Lk fun i p => blk ((E.dat i).b e (O.γ i p)) := by
  have := Lk.block fun i p => (E.dat i).b e (O.γ i p)
  refine ⟨this.1, this.2 _ basePlace_mem fun p q => ?_⟩
  have k := (kapStmt E.Ar.Pl).full E.D.R₁ (fun i => (E.dat i).b e (O.γ i (p i)) (q i)) 1 (one_mem _) fun i r hr =>
    ⟨congrFun ((E.dat i).b_lin _ _ _).1 r, rfl, fun r' h' => ⟨((E.dat i).b_lin _ _ _).2 r (E.R₁ ▸ hr) r' (E.R₁ ▸ h'),
      Matrix.one_apply_ne fun e => h' (e ▸ hr)⟩⟩
  exact (congrArg (fun t => E.Ar.Pl.mv _ t _) (funext fun i => (Co.τ_one tauStatement_holds ℤ i).symm)).trans k
theorem fixes_place_independent_family (a) : Fx Lk fun i _ => (E.dat i).sh a :=
  have t : Tame (S := O.V) fun i _ => (E.dat i).sh a := tame_m (.of_forall fun i _ => (two_iff _).1 ((E.dat i).two.2 a))
  ⟨t, shm basePlace_mem (E.X.rs a).2.1 (P0_sh (E.R₁.ge (E.X.rs a).2.2.2)) t (fun i _ => (E.dat i).cs a) fun i _ => (E.dat i).sh_eq a⟩
theorem fixes_scaling_family : Fx Lk fun i p => scaledAffineActionMatrix (Fin (E.S.J i)) (E.S.N i) (E.S.T i) 1 ((E.dat i).sc (O.γ i p)) := by
  have t : Tame (S := O.V) fun i p => scaledAffineActionMatrix (Fin (E.S.J i)) (E.S.N i) (E.S.T i) 1 ((E.dat i).sc (O.γ i p)) :=
    tame_m (.of_forall fun i _ => (two_iff _).1 ((E.dat i).two.1 _))
  refine ⟨t, shm basePlace_mem (fun e => E.D.rows.2.2.2.1 (e ▸ E.D.rows.2.1) : E.D.sp 1 ≠ E.D.sp 0) (P0_sh E.D.rows.2.1) t
    (fun i p a => if a = 0 then (E.dat i).sc (O.γ i p) else 0) fun i p => ?_⟩
  rw [Finset.sum_eq_single 0 (fun a _ e => by simp [if_neg e, kr]) (by simp), if_pos rfl, Nat.cast_zero, sh_zero, scaledAffineActionMatrix, map_one]
  rfl
theorem fixes_list_iterate (l : List (Fin E.X.ns)) : ∀ t, Fx Lk t → Fx Lk fun i p => t i p * (l.map (E.dat i).sh).prod := by
  induction l with
  | nil => exact fun t a => (funext fun i => funext fun p => Matrix.mul_one _ : (fun i p => t i p * ([].map (E.dat i).sh).prod) = t).symm ▸ a
  | cons a l ih =>
    intro t b
    convert ih _ (b.mul (fixes_place_independent_family a) fun _ _ => rfl) using 3 with i p
    exact (Matrix.mul_assoc _ _ _).symm
theorem fixes_jetFrame : Fx Lk (Ph O) := by
  convert fixes_list_iterate (List.finRange _) _ (((fixes_block_family (Lk := Lk) true).mul fixes_scaling_family fun _ _ => rfl).mul (fixes_block_family false) fun _ _ => rfl) using 1
  funext i p
  rw [← List.ofFn_eq_map]
  exact (E.dat i).fac _
theorem tame_Pi (t : Tame (Ph O)) : Tame (Pi' O) := by
  rw [tame_iff] at t ⊢
  exact t.imp fun C a => ⟨a.1, a.2.mono fun i b p => (b p).inv ((left_iff _).1 ((E.dat i).Φ (O.γ i p)).mul_inv)⟩

theorem scaledAffineActionMatrix_one_eq (h : E.S.IntegralAffineSequences) (i) : scaledAffineActionMatrix (Fin (E.S.J i)) (E.S.N i) (E.S.T i) (h i) (1 : Matrix (E.Ar.X.μ i) _ ℂ) =
    mm E.Ar i (dg h i) (cx h i).1 := congrArg (fun t => kr ℂ _ (t ⊗ₖ _)) (Co.τ_cast tauStatement_holds i _).symm
def tt (E : Big A Δ Cr s) (i a n γ) := ((E.dat n).Φ γ).1 * ((E.dat n).Θ i a).map (fun x => γ ((E.Sp n).ι x)) * ((E.dat n).Φ γ)⁻¹.1
theorem m_ge : ∀ᶠ n in (E.S.U : Filter ℕ), (1 : ℝ) ≤ E.m n :=
  E.H_eq.mono fun n a => ((E.S.H₀_ge n).trans (E.Ar.X.ge n)).trans a.2
theorem tt_two (i a) : ∃ C : ℝ, ∀ᶠ n in (E.S.U : Filter ℕ), ∀ γ, IsTwoSidedBounded (C * E.m n) (tt E i a n γ) := by
  obtain ⟨C, c0, h⟩ := exists_twoSided_bound_of_polynomial (Ar := E.Ar) (polynomiallyBounded_of_elementary (sh_mem (E := E.toLow) i (Δ.ρ (E.X.u a) *ᵥ Δ.δ)))
  refine ⟨C + 1, ?_⟩
  filter_upwards [h, E.H_eq, m_ge, (tendsto_natCast_atTop_atTop (R := ℝ).comp E.τ_top).eventually_ge_atTop (C + E.X.C + 1)]
    with n h b m t γ
  have k := (E.dat n).shallow i a γ
  have k' := ((h (dg (sh E.toLow i (Δ.ρ (E.X.u a) *ᵥ Δ.δ)) n)).mono (mul_le_mul_of_nonneg_left b.2 c0))
  rw [← scaledAffineActionMatrix_one_eq] at k'
  exact (k'.near k (by positivity) (by change _ ≤ (E.τ n : ℝ) at t; nlinarith)).mono (by linarith)
theorem unit_congr {G F : Type} [Fintype G] [CommRing F] {t : Matrix G G F} (d d' : DecidableEq G)
    (h : letI := d; IsUnit t) : letI := d'; IsUnit t := Subsingleton.elim d d' ▸ h
theorem Th_inv (i a) : Tower.Inv (JetFrameMatrix₂ E i a) := by
  obtain ⟨C, h⟩ := tt_two (E := E) i a
  refine h.mono fun n h => ?_
  obtain ⟨-, u, e, -⟩ := h 1
  have k := (Units.isUnit_units_mul _ _).1 ((Units.isUnit_mul_units _ _).1
    (IsUnit.of_mul_eq_one_right u ((left_iff _).2 e) : IsUnit (tt E i a n 1)))
  have k' : IsUnit ((E.dat n).Θ i a) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at k ⊢
    exact fun z => k (((E.Sp n).ι.map_det _).symm.trans (by rw [z, map_zero]))
  exact unit_congr _ _ k'
theorem Th_keeps (i a) : E.Keeps (E.Ar.W.op (JetFrameMatrix₂ E i a)) := by
  have v := Th_inv (E := E) i a
  have l : ∀ᶠ n in (E.S.U : Filter ℕ), Real.exp (E.X.C * (E.τ n * E.m n)) = Real.exp (E.X.C * E.Ar.X.H n) :=
    E.H_eq.mono fun n a => by rw [a.1]
  refine ⟨.of (E.Ar.W.op_iso _ v).1 (E.Ar.W.op_iso _ v).2, E.Ar.W.op_mem _ (fun n x y => (E.dat n).d * JetFrameMatrix₂ E i a n x y)
    (fun n => diagonal fun _ => (E.dat n).d) v (.of_forall fun n => ?_) ⟨2 * E.X.C, l.mono fun n l x y => ⟨((E.dat n).int i a x y).1, fun σ => ?_⟩⟩
    ⟨E.X.C, l.mono fun n l x y => ?_⟩ (.of_forall fun n => Matrix.ext fun x y => diagonal_mul _ _ _ _)⟩
  · exact unit_congr _ _ (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun _ => (Nat.cast_ne_zero.2 (E.dat n).d_le.1).isUnit))
  · rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, mul_assoc, two_mul, Real.exp_add]
    exact mul_le_mul ((E.dat n).d_le.2.trans_eq l) ((((E.dat n).int i a x y).2 σ).trans_eq l) (norm_nonneg _) (Real.exp_pos _).le
  · beta_reduce
    rw [diagonal_apply]
    split_ifs
    · exact ⟨isIntegral_natCast _, fun σ => by
        rw [map_natCast, Complex.norm_natCast]; exact (E.dat n).d_le.2.trans_eq l⟩
    · exact ⟨isIntegral_zero, fun σ => by simpa using (Real.exp_pos _).le⟩

def jetFrameReduction (Lk : E.Ar.Lk O.V) (x : E.Ar.W.X) : Lk.Y := Lk.act (Ph O) (Lk.red x)
theorem conj_op {t : O.V.Mat} (ht : Tame t) {θ} (v : Tower.Inv θ) {C : ℝ} (h : ∀ᶠ n in (E.S.U : Filter ℕ), ∀ p,
    CBdOn (C * O.V.s.et n - O.V.s.r n) (Ph O n p * (θ n).map (O.V.σ n p) * Pi' O n p - t n p) 0) (c0 : 0 ≤ C) (x) :
    jetFrameReduction Lk (E.Ar.W.op θ x) = Lk.act t (jetFrameReduction Lk x) := by
  have a := (fixes_jetFrame (Lk := Lk)).1
  have b := tame_Pi a
  have e₁ : ∀ n p (u : Matrix _ (E.Ar.X.reg.tower.G n) ℂ), Ph O n p * (Pi' O n p * u) = u := fun n p u =>
    ((E.dat n).Φ (O.γ n p)).mul_inv_cancel_left u
  have e₂ : ∀ n p (u : Matrix _ (E.Ar.X.reg.tower.G n) ℂ), Pi' O n p * (Ph O n p * u) = u := fun n p u =>
    ((E.dat n).Φ (O.γ n p)).inv_mul_cancel_left u
  have e₃ : ∀ n p (u : Matrix (E.Ar.X.reg.tower.G n) _ ℂ), u * Pi' O n p * Ph O n p = u := fun n p u =>
    Units.inv_mul_cancel_right u ((E.dat n).Φ (O.γ n p))
  have t₁ := Wb.tame_mul ht a (.of_forall fun _ _ => rfl)
  have t₂ := Wb.tame_mul b t₁ (.of_forall fun _ _ => rfl)
  obtain ⟨C₁, c1, h₁⟩ := id a
  obtain ⟨C₂, c2, h₂⟩ := id b
  rw [jetFrameReduction, jetFrameReduction, ← Lk.off_red _ θ t₂ v ⟨C₂ + (C + C₁), by positivity, fun ε hε => ?_⟩,
    ← Lk.act_mul _ _ _ a t₂ (.of_forall fun n p => (e₁ n p _).symm), Lk.act_mul _ _ _ ht a (.of_forall fun _ _ => rfl)]
  filter_upwards [h, h₁, h₂] with n h h₁ h₂ p
  refine ⟨0, by simp; positivity, ?_⟩
  have := Wb.complex_matrix_bound_mul (h₂ p).1 (Wb.complex_matrix_bound_mul (bounded_sub_comm (h p)) (h₁ p).1)
  rw [Matrix.sub_mul, e₃, Matrix.mul_sub, e₂] at this
  exact Ops.complexBoundedOn_mono this (le_of_eq (by ring))
theorem tt_eq (i a n p) : Ph O n p * (JetFrameMatrix₂ E i a n).map (O.V.σ n p) * Pi' O n p = tt E i a n (O.γ n p) :=
  congrArg (fun f => Ph O n p * (JetFrameMatrix₂ E i a n).map f * Pi' O n p) (funext (O.σ_eq n p))
theorem Th_shallow (Ls : SubLaws Lk) (h : O.Shallow) (i a x) :
    jetFrameReduction Lk (E.Ar.W.op (JetFrameMatrix₂ E i a) x) = both Lk (sh E.toLow i (Δ.ρ (E.X.u a) *ᵥ Δ.δ)) (jetFrameReduction Lk x) := by
  have t := Ls.tame (fun n _ => dg (sh E.toLow i (Δ.ρ (E.X.u a) *ᵥ Δ.δ)) n) _
    (Ls.pol.1 _ (sh_mem (E := E.toLow) i (Δ.ρ (E.X.u a) *ᵥ Δ.δ)))
  refine conj_op t (Th_inv i a) (h.mono fun n h p => ?_) (abs_nonneg E.X.C) x
  have k : CBdOn _ (tt E i a n (O.γ n p) - scaledAffineActionMatrix _ _ _ (sh E.toLow i (Δ.ρ (E.X.u a) *ᵥ Δ.δ) n) 1) 0 :=
    (E.dat n).shallow i a (O.γ n p)
  rw [scaledAffineActionMatrix_one_eq, ← tt_eq] at k
  exact Ops.complexBoundedOn_mono k (sub_le_sub (mul_le_mul (le_abs_self _) (O.et n).2 (Nat.cast_nonneg _) (abs_nonneg _)) h)
theorem Th_deep (h : O.Deep) (i a) : ∃ ψ, Iso ψ ∧ ψ (c Lk E.D.κ) = c Lk E.D.κ ∧
    ∀ x, jetFrameReduction Lk (E.Ar.W.op (JetFrameMatrix₂ E i a) x) = ψ (jetFrameReduction Lk x) := by
  obtain ⟨C, t⟩ := tt_two (E := E) i a
  have t' : Tame (S := O.V) fun n p => tt E i a n (O.γ n p) := tame_m (t.mono fun n t p => t _)
  refine ⟨_, Lk.act_iso _ t', ?_, fun x => conj_op (C := 0) t' (Th_inv i a) (.of_forall fun n p => complexBoundedOn_sub_of_eq (tt_eq i a n p)) le_rfl x⟩
  choose z β h₁ h₂ using fun n => (E.dat n).deep i a
  rw [PeriodBoundGradedLattices.Arena.c, ← E.y_eq]
  refine Lk.words (fun n p => z n (O.γ n p)) _ t' ⟨|E.X.C|, abs_nonneg _, fun ε hε => ?_⟩
  filter_upwards [h.1, E.H_eq, E.nw_eq, ((tendsto_natCast_atTop_atTop (R := ℝ).comp E.τ_top).const_div_atTop E.X.C).eventually_le_const hε]
    with n d₁ d₂ d₃ d₄ p
  refine ⟨β n (O.γ n p), (h₁ n _).trans (mul_le_mul_of_nonneg_right d₄ (Nat.cast_nonneg _)), ?_⟩
  have k := Ops.complexBoundedOn_mono (h₂ n (O.γ n p)) (sub_le_sub (mul_le_mul (le_abs_self _) (d₂.1.ge.trans d₁.1) (by positivity)
    (abs_nonneg _)) d₁.2)
  have e : ∑ w ∈ Finset.range (E.nw n), scaledAffineActionMatrix (Fin (E.S.J n)) (E.S.N n) (E.S.T n) (word Δ Cr (E.S.C n) (E.X.en w)) (z n (O.γ n p) w) =
      ∑ w ∈ Finset.range (E.Ar.nb n), kr ℂ (dg (E.Ar.h w) n) (intCastMatrix₂ ℂ (E.S.τ n (E.Ar.h w n).1) ⊗ₖ z n (O.γ n p) w) :=
    Finset.sum_congr (congrArg _ d₃) fun w _ => by rw [← E.h_eq]; rfl
  rw [e] at k
  exact k
theorem tr_op (r k a) (h0 : Cr.lv r = 0) (h1 : r ≠ Cr.sp 0) : ∃ φ, E.Keeps φ ∧ ∀ (O : E.Eye) (Lk : E.Ar.Lk O.V), SubLaws Lk → ∀ x,
    jetFrameReduction Lk (φ x) = both Lk (trc (fun _ => Pi.single r 1) k a) (jetFrameReduction Lk x) := by
  refine ⟨_, th_keeps (dg (trc (fun _ => Pi.single r 1) k a))
    (fun i => Units.map (Aff.map (Int.castRingHom _)) (trc (S := E.S) (fun _ => Pi.single r 1) k a i)) (m := 1) 1 one_ne_zero
    (by simp) (fun i r₁ r₂ => ?_) (fun i r₁ c => ?_), fun O Lk Ls x => ?_⟩
  · rw [Nat.cast_one, mul_one]
    refine ent_int _ ((1 : Matrix _ _ ℤ) r₁ r₂) ?_
    rw [Matrix.one_apply]; split_ifs <;> simp
  · refine ent_int _ (vecMulVec _ _ r₁ c) ?_
    simp only [vecMulVec_apply, Pi.single_apply]; split_ifs <;> simp
  · have p := Ls.pol.1 _ (tr1_mem E.toLow r k a)
    have t := Ls.tame (fun i _ => dg (trc (fun _ => Pi.single r 1) k a) i) _ p
    have f := (fixes_jetFrame (Lk := Lk)).1
    rw [jetFrameReduction, th_red Ls _ _ _ p fun i q => Aff.ext (by ext; exact map_intCast (O.V.σ i q) _) (by ext; exact map_intCast (O.V.σ i q) _)]
    refine (Lk.act_mul _ _ _ f t (.of_forall fun _ _ => rfl) _).symm.trans (Lk.act_mul _ _ _ t f (.of_forall fun n q => ?_) _)
    suffices z : Commute ((E.dat n).Φ (O.γ n q)).1 (scaledAffineActionMatrix _ _ _ (trc (S := E.S) (fun _ => Pi.single r 1) k a n) 1) by
      rw [scaledAffineActionMatrix_one_eq] at z
      exact z.eq
    refine (E.dat n).comm _ _ fun r' e => ?_
    obtain rfl : r' = r := by
      by_contra z
      exact e (funext fun x => by simp [vecMulVec_apply, z])
    exact ⟨h0, h1⟩
theorem jetFrame_act_iso : Iso (Lk.act (Ph O)) := Lk.act_iso _ (fixes_jetFrame (Lk := Lk)).1
theorem red_F : jetFrameReduction Lk (E.Ar.io (P0 E)) = c Lk (kap E.D.R₁ 1) := (congrArg _ (Lk.reduce_inclusion _ basePlace_mem)).trans fixes_jetFrame.2
theorem red_nrm (x) : nrm (jetFrameReduction Lk x) = nrm x := (jetFrame_act_iso.nrm_eq _).trans (Lk.red_nrm x)
theorem red_lip : LipschitzWith 1 (jetFrameReduction Lk) := .of_dist_le_mul fun x y =>
  (jetFrame_act_iso.dist_eq _ _).trans_le (Lk.red_lip.dist_le_mul x y)
theorem red_on (h : O.Deep) : IsoOn E.Ar.W.K (jetFrameReduction Lk) :=
  have a := jetFrame_act_iso (Lk := Lk)
  have b := Lk.red_iso h.2
  ⟨fun t x hx => by rw [jetFrameReduction, b.smul t hx, a.smul]; rfl, fun x hx y hy =>
    ⟨(a.dist_eq _ _).trans (b.dist_eq hx hy), by rw [jetFrameReduction, b.box hx hy, a.box]; rfl⟩⟩
theorem red_gr (Ls : SubLaws Lk) (h : O.Deep) {x} (hx : x ∈ E.Ar.W.K) {y} (hy : y ∈ E.Ar.Pl.K) :
    dist (O.red Lk (E.Ar.up.gr x)) (Lk.φ.fam fun _ => y) ≤ dist (jetFrameReduction Lk x) (Lk.φ.fam fun _ => y) := by
  refine Lk.grade h.2 _ _ (fixes_jetFrame (Lk := Lk)).1 (Ls.tame _ _ (Ls.pol.2.1 _)) (fun n p => ?_) x hx y hy
  have k := (E.dat n).tri (O.γ n p)
  rwa [← O.k_eq, ← O.a_eq, unitOrOne₂, dif_pos (Units.isUnit _), IsUnit.unit_of_val_units] at k

end Ca
end PeriodBoundGradedLattices
