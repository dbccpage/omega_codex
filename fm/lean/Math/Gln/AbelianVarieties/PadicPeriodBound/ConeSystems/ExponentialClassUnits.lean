import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.IndexEmbeddings
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.Calculus
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.Laws
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LawsAtPrimes.LimitLaws
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LawsAtPrimes.NearUniformTestFunctions

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N
variable {b : Base} {ι κ : ExponentialSizeIndexSets b}

theorem unif_perm {Ω Γ : Type} [Fintype Ω] {f g : Ω → Γ} (hf : Unif f) (hg : Unif g) : ∃ e : Equiv.Perm Ω, ∀ ω, f (e.symm ω) = g ω := by
  classical
  have e : ∀ a, {ω // g ω = a} ≃ {ω // f ω = a} := fun a => Fintype.equivOfCardEq (by
    rw [card_subtype, card_subtype]
    rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω⟩⟩
    · simp [Finset.eq_empty_of_isEmpty]
    have sj : ∀ {f : Ω → Γ}, Unif f → Function.Surjective f := fun {f} h a => by
      obtain ⟨x, hx⟩ := Finset.card_pos.1 ((h (f ω) a) ▸ Finset.card_pos.2 ⟨ω, by simp⟩)
      exact ⟨x, by simpa using hx⟩
    have := Fintype.ofSurjective f (sj hf)
    have k : ∀ {f : Ω → Γ}, Unif f → card Ω = card Γ * (Finset.univ.filter fun ω => f ω = a).card := fun {f} h => by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
        ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun x _ => by convert h x a
    have : Nonempty Γ := ⟨a⟩
    exact Nat.eq_of_mul_eq_mul_left card_pos ((k hg).symm.trans (k hf)))
  exact ⟨(Equiv.ofFiberEquiv e).symm, fun ω => Equiv.ofFiberEquiv_map e ω⟩
namespace Lt
variable {Λ : Lt b} {R R' : Type} [Fintype R] [Fintype R'] {Z Z' : Λ.LetterFamily R}
theorem t_top (Λ : Lt b) : Tendsto Λ.t b.U atTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp Λ.N_top)
theorem sc_le {t x y C : ℝ} (ht : 0 < t) (h : x ≤ 2 * √y) (h' : y ≤ C * t) : ((NNReal.sqrt t.toNNReal)⁻¹ : ℝ≥0) * x ≤ 2 * √C := by
  have := Real.sqrt_le_sqrt ((div_le_iff₀ ht).2 h')
  rw [Real.sqrt_div' _ ht.le, div_eq_inv_mul] at this
  rw [NNReal.coe_inv, Real.coe_sqrt, Real.coe_toNNReal _ ht.le]
  have := mul_le_mul_of_nonneg_left h (inv_nonneg.2 (Real.sqrt_nonneg t))
  linarith
theorem π_mul (g g' : Λ.LetterPermutations) : Λ.π (g * g') = Λ.π g * Λ.π g' := funext fun j => map_mul (Λ.ν j).π _ _
theorem π_one : Λ.π 1 = 1 := funext fun j => map_one (Λ.ν j).π
theorem π_inv (g : Λ.LetterPermutations) : Λ.π g⁻¹ = (Λ.π g)⁻¹ := funext fun j => map_inv (Λ.ν j).π _
theorem exists_uni (Λ : Lt b) (R : Type) [Fintype R] : ∃ Z : Λ.LetterFamily R, Uni Z := by
  refine ⟨fun j ω r => if h : card R ≤ Λ.J j then ω (Fin.castLE h (equivFin R r)) else 0, ?_⟩
  filter_upwards [Λ.J_top.eventually_ge_atTop (card R)] with j h
  simp only [dif_pos h]
  exact (unif_restrict (W := fun _ => ZMod (Λ.N j)) ((Fin.castLE_injective h).comp (equivFin R).injective)).ins
theorem Uni.congr (h : Uni Z) (e : ∀ᶠ j in (b.U : Filter ℕ), Z j = Z' j) : Uni Z' := by
  filter_upwards [h, e] with j h e using e ▸ h
theorem Uni.perm (h : Uni Z) (h' : Uni Z') : ∃ g : Λ.LetterPermutations, ∀ᶠ j in (b.U : Filter ℕ), mv g Z j = Z' j := by
  have : ∀ j, ∃ g : Equiv.Perm (Λ.Ω j), Unif (Z j) ∧ Unif (Z' j) → ∀ ω, Z j (g.symm ω) = Z' j ω := fun j => by
    by_cases a : Unif (Z j) ∧ Unif (Z' j)
    exacts [(unif_perm a.1 a.2).imp fun _ k _ => k, ⟨1, fun k => absurd k a⟩]
  choose g hg using this
  exact ⟨g, (h.and h').mono fun j a => funext (hg j a)⟩
theorem Uni.perms {P : ℕ → Type} (h : Uni Z) {Y : ∀ j, P j → Λ.Ω j → R → ZMod (Λ.N j)}
    (h' : ∀ᶠ j in (b.U : Filter ℕ), ∀ p, Unif (Y j p)) :
    ∃ g : ∀ j, P j → Equiv.Perm (Λ.Ω j), ∀ᶠ j in (b.U : Filter ℕ), ∀ p ω, Z j ((g j p).symm ω) = Y j p ω := by
  have : ∀ j p, ∃ g : Equiv.Perm (Λ.Ω j), Unif (Z j) ∧ Unif (Y j p) → ∀ ω, Z j (g.symm ω) = Y j p ω := fun j p => by
    by_cases a : Unif (Z j) ∧ Unif (Y j p)
    exacts [(unif_perm a.1 a.2).imp fun _ k _ => k, ⟨1, fun k => absurd k a⟩]
  choose g hg using this
  exact ⟨g, (h.and h').mono fun j a p => hg j p ⟨a.1, a.2 p⟩⟩
theorem Uni.mv (h : Uni Z) (g : Λ.LetterPermutations) : Uni (mv g Z) := h.mono fun j a => a.precomp (g j).symm.bijective
theorem unif_mulVec {N : ℕ} [NeZero N] [DecidableEq R] {a : Matrix R' R (ZMod N)} (h : Function.Surjective a.mulVec) :
    Unif a.mulVec := by
  classical
  exact IsNearUniform.unif (Ba.testNearUniform_of_surjective_hom a.mulVecLin.toAddMonoidHom h).nu
theorem Uni.lin (h : Uni Z) {a : ∀ j, Matrix R' R (ZMod (Λ.N j))} (s : ∀ᶠ j in (b.U : Filter ℕ), Function.Surjective (a j).mulVec) :
    Uni (lin a Z) := by
  classical
  filter_upwards [h, s] with j h s using h.comp (unif_mulVec s)
theorem Uni.bij (h : Uni Z) {f : ∀ j, (R → ZMod (Λ.N j)) → R' → ZMod (Λ.N j)} (s : ∀ᶠ j in (b.U : Filter ℕ), Function.Bijective (f j)) :
    Uni (Λ := Λ) fun j ω => f j (Z j ω) := by
  classical
  filter_upwards [h, s] with j h s using h.comp_bij s
theorem Uni.restrict (h : Uni Z) {e : R' → R} (i : Function.Injective e) : Uni (Λ := Λ) fun j ω r => Z j ω (e r) := by
  classical
  exact h.mono fun j h => h.comp (unif_restrict (W := fun _ => ZMod (Λ.N j)) i)
theorem Uni.extend (h : Uni Z) (R' : Type) [Fintype R'] : ∃ Y : Λ.LetterFamily R', Uni (Λ := Λ) fun j ω => Sum.elim (Z j ω) (Y j ω) := by
  obtain ⟨W, hW⟩ := exists_uni Λ (R ⊕ R')
  obtain ⟨g, hg⟩ := (hW.restrict Sum.inl_injective).perm h
  refine ⟨fun j ω r => W j ((g j).symm ω) (.inr r), (hW.mv g).congr (hg.mono fun j a => funext₂ fun ω r => ?_)⟩
  rcases r with r | r
  exacts [congrFun (congrFun a ω) r, rfl]
theorem small_of_ker_letter_le (Z : Λ.LetterFamily R) {Y : Λ.Var} (h : ∀ᶠ j in (b.U : Filter ℕ), Setoid.ker (Z j) ≤ Y j) : HasFewClasses (b.U : Filter ℕ) Λ.t Y := by
  classical
  exact ⟨card R, h.mono fun j a => ⟨_, by rw [card_fun, ZMod.card]; simp [t], (det_top (Z j)).mono_right a⟩⟩
theorem small_cell₃ (μ) (Z : Λ.LetterFamily R) : HasFewClasses (b.U : Filter ℕ) Λ.t (cell₃ μ Z) := small_of_ker_letter_le Z (.of_forall fun _ => ker_le_ker fun _ _ e => by rw [e])
theorem small_lower₂ (μ) (Z : Λ.LetterFamily R) : HasFewClasses (b.U : Filter ℕ) Λ.t (low μ Z) := small_of_ker_letter_le Z (.of_forall fun _ => ker_le_ker fun _ _ e => by rw [e])
def SmU (Λ : Lt b) {P : ℕ → Type} (Y : ∀ j, P j → Setoid (Λ.Ω j)) : Prop :=
  ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), ∀ p, ∃ m : ℕ, Real.log m ≤ C * Λ.t j ∧ Det m ⊤ (Y j p)
theorem smU_of {P : ℕ → Type} (Z : ∀ j, P j → Λ.Ω j → R → ZMod (Λ.N j)) {Y : ∀ j, P j → Setoid (Λ.Ω j)}
    (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ p, Setoid.ker (Z j p) ≤ Y j p) : Λ.SmU Y := by
  classical
  exact ⟨card R, h.mono fun j a p => ⟨_, by rw [card_fun, ZMod.card]; simp [t], (det_top (Z j p)).mono_right (a p)⟩⟩
theorem uniformlySmall_comap {P : ℕ → Type} {Y : Λ.Var} (h : HasFewClasses (b.U : Filter ℕ) Λ.t Y) (g : ∀ j, P j → Λ.Ω j → Λ.Ω j) :
    Λ.SmU fun j p => Setoid.comap (g j p) (Y j) := h.imp fun _ h => h.mono fun j ⟨m, a, d⟩ p => ⟨m, a, (d.comap (g j p)).mono_left fun _ _ _ => trivial⟩
theorem SmU.nrm {F : ℕ → Type} [∀ j, Field (F j)] (W : ∀ j, LeveledPartitionPartyModel (F j)) {P : ℕ → Type} {Y : ∀ j, P j → Setoid (Λ.Ω j)}
    (h : Λ.SmU Y) : ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), ∀ p, nrm (Λ.fil (W j) j (Y j p)) ≤ C := by
  obtain ⟨C, h⟩ := h
  refine ⟨2 * √C, ?_⟩
  filter_upwards [h, Λ.t_top.eventually_gt_atTop 0] with j h t p
  obtain ⟨m, a, d⟩ := h p
  rw [fil, nrm_smul]
  exact sc_le t (Ba.nrm_le (uniform_variable_laws.2.1 _ _ _ _ _) d) a
theorem uniformlySmall_const {P : ℕ → Type} {Y : Λ.Var} (h : HasFewClasses (b.U : Filter ℕ) Λ.t Y) : Λ.SmU fun j (_ : P j) => Y j :=
  h.imp fun _ h => h.mono fun _ h _ => h
theorem SmU.par {A : Arith} {P : ℕ → Type} {Y : ∀ j, P j → Setoid (Λ.Ω j)} (h : Λ.SmU Y) :
    Par b fun j p => Λ.fil A.toLeveledPartitionPartyModel j (Y j p) := (h.nrm fun _ => A.toLeveledPartitionPartyModel).imp fun _ h => h.mono fun _ h p => ⟨⟨_, _, (uniform_variable_laws.2.1 _ _ _ _ A.toLeveledPartitionPartyModel).plus _, rfl⟩, h p⟩
theorem SmU.tight {F : ℕ → Type} [∀ j, Field (F j)] (W : ∀ j, LeveledPartitionPartyModel (F j)) {Y : ∀ j, ι.ι j → Setoid (Λ.Ω j)} (h : Λ.SmU Y) :
    Tight W fun j a => Λ.fil (W j) j (Y j a) := fun ε hε => by
  obtain ⟨C, h⟩ := h.nrm W
  obtain ⟨a, ha⟩ := uniform_variable_laws.2.2 C ε hε
  exact ⟨a, h.mono fun j h p => ha _ _ _ _ ((uniform_variable_laws.2.1 _ _ _ _ (W j)).plus _) (h p)⟩
theorem mv_fil {F : Type} [Field F] (W : LeveledPartitionPartyModel F) (j) (g : Equiv.Perm (Λ.Ω j)) (Y) :
    W.mv ((Λ.ν j).π g) (Λ.fil W j Y) = Λ.fil W j (Setoid.comap g.symm Y) := by
  rw [fil, fil, LeveledPartitionPartyModel.mv_smul, (uniform_variable_laws.2.1 _ _ _ _ _).mv]
theorem red_fil (A : Arith) (p : Nat.Primes) (j Y) : A.reduceFiltration p (Λ.fil A.toLeveledPartitionPartyModel j Y) = Λ.fil (A.res p) j Y := (Fil.mapVal_smul _ _ _ _ _).trans (congrArg _ (A.reduceFiltration_F _ ((uniform_variable_laws.2.1 _ _ _ _ A.toLeveledPartitionPartyModel).plus _)))
end Lt
section
variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b k) {Λ : Lt b} {Y Y' : Λ.Var}
theorem Sys.pt_congr (s : HasFewClasses (b.U : Filter ℕ) Λ.t Y) (h : ∀ᶠ j in (b.U : Filter ℕ), Y j = Y' j) : S.pt ι Y = S.pt ι Y' := S.par_congr ((Lt.uniformlySmall_const s).tight W) (h.mono fun j e => by rw [e])
theorem Sys.rename_point_eq_point_comap (s : HasFewClasses (b.U : Filter ℕ) Λ.t Y) (g : Λ.LetterPermutations) :
    S.ren (Λ.π g) (S.pt ι Y) = S.pt ι fun j => Setoid.comap (g j).symm (Y j) := (S.partition_rename _ _ ((Lt.uniformlySmall_const s).tight W)).trans (congrArg S.par (funext₂ fun j _ => Lt.mv_fil _ j _ _))
theorem Sys.emb_pt (s : HasFewClasses (b.U : Filter ℕ) Λ.t Y) (E : Emb ι κ) : S.emb E (S.pt ι Y) = S.pt κ Y := S.emb_par E _ ((Lt.uniformlySmall_const s).tight W)
end
variable {A : Arith} {F : Fld} {Λ : Lt b} {Y : Λ.Var}
theorem GlobalLocalConeSystem.pt_mem (W : GlobalLocalConeSystem A b F) {H} (hH : Bud b H) (s : HasFewClasses (b.U : Filter ℕ) Λ.t Y) : W.S.pt ι Y ∈ W.K H ι := W.par_mem _ _ _ hH (Lt.uniformlySmall_const s).par
theorem GlobalLocalConeSystem.red_pt (W : GlobalLocalConeSystem A b F) (v) (s : HasFewClasses (b.U : Filter ℕ) Λ.t Y) : W.red v (W.S.pt ι Y) = (W.Z v).pt ι Y := (W.red_par v ι _ ((Lt.uniformlySmall_const s).tight _)).trans (congrArg (W.Z v).par (funext₂ fun j _ => Lt.red_fil A _ j _))
theorem GlobalLocalConeSystem.on_pt (W : GlobalLocalConeSystem A b F) {H} (hH : Bud b H) {R : Type} [Fintype R] {Γ : ℕ → Type} (f : ∀ j, (R → ZMod (Λ.N j)) → Γ j) :
    W.S.PointsFollowRenamings (W.K H ι) fun Z : Λ.LetterFamily R => W.S.pt ι fun j => Setoid.ker fun ω => f j (Z j ω) :=
  have s : ∀ Z : Λ.LetterFamily R, HasFewClasses (b.U : Filter ℕ) Λ.t fun j => Setoid.ker fun ω => f j (Z j ω) := fun Z =>
    Lt.small_of_ker_letter_le Z (.of_forall fun _ => ker_le_ker fun _ _ e => by rw [e])
  ⟨fun Z _ => W.pt_mem hH (s Z), fun g Z _ => W.S.rename_point_eq_point_comap (s Z) g, fun Z _ h => W.S.pt_congr (s Z) (h.mono fun _ e => by rw [e])⟩
theorem Look.red_pt {W : GlobalLocalConeSystem A b F} {W₀ S} (L : Look W W₀ S) (s : HasFewClasses (b.U : Filter ℕ) Λ.t Y) :
    L.red (W.S.pt ι Y) = (L.φ ι).fam fun _ => W₀.S.pt ι Y := L.red_par ι _ (Lt.uniformlySmall_const s).par
theorem Look.in_pt {W : GlobalLocalConeSystem A b F} {W₀ S} (L : Look W W₀ S) {Y : ∀ j, S.P j → Setoid (Λ.Ω j)} (s : Λ.SmU Y) :
    (L.φ ι).In fun p => W₀.S.pt ι fun j => Y j (p j) := L.in_par ι (fun j p => Λ.fil A.toLeveledPartitionPartyModel j (Y j p.1)) (Lt.SmU.par (s.imp fun _ h => h.mono fun _ h p => h p.1))

namespace Cx
variable {n l d : ℕ} {Δ : Seeded n} {D : Datum Δ l d} (c : Cx A D)
instance (F) : CountableInterFilter (c.most F) := by unfold most; infer_instance
theorem most_le (F) : c.most F ≤ Most c.b F c.S.et := inf_le_left
theorem eventually_admissible_most_places (F) : ∀ᶠ v in c.most F, c.IsAdmissibleWindow v := mem_inf_of_right (mem_principal_self _)
theorem pick (hP : ConeSelectionStatement) {F : Fld} {Q : ∀ j, Set (Plc (F.L j))} (h : IsHeavyPlaceFamily c.b c.S.et Q)
    (l : ∀ j, ∀ v ∈ Q j, c.c₀ * c.X j ≤ v.p.1 ∧ v.p.1 ≤ c.X j) : ∃ᶠ v in c.most F, ∀ᶠ j in (c.b.U : Filter ℕ), v j ∈ Q j := frequently_inf_principal.2 ((hP c.b F _ Q (fun j => (one_le_pow₀ (c.b.ge j)).trans (c.S.bud j)) h).mono fun _ a =>
    ⟨a.mono fun j a => l j _ a, a⟩)
theorem neBot (hP : ConeSelectionStatement) : (c.most c.F).NeBot ∧ (c.most Rat).NeBot := ⟨frequently_true_iff_neBot _ |>.1 ((c.pick hP c.heavy.1 fun _ _ a => a).mono fun _ _ => trivial),
    frequently_true_iff_neBot _ |>.1 ((c.pick hP c.heavy.2 fun _ _ a => a).mono fun _ _ => trivial)⟩
theorem H₀_top : Tendsto c.b.H₀ c.b.U atTop := by
  refine tendsto_atTop_mono' _ ?_ c.Λ.t_top
  filter_upwards [c.J_le] with j h
  have a : (1 : ℝ) ≤ c.τ j := by exact_mod_cast (c.τ_le j).2.2
  exact le_trans (le_mul_of_one_le_left (Real.log_natCast_nonneg _) (one_le_pow₀ a)) h.1
variable {c} {p q : ExponentialSizeIndexSets c.b → Prop}
theorem ForAllLargeIndexSets.mono (h : c.ForAllLargeIndexSets p) (l : ∀ ι, p ι → q ι) : c.ForAllLargeIndexSets q := h.imp fun _ h ι a => l ι (h ι a)
theorem ForAllLargeIndexSets.and (h : c.ForAllLargeIndexSets p) (h' : c.ForAllLargeIndexSets q) : c.ForAllLargeIndexSets fun ι => p ι ∧ q ι := by
  obtain ⟨ι, h⟩ := h
  obtain ⟨κ, h'⟩ := h'
  refine ⟨ι.mul κ, fun μ a => ⟨h μ (a.of_le (.of_forall fun j => ⟨by positivity, ?_⟩)), h' μ (a.of_le (.of_forall fun j => ⟨by positivity, ?_⟩))⟩⟩
  · exact_mod_cast (Nat.le_mul_of_pos_right _ card_pos).trans_eq (card_prod _ _).symm
  · exact_mod_cast (Nat.le_mul_of_pos_left _ card_pos).trans_eq (card_prod _ _).symm
theorem exists_index_card_mul_exp_le (ι : ExponentialSizeIndexSets c.b) : ∃ κ : ExponentialSizeIndexSets c.b, ∀ j, card (ι.ι j) * Real.exp (c.b.H₀ j) ≤ card (κ.ι j) := by
  refine ⟨ι.mul { ι := fun j => Fin (⌊Real.exp (c.b.H₀ j)⌋₊ + 1), small := ⟨2, .of_forall fun j => ?_⟩ }, fun j => ?_⟩
  · have := c.b.ge j
    have a := Nat.floor_le (Real.exp_pos (c.b.H₀ j)).le
    have := Real.add_one_le_exp (c.b.H₀ j)
    rw [Real.log_le_iff_le_exp (by exact_mod_cast card_pos), two_mul, Real.exp_add, card_fin]
    push_cast; nlinarith
  · rw [card_prod, card_fin]; push_cast
    exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by positivity)
theorem ForAllLargeIndexSets.exists (h : c.ForAllLargeIndexSets p) : ∃ ι, p ι := by
  obtain ⟨ι, h⟩ := h
  obtain ⟨κ, k⟩ := exists_index_card_mul_exp_le ι
  refine ⟨κ, h κ (squeeze_zero (fun j => by positivity) (fun j => ?_) (Real.tendsto_exp_atTop.comp c.H₀_top).inv_tendsto_atTop)⟩
  rw [div_le_iff₀ (by exact_mod_cast card_pos), Pi.inv_apply, Function.comp_apply, le_inv_mul_iff₀' (Real.exp_pos _)]
  exact k j
theorem ev_emb (ι : ExponentialSizeIndexSets c.b) : c.ForAllLargeIndexSets fun κ => Nonempty (Emb ι κ) := ⟨ι, fun _ => exists_emb⟩
theorem ev_all (ι : ExponentialSizeIndexSets c.b) : c.ForAllLargeIndexSets fun κ => ∀ (ν : ExponentialSizeIndexSets c.b) (C : ℝ),
    (∀ᶠ j in (c.b.U : Filter ℕ), Real.log (card (ν.ι j)) ≤ C * c.Λ.t j) → Nonempty (Emb (ι.mul ν) κ) := by
  obtain ⟨κ, k⟩ := exists_index_card_mul_exp_le ι
  refine ⟨κ, fun μ a ν C h => exists_emb (a.of_le ?_)⟩
  filter_upwards [h, c.J_le, (tendsto_natCast_atTop_atTop (R := ℝ)).comp c.τ_top |>.eventually_ge_atTop C] with j h J t
  refine ⟨by positivity, le_trans ?_ (k j)⟩
  have a : (1 : ℝ) ≤ c.τ j := by exact_mod_cast (c.τ_le j).2.2
  rw [card_prod, Nat.cast_mul]
  refine mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (by exact_mod_cast card_pos)).1 (h.trans (le_trans ?_ J.1))) (by positivity)
  exact mul_le_mul_of_nonneg_right (t.trans (le_self_pow₀ a two_ne_zero)) (Real.log_natCast_nonneg _)
theorem Car.emb {ι κ : ExponentialSizeIndexSets c.b} {T rd rd'} (V : Car ι T rd) (E : Emb ι κ) (h : ∀ Z, Lt.Uni Z → rd' Z = c.W₀.S.emb E (rd Z))
    (u : ∀ j s s', IsUnit (T.θ j s s')) :
    ∃ V' : Car κ T rd', (∀ Z, V'.y₂ Z = c.W.S.emb E (V.y₂ Z)) ∧ ∀ Z, V'.y Z = c.W.S.emb E (V.y Z) := by
  have on : ∀ y : c.Λ.LetterFamily T.R → _, c.W.S.PointsFollowRenamings (c.W.K c.S.et ι) y → c.W.S.PointsFollowRenamings (c.W.K c.S.et κ) fun Z => c.W.S.emb E (y Z) := fun y o =>
    ⟨fun Z h => c.W.emb_mem E c.S.bud (o.mem Z h), fun g Z h => by rw [Sys.rename_embedding, o.ren g Z h], fun Z Z' h => by rw [o.congr Z Z' h]⟩
  refine ⟨⟨_, _, on _ V.on₂, on _ V.on, fun Z hZ => ?_, V.fin.mono fun v a Z hZ => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · have e : (fun p => rd' (T.gal p Z)) = fun p => c.W₀.S.emb E (rd (T.gal p Z)) := funext fun p =>
      h _ (hZ.lin (.of_forall fun j => mulVec_surjective_iff_exists_right_inverse.2 (u j _ _).exists_right_inv))
    have k := c.LocalConeData.emb_fam E (V.inf Z hZ).1
    rw [e, ← k.2, ← (V.inf Z hZ).2, Look.emb_red]
    exact ⟨k.1, rfl⟩
  · rw [GlobalLocalConeSystem.red_emb, GlobalLocalConeSystem.red_emb, a Z hZ]
theorem F_laws (c : Cx A D) (a) : D.F a 1 = 1 ∧ ∀ s s', D.F a (s * s') = D.F a s' * D.F a s := by
  obtain ⟨π, hπ⟩ := D.split
  have e : π.map (Int.cast : ℤ → ZMod (l ^ a)) * D.ι.map (Int.cast : ℤ → ZMod (l ^ a)) = 1 := by
    have := congrArg (Int.castRingHom (ZMod (l ^ a))).mapMatrix hπ
    rw [map_one] at this
    exact (Matrix.map_mul (f := Int.castRingHom _)).symm.trans this
  have i : ∀ x y : Matrix (Fin d) (Fin d) (ZMod (l ^ a)), D.ι.map (Int.cast : ℤ → ZMod (l ^ a)) * x = D.ι.map (Int.cast : ℤ → ZMod (l ^ a)) * y → x = y :=
    fun x y h => by rw [← Matrix.one_mul x, ← Matrix.one_mul y, ← e, Matrix.mul_assoc, Matrix.mul_assoc, h]
  have fe : ∀ s, (D.r a s⁻¹).1 * D.ι.map (Int.cast : ℤ → ZMod (l ^ a)) = D.ι.map (Int.cast : ℤ → ZMod (l ^ a)) * D.F a s := D.F_eq a
  refine ⟨i _ _ (by rw [← fe]; simp), fun s s' => i _ _ ?_⟩
  rw [← Matrix.mul_assoc, ← fe, ← fe, Matrix.mul_assoc, ← fe, ← Matrix.mul_assoc, _root_.mul_inv_rev, map_mul, Units.val_mul]
theorem F_unit (c : Cx A D) (a s) : IsUnit (D.F a s) :=
  IsUnit.of_mul_eq_one (D.F a s⁻¹) (by rw [← (c.F_laws a).2, inv_mul_cancel, (c.F_laws a).1])
theorem J_unit (a) : IsUnit (MumfordTateTateForms.Q.md (l ^ a) D.J) := by
  rw [isUnit_iff_isUnit_det, show (MumfordTateTateForms.Q.md (l ^ a) D.J).det = (D.J.det : ℤ) from (RingHom.map_det (Int.castRingHom (ZMod (l ^ a))) D.J).symm]
  exact (ZMod.coe_int_isUnit_iff_isCoprime _ _).2 (by exact_mod_cast D.J_unit.symm.pow_left)
theorem c_unit (c : Cx A D) (a s) : IsUnit (D.form a s).choose := by
  have h := ((isUnit_transpose _).2 (c.F_unit a s)).mul (J_unit (D := D) a) |>.mul (c.F_unit a s)
  rw [(D.form a s).choose_spec, isUnit_iff_isUnit_det, det_smul, card_fin] at h
  exact (isUnit_pow_iff c.pos.ne').1 (isUnit_of_mul_isUnit_left h)
theorem units (c : Cx A D) : (∀ j s s', IsUnit (c.K4.θ j s s')) ∧ (∀ j s s', IsUnit (c.FirstLevelKind.θ j s s')) ∧ ∀ j s s', IsUnit (c.SecondLevelKind.θ j s s') := by
  refine ⟨fun j s s' => ?_, fun j s s' => (c.F_unit _ s).kronecker (c.F_unit _ s'), fun j s s' => ?_⟩
  · simp only [four, isUnit_fromBlocks_zero₂₁]
    exact ⟨⟨isUnit_one, Units.isUnit _⟩, (Units.isUnit _).kronecker (Units.isUnit _), (Units.isUnit _).kronecker (Units.isUnit _)⟩
  · rw [isUnit_iff_isUnit_det, det_unique]; exact c.c_unit _ s
end Cx

end PeriodBoundConeSystems
