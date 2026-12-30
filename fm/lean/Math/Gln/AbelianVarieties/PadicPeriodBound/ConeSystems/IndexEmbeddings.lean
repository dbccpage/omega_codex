import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.TameInverse
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.LetterStatements
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.ProductsAndReading
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.Laws

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N
variable {b : Base} {ι κ μ ν : ExponentialSizeIndexSets b}

section
variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b k)
theorem Sys.op_congr {θ θ' : Mat k κ ι} (q : IsQuasiIsomorphism₂ θ) (h : ∀ᶠ j in (b.U : Filter ℕ), θ j = θ' j) : S.op θ = S.op θ' := (S.op_nr _ _ q (.of_eq h)).symm
theorem Sys.op_bij {θ : Mat k κ ι} (q : IsQuasiIsomorphism₂ θ) : Function.Bijective (S.op θ) := by
  obtain ⟨φ, a, -, c⟩ := q.inv
  refine ⟨(S.op_iso θ q).1.injective, fun y => ⟨S.op φ y, ?_⟩⟩
  rw [← S.op_mul _ _ q a, S.op_nr _ _ IsQuasiIsomorphism₂.one c, S.op_one]
theorem Sys.rename_congr_of_eventually_eq {g g' : ℕ → GG Name} (h : ∀ᶠ j in (b.U : Filter ℕ), g j = g' j) (x : S.X ι) : S.ren g x = S.ren g' x := by
  rw [← S.rename_one₂ (g * g'⁻¹) (h.mono fun j a => by simp [a]) (S.ren g' x), ← S.ren_mul, inv_mul_cancel_right]
theorem Sys.ren_inv (g : ℕ → GG Name) (x : S.X ι) : S.ren g⁻¹ (S.ren g x) = x ∧ S.ren g (S.ren g⁻¹ x) = x := by
  constructor <;> rw [← S.ren_mul] <;> exact S.rename_one₂ _ (.of_forall fun j => by simp) _
theorem Sys.copy_congr_of_eventually_eq {ρ ρ' : RenamingFamily ν} (h : ∀ᶠ j in (b.U : Filter ℕ), ρ j = ρ' j) (x : S.X ι) : S.cp ρ x = S.cp ρ' x := dist_le_zero.1 (S.cp_le _ _ _ _ _ fun q => by
  rw [S.rename_congr_of_eventually_eq (g' := fun j => ρ' j (q j)) (h.mono fun j a => by rw [a]), dist_self])
theorem Sys.rename_copy_eq_copy_mul (ρ : RenamingFamily ν) (g) (x : S.X ι) : S.ren g (S.cp ρ x) = S.cp (fun j q => g j * ρ j q) x := by
  simpa [S.rename_one₂ 1 (.of_forall fun _ => rfl)] using S.rename_copies_rename₂ ρ g 1 x
theorem Sys.copy_rename₂ (ρ : RenamingFamily ν) (g) (x : S.X ι) : S.cp ρ (S.ren g x) = S.cp (fun j q => ρ j q * g j) x := by
  simpa [S.rename_one₂ 1 (.of_forall fun _ => rfl)] using S.rename_copies_rename₂ ρ 1 g x
theorem Tight.congr {z z' : ∀ j, ι.ι j → (W j).M.F} (t : Tight W z) (h : ∀ᶠ j in (b.U : Filter ℕ), z j = z' j) : Tight W z' := fun ε e =>
  (t ε e).imp fun _ a => by filter_upwards [a, h] with j a h using h ▸ a
theorem Sys.par_congr {z z' : ∀ j, ι.ι j → (W j).M.F} (t : Tight W z) (h : ∀ᶠ j in (b.U : Filter ℕ), z j = z' j) :
    S.par z = S.par z' := dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique (S.par_dist _ _ t (t.congr h))
  (tendsto_const_nhds.congr' (h.mono fun j a => by simp [a]))))
end
structure Emb (ι κ : ExponentialSizeIndexSets b) where
  ν : ExponentialSizeIndexSets b
  e : ∀ j, ι.ι j × ν.ι j → κ.ι j
  inj : ∀ᶠ j in (b.U : Filter ℕ), Function.Injective (e j)
  sim : (ι.mul ν).Sim κ
theorem exists_emb (h : κ.Lil fun j => card (ι.ι j)) : Nonempty (Emb ι κ) := by
  have l : ∀ᶠ j in (b.U : Filter ℕ), max 1 (card (κ.ι j) / card (ι.ι j)) = card (κ.ι j) / card (ι.ι j) :=
    (ExponentialSizeIndexSets.Lil.iff.1 h 1 one_pos).mono fun j a => max_eq_right (Nat.div_pos (by simpa using a) card_pos)
  let ν : ExponentialSizeIndexSets b := { ι := fun j => Fin (max 1 (card (κ.ι j) / card (ι.ι j))), ne := fun _ => ⟨⟨0, lt_max_of_lt_left one_pos⟩⟩
                                          small := κ.small.imp fun _ a => a.mono fun j a => le_trans (Real.log_le_log (by simp)
                                            (by rw [card_fin]; exact_mod_cast max_le card_pos (Nat.div_le_self _ _))) a }
  have c : ∀ᶠ j in (b.U : Filter ℕ), card (ι.ι j × ν.ι j) + card (κ.ι j) % card (ι.ι j) = card (κ.ι j) :=
    l.mono fun j a => by rw [card_prod, card_fin, a, Nat.div_add_mod]
  have : ∀ j, ∃ e : ι.ι j × ν.ι j → κ.ι j, card (ι.ι j × ν.ι j) ≤ card (κ.ι j) → Function.Injective e := fun j => by
    by_cases a : card (ι.ι j × ν.ι j) ≤ card (κ.ι j)
    · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le a; exact ⟨e, fun _ => e.injective⟩
    · exact ⟨Classical.arbitrary _, fun x => absurd x a⟩
  choose e he using this
  refine ⟨⟨ν, e, c.mono fun j a => he j (by omega), ExponentialSizeIndexSets.Sim.symm (h.of_le (c.mono fun j a => ?_))⟩⟩
  have x := congrArg (Nat.cast (R := ℝ)) a
  have y := (Nat.cast_le (α := ℝ)).2 (Nat.mod_lt (card (κ.ι j)) (card_pos (α := ι.ι j))).le
  have z := Nat.cast_nonneg (α := ℝ) (card (κ.ι j) % card (ι.ι j))
  rw [Nat.cast_add] at x; constructor <;> linarith
def Emb.fst (ι ν : ExponentialSizeIndexSets b) : Emb ι (ι.mul ν) := ⟨ν, fun _ => id, .of_forall fun _ => Function.injective_id, .refl _⟩
section
variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b k) (E : Emb ι κ)
def Sys.emb (x : S.X ι) : S.X κ := S.op (ι := ι.mul E.ν) (fun j => mx (k j) (E.e j)) (S.cp 1 x)
theorem Sys.emb_iso : Iso (S.emb E) := (S.op_iso _ (IsQuasiIsomorphism₂.mx E.inj E.sim)).comp (S.cp_iso _)
theorem Sys.rename_embedding (g x) : S.ren g (S.emb E x) = S.emb E (S.ren g x) := by
  rw [Sys.emb, Sys.emb, S.rename_operator_comm _ _ (IsQuasiIsomorphism₂.mx E.inj E.sim), S.rename_copy_eq_copy_mul, S.copy_rename₂]; simp
theorem Sys.emb_par (z : ∀ j, (W j).M.F) (t : Tight W (ι := ι) fun j _ => z j) :
    S.emb E (S.par fun j _ => z j) = S.par fun j _ => z j := by
  have u : ∀ μ : ExponentialSizeIndexSets b, Tight W (ι := μ) fun j _ => z j := fun _ ε e => (t ε e).imp fun _ a => a.mono fun _ a _ => a (Classical.arbitrary _)
  have e : S.cp (ν := E.ν) 1 (S.par (ι := ι) fun j _ => z j) = S.par fun j _ => z j :=
    (S.partition_copy 1 _ t).trans ((S.partition_rename (ι := ι.mul E.ν) 1 _ (u _)).symm.trans (S.rename_one₂ 1 (.of_forall fun _ => rfl) _))
  rw [Sys.emb, e]; exact S.par_op _ _ _ (IsQuasiIsomorphism₂.mx E.inj E.sim) (u _) (u _) (.of_forall fun _ _ _ _ => rfl)
end
variable {A : Arith} {F : Fld}
theorem Par.tight {z : ∀ j, ι.ι j → A.M.F} (h : Par b z) : Tight (fun _ => A.toLeveledPartitionPartyModel) z := fun ε e =>
  let ⟨C, h⟩ := h; (uniform_variable_laws.2.2 C ε e).imp fun _ k => h.mono fun j a s => by
    obtain ⟨⟨c, x, p, q⟩, n⟩ := a s
    rw [q] at n ⊢; exact k ℚ A.toLeveledPartitionPartyModel x c p n
theorem up_cast {L ι κ k : Type} [Field L] [CommRing k] (f : 𝓞 L →+* k) (t : Matrix κ ι ℤ) : (intCastMatrix₂ (𝓞 L) t).map f = intCastMatrix₂ k t := by
  ext; simp [intCastMatrix₂]
theorem GlobalLocalConeSystem.indexEmbedding_matrix_mem (W : GlobalLocalConeSystem A b F) {H} (hH : Bud b H) {e : ∀ j, ι.ι j → κ.ι j} (q : IsQuasiIsomorphism₂ (k := F.L) fun j => mx _ (e j)) (x) :
    W.S.op (fun j => mx _ (e j)) x ∈ W.K H κ ↔ x ∈ W.K H ι := by
  have := W.int_mem H ι κ (fun j => mx _ (e j)) 0 hH (by simpa only [up, map_functionMatrix] using q) (.of_forall fun j a' a σ => by
    unfold mx; split_ifs <;> simp) x
  simpa only [up, map_functionMatrix] using this
theorem GlobalLocalConeSystem.reduction_matrixOfMap (W : GlobalLocalConeSystem A b F) (v : Win F) {e : ∀ j, ι.ι j → κ.ι j} (q : IsQuasiIsomorphism₂ (k := fun j => (v j).k) fun j => mx _ (e j)) (x) :
    W.red v (W.S.op (fun j => mx _ (e j)) x) = (W.Z v).op (fun j => mx _ (e j)) (W.red v x) := by
  simpa only [up, map_functionMatrix] using W.red_int v ι κ (fun j => mx _ (e j)) (by simpa only [map_functionMatrix] using q) x
theorem GlobalLocalConeSystem.red_cast (W : GlobalLocalConeSystem A b F) (v : Win F) (t : Mat (fun _ => ℤ) κ ι) (q : IsQuasiIsomorphism₂ (k := fun j => (v j).k) fun j => intCastMatrix₂ _ (t j)) (x) :
    W.red v (W.S.op (fun j => intCastMatrix₂ _ (t j)) x) = (W.Z v).op (fun j => intCastMatrix₂ _ (t j)) (W.red v x) := by
  simpa only [up, up_cast] using W.red_int v ι κ (fun j => intCastMatrix₂ _ (t j)) (by simpa only [up_cast] using q) x
theorem GlobalLocalConeSystem.cast_mem (W : GlobalLocalConeSystem A b F) {H} (hH : Bud b H) (t : Mat (fun _ => ℤ) κ ι) (C : ℝ) (q : IsQuasiIsomorphism₂ (k := F.L) fun j => intCastMatrix₂ _ (t j))
    (le : ∀ᶠ j in (b.U : Filter ℕ), ∀ x y, |(t j x y : ℝ)| ≤ Real.exp (C * H j)) (x) :
    W.S.op (fun j => intCastMatrix₂ _ (t j)) x ∈ W.K H κ ↔ x ∈ W.K H ι := by
  have := W.int_mem H ι κ (fun j => intCastMatrix₂ _ (t j)) C hH (by simpa only [up, up_cast] using q) (le.mono fun j l a' a σ => by
    simpa [intCastMatrix₂] using l a' a) x
  simpa only [up, up_cast] using this
theorem GlobalLocalConeSystem.emb_mem (W : GlobalLocalConeSystem A b F) (E : Emb ι κ) {H} (hH : Bud b H) {x} (hx : x ∈ W.K H ι) : W.S.emb E x ∈ W.K H κ := (W.indexEmbedding_matrix_mem (ι := ι.mul E.ν) hH (IsQuasiIsomorphism₂.mx E.inj E.sim) _).2 (W.cp_mem _ _ _ _ hH _ hx)
theorem GlobalLocalConeSystem.red_emb (W : GlobalLocalConeSystem A b F) (E : Emb ι κ) (v x) : W.red v (W.S.emb E x) = (W.Z v).emb E (W.red v x) := by
  rw [Sys.emb, W.reduction_matrixOfMap (ι := ι.mul E.ν) v (IsQuasiIsomorphism₂.mx E.inj E.sim), W.red_cp]; rfl
theorem GlobalLocalConeSystem.red_box (W : GlobalLocalConeSystem A b F) (v) {x y : W.S.X ι} (h : dist (W.red v x) (W.red v y) = dist x y) :
    W.red v (x ⊞₂ y) = W.red v x ⊞₂ W.red v y ∧ ip (W.red v x) (W.red v y) = ip x y := ⟨map_box (W.red_lip v ι).1 (W.red_lip v ι).2.2 h, by rw [ip, ip, h, (W.red_lip v ι).2.1, (W.red_lip v ι).2.1]⟩
instance (H) : CountableInterFilter (Most b F H) := by unfold Most; infer_instance
theorem GlobalLocalConeSystem.iso_closure (W : GlobalLocalConeSystem A b F) {H} (hH : Bud b H) {C : Set (W.S.X ι)} (hc : C.Countable) (l : C ⊆ W.K H ι) :
    ∀ᶠ v in Most b F H, IsoOn (closure C) (W.red v) := by
  have := (eventually_countable_ball (hc.prod hc) (l := Most b F H) (p := fun v q _ => dist (W.red v q.1) (W.red v q.2) = dist q.1 q.2)).2
    fun q a => W.red_iso H ι hH _ (l a.1) _ (l a.2)
  refine this.mono fun v a => ⟨fun c x _ => (W.red_lip v ι).2.2 c x, fun x hx y hy => ?_⟩
  have k := (W.red_lip v ι).1.continuous
  have e : dist (W.red v x) (W.red v y) = dist x y := closure_minimal (t := {q : _ × _ | dist (W.red v q.1) (W.red v q.2) = dist q.1 q.2})
    a (isClosed_eq (by fun_prop) (by fun_prop)) (show (x, y) ∈ closure (C ×ˢ C) by rw [closure_prod_eq]; exact ⟨hx, hy⟩)
  exact ⟨e, (W.red_box v e).1⟩
theorem exists_sep {X : Type} [MetricSpace X] [Hadamard X] [HCone X] {K : Set X} (hK : IsClosedUnderAddSmul K) {I : Type} [Countable I]
    (f : I → X → X) (hf : ∀ i, Continuous (f i) ∧ ∀ x ∈ K, f i x ∈ K) {C₀ : Set X} (hc : C₀.Countable) (l : C₀ ⊆ K) :
    ∃ C : Set X, C.Countable ∧ C₀ ⊆ C ∧ C ⊆ K ∧ IsClosedUnderAddSmul (closure C) ∧ ∀ i, ∀ x ∈ closure C, f i x ∈ closure C := by
  obtain ⟨Q, qc, qd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let st (C : Set X) : Set X := C ∪ (⋃ i, f i '' C) ∪ Set.image2 box C C ∪ Set.image2 (fun (c : ℝ≥0) x => c • x) Q C
  let D (n : ℕ) : Set X := st^[n] (insert 0 C₀)
  have s : ∀ n, D (n + 1) = st (D n) := fun n => Function.iterate_succ_apply' _ _ _
  have m : Monotone D := monotone_nat_of_le_succ fun n x a => s n ▸ .inl (.inl (.inl a))
  have p : ∀ n, (D n).Countable ∧ D n ⊆ K := fun n => by
    induction n with
    | zero => exact ⟨hc.insert _, Set.insert_subset hK.zero l⟩
    | succ n ih =>
      rw [s]
      refine ⟨((ih.1.union (Set.countable_iUnion fun _ => ih.1.image _)).union (ih.1.image2 ih.1 _)).union (qc.image2 ih.1 _), ?_⟩
      rintro _ (((a | ⟨_, ⟨i, rfl⟩, x, a, rfl⟩) | ⟨x, a, y, a', rfl⟩) | ⟨c, -, x, a, rfl⟩)
      exacts [ih.2 a, (hf i).2 _ (ih.2 a), hK.box (ih.2 a) (ih.2 a'), hK.smul _ (ih.2 a)]
  refine ⟨⋃ n, D n, Set.countable_iUnion fun n => (p n).1, fun x a => Set.mem_iUnion.2 ⟨0, .inr a⟩, Set.iUnion_subset fun n => (p n).2,
    ⟨subset_closure (Set.mem_iUnion.2 ⟨0, .inl rfl⟩), fun c x a => ?_, fun x a y a' => ?_⟩, fun i x a => ?_⟩
  · refine map_mem_closure₂ (f := fun (c : ℝ≥0) (x : X) => c • x) HCone.continuous_smul (qd c) a ?_
    rintro c q x ⟨_, ⟨n, rfl⟩, a⟩
    exact Set.mem_iUnion.2 ⟨n + 1, s n ▸ .inr ⟨c, q, x, a, rfl⟩⟩
  · refine map_mem_closure₂ (f := box) continuous_box a a' ?_
    rintro x ⟨_, ⟨n, rfl⟩, a⟩ y ⟨_, ⟨n', rfl⟩, a'⟩
    exact Set.mem_iUnion.2 ⟨max n n' + 1, s _ ▸ .inl (.inr ⟨x, m (le_max_left _ _) a, y, m (le_max_right _ _) a', rfl⟩)⟩
  · refine map_mem_closure (hf i).1 a ?_
    rintro x ⟨_, ⟨n, rfl⟩, a⟩
    exact Set.mem_iUnion.2 ⟨n + 1, s n ▸ .inl (.inl (.inr (Set.mem_iUnion.2 ⟨i, x, a, rfl⟩)))⟩

namespace Look
open Sight
variable {W : GlobalLocalConeSystem A b F} {W₀ : GlobalLocalConeSystem A b Rat} {S : Sight b F} (L : Look W W₀ S)
theorem act_congr {t t' : S.Mat κ ι} (q : Tame t) (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ p, t j p = t' j p) : L.act t = L.act t' := (L.act_off _ _ q (.of_eq h)).symm
theorem act_one (y : L.Y ι) : L.act (fun _ _ => 1) y = y := (L.act_iso _ (Tame.one (ι := ι))).1.injective (by
  simpa only [Matrix.mul_one] using (L.act_mul _ _ Tame.one Tame.one y).symm)
theorem off_red {t : S.Mat κ ι} {θ : PeriodBoundConeSystems.Mat F.L κ ι} (q : Tame t) (o : Off t fun j p => (θ j).map (S.σ j p)) (x) :
    L.act t (L.red x) = L.red (W.S.op θ x) := by rw [← L.act_off _ _ q o, L.act_red _ (q.off o)]
theorem red_inj {x y : W.S.X ι} (hx : x ∈ W.K S.et ι) (hy : y ∈ W.K S.et ι) (h : L.red x = L.red y) : x = y := dist_eq_zero.1 (by rw [← (L.red_iso ι).dist_eq hx hy, h, dist_self])
def emb (E : Emb ι κ) (y : L.Y ι) : L.Y κ := L.act (ι := ι.mul E.ν) (fun j _ => mx ℂ (E.e j)) (L.cp 1 y)
theorem emb_red (E : Emb ι κ) (x) : L.emb E (L.red x) = L.red (W.S.emb E x) := by
  rw [emb, L.cp_red]
  exact L.off_red (Tame.mx (ι := ι.mul E.ν) (e := fun j _ => E.e j) (E.inj.mono fun _ a _ => a) E.sim).1
    (.of_eq (.of_forall fun _ _ => (map_functionMatrix _ _).symm)) _
theorem emb_fam (E : Emb ι κ) {y} (h : (L.φ ι).In y) : (L.φ κ).In (fun p => W₀.S.emb E (y p)) ∧
    L.emb E ((L.φ ι).fam y) = (L.φ κ).fam fun p => W₀.S.emb E (y p) := by
  have t := Tame.mx (S := S) (ι := ι.mul E.ν) (e := fun j _ => E.e j) (E.inj.mono fun _ a _ => a) E.sim
  have c : ∀ (R : Type) [CommRing R] j, intCastMatrix₂ R (mx ℤ (E.e j)) = mx R (E.e j) := fun R _ j => map_functionMatrix (Int.castRingHom R) _
  have := L.act_fam (ι.mul E.ν) κ (fun j => mx ℤ (E.e j)) _ (by simpa only [c] using t.1) (by simpa only [c] using t.2)
    (L.copy_family ι E.ν 1 y h).1
  simp only [c] at this
  exact ⟨this.1, by rw [emb, (L.copy_family ι E.ν 1 y h).2]; exact this.2⟩
end Look

end PeriodBoundConeSystems
