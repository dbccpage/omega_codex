import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.SmallPolynomials
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ReadingsOnGrid

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc pr variableMap₂ FunOf finsetBoxSum)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.N (mx Tri)
open PeriodBoundJetGap (Fld)
open PeriodBoundJetGap.Gap (WOn)
open HadamardCones (IsometryFamily co)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V : Type} [Fintype V]
variable {c : Rc A 𝕂 k ℛ 𝒞} {σ σ' : Type} [Fintype σ] [Fintype σ'] {Γ : ℕ → Type}
open Rc HullContext TE
namespace TP
open JetTheory.FiniteVariables U
open JetTheory (Indep)
theorem mean_of {X : Type*} [MetricSpace X] [Hadamard X] [HCone X] {x : ℕ → X} {m : X} {a : ℝ} (i : ∀ n, nrm m ^ 2 ≤ ip (x n) m)
    (s : ∀ M : ℕ, nrm (boxSum x M) ^ 2 ≤ a * M + M ^ 2 * nrm m ^ 2) (K) (h : HadamardCones.IsClosedConvex K) (l : ∀ n, x n ∈ K) : m ∈ K := by
  obtain ⟨p, q⟩ := Hadamard.proj_spec (show Hadamard.IsClosedConvexNonempty K from ⟨h.1, h.2, _, l 0⟩) m
  generalize Hadamard.proj K m = y at p q
  refine (dist_eq_zero.1 (by_contra fun n => ?_) : m = y) ▸ p
  obtain ⟨M, b⟩ := exists_nat_gt (|a| / dist m y ^ 2)
  have M0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) b
  rw [div_lt_iff₀ (by positivity)] at b
  have u := (Finset.card_nsmul_le_sum (Finset.range M) _ ((nrm y ^ 2 + nrm m ^ 2 + dist m y ^ 2) / 2) fun n _ => show _ ≤ ip y (x n) by
    have := q _ (l n)
    rw [dist_sq_eq y, dist_sq_eq m (x n), coneInner_comm m (x n)] at this; linarith [i n]).trans (sum_ip_le_ip_boxSum₂ _ _ M)
  have w := sq_nonneg (dist ((M : ℝ≥0) • y) (boxSum x M))
  rw [dist_sq_eq, nrm_smul, coneInner_smul_left, NNReal.coe_natCast] at w
  rw [Finset.card_range, nsmul_eq_mul] at u
  nlinarith [s M, mul_le_mul_of_nonneg_left u M0.le, mul_lt_mul_of_pos_left b M0, mul_le_mul_of_nonneg_right (le_abs_self a) M0.le]
section
variable {v : Win c.F} {ι : ExponentialSizeIndexSets c.b} {D : σ → ℕ} {X X' : IntegerVariableFamily ι σ} (I : c.WindowInRange v)
include I
theorem integerPoint_congr_of_nearlyEq (h : IntegerFamilyCondition v X) (h' : IntegerFamilyCondition v X') (e : σ' ↪ σ) (o : ∀ α, D α ≠ 0 → α ∈ Set.range e) (l : EqModPowUpToSmallEntropy v (fun j s α => X j s (e α)) fun j s α => X' j s (e α)) :
    zp v D X = zp v D X' := ((c.pl v).S.rename_one₂ 1 (.of_forall fun _ => rfl) _).symm.trans (rename_integerPoint_eq_of_nearlyEq I h h' 1 e o l)
theorem hullPoint_at_place_of_box (ξ : c.BoxesWithCopies σ) (l : ∀ᶠ j in c.UU, c.Q j ^ (2 * k + 2) ≤ ξ.m j) (M : ℕ) :
    IntegerFamilyCondition v (ι := ι) fun j _ (p : Fin M × σ) => iv (coord (ξ.m j) (ξ.e j (p.1, p.2))) := ae_all (by
  filter_upwards [l, ξ.ok, I.eventually_windowPower_bounds₂ (2 * k), c.eventually_log_pow_le₂ 4, (c.τ_Q (2 * 4)).lt, c.tendsto_logScale_atTop₃.eventually_gt_atTop 0] with j l o p g t z _
  have : NeZero (ξ.m j) := ⟨by omega⟩
  have u := unif_coords (β := fun _ : Fin M × σ => ξ.m j) (fun _ => o) (l := fun p => ξ.e j (p.1, p.2)) fun _ _ e => by
    simpa [Prod.ext_iff, Fin.ext_iff] using (ξ.e j).injective (congrArg Prod.snd e)
  have q : pw v (2 * k) j * c.Q j ≤ ξ.m j := (Nat.mul_le_mul_right _ p.2.2).trans l
  obtain ⟨E, a, -, b⟩ := hats (Z := fun _ => ()) (pw v (2 * k) j) u (JetTheory.indep_of_disjoint u.1.choose_spec (fun _ _ _ => rfl) (Finset.disjoint_empty_right _))
    fun _ => (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt t)).trans q
  refine ⟨E, unif_inst a, fun α => ⟨loc_iv _ _, (b α).trans ?_⟩⟩
  rw [inv_pow, div_le_iff₀ (Nat.cast_pos.2 (by omega)), le_inv_mul_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_left (g.1.trans (by exact_mod_cast t.le : _ ≤ (c.Q j : ℝ))) (by positivity)).trans (by exact_mod_cast q))
theorem norm_sq_boxSum_shifts_le {G : Nam V σ} {J} (ξ : c.BoxesWithCopies σ) (l : ∀ᶠ j in c.UU, c.Q j ^ (2 * k + 2) ≤ ξ.m j) (g : c.Gd G) (g' : ∀ i, c.Gd (G + ξ.x V 1 i)) (dp' : Dep c J G) (o : ξ.Off J)
    (s : IntegerPointFamily V ι) {a : ℝ} (n : ∀ i, nrm (zp v (dp false D) (Vsn (G + ξ.x V 1 i) s)) ^ 2 ≤ a) (M : ℕ) :
    nrm (boxSum (fun i => zp v (dp false D) (Vsn (G + ξ.x V 1 i) s)) M) ^ 2 ≤ a * M + M ^ 2 * nrm (zp v (dp true D) (Vsn G s)) ^ 2 := by
  have : NeZero (2 * k) := ⟨by have := c.pos; omega⟩
  obtain ⟨E, w, i⟩ := IntegerFamilyCondition.exists_residue_family_indep I (g.hq I s) (Z := fun j _ ω (p : Fin M × σ) => iv (coord (ξ.m j) (ξ.e j (p.1, p.2))) ω) (ae_all (by
    filter_upwards [dp', eventually_all.2 fun i : Fin M => o i] with j a b r
    refine JetTheory.indep_of_disjoint (fun _ _ z => by simp only [taylorCoeffAt₂, a z]) (fun _ _ z => funext fun p => ?_)
      ((Finset.disjoint_biUnion_right _ Finset.univ _).2 fun i _ => (b i).symm)
    simp only [iv, coord, z _ (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p.1, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ p.2)⟩))]))
  obtain ⟨F, w', i'⟩ := IntegerFamilyCondition.exists_residue_family_indep I (hullPoint_at_place_of_box I ξ l M) (Z := tup E) (i.mono fun _ i => i.symm)
  let T : ℕ → Hwq v ι σ := fun i j s p ω => (if h : i < M then F j s (⟨i, h⟩, p) ω else 0) + E j s (p, 0) ω
  have t : ∀ᶠ a in ae ι, U.JointlyUniform (fun p : Fin M × σ => T p.1 a.1 a.2 p.2) ∧ Indep (fun ω (p : Fin M × σ) => T p.1 a.1 a.2 p.2 ω) (tup E a.1 a.2) := by
    filter_upwards [w'.1, i'] with a u i
    simp only [T, Fin.is_lt, dite_true]
    exact (JetTheory.ShiftOrder.shift (unif_inst u) i fun y p => y (p.2, 0)).imp_left unif_inst
  have e : ∀ i < M, zp v (dp false D) (Vsn (G + ξ.x V 1 i) s) = jetPointAtPlace D (T i) ⊞₂ jetPointAtPlace (dp true D) E := fun i h => by
    have W : IsUniformHatOf c.lg (fun j s y ω => E j s y ω + if ∑ u, (y.2 u : ℕ) = 0 then F j s (⟨i, h⟩, y.1) ω else 0) (Vsn (G + ξ.x V 1 i) s) :=
      ⟨(w.1.and i').mono fun a u => unif_inst (JetTheory.ShiftOrder.shift (unif_inst u.1) u.2.symm fun f y => if ∑ u, (y.2 u : ℕ) = 0 then f (⟨i, h⟩, y.1) else 0).1, fun y =>
        (w.2 y).two (w'.2 (⟨i, h⟩, y.1)) (fun _ _ a b => a + if ∑ u, (y.2 u : ℕ) = 0 then b else 0) (.of_forall fun a ω => by
          rw [Vsn, Pi.add_apply, taylorCoeff_add, show taylorCoeffAt₂ (ξ.x V 1 i a.1) _ y ω = _ from taylorCoeff_C _ _ _ _, Pi.one_apply, one_mul, Int.cast_add]
          beta_reduce
          split_ifs
          exacts [add_sub_add_comm _ _ _ _, by rw [Int.cast_zero, add_zero, add_zero, add_zero]])⟩
    have f : ∀ α : TaylorIndex₂ k V σ, dp true D α ≠ 0 → α ∈ Set.range (Function.Embedding.subtype fun y : TaylorIndex₂ k V σ => ¬∑ u, (y.2 u : ℕ) = 0) :=
      fun α n => ⟨⟨α, fun z => n (if_pos ⟨rfl, z⟩)⟩, rfl⟩
    rw [integerPoint_eq_residuePoint I ((g' i).hq I s) W, residuePoint_eq_box_split I fun y => ∑ u, (y.2 u : ℕ) = 0, residuePoint_eq_comp_embedding I (jetFamilyCondition_of_whole W) ⟨fun p => (p, 0), Prod.mk_left_injective _⟩ fun y n =>
      ⟨y.1, Prod.ext rfl (funext fun u => Fin.ext (Finset.sum_eq_zero_iff.1 (by_contra fun z => n (if_neg z)) u (Finset.mem_univ u)).symm)⟩,
      show (fun y : TaylorIndex₂ k V σ => if ∑ u, (y.2 u : ℕ) = 0 then 0 else dp false D y) = dp true D from funext fun y => by simp only [dp, true_and, Bool.false_eq_true, false_and, if_false],
      residuePoint_eq_comp_embedding I (jetFamilyCondition_of_whole W) _ f, residuePoint_eq_comp_embedding I (jetFamilyCondition_of_whole w) _ f]
    exact congrArg₂ _ (congrArg₂ _ (funext fun p => by simp [dp]) (funext₃ fun _ _ _ => funext fun _ => by simp [T, h, add_comm]))
      (congrArg _ (funext₃ fun _ _ y => funext fun _ => (congrArg _ (if_neg y.2)).trans (add_zero _)))
  have O := orth (E := E) (Z := fun j s ω (p : Fin M × σ) => T p.1 j s p.2 ω) (t.mono fun _ t => t.2.symm)
  have B : ∀ i < M, jetPointAtPlace D (T i) ∈ PlacePointSet v fun j s ω (p : Fin M × σ) => T p.1 j s p.2 ω := fun i h =>
    subset_of_funOf (fun _ _ _ _ z => funext fun p => congrFun z (⟨i, h⟩, p)) (jetPoint_mem_firstJetSet I)
  rw [boxSum_congr_of_lt₂ e, sum_prod convex_secondJetSet convex_firstJetSet (fun x a y b => (coneInner_comm _ _).trans (O y b x a)) M fun i h => ⟨B i h, jetPoint_mem_firstJetSet I⟩, sum_const, integerPoint_eq_residuePoint I (g.hq I s) w]
  refine add_le_add_left (kill (t.mono fun _ t => t.1) fun i h => ⟨jetPoint_mem_firstJetSet I, le_trans ?_ (n i)⟩) _
  rw [e i h, nrm_box_sq, coneInner_comm, O _ (jetPoint_mem_firstJetSet I) _ (B i h)]; linarith [sq_nonneg (nrm (jetPointAtPlace (dp true D) E))]
end
variable {h : HullContext c V} (M : c.Nms V) (H : h.Hul) (N : c.PartialDegreeName V σ) {d : σ → ℕ} {R : Nam V σ} {o : Bool}
include M
theorem gd0 : c.Gd N.G := by simpa using (M.gd N 0 (fit_zero N)).1
theorem dep : Dep c N.I N.G := .of_forall (M.lo N).2
theorem fit_of_off_of_low (ξ : c.BoxesWithCopies σ) {n} (f : ξ.Off N.I) (l : c.Lo N.K (ξ.x V n 0)) (i) : N.Fit (ξ.x V n i) := ⟨fr_of (dep_x ξ n i) (f i), fun C => by
  filter_upwards [l C, M.sw ξ 0 i] with j a b ω
  have := b.2.1 n 0
  rw [Equiv.swap_apply_left] at this
  exact this ▸ a _⟩
include H
theorem hullPoint_nearlyEq (l : DepthCondition k d) (f : N.Fit R) (e : ∀ y, dp o d y ≠ 0 → Sml (ι := c.O h.e) c.lg fun j s => taylorCoeffAt₂ (k := k) (R j) (associatedPoint _ h.e j s) y) : h.hp o d (N.G + R) = h.hp o d N.G :=
  (H.rq o l (M.gd N R f).1).eq (H.rq o l (gd0 M N)) h.sq (.of_forall fun _ I => integerPoint_congr_of_nearlyEq I ((M.gd N R f).1.hq I _) ((gd0 M N).hq I _) (.subtype (dp o d · ≠ 0))
    (fun α n => ⟨⟨α, n⟩, rfl⟩) fun y => (e y.1 y.2).mono (.of_forall fun _ _ _ z => by simpa [Vsn, taylorCoeff_add] using congrArg Int.cast z))
theorem car (C : ℕ) (l : DepthCondition k d) (f : N.Fit R) (e : ∀ᶠ j in c.UU, (Set.range (R j)).encard ≤ C) : h.hp o d (N.G + R) = h.hp o d N.G :=
  hullPoint_nearlyEq M H N l f fun y _ => (Sml.small_of_ncard_range_le (X := fun j _ => R j) c.tendsto_logScale_atTop₃ C (ae_all ((e.and (fr_loc f.1)).mono fun _ a _ => ⟨a.2, (Set.encard_le_coe_iff_finite_ncard_le.1 a.1).2⟩))).mono
    (.of_forall fun _ _ _ z => by simp only [taylorCoeffAt₂, z])
theorem con (l : DepthCondition k d) (f : N.Fit R) (e : ∀ᶠ j in c.UU, ∀ ω p, (R j ω p).totalDegree = 0) : h.hp true d (N.G + R) = h.hp true d N.G :=
  hullPoint_nearlyEq M H N l f fun y n => (Sml.const (Γ := fun _ => Unit) c.tendsto_logScale_atTop₃ fun _ _ => ()).mono (ae_all (e.mono fun j a s ω ω' _ => by
    have z : ¬∑ u, (y.2 u : ℕ) = 0 := fun z => n (if_pos ⟨rfl, z⟩)
    beta_reduce
    rw [show R j = _ from funext₂ fun ω p => MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (a ω p), taylorCoeff_C, taylorCoeff_C, if_neg z, if_neg z]))
theorem shift (Y : ∀ j, NameSampleSpace → Γ j) (C : ℝ) (l : DepthCondition k d) (f : N.Fit R) (y : c.Fr N.I Y) (e : ∀ᶠ j in c.UU, JetTheory.H (Y j) ≤ C * c.lg j ∧ FunOf (R j) (Y j)) :
    h.pt Y ⊞₂ h.hp o d (N.G + R) = h.pt Y ⊞₂ h.hp o d N.G := by
  let Z j := if Loc (Y j) then Y j else fun _ => Y j default
  have z : ∀ᶠ j in c.UU, Z j = Y j := (fr_loc y).mono fun _ a => if_pos a
  have q : c.HasLogEntropyBound C Z := ⟨fun j => by unfold Z; split_ifs with a; exacts [a, JetTheory.Vars.loc_const _], (z.and e).mono fun _ a => a.1 ▸ a.2.1⟩
  rw [← show h.pt Z = h.pt Y from par_nr _ (q.t c.K) fun ε p => z.mono fun j a _ => by rw [a, dist_self]; exact p.le]
  have g := (M.gd N R f).1
  refine ((IsLocalReading.pt h.sq q).box (H.rq o l g) h.sq).eq ((IsLocalReading.pt h.sq q).box (H.rq o l (gd0 M N)) h.sq) h.sq (.of_forall fun v I => ?_)
  have s : ∀ᶠ a in ae (c.O h.e), Vsn (N.G + R) (associatedPoint _ h.e) a.1 a.2 = fun α ω => Vsn N.G (associatedPoint _ h.e) a.1 a.2 α ω + Vsn R (associatedPoint _ h.e) a.1 a.2 α (Function.invFun (Z a.1) (Z a.1 ω)) :=
    ae_all ((z.and e).mono fun j a s => funext₂ fun α ω => (taylorCoeff_add _ _ _ _ _).trans (by
      simp only [Vsn, taylorCoeffAt₂, a.1, a.2.2 _ _ (Function.invFun_eq ⟨ω, rfl⟩)]))
  refine (congrArg _ (par_ae _ (tight_jetPoint_family I) (tight_jetPoint_family I) (s.mono fun _ => congrArg _))).trans (point_box_integerPoint_shift I ((gd0 M N).hq I _) (((g.hq I _).and s).mono fun _ a => a.2 ▸ a.1) q
    (ae_all ((z.and y).mono fun j a s => ?_)) (fun j s α x => Vsn R (associatedPoint _ h.e) j s α (Function.invFun (Z j) x)) fun _ _ _ _ => rfl)
  obtain ⟨a, _, b, b'⟩ := a
  exact JetTheory.indep_of_disjoint (fun _ _ z => by simp only [Vsn, taylorCoeffAt₂, (M.lo N).2 j z]) (a ▸ b) b'.symm
theorem mean (ξ : c.BoxesWithCopies σ) (l : DepthCondition k d) (f : ξ.Off N.I) (L : c.Lo N.K (ξ.x V 1 0)) (e : ∀ᶠ j in c.UU, c.Q j ^ (2 * k + 2) ≤ ξ.m j) :
    ∀ K, HadamardCones.IsClosedConvex K → (∀ i, h.hp false d (N.G + ξ.x V 1 i) ∈ K) → h.hp true d N.G ∈ K := by
  have F := fit_of_off_of_low M N ξ f L
  have g := fun i => (M.gd N _ (F i)).1
  refine mean_of (a := (∑ y : TaylorIndex₂ k V σ, min (dp false d y) (dp false d y) : ℕ) * h.s2) (fun i => ?_) fun n => ?_
  · rw [← con M H N l (F i) (.of_forall fun _ _ _ => MvPolynomial.totalDegree_C _), ← coneInner_self, H.gram _ _ _ _ _ l l (g i), H.gram _ _ _ _ _ l l (g i)]
    exact le_of_eq (congrArg (fun x : ℕ => x * h.s2) (Finset.sum_congr rfl fun y _ => by unfold dp; split_ifs <;> simp_all))
  obtain ⟨v, ⟨a, b⟩, I⟩ := ((((IsLocalReading.bS h.sq (fun i => H.rq false l (g i)) n).nrm h.sq).and ((H.rq true l (gd0 M N)).nrm h.sq)).and most_in).exists
  rw [a, b]
  exact norm_sq_boxSum_shifts_le I ξ e (gd0 M N) g (dep M N) f _ (fun i => ((coneInner_self _).symm.trans (gram_limit_eq_sum_min I ((g i).hq I _) h.s2_eq fun _ => ⟨dp_le l _, dp_le l _⟩)).le) n
end TP

end TranscendenceDegreeOne.E
