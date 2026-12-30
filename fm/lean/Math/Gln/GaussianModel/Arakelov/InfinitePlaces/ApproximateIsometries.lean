import Gln.GaussianModel.Arakelov.InfinitePlaces.LocalValuedField
import Gln.GaussianModel.Arakelov.Eigenspaces.FrameExchange

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open GaussianCohomology Matrix GaussianFoundations GaussianFoundations.Laurent Filter Topology GaussianVarieties Setting Ground MeasureTheory
open Arakelov.Places (Over IsNearBoundedHeight)
open Arakelov.Transfer (Link Ruler)
open RankTwoForms.Planes (Adm Frame Width)
open scoped Kronecker
variable [Ground] {v : L.Place} (o : Over none v) {α κ Λ : Type} [Fintype κ] [DecidableEq κ] [Fintype Λ] [DecidableEq Λ] {ε : ℝ} {U : Ruler} {b : ℕ}

def vanishingPoleSequences : Subring (ℕ → Ops) where
  carrier := {x | (∀ n, x n ∈ tight o) ∧ ∀ s < 0, Tendsto (depth o s <| x ·) atTop (𝓝 0)}
  zero_mem' := ⟨by simp, by simp [depth]⟩
  one_mem' := ⟨by simp, fun _ l => squeeze_zero (fun _ => depth_nonneg ..) (fun _ => (depth_mono o _ l.le).trans (depth_one o)) tendsto_const_nhds⟩
  neg_mem' h := ⟨(neg_mem <| h.1 ·), by simpa [depth, fun x => eq_neg_of_add_eq_zero_left ((toMap_add (x := -x) (y := x)).symm.trans (by simp))] using h.2⟩
  add_mem' h k := ⟨fun n => add_mem (h.1 n) (k.1 n), fun s l => squeeze_zero (fun _ => depth_nonneg ..) (fun _ => depth_add ..) (by simpa using (h.2 s l).add (k.2 s l))⟩
  mul_mem' {x y} h k := ⟨fun n => mul_mem (h.1 n) (k.1 n), fun s l => squeeze_zero (fun _ => depth_nonneg ..) (fun n => by simpa using depth_mul o (s / 2) (s / 2) (x n) (y n))
    (by simpa using (h.2 (s / 2) (by linarith)).add (k.2 (s / 2) (by linarith)))⟩

def term (n : ℕ) : vanishingPoleSequences o →+* Ops := (Pi.evalRingHom _ n).comp (vanishingPoleSequences o).subtype

def rep (X : (Matrix κ κ (vanishingPoleSequences o))ˣ) (n : ℕ) : Ops →+* Matrix κ κ Ops := (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct (X.map (term o n).mapMatrix.1))).comp (scalar κ)
theorem rep_eq (X : (Matrix κ κ (vanishingPoleSequences o))ˣ) (n x) : rep o X n x = X.1.map (term o n) * scalar κ x * X⁻¹.1.map (term o n) := rfl

theorem ae_mem_calm_of_smallHeight_graph {x : ℕ → Ops} {c : ℝ} (pos : 0 < c) (h : ∀ n, IsNearBoundedHeight 0 (2⁻¹ ^ n * c) (toMap (x n)).graph) : ∀ᵐ v, ∀ o : Over none v, x ∈ vanishingPoleSequences o := by
  choose ω p int le poles using fun n => Places.exists_poles (h n)
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 fun a : {a : ℚ // 0 < (a : ℝ)} => (poles n).r_le (s := none) a.2, Places.ae_tendsto_zero (f := fun n v => .ofReal (ω n v / c))
    (fun n => ((int n).div_const c).aemeasurable.ennreal_ofReal) fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal ((int n).div_const c) (.of_forall fun _ => div_nonneg (p n _) pos.le), integral_div]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ pos).2 (le n))] with v r lim o
  replace lim : Tendsto (ω · v) atTop (𝓝 0) := by simpa [div_nonneg (p _ v) pos.le, pos.ne'] using ((ENNReal.tendsto_toReal (by simp)).comp lim).mul_const c
  refine ⟨fun n ε e => ?_, fun s l => ?_⟩
  · have up := tendsto_ratCast_atTop_iff (R := ℝ).2 tendsto_id
    obtain ⟨a, k, l⟩ := ((up.eventually_gt_atTop 0).and (((up.const_div_atTop (ω n v)).div_const _).eventually_le_const (u := ε) (by simpa))).exists
    exact ⟨_, (r n ⟨a, k⟩ o).trans l⟩
  obtain ⟨a, k, l⟩ := exists_rat_btwn (show 0 < -s / 2 by linarith)
  exact squeeze_zero (fun _ => depth_nonneg ..) (fun n => (depth_mono o _ (by linarith)).trans (r n ⟨a, k⟩ o)) (by simpa using (lim.div_const _).div_const _)

theorem exists_remainders [Finite α] (m : α → Qbar × ℝ) {b : ℝ} (pb : 0 < b) (pos : 0 < ε) : ∃ y : α → F, ∀ {t} {M : Width τ} [M.Linear] (𝔉 : Frame matrices M), 0 < t → M.scale = b * t →
    ∃ u : Opsˣ, IsNearBoundedHeight 0 (ε * t) (toMap u).graph ∧ IsNearBoundedHeight 0 (ε * t) (toMap u⁻¹.1).graph ∧
      ∀ z, modulus z = t → ∀ a, ‖rows 𝔉 (fun i => Line.rem (M i) (gal z (m a).1) (m a).2) - u * toOps (actOp z (y a)) * u⁻¹.1‖ ≤ ε := by
  obtain ⟨f, num, h⟩ := Places.exists_maps (fun a => ((m a).1, Pascal.clamp (m a).2)) pb pos Set.not_countable_univ
  choose y e using fun a => show ∃ y : F, graphIn y = (f a).graph from
    let ⟨y, e⟩ := (range_graph_iff Kbar.incl (y := Mirror.of.symm (toMap.symm (f a)))).1 (by simpa [← graph_toMap] using Pascal.field_le (num a).1.field)
    ⟨Mirror.of y, (graph_ofFEmb ..).symm.trans (by simp [e, ← graph_toMap])⟩
  refine ⟨y, fun {t M} _ 𝔉 p scale => ?_⟩
  obtain ⟨u, -, cheap, d⟩ := h t.log 𝔉 (by rwa [Real.exp_log p]) le_top
  rw [Real.exp_log p] at cheap
  refine ⟨⟨toMap.symm u, toMap.symm u⁻¹.1, toMap.injective (by simp), toMap.injective (by simp)⟩, by simpa, ?_, fun z mod a => ?_⟩
  · convert cheap.comap (.pull Sum.swap); ext; simp [Lin.Sub.mem_iff_rel]
    exact ⟨fun h => h ▸ congr($u.mul_inv _), fun h => h ▸ congr($u.inv_mul _)⟩
  have norm (u : Opsˣ) (x y : Ops) : ‖x - u * y * u⁻¹.1‖ ≤ dist (toMap (u⁻¹.1 * x * u)).graph (toMap y).graph := by
    rw [graph_toMap, graph_toMap, Op.dist_graph]
    exact le_trans (b := ‖u * (u⁻¹.1 * x * u - y) * u⁻¹.1‖) (by simp [mul_sub, sub_mul, mul_assoc])
      ((Neumann.mul_le_left ..).trans ((Neumann.mul_le_right ..).trans (le_mul_of_one_le_left (norm_nonneg _) one_le_two)))
  refine (norm ..).trans ((d (Pascal.galOf z) a _ ((tendsto_nat_ceil_mul_div_atTop (Pascal.clamp_mem _).1).comp M.tendsto_cast)).trans_eq' ?_)
  rw [graph_toOps, graphIn_actOp, e, Pascal.act_eq z (num a).1.field, show t.log = z.1.toAdd from mod ▸ Real.log_exp _]
  simp [Pascal.transpose_rem, gal_eq, mul_assoc]

open Polynomial in
def rest (c : Qbar) (n p q : ℕ) : Qbar := (X ^ p %ₘ (X - C c) ^ n).coeff q

variable [Plain]

def onLeg (s : Site) (b : ℕ) (a : τ → ℕ → ℕ → Qbar) : Matrix (Fin b) (Fin b) (Arakelov.Legs τ Qbar) :=
  of fun p q => .ofMatrix (.punit s : Unit ↪ _) fun i => of fun x y => a i (x () + τ.N i * p) (y () + τ.N i * q)

def slot {A : Type} [Ring A] (k : Λ) : Matrix κ κ A →+* Matrix (Unit × (Λ → κ)) (Unit × (Λ → κ)) A :=
  (reindexRingEquiv _ ((Equiv.punitProd _).trans (.funSplitAt k κ)).symm).toRingHom.comp ((blockDiagonalRingHom ..).comp (Pi.constRingHom ..))

theorem slot_apply {A : Type} [Ring A] (k : Λ) (a : Matrix κ κ A) (p q) : slot k a p q = if ∀ j ≠ k, p.2 j = q.2 j then a (p.2 k) (q.2 k) else 0 := if_congr (by simp [funext_iff]) rfl rfl

theorem jet_eq (w) (m : Λ × Qbar × ℝ) : 1 ⊗ₖ Line.jet (fun _ => w) m = slot m.1 (of fun p q : Fin w => rest m.2.1 ⌈m.2.2 * w⌉₊ p q) := by
  ext; simp [slot_apply, Eigen.jet_apply]; rfl

theorem mat_slot (ι : Link τ U b) (l : Λ ↪ Site) (k) (a : τ → ℕ → ℕ → Qbar) :
    Place.mat l (ι.place Λ Unit) (ι.place Λ Unit) (fun i => slot k (of fun p q => a i p.1 q.1)) = slot k (onLeg (l k) b a) := by
  ext p q; rw [Transfer.mat_exact (ι.place Λ Unit) ι.equiv (by simp), slot_apply]
  have val (i p j) : ((ι.equiv (L := Λ) (ν := Unit) i p).2 j).1 = finProdFinEquiv (p.1.2 j, p.2 j) := rfl
  have same (i p q j) : (ι.equiv (L := Λ) (ν := Unit) i p).2 j = (ι.equiv (ν := Unit) i q).2 j ↔ p.1.2 j = q.1.2 j ∧ p.2 j = q.2 j := by rw [Fin.ext_iff, val, val, Fin.val_inj]; simp
  split_ifs with h; swap
  · exact .trans (congrArg _ (by ext; simp [slot_apply, same]; grind)) (map_zero _)
  refine Arakelov.Legs.mk_congr fun i => .trans (congrArg (Rows.shift l) ?_) (Rows.shift_shift l (.punit k : Unit ↪ _) _)
  ext x y; rw [Rows.shift, Rows.Lens.hom_apply]
  refine (slot_apply ..).trans (@if_congr _ _ _ (_) (_) _ _ _ _ (.trans (forall_congr' fun j => ?_) funext_iff.symm) rfl rfl)
  obtain rfl | ne := eq_or_ne j k
  · exact iff_of_true (by simp) ((Function.Embedding.punit j).injective.extend_apply _ _ ())
  · simp [Rows.lens, ne, ne.symm, same, h, Function.Embedding.punit]

theorem ae_leg (β : ℕ+) : ∃ (s : Site) (y : Qbar × ℚ → ℕ → F), ∀ k : ℕ+, ∀ᵐ v, ∀ o : Over none v, ∃ X : (Matrix (Fin (β * k)) (Fin (β * k)) (vanishingPoleSequences o))ˣ, ∀ z, modulus z = k → ∀ (m : Qbar × ℚ) p q,
    Tendsto (fun n => ‖admissibleSiteAction.op (onLeg s _ (fun i => rest (gal z m.1) ⌈(m.2 * (β * k * τ.N i : ℕ) : ℝ)⌉₊) p q) -
      rep o X n (toOps (actOp z (y m n))) p q‖) atTop (𝓝 0) := by
  classical
  obtain ⟨⟨l⟩, m, onto⟩ := And.intro (inferInstance : Nonempty (Unit ⊕ Option Unit × Bool ↪ Site)) (exists_surjective_nat (Qbar × ℚ))
  obtain ⟨_, -, flip⟩ := Eigen.exists_flip Unit (U := ⟨atTop, id, tendsto_id, True⟩) (.trans .inl l) (.trans .inr l) (by simp)
  choose y move using fun n => exists_remainders (fun a : Fin (n + 1) => (m a).map id (↑)) (b := β) (by simp) (pow_pos (inv_pos.2 two_pos) n)
  refine ⟨l (.inl ()), fun a n => y n (.ofNat _ (onto a).choose), fun k => ?_⟩
  let ι : Link τ ⟨atTop, id, tendsto_id, True⟩ (β * k) := { map := (β * k * τ.N ·), tendsto := τ.tendsto_N.const_mul_atTop' (by simp), eq _ := rfl }
  obtain ⟨M, G, T, width, -, sq, plain, -, jets⟩ := flip ι
  have : M.Linear := ⟨_, .of_forall fun i => (width i).le⟩
  choose u cheap obj56 near using fun n => move n (t := k) (G ()) (by simp) (tendsto_const_nhds.congr fun i => by simp [width, (τ.N_pos i).ne']).limUnder_eq
  filter_upwards [ae_mem_calm_of_smallHeight_graph (by simp) cheap, ae_mem_calm_of_smallHeight_graph (by simp) obj56] with v a a' o
  let e : Fin (β * k) ≃ Unit × (Unit → Fin (β * k)) := ((Equiv.punitProd _).trans (.funUnique ..)).symm
  let W : Matrix _ _ (vanishingPoleSequences o) := of fun p q => ⟨fun _ => T (e p) (e q), fun _ => tight_of_le (depth_neutral o (plain ..).2), fun _ l =>
    squeeze_zero (fun _ => depth_nonneg ..) (fun _ => (depth_mono o _ l.le).trans (depth_neutral o (plain ..).2)) tendsto_const_nhds⟩
  have map (n) : W.map (term o n) = T.submatrix e e := rfl
  have one : W * W = 1 := Matrix.ext fun p q => Subtype.ext (funext fun n => congrFun₂ (show (W * W).map (term o n) = Matrix.map 1 (term o n) by simp [map, sq]) p q)
  refine ⟨⟨W, W, one, one⟩ * .map (scalar _).1 ⟨⟨_, a o⟩, ⟨_, a' o⟩, by ext; simp, by ext; simp⟩, fun z mod c p q => squeeze_zero' (by simp) ?_
    (by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by simp) (by norm_num)).const_mul (Fintype.card (ι.place Unit Unit).κ : ℝ))⟩
  filter_upwards [eventually_ge_atTop (onto c).choose] with n big
  have k := near n z mod (.ofNat _ (onto c).choose)
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), (onto c).choose_spec] at k
  have j := congr($(jets ((), gal z c.1, c.2)) * T)
  simp only [mul_assoc _ T T, sq, mul_one, jet_eq] at j; rw [Action.mat, mat_slot] at j
  refine le_trans (congrArg _ ?_).le ((norm_le_mrank _ (e p) (e q)).trans ((mrank_mul_le_left _ T).trans ((mrank_mul_le_right T _).trans
    ((mrank_diagonal _).trans_le ((Finset.sum_le_card_nsmul _ _ _ fun _ _ => k).trans (nsmul_eq_mul ..).le)))))
  rw [← scalar_apply, map_sub, mul_sub, sub_mul, Prod.map_fst, id, Prod.map_snd, ← j]
  refine congrArg₂ _ (by simp [slot_apply, ι]; rfl) ?_
  simp [-coe_units_inv, rep_eq, mul_apply, diagonal_apply, W, term, ← e.sum_comp, mul_assoc]

def IsGeneral : Prop := ∀ β : ℕ+, ∀ (s) {S : Set Site}, s ∈ S → ¬S.Countable → ∀ q : ℕ+, ∃ y : Qbar × ℚ → ℕ → F, (∀ m n, Lies S (y m n)) ∧ ∀ k ≤ q,
  ∃ X : (Matrix (Fin (β * k)) (Fin (β * k)) (vanishingPoleSequences o))ˣ, (∀ p q n, Lies S (term o n (X.1 p q))) ∧ ∀ z, modulus z = k → ∀ (m : Qbar × ℚ) p q,
    Tendsto (fun n => ‖admissibleSiteAction.op (onLeg s _ (fun i => rest (gal z m.1) ⌈(m.2 * (β * k * τ.N i : ℕ) : ℝ)⌉₊) p q) -
      rep o X n (toOps (actOp z (y m n))) p q‖) atTop (𝓝 0)

theorem adm_rest (c) {w n : τ → ℕ} (h : RankTwoForms.Planes.Short w) : Entries Adm fun i => of fun p q : Fin (w i) => rest c (n i) p q :=
  RankTwoForms.Planes.Entries.of_nat (fun i => rest c (n i)) fun p q l _ => by
    obtain ⟨C, h⟩ := h.mono (l.mono fun _ => le_of_lt)
    choose z le e using fun i => Transfer.coeff_rem c (n i) (min (p i) (C * τ.N i)) (q i)
    have short : Short τ.N fun i => min (p i) (C * τ.N i) := (Short.times C).mono (by simp)
    exact (admissible_iff_adm.1 (((Digits.intCast (((short.pow 2).mul ((short.pow 2).mul (short.pow 2))).mono le)).mul
      (.power c (short.mono fun i => Nat.sub_le _ (q i)))).admissible .refl)).congr (h.mono fun i h => by rw [← e, min_eq_left h, rest])

theorem lies_smul [MulAction Laurent.Sym α] {x : α} {T} (h : Lies T x) (g : Laurent.Sym) : Lies (g '' T) (g • x) := have ⟨S, l, c, k⟩ := h
  ⟨g '' S, Set.image_mono l, c.image _, fun p e => by simpa [mul_smul, inv_smul_eq_iff] using k (g⁻¹ * p * g) fun s m => by simp [e _ ⟨s, m, rfl⟩]⟩

theorem ae_general : ∀ᵐ v, ∀ o : Over none v, IsGeneral o := by
  choose s₀ y h using ae_leg
  filter_upwards [ae_all_iff.2 fun β => ae_all_iff.2 (h β)] with v h o β s S mem big q
  choose X lim using (h β · o)
  obtain ⟨T, c, on⟩ := exists_lies (y β, fun k p q n => term o n ((X k).1 p q))
  obtain ⟨g, e, sub⟩ : ∃ g : Laurent.Sym, g (s₀ β) = s ∧ g '' T ⊆ S := by
    classical
    have := (c.insert (s₀ β)).to_subtype; have : Infinite S := Set.Infinite.to_subtype (big ·.countable)
    obtain ⟨e⟩ : Nonempty (↥(insert (s₀ β) T) ↪ S) := (nonempty_embedding_nat _).map (·.trans (Infinite.natEmbedding _))
    obtain ⟨g, h⟩ := Site.exists_perm (u := Subtype.val) (v := fun t => e.setValue ⟨_, .inl rfl⟩ ⟨s, mem⟩ t) (by simp [Subtype.val_inj])
    exact ⟨g, by simpa using h ⟨_, .inl rfl⟩, Set.image_subset_iff.2 fun t m => Set.mem_preimage.2 (h ⟨t, .inr m⟩ ▸ Subtype.prop _)⟩
  rw [lies_prod] at on
  let φ : vanishingPoleSequences o →+* vanishingPoleSequences o := ((MulSemiringAction.toRingHom _ Ops g).compLeft ℕ).restrict _ _ fun x h => ⟨fun n ε p => by simpa using h.1 n ε p, by simpa using h.2⟩
  refine ⟨g • y β, fun m n => (lies_smul (on.1.of fun _ e => congrFun₂ e m n) g).mono sub, fun k _ => ⟨(X k).map φ.mapMatrix.1, fun p q n => (lies_smul (on.2.of fun _ e => congr($e k p q n)) g).mono sub, fun z mod m p q => (lim k z mod m p q).congr fun n => ?_⟩⟩
  rw [← rank_smul g, smul_sub]; erw [smul_admissibleSiteAction (Arakelov.Legs.ofMatrix_mem _ ((adm_rest _ (w := (β * k * τ.N ·)) ⟨β * k, by simp⟩).submatrix
    (fun _ x => finProdFinEquiv (p, x ())) fun _ x => finProdFinEquiv (q, x ()))), Arakelov.Legs.shift_ofMatrix, ← e]
  refine congrArg (‖_ - ·‖) ?_
  simp [-coe_units_inv, rep_eq, mul_apply, diagonal_apply, Finset.smul_sum]; rfl

end Arakelov.Arch
