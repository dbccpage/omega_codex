import Gln.GaussianModel.Arakelov.MatrixModules.Realisation
import Gln.GaussianModel.Arakelov.MatrixModules.MatrixRank
import Gln.GaussianModel.Arakelov.Transfer.PascalLines
import Gln.GaussianModel.Cohomology.Rank.Uniqueness
import Gln.GaussianModel.Varieties.Pascal.Main
import Gln.GaussianModel.Ramanujan.Field.ScalarExtension

noncomputable section
namespace Arakelov
open Filter GaussianVarieties GaussianVarieties.Setting GaussianVarieties.Ground GaussianCohomology GaussianFoundations.Laurent
open GaussianFoundations (Site)
open RankTwoForms.Planes (Adm)

class Plain [Ground] : Prop where
  base_eq : τ.base = τ.N

open Kronecker in
theorem LegsAndSites.rank_copies {V W U : Type} [Fintype V] [Fintype W] [Fintype U] [DecidableEq U] (f : Matrix V W Qbar) : (f ⊗ₖ (1 : Matrix U U Qbar)).rank = f.rank * Fintype.card U := by
  let e (V : Type) := (LinearEquiv.funCongrLeft Qbar Qbar (.prodComm U V)).trans (LinearEquiv.curry ..)
  have : (e V).toLinearMap ∘ₗ (f ⊗ₖ (1 : Matrix U U Qbar)).mulVecLin = f.mulVecLin.compLeft U ∘ₗ (e W).toLinearMap :=
    LinearMap.ext fun x => by ext; simp [e, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Matrix.rank, ← (e V).finrank_map_eq, ← LinearMap.range_comp, this, LinearEquiv.range_comp, LinearMap.range_compLeft, ← f.mulVecLin.range.range_subtype,
    ← LinearMap.range_compLeft, LinearMap.finrank_range_of_inj (f := .compLeft _ U) Subtype.val_injective.comp_left]
  simp [Module.finrank_pi_fintype, Matrix.rank, mul_comm]

namespace LegsAndSites
open RankTwoForms.Planes (Width)
open Maass (Chart)
open Matrix Function
open scoped Classical
variable [Ground] {Q Q' : Width τ} {𝔉 : RankTwoForms.Planes.Frame matrices Q} {𝔊 : RankTwoForms.Planes.Frame matrices Q'}

theorem entries {V W : τ → Type} {P} {f : ∀ i, Matrix (V i) (W i) Qbar} : Entries P f ↔ RankTwoForms.Planes.Entries P f := .rfl

theorem act_eq {a b} (p : RankTwoForms.Planes.Entries Adm a) (q : RankTwoForms.Planes.Entries Adm b) (e : ∀ᶠ i in τ.𝒰, 𝔉.chart.kernel a i = 𝔊.chart.kernel b i) : 𝔉.act a = 𝔊.act b := by
  let g (n) (i : τ) (x : Qbar) : GaussianFoundations.Motives.Fields.layer n := if 𝔉.chart.kernel a i = 𝔊.chart.kernel b i then invFun (algebraMap _ Qbar) x else 0
  have key {Q} (F : RankTwoForms.Planes.Frame matrices Q) {a} (p : RankTwoForms.Planes.Entries Adm a) :
      ∀ᶠ n in atTop, F.act a = (matrices.wide (algebraMap _ Qbar)).act fun i x y => g n i (F.chart.kernel a i x y) := by
    obtain ⟨K, _, _, j, c, m, k⟩ := p.exists_admissible
    filter_upwards [Adm.eventually_layer j] with n ⟨f, eq⟩
    subst eq
    have inv := leftInverse_invFun (algebraMap (GaussianFoundations.Motives.Fields.layer n) Qbar).injective
    have same : ∀ᶠ i in τ.𝒰, (c i).map f = (a i).map (g n i) := (k.and e).mono fun i h => by rw [h.1]; ext1; exact ((ite_eq_left h.2).trans (inv _)).symm
    rw [← F.chart.kernel_map a (g n) fun _ => ite_eq_right_iff.2 fun _ => inv 0, ← F.act_eq _ ((m.map f).congr same)]
    exact F.act_congr p ((k.and same).mono fun i h => by rw [← h.2]; exact h.1)
  obtain ⟨n, u, v⟩ := ((key 𝔉 p).and (key 𝔊 q)).exists
  rw [u, v]; congr 1; funext i x y; exact ite_congr rfl (fun e => by rw [e]) fun _ => rfl

variable [Plain] {Λ : Type} [Fintype Λ] [DecidableEq Λ] (l : Λ ↪ Site) {U : τ → Type}

def conf (i : τ) : (Site → Fin (τ.N i)) ≃ τ.BasisConfiguration i := .piCongrRight fun _ => finCongr (congrFun Plain.base_eq i).symm

def Gives (R : Chart fun i => Fin (Q i)) (a : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar) (x : Legs τ Qbar) : Prop :=
  ∃ z, Legs.mk z = x ∧ ∀ i p q, R.kernel (fun i => (a i)ᵀ) i (conf i q) (conf i p) = (z i).row p q

theorem Gives.eq {a b x} (h : Gives 𝔉.chart a x) (k : Gives 𝔊.chart b x) (p : Entries Adm a) (q : Entries Adm b) : rows 𝔉 a = rows 𝔊 b := by
  obtain ⟨⟨z, rfl, s⟩, w, e, t⟩ := And.intro h k
  exact congrArg toMap.symm (act_eq p.transpose q.transpose ((Legs.mk_eq.1 e).mono fun i e => funext₂ ((conf i).surjective.forall₂.2 fun _ _ => by rw [s, t, e])))

theorem Gives.move {R a x} (h : Gives (Q := Q) R a x) (g : Equiv.Perm Site) : Gives (R.move g) a (.shift g.toEmbedding x) := by
  obtain ⟨z, rfl, h⟩ := h
  refine ⟨_, (Legs.shift_mk ..).symm, fun i p q => ?_⟩
  rw [Rows.shift, Rows.Lens.hom_apply, ite_eq_left (funext (g.surjective.forall.2 fun s => g.injective.extend_apply ..)), ← h]
  have links (u v x y) : (R.move g).Links (i := i) u v x y ↔ R.Links u v (x ∘ g) (y ∘ g) := by
    simp only [Chart.Links, Chart.move, Finset.coe_image, ← g.image_compl]; simp only [Set.EqOn, Set.forall_mem_image]; simp
  unfold Chart.kernel; simp only [links]; rfl

def chart (c : ∀ i, Fin (Q i) × U i ↪ (Λ → Fin (τ.N i))) : Chart fun i => Fin (Q i) :=
  ⟨Finset.univ.map l, U, fun i u d => conf i (extend l (c i (u, d)) fun _ => ⟨0, τ.N_pos i⟩), fun {i _ _ _ _} h =>
    Prod.mk.inj ((c i).injective (funext fun j => by simpa [conf, l.injective.extend_apply] using @h (l j) (by simp)))⟩

theorem gives (c : ∀ i, Fin (Q i) × U i ↪ (Λ → Fin (τ.N i))) {a f} (eq : ∀ i u v d, (f : ∀ i : τ, Matrix _ _ Qbar) i (c i (u, d)) (c i (v, d)) = (a : ∀ i : τ, Matrix _ _ Qbar) i u v)
    (zero : ∀ i p q, f i p q ≠ 0 → ∃ u v d, c i (u, d) = p ∧ c i (v, d) = q) : Gives (chart l c) a (.ofMatrix l f) := ⟨_, (Legs.ofMatrix_apply ..).symm, fun i p q => by
  have links (u v) : (chart l c).Links v u (conf i q) (conf i p) ↔ extend l (q ∘ l) p = q ∧ ∃ d, c i (u, d) = p ∘ l ∧ c i (v, d) = q ∘ l := by
    refine and_congr ?_ (exists_congr fun d => by simp [chart, conf, Set.EqOn, l.injective.extend_apply, funext_iff, and_comm, eq_comm (a := c i _ _)])
    rw [funext_iff]; refine forall_congr' fun s => ?_
    by_cases m : ∃ j, l j = s
    · obtain ⟨j, rfl⟩ := m; simp [chart, l.injective.extend_apply]
    · simpa [chart, conf, extend_apply' _ _ _ m, not_exists.1 m] using eq_comm
  rw [Rows.shift, Rows.Lens.hom_apply]
  by_cases! h : ∃ u v, (chart l c).Links v u (conf i q) (conf i p)
  · obtain ⟨u, v, h⟩ := h
    obtain ⟨e, d, x, y⟩ := (links ..).1 h
    exact (h.kernel _).trans ((ite_eq_left e).trans ((congrArg₂ (f i) x y).symm.trans (eq ..))).symm
  exact (Chart.kernel_eq_zero (by simp [h])).trans (ite_eq_right_iff.2 fun e => by_contra fun n => let ⟨u, v, k⟩ := zero i _ _ n; h u v ((links ..).2 ⟨e, k⟩)).symm⟩

theorem exists_full [Nonempty Λ] : ∃ (Q : _) (𝔉 : RankTwoForms.Planes.Frame matrices Q) (e : ∀ i, Fin (Q i) ≃ (Λ → Fin (τ.N i))), 𝔉.sites = Set.range l ∧
    ∀ f : ∀ i : τ, Matrix _ _ Qbar, Gives 𝔉.chart (fun i => (f i).submatrix (e i) (e i)) (.ofMatrix l f) := by
  let Q : Width τ := ⟨(τ.N · ^ Fintype.card Λ), fun i => pow_pos (τ.N_pos i) _, ⟨_, .of_forall fun _ => le_rfl⟩, tendsto_atTop_mono (fun _ => Nat.le_self_pow Fintype.card_ne_zero _) τ.tendsto_N⟩
  have e (i) : Fin (Q i) ≃ (Λ → Fin (τ.N i)) := Fintype.equivOfCardEq (by simp [Q])
  let c (i) : Fin (Q i) × Unit ↪ _ := ((Equiv.prodPUnit _).trans (e i)).toEmbedding
  obtain ⟨𝔉, h⟩ := RankTwoForms.Planes.Frame.exists_of_chart matrices (chart l c) <| .trans (congrArg _ (funext₃ fun i x y => by
    rw [Chart.kernel_one, Chart.kernel_one]
    congr 1
    exact propext (and_congr_right' (iff_of_true ⟨(e i).symm ((conf i).symm x ∘ l), (), by simp [chart, c, Set.EqOn, conf, l.injective.extend_apply]⟩ ⟨(), (), by simp⟩)))) matrices.rat.act_unit
  exact ⟨Q, 𝔉, e, by simp [RankTwoForms.Planes.Frame.sites, h, chart], fun f => h ▸ gives l c (fun _ _ _ _ => rfl) fun i p q _ => ⟨(e i).symm p, (e i).symm q, (), by simp [c]⟩⟩

omit [Plain] in
theorem exists_both {P} [SumClosed P] {x y : Legs τ Qbar} (h : x ∈ Legs.sized P) (k : y ∈ Legs.sized P) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (_ : Nonempty Λ) (l : Λ ↪ Site), (∃ f, Entries P f ∧ Legs.ofMatrix l f = x) ∧ ∃ f, Entries P f ∧ Legs.ofMatrix l f = y := by
  obtain ⟨⟨S, -, h⟩, T, -, k⟩ := And.intro (Legs.exists_finset h) (Legs.exists_finset k)
  exact ⟨(insert (Classical.arbitrary _) (S ∪ T) : Finset Site), inferInstance, inferInstance, (Finset.insert_nonempty ..).to_subtype, .subtype _,
    Legs.exists_ofMatrix _ (Legs.sized_mono h fun s m => ⟨⟨s, by simp_all⟩, rfl⟩), Legs.exists_ofMatrix _ (Legs.sized_mono k fun s m => ⟨⟨s, by simp_all⟩, rfl⟩)⟩

theorem exists_gives {P} [SumClosed P] {x} (h : x ∈ Legs.sized P) : ∃ (Q : _) (𝔉 : RankTwoForms.Planes.Frame matrices Q) (a : _), Entries P a ∧ Gives 𝔉.chart a x := by
  obtain ⟨_, _, _, _, l, ⟨f, p, rfl⟩, -⟩ := exists_both h h
  obtain ⟨Q, 𝔉, e, -, g⟩ := exists_full l
  exact ⟨Q, 𝔉, _, p.submatrix (e ·) (e ·), g f⟩

theorem exists_action : ∃ ρ : Action Ops (Adm (τ := τ)), ∀ {Q} {𝔉 : RankTwoForms.Planes.Frame matrices Q} {a x}, x ∈ Legs.sized Adm → Entries Adm a → Gives 𝔉.chart a x → ρ.op x = rows 𝔉 a := by
  choose y h using fun x : Legs.ring (Adm (τ := τ)) => show ∃ y, ∀ {Q} {𝔉 : RankTwoForms.Planes.Frame matrices Q} {a}, Entries Adm a → Gives 𝔉.chart a x → y = rows 𝔉 a from
    let ⟨_, _, _, p, g⟩ := exists_gives x.2; ⟨_, fun q k => g.eq k p q⟩
  have key (u v) : y 1 = 1 ∧ y (u * v) = y u * y v ∧ y (u + v) = y u + y v := by
    obtain ⟨Λ, _, _, _, l, ⟨f, p, hf⟩, g, q, hg⟩ := exists_both u.2 v.2
    obtain ⟨Q, 𝔉, e, -, k⟩ := exists_full l
    have val {x f} (p : Entries Adm f) (eq : Legs.ofMatrix l f = Subtype.val x) := h x (p.submatrix (e ·) (e ·)) (eq ▸ k f)
    have sub {f} (p : Entries Adm f) := entries.1 (p.submatrix (e ·) (e ·)).transpose
    rw [val p hf, val q hg, val (x := 1) (.one RingClosed.one) (map_one _), val (x := u + v) (p.add q) ((map_add _ f g).trans congr($hf + $hg)),
      val (x := u * v) (p.mul q ⟨Fintype.card Λ, by simp⟩ RingClosed.mul) ((map_mul _ f g).trans congr($hf * $hg))]
    simp only [← toMap.injective.eq_iff, toMap_rows, toMap_mul, toMap_add, ← 𝔉.act_mul (sub q) (sub p), ← 𝔉.act_add (sub p) (sub q)]
    simp [𝔉.act_one, submatrix_add]
  exact ⟨RingHom.mk' ⟨⟨y, (key 0 0).1⟩, fun u v => (key u v).2.1⟩ fun u v => (key u v).2.2, fun m p g => (Action.op_eq _ m).trans (h ⟨_, m⟩ p g)⟩

def part {τ : Maass.Scale} {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] (P : Place Λ V) (Q : Place Λ W) (f : ∀ i, Matrix (V i) (W i) Qbar) (k : P.κ) (n : Q.κ) (i : τ) :
    Matrix (Λ → Fin (τ.N i)) (Λ → Fin (τ.N i)) Qbar := .of fun p q => ∑ v, ∑ w, if (P.block i v = k ∧ P.conf i v = p) ∧ Q.block i w = n ∧ Q.conf i w = q then f i v w else 0

omit [Ground] [Plain] in
theorem mat_part {τ : Maass.Scale} {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] (P : Place Λ V) (Q : Place Λ W) (f k n) : Place.mat l P Q f k n = .ofMatrix l (part P Q f k n) := by
  refine .trans (Legs.mk_congr fun i => ?_) (Legs.ofMatrix_apply ..).symm
  rw [Place.stage_apply, show Rows.ofMatrix (part P Q f k n i) = ∑ v, ∑ w, if P.block i v = k ∧ Q.block i w = n then Rows.single (P.conf i v) (Q.conf i w) * Rows.scalar (f i v w) else 0 by
    ext p q; simp only [Rows.sum_row, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    by_cases a : P.block i v = k <;> by_cases b : Q.block i w = n <;> by_cases c : P.conf i v = p <;> simp [a, b, c, eq_comm (a := p), Rows.mul_row, Rows.single, Finsupp.single_apply]]
  simp [apply_ite (Rows.shift l), Place.unit]

end LegsAndSites

variable [Ground] [Plain]

def admissibleSiteAction : Action Ops (Adm (τ := τ)) := LegsAndSites.exists_action.choose

variable {x : Legs τ Qbar} {S : Set Site}

theorem LegsAndSites.Gives.op {Q} {𝔉 : RankTwoForms.Planes.Frame matrices Q} {a} (g : Gives 𝔉.chart a x) (h : x ∈ Legs.sized Adm) (p : Entries Adm a) : admissibleSiteAction.op x = rows 𝔉 a :=
  exists_action.choose_spec h p g

theorem exists_frame_admissibleSiteAction_mat_eq_rows (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (l : Λ ↪ Site) : ∃ (Q : _) (𝔉 : RankTwoForms.Planes.Frame matrices Q)
    (e : ∀ i, Fin (Q i) ≃ (Λ → Fin (τ.N i))), 𝔉.sites = Set.range l ∧ ∀ f, Entries Adm f →
      admissibleSiteAction.mat l (.full τ Λ) (.full τ Λ) f () () = rows 𝔉 fun i => (f i).submatrix (e i) (e i) :=
  let ⟨Q, 𝔉, e, s, g⟩ := LegsAndSites.exists_full l
  ⟨Q, 𝔉, e, s, fun f p => (congrArg admissibleSiteAction.op (Legs.mat_full ..)).trans ((g f).op (Legs.ofMatrix_mem l p) (p.submatrix (e ·) (e ·)))⟩

theorem exists_frame_admissibleSiteAction_op_eq_rows (h : x ∈ Legs.sized Adm) : ∃ (Q : _) (𝔉 : RankTwoForms.Planes.Frame matrices Q) (a : _), Entries Adm a ∧ admissibleSiteAction.op x = rows 𝔉 a :=
  let ⟨Q, 𝔉, a, p, g⟩ := LegsAndSites.exists_gives h; ⟨Q, 𝔉, a, p, g.op h p⟩

theorem smul_admissibleSiteAction (h : x ∈ Legs.sized Adm) (g : Equiv.Perm Site) : g • admissibleSiteAction.op x = admissibleSiteAction.op (.shift g.toEmbedding x) := by
  obtain ⟨Q, 𝔉, a, p, k⟩ := LegsAndSites.exists_gives h
  rw [k.op h p, LegsAndSites.Gives.op (𝔉 := 𝔉.move g) (k.move g) (Legs.shift_mem h _) p]
  exact toMap.injective (GaussianFoundations.Lin.Map.graph_injective (by rw [graph_smul, toMap_rows, toMap_rows]; exact GaussianFoundations.Hom.map_graph (GaussianFoundations.perm g).toHom))

theorem lies_admissibleSiteAction (h : x ∈ Legs.sized Adm S) : GaussianFoundations.Laurent.Lies S (admissibleSiteAction.op x) := let ⟨T, l, k⟩ := Legs.exists_finset h
  ⟨T, l, T.countable_toSet, fun g e => by rw [smul_admissibleSiteAction (Legs.sized_mono h), Legs.shift_congr k (e := g.toEmbedding) (e' := .refl _) e, Legs.shift_refl]⟩

theorem copyAlong_admissibleSiteAction (h : x ∈ Legs.sized Adm) (e) : RamanujanBound.copyAlong e (admissibleSiteAction.op x) = admissibleSiteAction.op (.shift e x) := by
  obtain ⟨T, -, k⟩ := Legs.exists_finset h
  obtain ⟨g, eq⟩ := Equiv.Perm.exists_extending_pair (Subtype.val : T → _) _ Subtype.val_injective (e.injective.comp Subtype.val_injective)
  rw [RamanujanBound.copyAlong_eq (g := g) (lies_admissibleSiteAction k) fun s m => eq ⟨s, m⟩, smul_admissibleSiteAction h, Legs.shift_congr k fun s m => eq ⟨s, m⟩]

theorem admissibleSiteAction_const {a : τ → Qbar} (h : Adm a) : admissibleSiteAction.op (.const a) = number a := by
  obtain ⟨l, -⟩ := exists_fresh_legs Unit Set.countable_empty
  obtain ⟨Q, 𝔉, e, -, g⟩ := LegsAndSites.exists_full l
  specialize g fun i => a i • 1
  rw [Legs.ofMatrix_smul, ← Pi.one_def, map_one, mul_one] at g
  rw [number_eq 𝔉 h]
  exact LegsAndSites.Gives.op (by simpa [Matrix.submatrix_smul] using g) (Legs.const_mem h) (.const h fun _ u v => by by_cases e : u = v <;> simp [e])

theorem mor_admissibleSiteAction {D} (h : x ∈ Legs.sized (matrices.Size D)) : (toMap (admissibleSiteAction.op x)).Mor 0 fun _ => D := by
  obtain ⟨Q, 𝔉, a, p, g⟩ := LegsAndSites.exists_gives h
  rw [g.op (Legs.sized_imp h (·.adm)) (p.imp (·.adm)), toMap_rows]; exact 𝔉.mor_act p.transpose

theorem tendsto_admissibleSiteAction {Λ : Type} [Fintype Λ] {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] (l : Λ ↪ Site) (P : Place Λ V) (Q : Place Λ W)
    {f : ∀ i, Matrix (V i) (W i) Qbar} (h : Entries Adm f) : Tendsto (fun i => ((f i).rank / τ.N i ^ Fintype.card Λ : ℝ)) τ.𝒰 (nhds (mrank (admissibleSiteAction.mat l P Q f))) := by
  classical
  wlog n : Nonempty Λ generalizing Λ V W
  · rw [not_nonempty_iff] at n
    obtain ⟨k, -⟩ := exists_fresh_legs (Λ ⊕ Unit) Set.countable_empty
    convert this k (P.prod (.full τ Unit)) (Q.prod (.full τ Unit)) (h.kronecker (.one (P := Adm) RingClosed.one) RingClosed.mul) inferInstance using 2 with i
    · simp [LegsAndSites.rank_copies, (τ.N_pos i).ne']
    rw [Action.mat, Action.mat, Place.mat_kronecker, ← mrank_submatrix _ (Equiv.prodPUnit _) (Equiv.prodPUnit _)]
    congr 1; ext1; simp [Legs.mat_full, ← Pi.one_def]; congr!; exact DFunLike.ext _ _ isEmptyElim
  obtain ⟨M, 𝔉, e, -, g⟩ := LegsAndSites.exists_full l
  let S {V} (P : Place Λ V) : RankTwoForms.Planes.Space M V P.κ := ⟨fun i v => (P.block i v, (e i).symm (P.conf i v)), P.inj.mono fun i h u v => by simpa using h u v⟩
  have p := LegsAndSites.entries.1 h.transpose
  have val (k n) : toMap (admissibleSiteAction.mat l P Q f k n) = 𝔉.act ((S P).part (S Q) (fun i => (f i).transpose) n k) := by
    have eq : LegsAndSites.part P Q f k n = fun i => ((S P).part (S Q) (fun i => (f i).transpose) n k i).transpose.submatrix (e i).symm (e i).symm := by
      ext i p q; refine Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_)
      simp only [S, Prod.ext_iff, Equiv.apply_eq_iff_eq]; congr 1; clear * -; grind
    have q : Entries Adm (LegsAndSites.part P Q f k n) := eq ▸ (LegsAndSites.entries.2 (p.part (S P) (S Q) n k)).transpose.submatrix _ _
    rw [Action.mat, Matrix.map_apply, LegsAndSites.mat_part, (g _).op (Legs.ofMatrix_mem l q) (q.submatrix _ _), eq]; simp
  have : Pascal.matrixMap (admissibleSiteAction.mat l P Q f) = 𝔉.op (S P) (S Q) fun i => (f i).transpose := by ext x n; rw [RankTwoForms.Planes.Acts.op_apply]; simp only [← val]; rfl
  rw [Pascal.mrank_eq_ker, this]
  convert 𝔉.ratio_rank (S P) (S Q) p using 2 with i
  · simp [show M i = τ.N i ^ Fintype.card Λ by simpa using Fintype.card_congr (e i)]
  · simpa [sub_eq_iff_eq_add'] using (𝔉.op (S P) (S Q) fun i => (f i).transpose).rk_ker_add_range.symm

theorem admissibleSiteAction_le {Λ : Type} [Fintype Λ] {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] (l : Λ ↪ Site) (P : Place Λ V) (Q : Place Λ W)
    {f : ∀ i, Matrix (V i) (W i) Qbar} {r : ℝ} (h : Entries Adm f) (k : ∀ᶠ i in τ.𝒰, (f i).rank ≤ r * τ.N i ^ Fintype.card Λ) : mrank (admissibleSiteAction.mat l P Q f) ≤ r :=
  le_of_tendsto (tendsto_admissibleSiteAction l P Q h) (k.mono fun i => (div_le_iff₀ (by have := τ.N_pos i; positivity)).2)

namespace LegsAndSites
open Matrix Kronecker
variable {N J α β Λ Λ' : Type} [Ring N] [Fintype α] [Fintype β] [Fintype Λ] [Fintype Λ'] {V U U' : τ → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] [∀ i, Fintype (U' i)] [∀ i, DecidableEq (U' i)]

def mixed (ρ : Action N (Adm (τ := τ))) (l : Λ ↪ Site) (P : Place Λ V) (f : J → ∀ i, Matrix (V i) (V i) Qbar) (A : Matrix α β (J ⊕ N)) :=
  Matrix.comp _ _ _ _ _ (A.map (Sum.elim (ρ.mat l P P <| f ·) (· • ρ.mat l P P fun _ => 1)))

theorem padded {f : ∀ i, Matrix (V i) (V i) Qbar} (h : Entries Adm f) : Entries Adm fun i => f i ⊗ₖ (1 : Matrix (U i) (U i) Qbar) :=
  h.kronecker (.one (P := Adm) RingClosed.one) RingClosed.mul

variable [Norm N] [Neumann N] {f : J → ∀ i, Matrix (V i) (V i) Qbar}

theorem mixed_le (ρ : Action N (Adm (τ := τ))) (l : Λ ↪ Site) (P : Place Λ V) (h : ∀ j, Entries Adm (f j)) (σ : ∀ i, V i ≃ V i) {g} (e : ∀ j i, (f j i).submatrix (σ i) (σ i) = g j i)
    {A : Matrix α β (J ⊕ N)} (c : ∀ p q y, A p q = .inr y → ∀ x ∈ Legs.sized Adm (.range l), Commute (ρ.op x) y) : mrank (mixed ρ l P g A) ≤ mrank (mixed ρ l P f A) := by
  classical
  have one : Entries Adm fun i => (1 : Matrix (V i) (V i) Qbar) := .one RingClosed.one
  let u := ρ.mat l P P fun i => submatrix 1 (σ i) id
  let v := ρ.mat l P P fun i => submatrix 1 id (σ i)
  have key {f} (h : Entries Adm f) : u * ρ.mat l P P f * v = ρ.mat l P P fun i => (f i).submatrix (σ i) (σ i) := by
    rw [show u * _ = ρ.mat l P P fun i => (f i).submatrix (σ i) id from (ρ.mat_mul _ _ _ (one.submatrix _ _) h).trans (congrArg _ (by ext; simp [mul_apply, one_apply]))]
    exact (ρ.mat_mul _ _ _ (h.submatrix _ _) (one.submatrix _ _)).trans (congrArg _ (by ext; simp [mul_apply, one_apply]))
  refine le_of_eq_of_le (congrArg _ ?_) ((mrank_mul_le_left _ ((1 : Matrix β β N) ⊗ₖ v)).trans (mrank_mul_le_right ((1 : Matrix α α N) ⊗ₖ u) _))
  ext ⟨p, k⟩ ⟨q, n⟩
  trans (u * (A p q).elim (ρ.mat l P P <| f ·) (· • ρ.mat l P P fun _ => 1) * v) k n
  swap; simp [mixed, mul_apply, Fintype.sum_prod_type, one_apply]
  rcases eq : A p q with j | y <;> simp only [mixed, Matrix.comp_apply, map_apply, eq, Sum.elim_inl, Sum.elim_inr]
  · simp only [key (h j), e]
  rw [show ∀ m : Matrix P.κ P.κ N, u * y • m = y • (u * m) from fun m => Matrix.ext fun _ _ => (Finset.sum_congr rfl fun _ _ =>
    (c p q y eq _ (Place.mat_mem _ _ (one.submatrix _ _) ..)).left_comm _).trans (Finset.mul_sum ..).symm, Matrix.smul_mul, key one]; simp

set_option maxHeartbeats 800000 in
theorem exists_place {Q} (𝔉 : RankTwoForms.Planes.Frame matrices Q) (e : ∀ i, U i × V i ≃ Fin (Q i)) :
    ∃ (W : τ → Type) (_ : ∀ i, Fintype (W i)) (_ : ∀ i, DecidableEq (W i)) (P : Place 𝔉.chart.sites fun i => V i × W i) (_ : Unique P.κ),
      ∀ f, Entries Adm f → ∀ k n, admissibleSiteAction.mat (.subtype _) P P (fun i => f i ⊗ₖ 1) k n = rows 𝔉 fun i => (1 ⊗ₖ f i).reindex (e i) (e i) := by
  classical
  let c (i) : Fin (Q i) × 𝔉.chart.Copy i ↪ (𝔉.chart.sites → Fin (τ.N i)) := ⟨fun p s => (conf i).symm (𝔉.chart.emb i p.1 p.2) s,
    fun _ _ h => Prod.ext_iff.2 (𝔉.chart.inj fun s m => Fin.ext congr(($h ⟨s, m⟩).1))⟩
  have := fun i => Fintype.ofInjective _ ((c i).injective.comp (Prod.mk_right_injective ⟨0, Q.pos i⟩))
  let m (i) : V i × U i × 𝔉.chart.Copy i ≃ _ := (Equiv.prodAssoc ..).symm.trans (((Equiv.prodComm ..).trans (e i)).prodCongr (.refl _))
  let P := (Place.full τ _).comap _ fun i => (c i).injective.comp (m i).injective
  refine ⟨_, inferInstance, inferInstance, P, inferInstanceAs (Unique Unit), fun f h k n => Gives.op ?_ (Place.mat_mem _ _ (padded h) ..)
    (((Entries.one (P := Adm) RingClosed.one).kronecker h RingClosed.mul).submatrix _ _)⟩
  rw [mat_part]
  refine (gives (.subtype _) c (a := fun i => (1 ⊗ₖ f i).reindex (e i) (e i)) (fun i u v d => ?_) fun i p q z => ?_).imp fun z => .imp_right fun eq i p q => .trans ?_ (eq i p q)
  · simp only [part, of_apply, P, Function.comp_apply, id, (c i).apply_eq_iff_eq, ← Equiv.eq_symm_apply, true_and, ite_and]; simp [m, one_apply]
  · obtain ⟨v, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
    obtain ⟨w, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
    obtain ⟨⟨⟨-, rfl⟩, -, rfl⟩, nz⟩ := ite_ne_right_iff.1 z
    exact ⟨_, (m i w).1, _, rfl, congrArg (fun t : U i × 𝔉.chart.Copy i => c i ((m i w).1, t.2)) (ite_ne_right_iff.1 (right_ne_zero_of_mul nz)).1⟩
  have same (x u d) : Set.EqOn x ((chart (.subtype _) c).emb i u d) (chart (.subtype _) c).sites ↔ Set.EqOn x (𝔉.chart.emb i u d) 𝔉.chart.sites := by
    have (s) (m : s ∈ 𝔉.chart.sites) : (chart (.subtype _) c).emb i u d s = 𝔉.chart.emb i u d s :=
      Fin.ext (congrArg Fin.val (Subtype.val_injective.extend_apply (c i (u, d)) _ ⟨s, m⟩) :)
    rw [show (chart (.subtype _) c).sites = 𝔉.chart.sites from Finset.attach_map_val]; exact forall₂_congr fun s m => by rw [this s m]
  have links (u v x y) : (chart (.subtype _) c).Links (i := i) u v x y ↔ 𝔉.chart.Links u v x y :=
    and_congr (by rw [show (chart (.subtype _) c).sites = 𝔉.chart.sites from Finset.attach_map_val]) (exists_congr fun _ => (same ..).and (same ..))
  unfold Maass.Chart.kernel; simp only [links]

omit [Plain] in
theorem exists_of_neutral {y} (h : GaussianFoundations.Neutral.HasMap (toMap y)) : ∃ t : R, toOps (const t : F) = y := by
  obtain ⟨Γ, e⟩ := (GaussianFoundations.Integers.constants L).exists_incl h
  obtain ⟨y, rfl⟩ := (Op.exists_graph (Γ := Γ)).2 ⟨(GaussianFoundations.Integers.constants L).incl.eq_iff.1 (by rw [GaussianFoundations.Hom.map_map, e]; simp),
    (GaussianFoundations.Integers.constants L).incl.eq_iff.1 (by rw [GaussianFoundations.Hom.map_comap, e]; simp)⟩
  exact ⟨Mirror.of y, toMap.injective (GaussianFoundations.Lin.Map.graph_injective (by rw [graph_toOps, graphIn_const]; exact e))⟩

theorem exists_const (h : x ∈ Legs.sized (matrices.Size 0)) : ∃ t : R, toOps (const t : F) = admissibleSiteAction.op x := exists_of_neutral (GaussianFoundations.Lin.Map.mor_zero_iff.1 (mor_admissibleSiteAction h))

theorem map_copy {A B : Type} [OpField A] [OpField B] (φ : A →ₒ B) (e x) : φ (RamanujanBound.copyAlong e x) = RamanujanBound.copyAlong e (φ x) := by
  obtain ⟨S, c, l⟩ := exists_lies x
  obtain ⟨g, h⟩ := GaussianFoundations.Site.exists_extend c e.injective.injOn
  rw [RamanujanBound.copyAlong_eq l h, RamanujanBound.copyAlong_eq (φ.lies_iff.2 l) h, ]; exact φ.map_smul' g x

set_option maxHeartbeats 800000 in
theorem mrank_mixed {O : Subring Ops} (φ : O →+* N) (ρ : Action O (Adm (τ := τ))) (val : ∀ x, (ρ.op x).1 = admissibleSiteAction.op x) (mem : ∀ t : R, toOps (const t : F) ∈ O)
    (l : Λ ↪ Site) (P : Place Λ fun i => V i × U i) {t} (lim : Tendsto (fun i => (Fintype.card (V i × U i) / τ.N i ^ Fintype.card Λ : ℝ)) τ.𝒰 (nhds t))
    {Q} (𝔉 : RankTwoForms.Planes.Frame matrices Q) (e : ∀ i, U' i × V i ≃ Fin (Q i)) (h : ∀ j, Entries Adm (f j)) (A : Matrix α β (J ⊕ O))
    (apart : ∀ j, l j ∉ 𝔉.sites) (off : ∀ p q y, A p q = .inr y → Lies (.range l ∪ 𝔉.sites)ᶜ y.1) :
    ∃ g : J → O, (∀ j, (g j).1 = rows 𝔉 fun i => (1 ⊗ₖ f j i).reindex (e i) (e i)) ∧
      mrank ((mixed ρ l P (f · · ⊗ₖ 1) A).map φ) = t * mrank ((A.map (Sum.elim g id)).map φ) := by
  obtain ⟨W, _, _, P', _, eq⟩ := exists_place 𝔉 e
  have one {V : τ → Type} [∀ i, DecidableEq (V i)] : Entries Adm fun i => (1 : Matrix (V i) (V i) Qbar) := .one RingClosed.one
  let g (j) := ρ.mat (.subtype _) P' P' (f j · ⊗ₖ 1) default default
  let k : Λ ⊕ 𝔉.chart.sites ↪ Site := ⟨Sum.elim l (↑), l.injective.sumElim Subtype.val_injective fun j s e => apart j (e ▸ s.2)⟩
  have unit (a b) : ρ.mat (.subtype _) P' P' (fun _ => 1) a b = 1 := Subtype.ext ((val _).trans (toMap.injective (by simpa [𝔉.act_one] using! congrArg toMap (eq _ one a b))))
  have kron {a b} (p : Entries Adm a) (q : Entries Adm b) (u v) :
      (ρ.map φ).mat k (P.prod P') (P.prod P') (fun i => a i ⊗ₖ b i) u v = φ (ρ.mat l P P a u.1 v.1 * ρ.mat (.subtype _) P' P' b u.2 v.2) := by
    rw [Action.mat, Place.mat_kronecker, map_apply, Action.op_map]; exact congrArg φ (ρ.op_mul (Place.mat_mem _ _ p ..) (Place.mat_mem _ _ q ..))
  have ones := kron one one
  simp only [one_kronecker_one, unit, mul_one] at ones
  have comm {S x} {y : O} (m : x ∈ Legs.sized Adm S) (o : Lies Sᶜ y.1) : Commute (φ (ρ.op x)) (φ y) :=
    Commute.map (Subtype.ext (Apart.commute ⟨S, (val x).symm ▸ lies_admissibleSiteAction m, o⟩ : Commute (ρ.op x).1 y.1).eq : ρ.op x * y = y * ρ.op x) φ
  have c (p q y) (e : A.map (Sum.map id φ) p q = .inr y) (x) (m : x ∈ Legs.sized Adm (.range k)) : Commute ((ρ.map φ).op x) y := by
    rcases r : A p q with j | z <;> simp [r] at e
    rw [Action.op_map, ← e]; exact comm (Legs.sized_mono m (by simp [k, RankTwoForms.Planes.Frame.sites])) (off p q z r)
  let σ (i) : (V i × U i) × V i × W i ≃ _ := Function.Involutive.toPerm (fun p => ((p.2.1, p.1.2), p.1.1, p.2.2)) fun _ => rfl
  have swap := (mixed_le (ρ.map φ) k (P.prod P') (fun j => one.kronecker (padded (h j)) RingClosed.mul) σ (g := (f · · ⊗ₖ 1 ⊗ₖ 1))
    (fun _ _ => by ext; simp [σ, one_apply, Prod.ext_iff]; grind) c).antisymm
      (mixed_le _ k _ (fun j => padded (padded (h j))) σ (fun _ _ => by ext; simp [σ, one_apply, Prod.ext_iff]; grind) c)
  obtain ⟨S, le, count, lies⟩ : Lies (Set.range l)ᶜ fun p q => ((A p q).elim g id).1 := lies_pi.2 fun p => lies_pi.2 fun q => by
    rcases r : A p q with j | y
    · exact (val _).symm ▸ lies_admissibleSiteAction (Place.mat_mem _ _ (padded (h j)) _ _ fun s ⟨j, e⟩ => apart j (e ▸ s.2))
    · exact (off p q y r).mono (by simp)
  obtain ⟨w⟩ : Nonempty (Site ≃ ↥Sᶜ) := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite S (count.le_aleph0.trans_lt Cardinal.aleph0_lt_mk)).symm
  let w' := w.toEmbedding.trans (.subtype _)
  obtain ⟨l₀, rfl⟩ : ∃ l₀ : Λ ↪ Site, l₀.trans w' = l := ⟨(l.codRestrict Sᶜ fun j m => le m ⟨j, rfl⟩).trans w.symm.toEmbedding, by ext1; simp [w']⟩
  choose E hE using fun a b => exists_const (Place.mat_mem (l := l₀) P P (.one (P := matrices.Size 0) (Maass.AllFields.SizeOn.const 1)) a b)
  let ψ : R →+* O := .codRestrict ((toOps : F →+* Ops).comp ((const : R →+* F).comp (RamanujanBound.copyAlong w'))) O fun _ => mem _
  have hψ (a b) : ψ (E a b) = ρ.mat (l₀.trans w') P P (fun _ => 1) a b := Subtype.ext <| ((congrArg toOps (map_copy const.toOpHom w' _)).trans (map_copy toOps.toOpHom w' _)).trans <|
    ((congrArg _ (hE a b)).trans (copyAlong_admissibleSiteAction (Place.mat_mem _ _ one ..) _)).trans ((congrArg _ (congrFun₂ (Place.mat_shift ..) a b)).trans (val _).symm)
  have rank : mrank (Matrix.of E) = t := tendsto_nhds_unique (by
    rw [← mrank_map _ ((toOps : F →+* Ops).comp (const : R →+* F)), show (Matrix.of E).map ((toOps : F →+* Ops).comp (const : R →+* F)) = admissibleSiteAction.mat l₀ P P fun _ => 1 from Matrix.ext hE]
    simpa only [rank_one] using tendsto_admissibleSiteAction l₀ P P one) lim
  have central (x p q) : Commute (ψ x) ((A p q).elim g id) := Subtype.ext (Apart.commute ⟨S, lies_pi.1 (lies_pi.1 ⟨S, le_rfl, count, lies⟩ p) q,
    toOps.lies_iff.2 (const.lies_iff.2 ((RamanujanBound.lies_copyAlong w' x).mono (Set.range_subset_iff.2 fun s => (w s).2)))⟩).symm.eq
  refine ⟨g, fun j => (val _).trans (eq _ (h j) ..), .trans ?_ (swap.trans ?_)⟩
  · symm; rw [← mrank_submatrix _ ((Equiv.refl α).prodCongr (Equiv.prodUnique P.κ P'.κ).symm) ((Equiv.refl β).prodCongr (Equiv.prodUnique P.κ P'.κ).symm)]
    congr 1; ext ⟨p, a⟩ ⟨q, b⟩; rcases r : A p q with j | y <;> simp [mixed, r, ones, kron (padded (h _)) one, unit]
  rw [← rank, ← mrank_kronecker (φ.comp ψ) _ (D := (A.map (Sum.elim g id)).map φ) fun x p q => (central x p q).map φ,
    ← mrank_submatrix _ ((Equiv.prodComm ..).trans ((Equiv.refl α).prodCongr (Equiv.prodUnique P.κ P'.κ).symm)) ((Equiv.prodComm ..).trans ((Equiv.refl β).prodCongr (Equiv.prodUnique P.κ P'.κ).symm))]
  congr 1; ext ⟨a, p⟩ ⟨b, q⟩; rcases r : A p q with j | y <;> simp [mixed, r, ones, kron one (padded (h _)), hψ, g]
  exact (comm (Place.mat_mem _ _ one _ _ fun j => .inl ⟨j, rfl⟩) (off p q y r)).symm

theorem exists_legs [DecidableEq Λ] {w : τ → ℕ} (pos : ∀ i, 0 < w i) (s : RankTwoForms.Planes.Short w) (c : S.Countable) :
    ∃ (Q : _) (𝔉 : RankTwoForms.Planes.Frame matrices Q) (_ : ∀ i, Fin (τ.N i) × (Λ → Fin (w i)) ≃ Fin (Q i)), Disjoint S 𝔉.sites :=
  have ⟨𝔉, d⟩ := RankTwoForms.Planes.Frame.exists_fresh ⟨fun i => τ.N i * w i ^ Fintype.card Λ, fun i => mul_pos (τ.N_pos i) (pow_pos (pos i) _), .mul .N (.pow (s.elim fun C h => ((Maass.Scale.Poly.const C).mul .N).mono h) _),
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right _ (pow_pos (pos i) _)) τ.tendsto_N⟩ matrices c
  ⟨_, 𝔉, fun _ => Fintype.equivOfCardEq (by simp), d⟩

theorem exists_sites (A : Matrix α β (J ⊕ Ops)) : ∃ S : Set Site, S.Countable ∧ ∀ p q y, A p q = .inr y → Lies S y :=
  (exists_lies fun p q => (A p q).elim (fun _ => (0 : Ops)) id).imp fun _ => .imp_right fun l p q y e => by simpa [e] using lies_pi.1 (lies_pi.1 l p) q

theorem short {b : ℝ} : RankTwoForms.Planes.Short fun i : τ => ⌈b * τ.N i⌉₊ := ⟨⌈b⌉₊, .of_forall fun _ => Nat.ceil_le.2 (by push_cast; gcongr; exact Nat.le_ceil b)⟩

theorem lineRank_copy [DecidableEq Λ] (A : Matrix α β (Λ × Qbar × ℝ ⊕ F)) {b : ℝ} (pos : 0 < b) (e) : germs.lineRank b (A.map (.map id (RamanujanBound.copyAlong e))) = germs.lineRank b A := by
  obtain ⟨S, c, l⟩ := exists_sites (A.map (.map id toOps))
  replace l {p q y} (e : A p q = .inr y) : Lies S y := toOps.lies_iff.1 (l p q _ (by simp [e]))
  obtain ⟨g, h⟩ := GaussianFoundations.Site.exists_extend c e.injective.injOn
  obtain ⟨Q, 𝔉, k, d⟩ := exists_legs (Λ := Λ) (w := fun i => ⌈b * τ.N i⌉₊) (fun i => by have := τ.N_pos i; positivity) short c
  have r (_ : Λ) := (RankTwoForms.Planes.Width.N τ).ratio_ceil pos.le
  rw [← mrank_legs A pos ⟨𝔉, k⟩ r fun p q y e => (l e).mono d.subset_compl_right, ← mrank_map _ (MulSemiringAction.toRingHom Sym Ops g), ← mrank_legs _ pos ⟨𝔉.move g, k⟩ r fun p q y e => ?_]
  · congr 1; ext1 p q; rcases e : A p q with j | y <;> simp [e]
    · exact toMap.injective (GaussianFoundations.Lin.Map.graph_injective (by rw [graph_smul]; exact (GaussianFoundations.Hom.map_graph (GaussianFoundations.perm g).toHom).symm))
    · rw [RamanujanBound.copyAlong_eq (l e) h]; exact toOps.map_smul' g y
  rcases r : A p q with j | z <;> simp [r] at e
  rw [← e, RamanujanBound.copyAlong_eq (l r) h]
  exact ((l r).image g).mono (by simpa [RankTwoForms.Planes.Frame.sites, RankTwoForms.Planes.Frame.move] using d.subset_compl_right)

theorem exists_lines [DecidableEq Λ] {O : Subring Ops} (φ : O →+* N) (ρ : Action O (Adm (τ := τ))) (val : ∀ x, (ρ.op x).1 = admissibleSiteAction.op x) (mem : ∀ t : R, toOps (const t : F) ∈ O)
    {w : τ → ℕ} (pos : ∀ i, 0 < w i) (s : RankTwoForms.Planes.Short w) (l : Λ ↪ Site) (P : Place Λ fun i => (Λ → Fin (w i)) × U i) {t}
    (lim : Tendsto (fun i => (Fintype.card ((Λ → Fin (w i)) × U i) / τ.N i ^ Fintype.card Λ : ℝ)) τ.𝒰 (nhds t)) (A : Matrix α β (Λ × Qbar × ℝ ⊕ O))
    (off : ∀ p q y, A p q = .inr y → Lies (Set.range l)ᶜ y.1) (c : S.Countable) :
    ∃ (K : Ground.Legs fun i (_ : Λ) => w i) (g : _ → O), Disjoint S K.frame.sites ∧ (∀ j, (g j).1 = K.jet j) ∧
      mrank ((mixed ρ l P (fun m _ => Line.jet _ m ⊗ₖ 1) A).map φ) = t * mrank ((A.map (Sum.elim g id)).map φ) := by
  obtain ⟨T, count, on⟩ := exists_sites (A.map (.map id O.subtype))
  obtain ⟨Q, 𝔉, k, d⟩ := exists_legs (Λ := Λ) pos s (c.union (count.union (Set.countable_range l)))
  simp only [Set.disjoint_union_left] at d
  obtain ⟨g, h⟩ := mrank_mixed φ ρ val mem l P lim 𝔉 k (f := fun m i => Line.jet (fun _ => w i) m) (Transfer.adm_jet s) A (fun j => d.2.2.notMem_of_mem_left ⟨j, rfl⟩)
    fun p q y e => Set.compl_union .. ▸ (off p q y e).inter ((on p q _ (by simp [e])).mono d.2.1.subset_compl_right)
  exact ⟨⟨𝔉, k⟩, g, d.1, h⟩

end LegsAndSites

def siteRealisation (e e' : Site ↪ Site) (h : ∀ s t, e s ≠ e' t) : Realisation τ germs Ops where
  legs := admissibleSiteAction.shift e
  coef := (RamanujanBound.copyAlong e').comp (toOps : F →+* Ops)
  commute m x := by
    by_cases k : m ∈ Legs.sized Adm; swap; simp [Action.op, k]
    rw [Action.op_shift _ k]
    exact (Apart.commute ⟨_, RamanujanBound.lies_copyAlong e' (toOps x), lies_admissibleSiteAction (Legs.shift_mem k e fun s _ ⟨t, k⟩ => h s t k.symm)⟩).symm
  scalars c := by
    obtain ⟨𝔉, -⟩ := RankTwoForms.Planes.Frame.exists_fresh (.N τ) matrices Set.countable_empty
    rw [Action.op_shift _ (Legs.const_mem (.const c)), Legs.shift_const, admissibleSiteAction_const (.const c), number_eq 𝔉 (.const c)]
    exact .trans (toMap.injective (by simp [toMap_algebraMap 𝔉])) (RamanujanBound.copyAlong_algebraMap c).symm
  rank_le l P Q _ _ p k := by rw [Action.mat_shift _ _ _ p]; exact admissibleSiteAction_le _ P Q p k
  lines {Λ _ _ _ _ _ _} A l b P pos := by
    let up : Ops →+* (⊤ : Subring Ops) := Subring.topEquiv.symm.toRingHom
    obtain ⟨S, c, on⟩ := LegsAndSites.exists_sites (A.map (.map id (toOps <| RamanujanBound.copyAlong e' ·)))
    have r := (RankTwoForms.Planes.Width.N τ).ratio_ceil pos.le
    obtain ⟨K, g, d, jet, eq⟩ := LegsAndSites.exists_lines (U := fun _ => Unit) (Subring.subtype ⊤) (admissibleSiteAction.map up) (fun _ => by rw [Action.op_map]; rfl) (fun _ => trivial)
      (fun i => by have := τ.N_pos i; positivity) LegsAndSites.short (l.trans e) (P.comap (fun _ => Prod.fst) fun _ => Prod.fst_injective) (t := b ^ Fintype.card Λ) (by simpa [div_pow] using r.pow _)
      (A.map (.map id fun y => up (RamanujanBound.copyAlong e' (toOps y)))) (fun p q y k => by
        rcases r : A p q with j | z <;> simp [r] at k
        exact k ▸ (RamanujanBound.lies_copyAlong e' _).mono (Set.range_subset_iff.2 fun t ⟨_, k⟩ => h _ t k)) c
    rw [← LegsAndSites.lineRank_copy A pos e', ← mrank_legs _ pos K (fun _ => r) fun p q y k => (toOps.lies_iff.1 (on p q _ (by cases r : A p q <;> simp_all))).mono d.subset_compl_right]
    have same (f : ∀ i : τ, Matrix _ _ Qbar) : (P.comap (fun _ => Prod.fst (β := Unit)) fun _ => Prod.fst_injective).mat (l.trans e) (P.comap _ fun _ => Prod.fst_injective)
        (fun i => Matrix.kroneckerMap (· * ·) (f i) (1 : Matrix Unit Unit Qbar)) = P.mat (l.trans e) P f := by ext; exact Legs.mk_congr (by simp [Place.stage_apply, Fintype.sum_prod_type])
    convert eq using 2
    · ext ⟨p, a⟩ ⟨q, c⟩ : 1
      cases r : A p q <;> simp [LegsAndSites.mixed, r, Action.mat_shift _ _ _ (Transfer.adm_jet LegsAndSites.short _), Action.mat_shift _ _ _ (Entries.one (P := Adm) RingClosed.one)] <;> simp [Action.mat, ← same, up] <;> rfl
    · congr 1; ext1 p q; cases r : A p q <;> simp [r]; exacts [(jet _).symm, LegsAndSites.map_copy toOps.toOpHom ..]

end Arakelov
