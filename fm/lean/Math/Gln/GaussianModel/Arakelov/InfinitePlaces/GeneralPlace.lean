import Gln.GaussianModel.Arakelov.InfinitePlaces.GenericRanks
import Gln.GaussianModel.Arakelov.InfinitePlaces.ComplexMatrices

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open GaussianCohomology Matrix GaussianFoundations GaussianFoundations.Laurent Filter Topology GaussianVarieties Setting Ground
open QuaternionForms (VField VComplete rks)
open Arakelov.Places (Over spot)
open Arakelov.Transfer (Link Ruler)
open Arakelov.Eigen (ops)
open Arakelov.Legs (sized)
open RankTwoForms.Planes (Adm)
open Fintype (card)
open scoped Kronecker

@[irreducible] def halves : Site ⊕ Site ≃ Site := (Cardinal.eq.1 (by simp)).some
def evens : Site ↪ Site := .trans .inl halves.toEmbedding
def odds : Site ↪ Site := .trans .inr halves.toEmbedding
theorem evens_ne (s t) : evens s ≠ odds t := by simp [evens, odds]
theorem uncountable (e : Site ↪ Site) : ¬(Set.range e).Countable := fun c => Set.not_countable_univ (by simpa using c.preimage e.injective)

variable [Ground] [Plain] {v : L.Place} {o : Over none v} {α β κ μ Λ E : Type} [Fintype α] [Fintype β] [Fintype κ] [Fintype μ] [Fintype Λ] [DecidableEq Λ] [VField E] {U : Ruler} {b : ℕ}

theorem exists_extension {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) (φ : K →+* ℂ) : ∃ σ : Qbar →+* ℂ, ∀ y, σ (e y) = φ y :=
  let := e.toAlgebra; have := Algebra.IsAlgebraic.tower_top (K := ℚ) K (A := Qbar); ⟨_, NumberField.ComplexEmbedding.lift_algebraMap_apply Qbar φ⟩

theorem House.size {c x} (h : House c x) : matrices.SizeAt (spot none) (c • spot none) x := by
  obtain ⟨K, _, _, e, D, k⟩ := h.1
  obtain ⟨y, eq⟩ := (k.mono fun _ => .imp fun _ => And.left).choice
  have inf (c : ℝ) : c • spot none = (matrices.wide e).divisor (.single none (c * Module.finrank ℚ K)) := by simp [-Finsupp.single_mul, spot, matrices.infty_eq e, mul_smul]
  refine inf c ▸ SumClosed.congr (P := matrices.SizeOn _ _) (.of_abs e (h.1.congr (eq.mono fun _ => .symm)) _ ?_) eq
  rintro (_ | p) ⟨z, m, n⟩ d l; swap
  · exact (m (by rw [← one_smul ℝ (spot none), inf, Maass.AllFields.divisor_apply n]; simp)).elim
  have pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  filter_upwards [h.2 _ (sub_pos.2 ((lt_div_iff₀ pos).2 (by simpa using l : c * _ < d))), eq] with i h eq
  refine (pow_le_pow_left₀ (NumberField.house_nonneg _) (b := Real.exp (d / Module.finrank ℚ K * τ.N i)) ((NumberField.canonicalEmbedding.norm_le_iff ..).2 fun φ => ?_) _).trans
    (by rw [← Real.exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ pos.ne'])
  obtain ⟨σ, k⟩ := exists_extension e φ
  simpa [← k, eq] using h σ

variable (o) in
theorem legs_tight {m} (h : m ∈ sized Adm) : admissibleSiteAction.op m ∈ tight o := by
  obtain ⟨_, l, f, -, e⟩ := Arakelov.Legs.exists_legs (P := fun _ : Unit => Adm) fun _ => h
  obtain ⟨K, _, _, j, g, -, k⟩ := RankTwoForms.Planes.Entries.exists_admissible (e ()).1
  choose σ ext using exists_extension j
  choose c le using fun φ => Current.Moderate.uniform (x := fun i (p : _ × _) => σ φ (f () i p.1 p.2)) fun _ m => (e ()).1.map (fun _ => σ φ) (moderate_adm _) _ (by simpa using m)
  refine tight_of_le (depth_legs o (s := -(Finset.univ.sup c : ℕ)) ((e ()).2 ▸ Arakelov.Legs.ofMatrix_mem l fun x m => House.size ⟨(e ()).1 x m, fun ε p => ?_⟩))
  filter_upwards [m, k, eventually_all.2 le] with i ⟨a, b, m⟩ k le π
  exact le_trans (by simp [← m, k, ext]) ((le (π.comp j) (a, b)).trans (by grw [neg_neg, ← p.le, add_zero, ← Finset.le_sup (Finset.mem_univ (π.comp j))]))

variable (o) in
def legs : Action (tight o) (Adm (τ := τ)) := admissibleSiteAction.hom.codRestrict _ fun m => admissibleSiteAction.op_eq m.2 ▸ legs_tight o m.2
@[simp] theorem legs_op (m) : ((legs o).op m).1 = admissibleSiteAction.op m := (Action.op_map (legs o) (tight o).subtype).symm

variable (𝔏 : Local o E) (h : General o)

def General.incl : F →+* tight o := (toOps : F →+* Ops).codRestrict _ fun y => h.finite y
def General.odd : F →+* tight o := h.incl.comp (RamanujanBound.copyAlong (R := F) odds)
theorem General.lies_odd (y) : Lies (Set.range evens)ᶜ (h.odd y).1 :=
  toOps.lies_iff.2 ((RamanujanBound.lies_copyAlong odds y).mono (Set.range_subset_iff.2 fun _ ⟨_, e⟩ => evens_ne _ _ e))

theorem General.commute (m y) : Commute (((legs o).shift evens).op m) (h.odd y) := by
  by_cases k : m ∈ sized Adm; swap; simp [Action.op, k]
  refine .of_map (tight o).subtype_injective (Eigen.commute ?_ (h.lies_odd y))
  rw [Action.op_shift _ k, Subring.subtype_apply, legs_op]; exact lies_admissibleSiteAction (Arakelov.Legs.shift_mem k evens)

theorem General.scalars (c) : ((legs o).shift evens).op (.const fun _ => c) = h.odd (algebraMap Qbar F c) := Subtype.ext <|
  (Action.op_map ((legs o).shift evens) (tight o).subtype).symm.trans (((siteRealisation _ _ evens_ne).scalars c).trans (LegsAndSites.map_copy toOps.toOpHom ..).symm)

theorem Local.loss_incl (A : Matrix α β F) : 𝔏.loss (A.map h.incl) = 0 :=
  sub_eq_zero.2 ((mrank_map A (toOps : F →+* Ops)).trans (mrank_map A (𝔏.hom.comp h.incl)).symm)

theorem Local.loss_eq {A : Matrix α β (tight o)} {B : Matrix κ μ (tight o)} (a : Matrix κ α (tight o)) (b : Matrix β μ (tight o)) (c : Matrix α κ (tight o)) (d : Matrix μ β (tight o))
    (h : a * A * b = B) (k : c * B * d = A) : 𝔏.loss A = 𝔏.loss B := by
  unfold loss; congr 1 <;> exact le_antisymm (by grw [← k, Matrix.map_mul, Matrix.map_mul, mrank_mul_le_left, mrank_mul_le_right])
    (by grw [← h, Matrix.map_mul, Matrix.map_mul, mrank_mul_le_left, mrank_mul_le_right])

theorem Local.loss_blocks {A : Matrix α β (Matrix κ κ (tight o))} (a : Matrix μ κ (tight o)) (b : Matrix κ μ (tight o)) (h : ∀ p q, b * (a * A p q * b) * a = A p q) :
    𝔏.loss (comp _ _ _ _ _ A) = 𝔏.loss (comp _ _ _ _ _ (A.map (a * · * b))) := by
  classical
  have k {κ μ : Type} [Fintype κ] (A : Matrix α β (Matrix κ κ (tight o))) (a : Matrix μ κ (tight o)) (b : Matrix κ μ (tight o)) :
      (1 : Matrix α α _) ⊗ₖ a * comp _ _ _ _ _ A * (1 : Matrix β β _) ⊗ₖ b = comp _ _ _ _ _ (A.map (a * · * b)) := by ext1; simp [mul_apply, Fintype.sum_prod_type, one_apply]
  exact 𝔏.loss_eq _ _ _ _ (k A a b) ((k _ b a).trans (congrArg _ (Matrix.ext h)))

theorem General.exists_ring (l : Λ ↪ Site) (ι : Link τ U b) : letI P := ι.place Λ Unit
    ∃ 𝒬 : Subring (Matrix P.κ P.κ (tight o)), (∀ y, scalar _ (h.odd y) ∈ 𝒬) ∧
      (∀ k c {t} {n : τ → ℕ}, Tendsto (fun i => (n i / U.w (ι i) : ℝ)) τ.𝒰 (𝓝 t) → ((legs o).shift evens).mat l P P (fun i => slot k (of fun p q => rest c (n i) p.1 q.1)) ∈ 𝒬) ∧
        ∀ {α β : Type} [Fintype α] [Fintype β] (A : Matrix α β _), (∀ p q, A p q ∈ 𝒬) → 𝔏.loss (comp _ _ _ _ _ A) = 0 := by
  obtain ⟨β, rfl⟩ : ∃ β : ℕ+, b = β * (1 : ℕ+) := ⟨⟨b, ι.pos⟩, by simp⟩
  obtain ⟨X, fix, mem⟩ := h.exists_base (J := Unit) (q := fun _ => 1) (z := 1) (l.trans evens) (uncountable evens) (by simp) β (by simp)
  replace mem := mem fun _ => ι
  generalize eq : Filter.map _ (atTop : Filter ℕ) = ℱ at mem
  refine ⟨(ops ℱ).comap (.pi fun _ => (tight o).subtype.mapMatrix), fun y ε p => ?_, fun k c t n r => ?_,
    fun {α γ} _ _ A m => (sub_nonneg.2 (𝔏.mrank_le _)).antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_)⟩
  · subst eq; refine eventually_map.2 (.of_forall fun n => ⟨RamanujanBound.copyAlong odds y, fun j => ?_⟩)
    have one (y) : actOp 1 y = y := toOps.injective (toMap.injective (Lin.Map.graph_injective (by simp [graphIn_actOp, act_one (graphIn_mem y)])))
    have := fix j n _ (h.lies_odd y); simp_all [General.odd, General.incl, p.le]
  · rw [Action.mat_shift _ _ _ (adm_slot (adm_rest c ι.short) k)]; simpa [Action.mat, Function.comp_def, RingHom.pi] using mem k c fun _ => r
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt p (2 * (card (α × (ι.place Λ Unit).κ) * card (γ × (ι.place Λ Unit).κ)))
  subst eq
  obtain ⟨n, k⟩ := (eventually_map.1 (eventually_all.2 fun a => eventually_all.2 fun c => m a c δ pos)).exists
  choose y near using k
  let Y := (X ()).map (RingHom.mapMatrix ((term o n).codRestrict (tight o) (·.2.1 n))).1
  have := 𝔏.loss_blocks (A := of fun a c => scalar _ (h.incl (actOp 1 (y a c)))) Y.1 Y⁻¹.1 (by simp [-coe_units_inv, mul_assoc])
  rw [show comp _ _ _ _ _ (of _) = (comp _ _ _ _ _ (of fun a c => scalar _ (actOp 1 (y a c)))).map h.incl by ext1; simp [diagonal_apply, apply_ite h.incl], 𝔏.loss_incl] at this
  refine (𝔏.loss_le ..).trans (add_le_of_nonpos_of_le this.ge (le_trans ?_ small.le))
  grw [mrank_le_sum, Finset.sum_le_sum fun a _ => Finset.sum_le_sum (g := fun _ => δ) fun c _ => le_trans ?_ ((norm_le_mrank _ a.2 c.2).trans (near a.1 c.1 ()))]
  · simp [mul_assoc]
  simp [-coe_units_inv, rep_eq, mul_apply, diagonal_apply]; rfl

set_option maxHeartbeats 400000 in
def Local.real : Realisation τ germs Eᵐᵒᵖ where
  legs := ((legs o).shift evens).map 𝔏.hom
  coef := 𝔏.hom.comp h.odd
  commute m x := by rw [Action.op_map]; exact (h.commute m x).map _
  scalars c := (Action.op_map ..).trans (congrArg _ (h.scalars c))
  rank_le l P Q f _ p k := by
    refine le_trans ?_ ((siteRealisation _ _ evens_ne).rank_le l P Q p k)
    convert 𝔏.mrank_le (((legs o).shift evens).mat l P Q f) using 2 <;> ext1; exacts [Action.op_map .., Action.op_map ((legs o).shift evens) (tight o).subtype]
  lines {Λ _ _ _ _ _ _} A l b P pos := by
    let ι : Link τ ⟨atTop, id, tendsto_id, True⟩ ⌈b⌉₊ := { map := (⌈b⌉₊ * τ.N ·), tendsto := τ.tendsto_N.const_mul_atTop' (by simpa), eq _ := rfl }
    obtain ⟨𝒬, coef, rests, loss⟩ := h.exists_ring 𝔏 l ι
    have comm := h.commute
    have val (m) : (((legs o).shift evens).op m).1 = (admissibleSiteAction.shift evens).op m := (Action.op_map ((legs o).shift evens) (tight o).subtype).symm
    generalize (legs o).shift evens = ρ at rests comm val
    let Q := ι.place Λ Unit
    let e (i) (p : Λ → Fin ⌈b * τ.N i⌉₊) : Unit × (Λ → Fin (⌈b⌉₊ * τ.N i)) := ((), fun k => (p k).castLE (Nat.ceil_le.2 (by grw [Nat.cast_mul, ← Nat.le_ceil])))
    let I (i) := submatrix (1 : Matrix _ (Unit × (Λ → Fin (⌈b⌉₊ * τ.N i))) Qbar) (e i) id
    have a : Entries Adm I := Entries.submatrix (.one (Adm.const 1)) e fun _ => id
    have sub (i) (M : Matrix (Unit × (Λ → Fin (⌈b⌉₊ * τ.N i))) (Unit × (Λ → Fin (⌈b⌉₊ * τ.N i))) Qbar) : I i * M * (I i)ᵀ = submatrix M (e i) (e i) := by ext; simp [I, mul_apply, one_apply]
    have one : ρ.mat l P Q I * ρ.mat l Q P (I · |>.transpose) = ρ.mat l P P fun _ => 1 := (ρ.mat_mul _ _ _ a a.transpose).trans <| congrArg _ <| funext fun i => by
      rw [← submatrix_one (e i) fun _ _ => by simp [e, funext_iff], ← sub, Matrix.mul_one]
    have ratio {n : τ → ℕ} {t} (h : Tendsto (fun i => (n i / τ.N i : ℝ)) τ.𝒰 (𝓝 t)) (k c) := rests k c (n := n) ((h.div_const ⌈b⌉₊).congr (by simp [ι, div_div, mul_comm]))
    have r := (RankTwoForms.Planes.Width.N τ).ratio_ceil pos.le
    have proj : ρ.mat l Q P (I · |>.transpose) * ρ.mat l P Q I ∈ 𝒬 := by
      let D (s : Finset Λ) (i) := diagonal fun p : Unit × (Λ → Fin (⌈b⌉₊ * τ.N i)) => if ∀ k ∈ s, p.2 k < ⌈b * τ.N i⌉₊ then (1 : Qbar) else 0
      have adm (s) : Entries Adm (D s) := .const (Adm.const 1) fun _ _ _ => by simp only [D, diagonal_apply]; split_ifs <;> simp
      suffices ∀ s, ρ.mat l Q Q (D s) ∈ 𝒬 by
        rw [ρ.mat_mul _ _ _ a.transpose a]; refine Set.mem_of_eq_of_mem (congrArg _ (funext fun i => Matrix.ext fun p q => ?_)) (this .univ)
        by_cases m : ∀ k, p.2 k < ⌈b * τ.N i⌉₊
        · rw [mul_apply, Fintype.sum_eq_single (⟨_, m ·⟩)] <;> simp +contextual [I, D, m, e, one_apply, diagonal_apply, Prod.ext_iff, funext_iff, Fin.ext_iff]
          exacts [ite_congr rfl (fun h => by simp [← h, m]) fun _ => rfl, fun _ k n h => ⟨k, h k ▸ n⟩]
        exact (Finset.sum_eq_zero fun x _ => mul_eq_zero_of_left (one_apply_ne fun k : e i x = p => m (k ▸ (x · |>.2))) _).trans (by simp [D, diagonal_apply, m])
      refine Finset.induction (by convert 𝒬.one_mem; simp [D, Q, Action.mat, Eigen.place_one]) fun k s _ m => ?_
      convert mul_mem (ratio r k 0) m
      rw [ρ.mat_mul _ _ _ (adm_slot (adm_rest 0 ι.short) k) (adm s)]; refine congrArg _ (funext fun i => Matrix.ext fun p q => ?_)
      simp only [D, mul_diagonal, diagonal_apply, slot_apply, of_apply, rest_zero, Finset.forall_mem_insert, Prod.ext_iff, funext_iff, true_and, Fin.val_inj]
      generalize p.2 = p, q.2 = q; rw [show (RankTwoForms.Planes.Width.N τ).val i = τ.N i from rfl]; generalize ⌈b * τ.N i⌉₊ = n; clear * -; grind
    have corner {x} (m : x ∈ 𝒬) {y} (e : ρ.mat l P Q I * x * ρ.mat l Q P (I · |>.transpose) = y) : letI z := ρ.mat l Q P (I · |>.transpose) * y * ρ.mat l P Q I
        z ∈ 𝒬 ∧ ρ.mat l P Q I * z * ρ.mat l Q P (I · |>.transpose) = y := by
      refine e ▸ ⟨by simpa only [Matrix.mul_assoc] using mul_mem (mul_mem proj m) proj, ?_⟩
      simp only [← Matrix.mul_assoc, one, ρ.mat_mul _ _ _ (.one (Adm.const 1)) a, Matrix.one_mul]
      simp only [Matrix.mul_assoc, one, ρ.mat_mul _ _ _ a.transpose (.one (Adm.const 1)), Matrix.mul_one]
    let B := A.map (Sum.elim (fun m => ρ.mat l P P fun _ => Line.jet _ m) fun x => h.odd x • ρ.mat l P P fun _ => 1)
    have each (p q) : ∃ x ∈ 𝒬, ρ.mat l P Q I * x * ρ.mat l Q P (I · |>.transpose) = B p q := by
      simp only [B, map_apply]; obtain m | x := A p q
      · have k := adm_slot (adm_rest m.2.1 (n := fun i => ⌈max m.2.2 0 * ⌈b * τ.N i⌉₊⌉₊) ι.short) m.1
        refine ⟨_, ratio (n := fun i => ⌈max m.2.2 0 * ⌈b * τ.N i⌉₊⌉₊) ((((tendsto_nat_ceil_mul_div_atTop (le_max_right m.2.2 0)).comp (tendsto_atTop_mono (fun _ => Nat.le_ceil _)
          ((tendsto_natCast_atTop_atTop.comp τ.tendsto_N).const_mul_atTop pos))).mul r).congr fun i => div_mul_div_cancel₀ (by have := τ.N_pos i; dsimp; positivity)) m.1 m.2.1, ?_⟩
        rw [ρ.mat_mul _ _ _ a k, ρ.mat_mul _ _ _ (a.mul k Q.poly RingClosed.mul) a.transpose]; refine congrArg _ (funext fun i => (sub ..).trans ?_)
        ext; simp [slot_apply, Eigen.jet_apply, e, max_mul_of_nonneg, Nat.ceil_mono.map_max]; rfl
      exact ⟨_, coef x, by rw [Sum.elim_inr, ← one, ← Matrix.smul_mul]; congr 1; ext1; simp [Action.mat, (comm ..).eq]⟩
    choose x m e using each
    refine .trans ?_ ((sub_eq_zero.1 ((𝔏.loss_blocks _ _ fun p q => (corner (m p q) (e p q)).2).trans (loss _ fun p q => (corner (m p q) (e p q)).1))).symm.trans
      (.trans ?_ ((siteRealisation _ _ evens_ne).lines A l P pos))) <;> congr 1 <;> ext1 p q <;> cases r : A p.1 q.1 <;> simp [B, r, Action.mat, Action.op_map, val, siteRealisation]
    exact congrArg (· * _) (LegsAndSites.map_copy toOps.toOpHom ..)

set_option maxHeartbeats 400000 in
theorem Local.exists_infinite [VComplete E] : ∃ (_ : Algebra Qbar ℂ) (𝔓 : Current.Infinite τ germs E), 𝔓.real = 𝔏.real h := by
  have op {m S} (k : m ∈ sized Adm S) : (𝔏.real h).legs.op m = 𝔏.hom ((legs o).op (.shift evens m)) := (Action.op_map ..).trans (congrArg _ (Action.op_shift _ (Arakelov.Legs.sized_mono k) _))
  have lies {m S T} (k : m ∈ sized Adm S) (l : ∀ s ∈ S, evens s ∈ T) : Lies T ((𝔏.real h).legs.op m).unop := op k ▸ 𝔏.lies (legs_op (o := o) _ ▸ lies_admissibleSiteAction (Arakelov.Legs.shift_mem k _ l))
  obtain ⟨ι, a, same, le, near⟩ := exists_complex (𝔏.real h).legs (fun l _ _ k => op (Arakelov.Legs.ofMatrix_mem (S := .univ) l (k.imp And.left)) ▸
    𝔏.le_v (legs_op (o := o) _ ▸ depth_legs o (Arakelov.Legs.shift_mem (Arakelov.Legs.ofMatrix_mem (S := .univ) l (k.imp House.size)) _))) (lies · nofun)
  obtain ⟨b, eq⟩ := exists_transpose a
  let owner (s) := (halves.symm s).elim id id
  have inside {m S T} (k : m ∈ sized Current.Moderate S) (le : ∀ s ∈ S, evens s ∈ T) : Lies T (b.op m) := by
    obtain ⟨_, l, f, i, e⟩ := Arakelov.Legs.exists_legs (P := fun _ : Unit => Current.Moderate) fun _ => k
    rw [← (e ()).2, eq l (e ()).1]; exact lies_of_near (near (Arakelov.Legs.ofMatrix_mem l (e ()).1.transpose i)) fun _ k => lies k le
  let := ι.toAlgebra
  refine ⟨_, ⟨𝔏.real h, b, fun l f k => ?_, fun l _ _ k => eq l (k.imp atMost_moderate) ▸ le (Arakelov.Legs.ofMatrix_mem l k.transpose), fun m x => ?_, fun t => 𝔏.le_v (s := 0) ?_, owner,
    fun s => ⟨((Set.countable_singleton (odds s)).insert (evens s)).mono (halves.surjective.forall.2 (by simp [owner, evens, odds])), evens s, by simp [owner, evens]⟩,
    (inside · (by simp [owner, evens])), fun k => 𝔏.lies (toOps.lies_iff.2 ?_)⟩, rfl⟩
  · erw [eq l (k.transpose.map (fun _ => ι) (moderate_adm ι)), ← same _ (Arakelov.Legs.ofMatrix_mem l k), Arakelov.Legs.mapRing_eq, map_ofMatrix]; rfl
  · by_cases k : m ∈ sized Current.Moderate
    exacts [Apart.commute ⟨_, inside k (by simp), 𝔏.lies (h.lies_odd x)⟩, by simp [Action.op, k]]
  · rw [germs_const]; exact (congrArg (depth o 0 <| toOps ·) (LegsAndSites.map_copy const.toOpHom odds t)).ge.trans (depth_const o _)
  obtain ⟨T, sub, c, fix⟩ := k
  obtain ⟨g, e⟩ := Site.exists_extend c odds.injective.injOn
  erw [RamanujanBound.copyAlong_eq ⟨T, le_rfl, c, fix⟩ e]
  exact (lies_smul ⟨T, le_rfl, c, fix⟩ g).mono (Set.image_subset_iff.2 fun s m => by simpa [e s m, owner, odds] using sub m)

end Arakelov.Arch
