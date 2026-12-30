import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.RigidGeometry.NodeToDisc.TaylorLevels
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.RigidGeometry.NodeToDisc.Shifts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.SmallPowersEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.Tameness

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open MvPowerSeries (coeff constantCoeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
namespace Dd
open X
variable {z : c.NodeClassWithJet} {W : Set Ax} {μ μ' h : ℕ → ℕ} {r : z.JetGridPresentation W μ μ' h} {Λ : π.Loc} {t : ∀ j, (c.X j).G} {io : ℂ →+* ℂ_[p]} {x : Fin n → ℂ_[p]} {e : BoxSides c.b c.V}
section
variable {j N : ℕ} {o : Fin n → ℕ} {T U H H' A₀} (hl : IntertwinerLevel j N o r Λ t T U H H' A₀)
variable (j N o r Λ t H H') in
def NodeToDiscLevelMatrix : Matrix ((F₁ c).ι j × (c.Gx.ι j × ExponentBox₅ o) × ExponentBox₅ (r.a.e j)) ((Λ.I (F₁ c)).ι j) (π.o.O j) := fun y x =>
  if y.1 = x.1.1 then mM (H3 o ((p : π.o.O j) ^ N) H H') (LevelGridBlockMatrix j o r Λ t (π.o.O j) y.2.2) y.2.1 (x.1.2, x.2) else 0
def ProductIndexPermutation {I G : Type} (ρ : G → Equiv.Perm I) (J L : Type) : Equiv.Perm (I × (G × J) × L) := .prodCongrLeft fun q => ρ q.1.1
theorem sum_eq {R I X Y Q O B M : Type} [CommRing R] [Fintype I] [Fintype Q] [Fintype O] [Fintype B] [Fintype M] [DecidableEq I] [DecidableEq Q] {Θ : Q → Matrix Y (O × B) R}
    {s : Matrix (((I × O) × B) × Unit) X R} {i : X → I} {v : X → Matrix (O × B) Unit R} {T : Matrix Y M R} {Z : Q → X → Matrix M M R} {w : Q → Matrix M Unit R} {S : M × Q → Matrix (I × M × Q) X R}
    (a : ∀ a x, s a x = if a.1.1.1 = i x then v x (a.1.1.2, a.1.2) () else 0) (d : ∀ u y x, S u y x = if y.1 = i x then if y.2.2 = u.2 then Z y.2.2 x y.2.1 u.1 else 0 else 0)
    (h : ∀ q x, mM (mM T (Z q x)) (w q) = mM (Θ q) (v x)) :
    mM (fun (y : I × Y × Q) x => if y.1 = x.1.1.1 then Θ y.2.2 y.2.1 (x.1.1.2, x.1.2) else 0) s = ∑ u, w u.2 u.1 () • mM (o1 I Q T) (S u) := by
  ext y x
  have := congrFun₂ (h y.2.2 x) y.2.1 ()
  simp only [Matrix.sum_apply, Matrix.smul_apply, o1_mul, d]
  simp only [Matrix.mul_apply, sum_prod_type, mul_comm _ (w _ _ _)] at this
  by_cases f : y.1 = i x <;> simp [Matrix.mul_apply, sum_prod_type, a, f, this, Ne.symm]
theorem blk_vec {R M Q : Type} [CommRing R] [Fintype M] [Fintype Q] [DecidableEq Q] {Ψ : Matrix (M × Q) (M × Q) R} {φ B : Matrix M M R} {y q} {v : M × Q}
    (h : ∀ x q', Ψ (y, q) (x, q') = if q' = q then φ y x else 0) : (Ψ *ᵥ fun u => if u.2 = v.2 then B u.1 v.1 else 0) (y, q) = if q = v.2 then (φ * B) y v.1 else 0 := by
  by_cases d : q = v.2
  · subst d; simp [mulVec, dotProduct, sum_prod_type, h, Matrix.mul_apply]
  · simp [mulVec, dotProduct, sum_prod_type, h, d, Ne.symm d]
theorem supp (a y x) : (NodeToDiscLevelMatrix r Λ t j N o H H' y x ≠ 0 → boxExponentOnSubset W y.2.2 = boxExponentOnSubset W x.2.2) ∧
    NodeToDiscLevelMatrix r Λ t j N o H H' y x = NodeToDiscLevelMatrix r Λ t j N o H H' (ProductIndexPermutation (fun σ => rE (z.tr a j σ)) _ _ y) (PΛ Λ (fun j σ => z.tr a j ((c.eG j).symm (t j * σ))) j x) := by
  by_cases b : y.2.1.1 = (c.eG j).symm (t j * Λ.sh j x.2.1) ∧ ∀ u, (x.2.2 u : ℕ) = y.2.2 u
  · exact ⟨fun _ => restriction_eq_of_eqOn fun u _ => (b.2 u).symm, if_congr (((rE (z.tr a j y.2.1.1)).injective.eq_iff.symm).trans (Eq.congr_right (congrArg (fun σ => rE (z.tr a j σ) x.1.1) b.1))) rfl rfl⟩
  · have : mM (H3 o ((p : π.o.O j) ^ N) H H') (LevelGridBlockMatrix j o r Λ t (π.o.O j) y.2.2) y.2.1 (x.1.2, x.2) = 0 := by
      rw [H3, ← map_mul, ← map_mul, mM, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases d : y.2.1.1 = w.1
      exacts [mul_eq_zero_of_right _ (if_neg (d ▸ b)), by rw [Matrix.smul_apply, blockDiagonalJet_apply, if_neg d, _root_.smul_zero, zero_mul]]
    exact ⟨fun n => (n (ite_eq_right_iff.2 fun _ => this)).elim, (ite_eq_right_iff.2 fun _ => this).trans (ite_eq_right_iff.2 fun _ => this).symm⟩
include hl
theorem IntertwinerLevel.a₀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] : π.o.PadicMatrixCondition j ((o1 I J A₀).map π.io) ∧ mM (o1 I J T) (rM π j (o1 I J A₀)) = mM (o1 I J (dg o H)) (o1 I J T) := by
  have := hl.mv 1 1 (by simp)
  simp only [mul_one, Pi.one_apply, Int.cast_one, diagonal_one, Matrix.one_mul] at this
  refine ⟨fun y x => ?_, ?_⟩
  · by_cases b : y.1 = x.1 <;> by_cases d : y.2.2 = x.2.2 <;> simp [one_apply, b, d, zero_mem]
    exact this.1 _ _
  · rw [mM, mM, ← mul_kronecker_mul, ← mul_kronecker_mul, ← this.2, mul_kronecker_mul, mul_kronecker_mul]; congr 1
    ext y x; by_cases b : y.1 = x.1 <;> by_cases d : y.2.2 = x.2.2 <;> simp [one_apply, b, d]
theorem IntertwinerLevel.a₁ {I : Type} (J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {ρ : c.Gx.ι j → Equiv.Perm I} {θ : I → I → Matrix (N₀ j r) (N₀ j r) K}
    (k : ∀ i i', Sh z.z r.o 1 * (θ i i').map (algebraMap K ℂ) = (diagonal fun y => ((mx ℤ (ρ y.1) i i' : ℤ) : ℂ)) * Sh z.z r.o 1) :
    π.o.PadicMatrixCondition j ((o1 I J A₀ * bg J θ).map π.io) ∧ mM (o1 I J T) (rM π j (o1 I J A₀ * bg J θ)) = mM (o1 I J (dg o H)) (mM (mx _ (ProductIndexPermutation ρ _ J)) (o1 I J T)) := by
  have := fun i i' => hl.mv _ (fun σ => mx ℤ (ρ σ) i i') (k i i')
  rw [mM, mM, mM, lift_mul_blockMatrix, show mx (π.o.O j) (ProductIndexPermutation ρ (ExponentBox₅ o) J) = bg _ fun i i' => diagonal fun y => ((mx ℤ (ρ y.1) i i' : ℤ) : π.o.O j) by
    ext ⟨i, y, q⟩ ⟨i', y', q'⟩; by_cases b : y = y' <;> by_cases d : q = q' <;> simp [ProductIndexPermutation, mx, bg, diagonal_apply, b, d], blockMatrix_mul_lift, lift_mul_blockMatrix]
  refine ⟨fun y x => ?_, ?_⟩
  · rw [map_apply, bg]; split_ifs; exacts [(this _ _).1 _ _, by simp [zero_mem]]
  · simp only [← fun i i' => (this i i').2]
    rw [← lift_mul_blockMatrix T]; congr 1; ext y x; simp only [map_apply, bg]; split_ifs; exacts [rfl, by simp]
theorem IntertwinerLevel.span (X : ∀ u, e.e j (Sum.inr u) ≤ r.a.e j u) : ∀ s ∈ Λ.ev (F₁ c) (one c.b) e j, s.1 = 1 ∧ mM (fun y x => NodeToDiscLevelMatrix r Λ t j N o H H' y x.1) s.2 ∈ Submodule.span (π.o.O j)
    {u | ∃ s', (1, s') ∈ r.Ψ.ev (G := CoverAuxTypeFamily) (F₁ c) e j ∧ π.o.PadicMatrixCondition j (s'.map π.io) ∧ u = mM (o1 _ _ T) (rM π j s')} := by
  rintro ⟨_, s⟩ ⟨rfl, w, iw, rd⟩
  have qq : ∀ b, ∃ q : ∀ j, r.a.ix.ι j, q j = b := fun b => ⟨Function.update (fun j u => ⟨0, r.a.pos j u⟩) j b, Function.update_self _ _ _⟩
  choose q hq using qq
  have ev := fun b (x : (c.SideAuxiliaryType (one c.b) e).ι j) => hl.ev (q b) _ x.1.2 x.2 _ X rfl
  simp only [hq] at ev
  have iw' : π.o.PadicMatrixCondition j (.of fun x (_ : Unit) => w () x) := fun _ _ => iw _ _
  generalize (p : K) ^ N • A₀ = B at ev
  let S : _ → Matrix (r.I.ι j) ((c.SideAuxiliaryType (one c.b) e).ι j) K := fun (v : N₀ j r × r.a.ix.ι j) y x => if y.1 = x.1.1 then if y.2.2 = v.2 then
    ((r.φ (q y.2.2)).ψ j (c.cov.fr j x.1.2 * c.cov.y j (.monomial (mon x.2) 1)) * B) y.2.1 v.1 else 0 else 0
  refine ⟨rfl, Set.mem_of_eq_of_mem (sum_eq (S := fun v => rM π j (S v)) (i := fun x : (c.SideAuxiliaryType (one c.b) e).ι j => x.1.1) (fun a x => ?_) (fun u y x => ?_) fun u x =>
      ((ev u x).2 _ iw' fun a _ => (if_pos rfl).subst (motive := (· ∈ PadicFieldIntegerSubring _)) (rd (((x.1.1, a.1), a.2), ()) x).1))
    (sum_mem fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨S v, ⟨rfl, fun u => if u.2 = v.2 then B u.1 v.1 else 0, Matrix.ext fun ⟨i, y, u⟩ x => if_congr .rfl ?_ rfl⟩, fun y x => ?_, rfl⟩))⟩
  · obtain ⟨_, f⟩ := rd a x
    refine f.trans ((Pw.placeReduction_eq_projection _).symm.trans ((apply_ite (π.o.rd j) _ _ _).trans (if_congr .rfl rfl Pw.placeReduction_zero)))
  · simp only [map_apply, S, apply_ite π.io, apply_ite (π.o.rd j), map_zero, Pw.placeReduction_zero]
  · have := fun f x q' => (r.blk (q u)).2 j f y x q'
    rw [hq] at this
    exact blk_vec (this _)
  · simp only [map_apply, S]; split_ifs; exacts [(ev _ _).1 _ _, by simp [zero_mem], by simp [zero_mem]]
end
variable (O : π.Ovr io z.z x t) (I : r.Int π.io) (sa : ∀ᶠ j in c.UU, ∀ u, Λ.a.e j u = c.sc 1 j) (L : Lil c.b (π.r ·) (μ ·)) (R : Le' (c := c) 4 (c.sc 1 ·) (π.r ·)) (At : r.At Λ)
  (al : ∀ᶠ j in c.UU, ∀ u, π.io (r.d j) • Λ.w j u = (r.b j u).eval₂ (MvPowerSeries.C.comp (π.io.comp (algebraMap _ K))) (π.xs j))
include O I L At al in
theorem exists_eventually_intertwinerLevel : ∃ o : BoxSides c.b (Fin n), o.ix.Sim r.o.ix ∧ o.ix.Sim Λ.o.ix ∧ (∀ᶠ j in c.UU, ∀ i, o.e j i ≤ Λ.o.e j i) ∧ ∃ (T : Mat π.o.O (c.Gx.mul o.ix) (c.Gx.mul r.o.ix))
    (U : Mat π.o.O (c.Gx.mul r.o.ix) (c.Gx.mul o.ix)) (H H' : ∀ j, _) (A₀ : ∀ j, _), ∀ᶠ j in c.UU, IntertwinerLevel j (c.τ j ^ 2 * ∑ u, r.a.e j u) (o.e j) r Λ t (T j) (U j) (H j) (H' j) (A₀ j) := by
  obtain ⟨C, hC⟩ := (eventually_all.2 fun i => (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (O.2.1 i)).eventually_le_const
    (inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos))).exists
  obtain ⟨o, s₁, s₂, ho⟩ := ex_o C L At
  haveI := r.a.ix.ne
  have J := all_seq (b := c.b) (I := fun j => r.a.ix.ι j) (P := fun j b => ∀ q, q j = b → (∀ f : (c.X j).S, Sh z.z r.o 1 * ((r.φ q).ψ j (c.em j f)).map (algebraMap K ℂ) = Sh z.z r.o f) ∧
    ∀ u, (r.φ q).ψ j (c.cov.y j (.X (Sum.inr u))) = (1 : Matrix (c.Gx.ι j) (c.Gx.ι j) K) ⊗ₖ jm _ (r.w j u + ((q j u : ℕ) : PS n K))) fun q => (r.blk q).1.mono fun j k q' b => by
      rwa [b, show (r.φ q').ψ j = (r.φ q).ψ j from RingHom.ext fun f => Matrix.ext fun y x => by simpa [b, (r.blk q).2] using ((r.blk q').2 j f y x (q' j)).symm]
  have lv : ∀ᶠ j in c.UU, ∃ T U H H' A₀, IntertwinerLevel j (c.τ j ^ 2 * ∑ u, r.a.e j u) (o.e j) r Λ t T U H H' A₀ := by
    filter_upwards [O.2.2.2, π.tot, ho, J, Λ.eq, r.ok, al, I] with j a b d f g h i k
    obtain ⟨_, _, _, _, P⟩ := ex_tau O a b.1 (fun i => ⟨by rw [pow_mul, ← inv_pow]; exact pow_le_pow_left₀ (by positivity) (hC i) _, d i⟩) h.1 fun u => ⟨(h.2.1 u).1, i u, k u⟩
    exact P.lv O.2.2.1 (fun i => ⟨le_self_add.trans (d i).1, (d i).2⟩) (fun q => f _ q rfl) ⟨g.1, fun u => (g.2 u).1⟩
  exact ⟨o, s₁, s₂, ho.mono fun _ h i => (h i).2, by simpa only [eventually_choose] using lv⟩
variable (r) in
abbrev Kx (o : BoxSides c.b (Fin n)) := (F₁ c).mul ((c.Gx.mul o.ix).mul r.a.ix)
include R in
theorem littleO_pair : Lil c.b (fun j => (c.C₀ * c.ν j ^ 2 : ℕ)) (π.r ·) ∧ Lil c.b (fun j => (c.τ j ^ 2 * ∑ u, r.a.e j u : ℕ)) (π.r ·) := by
  refine ⟨isLittleO_of_mul_tau_le (c.C₀ * (4 * (3 * c.lam)) ^ 2) ?_, isLittleO_of_mul_tau_le (card Ax) ?_⟩
  · filter_upwards [num R, c.N_two] with j a b
    calc _ ≤ c.C₀ * (4 * (3 * c.lam) * c.τ j) ^ 2 * c.τ j := by gcongr; exact b.2
      _ = c.C₀ * (4 * (3 * c.lam)) ^ 2 * c.τ j ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right a.1 (by norm_num)).trans a.2.2.2)
  · filter_upwards [num R, r.side.2] with j a b
    simp only [b, Finset.sum_const, smul_eq_mul, Finset.card_univ]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left _ a.2.2.1)
variable (r Λ t) in
def NodeToDiscMatrixFamily (o : BoxSides c.b (Fin n)) : Mat π.o.O (Kx r o) (Λ.I (F₁ c)) := fun j y x => if y.1 = x.1.1 then LevelGridBlockMatrix j (o.e j) r Λ t (π.o.O j) y.2.2 y.2.1 (x.1.2, x.2) else 0
include sa At in
theorem nodeToDiscMatrixFamily_condition_of_order_le {o : BoxSides c.b (Fin n)} (s₂ : o.ix.Sim Λ.o.ix) (ho : ∀ᶠ j in c.UU, ∀ i, o.e j i ≤ Λ.o.e j i) : π.w.S.AsymptoticMatrixCondition (NodeToDiscMatrixFamily r Λ t o) := by
  have ea : ∀ᶠ j in c.UU, Λ.a.e j = r.a.e j := (sa.and r.side.2).mono fun j h => funext fun u => (h.1 u).trans (h.2 u).symm
  have bj : ∀ j, Function.Bijective fun x => (c.eG j).symm (t j * Λ.sh j x) := fun j => (c.eG j).symm.bijective.comp ((Group.mulLeft_bijective _).comp ⟨(Λ.sh j).injective, At.1 j⟩)
  have s : (Kx r o).Sim (Λ.I (F₁ c)) := ExponentialSizeIndexSets.Sim.trans (κ := Kx r Λ.o) ((ExponentialSizeIndexSets.Sim.refl _).mul (((ExponentialSizeIndexSets.Sim.refl _).mul s₂).mul (.refl _))) (.of_eq (ea.mono fun j h => by
    have := card_of_bijective (bj j); simp only [card_prod, this, card_pi, card_fin, h]; ring))
  exact (UltrafilterModuleSystem.AsymptoticMatrixCondition.of_mul (θ := fun j => (NodeToDiscMatrixFamily r Λ t o j)ᵀ) (UltrafilterModuleSystem.AsymptoticMatrixCondition.one.nr (.of_eq ((ho.and ea).mono fun j h => (gridBlock_mul_transpose_eq_one h.1 h.2 (bj j) fun _ _ => rfl).symm))) s).1
theorem Th_eq (o : BoxSides c.b (Fin n)) (j N H H') : mM (o1 _ _ (H3 (o.e j) ((p : π.o.O j) ^ N) H H')) (NodeToDiscMatrixFamily r Λ t o j) = NodeToDiscLevelMatrix r Λ t j N (o.e j) H H' := Matrix.ext fun y x => by
  refine (o1_mul _ _ _ _).trans ?_
  by_cases h : y.1 = x.1.1
  exacts [(Finset.sum_congr rfl fun _ _ => congrArg _ (if_pos h)).trans (if_pos h).symm, (Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (if_neg h)).trans (if_neg h).symm]
theorem quasiInvertible_of_rank_ge {κ ν : ExponentialSizeIndexSets c.b} {H H' : Mat π.o.O κ κ} {T : Mat π.o.O κ ν} {U : Mat π.o.O ν κ} {s N : ℕ → ℕ} (a : κ.Sim ν) (l : Lil c.b (s ·) (π.r ·) ∧ Lil c.b (N ·) (π.r ·))
    (h : ∀ᶠ j in c.UU, T j * U j = H j * H' j ∧ card (κ.ι j) * (1 - s j / π.r j : ℝ) ≤ π.w.S.rk (H j * H' j)) :
    π.w.S.AsymptoticMatrixCondition H ∧ π.w.S.AsymptoticMatrixCondition T ∧ π.w.S.AsymptoticMatrixCondition fun j => (p : π.o.O j) ^ N j • (H j * (H j * H' j)) :=
  have q : π.w.S.AsymptoticMatrixCondition fun j => H j * H' j := nearlyInvertible_of_rank_ge (.refl _) l.1 (h.mono fun _ h => h.2)
  have q' := (q.of_mul (.refl _)).1
  ⟨q', (UltrafilterModuleSystem.AsymptoticMatrixCondition.of_mul (φ := T) (θ := U) (q.nr (.of_eq (h.mono fun _ h => h.1.symm))) a).1, by simpa only [Matrix.smul_mul, Matrix.one_mul] using (π.nearlyInvertible_small_prime_pow l.2).mul (q'.mul q)⟩
theorem fin_le' {ι κ : ExponentialSizeIndexSets c.b} {Z : Type} [Countable Z] (D : IndexEquiv₂ κ κ) {H : Mat π.o.O κ κ} {T : Mat π.o.O κ ι} (qH : π.w.S.AsymptoticMatrixCondition H) (qT : π.w.S.AsymptoticMatrixCondition T) {a : ∀ j, ι.ι j → Z} {a' : ∀ j, κ.ι j → Z}
    (s : ∀ᶠ j in c.UU, ∀ y x, T j y x ≠ 0 → a' j y = a j x) {y} (g : gk c.S a 1 y = y) {A₀ θ : Mat (fun _ => K) ι ι} {ρ : ℕ → Z → GG Name}
    (h : ∀ᶠ j in c.UU, (π.o.PadicMatrixCondition j ((A₀ j).map π.io) ∧ mM (T j) (rM π j (A₀ j)) = mM (H j) (T j)) ∧
      π.o.PadicMatrixCondition j ((A₀ j * θ j).map π.io) ∧ mM (T j) (rM π j (A₀ j * θ j)) = mM (H j) (mM (mx _ (D j)) (T j))) :
    dist (om _ D (gk _ a' ρ (π.w.S.op T (π.w.D.red y)))) (π.w.S.op T (π.w.D.red y)) ≤ dist (c.S.op θ (gk _ a ρ y)) y :=
  fin_le D qH qT s g (red_op (.refl _) (qH.mul qT) (h.mono fun _ h => h.1)) (red_op (.refl _) (qH.mul ((UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv D).mul qT)) (h.mono fun _ h => h.2))
theorem q1 {κ ν} {s : Mat π.o.O κ ν} (q : π.w.S.AsymptoticMatrixCondition s) : π.w.S.AsymptoticMatrixCondition (ι := (F₁ c).mul (ν.mul r.a.ix)) (κ := (F₁ c).mul (κ.mul r.a.ix)) fun j => o1 _ _ (s j) := UltrafilterModuleSystem.AsymptoticMatrixCondition.one.kron (q.kron .one)
include sa R At in
theorem qis {o : BoxSides c.b (Fin n)} (s₁ : o.ix.Sim r.o.ix) (s₂ : o.ix.Sim Λ.o.ix) (ho : ∀ᶠ j in c.UU, ∀ i, o.e j i ≤ Λ.o.e j i) {T : Mat π.o.O (c.Gx.mul o.ix) (c.Gx.mul r.o.ix)}
    {U : Mat π.o.O (c.Gx.mul r.o.ix) (c.Gx.mul o.ix)} {H H' : ∀ j, _} {A₀ : ∀ j, _} (lv : ∀ᶠ j in c.UU, IntertwinerLevel j (c.τ j ^ 2 * ∑ u, r.a.e j u) (o.e j) r Λ t (T j) (U j) (H j) (H' j) (A₀ j)) :
    π.w.S.AsymptoticMatrixCondition (ι := Kx r o) (κ := Kx r o) (fun j => o1 _ _ (dg (o.e j) (H j))) ∧ π.w.S.AsymptoticMatrixCondition (ι := r.I) (κ := Kx r o) (fun j => o1 _ _ (T j)) ∧
      π.w.S.AsymptoticMatrixCondition (ι := Λ.I _) (κ := Kx r o) fun j => NodeToDiscLevelMatrix r Λ t j (c.τ j ^ 2 * ∑ u, r.a.e j u) (o.e j) (H j) (H' j) := by
  obtain ⟨qH, qT, qp⟩ := quasiInvertible_of_rank_ge (κ := c.Gx.mul o.ix) (H := fun j => dg (o.e j) (H j)) (H' := fun j => dg (o.e j) (H' j)) (T := T) (U := U) ((ExponentialSizeIndexSets.Sim.refl _).mul s₁) (littleO_pair (r := r) R)
    (lv.mono fun _ h => h.inv)
  have := (q1 (r := r) qp).mul (nodeToDiscMatrixFamily_condition_of_order_le (t := t) sa At s₂ ho)
  exact ⟨q1 qH, q1 qT, funext (fun j => Th_eq (r := r) (Λ := Λ) (t := t) o j (c.τ j ^ 2 * ∑ u, r.a.e j u) (H j) (H' j)) ▸ this⟩
section
variable {o : BoxSides c.b (Fin n)} {N : ℕ → ℕ} {T : Mat π.o.O (c.Gx.mul o.ix) (c.Gx.mul r.o.ix)} {U : Mat π.o.O (c.Gx.mul r.o.ix) (c.Gx.mul o.ix)} {H H' : ∀ j, c.Gx.ι j → PS n (π.o.O j)}
  {A₀ : ∀ j, Matrix (N₀ j r) (N₀ j r) K} (lv : ∀ᶠ j in c.UU, IntertwinerLevel j (N j) (o.e j) r Λ t (T j) (U j) (H j) (H' j) (A₀ j))
  (qH : π.w.S.AsymptoticMatrixCondition (ι := Kx r o) (κ := Kx r o) fun j => o1 _ _ (dg (o.e j) (H j))) (qT : π.w.S.AsymptoticMatrixCondition (ι := r.I) (κ := Kx r o) fun j => o1 _ _ (T j))
include lv qT
theorem valT (qΘ : π.w.S.AsymptoticMatrixCondition (ι := Λ.I _) (κ := Kx r o) fun j => NodeToDiscLevelMatrix r Λ t j (N j) (o.e j) (H j) (H' j)) {u : X₁ e} {y y'} (v : c.bk.Val r.Ψ u y) (v' : Λ.Val u y')
    (X : ∀ᶠ j in c.UU, ∀ u, e.e j (Sum.inr u) ≤ r.a.e j u) : π.w.S.op (ι := Λ.I _) (κ := Kx r o) (fun j => NodeToDiscLevelMatrix r Λ t j (N j) (o.e j) (H j) (H' j)) y' =
      π.w.S.op (ι := r.I) (κ := Kx r o) (fun j => o1 _ _ (T j)) (π.w.D.red y) :=
  val_eq' v v' qT qΘ ((lv.and X).mono fun _ h s m => ⟨(h.1.span h.2 s m).1, Submodule.span_mono (fun _ k => k) (h.1.span h.2 s m).2⟩)
include qH in
theorem finT {a θ y} (is : z.IsSheetwiseShift r.o a (M := one c.b) 1 θ) (ρ : ℕ → (Ax → ℕ) → GG Name) (g : gk c.S (ι := r.I) (fun _ a => boxExponentOnSubset W a.2.2) 1 y = y) :
    dist (om π.w.S (ι := Kx r o) (κ := Kx r o) (fun j => ProductIndexPermutation (fun σ => rE (z.tr a j σ)) _ _) (gk _ (ι := Kx r o) (fun _ a => boxExponentOnSubset W a.2.2) ρ
      (π.w.S.op (ι := r.I) (κ := Kx r o) (fun j => o1 _ _ (T j)) (π.w.D.red y)))) (π.w.S.op (ι := r.I) (κ := Kx r o) (fun j => o1 _ _ (T j)) (π.w.D.red y)) ≤
      dist (c.S.op (ι := r.I) (κ := r.I) (fun j => bg _ fun i i' => .of fun u v => θ j (i, u) (i', v)) (gk c.S (ι := r.I) (fun _ a => boxExponentOnSubset W a.2.2) ρ y)) y := by
  refine fin_le' (ι := r.I) (κ := Kx r o) _ qH qT (a := fun _ a => boxExponentOnSubset W a.2.2) (a' := fun _ a => boxExponentOnSubset W a.2.2) (.of_forall fun _ _ _ h => by rw [o1_ne h]) g (A₀ := fun j => o1 _ _ (A₀ j)) ?_
  filter_upwards [lv, is] with j h k
  have a := h.a₁ (ExponentBox₅ (r.a.e j)) (ρ := fun σ => rE (z.tr a j σ)) (θ := fun i i' => .of fun u v => θ j (i, u) (i', v)) (blk_eq k.2)
  exact ⟨h.a₀ _ _, a⟩
end
include O I sa L R At al in
theorem core (X : Λ.SidesAgreeExceptOrderOne e fun _ => False)
    {u : X₁ e} {y y'} (v : c.bk.Val r.Ψ u y) (v' : Λ.Val u y') {a θ} (is : z.IsSheetwiseShift r.o a (M := one c.b) 1 θ) (ρ : ℕ → (Ax → ℕ) → GG Name) (g : gk c.S (ι := r.I) (fun _ a => boxExponentOnSubset W a.2.2) 1 y = y) :
    dist (om _ (PΛ Λ fun j σ => z.tr a j ((c.eG j).symm (t j * σ))) (gk _ (ι := Λ.I _) (fun _ a => boxExponentOnSubset W a.2.2) ρ y')) y' ≤
      dist (c.S.op (ι := r.I) (κ := r.I) (fun j => bg _ fun i i' => .of fun u v => θ j (i, u) (i', v)) (gk c.S (ι := r.I) (fun _ a => boxExponentOnSubset W a.2.2) ρ y)) y := by
  obtain ⟨o, s₁, s₂, ho, T, U, H, H', A₀, lv⟩ := exists_eventually_intertwinerLevel O I L At al
  obtain ⟨qH, qT, qΘ⟩ := qis sa R At s₁ s₂ ho lv
  have hY := valT lv qT qΘ v v' (by filter_upwards [X.2, sa, r.side.2] with j X a b u using ((X.1 u).symm.trans ((a u).trans (b u).symm)).le)
  have := finT lv qH qT is ρ g
  rw [← hY] at this
  exact (itw (ι := Λ.I (F₁ c)) (κ := Kx r o) _ _ qΘ (.of_forall fun j => supp a) y').ge.trans this
end Dd

end TranscendenceDegreeOne.E
