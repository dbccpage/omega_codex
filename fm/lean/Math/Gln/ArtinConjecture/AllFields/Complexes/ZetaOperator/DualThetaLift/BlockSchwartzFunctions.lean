import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.Basic
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.KroneckerKernel
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.DirectSum
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Blocks
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.DualThetaLift.BlockSchwartzKernel
open Matrix Ch ArtinAllFields.Cx Lc Topology Function
open Kron (IsTest IsDist sumVec actVx actRat pt aff)
open Kron.AffineCocycles hiding split pull Normal ad
attribute [-simp] coe_units_inv
variable {p n : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K} {S : Set (Pl K)}
  {b : Bool} {t τ s s' : Kron.Rat K (Fin n)}

section
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [T2Space Z] {O} {F : Z × Y → W} {μ : Set Y → R}

theorem isSchwartz_slice₃ (h : IsSch O F) (z) : IsSch .univ fun y => F (z, y) :=
  ⟨h.smooth.comp_continuous (.prodMk_right z), .intro (IsCompact.image h.compact continuous_snd) fun y k =>
    image_eq_zero_of_notMem_tsupport fun m => k ⟨_, m, rfl⟩, Set.subset_univ _⟩

theorem isSchwartz_curry₃ (h : IsSch O F) : IsSch .univ (curry F) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_, .intro (IsCompact.image h.compact continuous_fst) fun z k => funext fun y =>
    image_eq_zero_of_notMem_tsupport (f := F) fun m => k ⟨_, m, rfl⟩, Set.subset_univ _⟩
  filter_upwards [(IsCompact.image h.compact continuous_snd).eventually_forall_of_forall_eventually (x₀ := z) (P := fun x y => F (x, y) - F (z, y) = 0)
    fun y _ => ((h.smooth.sub ((isSchwartz_slice₃ h z).smooth.comp_continuous continuous_snd)).isOpen_fiber 0).mem_nhds (sub_self _)] with x hx
  funext y
  by_contra ne
  have (x : Z) : F (x, y) = 0 := image_eq_zero_of_notMem_tsupport fun m => ne (sub_eq_zero.1 (hx y ⟨_, m, rfl⟩))
  simp [this] at ne

theorem isSchwartz_integ₂ (h : IsSch O F) (e : μ ∅ = 0) : IsSch .univ fun z => integ μ fun y => F (z, y) := (isSchwartz_curry₃ h).comp (integ μ) (integ_zero e)

theorem box_induction (h : IsSch .univ F) {P : (Z × Y → W) → Prop} (add : ∀ f g, IsSch .univ f → IsSch .univ g → P f → P g → P fun z => f z + g z)
    (box : ∀ U V w, IsTest .univ U → IsTest .univ V → P ((U ×ˢ V).indicator fun _ => w)) : P F := by
  let Q (f) := IsSch .univ f ∧ P f
  have bx (U V w) (u : IsTest .univ U) (v : IsTest .univ V) : Q ((U ×ˢ V).indicator fun _ => w) := ⟨.ite (u.prod v).univ w, box U V w u v⟩
  have z : Q fun _ => 0 := by simpa using bx ∅ ∅ 0 .empty .empty
  have ad {f g} (a : Q f) (b : Q g) : Q (f + g) := ⟨a.1.add b.1, add _ _ a.1 b.1 a.2 b.2⟩
  refine ((isSchwartz_curry₃ h).induction (P := fun f => Q (uncurry f)) z (fun _ _ => ad) fun U x u => ?_).2
  refine (isSchwartz_slice₃ h x).induction (P := fun f => Q (uncurry fun z => if z ∈ U then f else 0)) ?_ (fun f g a b => ?_) fun V y v => ?_
  · simp only [ite_self]; exact z
  · convert ad a b using 1; ext ⟨z, y⟩; by_cases k : z ∈ U <;> simp [k]
  · convert bx U V (F (x, y)) u v using 1; ext ⟨z, y⟩; by_cases k : z ∈ U <;> by_cases l : y ∈ V <;> simp [k, l]

theorem integ_ind (e : μ ∅ = 0) (U : Set Y) (w : W) : integ μ (U.indicator fun _ => w) = μ U • w := integ_ite e U w
end

def Dir (b : Bool) (s : Kron.Rat K (Fin n)) : Prop := (if b then s.2 else s.1) = 0

theorem Dir.mat (h : Dir b s) : AmalgamFibre.mat s = rad b (s.2 - s.1) := by cases b <;> simp_all [Dir, AmalgamFibre.mat]
theorem Dir.mul (h : Dir b s) (k : Dir b s') : AmalgamFibre.mat s * AmalgamFibre.mat s' = AmalgamFibre.mat (s + s') := by
  cases b <;> simp_all [Dir, AmalgamFibre.mat, ← rad_add, add_comm]
theorem Dir.pt (h : Dir b s) : idem (if b then X.Pᶜ else X.P) • pt X.P s = 0 := by
  funext i; cases b <;> simp_all [Dir, Kron.pt_x, Kron.pt_l]
theorem mat_zero : AmalgamFibre.mat (0 : Kron.Rat K (Fin n)) = 1 := by simp [AmalgamFibre.mat]

theorem val_onW (m : GeneralLinearOver K n × GeneralLinearOver K 1) : (AmalgamFibre.onW m).val = m.2.val 0 0 • m.1⁻¹.valᵀ := by rw [← det_fin_one m.2.val]; rfl
theorem onRat_eq (m : GeneralLinearOver K n × GeneralLinearOver K 1) : AmalgamFibre.onRat m s = actRat (AmalgamFibre.onW m) s := rfl
theorem homSpaceRep_apply {a c} (γ : GeneralLinearOver K a × GeneralLinearOver K c) (i j) : (homSpaceRep γ).val i j = γ.2.val i.1 j.1 * γ.1⁻¹.val j.2 i.2 := rfl

theorem levi_mat (m : GeneralLinearOver K n × GeneralLinearOver K 1) : levi m * AmalgamFibre.mat s = AmalgamFibre.mat (AmalgamFibre.onRat m s) * levi m := by
  rw [AmalgamFibre.mat, ← mul_assoc, Blk.levi_rad, mul_assoc, Blk.levi_rad, ← mul_assoc, AmalgamFibre.mat, onRat_eq, actRat, ← map_inv, val_onW, val_onW]
  simp [Blk.val_ad, ← mulVec_transpose, mulVec_neg]

theorem homSpaceRep_levi (γ : GeneralLinearOver K n) (m) : homSpaceRep (γ, levi m) = Kron.directSumGL (rows n) (homSpaceRep (γ, m.1)) (AmalgamFibre.onW (γ, m.2)) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [homSpaceRep_apply, directSumGL_val, val_onW]

theorem rad_mulVec (w : Fin n → K) (x y) : (homSpaceRep (1, rad b w)).val *ᵥ sumVec (rows n) (x, y) =
    sumVec (rows n) (x + if b then fun i : Fin n × Fin n => w i.1 * y i.2 else 0, (if b then 0 else fun k => ∑ i, w i * x (i, k)) + y) := by
  ext ⟨i, k⟩
  cases b <;> cases i using Fin.lastCases <;> simp [mulVec, dotProduct, homSpaceRep_apply, Fintype.sum_prod_type, one_apply, Fin.sum_univ_castSucc, sumVec]

theorem rad_inv (w : Fin n → K) : (homSpaceRep ((1 : GeneralLinearOver K n), rad b w))⁻¹ = homSpaceRep (1, rad b (-w)) := by rw [← map_inv, rad_neg]; rfl

theorem Dir.fix (h : Dir b s) (k : Dir b s') : actRat (homSpaceRep (1, AmalgamFibre.mat s)) (sumRat (rows n) 0 s') = sumRat (rows n) 0 s' := by
  have tr (w : Fin n → K) : (homSpaceRep ((1 : GeneralLinearOver K n), rad b w)).valᵀ = (homSpaceRep (1, rad (!b) w)).val := by
    ext ⟨i, k⟩ ⟨j, l⟩
    cases b <;> cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [homSpaceRep_apply, one_apply, eq_comm]
  simp only [h.mat, actRat, rad_inv, ← mulVec_transpose, tr, sumRat, rad_mulVec]
  cases b <;> simp [Dir] at k <;> simp [k, ← Pi.zero_def]

theorem Dir.fix_sub (h : Dir b s) (F) : (sumSub (rows n) F (if b then ⊥ else ⊤)).map (homSpaceRep (1, AmalgamFibre.mat s)).val.mulVecLin =
    sumSub (rows n) F (if b then ⊥ else ⊤) := by
  ext z
  obtain ⟨x, y, rfl⟩ := exists_sumVec (rows n) z
  rw [Kron.mem_map_gl, h.mat, rad_inv, rad_mulVec, mem_sumSub, mem_sumSub]
  cases b <;> simp +contextual [← Pi.zero_def]

theorem stack_c (y : MatrixRowPair n K) (i k : Fin n) : stack y i.castSucc k = y.1 i k := congrFun (Fin.lastCases_castSucc (motive := fun _ => Fin n → Af K) i) k
theorem stack_l (y : MatrixRowPair n K) (k : Fin n) : stack y (.last n) k = y.2 k := congrFun (Fin.lastCases_last (motive := fun _ => Fin n → Af K)) k

theorem Dir.stack (h : Dir b s) {y w} (z : idem (if b then X.Pᶜ else X.P) • w = 0) :
    (X.emb (AmalgamFibre.mat s)).val * stack (y, w) = stack (y, Kron.pt X.P s ᵥ* y + w) := by
  refine Matrix.ext fun i k => ArtinSoluble.Z.K.Ad.ev_ext fun v => ?_
  replace z := congrArg (fun w => ev v (w k)) z
  rw [RingHom.map_matrix_mul, map_emb, h.mat, ← rad_neg, Matrix.mul_apply, Fin.sum_univ_castSucc]
  cases b <;> by_cases m : v ∈ X.P <;> simp [Dir, ArtinSoluble.Z.K.Ad.ev_idem, m] at h z <;> cases i using Fin.lastCases <;>
    simp [stack_c, stack_l, *, vecMul, dotProduct, Kron.pt, ArtinSoluble.Z.K.Ad.ev_idem, ev_alg]

theorem allowed_cases [NeZero n] {r : List (ShearedFramedSubspace n K)} (h : Allowed r) : (∀ x ∈ r, ∀ y ∈ r, x.2 = y.2) ∨
    ∃ b, AtEnd b r ∧ ∀ x ∈ r, ∀ y ∈ r, Dir b (x.2 - y.2) ∧ Dir b (x.1.τ - y.1.τ) := by
  by_cases! e : ∃ b, AtEnd b r
  · refine .inr (e.imp fun b e => ⟨e, fun x m y k => ?_⟩)
    have : ¬ (AtEnd true r ∧ AtEnd false r) := fun k => bot_ne_top ((k.1 x m).symm.trans (k.2 x m))
    have := h x m y k
    cases b <;> simp [Dir, sub_eq_zero] <;> tauto
  · exact .inl fun x m y k => Prod.ext ((h x m y k).1.resolve_right (e _)).1 ((h x m y k).2.resolve_right (e _)).1

theorem along {r : List (ShearedFramedSubspace n K)} (h : Allowed r) {x y} (m : x ∈ r) (k : y ∈ r) : x.1.τ - y.1.τ ∈ Kron.along y.1.E :=
  ⟨(h x m y k).1.elim (fun e => by simp [e.2]) fun e => by simp [e y k], (h x m y k).2.elim (fun e => by simp [e.2]) fun e => by simp [e y k]⟩

theorem stable_end {r : List (ShearedFramedSubspace n K)} (h : AtEnd b r) {w} (m : w ∈ Kron.stable X.P (r.map (·.1.E))) : idem (if b then X.Pᶜ else X.P) • w = 0 := by
  refine (Kron.idem_smul_eq_zero _ _).2 fun f => ?_
  cases b
  · exact m.1 f (List.forall_mem_map.2 fun x k => by simp [h x k])
  · exact m.2 f (List.forall_mem_map.2 fun x k => by simp [h x k])

def un {a c : ℕ} : Mat K a c ≃ₜ (Fin c × Fin a → Af K) := (Homeomorph.piCurry (X := Fin c) (Y := Fin a) (Z := Af K)).symm
theorem un_mvMat {a c} (γ : GeneralLinearOver K a × GeneralLinearOver K c) (y) : un (X.mvMat γ y) = Kron.act X.P (homSpaceRep γ) (un y) := congrArg un (RankOneMeasure.toMat_act X γ (un y)).symm
theorem un_stack_eq_sumVec (y : MatrixRowPair n K) : un (stack y) = sumVec (rows n) (un y.1, y.2) := by
  funext ⟨i, k⟩
  change stack y i k = sumVec _ (uncurry y.1, _) _
  cases i using Fin.lastCases <;> simp [stack_c, stack_l, sumVec, uncurry]

variable (X t τ) in
def ch : MatrixRowPair n K ≃ₜ (Fin (n + 1) × Fin n → Af K) :=
  Homeomorph.trans (Y := MatrixRowPair n K) ⟨⟨fun y => (y.1, y.2 - shift X t τ y.1), fun y => (y.1, y.2 + shift X t τ y.1), fun _ => by simp, fun _ => by simp⟩,
    by dsimp only [shift]; fun_prop, by dsimp only [shift]; fun_prop⟩ <| (un.prodCongr (.refl _)).trans
      ((Kron.AffineCocycles.split (rows n)).toHomeomorphOfIsInducing (homeo_split _).isInducing).symm
theorem ch_eq_sumVec (y) : ch X t τ y = sumVec (rows n) (un y.1, y.2 - shift X t τ y.1) := rfl
theorem ch_eq_un_stack_sub_shift (y) : ch X t τ y = un (stack (y.1, y.2 - shift X t τ y.1)) := by rw [un_stack_eq_sumVec, ch_eq_sumVec]

theorem recenteredHomVertex_eq (x : FlagBorelPoint n K (ShearedFramedSubspace n K)) : recenteredHomVertex t τ x = ((homSpaceRep (x.1.1.g, AmalgamFibre.mat (x.2.2 - t) * levi (x.1.2.g, x.2.1.u)),
    sumSub (rows n) (homVertex (pairUp x.1)).2 x.2.1.E), sumRat (rows n) 0 (x.2.1.τ - τ)) := by
  rw [← one_mul x.1.1.g, ← Prod.mk_mul_mk, map_mul, homSpaceRep_levi]; rfl

variable {χ : Kˣ →* R} {r : List (FlagBorelPoint n K (ShearedFramedSubspace n K))}

theorem allowed_map_recenteredHomVertex (h : Allowed (r.map Prod.snd)) : (aff _ X.P χ).allowed (r.map (recenteredHomVertex t τ)) := by
  simp only [aff, List.forall_mem_map, recenteredHomVertex_eq, sub_sumRat, sub_self, sub_sub_sub_cancel_right]
  exact fun x m y k => along_sum _ along_zero (along h (List.mem_map_of_mem m) (List.mem_map_of_mem k))

theorem supp_big {y} (h : ch X t τ y ∈ (aff _ X.P χ).supp (r.map (recenteredHomVertex t τ))) {x} (m : x ∈ r) :
    (∀ F, Shares (r.map (pairUp ·.1)) F → X.Stable .univ F y.1) ∧
      ∀ b, AtEnd b (r.map Prod.snd) → idem (if b then X.Pᶜ else X.P) • (y.2 - shift X t x.2.1.τ y.1) = 0 := by
  have := h _ (List.mem_map_of_mem m)
  simp only [List.map_map, comp_def, recenteredHomVertex_eq] at this
  have := stable_sum _ _ _ _ this
  simp only [split_sub, ch_eq_sumVec, split_sumVec, split_pt, Prod.mk_sub_mk, Kron.pt_zero, sub_zero, Kron.pt_sub, sub_sub, shift, add_add_sub_cancel] at this
  exact ⟨fun F => RankOneMeasure.stable_of X (y := un y.1) (by rw [List.map_map]; exact this.1), fun b e => stable_end e (by rw [List.map_map]; exact this.2)⟩

theorem allowed_map_act {J : Type} [Fintype J] [DecidableEq J] {l} (h : (aff J X.P χ).allowed l) (γ) :
    (aff J X.P χ).allowed (l.map (Prod.map (actVx γ) (actRat γ))) := by
  simp only [aff, List.forall_mem_map, Prod.map, ← Kron.actRat_sub, actVx, Kron.actRat_mem_along]; exact h

end ArtinAllFields.Zeta.DualThetaLift.BlockSchwartzKernel
