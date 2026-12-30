import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.ProductFormula
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.LatticeCorrespondence
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.Pullback
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.Pairing
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.TrivialModuleCorrespondence
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.HyperplaneChart
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.DualThetaLift.BlockSchwartzKernel
open Matrix Ch ArtinAllFields.Cx Lc Topology Function
open Kron (IsTest IsDist sumVec actVx actRat pt aff)
open Kron.AffineCocycles hiding split pull Normal ad
attribute [-simp] coe_units_inv
variable {p n : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K} {S : Set (Pl K)}
  {b : Bool} {t τ s s' : Kron.Rat K (Fin n)}
open Module (finrank)

theorem mem_lift' {F : CoordSubspace K n} {z} : z ∈ AmalgamFibre.lift b F ↔ Fin.init z ∈ F ∧ (b → z (.last n) = 0) := and_congr .rfl (by cases b <;> simp [mem_endSub])
theorem mem_lift {F : CoordSubspace K n} {z} : z ∈ AmalgamFibre.lift b F ↔ Fin.init z ∈ F ∧ z (.last n) ∈ (if b then ⊥ else ⊤ : Submodule K K) :=
  mem_lift'.trans (and_congr .rfl (by cases b; exacts [⟨fun _ => trivial, fun _ => nofun⟩, ⟨(· rfl), fun h _ => h⟩]))

theorem finrank_lift (F : CoordSubspace K n) : finrank K (AmalgamFibre.lift b F) = finrank K F + if b then 0 else 1 := by
  let e : AmalgamFibre.lift b F ≃ₗ[K] F × (if b then ⊥ else ⊤ : Submodule K K) :=
    { toFun z := (⟨_, (mem_lift.1 z.2).1⟩, ⟨_, (mem_lift.1 z.2).2⟩), map_add' _ _ := rfl, map_smul' _ _ := rfl
      invFun z := ⟨Fin.snoc z.1.1 z.2.1, mem_lift.2 (by rw [Fin.init_snoc, Fin.snoc_last]; exact ⟨z.1.2, z.2.2⟩)⟩
      left_inv _ := by simp, right_inv _ := by simp }
  rw [e.finrank_eq, Module.finrank_prod, add_right_inj]
  cases b; exacts [(finrank_top K K).trans (Module.finrank_self K), finrank_bot K K]

theorem homVertex_pairUp_high (x : FibreVertex₂ K n × AmalgamFibre.AmalgamVertex n K) : (homVertex (pairUp (x.1, x.2.high t)), 0) = recenteredHomVertex t 0 (toBig x) := by
  rw [recenteredHomVertex_eq]
  refine Prod.ext (Prod.ext rfl (Submodule.ext fun l => ?_)) (by simp)
  obtain ⟨l, w, rfl⟩ := exists_sumVec (rows n) l
  have mem {b F z} : RankOneMeasure.toMat (sumVec (rows n) (l, w)) *ᵥ z ∈ AmalgamFibre.lift b F ↔ RankOneMeasure.toMat l *ᵥ z ∈ F ∧ (b → w ⬝ᵥ z = 0) := by
    refine mem_lift'.trans (and_congr (iff_of_eq (congrArg _ (funext fun i => ?_))) ?_) <;> cases b <;> simp [Fin.init, mulVec, RankOneMeasure.toMat, sumVec]
  rw [mem_sumSub, RankOneMeasure.mem_homVertex, RankOneMeasure.mem_homVertex]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key (b : Bool) (G F : CoordSubspace K n) (m) (i) (a : (G, i) ∈ x.1.fl) (e : i = finrank K F + if b then 0 else 1) (k) (z hz) :=
      mem.1 (h (G, AmalgamFibre.lift b F) ⟨by rwa [e, ← finrank_lift] at a, .inr (.inr ⟨b, F, m, rfl, k⟩)⟩ z hz)
    refine ⟨?_, fun F m k z hz => (key true F.1 F.2 m.2 _ m.1 rfl k z hz).2 rfl⟩
    rintro ⟨G, F⟩ ⟨⟨⟨G', i⟩, a, e⟩, m⟩ z hz
    obtain ⟨rfl, e'⟩ : G' = G ∧ (if i ≤ x.2.k then i else i - 1) = finrank K F := Prod.ext_iff.1 e
    split_ifs at e'
    exacts [(key true _ F m i a e' (by simp; omega) z hz).1, (key false _ F m i a (by simp; omega) (by simp; omega) z hz).1]
  rintro ⟨G, F⟩ ⟨a, m⟩ z hz
  obtain ⟨b, F, m', rfl, k⟩ : F ∈ (x.2.high t).fl := by
    obtain rfl | rfl | m : F = ⊥ ∨ F = ⊤ ∨ _ := m
    · exact ⟨true, ⊥, .inl rfl, by ext; simp [mem_lift', funext_iff, Fin.forall_fin_succ', Fin.init], by simp⟩
    · exact ⟨false, ⊤, .inr (.inl rfl), by simp [AmalgamFibre.lift], by simp [Fin.is_le]⟩
    · exact m
  replace a : (G, finrank K F + if b then 0 else 1) ∈ x.1.fl := finrank_lift F ▸ a
  refine mem.2 ⟨h.1 (G, F) ⟨⟨_, a, Prod.ext rfl ?_⟩, m'⟩ z hz, by rintro rfl; exact h.2 (G, F) ⟨a, m'⟩ k z hz⟩
  cases b; exacts [if_neg (Nat.not_le.2 (Nat.lt_succ_of_le k)), if_pos k]

theorem cols_rad_mul_levi_mul_rad (w v : Fin n → Af K) (m) : PullbackLattices.cols (rad false w * levi m * rad true v) = stack (m.1.val, w ᵥ* m.1.val) := by
  rw [PullbackLattices.cols_rad, PullbackLattices.cols_levi]
  refine Matrix.ext fun i k => ?_
  cases i using Fin.lastCases <;> simp [stack_c, stack_l, Matrix.mul_apply, PullbackLattices.cols, vecMul, dotProduct]

theorem stack_congr {y y' : MatrixRowPair n K} : idem S • stack y = idem S • stack y' ↔ idem S • y.1 = idem S • y'.1 ∧ idem S • y.2 = idem S • y'.2 := by
  simp [← Matrix.ext_iff, funext_iff, Fin.forall_fin_succ', stack_c, stack_l]

theorem inv_of_begins {v u w y m} {a₁ : GA K n} (h : Begins S (rad false v * levi m * rad true u) (stack (y, w) * a₁.val)) : y ∈ invOn n S := by
  have : stack (y, w) * a₁.val = stack (y * a₁.val, w ᵥ* a₁.val) := Matrix.ext fun i k => by
    cases i using Fin.lastCases <;> simp [stack_c, stack_l, Matrix.mul_apply, vecMul, dotProduct]
  rw [PullbackLattices.begins_iff, cols_rad_mul_levi_mul_rad, this, stack_congr] at h
  exact (invOn_mul 1 a₁).1 (by simpa using (mem_invOn_and_onS_eq_part h.1.symm).1)

theorem into_levi {a} {a₁ : GA K n} {y w} : PullbackLattices.Into S (levi a) (stack (y, w)) a₁ ↔
    IntOff S (a.1⁻¹.val * y * a₁.val) ∧ IntOff S (a.2⁻¹.val * replicateRow (Fin 1) w * a₁.val) := by
  rw [PullbackLattices.Into, ← map_inv, Fin.forall_fin_succ']
  simp [IntOff, Matrix.mul_apply, Fin.sum_univ_castSucc (n := n), stack_c, stack_l, -map_inv]

variable (X t) in
def st : MatrixRowPair n K ≃ₜ Mat K n (n + 1) := (ch X t 0).trans un.symm
theorem st_eq (y) : st X t y = stack (y.1, y.2 - shift X t 0 y.1) := by rw [st, Homeomorph.trans_apply, ch_eq_un_stack_sub_shift, Homeomorph.symm_apply_apply]

variable [Fact p.Prime] [Algebra ℤ_[p] R] (κ : X.KroneckerData R) {a : GA K n × GA K 1}

theorem ker_high (r : List (FibreVertex₂ K n × AmalgamFibre.AmalgamVertex n K)) (U) :
    kernel κ _ _ ((r.map (Prod.map id (AmalgamFibre.AmalgamVertex.high t))).map pairUp) (st X t '' U) = kerAt κ t 0 (r.map toBig) U := by
  simp only [kerAt_eq, kernel, List.map_map]
  exact congrArg₂ _ (List.map_congr_left fun x _ => homVertex_pairUp_high x) ((un.image_eq_preimage_symm _).symm.trans (Set.image_image ..))

theorem integ_high [NeZero n] (lev : IsLev p S) {s} (ok : AmalgamFibre.Ok X S a .univ s) {x₀} (m : x₀ ∈ s) {r : List (FibreVertex₂ K n × AmalgamFibre.AmalgamVertex n K)}
    (o : (fib K n (n + 1)).ok (r.map Prod.fst)) (le : r.map Prod.snd ⊆ s) {A : Mat K n (n + 1) → W} {B : MatrixRowPair n K → W} (hA : IsSch .univ A) (hB : IsSch .univ B)
    (zero : ∀ y : MatrixRowPair n K, y.1 ∉ invOn n S → A (st X x₀.t y) = 0 ∧ B y = 0)
    (e : ∀ y, (∀ x ∈ s, (X.emb (AmalgamFibre.mat (x.t - x₀.t))).val * st X x.t y = st X x₀.t y) → A (st X x₀.t y) = B y) :
    integ (kernel κ _ _ ((r.map (Prod.map id (AmalgamFibre.AmalgamVertex.high x₀.t))).map pairUp)) A =
      if Allowed ((r.map toBig).map Prod.snd) then integ (bigKer κ (r.map toBig)) B else 0 := by
  rw [← integ_image (st X x₀.t).surjective]
  simp only [ker_high]
  replace hA : IsSch .univ _ := hA.precomp (st X x₀.t).isClosedEmbedding
  have c := κ.cocycle (Fin (n + 1) × Fin n)
  have al {χ : Kˣ →* R} : (aff _ X.P χ).allowed ((r.map toBig).map (recenteredHomVertex x₀.t 0)) := by
    simp only [aff, List.forall_mem_map, ← homVertex_pairUp_high]; simp [Kron.along]
  have van {C : MatrixRowPair n K → W} (hC : IsSch .univ C) (h : ∀ y, ∀ x ∈ r, ch X x₀.t 0 y ∈ (aff _ X.P (1 : Kˣ →* R)).supp ((r.map toBig).map (recenteredHomVertex x₀.t 0)) → C y = 0) :
      integ (kerAt κ x₀.t 0 (r.map toBig)) C = 0 := integ_eq_zero hC fun U u sp => by
    obtain - | ⟨x, r⟩ := r
    · exact congrFun c.nil _
    exact (kerAt_eq κ).trans (c.supp _ _ al (img u _) (Set.disjoint_left.2 (by rintro _ ⟨y, m, rfl⟩ k; exact sp m (h y x (.head _) k))))
  by_cases bd : (fib K n n).bd ((r.map toBig).map (·.1.1))
  · have z (y : MatrixRowPair n K) (h : y.1 ∈ (X.site n n R).supp ((r.map toBig).map (pairUp ·.1))) := zero y fun i =>
      not_bd (R := R) (X := X) (r := (r.map toBig).map Prod.fst) lev i (by rwa [List.map_map]) (by rwa [List.map_map])
    exact (van hA fun y x m k => (z y (supp_big k (List.mem_map_of_mem m)).1).1).trans (ite_eq_right_iff.2 fun a => integ_eq_zero hB fun U u sp =>
      (isCocycle_bigKer κ).supp _ _ a u (Set.disjoint_left.2 fun y m k => sp m (z y k.2).2)).symm
  have en (b) (h : AmalgamFibre.AtEnd b s) := (atEnd_toBig b o fun x m => h x (le m)).resolve_left bd
  have no : ¬ (AmalgamFibre.AtEnd true s ∧ AmalgamFibre.AtEnd false s) := fun k => NeZero.ne n (congrArg Fin.val ((k.1 _ m).symm.trans (k.2 _ m)))
  let z : ShearedFramedSubspace n K := (⟨1, if AmalgamFibre.AtEnd true s then ⊥ else ⊤, 0⟩, x₀.t)
  have all : Allowed (z :: (r.map toBig).map Prod.snd) := by
    have en (b) (h : AmalgamFibre.AtEnd b s) : AtEnd b (z :: (r.map toBig).map Prod.snd) :=
      List.forall_mem_cons.2 ⟨by cases b; exacts [if_neg fun k => no ⟨k, h⟩, if_pos h], en b h⟩
    have : ∀ x ∈ z :: (r.map toBig).map Prod.snd, x.1.τ = 0 ∧ ∃ y ∈ s, x.2 = y.t := by
      simp only [List.forall_mem_cons, List.forall_mem_map]; exact ⟨⟨rfl, _, m, rfl⟩, fun x m => ⟨rfl, _, le (List.mem_map_of_mem m), rfl⟩⟩
    intro x i y j
    obtain ⟨e1, x', i, e2⟩ := this x i
    obtain ⟨e3, y', j, e4⟩ := this y j
    simp only [e1, e2, e3, e4, and_true]
    exact ((ok _ i).2.2 _ j).2.imp (.imp_right (en _)) (.imp_right (en _))
  have ds : IsDist .univ (kerAt κ x₀.t 0 (r.map toBig)) := ((c.dist _ al).image _ (Set.mapsTo_univ _ _)).congr fun _ _ => kerAt_eq κ
  rw [if_pos (all.anti (List.subset_cons_self ..)), integ_congr hB fun U u _ => bigKer_eq κ all u, ← sub_eq_zero]
  refine (integ_sub ds hA hB).symm.trans (van (hA.minus hB) fun y v hv k => sub_eq_zero.2 (e y fun x i => ?_))
  have dif := ((ok _ i).2.2 _ m).2
  by_cases! h : ∃ b, AmalgamFibre.AtEnd b s
  · obtain ⟨b, h⟩ := h
    have D : Dir b (x.t - x₀.t) := by
      cases b; exacts [sub_eq_zero.2 (dif.1.resolve_right fun k => no ⟨k, h⟩), sub_eq_zero.2 (dif.2.resolve_right fun k => no ⟨h, k⟩)]
    have z := (supp_big k (List.mem_map_of_mem hv)).2 b (en b h)
    have : y.2 - shift X x₀.t 0 y.1 = pt X.P (x.t - x₀.t) ᵥ* y.1 + (y.2 - shift X x.t 0 y.1) := by simp only [shift, Kron.pt_sub, sub_vecMul]; abel
    rw [toBig, this, smul_add, ← smul_vecMul, D.pt, zero_vecMul, zero_add] at z
    rw [st_eq, st_eq, D.stack z, this]
  · simp [Prod.ext (dif.1.resolve_right (h _)) (dif.2.resolve_right (h _)), mat_zero]

variable {H : Hyp n R X S} {f : GA K n → H.W} {φ : (Fin n → Af K) → R}

theorem mem_tens (hf : f ∈ H.atLat a) (hφ : ParabolicAmalgam.IsSchwartzOnS S φ) (w) : (fun z => φ (w + z.2) • f z.1) ∈ ParabolicAmalgam.tens a H :=
  Submodule.subset_span ⟨f, hf, _, ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.2 (hφ.shift w), rfl⟩

set_option maxHeartbeats 600000 in
theorem thetaKer_chart (h : H.Ok 1) (hf : f ∈ H.atLat a) (hφ : ParabolicAmalgam.IsSchwartzOnS S φ) {w} (hw : IntOff S (a.2⁻¹.val * replicateRow (Fin 1) w * a.1.val)) (a₁) (y : MatrixRowPair n K) :
    thetaKer (R := R) X S (AmalgamFibre.chart (R := R) X S 1 a fun z => φ (w + z.2) • f z.1) (a₁, stack (y.1, y.2 - w ᵥ* y.1)) =
      quotientKernelSection X S a φ (a₁, y) • X.zetaKernel (R := R) S (cong p K n) stdTest 1 f (a₁, y.1) := by
  rw [lattice_zker_eq_zsec_mul_ori_smul h.lev isClassFn_one hf, quotientKernelSection, zsec_mk_eq_ite isClassFn_one]
  by_cases inv : y.1 ∈ invOn n S; swap
  · refine Eq.trans (b := 0) (by_contra fun ne => ?_) (by simp [inv])
    obtain ⟨x, bg, ne⟩ := PullbackLattices.of_thetaKer_ne ne
    obtain ⟨-, v, m, ⟨u, e⟩, -⟩ := ParabolicAmalgam.chart_ne ne
    exact inv (inv_of_begins (PullbackLattices.of_part bg e.symm))
  have onS' : idem S • (onS S y.1).val = idem S • y.1 := by simp [val_onS h.lev inv, smul_smul]
  obtain ⟨x, m, e⟩ : ∃ x, (levi a)⁻¹ * x ∈ lat p _ S ∧ part S x = part S (rad false (slope S y - w) * levi (onS S y.1 * a₁, 1) * rad true 0) := by
    generalize rad false (slope S y - w) * levi (onS S y.1 * a₁, 1) * rad true 0 = g
    exact ⟨_, PullbackLattices.mix_mem g _, by simp [mix_eq, part_part]⟩
  have bg : Begins S x (stack (y.1, y.2 - w ᵥ* y.1) * a₁.val) := by
    refine PullbackLattices.of_part (PullbackLattices.right (a := rad false (slope S y - w) * levi (onS S y.1, 1) * rad true 0) ?_ a₁) (e.trans (congrArg _ ?_))
    · rw [PullbackLattices.begins_iff, cols_rad_mul_levi_mul_rad, stack_congr]
      simp [onS', slope, sub_vecMul, smul_sub, ← vecMul_smul]
    · simp [mul_assoc, ← map_mul]
  have cls := QuotientGroup.eq.2 m
  rw [PullbackLattices.thetaKer_eq, finsum_eq_single _ (levi a : _ ⧸ lat p _ S) fun x => not_imp_comm.1 fun k => by
      obtain ⟨x, rfl, -, -, k⟩ := PullbackLattices.exists_begins_of_tm_ne_zero k; exact (QuotientGroup.eq.2 (ParabolicAmalgam.chart_ne k).1).symm,
    PullbackLattices.tm_eq_ite_of_begins h.lev (ParabolicAmalgam.chart_mem h (mem_tens hf hφ w)) bg cls.symm, ParabolicAmalgam.chart_eq h.lev.wild (mem_tens hf hφ w) ⟨_, e⟩, if_pos m,
    ← PullbackLattices.into_congr cls rfl, into_levi, stdTest_off]
  by_cases i : IntOff S (a.1⁻¹.val * y.1 * a₁.val); swap
  · simp [i]
  have : IntOff S (a.2⁻¹.val * replicateRow (Fin 1) (y.2 - w ᵥ* y.1) * a₁.val) ↔ IntOff S (a.2⁻¹.val * replicateRow (Fin 1) y.2 * (a₁ : AdelicLatticeSpace p n S).out.val) := by
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (lat p n S) a₁
    rw [e, ← PullbackLattices.mul_mul, intOff_right u.2, ← (hw.mul i).add_iff, ← Matrix.mul_assoc, ← Matrix.add_mul, Matrix.mul_assoc _ a.1.val, Units.mul_inv_cancel_left,
      Matrix.mul_assoc _ _ y.1, ← Matrix.mul_add, ← replicateRow_vecMul, ← replicateRow_add, add_sub_cancel]
  simp only [this, i, inv, true_and, if_true, Pi.one_apply, one_mul, add_sub_cancel, smul_smul]
  split_ifs; swap
  · simp
  have key : PullbackLattices.ec R X a₁⁻¹ ^ (n + 1) * PullbackLattices.ec R X x ^ n * (ParabolicAmalgam.fac (R := R) X S 1 (onS S y.1 * a₁, 1)).1 =
      eps p X.P R (X.cls (onS S y.1)) * X.orientationGenerator R a₁ (onS S y.1 * a₁) := by
    rw [← PullbackLattices.ec_part_eq_of_isLev h.lev x, e, PullbackLattices.ec_part_eq_of_isLev h.lev]
    simp only [PullbackLattices.ec, MonoidHom.comp_apply, Units.coeHom_apply, Side.orientationGenerator, ← Units.val_pow_eq_pow_val, ← Units.val_mul, Units.val_inj]
    simp [ParabolicAmalgam.fac_apply, cls_levi, mul_pow, pow_succ]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]; abel
  exact congrArg (· • _) (by linear_combination φ (slope S y) * key)

end ArtinAllFields.Zeta.DualThetaLift.BlockSchwartzKernel
