import Gln.ArtinConjecture.AllFields.Chains.ScalarSystem
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.RationalPoints.CapProduct
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.Pullback
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.TopClassSign
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.DistributionCochains
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.DirectSum
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.DualThetaLift.RationalPointClass
open Ch ArtinAllFields.Cx Lc Topology
open scoped Matrix
open Blk (ad val_ad)
variable {p n : ℕ} [Fact p.Prime] {K R G I : Type} [Field K] [NumberField K] [CommRing R] [Group G] {X : Side p K} {S : Set (Pl K)}
variable [Algebra ℤ_[p] R] [NeZero n] {a : GA K n × GA K 1} {c : List (Kron.Vx K (Fin n)) → Set (Fin n → Af K) → R}

variable (n R X S) in
def dbl : Sys R (big n R X).ker (FlagBorelPoint n K (ShearedFramedSubspace n K) × Bool) (AdelicLatticeSpace p n S × MatrixRowPair n K → R) :=
  let Φ := (big n R X).cov X S
  ⟨fun g => Prod.map (Φ.act g) id, Φ.ρ, fun r => Φ.sub (r.map Prod.fst), fun r => Φ.null (r.map Prod.fst)⟩

theorem valid_dbl : (dbl n R X S).Valid := by
  have v : ((big n R X).cov X S).Valid := big_system_ok.valid_cov
  unfold dbl
  generalize (big n R X).cov X S = Φ at v
  exact ⟨fun _ => Prod.ext (v.act_one _) rfl, fun _ _ _ => Prod.ext (v.act_mul ..) rfl, fun _ _ e => v.free _ _ (congrArg Prod.fst e), v.lin, v.ρ_one, v.ρ_mul,
    fun _ _ n l => v.sub_anti (by simpa) (List.map_subset _ l), fun _ _ n l => v.null_anti (by simpa) (List.map_subset _ l),
    fun γ _ _ h => by simpa [Function.comp_def] using v.sub_act γ _ _ h, fun γ _ _ h => by simpa [Function.comp_def] using v.null_act γ _ _ h⟩

variable (n R X S) in
theorem isMap_fst : (dbl n R X S).IsMap ((big n R X).cov X S) id (fun x => (id x).1) id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => id, fun _ _ _ _ => id⟩

variable (n S) in
theorem isCocycle_big (κ : X.KroneckerData R) (g) : ((big n R X).cov X S).IsCocycle (boundedZetaFibre n R X S) (·.1.γ) (·.1.1) g fun r => cap X S (κ.c _) (r.map (·, false)) :=
  isCocycle (q := id) (e := (·, false)) (Φ := (big n R X).cov X S)
    ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ h => by rwa [List.map_id'],
      fun _ _ _ _ h => by rwa [List.map_id']⟩ (fun _ _ => rfl) (κ.cocycle _) g

def toDbl (b : Bool) (x : FibreVertex₂ K n × AmalgamFibre.AmalgamVertex n K) : FlagBorelPoint n K (ShearedFramedSubspace n K) × Bool :=
  (((relabel x.2.k x.1, x.2.v), ⟨x.2.u, bif b then x.2.kron.1.2 else rowSub x, 0⟩, x.2.t), b)

theorem move_kron (γ : GeneralLinearOver K n) (x : AmalgamFibre.AmalgamVertex n K) : CoordSubspace.move γ x.kron.1.2 = x.kron.1.2 := by
  rw [Cut.move_eq, AmalgamFibre.AmalgamVertex.kron]; split_ifs <;> simp

variable (X S a) in
def sec : (AdelicLatticeSpace p n S → R) →+ AdelicLatticeSpace p n S × Mat K n n → R :=
  .mk' (fun F z => if k : z ∈ ratPts n X S then zetaCorrespondence₃ X S a.1 1 z * F (X.emb k.choose • z.1) else 0) fun _ _ => by
    ext; simp only [Pi.add_apply]; split_ifs <;> simp [mul_add]

theorem zsec_eq_ite_subLat {la : _ → R} (hl : IsClassFn S la) {z : AdelicLatticeSpace p n S × Mat K n n} {γ} (e : z.2 = (X.emb γ).val) :
    zetaCorrespondence₃ X S a.1 la z = if AmalgamFibre.SubLat S (X.emb γ • z.1).out a.1 then la (X.cls (part Sᶜ ((X.emb γ • z.1).out / a.1))) else 0 := by
  have := QuotientGroup.out_eq' (X.emb γ • z.1)
  generalize (X.emb γ • z.1).out = A at this
  obtain rfl : z = (↑((X.emb γ)⁻¹ * A), (X.emb γ).val) := Prod.ext (eq_inv_smul_iff.2 this.symm) e
  obtain ⟨i, o⟩ := mem_invOn_and_onS_eq_part (S := S) (g := X.emb γ) rfl
  rw [zsec_mk_eq_ite hl, o, ← Units.val_mul, ← Units.val_mul, mul_assoc, mul_inv_cancel_left, ← hl.princ _ γ.det, ← X.cls_emb]
  refine if_congr (and_iff_right i) (congrArg la ?_) rfl
  rw [← congrArg X.cls (part_mul_compl S (X.emb γ)), X.cls.map_mul, ← mul_assoc, div_mul_cancel, mul_comm, ← map_mul, ← map_mul, ← mul_div_assoc, mul_inv_cancel_left]

theorem stdTest_eq_ite_mem_latt (a : GA K n × GA K 1) (w : Fin n → Af K) : (stdTest (idem Sᶜ • (a.2⁻¹.val * Matrix.replicateRow (Fin 1) w * a.1.val)) : R) =
    if w ∈ ParabolicAmalgam.latticeOffS S (ad false a) then 1 else 0 := by
  have this (j) : (a.2⁻¹.val * Matrix.replicateRow (Fin 1) w * a.1.val) 0 j = ((ad false a)⁻¹.val *ᵥ w) j := by
    rw [← map_inv, val_ad]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_right_comm]
  rw [stdTest_off]
  exact if_congr (by simp only [IntOff, Fin.forall_fin_one, this, ParabolicAmalgam.idem_mem, ParabolicAmalgam.mem_latt_iff_inv_mulVec_mem]) rfl rfl

theorem classFn_one : IsClassFn S (1 : (Af K)ˣ → R) := ⟨.const 1, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sec_congr {F F' : AdelicLatticeSpace p n S → R} (h : ∀ m, AmalgamFibre.SubLat S m.out a.1 → F m = F' m) : sec X S a F = sec X S a F' :=
  funext fun z => dite_congr rfl (fun k => by rw [zsec_eq_ite_subLat classFn_one k.choose_spec]; split_ifs with l; exacts [by rw [h _ l], by simp]) fun _ => rfl

theorem sec_class {la : _ → R} (hl : IsClassFn S la) : (sec X S a fun m => la (X.cls (part Sᶜ (m.out / a.1)))) = (ratPts n X S).indicator (zetaCorrespondence₃ X S a.1 la) := by
  ext z
  by_cases k : z ∈ ratPts n X S
  · refine (dif_pos k).trans ?_
    rw [Set.indicator_of_mem k, zsec_eq_ite_subLat classFn_one k.choose_spec, zsec_eq_ite_subLat hl k.choose_spec, Pi.one_apply, boole_mul]
  · exact (dif_neg k).trans (Set.indicator_of_notMem k _).symm

variable (S a c) in
abbrev vl (A : GA K n) := ParabolicAmalgam.latticeIntegral (W := R) S (ad false (A, a.2)) fun s => c (s.map AmalgamFibre.AmalgamVertex.kron)

variable (lev : IsLev p S)
include lev

theorem isCochain_rationalPointValue (h : (kroneckerSite n R X).IsCochain c) {A} (l : AmalgamFibre.SubLat S A a.1) : (AmalgamFibre.cover (R := R) X S 1 a .univ).IsCo (vl S a c A) :=
  (ParabolicAmalgam.isCh_map_kron_of_isCochain h).isCo _ (ParabolicAmalgam.fibGrp_mv_mem_latt_iff lev.wild l) fun _ => rfl

theorem isSection_sec (j) (F : AdelicLatticeSpace p n S → R) : IsSection X.latAct (zetaRepresentation n R X S) (bddOn R ((flat n R X).dom p S)) (zl X S j) (sec X S a F) := by
  refine section_le (isSection_schwartzOn_zsec lev classFn_one a.1 j) (fun γ => funext fun z => dite_congr (propext (rat_mv γ⁻¹ z)) (fun k => ?_) fun _ => rfl)
    fun z e => dite_eq_right_iff.2 fun _ => by rw [e, zero_mul]
  refine congrArg₂ (· * F ·) (congrFun ((isSection_schwartzOn_zsec lev classFn_one a.1 j).inv γ) z) ?_
  have (δ ε) (a : z.2 = (X.emb δ).val) (b : (latticeMatrixPermAction n X S γ⁻¹ z).2 = (X.emb ε).val) : X.emb ε • (latticeMatrixPermAction n X S γ⁻¹ z).1 = X.emb δ • z.1 := by
    rw [latticeMatrixPermAction_apply, a, ← Units.val_mul] at b
    dsimp only at b
    rw [← Units.ext b, latticeMatrixPermAction_apply, mul_smul, inv_smul_smul]
  exact this _ _ k.choose_spec ((rat_mv γ⁻¹ z).2 k).choose_spec

theorem cap_quotientKernelSection (h : (kroneckerSite n R X).IsCochain c) {s φ} (o : AmalgamFibre.Ok X S a .univ s) (i : ParabolicAmalgam.IsSchwartzOnS S φ) {z : AdelicLatticeSpace p n S × Mat K n n} {γ} (e : z.2 = (X.emb γ).val) (r : ℤ) :
    (integ (c ((s.map AmalgamFibre.AmalgamVertex.kron).map (kroneckerVertexAction 0 (γ⁻¹, 1)))) fun y => r • quotientKernelSection X S a φ (z.1, z.2, y)) =
      r • (zetaCorrespondence₃ X S a.1 1 z * vl S a c (X.emb γ • z.1).out s φ) := by
  have sc := i.isSchwartz_onLat (ad false ((X.emb γ • z.1).out, a.2))
  rw [integ_kroneckerVertexAction h (ParabolicAmalgam.kron_allowed o) (sc.const_smul (r • zetaCorrespondence₃ (R := R) X S a.1 1 z)), integ_smul (h.dist _ (ParabolicAmalgam.kron_allowed o)) sc]
  · exact smul_mul_assoc r _ _
  intro w
  have on : onS S z.2 = part S (X.emb γ) := (mem_invOn_and_onS_eq_part (by rw [e])).2
  have h1 : φ (slope S (z.2, w ᵥ* (X.emb γ).val)) = φ w := i.congr <| by
    rw [slope, on, ← map_inv, ← Matrix.vecMul_smul, val_part]
    simp [smul_smul, Matrix.vecMul_smul, -Matrix.coe_units_inv]
  have h2 : eps p X.P R (X.cls (onS S z.2)) = eps p X.P R (princ (AmalgamFibre.onW (γ⁻¹, 1)).det) := by
    rw [on, cls_part, X.cls_emb, show (AmalgamFibre.onW (γ⁻¹, 1)).det = γ.det from Units.ext (by simp [AmalgamFibre.onW, -Matrix.coe_units_inv])]
    simp only [eps, MonoidHom.comp_apply, part_part, Set.inter_eq_left.2 (ParabolicAmalgam.side_le (X := X) lev.wild)]
  rw [Kron.pt_zero, zero_add, act_back, quotientKernelSection]
  dsimp only
  rw [h1, h2, Matrix.replicateRow_vecMul, ← Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, ParabolicAmalgam.onLat,
    ParabolicAmalgam.latt_ad_eq_of_inv_mul_mem_lat lev.wild (a := (X.emb γ * z.1.out, a.2)) (QuotientGroup.eq.1 (by rw [QuotientGroup.out_eq']; exact MulAction.Quotient.coe_smul_out _ (X.emb γ) z.1)) (by simp),
    stdTest_eq_ite_mem_latt (X.emb γ * z.1.out, a.2)]
  split_ifs <;> simp only [smul_eq_mul, zsmul_eq_mul] <;> ring

theorem joint {Γ s f u} (ne : s ≠ []) (m : f ∈ (mirrorCorrespondence R X S a Γ).sub s) (H : ∀ y ∈ u, ∃ x ∈ s, ∃ b, toDbl b x = y) :
    f ∈ (dbl n R X S).sub u ∧ (f ∈ (mirrorCorrespondence R X S a Γ).null s → f ∈ (dbl n R X S).null u) := by
  obtain rfl | z := eq_or_ne f 0
  · simp
  obtain ⟨o, O⟩ : (fib K n (n + 1)).ok (s.map Prod.fst) ∧ AmalgamFibre.Ok X S a .univ (s.map Prod.snd) := by
    by_contra k; exact z ((show (mirrorCorrespondence R X S a Γ).sub s = ⊥ from if_neg k).le m)
  obtain ⟨⟨o', -⟩, sc⟩ := (Dat.mem_sub.1 ((isMap_toBig a lev Γ).sub s ne f m)).resolve_left z
  have all {Z : Type} {g : FlagBorelPoint n K (ShearedFramedSubspace n K) → Z} {P : Z → Prop} (h : ∀ x ∈ s, ∀ b, P (g (toDbl b x).1)) : ∀ y ∈ (u.map Prod.fst).map g, P y :=
    List.forall_mem_map.2 (List.forall_mem_map.2 fun y k => by obtain ⟨x, m, b, rfl⟩ := H y k; exact h x m b)
  have le : (u.map Prod.fst).map (·.1.1) ⊆ (s.map toBig).map (·.1.1) := all fun x m _ => List.mem_map.2 ⟨_, List.mem_map_of_mem m, rfl⟩
  have en (nb : ¬ (fib K n n).bd ((u.map Prod.fst).map (·.1.1))) {b} (e : AmalgamFibre.AtEnd b (s.map Prod.snd)) : AtEnd b ((u.map Prod.fst).map Prod.snd) :=
    all fun x m t => by
      cases t
      · exact (atEnd_toBig b o e).resolve_left (mt (Cut.valid_fib.bd_anti le) nb) _ (List.mem_map_of_mem (List.mem_map_of_mem (f := toBig) m))
      · have := e _ (List.mem_map_of_mem m)
        cases b <;> simp [toDbl, AmalgamFibre.AmalgamVertex.kron, this, AmalgamFibre.endPos, NeZero.ne n]
  refine ⟨(Dat.mem_sub (X := X)).2 (.inr ⟨⟨Cut.valid_fib.admissibleAnti₂ le o', or_iff_not_imp_left.2 fun nb => all fun x m _ => all fun y k _ =>
    ((O _ (List.mem_map_of_mem m)).2.2 _ (List.mem_map_of_mem k)).2.imp (.imp (⟨·, rfl⟩) (en nb)) (.imp (⟨·, rfl⟩) (en nb))⟩, sc⟩),
    fun nu z ⟨nb, ce⟩ => by_contra fun nz => nz (nu z ⟨fun b => nb ?_, sc.sub nz, fun b e => ?_⟩)⟩
  · exact b.imp fun F => .imp (.imp_right fun h => all fun x m _ => ⟨(F, 0), h _ (List.mem_map_of_mem m), rfl⟩)
      (.imp_right fun h => all fun x m _ => ⟨(F, n + 1), h _ (List.mem_map_of_mem m), Prod.ext rfl (if_neg x.2.k.2.not_ge)⟩)
  obtain ⟨y, m, k⟩ := ce b (en nb e)
  revert y
  refine all fun x m _ k => ⟨_, List.mem_map_of_mem m, ?_⟩
  have T : idem (if b then S \ X.P else X.P) = idem (if b then X.Pᶜ else X.P) * idem S := ArtinSoluble.Z.K.Ad.ev_ext fun v => by
    by_cases h : v ∈ X.P
    · cases b <;> simp [ArtinSoluble.Z.K.Ad.ev_idem, h, ParabolicAmalgam.side_le (X := X) lev.wild h]
    · cases b <;> simp [ArtinSoluble.Z.K.Ad.ev_idem, h]
  have i : idem S • z.2.1 = idem S • (onS S z.2.1).val := by rw [val_onS lev (y := z.2.1) (sc.sub nz)]; simp [smul_smul]
  change _ • (z.2.2 - shift X x.2.t 0 z.2.1) = 0 at k
  rw [smul_sub, sub_eq_zero] at k ⊢
  rw [T, slope, mul_comm, mul_smul, ← Matrix.smul_vecMul, k, shift, Kron.pt_zero, add_zero, ← Matrix.smul_vecMul, smul_comm, ← Matrix.vecMul_smul, i]
  simp only [Matrix.vecMul_smul, Matrix.smul_vecMul, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one, smul_smul, mul_comm]

variable (R X a) in
theorem isMap_toDbl (b) : (mirrorCorrespondence R X S a (AmalgamFibre.fibGrp X S a)).IsMap (dbl n R X S) (fun g => ⟨Grp.ofMirror (g.1, g.2.1.1), g.2.2⟩) (toDbl b) id := by
  have H (s : List (FibreVertex₂ K n × AmalgamFibre.AmalgamVertex n K)) : ∀ y ∈ s.map (toDbl b), ∃ x ∈ s, ∃ b, toDbl b x = y := List.forall_mem_map.2 fun x m => ⟨x, m, b, rfl⟩
  refine ⟨fun g x => Prod.ext ?_ rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl,
    fun s n _ m => (joint lev n m (H s)).1, fun s n _ m => (joint lev n m (H s)).2⟩
  have := (isMap_toBig (R := R) a lev _).act g x
  cases b
  exacts [this, Prod.ext (congrArg (·.1) this :) (Prod.ext (FramedSubspacePoint.ext rfl (move_kron _ x.2).symm (congrArg (·.2.1.τ) this :)) rfl)]

theorem pull_cup (h : (kroneckerSite n R X).IsCochain c) (no : ∀ U, Normal (c · U)) {x s φ} (o : AmalgamFibre.Ok X S a .univ (x :: s)) (i : ParabolicAmalgam.IsSchwartzOnS S φ) :
    (fib K n (n + 1)).pull (dimX K n) (X.fund n (n + 1)) (mirrorLattices X S false)
      (fun r => cup s.length (fun r => (boundedZetaFibre n R X S).of (r.map (·.1.1.1))) (cap X S c) (r.map (toDbl true))) (x :: s) (quotientKernelSection X S a φ) =
    (-1 : ℤ) ^ (dimX K n * s.length) • (fib K n (n + 1)).cls (X.fund n (n + 1)) (zl X S x.v) (fun t => Sys.of _ (t.map (relabel x.k)))
      (sec X S a fun m => vl S a c m.out (x :: s) φ) := by
  refine .trans (congrArg (Fib.pull _ _ _ _ · _ _) (funext₂ fun r f => ?_)) ((Fib.pull_alexanderWhitney_projection_formula s.length
    (m := fun r u f => (boundedZetaFibre n R X S).of (r.map fun x : FibreVertex₂ K n × AmalgamFibre.AmalgamVertex n K => relabel x.2.k x.1) (cap X S c (u.map fun x => toDbl true (default, x)) f))
    (fun _ _ => Sys.of_nil) (fun r f s x t => ?_) _ _).trans (congrArg (_ • ·) ?_))
  · unfold cap
    simp only [cup, aw, List.length_map, ← List.map_take, ← List.map_drop, List.map_map]; rfl
  · refine (congrArg _ (funext fun z => dite_eq_right_iff.2 fun k => finsum_eq_zero_of_forall_eq_zero fun w => ?_)).trans Sys.of_zero
    simp only [List.map_append, List.map_cons]; exact mul_eq_zero_of_left (no _ _ _ _) _
  rw [aw, List.length_cons, Nat.add_sub_cancel_left, Nat.sub_self, List.drop_zero, List.take_succ_cons, List.take_zero]
  generalize x :: s = s at o
  rw [Fib.pull, List.length_singleton, Finset.sum_range_one, Nat.sub_self, mul_zero, pow_zero, one_smul]
  refine congrArg _ (funext fun t => ?_)
  rw [List.drop_zero, Scal.eilenbergZilber_singleton_right (by exact Sys.of_nil), List.map_map]
  have en {b} (e : AmalgamFibre.AtEnd b s) : AtEnd b (s.map fun x => (toDbl true (default, x)).1.2) := List.forall_mem_map.2 fun x m => by
    cases b <;> simp [toDbl, AmalgamFibre.AmalgamVertex.kron, e x m, AmalgamFibre.endPos, NeZero.ne n]
  refine congrArg _ (funext fun z => dite_congr (propext (and_iff_right ?_)) (fun k => .trans ?_ (cap_quotientKernelSection lev h o i k.choose_spec (X.fund n (n + 1) [zl X S x.v z] t)))
    (fun _ => (smul_zero _).symm) |>.trans (smul_dite ..).symm)
  · rw [List.map_map]
    exact List.forall_mem_map.2 fun x m => List.forall_mem_map.2 fun y k => ((o x m).2.2 y k).2.imp (.imp (⟨·, rfl⟩) en) (.imp (⟨·, rfl⟩) en)
  have (γ : GeneralLinearOver K n) : (s.map fun x => toDbl true (default, x)).map (kv γ) = (s.map AmalgamFibre.AmalgamVertex.kron).map (kroneckerVertexAction 0 (γ⁻¹, 1)) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => Prod.ext (Prod.ext
      ((congrArg AmalgamFibre.onW (Prod.ext (by rfl) (by exact (one_mul x.u).symm))).trans (map_mul AmalgamFibre.onW _ _)) (move_kron _ x).symm) (add_comm _ _)
  rw [this]; rfl

variable (X S a c) in
def op (g : ℕ) (b : Bool) : (AmalgamFibre.cover (R := R) X S 1 a .univ).Ch →ₗ[R] (boundedZetaFibre n R X S).Ch :=
  (dbl n R X S).cap _ (·.1.1.1) g (cap X S c) ∘ₗ (mirrorCorrespondence R X S a (AmalgamFibre.fibGrp X S a)).map _ (toDbl b) id ∘ₗ
    Sys.desc _ fun s φ => (fib K n (n + 1)).pull (dimX K n) (X.fund n (n + 1)) (mirrorLattices X S false) (Sys.of _) s (quotientKernelSection X S a φ)

theorem valid_B : (boundedZetaFibre n R X S).Valid := Fn.valid_sys Cut.valid_fib (soft_bdd lev default).stable

omit lev in
theorem isCap_dbl (h : (kroneckerSite n R X).IsCochain c) (g) : (dbl n R X S).IsCap (boundedZetaFibre n R X S) (·.1.γ) (·.1.1.1) g (cap X S c) := by
  simpa only [List.map_id, id] using isCap (e := id) (isMap_fst n R X S) (fun _ _ => rfl) h g

variable (nil : IsNilpotent (p : R))
include nil

theorem op_of (h : (kroneckerSite n R X).IsCochain c) {g b s φ} (m : φ ∈ (AmalgamFibre.cover (R := R) X S 1 a .univ).sub s) : op X S a c g b (Sys.of _ s φ) =
    (fib K n (n + 1)).pull (dimX K n) (X.fund n (n + 1)) (mirrorLattices X S false)
      (fun r => cup g (fun r => (boundedZetaFibre n R X S).of (r.map (·.1.1.1))) (cap X S c) (r.map (toDbl b))) s (quotientKernelSection X S a φ) := by
  have P := isPull_mirrorCorrespondence a false lev (AmalgamFibre.fibGrp X S a) nil
  have f := (X.isFund n (n + 1)).1
  have M := isMap_toDbl R X a lev b
  have k := (isCap_dbl h g).isCo valid_dbl (valid_B lev) (Sys.isCo_of _)
  rw [op, ← LinearMap.comp_assoc, LinearMap.comp_apply, (P.isCo_pull f (Sys.isCo_of _)).desc_of m]
  refine (LinearMap.congr_fun (Sys.hom_ext fun r ne x m => ?_) _).trans (P.desc_pull f (M.isCo k) m)
  rw [LinearMap.comp_apply, M.map_of m, (M.isCo k).desc_of m]; exact k.desc_of (M.sub r ne x m)

theorem op_false (κ : X.KroneckerData R) (g) : ((big n R X).cov X S).cap (boundedZetaFibre n R X S) (·.1.1) g (fun r => cap X S (κ.c _) (r.map (·, false))) ∘ₗ amalgamPullback R X S a false =
    op X S a (κ.c _) g false := Sys.hom_ext fun s _ φ m => by
  have P := isPull_mirrorCorrespondence a false lev (AmalgamFibre.fibGrp X S a) nil
  have f := (X.isFund n (n + 1)).1
  rw [op_of lev nil (κ.cocycle _).1 m, LinearMap.comp_apply, amalgamPullback, (isCo_pullCo a false lev nil).desc_of m, pullCo, P.map_pull f m _ fun _ => Sys.of_zero]
  refine P.pull_congr f m fun r ne _ x m => ?_
  rw [(isCocycle_big n S κ g).cap_of (a := x) big_system_ok.valid_cov (valid_B lev) ((isMap_toBig a lev _).sub r ne x m)]
  simp only [cup, List.length_map, ← List.map_take, ← List.map_drop, List.map_map]; rfl

theorem op_homol {k c'} (h : (kroneckerSite n R X).IsCocycle k c) (h' : (kroneckerSite n R X).IsCochain c') (ex : (kroneckerSite n R X).IsExact fun s U => c s U - c' s U)
    {g} (ne : g ≠ 0) {z} (cl : d z = 0) : ∃ y, op X S a c g false z = op X S a c' g true z + d y := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ne
  obtain ⟨b, hb, e⟩ := ex
  have P := isPull_mirrorCorrespondence a false lev (AmalgamFibre.fibGrp X S a) nil
  have M := isMap_toDbl R X a lev
  have c1 := (P.isHom (X.isFund n (n + 1)).1).comm z
  rw [cl, map_zero] at c1
  obtain ⟨y, e1⟩ := ((M false).prism (M true) P.valid valid_dbl fun s ne f m => joint lev ne m
    (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x m => ⟨x, m, _, rfl⟩, List.forall_mem_map.2 fun x m => ⟨x, m, _, rfl⟩⟩)).cycle c1
  obtain ⟨w, e2⟩ := ((isCap_dbl hb g).htpy (isCap_dbl h.1 _) (isCap_dbl h' _) valid_dbl (valid_B lev) fun s t u l f m => by
    simpa only [List.map_id, id] using cap_cob (e := id) (isMap_fst n R X S) h.1 h' hb e u l m).cycle
    ((((M true).isHom P.valid valid_dbl).comm _).trans ((congrArg _ c1).trans (map_zero _)))
  have := ((isCocycle (e := id) (isMap_fst n R X S) (fun _ _ => rfl) h (g + 1)).isHom valid_dbl (valid_B lev)).comm y
  simp only [List.map_id, id] at this
  simp only [op, LinearMap.comp_apply]
  rw [e1, map_add, e2, ← this, add_assoc, ← map_add]; exact ⟨_, rfl⟩

theorem op_true (h : (kroneckerSite n R X).IsCochain c) (no : ∀ U, Normal (c · U)) (g : ℕ) : ∃ u : ℤˣ, ∀ a j z, z ∈ DifferentialGrading.X g → ∃ y, op X S a c g true z =
    (u : ℤ) • (fib K n n).cls (X.fund n n) (zl X S j) (Sys.of _) (sec X S a fun m => Sys.desc _ (vl S a c m.out) z) + d y := by
  obtain ⟨u, H⟩ := relabel_cls n X
  refine ⟨(-1) ^ (dimX K n * g) * u, fun a j z dg => ?_⟩
  have f := (X.isFund n n).1
  have so := soft_bdd (n := n) (R := R) (X := X) lev
  have se := isSection_sec (R := R) (X := X) (a := a) lev
  obtain ⟨L, hL⟩ : ∃ L : (AmalgamFibre.cover (R := R) X S 1 a .univ).Ch →+ (boundedZetaFibre n R X S).Ch, ⇑L = fun z => op X S a c g true z -
      ((-1) ^ (dimX K n * g) * u : ℤ) • (fib K n n).cls (X.fund n n) (zl X S j) (Sys.of _) (sec X S a fun m => Sys.desc _ (vl S a c m.out) z) := by
    refine ⟨.mk' _ ?_, AddMonoidHom.mk'_apply ..⟩
    intro x y
    simp only [LinearMap.map_add]
    rw [← Pi.add_def, (sec X S a).map_add, cls_add (so j) (se j _) (se j _) (by rw [← map_add]; exact se j _) f, smul_add, add_sub_add_comm]
  obtain ⟨y, e⟩ : L z ∈ (d (M := (boundedZetaFibre n R X S).Ch)).range := Sys.mem_of_deg L (hx := dg) fun s φ m l => by
    obtain rfl | ⟨o, i⟩ := ParabolicAmalgam.mem_ite_bot.1 m
    · rw [Sys.of_zero, L.map_zero]; exact zero_mem _
    obtain _ | ⟨x, s⟩ := s
    · simp at l; omega
    obtain rfl : s.length = g := by simpa using l
    rw [hL]; dsimp only
    rw [op_of lev nil h m, pull_cup lev h no o (ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.1 i), sec_congr fun _ l => (isCochain_rationalPointValue lev h l).desc_of m]
    generalize (fun m : AdelicLatticeSpace p n S => vl S a c m.out (x :: s) φ) = F
    obtain ⟨y₁, e1⟩ := relabel_any (so x.v) (se _ F) x.k.is_le
    obtain ⟨y₂, e2⟩ := H R _ _ _ _ _ _ (so x.v) (se _ F)
    obtain ⟨y₃, e3⟩ := (f.cls_congr (so j) (so x.v) (se _ F)).2
    rw [e1, e2, e3]
    exact ⟨(-1 : ℤ) ^ (dimX K n * s.length) • ((u : ℤ) • y₃ + y₂ + y₁), by simp only [map_zsmul, map_add]; module⟩
  exact ⟨y, by rw [e, hL]; exact (add_sub_cancel _ _).symm⟩

omit nil in
theorem desc_vl_of_isExact_sub {c'} (h : (kroneckerSite n R X).IsCochain c) (h' : (kroneckerSite n R X).IsCochain c') (ex : (kroneckerSite n R X).IsExact fun s U => c s U - c' s U)
    {A} (l : AmalgamFibre.SubLat S A a.1) {z : (AmalgamFibre.cover (R := R) X S 1 a .univ).Ch} (cl : d z = 0) : Sys.desc _ (vl S a c A) z = Sys.desc _ (vl S a c' A) z := by
  obtain ⟨b, hb, e⟩ := ex
  have : (AmalgamFibre.cover (R := R) X S 1 a .univ).desc (vl S a c A) - Sys.desc _ (vl S a c' A) = Sys.desc _ (vl S a b A) ∘ₗ Sys.D _ := Sys.hom_ext fun s _ φ m => by
    obtain rfl | ⟨o, i⟩ := ParabolicAmalgam.mem_ite_bot.1 m
    · simp only [Sys.of_zero, map_zero]
    rw [LinearMap.sub_apply, (isCochain_rationalPointValue lev h l).desc_of m, (isCochain_rationalPointValue lev h' l).desc_of m, LinearMap.comp_apply, Sys.D_apply, (isCochain_rationalPointValue lev hb l).desc_d ParabolicAmalgam.cover_valid m]
    exact (cap_diff h h' hb e (ParabolicAmalgam.kron_allowed o) ((ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.1 i).isSchwartz_onLat _)).trans (ArtinSoluble.Z.K.cob_map ..)
  simpa [cl, sub_eq_zero] using LinearMap.congr_fun this z

end ArtinAllFields.Zeta.DualThetaLift.RationalPointClass
