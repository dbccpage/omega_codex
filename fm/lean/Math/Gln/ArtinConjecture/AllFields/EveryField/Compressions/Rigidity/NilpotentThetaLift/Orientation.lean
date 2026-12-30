import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.FaceKernel.Main
noncomputable section
section
open scoped Classical
namespace ArtinAllFields.Zeta.ZetaThetaLift
open Matrix Ch ArtinAllFields.Cx Lc Filter Topology
attribute [-simp] coe_units_inv
variable {p n N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K} {S : Set (Pl K)}
  {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)}

variable (R X) in
def ee : GA K N →* Rˣ := (eps p X.P R).comp X.cls
variable (R X) in
abbrev colWt : GA K N →* R := (Units.coeHom R).comp (ee R X)
variable (R X) in
def orientationUnit (a : GA K (n + 1)) (x : GA K n) : Rˣ := ee R X x ^ (n + 1) / ee R X a ^ n

theorem eps_class_eq (a : GA K N) : eps p X.P R (X.cls a) = ee R X a := rfl
theorem ee_part_eq (lev : IsLev p S) (a : GA K N) : ee R X (part S a) = ee R X a := by
  simp only [ee, eps, MonoidHom.comp_apply, cls_part, part_part, Set.inter_eq_left.2 (X.nonempty.2.1.trans lev.wild)]
theorem ee_part_compl_eq_one (lev : IsLev p S) (a : GA K N) : ee R X (part Sᶜ a) = 1 := by rw [← ee_part_eq lev]; simp [part_part]
theorem ee_eq_eps_det_inv (a : GA K N) : ee R X a = eps p X.P R a.det⁻¹ := by
  have : part X.P (X.cls a) = part X.P (X.cls (X.nat a))⁻¹ := idele_ext fun v => by by_cases m : v ∈ X.P <;> simp [m]
  simp only [ee, eps, MonoidHom.comp_apply, this, cls_nat]
theorem ee_levi_eq_mul (m : GA K n × GA K 1) : ee R X (levi m) = ee R X m.1 * ee R X m.2 := by simp only [← eps_class_eq, cls_levi, map_mul]
theorem ee_pb_eq_mul (lev : IsLev p S) (w) (m : GA K n × GA K 1) : ee R X (ThetaLiftFace.pb S w m) = ee R X m.1 * ee R X m.2 := by
  rw [ThetaLiftFace.pb, ee_part_eq lev, map_mul, ee_levi_eq_mul, ← eps_class_eq, cls_rad, map_one, one_mul]
theorem ee_cell_eq_ee_levi (b w) (m : GA K n × GA K 1) : ee R X (X.cell b w m) = ee R X (levi m) := by rw [Side.cell, map_mul, ← eps_class_eq, cls_nat, det_rad, map_one, one_mul]
theorem ee_ad_eq_div_pow (m : GA K n × GA K 1) : ee R X (Blk.ad true m) = ee R X m.1 / ee R X m.2 ^ n := by
  simp only [ee_eq_eps_det_inv, Blk.det_ad, if_true, map_inv, map_div, map_pow]
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_div, ofMul_pow, ofMul_inv, ofMul_one]; module
theorem eventually_ee_eq_one (nil : IsNilpotent (p : R)) : ∀ᶠ a : GA K N in 𝓝 1, ee R X a = 1 := by
  simpa [ee] using ((eps_smooth X.P nil).comp_continuous (continuous_cls (N := N) X)).eventually_eq 1
theorem ori_eq_ee_pow_div (a : GA K N) (x : GA K n) : X.orientationGenerator R a x = (ee R X x ^ N / ee R X a ^ n).val := by simp only [Side.orientationGenerator, map_div, map_pow, eps_class_eq]
theorem cellWeight_false_eq_div (m : GA K n × GA K 1) : X.cellWt R S false m = (ee R X m.2 ^ n / ee R X m.1).val := by
  simp only [Side.cellWt, Bool.false_eq_true, if_false, map_div, map_pow, eps_class_eq]

variable (X S χ O) in
def kernelNilpotent₂ (φ : GA K (n + 1) → GA K n → W) (z : Pt (n + 1) n K) : W :=
  orientationUnit R X z.1 (Classical.epsilon (Cx.Tr.Rel S ((z.2 * z.1.val).submatrix id Fin.castSucc))) • ker X S χ O φ z

variable (X S χ O) in
def capFaceNilpotent (c : Ker (n + 1) n K R) (s : List (FibreVertex₂ K (n + 1) × SubspaceFlagVertex K n × GA K 1)) (φ : GA K (n + 1) → GA K n → W) : GA K (n + 1) → W :=
  push c (s.map (Prod.map id Prod.fst)) (kernelNilpotent₂ X S χ O φ)

variable (χ O) in
def pushFaceNilpotent (b) (H : Hyp n R X S) (c : Ker (n + 1) n K R) : ((face n X S O b).tot (base χ H)).Ch →ₗ[R] (X.parSys S b H.π χ H.𝓘).Ch :=
  Sys.cap _ _ forget (deg K * (n + 1) * n) (capFaceNilpotent X S χ O c)

namespace ThetaLiftFace
variable {π : Submodule R (GA K n → W)} {φ φ' Φ : GA K (n + 1) → GA K n → W}

theorem oriU_epsilon_eq_of_rel (lev : IsLev p S) {y : Mat K n n} {x} (r : Cx.Tr.Rel S y x) (a) : orientationUnit R X a (Classical.epsilon (Cx.Tr.Rel S y)) = orientationUnit R X a x := by
  rw [orientationUnit, ← ee_part_eq lev, part_eq_iff.2 (Eq.trans (Eq.symm (Classical.epsilon_spec (p := Cx.Tr.Rel S y) ⟨x, r⟩)) r), ee_part_eq lev, orientationUnit]

theorem kernelNilpotent_eq_finsum (lev : IsLev p S) (a y) : kernelNilpotent₂ X S χ O φ (a, y) = ∑ᶠ x : GA K n ⧸ congruenceAwayFromPlaces p n S, orientationUnit R X a x.out • tm R S (av X S χ O φ) a y x.out := by
  have s (u : Rˣ) (f : GA K n ⧸ congruenceAwayFromPlaces p n S → W) : u • ∑ᶠ i, f i = ∑ᶠ i, u • f i := (DistribMulAction.toAddEquiv W u).map_finsum _
  simp only [kernelNilpotent₂, ker_eq, kr, s, tm]
  refine finsum_congr fun x => ?_
  split_ifs with r
  · rw [oriU_epsilon_eq_of_rel lev r.symm]
  · rw [smul_zero, smul_zero]

variable (R X Φ) in
def orientationWeighted (g : GA K (n + 1)) (x : GA K n) : W := (ee R X x / ee R X g ^ n) • Φ g x

theorem kernelNilpotent_eq_weighted (lev : IsLev p S) (a y) : kernelNilpotent₂ X S χ O φ (a, y) = kr p R S (orientationWeighted R X (av X S χ O φ)) y a := by
  simp only [kernelNilpotent_eq_finsum lev, kr, tm, smul_ite, smul_zero, orientationWeighted]
  refine finsum_congr fun x => ?_
  have e (w) : ee R X x.out / ee R X (a * (pb S w (x.out, 1))⁻¹) ^ n = orientationUnit R X a x.out := by
    simp only [orientationUnit, map_mul, map_inv, ee_pb_eq_mul lev, map_one]
    apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_div, ofMul_pow, ofMul_inv, ofMul_one]; module
  rw [e, smul_comm]

variable (X π) in
def weightedSubmodule : Submodule R (GA K n → W) := π.comap (.pi fun x => (ee R X x)⁻¹.val • .proj x)

theorem mem_weightedSubmodule {f} : f ∈ weightedSubmodule X π ↔ (fun x => (ee R X x)⁻¹ • f x) ∈ π := .rfl

theorem Good.good_orientationWeighted {ω} (h : Good p S Φ π ω) (lev : IsLev p S) (nil : IsNilpotent (p : R)) : Good p S (orientationWeighted R X Φ) (weightedSubmodule X π) (ω * colWt R X ^ n) where
  mem g := by
    obtain ⟨a, b, c, C, k, z⟩ := h.mem g
    refine ⟨fun x => mem_weightedSubmodule.2 (Set.mem_of_eq_of_mem (funext fun t => ?_) (π.smul_of_tower_mem (ee R X x / ee R X g ^ n) (a x))),
      fun u m x => by simp [ThetaLiftFace.orientationWeighted, ee_part_compl_eq_one lev, b u m], ?_, C, k, fun x m => by simp [ThetaLiftFace.orientationWeighted, z x m]⟩
    · simp only [ThetaLiftFace.orientationWeighted, smul_smul, map_mul, ee_part_eq lev, Pi.smul_apply]
      congr 1
      apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_div, ofMul_pow, ofMul_inv, ofMul_one]; module
    · filter_upwards [c, eventually_ee_eq_one (X := X) nil] with u c e x
      simp [ThetaLiftFace.orientationWeighted, c, e]
  off u m g := funext fun x => by simp [ThetaLiftFace.orientationWeighted, ee_part_compl_eq_one lev, h.off u m]
  tor g t := funext fun x => by
    simp only [ThetaLiftFace.orientationWeighted, h.tor, map_mul, ee_part_eq lev, ee_levi_eq_mul, Pi.smul_apply, Units.smul_def, smul_smul]
    congr 1
    simp only [map_one, one_mul, MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.comp_apply, map_inv, Units.coeHom_apply, div_eq_mul_inv, ← inv_pow, mul_inv,
      Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  left := by
    filter_upwards [h.left, eventually_ee_eq_one (X := X) nil] with u c e g
    exact funext fun x => by simp [ThetaLiftFace.orientationWeighted, c, e]
  cpt := h.cpt.imp fun _ => .imp_right fun k g x ne => k g x (right_ne_zero_of_smul ne)
  fin := h.fin.imp fun _ k g x ne => k g x (right_ne_zero_of_smul ne)

theorem Good.kr_mem_coef_ind (h : Good p S Φ (weightedSubmodule X π) (chr X S χ * colWt R X ^ n)) (lev : IsLev p S) (y) :
    kr p R S Φ y ∈ coef S (cong p K _) (X.ind S π χ) := by
  refine ⟨fun a b => ?_, fun u m a => finsum_congr fun x => ?_, ?_, ?_⟩
  · obtain ⟨f, m, e⟩ := h.orbit y (a * part S b)
    simp only [map_mul, part_part, Set.inter_self, ← mul_assoc]
    generalize a * part S b = a at e
    have e₀ := e 0
    have e₁ := (e · 1)
    simp only [pb, rad_zero, one_mul, map_one, mul_one] at e₀ e₁
    have e₂ : kr p R S Φ y a = f 1 := by simpa using e₁ 0
    have ε (t : GA K 1) : eps p X.P R (part S (X.cls t)) = ee R X t := by rw [← cls_part, eps_class_eq, ee_part_eq lev]
    simpa [e₀, e₁, e₂, chr, ε, eps_class_eq, Units.smul_def, mul_comm] using mem_weightedSubmodule.1 m
  · have e : idem S • (y * (a * part Sᶜ u).val) = idem S • (y * a.val) := by rw [← mul_part]; simp [part_part, mul_part]
    have e₁ : idem S • (y * (a * part Sᶜ u).val).submatrix id Fin.castSucc = idem S • (y * a.val).submatrix id Fin.castSucc :=
      congrArg (Matrix.submatrix · id Fin.castSucc) e
    have e₂ : idem S • ((y * (a * part Sᶜ u).val) · (.last n)) = idem S • ((y * a.val) · (.last n)) := funext (congrFun₂ e · _)
    rw [tm, e₁, tst_mul_right_of_mem_lat (mem_congruenceAwayFromPlaces.1 ⟨u, m, rfl⟩).2, pb, mul_assoc, (part_commute Sᶜ S disjoint_compl_left _ _).inv_right.eq, ← mul_assoc, h.off u m]
    simp only [tm, pb, map_mul, part_rad, e₂]
  · have t : Tendsto (fun u : GA K (n + 1) => y * u.val) (𝓝 1) (𝓝 y) := (continuous_const.matrix_mul Units.continuous_val).tendsto' _ _ (by simp)
    filter_upwards [h.left, t.eventually ((h.smooth lev.finite).eventually_eq y)] with u a b _
    simp only [kernel_mul_left₂, a, b]
  · obtain ⟨C, c, su⟩ := h.supp
    refine ⟨_, c.image (continuous_part Sᶜ), fun a => not_imp_comm.1 fun ne => ?_⟩
    obtain ⟨g, m, -, w, l, rfl⟩ := su _ _ ne
    exact ⟨g, m, by simp [pb, part_part]⟩

theorem exists_of_kernelNilpotent_ne_zero {a y} (ne : kernelNilpotent₂ X S χ O φ (a, y) ≠ 0) : ∃ g x, φ g x ≠ 0 ∧ ∀ F G, X.Stable .univ (F, G) y → EndAndLeviPositions.Dom X S n (X.pos F a) (X.pos G x) :=
  ker_ne (right_ne_zero_of_smul ne)

variable (hO : IsLastVectorLevel X S χ O) (m : φ ∈ schwartzOnQuotient (big n X S O).V (coef S (cong p K n) π))

include hO m in
theorem kernelNilpotent_smul_add (m' : φ' ∈ schwartzOnQuotient (big n X S O).V (coef S (cong p K n) π)) (r : R) : kernelNilpotent₂ X S χ O (r • φ + φ') = r • kernelNilpotent₂ X S χ O φ + kernelNilpotent₂ X S χ O φ' :=
  funext fun z => by simp only [kernelNilpotent₂, ker_comb hO m m', Pi.add_apply, Pi.smul_apply, smul_add, smul_comm r]

include hO m in
theorem isSchwartz_kernelNilpotent (lev : IsLev p S) (nil : IsNilpotent (p : R)) : IsSch .univ fun y a => kernelNilpotent₂ X S χ O φ (a, y) := by
  have g := (good hO m).good_orientationWeighted (X := X) lev nil
  simp only [kernelNilpotent_eq_weighted lev]
  exact ⟨g.smooth lev.finite, g.compact, Set.subset_univ _⟩

variable {H : Hyp n R X S} {φ : GA K (n + 1) → GA K n → H.W}

theorem kernelNilpotent_mem_tests (h : H.Ok χ) (hO : IsLastVectorLevel X S χ O) (m : φ ∈ schwartzOnQuotient (big n X S O).V (coef S (cong p K n) H.π)) : kernelNilpotent₂ X S χ O φ ∈ schwartzTensor _ (coef S (cong p K _) (X.ind S H.π χ)) :=
  mem_schwartzTensor.2 ⟨isSchwartz_kernelNilpotent hO m h.lev h.nil, by simp only [kernelNilpotent_eq_weighted h.lev]; exact ((good hO m).good_orientationWeighted h.lev h.nil).kr_mem_coef_ind h.lev⟩

theorem kernelNilpotent_act (lev : IsLev p S) (hO : IsLastVectorLevel X S χ O) (m : φ ∈ schwartzOnQuotient (big n X S O).V (coef S (cong p K n) H.π)) (γ z) :
    kernelNilpotent₂ X S χ O (((big n X S O).tot (base χ H)).ρ γ φ) z = X.orientationGenerator R (X.emb γ.1) (X.emb γ.2.1) • kernelNilpotent₂ X S χ O φ (X.mv (γ.1, γ.2.1)⁻¹ z) := by
  rw [kernelNilpotent₂, kernelNilpotent₂, ← ker_act hO m, ker_eq]
  generalize av X S χ O (((big n X S O).tot (base χ H)).ρ γ φ) = Φ
  by_cases e : kr p R S Φ z.2 z.1 = 0
  · simp only [e, smul_zero]
  obtain ⟨x, r, -⟩ := exists_rel_of_kr_ne_zero e
  have : ((X.mv (γ.1, γ.2.1)⁻¹ z).2 * (X.mv (γ.1, γ.2.1)⁻¹ z).1.val).submatrix id Fin.castSucc = (X.emb γ.2.1⁻¹).val * (z.2 * z.1.val).submatrix id Fin.castSucc := by
    simp only [Side.mv, Side.mvMat, Prod.inv_mk, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel_left]; rfl
  rw [this, oriU_epsilon_eq_of_rel lev r, oriU_epsilon_eq_of_rel lev (r.left _), ori_eq_ee_pow_div, ← Units.smul_def, smul_smul]
  congr 1
  simp only [orientationUnit, Side.mv, Prod.inv_mk, map_mul, map_inv]
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_div, ofMul_pow, ofMul_inv, ofMul_one]; module

end ArtinAllFields.Zeta.ZetaThetaLift.ThetaLiftFace
end
section
open scoped Classical
namespace ArtinAllFields.Zeta.ZetaThetaLift.ThetaLiftFace
open Matrix Ch ArtinAllFields.Cx Lc Filter Topology
attribute [-simp] coe_units_inv
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K} {S : Set (Pl K)}
  {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)}


variable [Algebra ℤ_[p] R] {H : Hyp n R X S} {φ : GA K (n + 1) → GA K n → H.W} {c : Ker (n + 1) n K R} {s t : List (FibreVertex₂ K (n + 1) × SubspaceFlagVertex K n × GA K 1)}

variable (h : H.Ok χ) (hO : IsLastVectorLevel X S χ O) (hc : X.IsKernel c) (m : φ ∈ schwartzOnQuotient (big n X S O).V (coef S (cong p K n) H.π))
include h hO m

include hc
theorem exists_of_capFaceNilpotent_ne_zero (le : t ⊆ s) {a} (ne : capFaceNilpotent X S χ O c t φ a ≠ 0) : ∃ y ∈ Tr.supp X (X.shape _ _ R) Prod.fst s, kernelNilpotent₂ X S χ O φ (a, y) ≠ 0 := by
  contrapose! ne
  exact Tr.push_mem (X := X) (σ := X.shape _ _ R) (M := vanish R H.W {a}) hc.1 (isSchwartz_kernelNilpotent hO m h.lev h.nil) le
    (fun y k => by simpa using ne y k) a rfl

theorem capFaceNilpotent_mem_null (le : t ⊆ s) (ok : (fib K (n + 1) n).ok (s.map Prod.fst)) (z : ∀ g, φ g ∈ (base χ H).null (s.map Prod.snd)) (E) :
    capFaceNilpotent X S χ O c t φ ∈ (H.high χ E).null (s.map forget) := fun a al => by_contra fun ne => by
  obtain ⟨y, su, ne⟩ := exists_of_capFaceNilpotent_ne_zero h hO hc m le ne
  obtain ⟨g, x, ne, dom⟩ := exists_of_kernelNilpotent_ne_zero ne
  refine ne (z g x fun G sh => ?_)
  obtain ⟨F, k, st⟩ := Tr.partner al su ok (List.Subset.refl _) G sh (Tr.isShape X)
  exact (dom F G st).down h.lev k

theorem capFaceNilpotent_end_finrank_eq (le : t ⊆ s) {a} (ne : capFaceNilpotent X S χ O c t φ a ≠ 0) (b : Bool) {F E} (sh : Shares (s.map Prod.fst) (F, if b then n else 0))
    (k : F ≠ if b then ⊤ else ⊥) (al : X.Allows (X.allow S (step n H.𝓘 E)) F a) : b ∈ E ∧ Module.finrank K F = Module.finrank K (endSub n K b) := by
  obtain ⟨y, su, ne⟩ := exists_of_capFaceNilpotent_ne_zero h hO hc m le ne
  obtain ⟨g, x, -, dom⟩ := exists_of_kernelNilpotent_ne_zero ne
  refine survive h.lev h.pos h.proper (dom _ _ (su _ ?_)) k al
  simp only [Shares, List.forall_mem_map] at sh ⊢
  split_ifs at sh ⊢ <;> exact fun v q => ⟨by simpa using sh v q, by simp⟩

theorem capFaceNilpotent_boundary_face (le : t ⊆ s) {b} (ne : capFaceNilpotent X S χ O c t φ ∉ (H.high χ {b}).null (s.map forget)) {F i} (sh : Shares (s.map Prod.fst) (F, i))
    (k : F ≠ ⊥ ∧ i = 0 ∨ F ≠ ⊤ ∧ i = n) : i = (if b then n else 0) ∧ Module.finrank K F = Module.finrank K (endSub n K b) := by
  obtain ⟨a, al, ne⟩ := not_forall₂.1 ne
  obtain ⟨b', q, rfl⟩ : ∃ b : Bool, F ≠ (if b then ⊤ else ⊥) ∧ i = if b then n else 0 := k.elim (⟨false, ·⟩) (⟨true, ·⟩)
  obtain ⟨rfl, e⟩ := capFaceNilpotent_end_finrank_eq h hO hc m le ne b' sh q (al F (List.forall_mem_map.2 fun v r => ⟨_, sh _ (List.mem_map_of_mem r), rfl⟩))
  exact ⟨rfl, e⟩

omit m
theorem capFaceNilpotent_zero : capFaceNilpotent X S χ O c t (0 : GA K (n + 1) → GA K n → H.W) = 0 := funext fun _ => by_contra fun ne =>
  let ⟨_, _, ne⟩ := exists_of_capFaceNilpotent_ne_zero h hO hc (zero_mem _) (List.Subset.refl t) ne
  let ⟨_, _, ne, _⟩ := exists_of_kernelNilpotent_ne_zero ne
  ne rfl

theorem cocycle_wholeN (E) : ((whole (big n X S O)).tot (base χ H)).IsCocycle (H.high χ E) Prod.fst forget (deg K * (n + 1) * n) (capFaceNilpotent X S χ O c) := by
  have : NeZero n := ⟨h.pos⟩
  have k := X.isCocycle_push (X.valid_sys : (H.high χ E).Valid) hc
  have mem {s φ} (m : φ ∈ ((whole (big n X S O)).tot (base χ H)).sub s) := kernelNilpotent_mem_tests h hO (sub_cases m).1
  refine ⟨⟨fun γ v => Tr.forget_act γ.1 v.1 v.2 v.2, fun t l => .of_comb fun r a ma b mb => ?_, fun γ t l φ m => ?_,
    fun s t _ l φ m => k.sub _ _ (List.Subset.refl _) (by simpa using l) _ (mem m), fun s t le _ φ m z => ?_⟩, fun s t le l φ m => ?_⟩
  · rw [capFaceNilpotent, kernelNilpotent_smul_add hO (sub_cases ma).1 (sub_cases mb).1]
    exact (k.lin _ (by simpa using l)).comb r (mem ma) (mem mb)
  · refine Eq.trans (congrArg₂ (push c) ?_ (funext fun z => ?_)) (k.eqv (γ.1, γ.2.1) (t.map (Prod.map id Prod.fst)) (by simpa using l) _ (mem m))
    · rw [List.map_map, List.map_map]; rfl
    · exact kernelNilpotent_act h.lev hO (sub_cases m).1 γ z
  · obtain ⟨m, rfl | o⟩ := sub_cases m
    · rw [capFaceNilpotent_zero h hO hc]; exact zero_mem _
    rw [CorrespondenceFibre₃.tot_null, if_neg (by exact id)] at z
    exact capFaceNilpotent_mem_null h hO hc m le o (z · trivial) E
  · have := k.closed _ _ (List.map_subset (Prod.map id Prod.fst) le) (by simpa using l) _ (mem m)
    rwa [ArtinSoluble.Z.K.cob_map, List.map_map] at this

theorem isCocycle_capFaceNilpotent (b) :
    ((face n X S O b).tot (base χ H)).IsCocycle (X.parSys S b H.π χ H.𝓘) Prod.fst forget (deg K * (n + 1) * n) (capFaceNilpotent X S χ O c) := by
  have k := cocycle_wholeN h hO hc {b}
  have mem {s φ} (m : φ ∈ ((face n X S O b).tot (base χ H)).sub s) : φ ∈ ((whole (big n X S O)).tot (base χ H)).sub s := by
    obtain ⟨m, rfl | o⟩ := sub_cases m
    · exact zero_mem _
    · rwa [CorrespondenceFibre₃.tot_sub, if_pos (by exact o.1)]
  refine ⟨⟨fun γ => k.act (γ.1, γ.2), fun t l => .of_comb fun r a ma b mb => (k.lin t l).comb r (mem ma) (mem mb),
    fun γ t l φ m => k.eqv (γ.1, γ.2) t l φ (mem m), fun s t le l φ q => ?_, fun s t le l φ q z => ?_⟩, fun s t le l φ m => k.closed s t le l φ (mem m)⟩ <;>
    obtain ⟨m, rfl | o⟩ := sub_cases q <;> try (rw [capFaceNilpotent_zero h hO hc]; exact zero_mem _)
  · rw [End.parSys_sub (List.forall_mem_map.2 fun v r => by exact ⟨_, o.2 _ (List.mem_map_of_mem r), rfl⟩)]
    refine ⟨k.sub s t le l φ (mem q), fun a al => by_contra fun ne => (capFaceNilpotent_end_finrank_eq h hO hc m le ne b o.2 (fun e => ?_) al).1⟩
    split_ifs at e
    · simpa using EndAndLeviPositions.end_le (b := !b) h.pos (le_top.trans e.ge)
    · simpa using EndAndLeviPositions.end_le (c := !b) h.pos (e.trans_le bot_le)
  rw [CorrespondenceFibre₃.tot_null] at z
  split_ifs at z with bd
  swap; · exact capFaceNilpotent_mem_null h hO hc m le o.1 (z · trivial) {b}
  obtain ⟨⟨F, i⟩, sh, e, n₀, n₁, n₂⟩ := bd
  by_contra ne
  obtain ⟨rfl, r⟩ := capFaceNilpotent_boundary_face h hO hc m le (b := b) ne sh (Or.imp (fun e : i = 0 => ⟨fun f => n₀ (Prod.ext f e), e⟩)
    (fun e : i = n => ⟨fun f => n₂ (Prod.ext f e), e⟩) (by dsimp only at e; split_ifs at e <;> omega))
  obtain ⟨v, mv⟩ := List.exists_mem_of_length_eq_add_one l
  replace mv := List.mem_map_of_mem (f := Prod.fst) (le mv)
  exact n₁ (Prod.ext ((v.1.chain.total (sh _ mv) (o.2 _ mv)).elim (fun l => Submodule.eq_of_le_of_finrank_eq l.1 r)
    fun l => (Submodule.eq_of_le_of_finrank_eq l.1 r.symm).symm) rfl)

theorem pushFaceNilpotent_nullHomotopic (b) (v : ((big n X S O).tot (base χ H)).Valid) (w : ((whole (big n X S O)).tot (base χ H)).Valid)
    (u : ((face n X S O b).tot (base χ H)).Valid) : Htpy R (-1 - (deg K * (n + 1) * n : ℕ))
    (inc _ (H.high χ {b}) ∘ inc _ (H.edge χ b) ∘ pushFaceNilpotent χ O b H c ∘ (big n X S O).toFace (base χ H) (faceFib n K b)) 0 := by
  have k := cocycle_wholeN h hO hc {b}
  have f := isCocycle_capFaceNilpotent h hO hc b
  obtain ⟨vp, i₁, -⟩ := h.shapiro b
  have i₂ : (H.edge χ b).IsMap (H.high χ {b}) id id id := ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ _ _ _ => rfl, fun _ _ _ m => m.1, fun _ _ _ _ m => by rw [List.map_id]; exact m⟩
  refine stokes (𝔎 := faceFib n K b) Cut.valid_fib v w _ (k.isHom w X.valid_sys) (inc _ (H.high χ {b}) ∘ₗ inc _ (H.edge χ b) ∘ₗ pushFaceNilpotent χ O b H c)
    ((i₂.isHom X.valid_rel X.valid_sys).comp ((i₁.isHom vp X.valid_rel).comp (f.isHom u vp))).comm (fun t φ m o => ?_) fun t φ m bd no => ?_
  · have q : φ ∈ ((face n X S O b).tot (base χ H)).sub t := by rw [CorrespondenceFibre₃.tot_sub, if_pos o]; exact (sub_cases m).1
    rw [k.cap_of w X.valid_sys m, LinearMap.comp_apply, LinearMap.comp_apply, pushFaceNilpotent, f.cap_of u vp q]
    obtain e | ⟨ne, l⟩ := CapAux.faces (deg K * (n + 1) * n) t
    · simp only [e, List.map_nil, Sys.of_nil, map_zero]
    have r := f.mem_take vp q ne (List.Subset.refl _) l
    rw [i₁.map_of r, i₂.map_of (i₁.sub _ (mt List.map_eq_nil_iff.1 ne) _ r), List.map_id, List.map_id]; rfl
  rw [k.cap_of w X.valid_sys m]
  refine X.valid_sys.of_null_le (by_contra fun ne => no ?_) (List.map_subset forget (List.take_subset _ t))
  obtain ⟨q, rfl | o⟩ := sub_cases m
  · rw [capFaceNilpotent_zero h hO hc] at ne; exact (ne (zero_mem _)).elim
  obtain ⟨F, i, sh, r⟩ : ∃ F i, Shares (t.map Prod.fst) (F, i) ∧ (F ≠ ⊥ ∧ i = 0 ∨ F ≠ ⊤ ∧ i = n) := by
    obtain ⟨F, a | a⟩ := bd; exacts [⟨F, _, a.2, .inl ⟨a.1, rfl⟩⟩, ⟨F, _, a.2, .inr ⟨a.1, rfl⟩⟩]
  obtain ⟨rfl, e⟩ := capFaceNilpotent_boundary_face h hO hc q (List.drop_subset _ t) ne sh r
  obtain ⟨γ, e⟩ := End.exists_move e
  exact ⟨γ, Cut.valid_fib.admissibleAct γ _ o, List.forall_mem_map.2 fun v r => ⟨_, sh v r, Prod.ext e rfl⟩⟩

end ArtinAllFields.Zeta.ZetaThetaLift.ThetaLiftFace
end
section
open scoped Classical
open Function Topology
namespace ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
open Matrix Ch ArtinAllFields.Cx Lc Blk
open Bd.Loc hiding cut
open ArtinAllFields.Cx.End (toSupportedOnPlaces_mulVec)
open scoped ArtinAllFields.Cx.End
open Kron (IsTest IsDist kuhn)
open EndMap (lq em)
open ArtinSoluble.Z.K (cob_map)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_idem ev_ext)
attribute [-simp] coe_units_inv
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S : Set (Pl K)) (b : Bool)

variable (tr : List (Col n X b × GA K n) → Set (Col n X b) → R)

structure IsColTrN : Prop extends IsTr (deg K * n) (colWt R X) tr where
  onS : ∀ s, tr (List.map (Prod.map (idem S • ·) (part S)) s) = tr s
  unit : ∃ (a : _) (t : Fin (Cx.deg K * n) → Col n X b), (∀ i, (t i).1 ∈ IntegralAdelicVectors₃ n K) ∧
    IsUnit (kuhn (tr · (Subtype.val ⁻¹' IntegralAdelicVectors₃ n K)) fun I => (∑ i ∈ I, t i, a))

variable {X S b tr}

variable (lev : IsLev p S)
include lev

theorem cellTrace_equivariant_nilpotent (γ : par (endSub n K b)) (s : List _) {U} (t : IsTest .univ U) :
    X.cellWt R S b (em X (lq n K b γ)) * X.cellTr n R S b (s.map (γ.1 * ·)) ((toSupportedOnPlaces _ (Tr.af γ 0) + rat (ad b (lq n K b γ)) • ·) '' U) = X.cellTr n R S b s U := by
  rw [← (cell_co n R X b lev).sym _ ⟨γ, rfl⟩ s U trivial t]
  dsimp only
  refine congrArg₂ (· * ·) rfl ?_
  exact congrArg _ (Set.image_congr' fun w => .trans (by simp [toSupportedOnPlaces_mulVec]) (congrArg (toSupportedOnPlaces _) (af_eq_add_mulVec γ w.1)).symm)

variable (h : IsColTrN X S b tr)
include h

theorem integ_radTrN {ψ : (Fin n → Af K) → W} (sc : IsSch .univ ψ) (s) : integ (radTr X S b tr s) ψ =
    aw (deg K * n) (fun t u => integ (tr (t.map Prod.fst)) fun q => integ (X.cellTr n R S b (u.map Prod.snd)) fun w => integralColumnTranslate X S b ψ (q, w)) s := by
  refine .trans (Bd.LatticeCount₂.integ_eq fun x ne => ?_)
    (Bd.LatticeCount₂.fubini (fun _ => (cell_co n R X b lev).dist _ trivial) (fun _ _ => .const _) (h.dist _) (isSch_coneF X b lev sc))
  rw [show integralColumnTranslate X S b ψ ⁻¹' {x} = cone X S b (ψ ⁻¹' {x}) by ext; simp [integralColumnTranslate, cone, ite_eq_iff, ne.symm]]; rfl

variable (ch : IsNilpotent (p : R) ∧ b = false)
include ch

theorem isCocycle_radicalTrace_nilpotent : Kron.Site.IsCocycle ⟨fun _ => True, .univ, fun _ => .univ, Set.range fun γ => (mvR X S b γ, Tr.af γ, 1)⟩ (2 * (deg K * n)) (radTr X S b tr) := by
  have c := cell_co n R X b lev
  have te {V} (t : IsTest .univ V) (q) : IsTest .univ (Prod.mk q ⁻¹' cone (n := n) X S b V) := test_slice (test_cone lev t) q
  have sch (s V) (t : IsTest .univ V) : IsSch .univ fun q => X.cellTr n R S b s (Prod.mk q ⁻¹' cone X S b V) :=
    isSchwartz_measure_fibre (fun _ => (c.dist s trivial).empty) (fun _ _ => .const _) (test_cone lev t)
  have nil : tr [] = 0 := h.deg _ (by simp)
  refine ⟨fibrewiseCupProduct_cochain _ rfl (fun _ _ _ _ => trivial) nil (fun _ => h.dist _) (fun _ => sch _) (fun s q U V t u j => ?_) ?_ ?_, fun s l => ?_, fun s V _ t => ?_⟩
  · exact .trans (congrArg _ (Set.ext fun _ => and_or_left)) (c.dist _ trivial _ _ (te t q) (te u q)
      (Set.disjoint_left.2 fun _ x y => Set.disjoint_left.1 j x.2 y.2))
  · intro _ _ t _ _ u U V _ j _ le
    rw [show V = ∅ by simpa [Set.disjoint_univ.1 j, cone, (c.dist _ trivial).empty] using le, (h.dist _).empty]
  · rintro _ ⟨γ, rfl⟩
    refine ⟨(Tr.afH γ).isHomeomorph, _, colWt R X (linearPartOnS X S b γ), AffineBundleData.homeo_aff (org X S b γ) (linearPartOnS X S b γ), fun s V t => ?_, fun s V q _ t => (one_mul _).trans ?_⟩
    · rw [← h.eqv (org X S b γ) (linearPartOnS X S b γ) _ V t, List.map_map, List.map_map]; rfl
    have inv : colWt R X (linearPartOnS X S b γ) * X.cellWt R S b (em X (lq n K b γ)) = 1 := by
      obtain rfl := ch.2
      simp only [linearPartOnS, MonoidHom.comp_apply, ee_part_eq lev, ee_ad_eq_div_pow, cellWeight_false_eq_div, Units.coeHom_apply, ← Units.val_mul, div_mul_div_cancel, div_self', Units.val_one]
    rw [← cellTrace_equivariant_nilpotent lev γ _ (te t q), ← mul_assoc, inv, one_mul, List.map_map, List.map_map]
    have o := AffineBundleData.homeo_aff (toSupportedOnPlaces (X.cellPlaces S b) (Tr.af γ 0)) (rat (ad b (lq n K b γ)))
    refine congrArg (X.cellTr n R S b _) (Set.ext (o.surjective.forall.2 fun w => .trans ?_ o.injective.mem_set_image.symm))
    refine and_congr (iff_of_eq (congrArg (· ∈ IntegralAdelicVectors₃ n K) ?_)) (.trans (iff_of_eq (congrArg (· ∈ Tr.af γ '' V) (?_ : _ = Tr.af γ _))) (Tr.afH γ).injective.mem_set_image)
    on_goal 2 => rw [af_eq_add_mulVec γ (_ + _)]
    all_goals
      simp only [Submodule.coe_add, val_linearPartOnS_smul]
      simp only [val_smul, org, val_toPl_eq_idem_smul, idem_compl, idem_cell X b lev, mulVec_add, mulVec_smul]
      match_scalars <;> have := idem_sq S <;> grind only
  · ext; rw [radTr, fibrewiseCupProduct, h.deg _ (by simp; omega), zero_integ]; rfl
  · rw [radTr, cob_fibrewiseCupProduct _ (by exact nil) (by exact fun _ => h.dist _) (by exact fun _ => sch _ V t)]
    have z (s : List (RVx n X b)) (q) := (cob_map Prod.snd _ s).symm.trans (c.closed _ _ trivial (te t q))
    simp only [fibrewiseCupProduct, z, integ_zero (h.dist _).empty, mul_zero, add_zero]
    exact integ_eq_zero (sch _ V t) fun U u _ => (cob_map _ (tr · U) _).symm.trans (h.closed _ U u)

set_option maxHeartbeats 500000 in
open Kron.MonicAffineCocycles in
open scoped Pointwise in
theorem isUnit_kuhn_radicalTrace_nilpotent : ∃ (x : RVx n X b) (t : Fin (2 * (deg K * n)) → Fin n → K) (U : _), IsTest .univ U ∧ (∀ i, (ArtinSoluble.Z.K.Ad.diag (t i) + ·) '' U = U) ∧
    IsUnit (kuhn (radTr X S b tr · U) fun T => mvR X S b (radicalLeviProduct b (∑ i ∈ T, t i) 1) x) := by
  obtain ⟨P, P0, PR⟩ : ∃ P : ℕ, P ≠ 0 ∧ (P : R) = 0 := ch.1.elim fun j z => ⟨p ^ j, NeZero.ne _, by rwa [Nat.cast_pow]⟩
  obtain ⟨γ, u, U, hU, int, fix, one⟩ : ∃ (γ : _) (u : Fin (deg K * n) → Fin n → K) (U : _), IsTest .univ U ∧ (∀ i, ArtinSoluble.Z.K.Ad.diag (u i) ∈ IntegralAdelicVectors₃ n K) ∧
      (∀ i, (toSupportedOnPlaces _ (ArtinSoluble.Z.K.Ad.diag (P • u i)) + ·) '' U = U) ∧ IsUnit (kuhn (X.cellTr n R S b · U) fun T => rad b (∑ i ∈ T, P • u i) * γ) := by
    obtain ⟨t, U, hU, fix, one⟩ := (Side.isCellTrace (X := X) (n := n) (R := R) (b := b) lev).unit
    obtain ⟨M, M0, int⟩ := ArtinSoluble.Z.K.Ad.absorb (Set.finite_range fun i => ArtinSoluble.Z.K.Ad.diag (t i)).isCompact (isTest_univ_Ints.isOpen.mem_nhds (IntegralAdelicVectors₃ n K).zero_mem)
    obtain ⟨m, hm⟩ : ∃ m : LeviBlockGroup n K, ∀ w, (ad b m).val *ᵥ w = P • M • w := by
      let k := GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (P * M : K) (by simp [M0, P0]))
      exact ⟨(1, if b then k⁻¹ else k), fun w => by ext; cases b <;> simp [val_ad, k, smul_mulVec, mul_assoc, mul_apply, Matrix.natCast_apply]⟩
    have sm (w : Fin n → K) : toSupportedOnPlaces (X.cellPlaces S b) (ArtinSoluble.Z.K.Ad.diag (P • M • w)) = rat (ad b m) • toSupportedOnPlaces (X.cellPlaces S b) (ArtinSoluble.Z.K.Ad.diag w) := by
      rw [← hm, ← toSupportedOnPlaces_mulVec]; exact congrArg _ (funext (RingHom.map_mulVec (algebraMap K (Af K)) _ _))
    refine ⟨levi m, fun i => M • t i, _, test_image (isHomeomorph_smul (rat (ad b m))) hU, fun i => (map_nsmul ArtinSoluble.Z.K.Ad.diag M (t i)).symm ▸ int _ ⟨i, rfl⟩,
      fun i => ?_, isUnit_iff_exists_inv'.2 ⟨X.cellWt R S b (em X m), .trans ?_ one⟩⟩
    · conv_rhs => rw [← fix i]
      simp only [Set.image_image, sm, smul_add]; rfl
    · simp only [← cellTrace_equivariant_nilpotent lev (radicalLeviProduct b 0 m) _ hU, af_pmk_eq_diag_add_mulVec, lq_parabolicMk, map_zero, mulVec_zero, zero_add]
      simp only [kuhn, List.map_ofFn, comp_def, radicalLeviProduct, rad_zero, one_mul, levi_rad, hm, Finset.smul_sum, Finset.mul_sum, mul_smul_comm]
  let I : Set (Col n X b) := Subtype.val ⁻¹' IntegralAdelicVectors₃ n K
  have hI : IsTest .univ I := test_pre closed_val isTest_univ_Ints
  obtain ⟨f, hf⟩ : ∃ f : (Fin n → Af K) →+ Col n X b, ⇑f = fun x => toSupportedOnPlaces _ (idem S • x) := ⟨(toSupportedOnPlaces _).toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (idem S)), rfl⟩
  have fc : Continuous f := by rw [hf]; exact continuous_toPl_supportedOnPlaces.comp' (continuous_const_smul (idem S))
  have fq (q : Col n X b) : f (idem S • q.1) = idem S • q := by simp [hf, smul_smul]
  have sum (x) : (f x).1 + (toSupportedOnPlaces (X.cellPlaces S b) x).1 = x := by
    simp only [hf, val_toPl_eq_idem_smul]
    rw [idem_cell X b lev]; module
  let A := ((IntegralAdelicVectors₃ n K).comap (supportedOnPlaces (Fin n) (lastColumnPlaces X b)).subtype.toAddMonoidHom).comap f
  let B := (AddAction.stabilizer (CellCoordinates₂ n X S b) U).comap (toSupportedOnPlaces _).toAddMonoidHom
  have o : IsOpen (AddAction.stabilizer (CellCoordinates₂ n X S b) U : Set (CellCoordinates₂ n X S b)) := by
    obtain ⟨V, nh, le⟩ := compact_open_separated_add_left hU.compact hU.isOpen subset_rfl
    refine AddSubgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (Filter.inter_mem nh (neg_mem_nhds_zero _ nh)) fun x hx => ?_)
    exact Set.Subset.antisymm ((Set.vadd_set_subset_add hx.1).trans le) fun y hy => ⟨_, le (Set.add_mem_add (Set.mem_neg.1 hx.2) hy), add_neg_cancel_left x y⟩
  obtain ⟨a, t, mem, un⟩ : ∃ (a : _) (t : Fin (deg K * n) → Fin n → K), (∀ i, ArtinSoluble.Z.K.Ad.diag (t i) ∈ A ⊓ B) ∧
      IsUnit (kuhn (tr · I) fun T => (∑ i ∈ T, f (ArtinSoluble.Z.K.Ad.diag (t i)), a)) := by
    obtain ⟨a, t, mem, un⟩ := h.unit
    have lc : IsLocallyConstant fun t : Fin (deg K * n) → Fin n → Af K => kuhn (tr · I) fun T => (∑ i ∈ T, f (t i), part S a) := by
      let _ : TopologicalSpace R := ⊥
      have : DiscreteTopology R := ⟨rfl⟩
      exact (IsLocallyConstant.iff_continuous _).2 (continuous_finset_sum _ fun σ _ => ((h.lc _ hI).continuous.comp (by fun_prop)).zsmul _)
    have oo : IsOpen ((A : Set (Fin n → Af K)) ∩ B) := (hI.isOpen.preimage fc).inter (o.preimage continuous_toPl_supportedOnPlaces)
    obtain ⟨t', m, un⟩ := (DenseRange.piMap fun _ : Fin (deg K * n) => ArtinSoluble.Z.K.Ad.dense_diag).exists_mem_open
      ((isOpen_set_pi Set.finite_univ fun _ _ => oo).inter (lc {r | IsUnit r})) ⟨fun i => idem S • (t i).1, fun i _ =>
        ⟨Set.mem_of_eq_of_mem (s := I) (fq _) ((idem_smul_mem_Ints_iff S).2 (mem i)).2, (congrArg (· +ᵥ U) (toPl_cellPlaces_idem_smul_col lev (t i))).trans (zero_vadd _ U)⟩, by
          rw [← funext h.onS, Kron.kuhn_map _ _ (tr · I)] at un
          simpa only [Set.mem_preimage, Set.mem_setOf, fq, Prod.map_apply, Finset.smul_sum] using un⟩
    exact ⟨_, t', fun i => m i trivial, un⟩
  have mu (i) : u i ∈ A.comap ArtinSoluble.Z.K.Ad.diag := by
    show (f _).1 ∈ IntegralAdelicVectors₃ n K
    simp only [hf, val_toPl_eq_idem_smul]; exact ((idem_smul_mem_Ints_iff (lastColumnPlaces X b)).2 ((idem_smul_mem_Ints_iff S).2 (int i)).2).2
  have mt : ∀ i, Sum.elim t (P • u) i ∈ A.comap ArtinSoluble.Z.K.Ad.diag ∧ Sum.elim t (P • u) i ∈ B.comap ArtinSoluble.Z.K.Ad.diag := Sum.forall.2 ⟨mem, fun i => ⟨nsmul_mem (mu i) P, fix i⟩⟩
  let α (s : List (Fin n → K)) := tr (s.map fun w => (f (ArtinSoluble.Z.K.Ad.diag w), a)) I
  let β (s : List (Fin n → K)) := X.cellTr n R S b (s.map (rad b · * γ)) U
  have fixI (x) (m : x ∈ A) : (f x + ·) '' I = I := vadd_coe_set (s := (IntegralAdelicVectors₃ n K).comap (supportedOnPlaces (Fin n) (lastColumnPlaces X b)).subtype.toAddMonoidHom) m
  have key := tor_append α β (Sum.elim t (P • u)) _ (fun i => (mt i).2) (fun x (m : (toSupportedOnPlaces _ (ArtinSoluble.Z.K.Ad.diag x) + ·) '' U = U) s => by
    have := cellTrace_equivariant_nilpotent (R := R) lev (radicalLeviProduct b x 1) (s.map (rad b · * γ)) hU
    simp only [af_pmk_eq_diag_add_mulVec, lq_parabolicMk, map_one, one_smul, mulVec_zero, add_zero, m] at this
    simpa [Side.cellWt, β, radicalLeviProduct, comp_def, rad_add, mul_assoc] using this) fun v i j e => by
    obtain ⟨F, hF⟩ := Tori.exists_alt (0 : Fin n → K) (L := A.comap ArtinSoluble.Z.K.Ad.diag) (c := α) (by
      have x : Kron.EulerLocalisation.D α = 0 := funext fun s => (cob_map _ (tr · I) s).symm.trans (h.closed _ I hI)
      have y : ∀ w ∈ A.comap ArtinSoluble.Z.K.Ad.diag, Kron.EulerLocalisation.T w α = α := fun w m => funext fun s => by
        refine .trans (?_ : α (s.map (w + ·)) = _) (h.eqv (f (ArtinSoluble.Z.K.Ad.diag w)) 1 _ I hI)
        simp only [one_smul, fixI _ m]; simp [α, comp_def]
      first | exact ⟨x, y⟩ | exact ⟨y, x⟩) (deg K * n)
    let v' (k) : A.comap ArtinSoluble.Z.K.Ad.diag := ⟨_, (mt (v k)).1⟩
    have := F.map_update_smul v' i P ⟨_, mu j⟩
    rw [show (P : ℤ) • (⟨u j, mu j⟩ : A.comap ArtinSoluble.Z.K.Ad.diag) = v' i from Subtype.ext (by simp [v', e]), update_eq_self, hF, ← Kron.EulerLocalisation.kuhn_eq] at this
    simpa [PR, tor, v'] using this
  let V := f ⁻¹' I ∩ toSupportedOnPlaces _ ⁻¹' U
  have hV (q w) : (q, w) ∈ cone X S b V ↔ q ∈ I ∧ w ∈ U := by
    have z : f w.1 = 0 := Subtype.ext (by simpa using sum w.1)
    simp only [cone, V, Set.mem_setOf, Set.mem_inter_iff, Set.mem_preimage, map_add, fq, z, toPl_cellPlaces_idem_smul_col lev, toPl_val_eq_self, zero_add, add_zero, ← and_assoc]
    exact and_congr_left' (idem_smul_mem_Ints_iff S)
  rw [two_mul]
  refine ⟨((0, a), γ), Sum.elim t (P • u) ∘ finSumFinEquiv.symm, V, test_pre (LeftInverse.isClosedEmbedding
    (f := fun z : Col n X b × CellCoordinates₂ n X S b => z.1.1 + z.2.1) (g := fun x => (f x, toSupportedOnPlaces _ x)) sum (by fun_prop) (fc.prodMk continuous_toPl_supportedOnPlaces)) (hI.prod hU).univ,
    fun i => Set.ext fun x => ?_, ?_⟩
  · have m := mt (finSumFinEquiv.symm i)
    simpa only [V, Set.image_add_left, Set.mem_preimage, Set.mem_inter_iff, map_add, map_neg, Function.comp_apply] using
      and_congr (Set.ext_iff.1 (fixI _ m.1) (f x)) (Set.ext_iff.1 (show (toSupportedOnPlaces _ (ArtinSoluble.Z.K.Ad.diag _) + ·) '' U = U from m.2) (toSupportedOnPlaces _ x))
  refine (congrArg IsUnit ?_).mpr (un.mul one)
  refine .trans (.trans (Kron.kuhn_map _ (fun w => mvR X S b (radicalLeviProduct b w 1) ((0, a), γ)) _).symm (Kron.kuhn_congr fun s l _ => ?_)) (key.trans ?_)
  · have q (r) : (fun q => X.cellTr n R S b r (Prod.mk q ⁻¹' cone X S b V)) = fun q => if q ∈ I then X.cellTr n R S b r U else 0 := by
      ext q; by_cases m : q ∈ I <;> simp [Set.preimage, hV, m, ((cell_co n R X b lev).dist r trivial).empty]
    rw [radTr, fibrewiseCupProduct, q, List.length_map, show s.length - deg K * n = deg K * n + 1 by omega, show s.length - (deg K * n + 1) = deg K * n by omega]
    refine Eq.trans (by convert integ_ite (h.dist _).empty I _) ?_
    simp only [← List.map_take, ← List.map_drop, List.map_map, comp_def, mvR, org, linearPartOnS, MonoidHom.comp_apply, lq_parabolicMk, af_pmk_eq_diag_add_mulVec, map_one]
    simp [α, β, hf, radicalLeviProduct]
  · simp only [tor, α, β, kuhn, List.map_ofFn, comp_def, map_sum, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply]

theorem exists_isRadicalTrace_nilpotent : ∃ fr : GeneralLinearOver K (n + 1) → RVx n X b, (∀ (γ : par (endSub n K b)) g, fr (γ.1 * g) = mvR X S b γ (fr g)) ∧
    IsRadTr b fun s => radTr X S b tr (s.map fr) := by
  obtain ⟨x, t, U, hU, fix, un⟩ := isUnit_kuhn_radicalTrace_nilpotent lev h ch
  have c := isCocycle_radicalTrace_nilpotent lev h ch
  have e (γ : par (endSub n K b)) (g) : mvR X S b (ret _ (γ.1 * g)) x = mvR X S b γ (mvR X S b (ret _ g) x) := by
    simp [mvR, ret_mul, origin_mul_eq_add_smul, mul_smul, mul_assoc, add_assoc]
  refine ⟨fun g => mvR X S b (ret _ g) x, e, ⟨⟨c.nil, fun _ => c.dist _, fun _ => c.supp _, ?_⟩, fun s l => c.deg _ (by simpa),
    fun s U a t => (cob_map _ (radTr X S b tr · U) s).symm.trans (c.closed _ U a t)⟩, t, U, hU, fix, ?_⟩
  · rintro _ ⟨γ, rfl⟩ s U a t
    rw [← c.sym _ ⟨γ, rfl⟩ (s.map _) U a t]
    simp only [List.map_map, comp_def, e]; rfl
  · have r (w : Fin n → K) : ret _ (rad b w) = radicalLeviProduct b w 1 := .trans (by simp [radicalLeviProduct]) (ret_val (radicalLeviProduct b w 1))
    simpa only [Kron.kuhn_map _ _ (radTr X S b tr · U), r] using un

end ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
end
