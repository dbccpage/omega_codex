import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.Homotopies
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Ends
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.Boundary
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.EndOperators
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open Ch _root_.ArtinAllFields.Cx Sh
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
open Lc Function Op.Bd.One
open ArtinAllFields.Zeta (inc mass)
variable {W L : Type} [AddCommGroup W] [Module R W] [AddCommGroup L] [Module R L] [DifferentialGrading L] {π : Submodule R (GA K n → W)} {b : Bool}

section
variable {Φ Ψ : OrdinaryCoefficientSystem n K R W} (e : Φ = Ψ)
include e
theorem isMap_eq : Φ.IsMap Ψ id id id := e ▸ ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, by simp, by simp⟩
theorem inc_of {s f} (m : f ∈ Φ.sub s) : inc Φ Ψ (Φ.of s f) = Ψ.of s f := ((isMap_eq e).map_of m).trans (by simp)
omit e in
theorem inc_self : inc Φ Φ = .id := Sys.hom_ext fun _ _ _ => inc_of rfl
theorem inc_inc (x) : inc Ψ Φ (inc Φ Ψ x) = x := by subst e; rw [inc_self]; rfl
theorem hom_inc (v : Φ.Valid) : IsHom 0 (inc Φ Ψ) := (isMap_eq e).isHom v (e ▸ v)

theorem same {Y Y' : OrdinaryCoefficientSystem n K R W} (e' : Y' = Y) {T : Module.End R Y.Ch} {T' : Module.End R Y'.Ch} (c : ∀ x, inc Y' Y (T' x) = T (inc Y' Y x)) {F : Module.End R Ψ.Ch}
    (hF : IsHom 0 F) (k : inc Ψ Y ∘ₗ F = T ∘ₗ inc Ψ Y) {g} {a : Ψ.Ch →ₗ[R] L} {G : Module.End R L}
    (H : ∀ F : Module.End R Φ.Ch, IsHom 0 F → inc Φ Y' ∘ₗ F = T' ∘ₗ inc Φ Y' → Htpy R g ((a ∘ₗ inc Φ Ψ) ∘ F) (G ∘ (a ∘ₗ inc Φ Ψ))) : Htpy R g (a ∘ F) (G ∘ a) := by
  subst e e'
  rw [inc_self] at c H
  exact H F hF (k.trans (LinearMap.ext fun _ => (c _).symm))
end

theorem cocycle_cols {g tr} (k : (X.cellSite n R S b).IsCocycle g tr) : (Face.cellSite n 1 R X S b).IsCocycle g fun s U => tr s (cols _ '' U) := by
  have t {U} (t : Kron.IsTest .univ U) : Kron.IsTest .univ (cols (n := n) (X.cellPlaces S b) '' U) := t.image _ (Set.mapsTo_univ _ _)
  refine ⟨⟨funext fun _ => congrFun k.nil _, fun s a => (k.dist s a).image _ (Set.mapsTo_univ _ _), fun s U a u j => k.supp _ _ a (t u) (by simp [Set.disjoint_univ.1 j]), ?_⟩,
    fun s l => funext fun _ => congrFun (k.deg _ l) _, fun s U a u => k.closed _ _ a (t u)⟩
  rintro _ ⟨⟨γ, hγ⟩, rfl⟩ s U a u
  refine .trans ?_ (k.sym _ ⟨⟨γ, by rwa [← sub_eq]⟩, rfl⟩ s _ a (t u))
  obtain ⟨w, m, rfl⟩ := (Face.mem_par_end b).1 hγ
  simp only [Face.split_eq, split_par]
  refine congrArg₂ _ (Op.Bd.One.wt_eq _) (congrArg _ (Set.image_comm fun z => ?_))
  rw [_root_.map_mul, Face.rat_rad, Face.rat_levi, mul_assoc, Face.levi_rad, ← mul_assoc, ← Face.rad_add, Face.split_eq, val_cols, ← rad_eq,
    mul_assoc, Face.levi_rad, ← mul_assoc, ← Face.rad_add, split_par]; rfl

theorem unit_cols {tr} (k : X.IsCellTrace (n := n) (R := R) S b tr) : Op.DualOperator.HasUnit (deg K * n) fun s U => tr s (cols (X.cellPlaces S b) '' U) := by
  obtain ⟨t, U, u, st, e⟩ := k.unit
  refine ⟨fun i j => t i j.1, (cols _).symm '' U, u.image _ (Set.mapsTo_univ _ _), fun i => .trans (by simp only [Set.image_image]; rfl) (congrArg ((cols _).symm '' ·) (st i)), ?_⟩
  simp only [Set.image_image, Homeomorph.apply_symm_apply, Set.image_id', rad_eq]
  convert e with T
  exact funext fun _ => by simp [col]

variable (X S π) in
abbrev hyp : Zeta.Hyp n R X S := ⟨W, π, ⟨∅, ∅⟩⟩
variable (X S R W) in
abbrev unit : Submodule R (GA K 1 → W) := X.principalSeriesAt W S fun _ => (1 : (Af K)ˣ →* Rˣ)

theorem mem_unit {g} : g ∈ unit R X S W ↔ ∀ t a, g (a * part S t) = g a := by
  have this (t) : X.wt S (fun _ : Fin 1 => (1 : (Af K)ˣ →* Rˣ)) t = 1 := by simp [Side.wt]
  exact ⟨fun h t a => by simpa [this] using h t _ ((BorelIwasawa.isTri_one X).2 rfl) a, fun h _ _ _ _ => by simp [this, h]⟩

variable (X S π) in
theorem low_eq : Face.low X S π = (hyp X S π).low := congrArg (X.sys _) (by simp [Side.allow])
variable (R X S) in
theorem one_eq : Face.low X S (unit R X S R) = X.one S 1 := by
  simp only [Face.low, Side.one, Side.ord, Side.sys, Side.alive, Side.Allows, ← or_assoc, triv, true_or]

variable (X S π) in
def ctr : (Face.low X S π).Ch ⊗[R] (Face.low X S (unit R X S R)).Ch →ₗ[R] (hyp X S π).low.Ch := Zeta.FrameConstruction.tot _ ∘ₗ TensorProduct.map (inc _ _) (inc _ _)

theorem ctr_tmul_eq_mass_smul (x y) : ctr X S π (x ⊗ₜ y) = mass R X S (inc _ _ y) • inc _ _ x := Zeta.FrameConstruction.tot_tmul ..

variable (h : (hyp X S π).Ok 1)
include h

theorem isHom_ctr : IsHom 0 (ctr X S π) := (Zeta.FrameConstruction.hom_tot h).comp <| Op.DualOperator.isHom_map X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂
  (hom_inc (low_eq X S π) X.valid_sys) (hom_inc (one_eq R X S) X.valid_sys)

theorem allows_eq (E) (F : CoordSubspace K (n + 1)) (a) : X.Allows (X.allow S (Face.types n 1 E)) F a ↔ X.Allows (X.allow S (step n ⟨∅, ∅⟩ E)) F a := by
  rw [EndAndLeviPositions.allows_iff h.lev, EndAndLeviPositions.allows_iff h.lev]
  refine exists_congr fun T => and_congr_right fun t => or_congr_right' fun a => or_congr_right' fun c => and_congr ?_ (by simp [Face.types, step, Face.endType, Cx.endType])
  have le := (EndAndLeviPositions.type_subset h.lev t).1
  suffices T = {n} ∨ T = Finset.range n ↔ T ∩ .range n = ∅ ∨ T ∩ .range n = .range n by simpa [Face.types, step, Face.endType] using this
  clear t h
  refine ⟨by rintro (rfl | rfl) <;> simp, Or.imp (fun e => ?_) fun e => ?_⟩ <;>
    simp only [Finset.ext_iff, Finset.subset_iff, Finset.mem_inter, Finset.mem_range, Finset.notMem_empty, Finset.mem_singleton] at a c le e ⊢ <;> grind

theorem high_eq (E) : Face.high (n' := 1) X S (X.ind S π 1) E = (hyp X S π).high 1 E := by
  simp only [Face.high, Zeta.Hyp.high, Side.high, Side.sys, Side.alive, allows_eq h]

theorem ends_eq (b) : Face.ends (n' := 1) X S (X.ind S π 1) {b} = (hyp X S π).edge 1 b := by
  simp only [Face.ends, Zeta.Hyp.edge, Side.ends, Side.rel, Side.sys, Side.alive, allows_eq h]

theorem isStep : Face.IsStep X S (X.ind S π 1) (Face.pair π (unit R X S W)) := by
  refine ⟨h.lev, h.nil, h.pos, one_ne_zero, congrArg _ (Submodule.ext fun f => ?_)⟩
  have ep (x : (Af K)ˣ) : eps p X.P R (part S x) = eps p X.P R x := by
    simp only [eps, MonoidHom.comp_apply, part_part, Set.inter_eq_left.2 (X.nonempty.2.1.trans h.lev.wild)]
  have wt (x : GA K n) (y : GA K 1) (w : W) : Face.cellWt R X S false (x, y) • w = (eps p X.P R (X.cls x)⁻¹ : R) • eps p X.P R (X.cls y) ^ n • w := by
    rw [Op.Bd.One.wt_eq]; simp [Side.cellWt, div_eq_inv_mul, mul_smul, Units.smul_def]
  have tw (y : GA K 1) (w : W) : ((1 * eps p X.P R ^ n)⁻¹ (part S (X.cls y)) : R) • w = (eps p X.P R (X.cls y) ^ n)⁻¹ • w := by simp [ep, Units.smul_def]
  refine ⟨fun m a => ⟨fun w => by rw [rad_eq, (m a).1], ?_⟩, fun m a =>
    ⟨fun w => by have := (m a).1 (w ∘ Prod.fst); rwa [rad_eq] at this, fun y => ?_, by simpa [wt, levi_eq] using (m a).2.1 1⟩⟩
  · have key (x y) : Face.cellWt R X S false (x, y) • f (a * part S (Op.levi (x, y))) = (eps p X.P R (X.cls x)⁻¹ : R) • f (a * part S (Cx.levi (x, 1))) := by
      have := (m (a * part S (Cx.levi (x, 1)))).2.1 y
      rw [mul_assoc, ← _root_.map_mul, ← _root_.map_mul, Prod.mk_mul_mk, mul_one, one_mul y, tw] at this
      rw [wt, levi_eq, this, smul_inv_smul]
    exact ⟨fun y => by simp only [key]; exact (m a).2.2, fun x => mem_unit.2 fun _ _ => by simp only [key]⟩
  rw [tw, eq_inv_smul_iff]
  simpa [wt, cls_part, ep, levi_eq, part_levi, part_part, Prod.mk_one_one] using mem_unit.1 ((m a).2.2 1) y 1

theorem eq_ctr_leviAW (r) : ∀ f ∈ Face.lcoef p S (Face.pair π (unit R X S W)), f ∈ (X.leviSys S π 1 ⟨∅, ∅⟩).sub (List.map pl r) ∧
    Zeta.FrameConstruction.tot (hyp X S π) (X.leviAlexanderWhitney₂ S π 1 ⟨∅, ∅⟩ (Sys.of _ (List.map pl r) f)) =
      ctr X S π (Face.leviAlexanderWhitney X S (Face.pair π (unit R X S W)) (LinearMap.lsmul R W).flip π (unit R X S R) (Sys.of _ r f)) := by
  have pr := Face.isProd_left (X := X) π h.toIsChar
  refine pr.induct (fun f a g c => ⟨Submodule.mem_sup_left (Submodule.subset_span ⟨f, a, g, c, rfl⟩), ?_⟩) fun f a g c x y => ⟨add_mem x.1 y.1, ?_⟩
  · rw [(pr.kunneth X).1 r f a g c]
    refine (congrArg _ (h.kunneth.2.1 _ f a g c)).trans ?_
    rw [map_sum, map_sum, List.length_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    have ms (s) : mass R X S (Sys.of _ s g) = _ := Zeta.Lat.isCo_mass.desc_of c
    rw [ctr_tmul_eq_mass_smul, Zeta.FrameConstruction.tot_tmul, inc_of (low_eq X S π) a, inc_of (one_eq R X S) c, ms, ms]
    simp only [List.length_map, List.length_drop, ← List.map_take, List.map_map]; rfl
  · rw [Face.of_add a c, ((Sys.isCo_of _).lin _).1 _ x.1 _ y.1]
    simp only [LinearMap.map_add, x.2, y.2]

set_option maxHeartbeats 600000 in
theorem aug_of_face {τ : (hyp X S π).low.Ch →ₗ[R] L} (t : IsHom 0 τ) {F : Module.End R (Face.ends (n' := 1) X S (X.ind S π 1) {b}).Ch} {G : Module.End R L} (hF : IsHom 0 F)
    (hG : IsHom 0 G) {e} (he : e = Face.endMap X S b (X.ind S π 1) (Face.pair π (unit R X S W)) (LinearMap.lsmul R W).flip π (unit R X S R) {b})
    (H : Htpy R (-(deg K * (n * 1) : ℕ)) (fun x => τ (ctr X S π (e (F x)))) fun x => G (τ (ctr X S π (e x)))) :
    Htpy R (-(deg K * (n * 1) : ℕ)) (((τ ∘ₗ (hyp X S π).aug b) ∘ₗ inc _ _) ∘ F) (G ∘ ((τ ∘ₗ (hyp X S π).aug b) ∘ₗ inc _ _)) := by
  have st := isStep h
  have tr := Side.isCellTrace (X := X) (n := n) (R := R) (b := b) h.lev
  have k := cocycle_cols tr.cocycle
  have u := unit_cols tr
  rw [show deg K * n = deg K * (n * 1) by simp] at k u
  obtain ⟨v, m, bij⟩ := st.shapiro b
  obtain ⟨r, U⟩ := Op.DualOperator.cap_unique st k u
  rw [← st.toLevi_comp] at U
  have aw := ((Face.isProd_left (X := X) π h.toIsChar).kunneth X).2.1
  refine transfer v.isDifferentialGraded₂ X.valid_rel.isDifferentialGraded₂ (m.isHom v X.valid_rel) bij (st.isEquiv_toLevi b) ((st.isCocycle k).isHom v Face.valid_levi) U
    (q := τ ∘ₗ ctr X S π ∘ₗ Face.leviAlexanderWhitney X S _ (LinearMap.lsmul R W).flip _ _) (by simp only [LinearMap.coe_comp]; exact t.comp ((isHom_ctr h).comp aw))
    (Sys.hom_ext fun s ne f a => ?_) hF hG (by simpa only [he, Face.endMap, LinearMap.comp_apply] using H)
  obtain rfl | sh := Face.parSys_cases a
  · simp only [Sys.of_zero, LinearMap.map_zero]
  have pc := a
  rw [Face.parSys_sub sh] at pc
  have a' : f ∈ (X.parSys S b π 1 ⟨∅, ∅⟩).sub s := by simpa only [Face.parSys, Side.parSys, Face.parCoef, allows_eq h, sub_eq] using a
  have e := LinearMap.congr_fun (h.toLevi_comp b) (Sys.of _ s f)
  rw [LinearMap.comp_apply, (h.shapiro b).2.1.map_of a', (h.isCocycle tr.cocycle).1.cap_of Cx.End.valid_par h.kunneth.1 a'] at e
  simp only [LinearMap.comp_apply]
  rw [m.map_of a, inc_of (ends_eq h b) (m.sub s ne f a), (st.isCocycle k).1.cap_of v Face.valid_levi a,
    ← (eq_ctr_leviAW h _ _ (Face.endCap_mem st k _ pc)).2, Zeta.FrameConstruction.aug_apply]
  refine congrArg τ (congrArg (Zeta.FrameConstruction.tot _) (congrArg (X.leviAlexanderWhitney₂ S π 1 ⟨∅, ∅⟩) (e.trans ?_)))
  rw [mul_one, List.map_map]
  refine congrArg₂ _ (List.map_congr_left fun v m => leviVertex_eq_of_endSub_mem_flag (sh v (List.mem_of_mem_take m))) (funext fun a => ?_)
  simp only [Face.endCap, Side.endCap, Op.Bd.One.wt_eq, cell_eq]
  rw [← integ_image (cols (n := n) (X.cellPlaces S b)).surjective]; rfl

end ArtinAllFields.EF.Rat.CompressionRigidity
