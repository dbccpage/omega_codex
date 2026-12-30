import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.FaceComparison
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open ArtinAllFields.Ch _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.Rat.CompressionRigidity
open ArtinAllFields.Zeta (inc mass)
open ArtinAllFields.EF.Op.Bd.One (pl leviVertex_eq_of_endSub_mem_flag cell_eq sub_eq)
open Function

variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {W : Type} [AddCommGroup W] [Module R W] {π : Submodule R (GA K n → W)}


variable (X S) in
abbrev plainP : Module.End R (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch := (X.one S 1).map (X.one S 1) (fun v => .plain v.g) id

variable (X S) in
theorem isMap_plain : (X.one S (1 : (Af K)ˣ →* Rˣ)).IsMap (X.one S 1) id (fun v => .plain v.g) id :=
  ⟨fun _ _ => Vx.ext rfl (Set.image_empty _).symm, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl,
    fun s _ a m => by simp only [Side.one, Side.ord, Side.sys, Side.alive, Side.Allows] at m ⊢; exact m,
    fun s _ a m z => by simp only [Side.one, Side.ord, Side.sys, Side.alive, Side.Allows] at z ⊢; simpa using z⟩

theorem plain_sim (h : (hyp X S π).Ok 1) : ArtinAllFields.Zeta.FrameConstruction.Sim R
    (fun z : (hyp X S π).low.Ch ⊗[R] (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch => (plainP X S (R := R)).lTensor _ z) fun z => z := by
  have x : (X.one S (1 : (Af K)ˣ →* Rˣ)).IsMap (X.one S 1) id id id := ⟨by simp, fun _ _ => ⟨by simp, by simp⟩, by simp, by simp, by simp⟩
  have H := (isMap_plain X S (R := R)).prism x X.valid_sys X.valid_sys fun s _ a m =>
    ⟨by simp only [Side.one, Side.ord, Side.sys, Side.alive, Side.Allows] at m ⊢; exact m,
     fun z => by simp only [Side.one, Side.ord, Side.sys, Side.alive, Side.Allows] at z ⊢; simpa using z⟩
  have a : (X.one S (1 : (Af K)ˣ →* Rˣ)).map (X.one S 1) id id = .id := Sys.hom_ext fun s _ a m => by simp [x.map_of m]
  rw [a] at H
  have hLo := (ArtinAllFields.Zeta.FrameConstruction.ord_low h).dg
  have hC := (ArtinAllFields.Zeta.FrameConstruction.ord_one (χ := 1) h).dg
  exact (ArtinAllFields.Zeta.FrameConstruction.sim_map hLo hC IsHom.id (ArtinAllFields.Zeta.FrameConstruction.Sim.of H)).congr (fun z => rfl) fun z => by simp

theorem leviAW_map_plain_vertex (h : (hyp X S π).Ok 1) (r) : ∀ f ∈ Face.lcoef p S (Face.pair π (unit R X S W)), f ∈ (X.leviSys S π 1 ⟨∅, ∅⟩).sub (List.map pl r) ∧
    X.leviAlexanderWhitney₂ S π 1 ⟨∅, ∅⟩ (Sys.of _ (List.map pl r) f) =
      (plainP X S (R := R)).lTensor _ (TensorProduct.map (inc (Face.low X S π) (hyp X S π).low) (inc (Face.low X S (unit R X S R)) (X.one S 1))
        (Face.leviAlexanderWhitney X S (Face.pair π (unit R X S W)) (LinearMap.lsmul R W).flip π (unit R X S R) (Sys.of _ r f))) := by
  have pr := Face.isProd_left (X := X) π h.toIsChar
  refine pr.induct (fun f a g c => ⟨Submodule.mem_sup_left (Submodule.subset_span ⟨f, a, g, c, rfl⟩), ?_⟩) fun f a g c x y => ⟨add_mem x.1 y.1, ?_⟩
  · rw [(pr.kunneth X).1 r f a g c]
    refine (h.kunneth.2.1 _ f a g c).trans ?_
    rw [map_sum, map_sum, List.length_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [TensorProduct.map_tmul, LinearMap.lTensor_tmul, inc_of (low_eq X S π) a, inc_of (one_eq R X S) c]
    have c1 : g ∈ (X.one S (1 : (Af K)ˣ →* Rˣ)).sub (List.map Prod.snd (List.drop k r)) := by
      simp only [Side.one, Side.ord, Side.sys, Side.alive, Side.Allows]
      exact c
    rw [(isMap_plain X S).map_of c1]
    simp only [← List.map_take, ← List.map_drop, List.map_map, id]
    rfl
  · rw [Face.of_add a c, ((Sys.isCo_of _).lin _).1 _ x.1 _ y.1]
    simp only [LinearMap.map_add, x.2, y.2]

theorem transfer0 {R M Z Y L : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup Z] [Module R Z] [AddCommGroup Y] [Module R Y]
    [AddCommGroup L] [Module R L] [DifferentialGrading M] [DifferentialGrading Z] [DifferentialGrading Y] [DifferentialGrading L] {g : ℤ}
    (m : IsDifferentialGraded R M) (z : IsDifferentialGraded R Z) {s : M →ₗ[R] Z} (hs : IsHom 0 s) (bij : Function.Bijective s) {t : Z →ₗ[R] Y} {c : M →ₗ[R] Y}
    {r : R} (H : Htpy R g (t ∘ₗ s) fun x => r • c x) {q : Y →ₗ[R] L} (hq : IsHom 0 q) {a : Z →ₗ[R] L} (e : a ∘ₗ s = q ∘ₗ c) :
    Htpy R g (fun x => q (t x)) fun x => r • a x := by
  obtain ⟨i, hi, si⟩ := exists_factor (g := 0) m z hs bij.1 (u := .id) ⟨fun _ _ => by simp, fun _ => rfl⟩ bij.2
  replace e (x) : q (c x) = a (s x) := LinearMap.congr_fun e.symm x
  replace H : Htpy R g t fun x => r • c (i x) := ((H.right hi).cast (by simp)).congr (by simp [si])
  exact ((H.left hq).cast (by simp)).congr (by simp [e, si])

theorem end_cmp (h : (hyp X S π).Ok 1) (b : Bool) : ∃ r : R, ArtinAllFields.Zeta.FrameConstruction.Sim R
    (fun x => TensorProduct.map (inc (Face.low X S π) (hyp X S π).low) (inc (Face.low X S (unit R X S R)) (X.one S 1))
      (Face.endMap X S b (X.ind S π 1) (Face.pair π (unit R X S W)) (LinearMap.lsmul R W).flip π (unit R X S R) {b} x))
    fun x => r • (hyp X S π).endMap 1 b (inc _ _ x) := by
  have st := isStep h
  have tr := Side.isCellTrace (X := X) (n := n) (R := R) (b := b) h.lev
  have k := cocycle_cols tr.cocycle
  have u := unit_cols tr
  rw [show deg K * n = deg K * (n * 1) by simp] at k u
  obtain ⟨v, m, bij⟩ := st.shapiro b
  obtain ⟨r, U⟩ := ArtinAllFields.EF.Op.DualOperator.cap_unique st k u
  rw [← st.toLevi_comp] at U
  have aw := ((Face.isProd_left (X := X) π h.toIsChar).kunneth X).2.1
  have hLo := (ArtinAllFields.Zeta.FrameConstruction.ord_low h).dg
  have hC := (ArtinAllFields.Zeta.FrameConstruction.ord_one (χ := 1) h).dg
  have hΞ : IsHom 0 (TensorProduct.map (inc (Face.low X S π) (hyp X S π).low) (inc (Face.low X S (unit R X S R)) (X.one S 1))) :=
    ArtinAllFields.EF.Op.DualOperator.isHom_map X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂
      (hom_inc (low_eq X S π) X.valid_sys) (hom_inc (one_eq R X S) X.valid_sys)
  have hP : IsHom 0 ((plainP X S (R := R)).lTensor (hyp X S π).low.Ch) :=
    ArtinAllFields.Zeta.FrameConstruction.hom_lTensor hLo hC ((isMap_plain X S).isHom X.valid_sys X.valid_sys)
  have A := transfer0 v.isDifferentialGraded₂ X.valid_rel.isDifferentialGraded₂ (m.isHom v X.valid_rel) bij U
    (q := (plainP X S (R := R)).lTensor (hyp X S π).low.Ch ∘ₗ
      TensorProduct.map (inc (Face.low X S π) (hyp X S π).low) (inc (Face.low X S (unit R X S R)) (X.one S 1)) ∘ₗ
      Face.leviAlexanderWhitney X S _ (LinearMap.lsmul R W).flip _ _)
    (by simp only [LinearMap.coe_comp]; exact hP.comp (hΞ.comp aw)) (a := (hyp X S π).endMap 1 b ∘ₗ inc _ _)
    (Sys.hom_ext fun s ne f a => by
      obtain rfl | sh := Face.parSys_cases a
      · simp only [Sys.of_zero, LinearMap.map_zero]
      have pc := a
      rw [Face.parSys_sub sh] at pc
      have a' : f ∈ (X.parSys S b π 1 ⟨∅, ∅⟩).sub s := by simpa only [Face.parSys, Side.parSys, Face.parCoef, allows_eq h, sub_eq] using a
      have e := LinearMap.congr_fun (h.toLevi_comp b) (Sys.of _ s f)
      rw [LinearMap.comp_apply, (h.shapiro b).2.1.map_of a', (h.isCocycle tr.cocycle).1.cap_of ArtinAllFields.Cx.End.valid_par h.kunneth.1 a'] at e
      simp only [LinearMap.comp_apply]
      rw [m.map_of a, inc_of (ends_eq h b) (m.sub s ne f a), (st.isCocycle k).1.cap_of v Face.valid_levi a,
        ← (leviAW_map_plain_vertex h _ _ (Face.endCap_mem st k _ pc)).2]
      refine congrArg (X.leviAlexanderWhitney₂ S π 1 ⟨∅, ∅⟩) (e.trans ?_)
      rw [mul_one, List.map_map]
      refine congrArg₂ _ (List.map_congr_left fun v m => leviVertex_eq_of_endSub_mem_flag (sh v (List.mem_of_mem_take m))) (funext fun a => ?_)
      simp only [Face.endCap, Side.endCap, ArtinAllFields.EF.Op.Bd.One.wt_eq, cell_eq]
      rw [← ArtinAllFields.Cx.Lc.integ_image (ArtinAllFields.EF.Op.Bd.One.cols (n := n) (X.cellPlaces S b)).surjective]; rfl)
  have hT : IsHom (-(deg K * (n * 1) : ℕ)) (TensorProduct.map (inc (Face.low X S π) (hyp X S π).low) (inc (Face.low X S (unit R X S R)) (X.one S 1)) ∘ₗ
      Face.endMap X S b (X.ind S π 1) (Face.pair π (unit R X S W)) (LinearMap.lsmul R W).flip π (unit R X S R) {b}) := by
    simp only [LinearMap.coe_comp, Face.endMap]
    exact (hΞ.comp (aw.comp (st.isEquiv_toLevi b).toIsHom)).cast (by simp)
  exact ⟨r, (((plain_sim h).right hT).symm.trans ((ArtinAllFields.Zeta.FrameConstruction.Sim.of A).congr (fun x => rfl) fun x => rfl)).congr (fun x => rfl) fun x => rfl⟩
end ArtinAllFieldsProofs.StageKoszulMapReduction
