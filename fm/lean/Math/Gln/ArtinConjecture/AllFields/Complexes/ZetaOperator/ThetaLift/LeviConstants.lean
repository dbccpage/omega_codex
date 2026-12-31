import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.RadicalTrace
import Gln.ArtinConjecture.AllFields.Chains.Cuts.Main
noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.Zeta.ZetaThetaLift.Tr
open Matrix Ch ArtinAllFields.Cx
open Lc Blk ThetaLiftFlags Function Topology
open EndMap (lq em radKer)
open ArtinSoluble.Z.K (cob_congr cob_map map_cob)
variable {p n q : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S} {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)}
  {W I J : Type} [AddCommGroup W] [Module R W] {b : Bool} {tr : List (GeneralLinearOver K (n + 1)) → Set (Fin n → Af K) → R} {𝒮 : Submodule R W}
  {V : Subgroup (LeviBlockGroup n (Af K))}
  {U : Subgroup (GA K (n + 1))}

variable (X b U) in
abbrev parabolicLattice₄ (z : AdelicParabolicPoint n K) : Set (GA K (n + 1)) := cl X b z • U

theorem isSoft_parabolicLattice (le : ∀ u ∈ V, levi u ∈ U) (o : IsOpen (U : Set (GA K (n + 1)))) (gd : ∀ a : GA K (n + 1), a • (U : Set (GA K (n + 1))) ∈ X.good) :
    IsSoft (X.latAct.comp (par (endSub n K b)).subtype) X.good (permutationRep R (mvP X b)) (mvP X b) (ParabolicTestSpace R V) (parabolicLattice₄ X b U) := by
  have lc : IsLocallyConstant (parabolicLattice₄ X b U) := (lc_coset o).comp_continuous continuous_cl
  refine soft_of stable (fun _ m => (mem_tests_sch_iff.1 m).1.compact) lc (fun _ => gd _) (fun z γ => by rw [parabolicLattice₄, cl_mvP, mul_smul]; rfl) fun h m a => ?_
  obtain ⟨s, -, e⟩ := mem_tests_sch_iff.1 m
  exact mem_tests_sch_iff.2 ⟨isSch_cut s lc a, by simp, fun w u k y => by simp [Set.indicator, parabolicLattice₄, cl_mul, mul_smul, le u k, e w u k]⟩

theorem end_ne (b : Bool) : (if b then n else 0) = 0 ∧ endSub n K b ≠ ⊥ ∨ (if b then n else 0) = n ∧ endSub n K b ≠ ⊤ := by
  have k := mem_endSub (K := K) b (x := Pi.single (Fin.last n) 1)
  cases b
  exacts [.inl ⟨rfl, fun e => by simp [e] at k⟩, .inr ⟨rfl, fun e => by simp [e] at k⟩]

theorem map_mulRight_mvP (m : LeviBlockGroup n (Af K)) (γ) (z : AdelicParabolicPoint n K) : Prod.map (· * m) id (mvP X b γ z) = mvP X b γ (Prod.map (· * m) id z) := by simp [mvP_apply, mul_assoc]

theorem comp_mulRight_mem_SP (m : LeviBlockGroup n (Af K)) (h) (k : h ∈ ParabolicTestSpace R V) : (fun z => h (Prod.map (· * m) id z)) ∈ ParabolicTestSpace R ⊥ :=
  mem_tests_sch_iff.2 ⟨(mem_tests_sch_iff.1 k).1.precomp ((Homeomorph.mulRight m).prodCongr (.refl _)).isClosedEmbedding, by simp, by rintro w _ rfl y; rw [mul_one]⟩

theorem isMap_cl : ((face n X S O b).fibre R (big n X S O).V).IsMap (ParabolicFibreSystem R X (lev n X S O).V (faceFib n K b)) id id fun h z => h (cl X b z) :=
  isMap_pre (cl X b) cl_mvP (fun _ => cl_mem (X := X) b) _

section
variable {G Γ 𝔾 Y : Type} [Group G] [Group Γ] [Group 𝔾] [TopologicalSpace 𝔾] [IsTopologicalGroup 𝔾] {C : CorrespondenceFibre₃ G Γ 𝔾 I} {P : Subgroup G} {𝔎 : Fib P I}
  {Ψ : Sys R Γ J W}

theorem isMap_comp {Γ₁ Γ₂ I₁ I₂ A₁ A₂ : Type} [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂] {Φ₁ : Sys R Γ₁ I₁ A₁} {Φ₂ : Sys R Γ₂ I₂ A₂}
    {q q' π π' f f'} (h' : Φ₂.IsMap Ψ q' π' f') (h : Φ₁.IsMap Φ₂ q π f) : Φ₁.IsMap Ψ (q' ∘ q) (π' ∘ π) fun a => f' (f a) :=
  ⟨by simp [h.act, h'.act], fun s ne => .of_comb fun r a m b k => by rw [(h.lin s ne).comb r m k, (h'.lin _ (by simpa)).comb r (h.sub s ne a m) (h.sub s ne b k)],
    fun γ s ne a m => by rw [h.eqv γ s ne a m]; exact h'.eqv _ _ (by simpa) _ (h.sub s ne a m), fun s ne a m => by simpa using h'.sub _ (by simpa) _ (h.sub s ne a m),
    fun s ne a m k => by simpa using h'.null _ (by simpa) _ (h.sub s ne a m) (h.null s ne a m k)⟩

theorem exists_cycle_lift_of_quasiIso {A : Type} [AddCommGroup A] [Module R A] {Φ : Sys R G I A} {f : Φ.Ch →ₗ[R] Ψ.Ch} {e m : ℤ} (Q : IsQuasiIsomorphism f) (h : IsHom e f) (v : Φ.Valid) (w : Ψ.Valid)
    {x : Ψ.Ch} (dx : x ∈ DifferentialGrading.X (m + e)) (c : d x = 0) : ∃ z ∈ DifferentialGrading.X m, d z = 0 ∧ ∃ y, f z = x + d y := by
  obtain ⟨z, y, c, k⟩ := Q.surj x c
  let δ (m k : ℤ) : R := if k = m then 1 else 0
  have a : ∀ z, d (Φ.scale (δ m) z) = Φ.scale (δ (m - 1)) (d z) ∧ f (Φ.scale (δ m) z) = Ψ.scale (δ (m + e)) (f z) := KunnethModels.ind v.isDifferentialGraded₂
    (fun n z k => by rw [Sys.scale_apply _ k, Sys.scale_apply _ (h.deg k), Sys.scale_apply _ (v.isDifferentialGraded₂.d_mem k), Sys.d_smul, map_smul]; simp [δ]) (by simp +contextual)
  have b : ∀ y, d (Ψ.scale (δ (m + e + 1)) y) = Ψ.scale (δ (m + e)) (d y) := KunnethModels.ind w.isDifferentialGraded₂
    (fun n z k => by rw [Sys.scale_apply _ k, Sys.scale_apply _ (w.isDifferentialGraded₂.d_mem k), Sys.d_smul]; simp [δ, sub_eq_iff_eq_add]) (by simp +contextual)
  refine ⟨Φ.scale (δ m) z, KunnethModels.ind v.isDifferentialGraded₂ (Q := (Φ.scale (δ m) · ∈ DifferentialGrading.X m)) (fun n z k => ?_) (by simp +contextual [add_mem]) z, by rw [(a z).1, c, map_zero],
    Ψ.scale (δ (m + e + 1)) y, by rw [(a z).2, k, b, map_add, Sys.scale_apply _ dx]; simp [δ]⟩
  rw [Sys.scale_apply _ k]
  obtain rfl | o := eq_or_ne (n : ℤ) m
  exacts [v.isDifferentialGraded₂.smul_mem _ k, by simp [δ, o]]

theorem isLoc_comp {G' 𝔾' I' : Type} [Group G'] [Group 𝔾'] [TopologicalSpace 𝔾'] {C' : CorrespondenceFibre₃ G' Γ 𝔾' I'} {act : Γ → J → J} {e e' F}
    (l : C.IsLoc (R := R) act e F) {T : (C.cov R act).Ch →ₗ[R] (C'.cov R act).Ch} (h : IsHom e' T)
    (mem : ∀ (s : List J) (t : List (I × J)), (∀ i ∈ t, i.2 ∈ s) → ∀ a ∈ (C.cov R act).sub t, T (Sys.of _ t a) ∈ Sys.car _ s)
    (eqv : ∀ (γ : Γ) x, Sys.deck _ _ (1, γ) (T x) = T (Sys.deck _ _ (1, γ) x)) : C'.IsLoc act (e + e') fun s => T (F s) := by
  refine ⟨by simp [l.nil], fun s => by rw [← add_assoc]; exact h.deg (l.deg s), fun s => (Submodule.span_le (p := (Sys.car _ s).comap T)).2 ?_ (l.mem s),
    fun γ s => by rw [l.eqv, eqv]⟩
  rintro _ ⟨t, a, m, rfl⟩
  by_cases k : a ∈ (C.cov R act).sub t
  · exact mem s t m a k
  · rw [Sys.of_eq_zero (.inr (.inl k))]; exact Submodule.zero_mem _

theorem face_lift (v : C.Valid) (fa : Cut.Face C.𝔉 𝔎) (w : Ψ.Valid) (k : ∀ s, Ψ.sub s = 𝒮) {U : Subgroup 𝔾} {D good f} (hf : C.𝔉.IsFund (D + 1) C.lat good f)
    (le : C.V ≤ U) (t : Kron.IsTest .univ (U : Set 𝔾)) (gd : ∀ a : 𝔾, a • (U : Set 𝔾) ∈ good) (fin : ∃ T : Finset 𝔾, ∀ a, ∃ γ, ∃ u ∈ U, C.l γ * a * u ∈ T)
    {Φ : Sys R P I (Y → R)} (vΦ : Φ.Valid) {ε : Y → 𝔾} (m : ((C.piece 𝔎).fibre R C.V).IsMap Φ id id fun h y => h (ε y)) (r : R) :
    ∃ (Q : Ψ.Ch →ₗ[R] (C.tot Ψ).Ch) (F : _), IsHom (D + 1 : ℕ) Q ∧ (C.piece 𝔎).IsLoc (R := R) Ψ.act D F ∧ (∀ s, d (F s) = cob F s) ∧ C.toFace Ψ 𝔎 ∘ₗ Q = CorrespondenceFibre₃.real _ Ψ F ∧
      ∀ j, ∃ y, Sys.map _ Φ Prod.fst (fun h y => h (ε y)) (F [j]) =
        𝔎.cls (fun a => (-1) ^ (a.length + 1) • 𝔎.keep (bdry (f a))) (ε · • (U : Set 𝔾)) Φ.of (fun _ => r) + d y := by
  have w₀ := valid_triv w
  obtain ⟨F, l, c⟩ := v.exists_lift w₀ hf le t gd fin ((-1 : ℤ) ^ (D + 1 + 1) • r)
  have h := v.isFace_cov fa w
  have l' := isLoc_comp l.toIsLoc h.isHom (fun s t o a m => h.conn_mem m (Sys.car _ s).toAddSubgroup fun u l _ γ a =>
    Submodule.subset_span ⟨_, a, List.forall_mem_map.2 fun i m => by simpa [w.act_one] using o i (l m), rfl⟩)
    fun γ => by
      have m := (v.piece fa).isMap_deck w₀ γ
      unfold Sys.deck
      rw [show ((C.piece 𝔎).tot (triv R Ψ.act)).act (1, γ) = (C.tot (triv R Ψ.act)).act (1, γ) from congrArg (Prod.map · _) (fa.act 1)] at m ⊢
      exact h.natural h (v.isMap_deck w₀ γ) m fun _ => v.fib.act_one _
  rw [show ((D + 1 : ℕ) : ℤ) + -1 = D by omega] at l'
  refine ⟨_, _, v.isHom_real w k l, l', fun s => by rw [h.isHom.comm, l.closed, map_cob], Sys.hom_ext fun s _ b m => ?_, fun j => ?_⟩
  · have hb t : b ∈ Ψ.sub t := by rwa [k] at m ⊢
    rw [LinearMap.comp_apply, v.real_of w k l.toIsLoc m, (v.piece fa).real_of w k l' m,
      h.natural (v.isFace fa w k) (CorrespondenceFibre₃.isMap_tens w hb) (CorrespondenceFibre₃.isMap_tens w hb) fun _ => rfl]; rfl
  have h₁ : IsFace C.𝔉 𝔎 id id (C.fibre R C.V) ((C.piece 𝔎).fibre R C.V) _ := isFace_sys v.fib fa C.stable
  obtain ⟨y, c⟩ := c j
  refine ⟨((C.piece 𝔎).fibre R C.V).map Φ id (fun h y => h (ε y)) (conn C.𝔉 𝔎 id id _ _ y), (ZetaThetaLift.map_map m CorrespondenceFibre₃.isMap_fst _).symm.trans ?_⟩
  rw [h.natural h₁ CorrespondenceFibre₃.isMap_fst CorrespondenceFibre₃.isMap_fst fun _ => rfl, c, (m.isHom h₁.tgt vΦ).comm, h₁.isHom.comm, map_add, map_add, add_left_inj]
  have z := (Fn.isCh_topCycle_and_del_eq_zero (C.soft le t.isOpen gd) hf.toIsFam (CorrespondenceFibre₃.isSection le t fin ((-1 : ℤ) ^ (D + 1 + 1) • r))).1
  have e x := (Fn.mixed_co fa.valid ((C.piece 𝔎).stable (R := R) (V := C.V)) x).desc_chainOfFun fa.valid (m.isCo Φ.isCo_of)
  simp only [Fn.chainOfFun_funOfChain fa.valid ((C.piece 𝔎).stable (R := R) (V := C.V))] at e
  refine (e _).trans (congrArg 𝔎.sum (funext fun t => congrArg₂ Φ.of t.map_id (funext fun y => (congrFun (co_conn v.fib fa C.stable z.deg t) _).trans ?_)))
  beta_reduce
  rw [z.mixed.funOfChain_chainOfFun v.fib, ← fa.keep_del]
  simp only [Pi.smul_apply, Fib.keep]; split_ifs; swap; simp
  simp only [Pi.smul_apply, (z.sup.lf v.fib).del_apply, Fn.topCycle, ((hf.per [ε y • (U : Set 𝔾)] (by simpa using gd _)).toSup.lf v.fib).del_smul]
  rw [smul_comm, smul_smul _ _ r, ← mul_pow]; simp

end

variable (T : IsRadTr b tr) (n0 : n ≠ 0)
include T n0

section
variable {Ψ : Sys R (GeneralLinearOver K n × GA K 1) J W} (w : Ψ.Valid)
include w

theorem cocycle_cov :
    ((face n X S O b).cov R Ψ.act).IsCocycle ((lev n X S O).cov R Ψ.act) (lq n K b) (Prod.map (toLev b) id) (2 * (deg K * n)) (trCap X b tr) :=
  have h := isCocycle_trCap (X := X) (S := S) (O := O) T n0 (valid_triv w)
  ⟨⟨fun γ => h.act (γ, 1), h.lin, fun γ => h.eqv (γ, 1), h.sub, h.null⟩, h.closed⟩

theorem trace_lift (k : ∀ s, Ψ.sub s = 𝒮) {e F} (l : (face n X S O b).IsLoc (R := R) Ψ.act e F) (c : ∀ s, d (F s) = cob F s) :
    ∃ F', (lev n X S O).IsLoc (R := R) Ψ.act (e + -(2 * (deg K * n) : ℕ)) F' ∧ (∀ s, d (F' s) = cob F' s) ∧ trace X S O b tr Ψ ∘ₗ CorrespondenceFibre₃.real _ Ψ F = CorrespondenceFibre₃.real _ Ψ F' ∧
      ∀ s, Sys.map _ _ Prod.fst id (F' s) = trF X S O b tr (lev n X S O).V (Sys.map _ _ Prod.fst (fun h z => h (cl X b z)) (F s)) := by
  have v : (face n X S O b).Valid := valid_big.piece (face_faceFib n0 b)
  have v' : (lev n X S O).Valid := valid_lev
  have w₀ := valid_triv w
  have h := cocycle_cov (X := X) (S := S) (O := O) T n0 w
  have hom := h.isHom (v.cov w₀) (v'.cov w₀)
  have l' := isLoc_comp l hom (fun s t o a m => by
      rw [h.cap_of (v.cov w₀) (v'.cov w₀) m]
      exact Submodule.subset_span ⟨_, _, List.forall_mem_map.2 fun i m => by exact o i (List.mem_of_mem_take m), rfl⟩)
    fun γ => cap_map h h (v.isMap_deck w₀ γ) (v'.isMap_deck w₀ γ) (v.cov w₀) (v'.cov w₀) (v.cov w₀) (v'.cov w₀) (by simp [cut, fib, tits, Prod.map])
      fun _ a _ t => funext fun m => by simp [-lev_l, trCap, cut, comp_def, Side.cell, mul_assoc]
  refine ⟨_, l', fun s => by rw [hom.comm, c, map_cob], Sys.hom_ext fun s _ x m => ?_, fun s => ?_⟩
  · have hb t : x ∈ Ψ.sub t := by rwa [k] at m ⊢
    rw [LinearMap.comp_apply, v.real_of w k l m, v'.real_of w k l' m]
    refine (cap_map h (isCocycle_trCap T n0 w) (CorrespondenceFibre₃.isMap_tens w hb) (CorrespondenceFibre₃.isMap_tens w hb) (v.cov w₀) (v'.cov w₀) (v.tot w) (v'.tot w) (fun _ => rfl)
      (fun _ a m t => funext fun y => ?_) _).symm
    rw [List.map_id]
    exact (integ_map (dist T _) (isSch_section_of_mem_tests (cl_mem (X := X) b (CorrespondenceFibre₃.mem_sub.1 m).1) y) (LinearMap.toSpanSingleton R W x)).symm
  have a := CorrespondenceFibre₃.isMap_fst (R := R) (C := face n X S O b) (act := Ψ.act)
  have m := isMap_cl (R := R) (n := n) (X := X) (S := S) (O := O) (b := b)
  exact cap_map h (cocycle_face T n0) (isMap_comp m a) CorrespondenceFibre₃.isMap_fst (v.cov w₀) (v'.cov w₀) valid_parabolicFibreSystem v'.fibre (fun _ => rfl)
    (fun _ _ _ _ => funext fun _ => by rw [fI, List.map_map]; rfl) _

end

variable (nil : IsNilpotent (p : R)) (gd : ∀ a : GA K (n + 1), a • (U : Set (GA K (n + 1))) ∈ X.good)
include nil gd
set_option maxHeartbeats 800000

theorem exists_const (le : ∀ u ∈ V, levi u ∈ U) (o : IsOpen (U : Set (GA K (n + 1)))) {D f}
    (hf : (faceFib n K b).IsFund D (X.latAct.comp (par (endSub n K b)).subtype) X.good f) {x : ((lev n X S O).fibre R V).Ch}
    (dg : x ∈ DifferentialGrading.X (D + -(2 * (deg K * n) : ℕ))) (c : d x = 0) {x₀ : ((lev n X S O).fibre R ⊥).Ch}
    (inv : ∀ m, ∃ y, Sys.map _ _ id (fun h y => h (y * m)) x = x₀ + d y) :
    ∃ (r : R) (y : _), trF X S O b tr V ((faceFib n K b).cls f (parabolicLattice₄ X b U) (Sys.of _) fun _ => r) = x + d y := by
  have hom V : IsHom _ (trF X S O b tr V) := (cocycle_face T n0).isHom valid_parabolicFibreSystem valid_lev.fibre
  have so := isSoft_parabolicLattice (R := R) (b := b) le o gd
  have so' := isSoft_parabolicLattice (R := R) (b := b) (V := ⊥) (by rintro _ rfl; rw [map_one]; exact U.one_mem) o gd
  obtain ⟨z, dz, cz, y, e⟩ := exists_cycle_lift_of_quasiIso (qis T nil n0) (hom V) valid_parabolicFibreSystem valid_lev.fibre dg c
  obtain ⟨u, ⟨se, hz⟩, -⟩ := hf.top so dz cz
  have M (m : LeviBlockGroup n (Af K)) := isMap_pre _ (map_mulRight_mvP (X := X) m) (comp_mulRight_mem_SP (R := R) (V := V) m) (faceFib n K b)
  have Mh m := (M m).isHom valid_parabolicFibreSystem valid_parabolicFibreSystem
  have k (m : LeviBlockGroup n (Af K)) : ∃ y, trF X S O b tr ⊥ (Sys.map _ _ id (fun h z => h (Prod.map (· * m) id z)) z) = x₀ + d y := by
    have N := CorrespondenceFibre₃.isMap_right (R := R) (C := lev n X S O) (V := V) (V' := ⊥) m (by rintro _ rfl; exact ⟨V.one_mem, .one_right _⟩)
    obtain ⟨y', e'⟩ := inv m
    rw [← cap_map (cocycle_face T n0) (cocycle_face T n0) (M m) N valid_parabolicFibreSystem valid_lev.fibre valid_parabolicFibreSystem valid_lev.fibre (fun _ => rfl)
      (by intros; rw [List.map_id]; rfl), e, map_add, e', ← (N.isHom valid_lev.fibre valid_lev.fibre).comm, add_assoc, ← map_add]
    exact ⟨_, rfl⟩
  choose y' k using k
  have s (m : LeviBlockGroup n (Af K)) := cls_pre _ (map_mulRight_mvP m) (comp_mulRight_mem_SP m) hf.toIsFam so so' se hz
  have rt (m : LeviBlockGroup n (Af K)) (w) : u (m, w) = u (1, w) := by
    obtain ⟨t, ht⟩ := (qis (X := X) (S := S) (O := O) (V := ⊥) T nil n0).inj
      (Sys.map _ _ id (fun h z => h (Prod.map (· * m) id z)) z - Sys.map _ _ id (fun h z => h (Prod.map (· * 1) id z)) z) (y' m - y' 1)
      (by rw [map_sub, (Mh m).comm, (Mh 1).comm, cz, map_zero, map_zero, sub_self]) (by rw [map_sub, map_sub, k, k, add_sub_add_left_eq_sub])
    obtain ⟨s₁, t', e⟩ := s 1
    simpa using congrFun ((hf.top so' (add_zero (D : ℤ) ▸ (Mh m).deg dz) (by rw [(Mh m).comm, cz, map_zero])).unique (s m)
      ⟨s₁, t' + t, by rw [map_add, ← add_assoc, ← e, ht, add_sub_cancel]⟩) (1, w)
  have : u = fun _ => u (1, 0) := funext fun ⟨m, w⟩ => by
    obtain ⟨γ, a, c⟩ := (isDense (p := p) (b := b)).dense.mem_nhds (((Continuous.prodMk_right (1 : LeviBlockGroup n (Af K))).tendsto w).eventually
      ((((lc_coset o).comp_continuous (continuous_cl (X := X) (b := b))).eventually_eq _).and ((mem_tests_sch_iff.1 (se.cut (parabolicLattice₄ X b U (1, w)))).1.smooth.eventually_eq _)))
    rw [Set.indicator_of_mem (by exact a), Set.indicator_of_mem (by exact rfl)] at c
    rw [rt, ← c]
    simpa only [prep_apply_eq_mv_inv, inv_inv, mvP_of_mem_ker, add_zero] using congrFun (se.inv γ.1⁻¹) (1, 0)
  obtain ⟨t, rfl⟩ := hz
  exact ⟨u (1, 0), y - trF X S O b tr V t, by rw [← this, map_sub, ← add_sub_assoc, ← e, map_add, (hom V).comm, add_sub_cancel_right]⟩

theorem _root_.ArtinAllFields.Zeta.ZetaThetaLift.exists_theta (le : (big n X S O).V ≤ U) (t : Kron.IsTest .univ (U : Set (GA K (n + 1)))) {Ψ : Sys R (GeneralLinearOver K n × GA K 1) J W} (w : Ψ.Valid)
    (k : ∀ s, Ψ.sub s = 𝒮) (j : J) {F} (l : (lev n X S O).IsLift (R := R) Ψ.act (dimX K n + (deg K - 1)) F) : 
    ∃ Q : Ψ.Ch →ₗ[R] ((big n X S O).tot Ψ).Ch, IsHom (dimX K (n + 1)) Q ∧
    Htpy R (dimX K n + (deg K - 1)) (trace X S O b tr Ψ ∘ₗ (big n X S O).toFace Ψ (faceFib n K b) ∘ₗ Q) (CorrespondenceFibre₃.real _ Ψ F) := by
  have : NeZero n := ⟨n0⟩
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_one_of_ne_zero (show dimX K (n + 1) ≠ 0 by simp [dimX])
  have e : (dimX K n + (deg K - 1) : ℤ) = D + -(2 * (deg K * n) : ℕ) := by simp only [dimX, deg] at hD ⊢; zify at hD; push_cast; linarith
  have hf := X.isFund (n + 1) n
  rw [hD] at hf ⊢; rw [e] at l ⊢
  have := X.totallyComplex
  have hf' := Cut.isFund_face (α := X.latAct) (good := X.good) (fun _ => id) (X.isFund (n + 1) n) (end_ne b)
  rw [hD, Nat.add_sub_cancel] at hf'
  have le' (u) (m : u ∈ (lev n X S O).V) := le (levi_mem (X := X) (u := u) m)
  have f := (CorrespondenceFibre₃.isMap_fst (C := lev n X S O)).isHom (valid_lev.cov (valid_triv w)) valid_lev.fibre
  have hom : IsHom _ (trF X S O b tr (lev n X S O).V) := (cocycle_face T n0).isHom valid_parabolicFibreSystem valid_lev.fibre
  obtain ⟨r, y, hy⟩ := exists_const (S := S) (O := O) T n0 nil gd le' t.isOpen hf' (x := Sys.map _ _ Prod.fst id (F [j]))
    (by simpa only [List.length_singleton, Nat.cast_one, sub_self, zero_add, add_zero] using f.deg (l.deg [j]))
    (by rw [f.comm, l.closed]; simp [cob, l.nil]) (x₀ := Sys.map _ _ Prod.fst id (F [j])) fun m => by
      rw [ZetaThetaLift.map_map (CorrespondenceFibre₃.isMap_right m (by rintro _ rfl; exact ⟨one_mem _, .one_right _⟩)) CorrespondenceFibre₃.isMap_fst]; exact l.const j m
  obtain ⟨Q, F₁, hQ, l₁, c₁, e₁, z₁⟩ := face_lift valid_big (face_faceFib n0 b) w k hf le t gd (X.finite_classes t.isOpen) valid_parabolicFibreSystem isMap_cl r
  obtain ⟨F₂, l₂, c₂, e₂, z₂⟩ := trace_lift T n0 w k l₁ c₁
  refine ⟨Q, hQ, ?_⟩
  rw [e₁, e₂]
  refine valid_lev.htpy_real w k (fun m lt x dx c => ?_) l₂ l.toIsLoc c₂ l.closed fun i => ?_
  · obtain ⟨z, dz, cz, y, e⟩ := exists_cycle_lift_of_quasiIso (m := m + (2 * (deg K * n) : ℕ)) (qis T nil n0) hom valid_parabolicFibreSystem valid_lev.fibre (by rwa [add_neg_cancel_right]) c
    obtain ⟨z, rfl⟩ := hf'.exactAt (isSoft_parabolicLattice le' t.isOpen gd) (by omega) z dz cz
    exact ⟨trF X S O b tr _ z - y, by rw [map_sub, hom.comm, e, add_sub_cancel_right]⟩
  obtain ⟨y', e⟩ := z₁ i
  refine ⟨y + trF X S O b tr _ y' + Sys.map _ _ Prod.fst id (F [i, j]), ?_⟩
  rw [map_sub, z₂, e, map_add, map_add, map_add, hy, hom.comm, f.comm, l.closed]
  simp only [cob, sub_zero, map_sub]; abel

end ArtinAllFields.Zeta.ZetaThetaLift.Tr
