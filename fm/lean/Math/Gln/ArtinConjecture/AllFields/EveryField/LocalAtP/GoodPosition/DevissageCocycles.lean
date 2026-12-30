import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Devissage
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.RestrictionCorestriction
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
namespace LinearDevissage
variable {V : ContinuousWeilRep K C ν} {U : ContinuousWeilRep K C n} {U' : ContinuousWeilRep K C n'} {X : Matrix n ν C} {Y : Matrix n' n C}

section
variable {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Algebra C R] [Blk.Coef p R] {ρ : ContinuousWeilRep K R ν} {ρ' : ContinuousWeilRep K R n}

variable (p C R) in
def const : C →+* Per p R := (algebraMap R _).comp (algebraMap C R)

theorem app_eq (c : weil K → ν → Per p R) : app X c = fun w => X.map (const p C R) *ᵥ c w :=
  funext₂ fun _ _ => Finset.sum_congr rfl fun _ _ => Algebra.smul_def _ _
theorem app_app (c : weil K → ν → Per p R) : app Y (app X c) = app (Y * X) c := by
  simp only [app_eq, Matrix.mulVec_mulVec, Matrix.map_mul]

variable (K R X) in
def appLinearMap₂ : (weil K → ν → Per p R) →ₗ[R] weil K → n → Per p R where
  toFun := app X
  map_add' _ _ := by simp only [app_eq]; exact funext fun _ => Matrix.mulVec_add ..
  map_smul' a _ := by simp only [app_eq]; exact funext fun _ => Matrix.mulVec_smul _ a _
theorem appLinearMap_apply₂ (c) : appLinearMap₂ K X R c = app X c := rfl

theorem isPeriod {X : Matrix n ν R} (h : ∀ w, X * ρ w = ρ' w * X) : IsPeriod (X.map (algebraMap R (Per p R))) ρ ρ' := fun w i k => by
  simp only [Matrix.map_apply, smul_algebraMap]
  simpa [Algebra.smul_def, Matrix.mul_apply, mul_comm] using congrArg (algebraMap R (Per p R)) (congrFun₂ (h w) i k)

theorem app_mem (h : IsPeriod (X.map (const p C R)) ρ ρ') {c} (k : c ∈ Z1 ρ) : app X c ∈ Z1 ρ' := app_eq (X := X) c ▸ h.mem k
theorem cob_mulVec {X} (h : IsPeriod X ρ ρ') (x w) : cob ρ' (X *ᵥ x) w = X *ᵥ cob ρ x w := by
  rw [cob_apply, cob_apply, Matrix.mulVec_sub, BlockSummands.tw_mulVec h]

theorem mem_of_emb {X} (h : IsPeriod X ρ ρ') (e : Topology.IsEmbedding X.mulVec) {c} (k : (fun w => X *ᵥ c w) ∈ Z1 ρ') : c ∈ Z1 ρ :=
  ⟨e.continuous_iff.2 k.1, fun v w => e.injective (by rw [Matrix.mulVec_add, BlockSummands.tw_mulVec h]; exact k.2 v w)⟩
end

theorem Hom.per (h : Hom X V U) : IsPeriod (X.map (algebraMap C (Per p C))) V U := isPeriod h
theorem Hom.mem (h : Hom X V U) {c} (k : c ∈ Z1 V) : app X c ∈ Z1 U := app_mem h.per k
theorem Hom.cls (h : Hom X V U) {c} (k : c ∈ Z1 V) : h.per.mul (cls V c) = cls U (app X c) := by rw [h.per.mul_cls k, app_eq]; rfl

theorem twist_ofChar (η δ : Kˣ →ₜ* Cˣ) : twist (ofChar η) δ = ofChar (η * δ) := by ext w i j; exact mul_comm (δ (recip w) : C) _

theorem cob_injective (s : IsShortExactSequence V U U' X Y) (a : Function.Injective (cob V)) (b : Function.Injective (cob U')) : Function.Injective (cob U) := by
  obtain ⟨i, e, -⟩ := exact_map s (algebraMap C (Per p C))
  rw [injective_iff_map_eq_zero] at *
  intro x h
  obtain ⟨y, rfl⟩ := (e x).1 (b _ (funext fun w => by rw [cob_mulVec (snd s).per, h]; simp))
  rw [a y (funext fun w => i.injective (by rw [← cob_mulVec (fst s).per, h]; simp)), Matrix.mulVec_zero]

theorem mul_injective (s : IsShortExactSequence V U U' X Y) (b : Function.Injective (cob U')) : Function.Injective (fst s).per.mul := by
  obtain ⟨i, e, -⟩ := exact_map s (algebraMap C (Per p C))
  rw [injective_iff_map_eq_zero] at *
  intro x h
  obtain ⟨z, hz, rfl⟩ := x.exists_cls
  obtain ⟨u, hu⟩ := (cls_eq_zero ((fst s).per.mem hz)).1 (((fst s).per.mul_cls hz).symm.trans h)
  obtain ⟨y, rfl⟩ := (e u).1 (b _ (funext fun w => by rw [cob_mulVec (snd s).per, hu]; exact e.apply_apply_eq_zero _))
  exact (cls_eq_zero hz).2 ⟨y, funext fun w => i.injective (by rw [← cob_mulVec (fst s).per, hu])⟩

theorem acyclic (s : IsShortExactSequence V U U' X Y) {J} (a : Acyclic J V) (b : Acyclic J U') : Acyclic J U := by
  obtain ⟨A, B, ⟨i, e, su⟩, hA, hB⟩ : ∃ (A : Matrix n ν (Ann p C J)) (B : Matrix n' n (Ann p C J)),
      (Topology.IsEmbedding A.mulVec ∧ Function.Exact A.mulVec B.mulVec ∧ Function.Surjective B.mulVec) ∧
      (∀ g y, A *ᵥ twI J V g y = twI J U g (A *ᵥ y)) ∧ ∀ g y, B *ᵥ twI J U g y = twI J U' g (B *ᵥ y) :=
    ⟨_, _, exact_map s ((Per.res J).toRingHom.comp (algebraMap C (Per p C))), BlockSummands.period_mulVec_inertiaTwist (fst s).per, BlockSummands.period_mulVec_inertiaTwist (snd s).per⟩
  have cA (y g) : inertiaCoboundary₃ J U (A *ᵥ y) g = A *ᵥ inertiaCoboundary₃ J V y g := by rw [inertiaCoboundary_apply, inertiaCoboundary_apply, Matrix.mulVec_sub, hA]
  have cB (y g) : inertiaCoboundary₃ J U' (B *ᵥ y) g = B *ᵥ inertiaCoboundary₃ J U y g := by rw [inertiaCoboundary_apply, inertiaCoboundary_apply, Matrix.mulVec_sub, hB]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x h => ?_, fun c hc => ?_⟩
  · obtain ⟨y, rfl⟩ := (e x).1 (b.1 (funext fun w => by rw [cB, h]; simp))
    rw [show y = 0 from a.1 (funext fun w => i.injective (by rw [← cA, h]; simp)), Matrix.mulVec_zero]
  obtain ⟨u, hu⟩ := b.2 (x := fun g => B *ᵥ c g) ⟨continuous_const.matrix_mulVec hc.1, fun v w => by simp only [hc.2, Matrix.mulVec_add, hB]⟩
  obtain ⟨u, rfl⟩ := su u
  choose z hz using fun g => (e ((c - inertiaCoboundary₃ J U u) g)).1 (by rw [Pi.sub_apply, Matrix.mulVec_sub, ← cB, hu, sub_self])
  have m := sub_mem hc (FrobeniusEquationRadii.inertiaCoboundary_mem_inertiaCocycles u)
  obtain ⟨v, rfl⟩ := a.2 (x := z) ⟨i.continuous_iff.2 (m.1.congr fun g => (hz g).symm),
    fun v w => i.injective (by simp only [Matrix.mulVec_add, hA, hz, m.2])⟩
  exact ⟨A *ᵥ v + u, funext fun g => by rw [map_add, Pi.add_apply, cA, hz, Pi.sub_apply, sub_add_cancel]⟩

variable [HasQuad K] {t : Bool}

theorem pos_lift (h : Hom X V U) (a : Cut V 0) (b : Cut U 0) {y} (m : y ∈ pos U 0 t) (k : ∃ x, h.per.mul x = y) :
    ∃ x ∈ pos V 0 t, h.per.mul x = y := by
  have c {n : Type} [Fintype n] [DecidableEq n] {U : ContinuousWeilRep K C n} (b : Cut U 0) : IsCompl (pos U 0 t) (pos U 0 !t) := by
    cases t; exacts [b.isCompl.symm, b.isCompl]
  obtain ⟨x, rfl⟩ := k
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 ((c a).sup_eq_top.ge (Submodule.mem_top (x := x)))
  rw [map_add] at m ⊢
  exact ⟨u, hu, by rw [Submodule.disjoint_def.1 (c b).1 _ ((add_mem_cancel_left (h.per.mul_pos hu)).1 m) (h.per.mul_pos hv), add_zero]⟩

theorem cut (s : IsShortExactSequence V U U' X Y) (a : Cut V 0) (b : Cut U' 0) : Cut U 0 := fun j => acyclic s (a j) (b j)

theorem rank_pos (hp : p ≠ 2) (s : IsShortExactSequence V U U' X Y) (a : Cut V 0) (b : Cut U' 0) :
    Module.rank C (pos U 0 t) = Module.rank C (pos U' 0 t) + Module.rank C (pos V 0 t) := by
  have c := cut s a b
  let f : pos V 0 t →ₗ[C] pos U 0 t := (fst s).per.mul.restrict fun _ => IsPeriod.mul_pos _
  let g : pos U 0 t →ₗ[C] pos U' 0 t := (snd s).per.mul.restrict fun _ => IsPeriod.mul_pos _
  have e := Pull.exact (fst s).per (snd s).per s.inj s.exact s.surj
  have ex : Function.Exact f g := fun y => ⟨fun h =>
    have ⟨x, m, k⟩ := pos_lift (fst s) a c y.2 ((e _).1 (congrArg Subtype.val h))
    ⟨⟨x, m⟩, Subtype.ext k⟩, by rintro ⟨x, rfl⟩; exact Subtype.ext (e.apply_apply_eq_zero x.1)⟩
  rw [g.rank_eq_of_surjective fun y => ?_, LinearMap.exact_iff.1 ex,
    rank_range_of_injective f fun x y h => Subtype.ext (mul_injective s (BlockSummands.cob_inj b) (congrArg Subtype.val h))]
  obtain ⟨x, m, k⟩ := pos_lift (snd s) c b y.2 (c.mul_surjective hp b _ s.surj _)
  exact ⟨⟨x, m⟩, Subtype.ext k⟩

variable (G : Germ K C t)

variable (U) in
theorem over_fib (f : G.R →A[C] C) : Blk.Over f.toRingHom (G.rep U) (G.fib U f) :=
  ⟨(G.isLin f).isHom f.continuous, fun w i j => (map_mul f _ _).trans (congrArg _ (f.commutes _))⟩

variable (U) in
theorem over_centre : Blk.Over G.centre.toRingHom (G.rep U) U :=
  ⟨(over_fib U G _).1, fun w i j => ((over_fib U G _).2 w i j).trans ((congrArg (· * U w i j) (G.one (recip w))).trans (one_mul _))⟩

theorem Hom.rep (h : Hom X V U) : IsPeriod (X.map (const p C G.R)) (G.rep V) (G.rep U) :=
  isPeriod (X := X.map (algebraMap C G.R)) fun w => by
    simp only [Germ.rep, twist_apply, mapRep_apply, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, h w]

theorem Hom.fib (h : Hom X V U) (f) : Hom X (G.fib V f) (G.fib U f) := h.twist _

variable {G}
theorem ev_app (f c) : G.ev f (app X c) = app X (G.ev f c) := by
  ext w i; simp only [Germ.ev, app, map_sum, Per.map_smul]
  exact Finset.sum_congr rfl fun j _ => by congr 1; exact f.commutes _

theorem ev_mem {c} (h : c ∈ Z1 (G.rep U)) (f) : G.ev f c ∈ Z1 (G.fib U f) := (over_fib U G f).mem h

theorem Hom.inPos (h : Hom X V U) {c} (k : G.InPos V c) : G.InPos U (app X c) :=
  ⟨app_mem (h.rep G) k.1, fun f m => by rw [ev_app, ← (h.fib G f).cls (ev_mem k.1 f)]; exact IsPeriod.mul_pos _ (k.2 f m)⟩

theorem inPos_iff {c} : G.InPos U c ↔ c ∈ Z1 (G.rep U) ∧ ∀ f ∈ G.far, (over_fib U G f).map (cls _ c) ∈ pos (G.fib U f) 0 t :=
  and_congr_right fun h => forall₂_congr fun f _ => by rw [Over.map_cls _ h]; rfl

theorem inPos_cob (x) : G.InPos U (cob (G.rep U) x) :=
  inPos_iff.2 ⟨cob_mem _ _, fun f _ => by rw [(cls_eq_zero (cob_mem _ _)).2 ⟨x, rfl⟩, map_zero]; exact zero_mem _⟩

variable (G U) in
def sections : Submodule G.R (weil K → n → Per p G.R) where
  carrier := {c | G.InPos U c}
  zero_mem' := by simpa using inPos_cob (G := G) (U := U) 0
  add_mem' a b := inPos_iff.2 ⟨add_mem a.1 b.1, fun f m => by
    rw [cls_add a.1 b.1, map_add]; exact add_mem ((inPos_iff.1 a).2 f m) ((inPos_iff.1 b).2 f m)⟩
  smul_mem' r _ a := inPos_iff.2 ⟨Submodule.smul_mem _ _ a.1, fun f m => by
    rw [cls_smul _ a.1, map_smulₛₗ]; exact Submodule.smul_mem _ _ ((inPos_iff.1 a).2 f m)⟩

@[elab_as_elim] theorem lead_ind {Q : (weil K → n → Per p G.R) → (weil K → n → Per p C) → Prop} {o c v} (l : G.Lead U o c v)
    (gen : ∀ r, PowerSeries.X ^ o ∣ G.jet r → ∀ y ∈ Z1 (G.rep U), Q (r • y) ((G.jet r).coeff o • G.ev G.centre y))
    (add : ∀ c v c' v', G.Lead U o c v → G.Lead U o c' v' → Q c v → Q c' v' → Q (c + c') (v + v')) : Q c v := by
  refine AddSubmonoid.closure_induction (M := (weil K → n → Per p G.R) × (weil K → n → Per p C)) (motive := fun x _ => Q x.1 x.2) ?_ ?_ (fun x y => add x.1 x.2 y.1 y.2) l
  · rintro _ ⟨r, d, y, m, rfl⟩; exact gen r d y m
  · simpa using gen 0 (by simp) 0 (zero_mem _)

theorem lead_gen {o r y} (d : PowerSeries.X ^ o ∣ G.jet r) (m : y ∈ Z1 (G.rep U)) : G.Lead U o (r • y) ((G.jet r).coeff o • G.ev G.centre y) :=
  AddSubmonoid.subset_closure ⟨r, d, y, m, rfl⟩
theorem lead_add {o c v c' v'} (a : G.Lead U o c v) (b : G.Lead U o c' v') : G.Lead U o (c + c') (v + v') := AddSubmonoid.add_mem _ a b
theorem lead_sum {o} {c : ι → _} {v : ι → _} (a : ∀ i, G.Lead U o (c i) (v i)) : G.Lead U o (∑ i, c i) (∑ i, v i) := by
  rw [Germ.Lead, prod_mk_sum]; exact AddSubmonoid.sum_mem _ fun i _ => a i

theorem lead_mem {o c v} (l : G.Lead U o c v) : c ∈ Z1 (G.rep U) ∧ v ∈ Z1 U :=
  lead_ind l (fun _ _ _ m => ⟨Submodule.smul_mem _ _ m, Submodule.smul_mem _ _ ((over_centre U G).mem m)⟩)
    fun _ _ _ _ _ _ a b => ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩

theorem Hom.lead (h : Hom X V U) {o c v} (l : G.Lead V o c v) : G.Lead U o (app X c) (app X v) := by
  simp only [← appLinearMap_apply₂]
  refine lead_ind l (fun r d y m => ?_) fun _ _ _ _ _ _ a b => by rw [map_add, map_add]; exact lead_add a b
  rw [map_smul, map_smul, appLinearMap_apply₂, appLinearMap_apply₂, ← ev_app]; exact lead_gen d (app_mem (h.rep G) m)

end LinearDevissage
end ArtinAllFields.EF.LocalAtP
