import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Pairing.SurfaceWithAddedCusp

noncomputable section
namespace ProPGrothendieck.IR.J2
open Multiplicative Module ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {D F V R : Type} [Group D] [Group F] [CommRing R] [AddCommGroup V] [Module R V] {g n : ℕ} (r : F →* End R V) (a b : Fin g → F) (c : Fin n → F)
def cyB : Fin g ⊕ Fin g → F := Sum.elim (fun i => HandlePrefixWord a b i) fun i => HandlePrefixWord a b i * a i
def cyD : (Fin g ⊕ Fin g) ⊕ Fin n → F →₀ ℤ
  | .inl s => .single (cyB a b s) 1 - .single (DualGenerators a b c (.inl s) * cyB a b s) 1
  | .inr k => .single (CuspPrefixWord a b c k) 1
theorem sum_relationDerivative_inl (s) : ((cyD a b c (.inl s)).sum fun y m => m • r y) = r (cyB a b s) - r (DualGenerators a b c (.inl s)) * r (cyB a b s) := by
  rw [cyD, Finsupp.sum_sub_index fun _ _ _ => sub_smul ..]
  simp
theorem sum_relationDerivative_inr (k) : ((cyD a b c (.inr k)).sum fun y m => m • r y) = r (CuspPrefixWord a b c k) := by
  simp [cyD]
theorem cocycle_relator_eq_fox_sum (π : D →* F) (o : D → V) (ho : ∀ x y, o (x * y) = o x + r (π x) (o y)) (u : (Fin g ⊕ Fin g) ⊕ Fin n → D) (h : ∀ s, π (u s) = Sum.elim (Sum.elim a b) c s) :
    o (CuspidalExtension.rel (fun i => u (.inl (.inl i))) (fun i => u (.inl (.inr i))) fun i => u (.inr i)) = ∑ s, ((cyD a b c s).sum fun y m => m • r y) (o (u s)) := by
  rw [fox_cocycle_apply_surface_word (fun x => (r x).toAddMonoidHom) (rep_mul_apply r) π o ho (by simpa using ho 1 1) _ _ _ a b c (fun _ => h _) (fun _ => h _) fun _ => h _, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [sum_relationDerivative_inl, sum_relationDerivative_inr]
  rfl
theorem functional_fixed_by_generators_of_kills_derivatives (l : Dual R V) (h : ∀ s, l ∘ₗ ((cyD a b c s).sum fun y m => m • r y) = 0) : ∃ H : Subgroup F, (∀ y, y ∈ H ↔ l ∘ₗ r y = l) ∧ (∀ i, a i ∈ H) ∧ (∀ i, b i ∈ H) ∧ ∀ k, c k ∈ H := by
  let H : Subgroup F :=
    { carrier := {y | ∀ v, l (r y v) = l v}
      mul_mem' := fun {x y} i j v => by rw [rep_mul_apply, i, j]
      one_mem' := fun v => by rw [rep_one_apply]
      inv_mem' := fun {x} i v => by rw [← i, rep_apply_inv_apply] }
  refine ⟨H, fun y => (LinearMap.ext_iff (f := l ∘ₗ r y)).symm, generators_mem_of_modified_mem H a b c ?_⟩
  rintro (s | k) v
  · have := LinearMap.congr_fun (sum_relationDerivative_inl r a b c s ▸ h (.inl s)) (r (cyB a b s)⁻¹ v)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, End.mul_apply, rep_apply_inv_apply, map_sub, LinearMap.zero_apply, sub_eq_zero] at this
    exact this.symm
  · have : ∀ v, l v = 0 := fun v => by
      have := LinearMap.congr_fun (h (.inr k)) (r (CuspPrefixWord a b c k)⁻¹ v)
      rwa [sum_relationDerivative_inr, LinearMap.comp_apply, rep_apply_inv_apply] at this
    rw [this, this]
variable (R V) in
abbrev cyA := TrivSqZeroExt (End R (V × R)) (End R (V × R))
def cyL : cyA V R →ₗ[R] V := ⟨⟨fun z => (z.snd (0, 1)).1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem cocycleComponent_mul_of_fst_eq_prodMap {z z' : cyA V R} {f f' : End R V} (h : z.fst = f.prodMap 1) (h' : z'.fst = f'.prodMap 1) : cyL (z * z') = cyL z + f (cyL z') := by
  show (z.fst (z'.snd (0, 1)) + z.snd (z'.fst (0, 1))).1 = (z.snd (0, 1)).1 + f (z'.snd (0, 1)).1
  rw [h, h', add_comm]
  simp
theorem isNilpotent_ker_trivSqZeroExt_fstHom_end : IsNilpotent (RingHom.ker (TrivSqZeroExt.fstHom R (End R (V × R)) (End R (V × R)))) := ⟨1 + 1, by
  rw [Submodule.pow_succ, Submodule.pow_one]
  refine le_bot_iff.1 (Submodule.mul_le.2 fun x i y j => ?_)
  have i : x.fst = 0 := i
  have j : y.fst = 0 := j
  exact TrivSqZeroExt.ext (by simp [i]) (by simp [i, j])⟩
theorem exists_trivSqZeroExt_lift_surface_relation (h : CuspidalExtension.rel a b c = 1) (w : (Fin g ⊕ Fin g) ⊕ Fin n → V) (e : ∑ s, ((cyD a b c s).sum fun y m => m • r y) (w s) = 0) : ∃ u : (Fin g ⊕ Fin g) ⊕ Fin n → (cyA V R)ˣ,
    CuspidalExtension.rel (fun i => u (.inl (.inl i))) (fun i => u (.inl (.inr i))) (fun i => u (.inr i)) = 1 ∧ ∀ s, (u s).1.fst = (r (Sum.elim (Sum.elim a b) c s)).prodMap 1 ∧ cyL (u s).1 = w s := by
  let φ : F →* MulAut (Multiplicative V) := .mk' (fun y => ⟨⟨fun v => ofAdd (r y v.toAdd), fun v => ofAdd (r y⁻¹ v.toAdd), rep_inv_apply_rep_apply r y, rep_apply_inv_apply r y⟩, map_add (r y)⟩) fun x y => MulEquiv.ext (rep_mul_apply r x y)
  let Ψ : Multiplicative V ⋊[φ] F →* cyA V R :=
    { toFun := fun z => ((r z.right).prodMap 1, (LinearMap.snd R V R).smulRight (z.left.toAdd, 0))
      map_one' := TrivSqZeroExt.ext (LinearMap.ext fun v => Prod.ext (rep_one_apply r _) rfl) (LinearMap.ext fun v => smul_zero _)
      map_mul' := fun x y => TrivSqZeroExt.ext (LinearMap.ext fun v => Prod.ext (rep_mul_apply r _ _ _) rfl) (LinearMap.ext fun v => by
        show v.2 • (x.left.toAdd + r x.right y.left.toAdd, (0 : R)) = (r x.right (v.2 • y.left.toAdd), v.2 • (0 : R)) + v.2 • (x.left.toAdd, (0 : R))
        simp [add_comm]) }
  let u : _ → Multiplicative V ⋊[φ] F := fun s => ⟨ofAdd (w s), Sum.elim (Sum.elim a b) c s⟩
  refine ⟨fun s => Ψ.toHomUnits (u s), ?_, fun s => ⟨rfl, one_smul R _⟩⟩
  rw [← CuspidalExtension.map_rel, ← map_one Ψ.toHomUnits]
  exact congrArg _ (SemidirectProduct.ext ((cocycle_relator_eq_fox_sum r a b c SemidirectProduct.rightHom (fun z => z.left.toAdd) (fun _ _ => rfl) u fun _ => rfl).trans e) ((CuspidalExtension.map_rel _ _ _ SemidirectProduct.rightHom).trans h))
end
theorem module_finite_of_finite_end {K W : Type} [Field K] [AddCommGroup W] [Module K W] (h : Module.Finite K (End K W)) : Module.Finite K W := by
  rcases subsingleton_or_nontrivial W with _ | _
  · infer_instance
  obtain ⟨v, n⟩ := exists_ne (0 : W)
  obtain ⟨l, e⟩ := Projective.exists_dual_eq_one K n
  exact .of_surjective (LinearMap.applyₗ v : End K W →ₗ[K] W) fun w => ⟨l.smulRight w, by simp [e]⟩
theorem isAdmissibleFunction_linearMap_apply {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {O : OpenSubgroup X.F} {W W' : Type} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup W'] [Module ℂ_[p] W'] [f : Module.Finite ℂ_[p] W']
    {c : X.F → W} (h : IsAdmissibleFunction O c) (L : W →ₗ[ℂ_[p]] W') : IsAdmissibleFunction O fun y => L (c y) := ⟨f, h.2.imp fun _ i => ⟨i.1, fun l => i.2 (l ∘ₗ L)⟩⟩
theorem cocyclesFromValues_of_representationsFromValues (sf : OpenSubgroupIsSurfaceGroup₂) (k3 : K3) (re : RepresentationsFromValues) : CocyclesFromValues₂ := fun p _ g n X O p2 => by
  obtain ⟨h, k, ⟨S⟩, -, hk⟩ := sf p g n X O p2
  have : CompactSpace O := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : IsTopologicalGroup O := inferInstanceAs (IsTopologicalGroup O.toSubgroup)
  have : Pf O := {}
  let e := (Fintype.equivFinOfCardEq (α := (Fin h ⊕ Fin h) ⊕ Fin k) (Eq.trans (by simp [two_mul]) hk)).symm
  let x := Sum.elim (Sum.elim S.a S.b) fun i => S.c i (ofAdd 1)
  refine ⟨x ∘ e, cyD S.a S.b (fun i => S.c i (ofAdd 1)) ∘ e, ?_⟩
  rintro W _ _ ρ _ ⟨am, r1, rm⟩ rfl
  have := module_finite_of_finite_end am.1
  let r : O →* End ℂ_[p] W := ⟨⟨fun y => ρ y, r1⟩, fun x y => rm x x.2 y y.2⟩
  have ct : ∀ c : X.F → W, IsAdmissibleFunction O c → ∀ l : Dual ℂ_[p] W, Continuous fun y : O => l (c y) := fun c a l => (((k3 p g n X O p2 W W W c c).2 a).2.2.2.1 l).domRestrict
  refine ⟨fun w => ⟨fun z => ?_, ?_⟩, fun l z y m => ?_, fun c a z y m => ?_⟩
  · obtain ⟨u, u1, u2⟩ := exists_trivSqZeroExt_lift_surface_relation r _ _ _ S.one (w ∘ e.symm) (Eq.trans (Fintype.sum_equiv e _ _ fun i => by rw [Function.comp_apply, e.symm_apply_apply]; rfl).symm z)
    have : Module.Finite ℂ_[p] (cyA W ℂ_[p]) := inferInstanceAs (Module.Finite ℂ_[p] (End ℂ_[p] (W × ℂ_[p]) × End ℂ_[p] (W × ℂ_[p])))
    have K := k3 p g n X O p2 _ _ (End ℂ_[p] ℂ_[p]) ρ fun _ => (1 : End ℂ_[p] ℂ_[p])
    obtain ⟨t, ⟨t0, -, tm⟩, t1, t2, t3⟩ := re p g n X O p2 h k S (cyA W ℂ_[p]) _ (TrivSqZeroExt.fstHom _ _ _) (fun y => (ρ y).prodMap 1) _ _ _ isNilpotent_ker_trivSqZeroExt_fstHom_end
      ⟨isAdmissibleFunction_linearMap_apply ((K.2 am).2.2.2.2 (K.1 _ (.inl (.const _)))).1 (LinearMap.prodMapLinear _ _ _ _ _ ℂ_[p]), congrArg (LinearMap.prodMap · 1) r1, fun x i y j => congrArg (LinearMap.prodMap · 1) (rm x i y j)⟩ u1
      (fun i => ⟨(u2 _).1, (u2 _).1⟩) fun i => (u2 _).1
    refine ⟨fun y => cyL (t y), ⟨isAdmissibleFunction_linearMap_apply t0 cyL, fun x i y j => ?_⟩, e.symm.surjective.forall.2 fun s => Eq.trans (congrArg cyL ?_) (u2 s).2⟩
    · exact (congrArg cyL (tm x i y j)).trans (cocycleComponent_mul_of_fst_eq_prodMap (t1 x i) (t1 y j))
    · rw [Function.comp_apply, e.apply_symm_apply]
      rcases s with (i | i) | i
      exacts [(t2 i).1, (t2 i).2, t3 i]
  · rintro ⟨c, ⟨-, a⟩, z⟩
    have := cocycle_relator_eq_fox_sum r S.a S.b (fun i => S.c i (ofAdd 1)) (.id O) (fun y => c y) (fun x y => a x x.2 y y.2) x fun _ => rfl
    refine (Fintype.sum_equiv e _ _ fun i => by rw [← z]; rfl).trans (this.symm.trans ((congrArg (fun y : O => c y) S.one).trans ?_))
    simpa [r1] using a 1 O.one_mem 1 O.one_mem
  · obtain ⟨H, i, j⟩ := functional_fixed_by_generators_of_kills_derivatives r _ _ _ l (e.surjective.forall.2 z)
    refine (i ⟨y, m⟩).1 (mem_closed_subgroup_of_generators_mem₅ S H ?_ j.1 j.2.1 j.2.2 _)
    rw [show (H : Set O) = ⋂ v, {y : O | l (ρ y v) = l v} from Set.ext fun y => (i y).trans (LinearMap.ext_iff.trans (by rw [Set.mem_iInter]; rfl))]
    exact isClosed_iInter fun v => isClosed_eq (ct _ (isAdmissibleFunction_linearMap_apply am (LinearMap.applyₗ v)) l) continuous_const
  · have c1 : c 1 = 0 := by simpa [r1] using a.2 1 O.one_mem 1 O.one_mem
    let H : Subgroup O :=
      { carrier := {y | c y = 0}
        mul_mem' := fun {x y} i j => (a.2 x x.2 y y.2).trans (by rw [i, j, map_zero, add_zero])
        one_mem' := c1
        inv_mem' := fun {x} i => by
          have := a.2 _ (inv_mem x.2) x x.2
          rw [inv_mul_cancel, c1, i, map_zero, add_zero] at this
          exact this.symm }
    have z := e.surjective.forall (p := fun s => c (x s) = 0).2 z
    refine mem_closed_subgroup_of_generators_mem₅ S H ?_ (fun i => z (.inl (.inl i))) (fun i => z (.inl (.inr i))) (fun i => z (.inr i)) ⟨y, m⟩
    rw [show (H : Set O) = ⋂ l : Dual ℂ_[p] W, {y : O | l (c y) = 0} from Set.ext fun y => (forall_dual_apply_eq_zero_iff ℂ_[p] _).symm.trans (by rw [Set.mem_iInter]; rfl)]
    exact isClosed_iInter fun l => isClosed_eq (ct c a.1 l) continuous_const
end ProPGrothendieck.IR.J2
