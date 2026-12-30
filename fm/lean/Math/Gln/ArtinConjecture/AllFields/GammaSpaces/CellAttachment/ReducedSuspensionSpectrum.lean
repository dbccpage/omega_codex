import Gln.ArtinConjecture.AllFields.GammaSpaces.CellAttachment.MappingCylinder
import Gln.ArtinConjecture.AllFields.GammaSpaces.Delooping.SphereDefs
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cell

section
variable {A R : Type} [CommGroup A] [CommRing R] (χ : A →* R)

structure Pres {S M : Type} [AddCommGroup M] [Module R M] (act : A → S → S) (Z : Set S) (c : S → M) : Prop where
  smul (a s) : c (act a s) = χ a • c s
  zero : ∀ s ∈ Z, c s = 0
  ext (f : M →ₗ[R] M) : (∀ s, f (c s) = c s) → f = .id
  lift {N : Type} [AddCommGroup N] [Module R N] (f : S → N) : (∀ a s, f (act a s) = χ a • f s) → (∀ s ∈ Z, f s = 0) →
    ∃ g : M →ₗ[R] N, ∀ s, g (c s) = f s

def Tight {S T : Type} (α : A → S → S) (β : A → T → T) (Z : Set S) (Z' : Set T) (f : S → T) : Prop := ∃ ψ : T → Option S,
  (∀ t a, ψ (β a t) = (ψ t).map (α a)) ∧ (∀ t, ψ t = none ↔ t ∈ Z') ∧ (∀ t s, ψ t = some s → f s = t) ∧
    ∀ s, s ∈ Z ∨ (∀ a, α a s = s) ∨ ∃ t, ψ t = some s

variable {χ} in
lemma Tight.isIso [Nontriv χ] {S T : Type} {M N : ModuleCat.{0} R} {α β Z Z'} {f : S → T} (h : Tight α β Z Z' f) {c : S → M} {d : T → N}
    (hc : Pres χ α Z c) (hd : Pres χ β Z' d) (u : M ⟶ N) (hu : ∀ s, u (c s) = d (f s)) : IsIso u := by
  obtain ⟨ψ, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨g, hg⟩ := hd.lift (fun t => (ψ t).elim 0 c) (fun a t => by rw [h₁]; cases ψ t <;> simp [hc.smul]) fun t h => by rw [(h₂ t).2 h]; rfl
  obtain ⟨g, rfl⟩ := ModuleCat.hom_surjective g
  refine ⟨g, ModuleCat.hom_ext (hc.ext _ fun s => ?_), ModuleCat.hom_ext (hd.ext _ fun t => ?_)⟩
  · obtain h | h | ⟨t, h⟩ := h₄ s
    · simp [hc.zero s h]
    · obtain ⟨a, ha⟩ := Nontriv.out (χ := χ)
      simp [show c s = 0 by rw [← ha.smul_eq_zero, sub_smul, ← hc.smul, h a, one_smul, sub_self]]
    · simp [hu, hg, h₃ t s h, h]
  · rcases h : ψ t with _ | s
    exacts [by simp [hd.zero t ((h₂ t).1 h)], by simp [hg, h, hu, h₃ t s h]]

variable (R) in
def redMk (X : GammaSet₂) (x : X.obj .one) : (redLin R).obj X := Submodule.Quotient.mk (Finsupp.single x 1)

lemma redMk_map {X Y : GammaSet₂} (f : X ⟶ Y) (x) : (redLin R).map f (redMk R X x) = redMk R Y (f.app _ x) :=
  congrArg (redLinRel R Y).mkQ Finsupp.mapDomain_single

def bases (X : GammaSet₂) : Set (X.obj .one) := Set.range (X.map (FinPt.null .nil .one))

lemma redMk_base (X : GammaSet₂) : ∀ x ∈ bases X, redMk R X x = 0 := by
  rintro _ ⟨x, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨x, rfl⟩)

def redAct (X : SingleObj A ⥤ GammaSet₂) (a : A) (x : (X.obj (.star A)).obj .one) := (X.map (X := .star A) (Y := .star A) a).app .one x

lemma pres_red (X : SingleObj A ⥤ GammaSet₂) : Pres χ (M := (coinv χ).obj (X ⋙ redLin R)) (redAct X) (bases _)
    fun x => (coinvRel χ (X ⋙ redLin R)).mkQ (redMk R _ x) where
  smul a s := (congrArg _ (redMk_map _ s).symm).trans ((Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(a, redMk R _ s), rfl⟩))
  zero s h := congrArg (coinvRel χ (X ⋙ redLin R)).mkQ (redMk_base _ s h)
  ext f h := Submodule.linearMap_qext _ (Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun s => LinearMap.ext_ring (h s)))
  lift {N} _ _ f h₁ h₂ := by
    obtain ⟨g, hg⟩ : ∃ g : (redLin R).obj (X.obj (.star A)) →ₗ[R] N, ∀ s, g (redMk R _ s) = f s :=
      ⟨(redLinRel R _).liftQ (Finsupp.linearCombination R f) (Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; simpa using h₂ _ ⟨x, rfl⟩)),
        fun s => (Finsupp.linearCombination_single R 1 s).trans (one_smul _ _)⟩
    have h (a : A) : g ∘ₗ ((redLin R).map (X.map (X := .star A) (Y := .star A) a)).hom = χ a • g :=
      Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun s => LinearMap.ext_ring
        ((congrArg g (redMk_map _ s)).trans ((hg _).trans ((h₁ a s).trans (congrArg (χ a • ·) (hg s).symm)))))
    refine ⟨(coinvRel χ (X ⋙ redLin R)).liftQ g (Submodule.span_le.2 ?_), hg⟩
    rintro _ ⟨⟨a, x⟩, rfl⟩
    exact (g.map_sub _ _).trans (sub_eq_zero.2 ((LinearMap.congr_fun (h a) x).trans (g.map_smul _ _).symm))

def IsTight {X Y : SingleObj A ⥤ GammaSet₂} (f : X ⟶ Y) : Prop := Tight (redAct X) (redAct Y) (bases _) (bases _) ((f.app _).app .one)

lemma IsTight.isIso [Nontriv χ] {X Y : SingleObj A ⥤ GammaSet₂} {f : X ⟶ Y} (h : IsTight f) :
    IsIso ((coinv χ).map (Functor.whiskerRight f (redLin R))) :=
  Tight.isIso h (pres_red χ X) (pres_red χ Y) _ fun s => congrArg (coinvRel χ (Y ⋙ redLin R)).mkQ (redMk_map (f.app _) s)

variable (R) in
lemma exists_redBasis (X : GammaSet₂) : ∃ b : Module.Basis {x // x ∉ bases X} R ((redLin R).obj X), ∀ x, b x = redMk R X x.1 := by
  have li := Finsupp.linearIndependent_single_one R (X.obj .one)
  have h₁ := (li.comp (Subtype.val (p := (· ∉ bases X))) Subtype.val_injective).map (f := (redLinRel R X).mkQ) (by
    rw [Submodule.ker_mkQ, Set.range_comp, Subtype.range_coe_subtype]
    exact (li.disjoint_span_image (disjoint_compl_left (a := bases X))).mono_right
      (Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩)))
  show ∃ b : Module.Basis {x // x ∉ bases X} R (_ ⧸ redLinRel R X), ∀ x, b x = (redLinRel R X).mkQ (.single x.1 1)
  refine ⟨.mk h₁ ?_, Module.Basis.mk_apply _ _⟩
  rw [← Submodule.range_mkQ, ← Submodule.map_top, ← Finsupp.basisSingleOne.span_eq, Submodule.map_span_le]
  rintro _ ⟨x, rfl⟩
  by_cases h : x ∈ bases X
  · rw [show (redLinRel R X).mkQ (Finsupp.basisSingleOne x) = 0 from redMk_base X x h]; exact zero_mem _
  · exact Submodule.subset_span ⟨⟨x, h⟩, rfl⟩

variable (R) in
lemma perm_red {J : Type} [Groupoid.{0} J] (X : J ⥤ GammaSet₂) : ∃ (G : J ⥤ Type) (b : ∀ j, Module.Basis (G.obj j) R ((redLin R).obj (X.obj j))),
    ∀ {i j} (f : i ⟶ j) s, (redLin R).map (X.map f) (b i s) = b j (G.map f s) := by
  choose b hb using exists_redBasis R
  have h {X Y : GammaSet₂} (e : X ≅ Y) (x) : e.hom.app _ x ∈ bases Y → x ∈ bases X := fun ⟨y, h⟩ =>
    ⟨e.inv.app _ y, by rw [← NatTrans.naturality_apply, h]; simp⟩
  refine ⟨⟨fun j => {x // x ∉ bases (X.obj j)}, fun f => ↾fun x => ⟨(X.map f).app _ x.1, mt (h (asIso (X.map f)) _) x.2⟩,
    fun _ => by ext; simp, fun _ _ => by ext; simp⟩, fun j => b _, fun f s => ?_⟩
  exact (congrArg _ (hb _ s)).trans ((redMk_map _ _).trans (hb _ ⟨_, _⟩).symm)
end

section
variable {S T V : Type} {K L M : FinPt}
def rmap (h : S → T) (f : K ⟶ L) (x : Option (S × K)) : Option (T × L) := x.bind fun y => (f.fn y.2).map (h y.1, ·)
def el (s : S) (v : .one ⟶ K) : Option (S × K) := (v.fn ()).map (s, ·)

@[simp] lemma rmap_none (h : S → T) (f : K ⟶ L) : rmap h f none = none := rfl
@[simp] lemma rmap_id (x : Option (S × K)) : rmap (fun s => s) (𝟙 K) x = x := by cases x <;> rfl
@[simp] lemma rmap_rmap (h : S → T) (k : T → V) (f : K ⟶ L) (g : L ⟶ M) (x) : rmap k g (rmap h f x) = rmap (fun s => k (h s)) (f ≫ g) x := by
  rcases x with _ | x
  exacts [rfl, by cases e : f.fn x.2 <;> simp [rmap, e]]
@[simp] lemma reducedMap_element (h : S → T) (f : K ⟶ L) (s v) : rmap h f (el s v) = el (h s) (v ≫ f) := rmap_rmap id h v f (some (s, ()))
@[simp] lemma element_null_eq_none (s : S) : el s (FinPt.null _ K) = none := rfl

@[reducible] def reducedGammaSet : Type ⥤ GammaSet₂ where
  obj S := { obj K := Option (S × K), map f := ↾rmap (fun s => s) f
             map_id _ := ConcreteCategory.hom_ext _ _ (by simp), map_comp _ _ := ConcreteCategory.hom_ext _ _ (by simp) }
  map h := ⟨fun K => ↾rmap (fun s => h s) (𝟙 K), fun _ _ _ => ConcreteCategory.hom_ext _ _ (by simp)⟩
  map_id _ := GammaSet₂.hom_ext (by simp)
  map_comp _ _ := GammaSet₂.hom_ext (by simp)
end

def reducedFree : SSet.{0} ⥤ GSp := each _ reducedGammaSet

def toReducedFree : free ⟶ reducedFree where
  app B := StableRange.mkHom (fun _ _ => ↾fun x => el x.1 (StableRange.pnt x.2)) (fun _ _ _ _ => ConcreteCategory.hom_ext _ _ (by rintro ⟨x, _ | k⟩ <;> rfl))
    fun _ _ _ _ => ConcreteCategory.hom_ext _ _ (by rintro ⟨x, _ | k⟩ <;> rfl)
  naturality _ _ _ := GSp.hom_ext (by rintro _ _ ⟨x, _ | k⟩ <;> rfl)

lemma exists_reducedFree {J : Type} [SmallCategory J] {B : J ⥤ SSet.{0}} {Z : J ⥤ GSp} (hZ : ∀ j, Reduced (Z.obj j)) (f : B ⋙ free ⟶ Z) :
    ∃ g, Functor.whiskerLeft B toReducedFree ≫ g = f := by
  let o (j n K) := ((Z.obj j).obj n).map (FinPt.null .nil K) (hZ j n).some.default
  have h₁ {X : GammaSet₂} (j n K) (u : X ⟶ (Z.obj j).obj n) (x) : o j n K = u.app K (X.map (FinPt.null .nil K) x) := by
    rw [NatTrans.naturality_apply]; exact congrArg _ (StableRange.red_eq (hZ j) n _ _)
  let g (j n) (K : FinPt) (x : Option ((B.obj j).obj n × K)) := x.elim (o j n K) fun y => ((f.app j).app n).app K (y.1, some y.2)
  have h₂ (j n) (K : FinPt) (x) (k : Option K) : g j n K (k.map (x, ·)) = ((f.app j).app n).app K (x, k) := by
    cases k
    exacts [h₁ j n K ((f.app j).app n) (x, none), rfl]
  refine ⟨⟨fun j => StableRange.mkHom (fun n K => ↾g j n K) (fun n K L u => ConcreteCategory.hom_ext _ _ ?_) fun n m K θ => ConcreteCategory.hom_ext _ _ ?_,
    fun i j t => GSp.hom_ext fun n K => ?_⟩, NatTrans.ext (funext fun j => GSp.hom_ext fun n K x => h₂ j n K x.1 x.2)⟩ <;> rintro (_ | ⟨x, k⟩)
  · exact ((Z.obj j).obj n).map_comp_apply (FinPt.null .nil K) u _
  · exact (h₂ j n L x (u.fn k)).trans (types_congr_hom (((f.app j).app n).naturality u) (x, some k))
  · exact h₁ j m K ((Z.obj j).map θ) _
  · exact congrArg (·.app K (x, some k)) ((f.app j).naturality θ)
  · exact h₁ j n K ((Z.map t).app n) _
  · exact congrArg (fun u => (u.app n).app K (x, some k)) (f.naturality t)

lemma lin_reducedFree (B n) : StableRange.Lin ((reducedFree.obj B).obj n) := by
  rintro K (_ | ⟨x, k⟩)
  exacts [⟨FinPt.null _ _, none, rfl⟩, ⟨StableRange.pnt (some k), some (x, ()), rfl⟩]

lemma lin_deloop_reducedFree (B n) : StableRange.Lin ((deloop.obj (reducedFree.obj B)).obj n) := by
  rintro K (_ | ⟨x, k⟩)
  exacts [⟨FinPt.null _ _, none, rfl⟩, ⟨StableRange.pnt (some k.2), some (x, k.1, ()),
    by with_unfolding_all exact congrArg (Option.map (x, ·)) (StableRange.copower_inclusion_apply k)⟩]

lemma exists_interval : ∃ e : ∀ n, IntervalSimplex n ≃ (Δ[1] : SSet.{0}).obj (op n), (∀ m n (θ : m ⟶ n) α, Δ[1].map θ.op (e n α) = e m (α.face θ)) ∧
    ∀ n α, e n α ∈ (SSet.boundary 1).obj _ ↔ α = ⊥ ∨ α = ⊤ := by
  let b : Bool ≃o Fin 2 := ⟨finTwoEquiv.symm, by decide⟩
  refine ⟨fun n => ((OrderIso.refl _).arrowCongr b).toEquiv.trans ((SimplexCategory.homEquivOrderHom (a := n) (b := ⦋1⦌)).symm.trans
    (SSet.stdSimplex.objEquiv (m := op n)).symm), fun _ _ _ _ => rfl, fun n (α : _ →o _) => ?_⟩
  show ¬ Function.Surjective (b ∘ α) ↔ α = OrderHom.const _ false ∨ α = OrderHom.const _ true
  rw [EquivLike.comp_surjective, Function.Surjective, Bool.forall_bool, not_and_or, or_comm]
  simp [DFunLike.ext_iff]

variable {Γ κ : Type} [Group Γ] [Field κ]

def scalarActionTerm (n : ℕ) : KSp κ (SingleObj Γ) ⥤ SingleObj κˣ ⥤ GammaSet₂ :=
  Functor.curry ⋙ (evaluation _ _).obj (.star Γ) ⋙ each _ ((evaluation _ _).obj (op ⦋n⦌))

lemma tight_reducedFree (Y : UnitsActionSSetDiagram κ (SingleObj Γ)) (n : ℕ) : IsTight ((scalarActionTerm n).map (Functor.whiskerLeft Y toReducedFree)) := by
  refine ⟨Option.map fun y => (y.1, some y.2), ?_, fun t => Option.map_eq_none_iff.trans ⟨fun h => ⟨none, h.symm⟩, ?_⟩, ?_, ?_⟩
  · rintro (_ | y) a <;> rfl
  · rintro ⟨_ | ⟨_, ⟨⟩⟩, rfl⟩; rfl
  · rintro (_ | y) s ⟨⟩; rfl
  · rintro ⟨x, _ | k⟩
    exacts [.inl ⟨(x, none), rfl⟩, .inr (.inr ⟨some (x, k), rfl⟩)]

lemma exists_tight_suspensionMap (U : SimplicialGSet (Γ × κˣ)) : ∃ s : toK.obj (unreducedSuspension U) ⋙ free ⟶ (toK.obj U ⋙ reducedFree) ⋙ deloop, ∀ n, IsTight ((scalarActionTerm n).map s) := by
  obtain ⟨e, e₁, e₂⟩ := exists_interval
  let s (n) (K : FinPt) (v : .one ⟶ K) : (unreducedSuspension U).S n → Option (U.S n × StableRange.cop ((SSet.boundary.{0} 1).obj (op n)) K) :=
    DoubleCylinderSimplex.elim (fun _ => none) (fun _ => none) (fun u α => el u (v ≫ StableRange.cin _ K (e n α)))
      (by simp [StableRange.copower_inclusion_eq_null_of_mem ((e₂ n _).2 (.inl rfl)), StableRange.copower_inclusion_eq_null_of_mem ((e₂ n _).2 (.inr rfl))])
  have h₁ (n K L v x) (f : K ⟶ L) : s n L (v ≫ f) x = rmap (fun u => u) ((StableRange.sm (SSet.boundary 1)).map (𝟙 _) f) (s n K v x) := by
    cases x using DoubleCylinderSimplex.ind <;> simp [s]
  have h₂ (n m K v x) (θ : m ⟶ n) : s m K v ((unreducedSuspension U).face θ x) =
      rmap (fun u => u) ((StableRange.sm (SSet.boundary 1)).map θ.op (𝟙 K)) (rmap (U.face θ) (𝟙 _) (s n K v x)) := by
    cases x using DoubleCylinderSimplex.ind <;> simp [s, e₁]
  have h₃ (n K v x) (g : Γ × κˣ) : s n K v (g • x) = rmap (g • ·) (𝟙 _) (s n K v x) := by cases x using DoubleCylinderSimplex.ind <;> simp [s]
  have h₄ (n u) (t : {t // t ∉ (SSet.boundary.{0} 1).obj (op n)}) : s n .one (𝟙 _) (.mk u ((e n).symm t.1)) = some (u, t, ()) :=
    Eq.trans (b := el u (StableRange.cin _ _ t.1)) (by simp [s]) (congrArg (Option.map (u, ·)) (StableRange.copower_inclusion_apply (K := .one) (t, ())))
  refine ⟨⟨fun _ => StableRange.mkHom (fun n K => ↾fun x => s n.unop K (StableRange.pnt x.2) x.1)
    (fun n K L f => ConcreteCategory.hom_ext _ _ fun x => h₁ n.unop K L (StableRange.pnt x.2) x.1 f)
    fun n m K θ => ConcreteCategory.hom_ext _ _ fun x => h₂ _ _ K (StableRange.pnt x.2) x.1 θ.unop,
    fun _ _ g => GSp.hom_ext fun n K x => h₃ _ K (StableRange.pnt x.2) x.1 g⟩, fun n => ?_⟩
  let c (x : (unreducedSuspension U).S ⦋n⦌) := (x, some ())
  refine ⟨Option.map fun y => c (.mk y.1 ((e _).symm y.2.1.1)), ?_, fun t => Option.map_eq_none_iff.trans ⟨fun h => ⟨none, h.symm⟩, ?_⟩, ?_, ?_⟩
  · rintro (_ | y) a
    exacts [rfl, congrArg (some ∘ c) (DoubleCylinderSimplex.smul_mk (U := U) (1, a) y.1 _).symm]
  · rintro ⟨_ | ⟨_, _, ⟨⟩⟩, rfl⟩; rfl
  · rintro (_ | y) s ⟨⟩; exact h₄ _ y.1 y.2.1
  · rintro ⟨x, _ | k⟩
    · exact .inl ⟨(x, none), rfl⟩
    rcases x with x | x | ⟨u, α, h, h'⟩
    exacts [.inr (.inl fun _ => rfl), .inr (.inl fun _ => rfl), .inr (.inr ⟨some (u, ⟨e _ α, fun m => ((e₂ _ α).1 m).elim h h'⟩, k),
      congrArg (some ∘ c) ((congrArg _ ((e _).symm_apply_apply α)).trans (DoubleCylinderSimplex.mk_mid h h' u))⟩)]

end ArtinAllFields.GammaSpaceModel.Cell
