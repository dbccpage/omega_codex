import Gln.GaussianModel.FormsAsCovers.HallTheorem.Main
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.Main
import Gln.GaussianModel.Arakelov.ThetaMultipliers.Existence.Solvable
import Gln.GaussianModel.Cohomology.GenericBundles.KernelFormula
import Gln.GaussianModel.Varieties.Heart.Toric.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta.Exist
open CategoryTheory Limits RamanujanBound GaussianCohomology FormsAsCovers.Hall FormsAsCovers.Hall.Glue GaussianFoundations.Laurent
open GaussianFoundations (Site)
open FormsAsCovers.Hall.Angles.Values (copy_congr)
open GaussianCohomology.Angles (unit)
open GaussianCohomology.Angles.Exact (evens odds)
open FormsAsCovers.Hall.Angles.Free (Val)

variable {R : Type} [OpField R]

def Solves {A : Type*} [Ring A] (ρ : R →+* A) : Prop := ∀ {ι J : Type} [Fintype ι] [Countable J] (a b : J → ι → R) (c : J → R) (φ : ι → A),
  (∀ i t, Commute (ρ (odds t)) (φ i)) → (∀ j, ∑ i, ρ (evens (a j i)) * φ i * ρ (evens (b j i)) = ρ (evens (c j))) → ∃ ψ : ι → R, ∀ j, ∑ i, a j i * ψ i * b j i = c j

variable [IsHard (lin R)] [Solvable R]

theorem solves {C : Type*} [Category C] [Abelian C] [SemiLength C] {X : C} (pos : 0 < len X) (ρ : R →+* End X) : Solves ρ := by
  classical
  intro ι J _ _ a b c φ wild h
  obtain ⟨S, count, lies⟩ : ∃ S : Set Site, S.Countable ∧ ∀ j, Lies S (c j) ∧ ∀ i, Lies S (a j i) ∧ Lies S (b j i) := by
    simpa only [lies_pi, lies_prod] using exists_lies fun j => (c j, fun i => (a j i, b j i))
  let e : Site ↪ Site := .trans ⟨fun s => if s ∈ S then .inr s else .inl s, fun _ _ => by grind⟩ GaussianCohomology.Angles.Exact.halves.toEmbedding
  have even {x : R} (h : Lies S x) : copyAlong e x = evens x := copy_congr h fun s m => by simp [e, m]
  have odd {x : R} (h : Lies Sᶜ x) : copyAlong e x = odds x := copy_congr h fun s (m : s ∉ S) => by simp [e, m]
  refine Solvable.out a b c fun s ε p => ?_
  obtain ⟨ψ, l, -⟩ := hall (ρ.comp (copyAlong e)) count (φ := φ) (fun i x l => by rw [RingHom.comp_apply, odd l]; exact (wild i x).symm)
    (fun j : s => ⟨-c j, Finset.univ.toList.map fun i => (a j i, i, b j i)⟩)
    (fun j => by simp [Affine.eval, even (lies j).1, even ((lies j).2 _).1, even ((lies j).2 _).2, h, -End.mul_def]) Empty.elim p
  exact ⟨ψ, fun j m => by simpa [Affine.eval] using l ⟨j, m⟩⟩

omit [IsHard (lin R)] [Solvable R] in
theorem exact_val {S : ShortComplex (Val R)} (h : S.Exact) : Function.Exact S.f.hom S.g.hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (h.map (BigLength.finite R).ι)

variable {P : Type 1} [Category.{0} P] [Preadditive P] [HasFiniteBiproducts P]

omit [IsHard (lin R)] [Solvable R] in
theorem exists_retraction {F X : P ⥤ Val R} [F.Additive] [X.Additive] (i : F ⟶ X) (pure : ∀ {N V Z : P} (a : N ⟶ V) (b : N ⟶ Z) x v, (X.map b).hom x = 0 →
    (X.map a).hom x = (i.app V).hom v → ∃ f, (F.map b).hom f = 0 ∧ (F.map a).hom f = v) :
    ∃ (g : Common.{1} ℤ (Val R) (Val R)) (p : X ⋙ g.J.toFunctor ⟶ F ⋙ g.J.toFunctor), Functor.whiskerRight i _ ≫ p = 𝟙 _ := by
  obtain ⟨g, h⟩ := exists_generic ℤ X F
  let p : X ⋙ g.J.toFunctor ⟶ F ⋙ g.J'.toFunctor := ⟨g.app, fun _ _ => g.naturality⟩
  have this (V) : len (F.obj V) ≤ rank (g.J.map (i.app V) ≫ g.app V ≫ g.J'.map (𝟙 _)) := h _ _ fun a b => by
    let q := i.app V ≫ cokernel.π (subformula X a b)
    have : Within (kernel.ι q) (subformula F a b) := by
      ext v
      obtain ⟨x, e⟩ := (exact_val (ShortComplex.exact_cokernel (subformula X a b)) _).1 ((exact_val (ShortComplex.exact_kernel q)).apply_apply_eq_zero v)
      obtain ⟨f, z, w⟩ := pure a b _ _ ((exact_val (ShortComplex.exact_kernel (X.map b))).apply_apply_eq_zero x) e
      obtain ⟨y, rfl⟩ := (exact_val (ShortComplex.exact_kernel (F.map b)) f).1 z
      exact (exact_val (ShortComplex.exact_cokernel (subformula F a b)) _).2 ⟨y, w⟩
    have := this.rank_le (𝟙 _)
    rw [Category.comp_id (kernel.ι q), rank_of_mono] at this
    linarith [len_kernel q]
  have this (V) : IsIso ((Functor.whiskerRight i _ ≫ p).app V) := by
    replace := this V
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at this
    exact (isIso_iff_rank _).2 ⟨(rank_le_src _).antisymm ((len_obj g.J.toFunctor _).trans_le ((one_mul _).trans_le this)),
      (rank_le_tgt _).antisymm ((len_obj g.J'.toFunctor _).trans_le ((one_mul _).trans_le this))⟩
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight i _ ≫ p)
  exact ⟨g.1, p ≫ inv (Functor.whiskerRight i _ ≫ p), by rw [← Category.assoc, IsIso.hom_inv_id]⟩

variable {U V Θ : P ⥤ Val R} (i : U ⟶ V) (u : U ⟶ Θ)

structure Wild where
  {A : Type 1}
  [ring : Ring A]
  ρ : R →+* A
  solves : Solves ρ
  entry (M) : (V.obj M).obj →+ Module.Dual R (Θ.obj M).obj →+ A
  left (M t v l) : entry M (t • v) l = ρ t * entry M v l
  right (M t v l) : entry M v (LinearMap.toSpanSingleton R R t ∘ₗ l) = entry M v l * ρ t
  natural {M N} (m : M ⟶ N) (v l) : entry N ((V.map m).hom v) l = entry M v (l ∘ₗ (Θ.map m).hom.hom)
  extend (M y l) : entry M ((i.app M).hom y) l = ρ (l ((u.app M).hom y))

attribute [instance] Wild.ring

theorem exists_wild [V.Additive] [Θ.Additive]
    (pure : ∀ {M N} (m : M ⟶ N) y y', (V.map m).hom y = (i.app N).hom y' → ∃ w, (Θ.map m).hom w = (u.app N).hom y') : Nonempty (Wild i u) := by
  let K (M) := ((i.app M).hom.hom.prod (-(u.app M).hom.hom)).range
  let X : P ⥤ Val R :=
    { obj M := ⟨.of R (_ ⧸ K M), (moduleLength_le_of_surjective _ (K M).mkQ_surjective).trans_lt (moduleLength_prod.trans_lt (ENNReal.add_lt_top.2 ⟨(V.obj M).2, (Θ.obj M).2⟩))⟩
      map m := ObjectProperty.homMk <| ModuleCat.ofHom <| Submodule.mapQ _ _ ((V.map m).hom.hom.prodMap (Θ.map m).hom.hom) <| by
        rintro _ ⟨y, rfl⟩
        exact ⟨(U.map m).hom y, Prod.ext congr($(i.naturality m).hom y) (congr(-$(u.naturality m).hom y).trans (map_neg (Θ.map m).hom.hom _).symm)⟩
      map_id _ := by ext <;> simp
      map_comp _ _ := by ext <;> simp }
  have add {Y Z : Val R} (f g : Y ⟶ Z) : (f + g).hom = f.hom + g.hom := rfl
  have : X.Additive := ⟨by intros; ext <;> simp [X, add, ← Submodule.Quotient.mk_add]⟩
  let j : Θ ⟶ X := ⟨fun M => ObjectProperty.homMk (ModuleCat.ofHom ((K M).mkQ ∘ₗ .inr ..)), by intros; ext; simp [X]⟩
  let k : V ⟶ X := ⟨fun M => ObjectProperty.homMk (ModuleCat.ofHom ((K M).mkQ ∘ₗ .inl ..)), by intros; ext; simp [X]⟩
  have := hasBinaryBiproducts_of_finite_biproducts P
  obtain ⟨g, p, e⟩ := exists_retraction j fun a b => (Submodule.mkQ_surjective _).forall.2 fun x v z e => by
    obtain ⟨y, w⟩ := (Submodule.Quotient.eq _).1 <| show (X.map (biprod.lift a b)).hom ((K _).mkQ x) = (Θ.map biprod.inl ≫ j.app _).hom v by
      rw [j.naturality, biprod.lift_eq, X.map_add, X.map_comp, X.map_comp]
      exact congr((X.map biprod.inl).hom $e + (X.map biprod.inr).hom $z).trans (add_eq_left.2 (map_zero _))
    obtain ⟨f, o⟩ := pure (biprod.lift a b) x.1 y ((sub_zero _).symm.trans congr($(w).1).symm)
    have : (Θ.map (biprod.lift a b)).hom (x.2 + f) = (Θ.map biprod.inl).hom v := by
      have : -(u.app _).hom y = (Θ.map (biprod.lift a b)).hom x.2 - (Θ.map biprod.inl).hom v := congr($(w).2)
      rw [map_add, o, ← sub_neg_eq_add, this, sub_sub_cancel]
    have this {Y} (q : _ ⟶ Y) : (Θ.map (biprod.lift a b ≫ q)).hom (x.2 + f) = (Θ.map (biprod.inl ≫ q)).hom v := by
      rw [Θ.map_comp, Θ.map_comp]; exact congrArg (Θ.map q).hom this
    exact ⟨x.2 + f, by simpa using this biprod.snd, by simpa using this biprod.fst⟩
  let : SemiLength g.Dᵒᵖ := ⟨(len ·.unop), fun _ => len_nonneg _, fun _ h => (len_add _ h.unop).trans (add_comm ..)⟩
  let J := g.J.toFunctor
  let pt {Y : Val R} : Y.obj →+ (unit R ⟶ Y) := .mk' (fun v => ObjectProperty.homMk (ModuleCat.ofHom (.toSpanSingleton R _ v))) (by intros; ext; simp [add])
  let co {Y : Val R} : Module.Dual R Y.obj →+ (Y ⟶ unit R) := .mk' (ObjectProperty.homMk <| ModuleCat.ofHom ·) fun _ _ => rfl
  have comp {Y Z : Val R} (f : Y ⟶ Z) (v) : pt (f.hom v) = pt v ≫ f := by ext; simp [pt]
  let ρ : R →+* End (Opposite.op (J.obj (unit R))) := .mk' ⟨⟨fun t => (J.map (pt t)).op, by rw [show pt (Y := unit R) (1 : R) = 𝟙 _ by ext; simp [pt]]; simp⟩,
    fun s t => congrArg Quiver.Hom.op ((J.congr_map (comp (pt (Y := unit R) t) s)).trans (J.map_comp ..))⟩ fun s t =>
      congrArg Quiver.Hom.op ((J.congr_map ((pt (Y := unit R)).map_add s t)).trans J.map_add)
  have one : len (unit R) = 1 := show rdim R R = 1 by simp
  refine ⟨ρ, solves (X := Opposite.op (J.obj (unit R))) ((len_obj J (unit R)).trans_gt (by rw [one]; simp)) ρ, fun M => .mk' (fun v => .mk' (fun l => (J.map (pt v) ≫ J.map (k.app M) ≫ p.app M ≫ J.map (co l)).op)
    fun _ _ => by simp) fun _ _ => by ext; simp, fun M t v l => Quiver.Hom.unop_inj ?_, fun M t v l => Quiver.Hom.unop_inj ?_,
    fun m v l => Quiver.Hom.unop_inj ?_, fun M y l => Quiver.Hom.unop_inj ?_⟩
  · exact (J.congr_map (comp (pt v) t) =≫ _).trans (J.map_comp_assoc ..)
  · change _ ≫ _ ≫ _ ≫ J.map (co l ≫ pt (Y := unit R) t) = (_ ≫ _ ≫ _ ≫ _) ≫ J.map (pt (Y := unit R) t)
    simp
  · change _ ≫ _ = _ ≫ _ ≫ _ ≫ J.map (Θ.map m ≫ co l)
    rw [comp, J.map_comp_assoc, J.map_comp]
    exact _ ≫= by simpa using (Functor.whiskerRight k J ≫ p).naturality_assoc m (J.map (co l))
  have : (k.app M).hom ((i.app M).hom y) = (j.app M).hom ((u.app M).hom y) := (Submodule.Quotient.eq _).2 ⟨y, by simp⟩
  change _ ≫ _ = J.map (pt ((co l).hom ((u.app M).hom y)))
  rw [← J.map_comp_assoc, ← comp, this, comp, J.map_comp_assoc, comp (co l), J.map_comp]
  exact _ ≫= (reassoc_of% (show J.map (j.app M) ≫ p.app M = 𝟙 _ from congr($(e).app M))) _

end Arakelov.Theta.Exist
