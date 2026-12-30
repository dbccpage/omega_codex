import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.DualSelmerDimensionCount
open Module ArtinSoluble ArtinSoluble.Tate Selmer

section LinAlg
variable {κ V W U : Type} [Field κ] [AddCommGroup V] [Module κ V] [AddCommGroup W] [Module κ W]
  [AddCommGroup U] [Module κ U]

theorem finrank_split [FiniteDimensional κ V] (f : V →ₗ[κ] W) (P : Submodule κ V) :
    finrank κ P = finrank κ (P.map f) + finrank κ ↥(P ⊓ LinearMap.ker f) := by
  have h := (f.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, ← Submodule.finrank_map_subtype_eq P ((LinearMap.ker f).comap P.subtype), Submodule.map_comap_subtype]

theorem finrank_comap_inj (g : U →ₗ[κ] V) (hg : Function.Injective g) (P : Submodule κ V) :
    finrank κ (P.comap g) = finrank κ ↥(P ⊓ LinearMap.range g) := by
  rw [(Submodule.equivMapOfInjective g hg (P.comap g)).finrank_eq, Submodule.map_comap_eq, inf_comm]

theorem finrank_exact [FiniteDimensional κ V] (g : U →ₗ[κ] V) (f : V →ₗ[κ] W) (hg : Function.Injective g)
    (hgf : LinearMap.range g = LinearMap.ker f) (P : Submodule κ V) :
    finrank κ P = finrank κ (P.map f) + finrank κ (P.comap g) := by
  rw [finrank_split f P, finrank_comap_inj g hg, hgf]

end LinAlg

section Adj
variable {κ ι ι' : Type} [Field κ] [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

omit [DecidableEq ι] [DecidableEq ι'] in
theorem dot_mulVec (M : Matrix ι' ι κ) (a : ι → κ) (b : ι' → κ) : (M.mulVec a) ⬝ᵥ b = a ⬝ᵥ (M.transpose.mulVec b) := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]

theorem ext_dot {a b : ι → κ} (h : ∀ x : ι → κ, x ⬝ᵥ a = x ⬝ᵥ b) : a = b := by
  funext i
  have := h (Pi.single i 1)
  simpa using this

def adj (f : (ι → κ) →ₗ[κ] (ι' → κ)) : (ι' → κ) →ₗ[κ] (ι → κ) := (LinearMap.toMatrix' f).transpose.mulVecLin

omit [DecidableEq ι'] in
theorem adj_spec (f : (ι → κ) →ₗ[κ] (ι' → κ)) (x : ι → κ) (y : ι' → κ) : f x ⬝ᵥ y = x ⬝ᵥ adj f y := by
  rw [adj, Matrix.mulVecLin_apply, ← dot_mulVec, LinearMap.toMatrix'_mulVec]

theorem adj_injective {f : (ι → κ) →ₗ[κ] (ι' → κ)} (hf : Function.Surjective f) : Function.Injective (adj f) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  refine ext_dot fun z => ?_
  obtain ⟨x, rfl⟩ := hf z
  rw [adj_spec, hy]; simp

theorem surj_of_adj {f : (ι → κ) →ₗ[κ] (ι' → κ)} (hf : Function.Injective f) (ft : (ι' → κ) →ₗ[κ] (ι → κ))
    (hft : ∀ x y, f x ⬝ᵥ y = x ⬝ᵥ ft y) : Function.Surjective ft := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  intro z
  refine ⟨adj g z, ext_dot fun x => ?_⟩
  rw [← hft, ← adj_spec, ← LinearMap.comp_apply, hg, LinearMap.id_apply]

omit [DecidableEq ι] in
theorem card_exact {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (j : (ι₁ → κ) →ₗ[κ] (ι → κ)) (q : (ι → κ) →ₗ[κ] (ι₂ → κ)) (hj : Function.Injective j)
    (hq : Function.Surjective q) (hex : LinearMap.range j = LinearMap.ker q) :
    Fintype.card ι = Fintype.card ι₁ + Fintype.card ι₂ := by
  have h := q.finrank_range_add_finrank_ker
  rw [← hex, LinearMap.finrank_range_of_inj hj, LinearMap.range_eq_top.2 hq, finrank_top,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
  omega

theorem dual_exact {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (j : (ι₁ → κ) →ₗ[κ] (ι → κ)) (q : (ι → κ) →ₗ[κ] (ι₂ → κ)) (hj : Function.Injective j)
    (hq : Function.Surjective q) (hex : LinearMap.range j = LinearMap.ker q) (jt : (ι → κ) →ₗ[κ] (ι₁ → κ))
    (hjt : ∀ x y, j x ⬝ᵥ y = x ⬝ᵥ jt y) : LinearMap.range (adj q) = LinearMap.ker jt := by
  have hle : LinearMap.range (adj q) ≤ LinearMap.ker jt := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    refine ext_dot fun x₁ => ?_
    have h0 : q (j x₁) = 0 := LinearMap.mem_ker.1 (hex ▸ LinearMap.mem_range_self j x₁)
    rw [← hjt, ← adj_spec, h0]; simp
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 := jt.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (surj_of_adj hj jt hjt), finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at h1
  rw [LinearMap.finrank_range_of_inj (adj_injective hq), Module.finrank_fintype_fun_eq_card]
  have := card_exact j q hj hq hex
  omega

end Adj

section Coc
variable {A κ : Type} [CommRing A] [Field κ] [Algebra A κ]

theorem factor {G X Y : Type} [Group G] [TopologicalSpace G] [AddCommGroup X] [Module κ X] [Module A X]
    [IsScalarTower A κ X] [AddCommGroup Y] [Module κ Y] [Module A Y] [IsScalarTower A κ Y]
    {π : Representation κ G X} {π' : Representation κ G Y} {J : Set G} (f : X →ₗ[κ] Y) (hf : Function.Injective f)
    (hfe : ∀ g x, f (π g x) = π' g (f x)) {h : G → Y} (hh : IsContCocycle A π' J h)
    (hr : ∀ g, h g ∈ LinearMap.range f) : ∃ h₁ : G → X, IsContCocycle A π J h₁ ∧ ∀ g, f (h₁ g) = h g := by
  obtain ⟨f', hf'⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  have e : ∀ g, f (f' (h g)) = h g := fun g => by
    obtain ⟨z, hz⟩ := hr g
    rw [← hz, ← LinearMap.comp_apply f' f, hf', LinearMap.id_apply]
  refine ⟨fun g => f' (h g), ⟨fun a b => hf ?_, hh.cont.map (f'.restrictScalars A), fun g hg => hf ?_⟩, e⟩
  · rw [e (a * b), map_add, hfe, e a, e b, hh.mul]
  · rw [e, hh.unr g hg, map_zero]

variable {G ι ι' ι'' : Type} [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι'']

variable (A) in
def ccMap (J : Set G) (ρ : MatRep G ι κ) (ρ' : MatRep G ι' κ) (f : (ι → κ) →ₗ[κ] (ι' → κ))
    (hf : ∀ g x, f (ρ.lin g x) = ρ'.lin g (f x)) : contCocycles A ρ.lin J →ₗ[κ] contCocycles A ρ'.lin J where
  toFun h := ⟨fun g => f (h.1 g), h.2.map (f.restrictScalars A) hf⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add f _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul f _ _)

theorem ccMap_exact (J : Set G) (ρ₁ : MatRep G ι' κ) (ρ : MatRep G ι κ) (ρ₂ : MatRep G ι'' κ)
    (f : (ι' → κ) →ₗ[κ] (ι → κ)) (f' : (ι → κ) →ₗ[κ] (ι'' → κ)) (hf : ∀ g x, f (ρ₁.lin g x) = ρ.lin g (f x))
    (hf' : ∀ g x, f' (ρ.lin g x) = ρ₂.lin g (f' x)) (hinj : Function.Injective f)
    (hex : LinearMap.range f = LinearMap.ker f') :
    Function.Injective (ccMap A J ρ₁ ρ f hf) ∧
      LinearMap.range (ccMap A J ρ₁ ρ f hf) = LinearMap.ker (ccMap A J ρ ρ₂ f' hf') := by
  refine ⟨fun a b e => Subtype.ext (funext fun g => hinj (congrFun (congrArg Subtype.val e) g)), ?_⟩
  ext h
  constructor
  · rintro ⟨h₁, rfl⟩
    rw [LinearMap.mem_ker]
    exact Subtype.ext (funext fun g => LinearMap.mem_ker.1 (hex ▸ LinearMap.mem_range_self f _))
  · intro hk
    have h0 : ∀ g, f' (h.1 g) = 0 := fun g => congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 hk)) g
    obtain ⟨h₁, hh₁, e⟩ := factor f hinj hf h.2 (fun g => hex ▸ LinearMap.mem_ker.2 (h0 g))
    exact ⟨⟨h₁, hh₁⟩, Subtype.ext (funext e)⟩

end Coc

section Loc
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {σ : Type} [Fintype σ] {v : σ → Place p}
  {A κ ι ι' ι'' : Type} [CommRing A] [Field κ] [Algebra A κ] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι'']

variable (A v) in
def locMap (ρ : MatRep K.toSubgroup ι κ) (ρ' : MatRep K.toSubgroup ι' κ) (f : (ι → κ) →ₗ[κ] (ι' → κ))
    (hf : ∀ g x, f (ρ.lin g x) = ρ'.lin g (f x)) : (∀ i, ρ.localOneCocycles A (v i)) →ₗ[κ] (∀ i, ρ'.localOneCocycles A (v i)) :=
  LinearMap.pi fun i => ccMap A ∅ (ρ.loc (v i)) (ρ'.loc (v i)) f (fun _ _ => hf _ _) ∘ₗ LinearMap.proj i

omit [Fact p.Prime] [Fintype σ] in
theorem locMap_exact (ρ₁ : MatRep K.toSubgroup ι' κ) (ρ : MatRep K.toSubgroup ι κ) (ρ₂ : MatRep K.toSubgroup ι'' κ)
    (f : (ι' → κ) →ₗ[κ] (ι → κ)) (f' : (ι → κ) →ₗ[κ] (ι'' → κ)) (hf : ∀ g x, f (ρ₁.lin g x) = ρ.lin g (f x))
    (hf' : ∀ g x, f' (ρ.lin g x) = ρ₂.lin g (f' x)) (hinj : Function.Injective f)
    (hex : LinearMap.range f = LinearMap.ker f') :
    Function.Injective (locMap (A := A) (v := v) ρ₁ ρ f hf) ∧
      LinearMap.range (locMap (A := A) (v := v) ρ₁ ρ f hf) = LinearMap.ker (locMap (A := A) (v := v) ρ ρ₂ f' hf') := by
  have H := fun i => ccMap_exact (A := A) ∅ (ρ₁.loc (v i)) (ρ.loc (v i)) (ρ₂.loc (v i)) f f' (fun g x => hf _ _)
    (fun g x => hf' _ _) hinj hex
  refine ⟨fun a b e => funext fun i => (H i).1 (congrFun e i), ?_⟩
  ext x
  constructor
  · rintro ⟨x₁, rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    have := (H i).2 ▸ LinearMap.mem_range_self (ccMap A ∅ (ρ₁.loc (v i)) (ρ.loc (v i)) f (fun g x => hf _ _)) (x₁ i)
    exact LinearMap.mem_ker.1 this
  · intro hk
    have h0 : ∀ i, x i ∈ LinearMap.ker (ccMap A ∅ (ρ.loc (v i)) (ρ₂.loc (v i)) f' (fun g x => hf' _ _)) :=
      fun i => LinearMap.mem_ker.2 (congrFun (LinearMap.mem_ker.1 hk) i)
    choose x₁ hx₁ using fun i => (H i).2 ▸ h0 i
    exact ⟨x₁, funext hx₁⟩

omit [Fact p.Prime] [Fintype σ] [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι''] in
theorem loc_cobd (ρ : MatRep K.toSubgroup ι κ) (w : Place p) (c : ι → κ) :
    loc w (cobd ρ.lin c) = cobd (ρ.loc w).lin c := by
  funext g
  simp only [cobd_apply]
  rfl

variable [CA.IsCNL A]

omit [CA.IsCNL A] in
theorem tate_adj {ρ : MatRep K.toSubgroup ι κ} {ρ' : MatRep K.toSubgroup ι' κ} (f : (ι → κ) →ₗ[κ] (ι' → κ))
    (hf : ∀ g x, f (ρ.lin g x) = ρ'.lin g (f x)) (ft : (ι' → κ) →ₗ[κ] (ι → κ)) (hft : ∀ x y, f x ⬝ᵥ y = x ⬝ᵥ ft y) :
    ∀ g y, ft ((ρ'.tate A).lin g y) = (ρ.tate A).lin g (ft y) := by
  intro g y
  refine ext_dot fun x => ?_
  rw [← hft, MatRep.lin_apply, MatRep.lin_apply, MatRep.tate_apply, MatRep.tate_apply, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, ← dot_mulVec, ← dot_mulVec, ← MatRep.lin_apply,
    ← MatRep.lin_apply, ← hf, hft]

omit [Fintype σ] [CA.IsCNL A] [DecidableEq ι] [DecidableEq ι'] in
theorem pair_comp {w : Place p} (f : (ι → κ) →ₗ[κ] (ι' → κ)) (ft : (ι' → κ) →ₗ[κ] (ι → κ))
    (hft : ∀ x y, f x ⬝ᵥ y = x ⬝ᵥ ft y) (x : Loc K.toSubgroup w → ι → κ) (y : Loc K.toSubgroup w → ι' → κ) :
    pair A (fun g => f (x g)) y = pair A x (fun g => ft (y g)) := by
  unfold pair
  congr 1
  funext a b
  simp only [cup, smul_eq_mul]
  change (y (a * b) - y a) ⬝ᵥ f (x a) = (ft (y (a * b)) - ft (y a)) ⬝ᵥ x a
  rw [dotProduct_comm, hft, ← map_sub, dotProduct_comm]

theorem mem_dualSelmerCondition {ρ : MatRep K.toSubgroup ι κ} (hρ : ρ.IsRep A S) (L : Submodule κ (∀ i, ρ.localOneCocycles A (v i)))
    (y : (ρ.tate A).cocycles A S) :
    y ∈ (L.map (pairAll hρ v)).dualCoannihilator.comap (locAll S A v (ρ.tate A)) ↔
      ∀ x ∈ L, ∑ i, pair A (x i).1 (loc (v i) y.1) = 0 := by
  simp only [Submodule.mem_comap, Submodule.mem_dualCoannihilator, Submodule.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, pairAll_apply, IsTate.form_apply]
  rfl

end Loc
end ArtinAllFieldsProofs.DualSelmerDimensionCount
