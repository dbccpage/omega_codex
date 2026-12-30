import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.PairMorphismsTransfer
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.RestrictionLemmas
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
section
open CategoryTheory
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArithmeticGroupCohomology.DualSteinbergSequences
open ArithmeticGroupCohomology.HochschildSerrePairMaps
variable {Γ 𝒢 T : Type} [Group Γ] [Group 𝒢] [CommRing T] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ}
  (X : Geom ι K n) (M : Rep T Γ)
abbrev BuildingFunctionsRep : Rep T Γ := funRep (X.Lin ⊕ X.Pln) M
def constantFunctionsMor (Y : Type) [MulAction Γ Y] : EquivariantRepMap (MonoidHom.id Γ) M (funRep Y M) :=
  ⟨LinearMap.pi fun _ => LinearMap.id, fun _ _ => rfl⟩
def extendZeroFromLines : EquivariantRepMap (MonoidHom.id Γ) (funRep X.Lin M) (BuildingFunctionsRep X M) :=
  ⟨{ toFun := fun f => Sum.elim f 0
     map_add' := fun f g => by ext (x | x) <;> simp
     map_smul' := fun c f => by ext (x | x) <;> simp },
   fun γ f => by
    funext y
    rcases y with y | y
    · rfl
    · exact (map_zero (M.ρ γ)).symm⟩
def resP : EquivariantRepMap (MonoidHom.id Γ) (BuildingFunctionsRep X M) (funRep X.Pln M) :=
  ⟨LinearMap.funLeft T M.V Sum.inr, fun _ _ => rfl⟩
def e1 : RepShortExact (funRep X.Lin M) (BuildingFunctionsRep X M) (funRep X.Pln M) where
  i := extendZeroFromLines X M
  p := resP X M
  inj f g h := funext fun x => congrFun h (.inl x)
  ex f := ⟨fun h => ⟨fun x => f (.inl x), by
      funext y
      rcases y with y | y
      · rfl
      · exact (congrFun h y).symm⟩, by
    rintro ⟨g, rfl⟩
    rfl⟩
  surj f := ⟨Sum.elim 0 f, rfl⟩
theorem bdry_le (γ : Γ) : LinearMap.range (X.bdry M).hom.toLinearMap ≤
    (LinearMap.range (X.bdry M).hom.toLinearMap).comap (funRho X.Flag M γ) := by
  rintro _ ⟨f, rfl⟩
  exact ⟨(funRho (X.Lin ⊕ X.Pln) M) γ f, LinearMap.congr_fun ((X.bdry M).hom.isIntertwining' γ) f⟩
def BoundaryImageRep : Rep T Γ := Rep.of ((funRho X.Flag M).subrepresentation _ (bdry_le X M))
theorem ker_bdry (hC : X.Conn) (f : (BuildingFunctionsRep X M).V) (h : ∀ p : X.Flag, f (.inl p.1.1) = f (.inr p.1.2))
    (x y : X.Lin ⊕ X.Pln) : f x = f y :=
  (hC.2 (fun z => f z = f x) (fun ℓ W hi => by rw [h ⟨(ℓ, W), hi⟩]) x y rfl).symm
def e2 (hC : X.Conn) : RepShortExact M (BuildingFunctionsRep X M) (BoundaryImageRep X M) where
  i := constantFunctionsMor M _
  p := ⟨(X.bdry M).hom.toLinearMap.rangeRestrict, fun γ f => Subtype.ext
    (LinearMap.congr_fun ((X.bdry M).hom.isIntertwining' γ) f)⟩
  inj a b h := congrFun h (.inl hC.1.some)
  ex f := ⟨fun h => ⟨f (.inl hC.1.some), funext fun y => ker_bdry X M hC f (fun p => by
      have := congrFun (congrArg Subtype.val h) p
      exact sub_eq_zero.1 this) _ _⟩, by
    rintro ⟨m, rfl⟩
    exact Subtype.ext (funext fun p => sub_self m)⟩
  surj := LinearMap.surjective_rangeRestrict _
def e3 : RepShortExact (BoundaryImageRep X M) (funRep X.Flag M) (X.stein M) where
  i := ⟨Submodule.subtype _, fun _ _ => rfl⟩
  p := ⟨Submodule.mkQ _, fun _ _ => rfl⟩
  inj := Subtype.val_injective
  ex f := by
    show Submodule.Quotient.mk f = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => ⟨⟨f, h⟩, rfl⟩, by rintro ⟨g, rfl⟩; exact g.2⟩
  surj := Submodule.mkQ_surjective _
theorem res_cst (j : ℕ) (x : groupCohomology M j) :
    (resP X M).coh j ((constantFunctionsMor M _).coh j x) = toStr X.Pln M j x :=
  coh_comp (constantFunctionsMor M _) (resP X M) (constantFunctionsMor M _) (fun _ => rfl) (fun _ => rfl) j x
theorem dies_groupCohomology_image_succ (hC : X.Conn) {𝔪 : Ideal T} (h𝔪 : 𝔪.IsPrime) (q : ℕ)
    (hL : LocalisationVanishes 𝔪 (groupCohomology (funRep X.Lin M) (q + 1)))
    (h1 : LocalisationVanishes 𝔪 (groupCohomology (funRep X.Pln M) (q + 1) ⧸ LinearMap.range (toStr X.Pln M (q + 1))))
    (h2 : LocalisationVanishes 𝔪 (LinearMap.ker (toStr X.Pln M (q + 2)))) :
    LocalisationVanishes 𝔪 (groupCohomology (BoundaryImageRep X M) (q + 1)) := by
  obtain ⟨s, hs, ks⟩ := hL
  obtain ⟨t, ht, kt⟩ := h1
  obtain ⟨u, hu, ku⟩ := h2
  refine ⟨s * t * u, fun hm => ?_, fun y => ?_⟩
  · exact (h𝔪.mem_or_mem hm).elim (fun h => (h𝔪.mem_or_mem h).elim hs ht) hu
  have hd : (e2 X M hC).dl (q + 1) y ∈ LinearMap.ker (toStr X.Pln M (q + 2)) := by
    have h := ((e2 X M hC).ex1 (q + 1)).apply_apply_eq_zero y
    rw [LinearMap.mem_ker, ← res_cst X M]
    exact (congrArg _ h).trans (map_zero _)
  have h0 : (e2 X M hC).dl (q + 1) (u • y) = 0 := by
    rw [map_smul]
    exact congrArg Subtype.val (ku ⟨_, hd⟩)
  obtain ⟨x, hx⟩ := ((e2 X M hC).ex3 (q + 1) _).1 h0
  obtain ⟨m, hm⟩ : t • (resP X M).coh (q + 1) x ∈ LinearMap.range (toStr X.Pln M (q + 1)) :=
    (Submodule.Quotient.mk_eq_zero _).1 (kt (Submodule.Quotient.mk _))
  have h3 : (resP X M).coh (q + 1) (t • x - (constantFunctionsMor M _).coh (q + 1) m) = 0 := by
    rw [map_sub, map_smul, res_cst, hm, sub_self]
  obtain ⟨w, hw⟩ := ((e1 X M).ex2 (q + 1) _).1 h3
  have h4 : s • (t • x - (constantFunctionsMor M _).coh (q + 1) m) = 0 := by
    rw [← hw, ← map_smul, ks, map_zero]
  have h5 : (e2 X M hC).p.coh (q + 1) ((constantFunctionsMor M _).coh (q + 1) m) = 0 :=
    ((e2 X M hC).ex2 (q + 1)).apply_apply_eq_zero m
  have h6 := congrArg ((e2 X M hC).p.coh (q + 1)) h4
  rw [map_smul, map_sub, h5, sub_zero, map_smul, hx, map_zero] at h6
  rw [mul_smul, mul_smul]
  exact h6
theorem dies_groupCohomology_steinberg (hC : X.Conn) {𝔪 : Ideal T} (h𝔪 : 𝔪.IsPrime) (q : ℕ)
    (hL : LocalisationVanishes 𝔪 (groupCohomology (funRep X.Lin M) (q + 1)))
    (hF : LocalisationVanishes 𝔪 (groupCohomology (funRep X.Flag M) q))
    (h1 : LocalisationVanishes 𝔪 (groupCohomology (funRep X.Pln M) (q + 1) ⧸ LinearMap.range (toStr X.Pln M (q + 1))))
    (h2 : LocalisationVanishes 𝔪 (LinearMap.ker (toStr X.Pln M (q + 2)))) :
    LocalisationVanishes 𝔪 (groupCohomology (X.stein M) q) :=
  diesExt _ _ _ _ 𝔪 _ _ h𝔪 ((e3 X M).ex3 q) hF (by
    have h := dies_groupCohomology_image_succ X M hC h𝔪 q hL h1 h2
    exact h)
end ArithmeticGroupCohomology.DualSteinbergSequences
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SteinbergLengthDevissage
variable {T Γ : Type} [CommRing T] [Group Γ]

theorem shortExact_of_injective_surjective_exact (C : ShortComplex (Rep T Γ)) (h1 : Function.Injective C.f.hom) (h2 : Function.Surjective C.g.hom)
    (h3 : ∀ x, C.g.hom x = 0 → ∃ y, C.f.hom y = x) : C.ShortExact where
  exact := (forget₂ (Rep T Γ) (ModuleCat T)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 fun x hx => h3 x hx
  mono_f := (Rep.mono_iff_injective _).2 h1
  epi_g := (Rep.epi_iff_surjective _).2 h2

theorem exists_preimage_of_shortExact {C : ShortComplex (Rep T Γ)} (h : C.ShortExact) (x) (hx : C.g.hom x = 0) : ∃ y, C.f.hom y = x :=
  (ShortComplex.moduleCat_exact_iff _).1 (h.exact.map (forget₂ (Rep T Γ) (ModuleCat T))) x hx

theorem injective_of_shortExact {C : ShortComplex (Rep T Γ)} (h : C.ShortExact) : Function.Injective C.f.hom :=
  have := h.mono_f
  (Rep.mono_iff_injective _).1 this

theorem surjective_of_shortExact {C : ShortComplex (Rep T Γ)} (h : C.ShortExact) : Function.Surjective C.g.hom :=
  have := h.epi_g
  (Rep.epi_iff_surjective _).1 this

theorem hom_comm {M M' : Rep T Γ} (f : M ⟶ M') (γ : Γ) (x : M.V) : f.hom (M.ρ γ x) = M'.ρ γ (f.hom x) :=
  LinearMap.congr_fun (f.hom.isIntertwining' γ) x

theorem comp_zero {C : ShortComplex (Rep T Γ)} (x) : C.g.hom (C.f.hom x) = 0 := by
  have := congrArg (fun h : C.X₁ ⟶ C.X₃ => h.hom x) C.zero
  exact this

def funPostcompLinear (Y : Type) {M M' : Rep T Γ} (f : M ⟶ M') : (Y → M.V) →ₗ[T] (Y → M'.V) :=
  f.hom.toLinearMap.compLeft Y

def funMap (Y : Type) [MulAction Γ Y] {M M' : Rep T Γ} (f : M ⟶ M') : funRep Y M ⟶ funRep Y M' :=
  Rep.ofHom ⟨funPostcompLinear Y f, fun γ => LinearMap.ext fun h => funext fun y => hom_comm f γ _⟩

def funRepFunctor (Y : Type) [MulAction Γ Y] : Rep T Γ ⥤ Rep T Γ where
  obj := funRep Y
  map := funMap Y
  map_id _ := rfl
  map_comp _ _ := rfl

instance (Y : Type) [MulAction Γ Y] : (funRepFunctor (T := T) (Γ := Γ) Y).PreservesZeroMorphisms where
  map_zero _ _ := rfl

theorem funRepFunctor_shortExact (Y : Type) [MulAction Γ Y] (C : ShortComplex (Rep T Γ)) (h : C.ShortExact) :
    (C.map (funRepFunctor Y)).ShortExact := by
  refine shortExact_of_injective_surjective_exact _ (fun f f' e => funext fun y => injective_of_shortExact h (congrFun e y)) (fun f => ?_) fun f hf => ?_
  · choose s hs using surjective_of_shortExact h
    exact ⟨fun y => s (f y), funext fun y => hs _⟩
  · choose s hs using fun y => exists_preimage_of_shortExact h (f y) (congrFun hf y)
    exact ⟨s, funext hs⟩

variable {𝒢 : Type} [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ} (X : Geom ι K n)

def mkS (M : Rep T Γ) (f : X.Flag → M.V) : (X.stein M).V :=
  Submodule.Quotient.mk (p := LinearMap.range (X.bdry M).hom.toLinearMap) f

theorem steinbergMk_surjective (M : Rep T Γ) (q : (X.stein M).V) : ∃ f, mkS X M f = q :=
  Submodule.Quotient.mk_surjective _ q

theorem exists_boundary_of_steinbergMk_eq_zero {M : Rep T Γ} {f : X.Flag → M.V} (h : mkS X M f = 0) :
    ∃ g : X.Lin ⊕ X.Pln → M.V, ∀ p : X.Flag, g (.inl p.1.1) - g (.inr p.1.2) = f p := by
  obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  exact ⟨g, fun p => congrFun hg p⟩

def steinL {M M' : Rep T Γ} (f : M ⟶ M') : (X.stein M).V →ₗ[T] (X.stein M').V :=
  Submodule.mapQ _ _ (funPostcompLinear X.Flag f) (by
    rintro _ ⟨g, rfl⟩
    exact ⟨funPostcompLinear _ f g, funext fun p => (map_sub f.hom _ _).symm⟩)

theorem steinL_mk {M M' : Rep T Γ} (f : M ⟶ M') (h : X.Flag → M.V) :
    steinL X f (mkS X M h) = mkS X M' fun p => f.hom (h p) := rfl

def steinMap {M M' : Rep T Γ} (f : M ⟶ M') : X.stein M ⟶ X.stein M' :=
  Rep.ofHom ⟨steinL X f, fun γ => LinearMap.ext fun q => by
    obtain ⟨h, rfl⟩ := steinbergMk_surjective X M q
    exact congrArg (mkS X M') (funext fun y => hom_comm f γ _)⟩

def steinF : Rep T Γ ⥤ Rep T Γ where
  obj := X.stein
  map := steinMap X
  map_id M := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun q => ?_))
    obtain ⟨h, rfl⟩ := steinbergMk_surjective X M q
    rfl
  map_comp {M _ _} f g := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun q => ?_))
    obtain ⟨h, rfl⟩ := steinbergMk_surjective X M q
    rfl

instance : (steinF (T := T) X).PreservesZeroMorphisms where
  map_zero M _ := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun q => ?_))
    obtain ⟨h, rfl⟩ := steinbergMk_surjective X M q
    rfl

theorem steinbergMk_boundary (M : Rep T Γ) (g : X.Lin ⊕ X.Pln → M.V) :
    mkS X M (fun p => g (.inl p.1.1) - g (.inr p.1.2)) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 ⟨g, rfl⟩

theorem steinbergMk_sub (M : Rep T Γ) (f f' : X.Flag → M.V) : mkS X M (f - f') = mkS X M f - mkS X M f' := rfl

theorem steinF_exact (hX : X.Conn) (C : ShortComplex (Rep T Γ)) (h : C.ShortExact) :
    (C.map (steinF X)).ShortExact := by
  refine shortExact_of_injective_surjective_exact _ ?_ (fun q => ?_) fun q hq => ?_
  · refine (injective_iff_map_eq_zero (steinL X C.f)).2 fun q hq => ?_
    obtain ⟨f, rfl⟩ := steinbergMk_surjective X _ q
    obtain ⟨g, hg⟩ : ∃ g : X.Lin ⊕ X.Pln → C.X₂.V, ∀ p : X.Flag, g (.inl p.1.1) - g (.inr p.1.2) = C.f.hom (f p) :=
      exists_boundary_of_steinbergMk_eq_zero X hq
    obtain ⟨⟨l₀⟩, hc⟩ := hX
    have hconst : ∀ y, C.g.hom (g y) = C.g.hom (g (.inl l₀)) := fun y =>
      hc (fun x => C.g.hom (g x) = C.g.hom (g (.inl l₀))) (fun l W hi => by
        have e : C.g.hom (g (.inl l) - g (.inr W)) = 0 :=
          (congrArg C.g.hom (hg ⟨(l, W), hi⟩)).trans (comp_zero _)
        rw [map_sub, sub_eq_zero] at e
        rw [e]) (.inl l₀) y rfl
    choose u hu using fun y => exists_preimage_of_shortExact h (g y - g (.inl l₀)) (by rw [map_sub, hconst, sub_self])
    have : f = fun p => u (.inl p.1.1) - u (.inr p.1.2) := funext fun p => injective_of_shortExact h (by
      rw [map_sub, hu, hu, ← hg]; abel)
    rw [this]
    exact steinbergMk_boundary X _ u
  · obtain ⟨f, rfl⟩ := steinbergMk_surjective X _ q
    choose s hs using surjective_of_shortExact h
    exact ⟨mkS X _ fun p => s (f p), congrArg (mkS X _) (funext fun p => hs _)⟩
  · obtain ⟨f, rfl⟩ := steinbergMk_surjective X _ q
    obtain ⟨g, hg⟩ : ∃ g : X.Lin ⊕ X.Pln → C.X₃.V, ∀ p : X.Flag, g (.inl p.1.1) - g (.inr p.1.2) = C.g.hom (f p) :=
      exists_boundary_of_steinbergMk_eq_zero X hq
    choose s hs using surjective_of_shortExact h
    choose u hu using fun p : X.Flag => exists_preimage_of_shortExact h (f p - (s (g (.inl p.1.1)) - s (g (.inr p.1.2)))) (by
      rw [map_sub, map_sub, hs, hs, hg, sub_self])
    refine ⟨mkS X _ u, ?_⟩
    have e : (fun p => C.f.hom (u p)) = f - fun p => s (g (.inl p.1.1)) - s (g (.inr p.1.2)) := funext hu
    show mkS X _ (fun p => C.f.hom (u p)) = _
    rw [e, steinbergMk_sub, steinbergMk_boundary X _ (fun y => s (g y)), sub_zero]

end SteinbergLengthDevissage
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SteinbergLengthDevissage
open StratumEmbeddingCup FiniteLengthDevissage
variable {S 𝒢 T Γ : Type} [CommRing S] [Group 𝒢] [CommRing T] [Algebra S T] [Group Γ] {L : Level S 𝒢}

structure IsExtensionClosedProperty (T : Type) [CommRing T] (P : ∀ (M : Type) [AddCommGroup M] [Module T M], Prop) : Prop where
  zero : ∀ (M : Type) [AddCommGroup M] [Module T M], Subsingleton M → P M
  ext : ∀ (A B C : Type) [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B] [AddCommGroup C] [Module T C]
    (f : A →ₗ[T] B) (g : B →ₗ[T] C), Function.Exact f g → P A → P C → P B
  iso : ∀ (A B : Type) [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B], (A ≃ₗ[T] B) → P A → P B

theorem extension_closed_vanishing_localization {𝔪 : Ideal T} (h𝔪 : 𝔪.IsPrime) : IsExtensionClosedProperty T (fun M _ _ => LocalisationVanishes 𝔪 M) where
  zero _ _ _ _ := localisationVanishes_of_subsingleton h𝔪
  ext A B C _ _ _ _ _ _ f g h := diesExt T A B C 𝔪 f g h𝔪 h
  iso _ _ _ _ _ _ e := localisationVanishes_of_linearEquiv e

theorem finite_mid {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C)
    (h : Function.Exact f g) [Finite A] [Finite C] : Finite B := by
  have : Finite g.ker := Finite.of_surjective (fun x : A => (⟨f x, (h _).2 ⟨x, rfl⟩⟩ : g.ker)) fun y => by
    obtain ⟨x, hx⟩ := (h _).1 y.2
    exact ⟨x, Subtype.ext hx⟩
  have : Finite (B ⧸ g.ker) := Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange g).symm.toEquiv
  exact Finite.of_addSubgroup_quotient g.ker

theorem extFin : IsExtensionClosedProperty T (fun M _ _ => Finite M) where
  zero _ _ _ _ := inferInstance
  ext A B C _ _ _ _ _ _ f g h hA hC := finite_mid f.toAddMonoidHom g.toAddMonoidHom h
  iso _ _ _ _ _ _ e _ := Finite.of_equiv _ e.toEquiv

theorem groupCohomology_devissage_finiteLength [IsLocalRing S] {P : ∀ (M : Type) [AddCommGroup M] [Module T M], Prop} (hP : IsExtensionClosedProperty T P)
    (F : Rep T Γ ⥤ Rep T Γ) [F.PreservesZeroMorphisms]
    (hF : ∀ C : ShortComplex (Rep T Γ), C.ShortExact → (C.map F).ShortExact) (ι : Γ →* 𝒢) (a : L.Act T)
    (b : (Level.triv S L.K).Act T) (j : ℕ)
    (hχ : ∀ k, (L.χ k : S) - 1 ∈ IsLocalRing.maximalIdeal S) (hop : ∀ t, a.op t = b.op t)
    (hk : P (groupCohomology (F.obj (coef b (IsLocalRing.ResidueField S) ι)) j))
    {M : Type} [AddCommGroup M] [Module S M] (hM : IsFiniteLength S M) :
    P (groupCohomology (F.obj (coef a M ι)) j) := by
  induction hM with
  | of_subsingleton =>
    rename_i A _ _ _
    have : Subsingleton (Fn a A) := ⟨fun x y => Fn.ext fun g => Subsingleton.elim _ _⟩
    have h0 : 𝟙 (coef a A ι) = 0 := by
      ext x
      exact Subsingleton.elim (α := Fn a A) _ _
    have hz : Limits.IsZero ((functor T Γ j).obj (F.obj (coef a A ι))) :=
      Functor.map_isZero _ (F.map_isZero ((Limits.IsZero.iff_id_eq_zero _).2 h0))
    exact hP.zero _ (ModuleCat.subsingleton_of_isZero hz)
  | @of_simple_quotient M _ _ Q _ _ ih =>
    obtain ⟨e⟩ := simple_equiv (S := S) (M ⧸ Q)
    have hE := hF _ (coefficientShortComplex₃_exact a Q.subtype Q.mkQ ι (fun x => by simp) Q.injective_subtype
      (LinearMap.exact_subtype_mkQ Q) Q.mkQ_surjective)
    exact hP.ext _ _ _ _ _
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (mapShortComplex₂_exact hE j)) ih
      (hP.iso _ _ ((functor T Γ j).mapIso (F.mapIso (crossIso a b e (residue_triv hχ) hop ι))).symm.toLinearEquiv hk)

theorem steinberg_devissage (A T Γ 𝒢 : Type) [CommRing A] [IsLocalRing A] [CommRing T] [Algebra A T] [Group Γ] [Group 𝒢]
    (ι : Γ →* 𝒢) (L : Level A 𝒢) (a : L.Act T) (a₀ : (Level.triv A L.K).Act T) (n : ℕ) (X : Geom ι L.K n)
    (Nm : Type) [AddCommGroup Nm] [Module A Nm] (𝔪 : Ideal T) (j : ℕ) (h𝔪 : 𝔪.IsPrime) (hA : IsArtinian A Nm)
    (hN : IsNoetherian A Nm) (hχ : ∀ k, (L.χ k : A) - 1 ∈ IsLocalRing.maximalIdeal A) (hop : ∀ t, a.op t = a₀.op t)
    (hX : X.Conn) :
    (LocalisationVanishes 𝔪 (groupCohomology (X.stein (coef a₀ (IsLocalRing.ResidueField A) ι)) j) →
      LocalisationVanishes 𝔪 (groupCohomology (X.stein (coef a Nm ι)) j)) ∧
    ((∀ i, Finite (groupCohomology (X.stein (coef a₀ (IsLocalRing.ResidueField A) ι)) i)) →
      Finite (groupCohomology (X.stein (coef a Nm ι)) j)) ∧
    ∀ (Y : Type) [MulAction Γ Y], LocalisationVanishes 𝔪 (groupCohomology (funRep Y (coef a₀ (IsLocalRing.ResidueField A) ι)) j) →
      LocalisationVanishes 𝔪 (groupCohomology (funRep Y (coef a Nm ι)) j) := by
  have hM : IsFiniteLength A Nm := isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨hN, hA⟩
  exact ⟨fun h => groupCohomology_devissage_finiteLength (extension_closed_vanishing_localization h𝔪) (steinF X) (steinF_exact X hX) ι a a₀ j hχ hop h hM,
    fun h => groupCohomology_devissage_finiteLength extFin (steinF X) (steinF_exact X hX) ι a a₀ j hχ hop (h j) hM,
    fun Y _ h => groupCohomology_devissage_finiteLength (extension_closed_vanishing_localization h𝔪) (funRepFunctor Y) (funRepFunctor_shortExact Y) ι a a₀ j hχ hop h hM⟩

end SteinbergLengthDevissage
end ArithmeticGroupCohomology
end
end
section
open scoped Classical
noncomputable section
namespace DerivedPatching.IwahoriCharacterSystem
variable {S 𝒢 H : Type} [CommRing S] [Group 𝒢] [Group H]
def doubleCosetOperator (j : H →* 𝒢) (J : Subgroup H) (ψ : H → S) (δ : H) : MonoidAlgebra S 𝒢 :=
  ∑ᶠ x : J ⧸ TameTaylorWilesSystems.cap J J δ, MonoidAlgebra.single (j ((x.out : J) * δ)) (ψ (x.out : J)⁻¹.val)
structure IsDoubleCosetAdmissible (L : ArithmeticGroupCohomology.Level S 𝒢) (j : H →* 𝒢) (J : Subgroup H) (ψ : H → S) (δ : H) : Prop where
  fin : Finite (J ⧸ TameTaylorWilesSystems.cap J J δ)
  one : ψ 1 = 1
  mul : ∀ x ∈ J, ∀ y ∈ J, ψ (x * y) = ψ x * ψ y
  con : ∀ u ∈ J, δ⁻¹ * u * δ ∈ J → ψ (δ⁻¹ * u * δ) = ψ u
  mem : ∀ y ∈ J, j y ∈ L.K
  lvChi : ∀ y (h : y ∈ J), (L.χ ⟨j y, mem y h⟩ : S) = ψ y
variable {L : ArithmeticGroupCohomology.Level S 𝒢} {j : H →* 𝒢} {J : Subgroup H} {ψ : H → S} {δ : H}
theorem single_mul_sub_single_mem_ideal (x : 𝒢) (a : S) (u : L.K) :
    MonoidAlgebra.single (x * u) a - MonoidAlgebra.single x (a * (L.χ u).val) ∈ L.ideal := by
  have := L.ideal.mul_mem_left (MonoidAlgebra.single x a) (Ideal.subset_span ⟨u, rfl⟩)
  simpa [mul_sub, MonoidAlgebra.single_mul_single] using this
def doubleCosetTerm (j : H →* 𝒢) (J : Subgroup H) (ψ : H → S) (δ : H) (x : J) : MonoidAlgebra S 𝒢 :=
  MonoidAlgebra.single (j (x * δ)) (ψ x⁻¹.val)
theorem doubleCosetTerm_sub_mem_ideal (h : IsDoubleCosetAdmissible L j J ψ δ) {x x' : J} (e : (x : J ⧸ TameTaylorWilesSystems.cap J J δ) = x') :
    doubleCosetTerm j J ψ δ x' - doubleCosetTerm j J ψ δ x ∈ L.ideal := by
  obtain ⟨y', hy', hy⟩ := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e)
  have hy2 : δ * y' * δ⁻¹ = (x⁻¹ * x' : J) := hy
  have e1 : (x' : H) * δ = x * δ * y' := by
    have : (x' : H) = x * (δ * y' * δ⁻¹) := by rw [hy2]; simp
    rw [this]; group
  have e2 : δ⁻¹ * ((x⁻¹ * x' : J) : H) * δ = y' := by rw [← hy2]; group
  have hc := h.con _ (x⁻¹ * x').2 (by rw [e2]; exact hy')
  rw [e2] at hc
  have e3 := h.mul _ (x⁻¹ * x').2 _ (x'⁻¹).2
  have e4 : ((x⁻¹ * x' : J) : H) * ((x'⁻¹ : J) : H) = ((x⁻¹ : J) : H) := by simp
  rw [e4] at e3
  have := single_mul_sub_single_mem_ideal (L := L) (j (x * δ)) (ψ (x'⁻¹ : J).val) ⟨j y', h.mem _ hy'⟩
  rw [h.lvChi _ hy', hc, mul_comm, ← e3, ← map_mul, ← e1] at this
  exact this
theorem single_mul_doubleCosetTerm (h : IsDoubleCosetAdmissible L j J ψ δ) (g x : J) :
    MonoidAlgebra.single (j g) 1 * doubleCosetTerm j J ψ δ x = ψ g • doubleCosetTerm j J ψ δ (g * x) := by
  have e : ψ (g * x)⁻¹.val * ψ g = ψ x⁻¹.val := by
    have e1 := h.mul _ (x⁻¹).2 _ (g⁻¹).2
    have e2 := h.mul _ g.2 _ (g⁻¹).2
    rw [show (g.val * (g⁻¹).val) = 1 by simp, h.one] at e2
    have e3 : ((g * x)⁻¹ : J).val = (x⁻¹).val * (g⁻¹).val := by simp
    rw [e3, e1, mul_assoc, mul_comm _ (ψ g), ← e2, mul_one]
  simp only [doubleCosetTerm, MonoidAlgebra.single_mul_single, MonoidAlgebra.smul_single, one_mul, smul_eq_mul,
    ← map_mul, Subgroup.coe_mul, mul_assoc]
  rw [mul_comm (ψ g), e]
theorem doubleCosetOperator_eq_sum₃ [Fintype (J ⧸ TameTaylorWilesSystems.cap J J δ)] :
    doubleCosetOperator j J ψ δ = ∑ q : J ⧸ TameTaylorWilesSystems.cap J J δ, doubleCosetTerm j J ψ δ q.out := finsum_eq_sum_of_fintype _
theorem single_mul_doubleCosetOperator_sub_mem_ideal (h : IsDoubleCosetAdmissible L j J ψ δ) (g : J) :
    MonoidAlgebra.single (j g) 1 * doubleCosetOperator j J ψ δ - ψ g • doubleCosetOperator j J ψ δ ∈ L.ideal := by
  have := h.fin
  let := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J δ)
  have e : ∑ q : J ⧸ TameTaylorWilesSystems.cap J J δ, doubleCosetTerm j J ψ δ (g • q).out = ∑ q : J ⧸ TameTaylorWilesSystems.cap J J δ, doubleCosetTerm j J ψ δ q.out :=
    Equiv.sum_comp (MulAction.toPerm g) fun q : J ⧸ TameTaylorWilesSystems.cap J J δ => doubleCosetTerm j J ψ δ q.out
  have e' : MonoidAlgebra.single (j g) 1 * doubleCosetOperator j J ψ δ - ψ g • doubleCosetOperator j J ψ δ = ∑ q : J ⧸ TameTaylorWilesSystems.cap J J δ,
      (MonoidAlgebra.single (j g) 1 * doubleCosetTerm j J ψ δ q.out - ψ g • doubleCosetTerm j J ψ δ (g • q).out) := by
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, e, ← Finset.mul_sum, doubleCosetOperator_eq_sum₃]
  rw [e']
  refine sum_mem fun q _ => ?_
  rw [single_mul_doubleCosetTerm h, ← smul_sub, Algebra.smul_def]
  refine L.ideal.mul_mem_left _ (doubleCosetTerm_sub_mem_ideal h ?_)
  have : ((g * q.out : J) : J ⧸ TameTaylorWilesSystems.cap J J δ) = g • q := by
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [this, QuotientGroup.out_eq']
theorem single_commute_doubleCosetOperator (h : IsDoubleCosetAdmissible L j J ψ δ) (u : 𝒢) (hu : ∀ y, Commute u (j y)) :
    MonoidAlgebra.single u 1 * doubleCosetOperator j J ψ δ = doubleCosetOperator j J ψ δ * MonoidAlgebra.single u (1 : S) := by
  have := h.fin
  let := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J δ)
  rw [doubleCosetOperator_eq_sum₃, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [doubleCosetTerm, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  rw [(hu _).eq]
theorem doubleCosetOperator_mem_hecke (h : IsDoubleCosetAdmissible L j J ψ δ)
    (hd : ∀ u : L.K, ∃ g : J, ∃ u' : L.K, (u : 𝒢) = j g * u' ∧ ∀ y, Commute (u' : 𝒢) (j y)) :
    doubleCosetOperator j J ψ δ ∈ L.hecke := by
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact L.ideal.mul_mem_left _ hx
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨g, u', e, hc⟩ := hd k
    have hk : (L.χ k : S) = ψ g * L.χ u' := by
      have : k = ⟨j g, h.mem _ g.2⟩ * u' := Subtype.ext e
      rw [this, map_mul, Units.val_mul, h.lvChi _ g.2]
    have hcomm := single_commute_doubleCosetOperator h _ hc
    have hB : MonoidAlgebra.single (u' : 𝒢) (1 : S) - algebraMap S _ (L.χ u' : S) ∈ L.ideal :=
      Ideal.subset_span ⟨u', rfl⟩
    have hA := single_mul_doubleCosetOperator_sub_mem_ideal h g
    generalize doubleCosetOperator j J ψ δ = E at *
    have hAB : MonoidAlgebra.single (k : 𝒢) (1 : S) =
        MonoidAlgebra.single (j g) 1 * MonoidAlgebra.single (u' : 𝒢) 1 := by
      rw [MonoidAlgebra.single_mul_single, e, one_mul]
    have hS : MonoidAlgebra.single (1 : 𝒢) (L.χ k : S) = algebraMap S _ (ψ g) * algebraMap S _ (L.χ u' : S) := by
      rw [← map_mul, ← hk]; rfl
    simp only [hAB, hS]
    generalize MonoidAlgebra.single (j g) (1 : S) = A at *
    generalize MonoidAlgebra.single (u' : 𝒢) (1 : S) = B at *
    have h1 : algebraMap S _ (L.χ u' : S) * (A * E) = A * E * algebraMap S _ (L.χ u' : S) :=
      Algebra.commutes _ _
    have h2 : algebraMap S (MonoidAlgebra S 𝒢) (L.χ u' : S) * (algebraMap S _ (ψ g) * E) =
        algebraMap S _ (ψ g) * algebraMap S _ (L.χ u' : S) * E := by
      rw [← mul_assoc, ← map_mul, ← map_mul, mul_comm]
    have key : (A * B - algebraMap S _ (ψ g) * algebraMap S _ (L.χ u' : S)) * E =
        (A * E) * (B - algebraMap S _ (L.χ u' : S)) + algebraMap S _ (L.χ u' : S) * (A * E - ψ g • E) := by
      rw [Algebra.smul_def, mul_sub _ (A * E), h1, h2, sub_mul, mul_sub, mul_assoc A B E, hcomm]
      noncomm_ring
    rw [key]
    exact add_mem (L.ideal.mul_mem_left _ hB) (L.ideal.mul_mem_left _ hA)
theorem doubleCosetOperator_mul_comm {H' : Type} [Group H'] {j' : H' →* 𝒢} {J' : Subgroup H'} {ψ' : H' → S} {δ' : H'}
    (h : IsDoubleCosetAdmissible L j J ψ δ) (h' : IsDoubleCosetAdmissible L j' J' ψ' δ') (hc : ∀ y y', Commute (j y) (j' y')) :
    doubleCosetOperator j J ψ δ * doubleCosetOperator j' J' ψ' δ' = doubleCosetOperator j' J' ψ' δ' * doubleCosetOperator j J ψ δ := by
  have := h'.fin
  let := Fintype.ofFinite (J' ⧸ TameTaylorWilesSystems.cap J' J' δ')
  rw [doubleCosetOperator_eq_sum₃ (j := j'), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : ∀ (u : 𝒢) (a : S), MonoidAlgebra.single u a = a • MonoidAlgebra.single u (1 : S) := by
    intro u a; simp [MonoidAlgebra.smul_single]
  rw [doubleCosetTerm, e, mul_smul_comm, smul_mul_assoc, single_commute_doubleCosetOperator h _ fun y => (hc y _).symm]
theorem actOf (L : ArithmeticGroupCohomology.Level S 𝒢) {I : Type} (h : I → MonoidAlgebra S 𝒢) (hm : ∀ i, h i ∈ L.hecke)
    (hcm : ∀ i i', h i * h i' = h i' * h i) : ∃ a : L.Act (MvPolynomial I S), ∀ i, a.op (MvPolynomial.X i) = h i := by
  letI := Algebra.adjoinCommRingOfComm S (s := Set.range h) (by
    rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ -; exact hcm i i')
  let φ : MvPolynomial I S →ₐ[S] Algebra.adjoin S (Set.range h) :=
    MvPolynomial.aeval fun i => ⟨h i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨⟨fun t => (φ t).1, fun t => ?_, fun s t => ?_, fun s t => ?_, fun s => ?_⟩, fun i => ?_⟩
  · exact (Algebra.adjoin_le (S := L.hecke) (by rintro _ ⟨i, rfl⟩; exact hm i)) (φ t).2
  · simp
  · simp
  · rw [φ.commutes]; simp
  · simp [φ]
end DerivedPatching.IwahoriCharacterSystem
end
end
