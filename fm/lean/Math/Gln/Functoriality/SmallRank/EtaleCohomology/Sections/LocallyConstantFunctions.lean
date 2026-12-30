import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
lemma exists_preimage_of_mem_smallEtaleTopology {U : X.Etale} {S : Sieve U} (hS : S ∈ X.smallEtaleTopology U) (y : U.left) :
    ∃ (V : X.Etale) (g : V ⟶ U), S g ∧ ∃ v, g.left v = y := by
  obtain ⟨ι, T, g, rfl⟩ := S.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hS
  have : y ∈ ⋃ i, Set.range (g i).left := by rw [hS]; trivial
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 this
  exact ⟨_, g i, Sieve.ofArrows_mk _ _ i, hi⟩
lemma locallyConstant_ext_of_cover {U : X.Etale} {S : Sieve U} (hS : S ∈ X.smallEtaleTopology U) {M : Type} (t t' : LocallyConstant U.left M)
    (h : ∀ (V : X.Etale) (g : V ⟶ U), S g → ∀ v, t (g.left v) = t' (g.left v)) : t = t' := by
  ext y; obtain ⟨V, g, hg, v, rfl⟩ := exists_preimage_of_mem_smallEtaleTopology hS y; exact h V g hg v
set_option backward.isDefEq.respectTransparency false in
lemma lc_glue3b {U : X.Etale} {S : Sieve U} (hS : S ∈ X.smallEtaleTopology U) {M : Type}
    (y : ∀ {V : X.Etale} (g : V ⟶ U), S g → LocallyConstant V.left M)
    (hy : ∀ {V V' W : X.Etale} (g : V ⟶ U) (g' : V' ⟶ U) (hg : S g) (hg' : S g') (f₁ : W ⟶ V) (f₂ : W ⟶ V'),
      f₁ ≫ g = f₂ ≫ g' → ∀ w, y g hg (f₁.left w) = y g' hg' (f₂.left w)) :
    ∃ t : LocallyConstant U.left M, ∀ (V : X.Etale) (g : V ⟶ U) (hg : S g) v, t (g.left v) = y g hg v := by
  have wd : ∀ {V V' : X.Etale} (g : V ⟶ U) (g' : V' ⟶ U) (hg : S g) (hg' : S g') (v : V.left) (v' : V'.left),
      g.left v = g'.left v' → y g hg v = y g' hg' v' := by
    intro V V' g g' hg hg' v v' e
    obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback v v' e
    let Wp : X.Etale := Scheme.Etale.mk (pullback.fst g.left g'.left ≫ eh V)
    let f₁ : Wp ⟶ V := etaleHomMk (pullback.fst g.left g'.left) rfl
    let f₂ : Wp ⟶ V' := etaleHomMk (pullback.snd g.left g'.left) (by
      show _ = pullback.fst g.left g'.left ≫ eh V
      rw [← e_w g', ← e_w g, ← Category.assoc, ← Category.assoc, pullback.condition])
    have h := hy g g' hg hg' f₁ f₂ (e_ext pullback.condition) z
    rw [← hz1, ← hz2]
    exact h
  choose V g hg v hv using fun y => exists_preimage_of_mem_smallEtaleTopology hS y
  let t : U.left → M := fun u => y (g u) (hg u) (v u)
  have tg : ∀ {V' : X.Etale} (g' : V' ⟶ U) (hg' : S g') (w : V'.left), t (g'.left w) = y g' hg' w :=
    fun g' hg' w => wd _ _ _ _ _ _ (hv _)
  have tlc : IsLocallyConstant t := by
    intro s
    rw [isOpen_iff_forall_mem_open]
    intro u hu
    refine ⟨(g u).left '' ((y (g u) (hg u)) ⁻¹' s), ?_,
      (g u).left.isOpenMap _ ((y (g u) (hg u)).isLocallyConstant s), ⟨v u, hu, hv u⟩⟩
    rintro _ ⟨w, hw, rfl⟩
    show t _ ∈ s
    rw [tg]
    exact hw
  exact ⟨⟨t, tlc⟩, fun V' g' hg' w => tg g' hg' w⟩
variable (X) in
def lcPre (M : ModuleCat.{0} Λ) : X.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ where
  obj U := ModuleCat.of Λ (LocallyConstant U.unop.left M)
  map f := ModuleCat.ofHom (LocallyConstant.comapₗ Λ f.unop.left.base.hom)
  map_id _ := rfl
  map_comp _ _ := rfl
def presheafSectionToLocallyConstant {M : ModuleCat.{0} Λ} {V : X.Etale} (s : (lcPre X M).obj (op V)) : LocallyConstant V.left M := s
lemma lcPre_map_apply3b (M : ModuleCat.{0} Λ) {V W : X.Etale} (f : W ⟶ V) (s : LocallyConstant V.left M)
    (w : W.left) : presheafSectionToLocallyConstant (((lcPre X M).map f.op).hom s) w = s (f.left w) := rfl
set_option backward.isDefEq.respectTransparency false in
theorem lcPre_isSheaf (M : ModuleCat.{0} Λ) : Presheaf.IsSheaf X.smallEtaleTopology (lcPre X M) := by
  intro E U S hS x hx
  have key : ∀ e : E, ∃ t : LocallyConstant U.left M, ∀ (V : X.Etale) (g : V ⟶ U) (hg : S g) v,
      t (g.left v) = presheafSectionToLocallyConstant ((x g hg).hom e) v := fun e =>
    lc_glue3b hS (fun g hg => presheafSectionToLocallyConstant ((x g hg).hom e)) (fun g g' hg hg' f₁ f₂ h w => by
      have := congrArg (fun φ : E ⟶ (lcPre X M).obj _ => presheafSectionToLocallyConstant (φ.hom e) w) (hx f₁ f₂ hg hg' h)
      exact this)
  choose t ht using key
  let T : E ⟶ (lcPre X M).obj (op U) := ModuleCat.ofHom
    { toFun := t
      map_add' := fun a b => locallyConstant_ext_of_cover hS _ _ (fun V g hg v => by
        show t (a + b) (g.left v) = t a (g.left v) + t b (g.left v)
        rw [ht _ _ _ hg, ht _ _ _ hg, ht _ _ _ hg, map_add]; rfl)
      map_smul' := fun r a => locallyConstant_ext_of_cover hS _ _ (fun V g hg v => by
        show t (r • a) (g.left v) = r • t a (g.left v)
        rw [ht _ _ _ hg, ht _ _ _ hg, map_smul]; rfl) }
  refine ⟨T, fun V g hg => ?_, fun T' hT' => ?_⟩
  · show T ≫ (lcPre X M).map g.op = x g hg
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro e; apply LocallyConstant.ext; intro v
    exact ht e V g hg v
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro e
    apply locallyConstant_ext_of_cover hS (presheafSectionToLocallyConstant (T'.hom e)) (t e)
    intro V g hg v
    have := congrArg (fun φ : E ⟶ (lcPre X M).obj _ => presheafSectionToLocallyConstant (φ.hom e) v) (hT' g hg)
    rw [ht]
    exact this
variable (X) in
def lcSheaf (M : ModuleCat.{0} Λ) : Sh Λ X := ⟨lcPre X M, lcPre_isSheaf M⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
set_option backward.isDefEq.respectTransparency false in
lemma lift3b {I Q : Sh Λ X} (π : I ⟶ Q) [Epi π] (s : Q.obj.obj (op (top X))) (x : X) :
    ∃ V : X.Etale, IsAffine V.left ∧ x ∈ Set.range (eh V) ∧
      ∃ t : I.obj.obj (op V), π.hom.app (op V) t = Q.obj.map ((topTerm X).from V).op s := by
  have hπ : Sheaf.IsLocallySurjective π := (Sheaf.isLocallySurjective_iff_epi' (φ := π)).2 inferInstance
  obtain ⟨V₀, g, ⟨t, ht⟩, v, hv⟩ := exists_preimage_of_mem_smallEtaleTopology (Presheaf.imageSieve_mem X.smallEtaleTopology π.hom s) x
  obtain ⟨_, ⟨O₀, hO, rfl⟩, hvO, -⟩ := V₀.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ v) isOpen_univ
  let O : V₀.left.Opens := O₀
  have : IsAffine O.toScheme := hO
  let V : X.Etale := Scheme.Etale.mk (O.ι ≫ eh V₀)
  let m : V ⟶ V₀ := etaleHomMk O.ι rfl
  refine ⟨V, this, ?_, I.obj.map m.op t, ?_⟩
  · have : v ∈ Set.range O.ι := by rw [Scheme.Opens.range_ι]; exact hvO
    obtain ⟨w, hw⟩ := this
    refine ⟨w, ?_⟩
    show (O.ι ≫ eh V₀) w = x
    rw [Scheme.Hom.comp_apply, hw, ← hv, ← e_w g]
    rfl
  · have n := congrArg (fun φ => φ t) (π.hom.naturality m.op)
    refine n.trans ?_
    show (Q.obj.map m.op) (π.hom.app _ t) = _
    rw [ht]
    show (Q.obj.map g.op ≫ Q.obj.map m.op) s = _
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, (topTerm X).hom_ext (m ≫ g) ((topTerm X).from V)]
end EtaleCohomologyTheory
end
end
