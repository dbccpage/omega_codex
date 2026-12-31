import Gln.ArtinConjecture.AllFields.GammaSpaces.Straightening.RotatingSpherePushouts
import Gln.ArtinConjecture.AllFields.GammaSpaces.Straightening.ComplexSuspension
import Gln.ArtinConjecture.AllFields.GammaSpaces.Straightening.TwistedChains
import Gln.ArtinConjecture.AllFields.GammaSpaces.Equivariant.RepresentationSphereDefs
import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.ShiftsAndRoofs
open CategoryTheory Limits HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.SphereStraightening

variable {𝒞 : Type*} [Category* 𝒞] {G R : Type} [Group G] [Fintype G] [CommRing R] {g : G}

lemma Geo.up (hg : ∀ a : G, ∃ n : ℕ, g ^ n = a) {q : 𝒞 ⥤ SingleObj G} {Y : 𝒞 ⥤ ChainComplex (ModuleCat.{0} R) ℕ} (S : Geo Y)
    (h : Ind g q S.ε S.t) (z : IsAcyclicDiagram S.C) (z' : IsAcyclicDiagram S.C') : ∃ M, Up Y M ∧ Up M S.E := by
  obtain ⟨ι, h, nat⟩ := h
  let N : Y ⟶ S.V := ⟨fun c => ∑ a, ι c a, fun c c' f => by
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, nat]
    exact (Equiv.sum_comp (.mulLeft (el q f)) _).symm⟩
  refine up_up (N ≫ S.c) ((S.l - S.r) ≫ S.c') S.u z z' fun c n => ?_
  exact (S.map ((evaluation _ _).obj c ⋙ eval _ _ n)).exact hg ((h c).map (eval _ _ n)) ((HomologicalComplex.eval _ _ n).map_sum (ι c) .univ)

lemma Geo.up_map {𝒟 : Type*} [Category* 𝒟] [HasPushouts 𝒟] [HasPullbacks 𝒟] (hg : ∀ a : G, ∃ n : ℕ, g ^ n = a) {q : 𝒞 ⥤ SingleObj G}
    {Y : 𝒞 ⥤ 𝒟} (S : Geo Y) (h : Ind g q S.ε S.t) (F : 𝒟 ⥤ ChainComplex (ModuleCat.{0} R) ℕ) [PreservesColimitsOfSize.{0, 0} F]
    [F.PreservesMonomorphisms] (z : IsAcyclicDiagram (S.C ⋙ F)) (z' : IsAcyclicDiagram (S.C' ⋙ F)) : ∃ M, Up (Y ⋙ F) M ∧ Up M (S.E ⋙ F) :=
  (S.map ((Functor.whiskeringRight _ _ _).obj F)).up hg (h.map F) z z'

lemma Cop.trace {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟] {Γ : Type} [Group Γ] [Fintype Γ] {Y V : 𝒟} {ε : V ⟶ Y} {t ι} (h : Cop g ε t ι)
    (φ : Γ →* G) (hφ : Function.Injective φ) (v : Γ → (V ⟶ V)) (y : Γ → (Y ⟶ Y)) (hy : ∀ γ, y γ⁻¹ ≫ y γ = 𝟙 _)
    (nat : ∀ γ a, ι a ≫ v γ = y γ ≫ ι (φ γ * a)) : ∃ θ, ∑ γ, v γ⁻¹ ≫ θ ≫ v γ = 𝟙 _ := by
  classical
  obtain ⟨T, hT, -⟩ := φ.range.exists_isComplement_right 1
  obtain ⟨θ, hθ⟩ := h.desc fun a => if a ∈ T then ι a else 0
  refine ⟨θ, h.ext fun a => ?_⟩
  obtain ⟨⟨_, γ, rfl⟩, m, u⟩ := Subgroup.isComplement_iff_existsUnique_inv_mul_mem.1 hT a
  have k (δ) : (φ δ)⁻¹ * a ∈ T ↔ δ = γ := ⟨fun e => hφ (congrArg Subtype.val (u ⟨_, δ, rfl⟩ e)), fun e => e ▸ m⟩
  simp [Preadditive.comp_sum, reassoc_of% nat, reassoc_of% hθ, k, ite_comp, comp_ite, nat, reassoc_of% hy]

lemma Geo.finPd {k Γ : Type} [Field k] [Group Γ] {q : SingleObj Γ ⥤ SingleObj G} {Y : SingleObj Γ ⥤ ChainComplex (ModuleCat.{0} k) ℕ}
    (S : Geo Y) (h : Ind g q S.ε S.t) (hq : q.Faithful) (z : IsAcyclicDiagram S.C) (z' : IsAcyclicDiagram S.C') {d : ℕ}
    (b : ∀ n, d < n → IsZero ((homologyFunctor _ _ n).obj (Y.obj (.star _)))) : ConeFiniteProjDim (S.v₁ ≫ S.v) := by
  classical
  obtain ⟨ι, h, nat⟩ := h
  let φ : Γ →* G := .mk' (el q (c := .star _) (c' := .star _)) fun a b => groupElement_comp q (a := .star _) (b := .star _) (c := .star _) b a
  have hφ : Function.Injective φ := fun a b e => hq.map_injective (X := .star Γ) (Y := .star Γ) (a₁ := a) (a₂ := b) e
  have := Fintype.ofInjective _ hφ
  obtain ⟨θ, hθ⟩ := (h (.star _)).trace _ hφ (S.V.map (X := .star _) (Y := .star _)) (Y.map (X := .star _) (Y := .star _))
    (fun γ => (Y.map_comp _ _).symm.trans ((congrArg Y.map (mul_inv_cancel γ)).trans (Y.map_id _))) nat
  have c : ConeFiniteProjDim S.c := by
    refine z.coneFiniteProjDim_of_projDimLE (FiniteProjectiveDimension₂.projectiveDimensionLE_of_trace θ hθ (d := d) fun n hn => (exactAt_iff_isZero_homology _ _).2 ?_) _
    obtain ⟨π, -, e⟩ := (h (.star _)).proj
    change IsZero ((homologyFunctor _ _ n).obj _)
    rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← e, Functor.map_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [Functor.map_comp, (b n hn).eq_zero_of_tgt ((homologyFunctor _ _ n).map (π a)), zero_comp]
  exact ((finPd_pushout S.s₁).1 c).comp_iff_right.2 ((finPd_pushout S.s₃).1 (((finPd_pushout S.s₂).1 c).comp_iff_right.1 (z.finPd z' _)))

lemma Geo.finPd_map {𝒟 : Type*} [Category* 𝒟] [HasPushouts 𝒟] [HasPullbacks 𝒟] {k Γ : Type} [Field k] [Group Γ] {q : 𝒞 ⥤ SingleObj G}
    {Y : 𝒞 ⥤ 𝒟} (S : Geo Y) (h : Ind g q S.ε S.t) (F : 𝒟 ⥤ ChainComplex (ModuleCat.{0} k) ℕ) [PreservesColimitsOfSize.{0, 0} F]
    [F.PreservesMonomorphisms] (z : IsAcyclicDiagram (S.C ⋙ F)) (z' : IsAcyclicDiagram (S.C' ⋙ F)) (X : SingleObj Γ ⥤ 𝒞) (hq : (X ⋙ q).Faithful) {d : ℕ}
    (b : ∀ n, d < n → IsZero ((F ⋙ homologyFunctor _ _ n).obj (Y.obj (X.obj (.star _))))) :
    ConeFiniteProjDim ((each _ F).map (X.whiskerLeft (S.v₁ ≫ S.v))) := by
  rw [Functor.whiskerLeft_comp, Functor.map_comp]
  exact ((S.map ((Functor.whiskeringLeft _ _ _).obj X)).map (each _ F)).finPd ((h.comap X).map F) hq (fun _ => z _) (fun _ => z' _) b

attribute [local irreducible] ch tch

theorem nonempty_rho (G : Type) [Group G] [Finite G] [IsCyclic G] : Nonempty (Rho G 2) := by
  have := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := G)
  obtain ⟨S, h, z, z'⟩ := exists_geo g (CategoryTheory.Prod.snd GSp _) (CategoryTheory.Prod.fst _ _) _ exists_cone
  have k (R : Type) [CommRing R] := S.up_map hg h (ch R) (z R) (z' R)
  refine ⟨S.E, S.v₁ ≫ S.v, fun R _ => ?_, fun q X χ hχ => ?_, fun p J _ X Y f => ?_,
    fun p _ Γ _ X hq ⟨d, b⟩ => S.finPd_map h (ch (ZMod p)) (z _) (z' _) X hq b⟩
  · obtain ⟨M, a, b⟩ := k R
    exact a.shifted.trans b.shifted
  · let w := Functor.prod' X (CategoryTheory.Prod.fst _ _ ⋙ q)
    obtain ⟨M, a, b⟩ := ((S.map ((Functor.whiskeringLeft _ _ _).obj w)).map Functor.curry).up_map hg (Ind.curry (q := q) (h.comap w)) (tch χ)
      (isZero_homology_twistedChainDiagram hχ (X := w ⋙ S.C) fun _ => z _ _) (isZero_homology_twistedChainDiagram hχ (X := w ⋙ S.C') fun _ => z' _ _)
    exact a.shifted.trans b.shifted
  · obtain ⟨M, a, b⟩ := k (ZMod p)
    exact (b.finPd f).trans (a.finPd f)

end ArtinAllFields.GammaSpaceModel.SphereStraightening
