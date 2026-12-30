import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Uniqueness
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.ForgetfulMapEtale
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.TorsionPoints
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG.Hk
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeMaps
open AbS Md
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {T C E : Type} [CommRing T] [CommRing C]
  [CommRing E] {K : Type} [Field K] [CharZero K] {s₀ : 𝓞 k →+* K} {i : Lev D} {M : ℕ} {hM : 0 < M}

theorem lift_red {l : Lev D} (S : Sh l s₀) {Z : SmallScheme₄} [IsReduced Z] (f : Z ⟶ S.M)
    (h : Set.range f.base ⊆ Set.range S.c.base) : ∃ g : Z ⟶ S.X, g ≫ S.c = f := by
  have := S.cl
  have : Surjective (pullback.snd S.c f) := ⟨fun z => by
    have hz : z ∈ Set.range (pullback.snd S.c f).base := by
      rw [Scheme.Pullback.range_snd]
      exact h ⟨z, rfl⟩
    exact hz⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd S.c f)
  exact ⟨inv (pullback.snd S.c f) ≫ pullback.fst S.c f, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem torsion_nsmul_add_Q_castAdd_eq_zero {v : NaiveModuliObject₃ i T} {q : Fin (2 * D.g) → v.X.Pt (𝟙 _)} (hq : ∀ j, (i.m * M) • q j = 0)
    (r : Fin i.r) : i.m • (add M hM v q hq).Q (Fin.castAdd (2 * D.g) r) = 0 := by
  have e : (add M hM v q hq).Q (Fin.castAdd (2 * D.g) r) = v.Q r := Fin.append_left _ _ _
  rw [e]
  exact v.Q_tors r

theorem forget_add_iso {v : NaiveModuliObject₃ i T} {q : Fin (2 * D.g) → v.X.Pt (𝟙 _)} (hq : ∀ j, (i.m * M) • q j = 0) (h) :
    (forget (add M hM v q hq) h).Iso v :=
  IsNaiveBaseChangeMorphism.iso_iff.2 ⟨𝟙 v.X.A, (IsNaiveBaseChangeMorphism.refl v).b, (IsNaiveBaseChangeMorphism.refl v).ι, fun s =>
    (congrArg (· ≫ 𝟙 v.X.A) (add_Q_castAdd v q hq s)).trans ((IsNaiveBaseChangeMorphism.refl v).Q s)⟩

theorem pt_forget_baseChange (S' : Sh i s₀) {s : K →+* T} {φ : T →+* C} {v : NaiveModuliObject₃ i T} {vC : NaiveModuliObject₃ i C}
    {gC : vC.X.A ⟶ v.X.A} (bC : v.IsNaiveObjectBaseChange₃ φ vC gC) (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0) {ψ : C →+* E} {u₁ : NaiveModuliObject₃ (i.full M hM) E}
    {g₁ : u₁.X.A ⟶ (add M hM vC q hq).X.A} (b₁ : (add M hM vC q hq).IsNaiveObjectBaseChange₃ ψ u₁ g₁) (h) :
    S'.pt (ψ.comp (φ.comp s)) (forget u₁ h) = spm ψ ≫ spm φ ≫ S'.pt s v := by
  have b' := baseChange_forget₄ (torsion_nsmul_add_Q_castAdd_eq_zero hq) h b₁
  exact (S'.pt_bc (φ.comp s) ψ (forget (add M hM vC q hq) (torsion_nsmul_add_Q_castAdd_eq_zero hq)) _ g₁ b').trans
    (congrArg (spm ψ ≫ ·) (((S'.pt_iff _ _ _).2 (forget_add_iso hq _)).trans (S'.pt_bc s φ v vC gC bC)))

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

theorem pt_W (ob : ObjectBaseChangeCompatibility) (lc : LevelStructureCalculus) (rc : RelCalc) {S : Sh (i.full M hM) s₀} {S' : Sh i s₀}
    (hs₀ : Function.Injective s₀) {a : S.X ⟶ S'.X} (ha : IsHeckeMap₃ S S' 1 a) {s : K →+* T} {φ : T →+* C}
    {v : NaiveModuliObject₃ i T} {vC : NaiveModuliObject₃ i C} {gC : vC.X.A ⟶ v.X.A} (bC : v.IsNaiveObjectBaseChange₃ φ vC gC)
    (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _)) (hq : ∀ j, (i.m * M) • q j = 0) (x : Sp Ω ⟶ S.X) (ψ : C →+* Ω)
    (hx : x ≫ S.c = spm ψ ≫ S.pt (φ.comp s) (add M hM vC q hq)) :
    x ≫ a ≫ S'.c = spm ψ ≫ spm φ ≫ S'.pt s v := by
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D C Ω ψ).1 _ (add M hM vC q hq)
  have p₁ := S.pt_bc (φ.comp s) ψ _ u₁ g₁ b₁
  have hxf : x ≫ S.f = spm (ψ.comp (φ.comp s)) := by
    show x ≫ S.c ≫ S.π = _
    rw [← Category.assoc, hx, ← p₁, S.pt_over]
  obtain ⟨u', p, hu', hp⟩ := pts S hs₀ lc _ x hxf
  have e₁ : S.pt _ u' = S.pt _ u₁ := hu'.trans (hx.trans p₁.symm)
  have iso : u'.Iso u₁ := (S.pt_iff _ u' u₁).1 e₁
  have iso₂ : u₁.Iso u' := (S.pt_iff _ u₁ u').1 e₁.symm
  have h' := torsion_of_levelImage hp
  have h₁ : ∀ r, i.m • u₁.Q (Fin.castAdd _ r) = 0 := fun r => tors_iso iso₂ _ (h' r)
  have e := ha.2 Ω _ p p u' (forget u' h') x ((rc k D Ω _).1 p) hp (levelImage_forget₂ h' hp) hu'.symm
  rw [e, (S'.pt_iff _ _ _).2 (iso_forget h' h₁ iso)]
  exact pt_forget_baseChange S' bC q hq b₁ h₁

theorem pt_S (ob : ObjectBaseChangeCompatibility) (lc : LevelStructureCalculus) (rc : RelCalc) {S : Sh (i.full M hM) s₀} {S' : Sh i s₀}
    (hs₀ : Function.Injective s₀) {a : S.X ⟶ S'.X} (ha : IsHeckeMap₃ S S' 1 a) {s : K →+* T} {φ : T →+* C}
    {v : NaiveModuliObject₃ i T} {vC : NaiveModuliObject₃ i C} {gC : vC.X.A ⟶ v.X.A} (bC : v.IsNaiveObjectBaseChange₃ φ vC gC)
    (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _)) (hq : ∀ j, (i.m * M) • q j = 0) {w : Sp T ⟶ S'.X}
    (hv : S'.pt s v = w ≫ S'.c) (e : T →+* Ω)
    (ex : ∀ y : Fin (2 * D.g) → v.X.Pt (spm e), (∀ j, (i.m * M) • y j = 0) →
      ∃ ζ : C →+* Ω, ζ.comp φ = e ∧ ∀ j, spm ζ ≫ (q j).1 ≫ gC = (y j).1)
    (x : Sp Ω ⟶ S.X) (hx : x ≫ S.f = spm (e.comp s)) (hw : x ≫ a = spm e ≫ w) :
    ∃ ζ : C →+* Ω, ζ.comp φ = e ∧ x ≫ S.c = spm ζ ≫ S.pt (φ.comp s) (add M hM vC q hq) := by
  obtain ⟨u, p, hu, hp⟩ := pts S hs₀ lc _ x hx
  have h := torsion_of_levelImage hp
  have E1 := ha.2 Ω _ p p u (forget u h) x ((rc k D Ω _).1 p) hp (levelImage_forget₂ h hp) hu.symm
  obtain ⟨vΩ, gΩ, bΩ⟩ := (ob k D T Ω e).1 i v
  have E2 := S'.pt_bc s e v vΩ gΩ bΩ
  have iso : (forget u h).Iso vΩ := (S'.pt_iff _ _ _).1 (by
    rw [← E1, E2, hv, ← Category.assoc, hw, Category.assoc])
  obtain ⟨θ, nθ⟩ := IsNaiveBaseChangeMorphism.iso_iff.1 iso
  have hκ := (nb_of_baseChange₂ bΩ).comp nθ (RingHom.id_comp _)
  obtain ⟨ζ, h1, b, hb⟩ := exists_lift_torsionScheme (nb_of_baseChange₂ bC) q hq ex u h hκ
  refine ⟨ζ, h1, ?_⟩
  have := pt_comp_of_nb ob S (s := φ.comp s) hb
  rw [← this, ← hu]
  congr 1
  rw [← h1]
  rfl

theorem pt_mono (ob : ObjectBaseChangeCompatibility) (S : Sh (i.full M hM) s₀) {s : K →+* T} {φ : T →+* C} {v : NaiveModuliObject₃ i T}
    {vC : NaiveModuliObject₃ i C} {gC : vC.X.A ⟶ v.X.A} (bC : v.IsNaiveObjectBaseChange₃ φ vC gC) (q : Fin (2 * D.g) → vC.X.Pt (𝟙 _))
    (hq : ∀ j, (i.m * M) • q j = 0)
    (hun : ∀ (W : SmallScheme₄) (z z' : W ⟶ Sp C), z ≫ spm φ = z' ≫ spm φ →
      (∀ j, z ≫ (q j).1 ≫ gC = z' ≫ (q j).1 ≫ gC) → z = z')
    {W : SmallScheme₄} (z₁ z₂ : W ⟶ Sp C) (h₁ : z₁ ≫ spm φ = z₂ ≫ spm φ)
    (h₂ : z₁ ≫ S.pt (φ.comp s) (add M hM vC q hq) = z₂ ≫ S.pt (φ.comp s) (add M hM vC q hq)) : z₁ = z₂ := by
  refine GenericFibreUniqueness.ext_aff fun B _ r => ?_
  obtain ⟨ζ₁, hζ₁⟩ := exists_specMap_eq (r ≫ z₁)
  obtain ⟨ζ₂, hζ₂⟩ := exists_specMap_eq (r ≫ z₂)
  have e₁ : ζ₁.comp φ = ζ₂.comp φ := eq_of_specMap_eq₄ (by
    rw [specMap_ringHom_comp₂, specMap_ringHom_comp₂, hζ₁, hζ₂, Category.assoc, Category.assoc, h₁])
  have es : ζ₂.comp (φ.comp s) = ζ₁.comp (φ.comp s) := by
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, e₁]
  have hn : IsUnit (i.n : B) := by
    have hK : IsUnit (i.n : K) := (Nat.cast_ne_zero.2 (by have := i.hn; omega)).isUnit
    simpa using hK.map (ζ₁.comp (φ.comp s))
  have := inj_pt ob S (nb_of_baseChange₂ bC) q hq (φ.comp s) hn ζ₁ ζ₂ e₁ es (by
    rw [hζ₁, hζ₂, Category.assoc, Category.assoc, h₂])
  rw [← hζ₁, ← hζ₂]
  exact hun _ _ _ (by rw [hζ₁, hζ₂, Category.assoc, Category.assoc, h₁]) this
end SG.Hk

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS AbelianSchemeBaseChangeExists HomBaseChange Glue SmallScheme₄ Sp spm)
namespace Hk
open _root_.UnitaryShimuraModels.HeckeMaps
export _root_.UnitaryShimuraModels.HeckeMaps (noeth exists_affine_representing_tuples)
open AbS Md
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {T : Type} [CommRing T]
  {K : Type} [Field K] [CharZero K] {s₀ : 𝓞 k →+* K} {i : Lev D} {M : ℕ} {hM : 0 < M}

theorem heckeMap_pullback_finite_etale (ob : ObjectBaseChangeCompatibility) (gl : Glue) (lc : LevelStructureCalculus) (rc : RelCalc) {S : Sh (i.full M hM) s₀}
    {S' : Sh i s₀} (hs₀ : Function.Injective s₀) {a : S.X ⟶ S'.X} (ha : IsHeckeMap₃ S S' 1 a)
    (w : Sp T ⟶ S'.X) (hw : IsOpenImmersion w) :
    IsFinite (pullback.snd a w) ∧ Etale (pullback.snd a w) := by
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let σ := algebraMap K Ω
  obtain ⟨h1, h1'⟩ := shimuraIntegralModel_finiteType_separated S
  obtain ⟨h2, h3⟩ := shimuraIntegralModel_finiteType_separated S'
  have := S.red
  have := S'.red
  have := S.cl
  have := S'.cl
  have := mono_c S
  have := mono_c S'
  have : IsLocallyNoetherian S'.X := noeth S'.f
  obtain ⟨s, hs⟩ := Hf.exists_ringHom_spm_eq (w ≫ S'.f)
  obtain ⟨v, hv⟩ := S'.pt_surj s (w ≫ S'.c) (by rw [Category.assoc]; exact hs.symm)
  have hN : 0 < i.m * M := Nat.mul_pos i.hm hM
  have hNu : IsUnit ((i.m * M : ℕ) : T) := by
    have hK : IsUnit ((i.m * M : ℕ) : K) := (Nat.cast_ne_zero.2 hN.ne').isUnit
    simpa using hK.map s
  obtain ⟨C, _, φ, qt, hfin, het, htq, hex, hun⟩ := exists_affine_representing_tuples v.X hN hNu (2 * D.g)
  obtain ⟨vC, gC, bC⟩ := (ob k D T C φ).1 i v
  have nC := nb_of_baseChange₂ bC
  choose q hq0 using fun j => Obj.exists_pu_eq nC.b.bc (𝟙 _) (spm φ) (Category.id_comp _) (qt j)
  have hq : ∀ j, (i.m * M) • q j = 0 := fun j => Obj.pushforwardPoint_injective nC.b.bc _ _ (Category.id_comp _) (by
    rw [map_nsmul, hq0, htq, map_zero])
  have hqv : ∀ j, (q j).1 ≫ gC = (qt j).1 := fun j => congrArg Subtype.val (hq0 j)
  have EX : ∀ {E : Type} [CommRing E] (e : T →+* E) (y : Fin (2 * D.g) → v.X.Pt (spm e)),
      (∀ j, (i.m * M) • y j = 0) →
      ∃ ζ : C →+* E, ζ.comp φ = e ∧ ∀ j, spm ζ ≫ (q j).1 ≫ gC = (y j).1 := fun {E} _ e y hy => by
    obtain ⟨z, hz1, hz2⟩ := hex (Sp E) (spm e) y hy
    obtain ⟨ζ, rfl⟩ := exists_specMap_eq z
    refine ⟨ζ, eq_of_specMap_eq₄ (by rw [specMap_ringHom_comp₂, hz1]), fun j => ?_⟩
    rw [hqv, hz2]
  have UN : ∀ (W : SmallScheme₄) (z z' : W ⟶ Sp C), z ≫ spm φ = z' ≫ spm φ →
      (∀ j, z ≫ (q j).1 ≫ gC = z' ≫ (q j).1 ≫ gC) → z = z' := fun W z z' h h' =>
    hun W z z' h fun j => by simpa only [hqv] using h' j
  let uC := add M hM vC q hq
  let cC := S.pt (φ.comp s) uC
  have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
  have : IsLocallyNoetherian (Sp T) := isLocallyNoetherian_of_isOpenImmersion w
  have : IsReduced (Sp C) := isReduced_of_etale (spm φ)
  obtain ⟨U, hU⟩ := S.opn
  have hU' : ∀ x : S.M, x ∈ U ↔ x ∈ Set.range S.c.base := fun x =>
    hU x (Ideal.eq_bot_of_prime _)
  let Z : (Sp C).Opens := cC ⁻¹ᵁ U
  have hZc : IsClosed (Set.range Z.ι.base) := by
    have e : Set.range Z.ι.base = cC.base ⁻¹' Set.range S.c.base := by
      rw [Scheme.Opens.range_ι]
      ext x
      exact hU' _
    rw [e]
    exact S.c.isClosedEmbedding.isClosed_range.preimage cC.continuous
  have : IsClosedImmersion Z.ι := IsClosedImmersion.of_isPreimmersion _ hZc
  have : IsReduced (Z : SmallScheme₄) := isReduced_of_isOpenImmersion Z.ι
  let p : (Z : SmallScheme₄) ⟶ Sp T := Z.ι ≫ spm φ
  obtain ⟨g, hg⟩ := lift_red S (Z.ι ≫ cC) (by
    rintro _ ⟨z, rfl⟩
    exact (hU' _).1 z.2)
  have hf : p ≫ w ≫ S'.f = g ≫ S.f := by
    show _ = g ≫ S.c ≫ S.π
    have hcC : cC ≫ S.π = spm (φ.comp s) := S.pt_over _ _
    rw [← hs, ← Category.assoc g, hg, Category.assoc Z.ι cC, hcC, specMap_ringHom_comp₂]
    simp [p]
  have : LocallyOfFiniteType (g ≫ S.f) := by rw [← hf]; infer_instance
  have hW : g ≫ a = p ≫ w := by
    refine (gl K Ω σ (Z : SmallScheme₄) S'.X (g ≫ S.f) S'.f).1 h3 _ _ (by rw [Category.assoc, ha.1])
      (by rw [Category.assoc]; exact hf) fun x hx => ?_
    obtain ⟨ψ, hψ⟩ := exists_specMap_eq (x ≫ Z.ι)
    have := pt_W ob lc rc hs₀ ha bC q hq (x ≫ g) ψ (by
      rw [Category.assoc, hg, ← Category.assoc, hψ])
    rw [← cancel_mono S'.c]
    simp only [Category.assoc] at this ⊢
    rw [this, hv, ← Category.assoc, hψ]
    simp [p]
  let β : (Z : SmallScheme₄) ⟶ pullback a w := pullback.lift g p hW
  have hβ1 : β ≫ pullback.fst a w = g := pullback.lift_fst _ _ _
  have hβ2 : β ≫ pullback.snd a w = p := pullback.lift_snd _ _ _
  have : IsReduced (pullback a w) := isReduced_of_isOpenImmersion (pullback.fst a w)
  have : IsSeparated a := by
    have : IsSeparated (a ≫ S'.f) := by rw [ha.1]; exact h1'
    exact IsSeparated.of_comp a S'.f
  have hp : IsProper β := by
    have : IsProper (β ≫ pullback.snd a w) := by rw [hβ2]; infer_instance
    exact IsProper.of_comp β (pullback.snd a w)
  have hm : Mono β := ⟨fun b₁ b₂ h => by
    rw [← cancel_mono Z.ι]
    refine pt_mono ob S (s := s) bC q hq UN _ _ ?_ ?_
    · have := congrArg (· ≫ pullback.snd a w) h
      simpa only [Category.assoc, hβ2, p] using this
    · have := congrArg (· ≫ pullback.fst a w ≫ S.c) h
      simpa only [Category.assoc, hβ1, reassoc_of% hβ1, hg] using this⟩
  have : LocallyOfFiniteType (β ≫ pullback.fst a w ≫ S.f) := by
    rw [← Category.assoc, hβ1]; infer_instance
  have hiso : IsIso β := by
    refine (gl K Ω σ (pullback a w) (Z : SmallScheme₄) (pullback.fst a w ≫ S.f)
      (β ≫ pullback.fst a w ≫ S.f)).2.2 β rfl hp hm fun y hy => ?_
    obtain ⟨e, he⟩ := exists_specMap_eq (y ≫ pullback.snd a w)
    have hes : e.comp s = σ := eq_of_specMap_eq₄ (by
      rw [specMap_ringHom_comp₂, he, hs, Category.assoc, ← pullback.condition_assoc, ha.1, ← Category.assoc] 
      exact hy)
    obtain ⟨ζ, hζ1, hζ2⟩ := pt_S ob lc rc hs₀ ha bC q hq hv e (EX e) (y ≫ pullback.fst a w)
      (by rw [hes, Category.assoc]; exact hy)
      (by rw [he, Category.assoc, pullback.condition, Category.assoc])
    have hz : Set.range (spm ζ).base ⊆ Set.range Z.ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      refine (hU' _).2 ?_
      refine ⟨(y ≫ pullback.fst a w).base t, ?_⟩
      have := congrArg (fun f : Sp Ω ⟶ S.M => f.base t) hζ2
      simpa [cC, uC] using this
    let z' := IsOpenImmersion.lift Z.ι (spm ζ) hz
    have hz' : z' ≫ Z.ι = spm ζ := IsOpenImmersion.lift_fac _ _ _
    refine ⟨z', ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, hβ1, ← cancel_mono S.c, Category.assoc, Category.assoc, hg, ← Category.assoc, hz',
        ← hζ2, Category.assoc]
    · rw [Category.assoc, hβ2]
      show z' ≫ Z.ι ≫ spm φ = _
      rw [← Category.assoc, hz', ← he, ← hζ1, specMap_ringHom_comp₂]
  have e : pullback.snd a w = inv β ≫ p := by rw [IsIso.eq_inv_comp, hβ2]
  rw [e]
  exact ⟨inferInstance, inferInstance⟩
end Hk

theorem Hk.forget_finite_etale_of_calculus (ob : ObjectBaseChangeCompatibility) (gl : Glue) (lc : LevelStructureCalculus) (rc : RelCalc) : Hk.ForgetFE := by
  intro k _ _ D i M hM K _ _ s₀ S S' hs₀ a ha
  constructor
  · exact IsZariskiLocalAtTarget.of_openCover (P := @IsFinite) S'.X.affineCover fun j =>
      (Hk.heckeMap_pullback_finite_etale ob gl lc rc hs₀ ha (S'.X.affineCover.f j) (S'.X.affineCover.map_prop j)).1
  · exact IsZariskiLocalAtTarget.of_openCover (P := @Etale) S'.X.affineCover fun j =>
      (Hk.heckeMap_pullback_finite_etale ob gl lc rc hs₀ ha (S'.X.affineCover.f j) (S'.X.affineCover.map_prop j)).2

theorem EtFor_pf3 (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) (gl : Glue) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) : EtFor :=
  EtFor_pf2 (Hk.forget_finite_etale_of_calculus (objectBaseChange_of_baseChange bc bh) gl lc rc) bc bh gl lc en rc
end SG

end
end
end MiddleDegreeVanishing
