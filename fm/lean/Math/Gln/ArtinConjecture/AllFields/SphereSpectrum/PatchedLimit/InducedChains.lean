import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.FiniteToriDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Characters
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.InducedChainsLemmas
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram Patched mono)
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)
open ArtinAllFields.Cx (coef cong part)
variable {p N : ℕ} [Fact p.Prime]

section
variable {K R A V : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing A] [AddCommGroup V] [Module A V] {X : ArtinAllFields.Cx.Side p K}
  {S : Set (ArtinAllFields.Cx.Pl K)} {δ : Fin N → (ArtinAllFields.Cx.Af K)ˣ →* Rˣ} {B : Set (ArtinAllFields.Cx.Pos K)} (h : ArtinAllFields.Cx.IsChar p S δ) (ag : ArtinAllFields.Pat.Agree N B .univ)
  {ρ : R →+* Module.End A V} {τ : Representation A (Torus K N) V} (e : ∀ t v, τ (part S ∘ t) (ρ (X.wt S δ t) v) = v)
include h ag e

theorem exists_ind : ∃ b : (X.ord S δ B R).Ch →+ V →ₗ[A] (X.sys (coef S (cong p K N) (ind X S τ)) .univ).Ch,
    (∀ s, ∀ f ∈ X.ps R S δ, ∀ v, b (Sys.of _ s f) v = Sys.of _ s fun a => ρ (f a) v) ∧
    IsTens ρ (ArtinAllFields.Pat.ordinaryComplex X S δ B) (.of X.valid_sys.isDifferentialGraded₂) fun n => b.comp ((ArtinAllFields.Pat.isDG_ordinaryChains X S δ B).val n).toAddMonoidHom :=
  (InducedChains.exists_isBalancedTensorProduct_supportedChains e h ag).imp fun _ t => ⟨t.1, t.2.isTens _ _⟩

theorem ind_zeta [NeZero N] [Algebra ℤ_[p] A] {b : (X.ord S δ B R).Ch →+ V →ₗ[A] (X.sys (coef S (cong p K N) (ind X S τ)) .univ).Ch}
    (hb : ∀ s, ∀ f ∈ X.ps R S δ, ∀ v, b (Sys.of _ s f) v = Sys.of _ s fun a => ρ (f a) v) {W : Type} [CommRing W] [Algebra ℤ_[p] W]
    (nil : IsNilpotent (p : A)) (κ : X.KroneckerData W) (w : W →+* R) (w' : W →+* A) (hw : ∀ a v, ρ (w a) v = w' a • v) {la : _ → R} {la' : _ → A}
    (cl : ArtinAllFields.Cx.IsClassFn S la) (cl' : ArtinAllFields.Cx.IsClassFn S la') (hl : ∀ x v, ρ (la x) v = la' x • v) (n y v) :
    X.zeta S (fun s U => w' (Zeta.kernel κ N N s U)) la' _ (b ((ArtinAllFields.Pat.isDG_ordinaryChains X S δ B).val n y) v) =
      b ((ArtinAllFields.Pat.isDG_ordinaryChains X S δ B).val n (((ArtinAllFields.Pat.ordinaryZetaOperator X S δ B S (fun s U => w (Zeta.kernel κ N N s U)) la).f n).hom y)) v := by
  have z := X.isStdZ h.lev h.nil (InducedChains.isKernel_map h.nil (Zeta.isKernel κ N N) w) cl
  have z' := X.isStdZ h.lev nil (InducedChains.isKernel_map nil (Zeta.isKernel κ N N) w') cl'
  have k : X.IsOrd S (X.ord S δ B R) := by rw [ArtinAllFields.Pat.sys_congr (δ' := δ) (fun _ _ => rfl) ag]; exact .sys _ _ fun _ _ _ _ => trivial
  rw [InducedChains.zeta_bilinear_tensor_comm e ag k hb z z' (fun _ _ => hw _) hl, ArtinAllFields.Pat.ordinaryZetaOperator, IsDifferentialGraded.val_toHom]
  exact z.toZ'.isHom k.toPair'
end

variable {E : ImagQuad p} {F : Fld E} (S : F.Lev)

theorem agree_univ : ∀ᶠ m in NatHyperfilter, ArtinAllFields.Pat.Agree N (ArtinAllFields.Pat.supp (.univ : Set (S.Fam N)) m) .univ :=
  ArtinAllFields.Pat.mem_supp (𝒮 := (.univ : Set (S.Fam N))) fun _ _ _ _ => trivial

theorem exists_isog (hU : S.HasSplitArtinAndInjectiveUnits) {M : Type} [CommGroup M] {y : S.Tor (N + 1) →* M} (int : S.IsInterior y) : ∃ ts : List (S.Tor (N + 1)), (∀ t ∈ ts, y t ≠ 1) ∧
    ∀ᶠ a : StageIndex₂ in StageUltrafilter₃, ∀ {A Q : Type} [CommRing A] [CharP A p] [CommGroup Q] [Finite Q] (χ : Qt (S.Tor (N + 1)) a.1 →* A)
      (q : Torus (F.StageField a.2) (N + 1) →* Q) (l : ℕ), (toT S _ a).ker ≤ q.ker → (∀ x : Q, x ^ p ^ l = 1) →
      ∀ τ : Representation A (Torus (F.StageField a.2) (N + 1)) (Q → A), (∀ t f x, τ t f x = χ (toT S _ a t) * f (q t * x)) →
      let Φ := (F.side a.2).sys (coef (S.st a.2) (cong p _ (N + 1)) (ind (F.side a.2) (S.st a.2) τ))
      Pat.Isog ((ts.map fun t : S.Tor (N + 1) => χ t - 1).prod ^ p ^ l) ((Φ .univ).map (Φ ∅) id id) := by
  classical
  obtain ⟨e, H⟩ := InducedChains.isog_stage p (N + 1) S.primes.card F.d
  have fi : S.art.toMonoidHom.range.FiniteIndex := by
    obtain ⟨s, hs⟩ := hU.split
    rw [(MonoidHom.range_eq_top (f := S.art.toMonoidHom)).2 fun c => ⟨s c, hs c⟩]; infer_instance
  let ι := {J : S.Fam (N + 1) // S.IsFamily J}
  have ex (J : ι) : ∃ a ∈ S.U, y (S.torusElementOfFamily J.1 a) ≠ 1 := by by_contra! h; exact int J.1 ⟨J.2, h⟩
  choose a ha ne using ex
  choose u hu eu using fun J => (S.mem_U_iff_st fi _).1 (ha J)
  let V (J : ι) (i m) : Set (ArtinAllFields.Cx.Pl (F.StageField m)) := (fun v : S.primes => v.1.st m) '' {v | i ∈ J.1 v}
  have hV (J i) : S.localArtinSymbol (fun m => part (V J i m) (ArtinAllFields.Cx.princ (u J m))) = S.torusElementOfFamily J.1 (a J) i := by
    rw [S.localArtinSymbol_part, eu]
    refine congrArg (S.part · (a J)) (Set.ext fun v => ⟨fun h => ?_, fun h => .of_forall fun _ => ⟨v, h, rfl⟩⟩)
    obtain ⟨m, b, w, h, e⟩ := (S.bijOn_st.and h).exists
    exact Subtype.ext (b.injOn w.2 v.2 e) ▸ h
  refine ⟨(Finset.univ : Finset (Fin e × ι)).toList.map fun x : Fin e × ι => S.torusElementOfFamily x.2.1 (a x.2), ?_, ?_⟩
  · rw [List.forall_mem_map]; exact fun x _ => ne x.2
  rw [ArtinAllFields.Pat.eventually_stageUltrafilter_iff]
  filter_upwards with j
  have c := ArtinAllFields.Pat.isCharacter_toFiniteTorus S j
  filter_upwards [S.bijOn_st, F.deg_st, Filter.eventually_all.2 fun J => Filter.eventually_all.2 fun i =>
    c.lim fun m => part (V J i m) (ArtinAllFields.Cx.princ (u J m))] with m bij dg lim A Q _ _ _ _ χ q l ker pw τ hτ
  have ap (t) : toT S (N + 1) (j, m) t = ∏ i, ArtinAllFields.Pat.Qt.map j (S.emb i) (ArtinAllFields.Pat.toH S (j, m) (t i)) := MonoidHom.finset_prod_apply ..
  have ht (J) : toT S _ (j, m) (fun i => part (V J i m) (ArtinAllFields.Cx.princ (u J m))) = S.torusElementOfFamily J.1 (a J) := by
    rw [ap, ← Finset.univ_prod_mulSingle (S.torusElementOfFamily J.1 (a J)), QuotientGroup.mk_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [lim, hV]; rfl
  have := H (F.side m) (S.isLev_st m) (by rw [← bij.ncard_eq]; simp) dg.le (toT S _ (j, m)) (fun J i => part (V J i m) (ArtinAllFields.Cx.princ (u J m)))
    (fun i => by
      refine (congrArg IsLocallyConstant (funext fun x => ?_)).mpr ((c.smooth m).comp (ArtinAllFields.Pat.Qt.map j (S.emb i)))
      rw [ap, Fintype.prod_eq_single i fun k h => by simp [h], Pi.mulSingle_eq_same]
      exact congrArg _ (c.part m x))
    (by
      rintro I ⟨k, h0, h1, h⟩
      let J : ι := ⟨ArtinAllFields.Pat.famOf S _ I, k, h0, h1, fun v => by rw [← (h (v.1.st m)).2, ArtinAllFields.Pat.famOf_spec (fun v => (h v).1) v, Finset.card_map]⟩
      refine ⟨J, u J m, hu J m, fun i => congrArg (part · (ArtinAllFields.Cx.princ (u J m))) (Set.ext fun v => ⟨?_, ?_⟩)⟩
      · rintro ⟨s, h⟩
        obtain ⟨v, hv, rfl⟩ := bij.surjOn s
        exact ⟨⟨v, hv⟩, by simpa [J, ArtinAllFields.Pat.famOf] using h, rfl⟩
      · rintro ⟨v, h, rfl⟩
        exact ⟨bij.mapsTo v.2, by simpa [J, ArtinAllFields.Pat.famOf] using h⟩) χ q l ker pw τ hτ
  simp only [ht] at this
  simpa only [List.map_map, Finset.prod_map_toList, Fintype.prod_prod_type, Function.comp_apply, Fin.prod_const] using this

end ArtinAllFields.SphereSpectrum.Lim
