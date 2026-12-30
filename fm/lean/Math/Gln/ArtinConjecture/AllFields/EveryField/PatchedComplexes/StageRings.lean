import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.BaseChange
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.StageRingComparison
open CategoryTheory _root_.ArtinAllFields.Cx IsLocalRing Filter
open ArtinSoluble (NatHyperfilter Iwasawa IsFiniteZpModule)
open Pat (ordinaryComplex ordinaryZetaOperator ordinaryHeckeOperator pat patchedMap)
variable {p N : ℕ} [Fact p.Prime] {W A B : Type} [CommRing W] [CommRing A] [CommRing B] {R : ℕ → Type} [∀ j, CommRing (R j)]

section
variable (W) [IsCoef p W] (Γ : Type) [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

theorem isStage_stageRing (j) : IsSt p (Pat.StageRing W Γ j) := by
  have : IsArtinianRing (W ⧸ maximalIdeal W ^ (j + 1)) :=
    (isSt_st (p := p) (A := W) ((IsCoef.maximalIdeal_eq (O := W)).ge (Ideal.mem_span_singleton_self _)) j).artinian
  rw [IsCoef.maximalIdeal_eq, Ideal.span_singleton_pow] at this
  exact ⟨Pat.StageRing.isLocalRing, IsArtinianRing.of_finite (W ⧸ Ideal.span {(p : W) ^ (j + 1)}) (MonoidAlgebra _ _), Pat.StageRing.nil⟩

theorem exists_near [Algebra W B] [Module.Finite W B] (st : IsSt p B) (b : B) : ∃ w, IsNilpotent (algebraMap W B w - b) := by
  have := st.isLocal
  have : IsLocalHom (algebraMap W B) := ⟨fun w => not_imp_not.1 fun h => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ((IsCoef.maximalIdeal_eq (O := W)).le h)
    simp [st.nil.not_isUnit]⟩
  obtain ⟨w, e⟩ := residue_surjective.exists.1 ((IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ResidueField W)).2 (residue B b))
  exact ⟨w, (FixedFieldPlaces.nil_iff st _).2 (Ideal.Quotient.eq.1 e)⟩

omit [IsCoef p W] in
variable {Γ} in
theorem existsUnique_stageRing_algHom [Algebra W B] {j} (nil : IsNilpotent (p : B)) (z : nilradical B ^ (j + 1) = ⊥) (χ : Γ →* B) (h : ∀ g, IsNilpotent (χ g - 1)) :
    ∃! φ : Pat.StageRing W Γ j →ₐ[W] B, ∀ g : Γ, φ (Pat.StageRing.of W (g : Pat.Qt Γ j)).val = χ g := by
  let f := Ideal.Quotient.liftₐ (Ideal.span {(p : W) ^ (j + 1)}) (Algebra.ofId W B) fun a h => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 h
    rw [map_mul, map_pow, map_natCast, Ideal.mem_bot.1 (z.le (Ideal.pow_mem_pow nil _)), zero_mul]
  let g : Pat.Qt Γ j →* B := QuotientGroup.lift _ χ (by
    rintro _ ⟨g, rfl⟩
    simpa [pow_succ (nilradical B) (j + 1), z] using SModEq.pow_pow_add_one (I := nilradical B) (p := p) nil (SModEq.sub_mem.2 (h g)) (j + 1))
  refine existsUnique_of_exists_of_unique ⟨MonoidAlgebra.liftNCAlgHom f g fun _ _ => .all _ _, fun a => (MonoidAlgebra.liftNC_single ..).trans (by simp [g])⟩ ?_
  suffices ∀ φ ψ : MonoidAlgebra (W ⧸ Ideal.span {(p : W) ^ (j + 1)}) (Pat.Qt Γ j) →ₐ[W] B, (∀ g : Γ, φ (.single g 1) = χ g) → (∀ g : Γ, ψ (.single g 1) = χ g) → φ = ψ from this
  refine fun φ ψ a b => AlgHom.ext fun y => ?_
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simp [a, b]
  | single g w =>
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    rw [← Ideal.Quotient.algebraMap_eq, Algebra.algebraMap_eq_smul_one, ← MonoidAlgebra.smul_single, map_smul, map_smul]
    exact congrArg _ ((a g).trans (b g).symm)
end

section
variable [IsLocalRing A] [IsNoetherianRing A] {x : StageRingProduct R →+* A} (l : Pat.IsLim StageUltrafilter₃ x)
include l

theorem complete : IsAdicComplete (maximalIdeal A) A :=
  Pat.Ex.IsTens.complete (M := fun i : StageIndex₂ => R i.1) (π := ⟨⟨x, x.map_add⟩, x.map_mul⟩) l ⟨(Ideal.eq_top_iff_one _).2 (Submodule.subset_span ⟨1, x.map_one⟩),
    fun P _ _ g => ⟨.toSpanSingleton A P (g 1), fun a => (g.map_smulₛₗ a 1).symm.trans (congrArg g (mul_one a))⟩⟩

omit [Fact p.Prime] in
theorem exists_limMap [IsLocalRing B] [IsNoetherianRing B] {R' : ℕ → Type} [∀ j, CommRing (R' j)] {x' : StageRingProduct R' →+* B} (l' : Pat.IsLim StageUltrafilter₃ x') (st : ∀ j, IsSt p (R j))
    (st' : ∀ j, IsSt p (R' j)) (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) : ∃ f : A →+* B, ∀ a, f (x a) = x' fun i => φ i (a i) := by
  let f : StageRingProduct R →+* B := x'.comp (RingHom.pi fun i => (φ i).comp (Pi.evalRingHom _ i))
  refine ⟨_, x.liftOfSurjective_comp_apply l.surj ⟨f, (Ideal.map_eq_bot_iff_le_ker f).1 ?_⟩⟩
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot ((RingHom.ker x).map f) _ (IsNoetherian.noetherian _)
    (by rw [smul_eq_mul, ← sq, ← Ideal.map_pow]; exact Ideal.map_mono l.ker_le_sq) (le_trans (Ideal.map_le_iff_le_comap.2 fun a (h : x a = 0) => ?_) (maximalIdeal_le_jacobson _))
  refine (FixedFieldPlaces.mem_max l' st' _).2 ⟨fun i => φ i (if IsUnit (a i) then 0 else a i), fun i => .map ?_ _,
    l'.congr ((Ultrafilter.eventually_not.2 fun u => ?_).mono fun i (h : ¬ IsUnit (a i)) => congrArg (φ i) (if_neg h))⟩
  · split_ifs with u; exacts [.zero, (FixedFieldPlaces.nil_iff (st _) _).2 u]
  simpa [h] using l.congr (a := a * fun i => Ring.inverse (a i)) (b := 1) (u.mono fun i => Ring.mul_inverse_cancel _)

theorem exists_of_patchingFunctor_iso {Y Y' : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {C : (pat x Y ≅ (patchingFunctor x).obj Y') → Prop} (h : ∃ P : ∀ i, (Y i ⟶ Y' i) → Prop, (∀ᶠ i in StageUltrafilter₃, ∃ e, IsIso e ∧ P i e) ∧
    ∀ e : pat x Y ≅ (patchingFunctor x).obj Y', (∀ (a : ∀ i, Y i ⟶ Y i) (c : ∀ i, Y' i ⟶ Y' i), (∃ b : ∀ i, Y' i ⟶ Y' i, patchedMap x b = patchedMap x c ∧ ∀ᶠ i in StageUltrafilter₃, ∀ e, P i e → a i ≫ e = e ≫ b i) →
      patchedMap x a ≫ e.hom = e.hom ≫ (patchingFunctor x).map c) → C e) : ∃ e, C e := by
  obtain ⟨P, h, k⟩ := h
  obtain ⟨e, h⟩ := skolem.1 h
  exact ⟨_, k (@asIso _ _ _ _ (patchedMap x e) ((factorsThroughGerm_of_isLim l).map_isIso (f := e) (h.mono fun _ h => h.1))) fun a c ⟨b, q, k⟩ =>
    (Pat.patchedMap_comp₂ a e).symm.trans ((l.map_congr ((h.and k).mono fun _ h => h.2 _ h.1.2)).trans ((Pat.patchedMap_comp₂ e b).trans (congrArg _ q)))⟩

theorem cls_congr {K : Type} [Field K] [NumberField K] {T : StageIndex₂ → Set (Pl K)} {Y Y' : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {Z : ∀ i : StageIndex₂, ((Af K)ˣ → R i.1) → (Y i ⟶ Y' i)}
    (lin : ∀ i, Pat.ClsLin (T i) (Z i)) {la la' : ∀ i : StageIndex₂, (Af K)ˣ → R i.1} (cl : ∀ᶠ i in StageUltrafilter₃, IsClassFn (T i) (la i) ∧ IsClassFn (T i) (la' i))
    (e : ∀ a : StageIndex₂ → (Af K)ˣ, x (fun i => la i (a i)) = x fun i => la' i (a i)) : patchedMap x (fun i => Z i (la i)) = patchedMap x fun i => Z i (la' i) := by
  obtain ⟨r, g, z, m⟩ := l.exists_gen (𝔟 := ⊥) (f := fun i a => la i a - la' i a) fun a => by
    have := sub_eq_zero.2 (e a)
    rwa [← x.map_sub] at this
  let c (i : StageIndex₂) := Function.invFun fun c : Fin r → R i.1 => ∑ t, c t * g t i
  rw [l.map_congr (cl.mono fun i h => (lin i).sum (k := la i) (g · i) (fun t => Pat.cls_comp₂ h.1 h.2 fun a b => c i (a - b) t) h.2 (funext fun a => eq_add_of_sub_eq ?_)),
    Pat.patchedMap_add, Pat.patchedMap_sum, Finset.sum_eq_zero fun t _ => by rw [Pat.patchedMap_smul, Ideal.mem_bot.1 (z t), zero_smul], zero_add]
  rw [Finset.sum_apply]
  exact (Function.invFun_eq (Ideal.mem_span_range_iff_exists_fun.1 (m i a))).symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)
end

variable [Algebra ℤ_[p] W]

section
variable {K L ι : Type} [Field K] [NumberField K] [Field L] [NumberField L] {X : Side p K} (κ : X.KroneckerData W) [Algebra ℤ_[p] B] [Algebra W B]

variable (B N) in
abbrev ker : Ker N N K B := fun s U => algebraMap W B (Zeta.kernel κ N N s U)

theorem isKernel (nil : IsNilpotent (p : B)) : X.IsKernel (ker N B κ) := by
  obtain ⟨n, z⟩ := nil
  obtain ⟨κ', e⟩ := Zeta.exists_kernel_eq_map κ (⟨algebraMap W B, fun a => by
    obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (a.appr_spec n)
    rw [eq_add_of_sub_eq e]; simp [z]⟩ : W →ₐ[ℤ_[p]] B)
  exact (show Zeta.kernel κ' N N = ker N B κ from funext₂ (e N N)) ▸ Zeta.isKernel ..

inductive SameKroneckerClass : ∀ {L : Type} [Field L] [NumberField L] (X' : Side p L), X'.KroneckerData W → ((Af K)ˣ →* (Af L)ˣ) → (Pl K → Pl L) → Prop
  | refl : SameKroneckerClass X κ (.id _) id

variable (X) in
def suppOf (S : Set (Pl K)) (pl : ι → Pl K) (𝒮 : Set (ι → Finset (Fin N))) : Set (Pos K) :=
  {I | ∃ J ∈ 𝒮, ∃ I₀ : Pos K, (∀ v, I₀ (pl v) = (J v).map Fin.valEmbedding) ∧ X.Spec S I₀ I}

variable {κ} in
theorem SameKroneckerClass.iso {X' : Side p L} {κ' f g} (h : SameKroneckerClass κ X' κ' f g) {S S' 𝒜} {δ : Fin N → (Af K)ˣ →* Bˣ} {δ' : Fin N → (Af L)ˣ →* Bˣ} {pl : ι → Pl K} {pl' : ι → Pl L}
    (hpl : ∀ v, g (pl v) = pl' v) (hS : g '' S = S') (hδ : ∀ a k, δ' k (f a) = δ k a) {𝒮 : Set (ι → Finset (Fin N))} (su : 𝒜 = suppOf X S pl 𝒮 ∨ 𝒮 = .univ ∧ 𝒜 = .univ) :
    ∃ e : ordinaryComplex X' S' δ' (suppOf X' S' pl' 𝒮) ⟶ ordinaryComplex X S δ 𝒜, IsIso e ∧ (∀ T la, ordinaryZetaOperator X' S' δ' _ (g '' T) (ker N B κ') la ≫ e = e ≫ ordinaryZetaOperator X S δ 𝒜 T (ker N B κ) (la ∘ f)) ∧
      ∀ v k, ordinaryHeckeOperator X' S' δ' _ (g v) k ≫ e = e ≫ ordinaryHeckeOperator X S δ 𝒜 v k := by
  cases h
  obtain rfl : pl = pl' := funext hpl
  obtain rfl : S = S' := by simpa using hS
  obtain rfl : δ' = δ := funext fun k => MonoidHom.ext (hδ · k)
  have key {Ψ Ψ' : OrdinaryCoefficientSystem N K B B} (d : Ch.IsDifferentialGraded B Ψ.Ch) (d' : Ch.IsDifferentialGraded B Ψ'.Ch) (e : Ψ = Ψ') :
      ∃ e : d.cx ⟶ d'.cx, IsIso e ∧ ∀ Z : ∀ Ψ : OrdinaryCoefficientSystem N K B B, Module.End B Ψ.Ch, d.toHom d (Z Ψ) ≫ e = e ≫ d'.toHom d' (Z Ψ') := by
    subst e; exact ⟨𝟙 _, inferInstance, by simp⟩
  simp only [Set.image_id]
  refine (key (Pat.isDG_ordinaryChains X S δ' _) (Pat.isDG_ordinaryChains X S δ' 𝒜) ?_).imp fun e h => ⟨h.1, fun T la => h.2 (X.zeta T _ la), fun v k => h.2 (Cx.hecke v k)⟩
  obtain rfl | ⟨rfl, rfl⟩ := su; · rfl
  have : X.alive (N := N) (suppOf X S pl (.univ : Set (ι → Finset (Fin N)))) = X.alive .univ := funext fun s => Set.ext fun a =>
    iff_of_true (fun V _ => .inr (.inr ⟨_, trivial, X.pos V a, fun _ => rfl, fun _ _ => ⟨rfl, fun _ => le_rfl⟩⟩)) fun _ _ => .inr (.inr trivial)
  simp only [Side.ord, Side.sys, this]

theorem zeta_on [NeZero N] {S T 𝒜 la} (δ : Fin N → (Af K)ˣ →* Bˣ) (nil : IsNilpotent (p : B)) (lev : IsLev p T) (le : S ⊆ T) (h : X.IsSupp S 𝒜) (cl : IsClassFn T la) :
    (Oper.zeta X S T (ker N B κ) la).on (X.principalSeriesAt B S δ) 𝒜 = ordinaryZetaOperator X S δ 𝒜 T (ker N B κ) la :=
  (dif_pos h).trans (Oper.zeta_apply (Side.isStdZ lev nil (isKernel κ nil) cl) le _)

theorem hecke_on {S 𝒜 v} (δ : Fin N → (Af K)ˣ →* Bˣ) (lev : IsLev p S) (h : X.IsSupp S 𝒜) (n : v ∉ S) (k) :
    (Oper.hecke X S v k).on (X.principalSeriesAt B S δ) 𝒜 = ordinaryHeckeOperator X S δ 𝒜 v k := by
  rw [Oper.on, dif_pos h, ← Oper.toHom_chainMap, Oper.ch_hecke_eq_hecke_sy lev n]; rfl

theorem clsLin [NeZero N] {S T 𝒜} (δ : Fin N → (Af K)ˣ →* Bˣ) (nil : IsNilpotent (p : B)) (lev : IsLev p T) (le : S ⊆ T) (h : X.IsSupp S 𝒜) :
    Pat.ClsLin T fun la => (Oper.zeta X S T (ker N B κ) la).on (X.principalSeriesAt B S δ) 𝒜 := fun f g a b r => by
  dsimp only
  rw [zeta_on κ δ nil lev le h a, zeta_on κ δ nil lev le h b, zeta_on κ (la := r • f + g) δ nil lev le h (Pat.cls_comp₂ a b (r * · + ·))]
  exact Pat.clsLin_zeta _ (fun _ => Side.isStdZ lev nil (isKernel κ nil)) (ExactFreeChains.isOrd le lev ⟨B, X.principalSeriesAt B S δ, 𝒜, h⟩) f g a b r

variable {κ} in
theorem SameKroneckerClass.iso' [NeZero N] {X' : Side p L} {κ' f g} (h : SameKroneckerClass κ X' κ' f g) {S S' 𝒜} (𝒜') {δ : Fin N → (Af K)ˣ →* Bˣ} {δ' : Fin N → (Af L)ˣ →* Bˣ} {pl : ι → Pl K} {pl' : ι → Pl L}
    (hpl : ∀ v, g (pl v) = pl' v) (hS : g '' S = S') (hδ : ∀ a k, δ' k (f a) = δ k a) (𝒮 : Set (ι → Finset (Fin N))) (sp : X.IsSupp S 𝒜)
    (su : 𝒜 = suppOf X S pl 𝒮 ∨ 𝒮 = .univ ∧ 𝒜 = .univ) (su' : 𝒜' = suppOf X' S' pl' 𝒮) (nil : IsNilpotent (p : B)) (lev : IsLev p S) (c) (hc : c = ker N B κ') :
    ∃ e : ordinaryComplex X' S' δ' 𝒜' ⟶ functionChainComplex X S (X.principalSeriesAt B S δ) 𝒜, IsIso e ∧ (∀ T T' la, g '' T = T' → IsLev p T → S ⊆ T → IsClassFn T (la ∘ f) →
      ordinaryZetaOperator X' S' δ' _ T' c la ≫ e = e ≫ (Oper.zeta X S T (ker N B κ) (la ∘ f)).on _ _) ∧
      ∀ v ∉ S, ∀ v' k, g v = v' → ordinaryHeckeOperator X' S' δ' _ v' k ≫ e = e ≫ (Oper.hecke X S v k).on _ _ := by
  subst su' hc
  obtain ⟨e, i, z, t⟩ := h.iso hpl hS hδ su
  refine ⟨e, i, ?_, ?_⟩
  · rintro T _ la rfl lev le cl; rw [zeta_on κ δ nil lev le sp cl]; exact z T la
  · rintro v n _ k rfl; rw [hecke_on δ lev sp n]; exact t v k
end

variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev}

theorem cls_up {T : F.Lev} {Y : StageIndex₂ → Type} {la : ∀ i, Pat.StageIdeles F i → Y i} (h : ∀ i : StageIndex₂, IsClassFn (T.st i.2) (la i)) :
    ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, IsClassFn (D.lev T i.2) (la i ∘ FixedFieldPlaces.up F D.fld i.2) := Pat.StageUltrafilter₃.of_forall fun j => by
  filter_upwards [FixedFieldPlaces.ae_same D, FixedFieldPlaces.placeToStage_lev D T] with m s e
  exact (s.classFn _ _).1 (e ▸ h (j, m))

variable [IsLocalRing A] [IsNoetherianRing A] {x : StageRingProduct R →+* A} (l : Pat.IsLim StageUltrafilter₃ x)
include l

theorem exists_approx {T : F.Lev} {f : T.LevelClassGroup → A} (h : CyclicPatchedModules.IsLetter f) : ∃ la : ∀ i : StageIndex₂, Pat.StageIdeles F i → R i.1, (∀ i : StageIndex₂, IsClassFn (T.st i.2) (la i)) ∧
    ∀ a, x (fun i => la i (a i)) = f (Pat.limCl T a) := by
  choose U k using h
  choose s hs using l.surj
  let c (n) (i : StageIndex₂) (q : Pat.Qt T.LevelClassGroup i.1) := s (f (q.out : T.LevelClassGroup ⧸ (U n).toSubgroup).out) i
  obtain ⟨J, e⟩ := l.exists_limit (X := Pat.StageIdeles F) (fun n i a => c n i (Pat.toCl T i a)) (fun a => f (Pat.limCl T a)) fun n a => by
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (U n).toSubgroup (Pat.limCl T a)
    rw [l.congr (b := s (f (Pat.limCl T a * u))) ((Pat.out_toCl (U n) a).mono fun i h => by simp only [c, h, e]), hs]
    exact k n _ _ u.2
  exact ⟨_, fun i => Pat.cls_toCl i (c (J i) i), e⟩

variable [∀ j, Algebra ℤ_[p] (R j)] [∀ j, Algebra W (R j)]

theorem exists_iso [NeZero N] {κ₀ : Pat.KroneckerClassFamily E W} {κ : ℕ → D.X.KroneckerData W} (kr : ∀ᶠ m in NatHyperfilter, SameKroneckerClass (κ m) (F.side m) (κ₀ F m) (FixedFieldPlaces.up F D.fld m) (FixedFieldPlaces.placeToStage F D.fld m))
    {𝒮 : Set (S.Fam N)} {𝒜} (su : 𝒜 = D.supp 𝒮 ∨ 𝒮 = .univ ∧ 𝒜 = ⊤) {y : Datum N (StageRingProduct R) S} (ok : y.Ok) (χ : ∀ i : StageIndex₂, Fin N → Pat.StageIdeles F i →* (R i.1)ˣ)
    (hχ : ∀ i k a (h : S.H), Pat.toH S i a = h → χ i k a = (y.at_ i).δ k h) :
    ∃ e : pat x (fun i => ordinaryComplex (F.side i.2) (S.st i.2) (χ i) (Pat.supp 𝒮 i.2)) ≅ D.patchedFlagComplex x 𝒜 y,
      (∀ T ≥ S, ∀ (la' : ∀ i : StageIndex₂, Pat.StageIdeles F i → R i.1) (la : ∀ i : StageIndex₂, (Af D.K)ˣ → R i.1), (∀ i : StageIndex₂, IsClassFn (T.st i.2) (la' i)) → (∀ i : StageIndex₂, IsClassFn (D.lev T i.2) (la i)) →
        (∀ a : StageIndex₂ → (Af D.K)ˣ, x (fun i => la' i (FixedFieldPlaces.up F D.fld i.2 (a i))) = x fun i => la i (a i)) →
        patchedMap x (fun i : StageIndex₂ => ordinaryZetaOperator (F.side i.2) (S.st i.2) (χ i) (Pat.supp 𝒮 i.2) (T.st i.2) (κ₀.ker F (R i.1) N i.2) (la' i)) ≫ e.hom =
          e.hom ≫ (D.patchedOperatorEnd (N := N) (S := S) x 𝒜 (fun i : StageIndex₂ => Oper.zeta D.X (D.lev S i.2) (D.lev T i.2) (ker N (R i.1) (κ i.2)) (la i)) y :)) ∧
      ∀ v ∉ S.primes, ∀ k, patchedMap x (fun i : StageIndex₂ => ordinaryHeckeOperator (F.side i.2) (S.st i.2) (χ i) (Pat.supp 𝒮 i.2) (v.st i.2) k) ≫ e.hom = e.hom ≫ (D.patchedOperatorEnd x 𝒜 (D.hecke N S R v k) y :) := by
  have ae {P : ℕ → Prop} (h : ∀ᶠ m in NatHyperfilter, P m) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, P i.2 := Pat.StageUltrafilter₃.of_forall fun _ => h
  have sp (m) : D.X.IsSupp (D.lev S m) (𝒜 m) := by
    obtain rfl | ⟨-, rfl⟩ := su
    exacts [fun _ ⟨J, m, I₀, e, s⟩ _ s' => ⟨J, m, I₀, e, EndAndLeviPositions.spec_trans s s'⟩, fun _ _ _ _ => trivial]
  have ch : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ a k, χ i k (FixedFieldPlaces.up F D.fld i.2 a) = D.stageCharacter₂ y i k a := Pat.los fun a => by
    filter_upwards [D.chrs_eq_delta_lim ok a, Pat.eventually_toFiniteTorus_eq S fun i => FixedFieldPlaces.up F D.fld i.2 (a i)] with i e h k
    rw [e, hχ _ _ _ _ h, FixedFieldPlaces.lim_eq]
  have h := (ch.and (ae (kr.and ((FixedFieldPlaces.placeToStage_lev D S).and (eventually_all.2 fun v : S.primes => FixedFieldPlaces.eventually_placeToStage_pl_eq_st D v))))).mono fun i h =>
    h.2.1.iso' (δ := D.stageCharacter₂ y i) (δ' := χ i) (Pat.supp 𝒮 i.2) h.2.2.2 h.2.2.1 h.1 𝒮 (sp i.2) (su.imp (congrFun · i.2) (.imp_right (congrFun · i.2)))
      rfl (ok.ring i.1).nil (D.isLev S i.2) (κ₀.ker F (R i.1) N i.2) rfl
  unfold Num.patchedOperatorEnd Num.patchedFlagComplex
  apply exists_of_patchingFunctor_iso l
  refine ⟨_, h, fun e comm => ⟨fun T le la' la c' c lim => ?_, fun v n k => ?_⟩⟩ <;> apply comm
  · exact ⟨_, cls_congr l (fun i => clsLin (κ i.2) (D.stageCharacter₂ y i) (ok.ring _).nil (D.isLev T i.2) (D.lev_mono S le _) (sp _)) ((cls_up D c').and (.of_forall c)) lim,
      ((ae (FixedFieldPlaces.placeToStage_lev D T)).and (cls_up D c')).mono fun i t e h => h.1 _ _ _ t.1 (D.isLev T _) (D.lev_mono S le _) t.2⟩
  · exact ⟨_, rfl, (ae ((FixedFieldPlaces.eventually_placeToStage_pl_eq_st D v).and (D.mem_lev S v))).mono fun i t e h => h.2 _ (mt t.2.1 n) _ k t.1⟩

theorem exists_lift [IsCoef p W] [∀ j, Module.Finite W (R j)] (st : ∀ j, IsSt p (R j)) (κ : Pat.KroneckerClassFamily E W) {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
    (δ : S.Tor (N + 1) →ₜ* Γ) (𝒮) (φ : ∀ i : StageIndex₂, Pat.StageRing W Γ i.1 →ₐ[W] R i.1) {f : ArtinAllFields.Pt (OO W) Γ A} (ef : ∀ a, f (Pat.lim W Γ a) = x fun i => φ i (a i))
    {χ : ∀ i : StageIndex₂, Fin (N + 1) → Pat.StageIdeles F i →* (R i.1)ˣ} (eχ : ∀ i k a, χ i k a = φ i (Pat.chr W δ i k a)) :
    ∃ L : ArtinAllFields.OperatorCalculus.Lift f (((Pat.real κ).ch δ).Y 𝒮) (pat x fun i => ordinaryComplex (F.side i.2) (S.st i.2) (χ i) (Pat.supp 𝒮 i.2)),
      (∀ T ≥ S, ∀ l, CyclicPatchedModules.IsLetter l → L.map (((Pat.real κ).ch δ).Z 𝒮 T l) = patchedMap x fun i => ordinaryZetaOperator _ _ _ _ (T.st i.2) (κ.ker F _ _ i.2) fun a => φ i (Pat.approx l i a)) ∧
      ∀ v ∉ S.primes, ∀ k, L.map (((Pat.real κ).ch δ).hecke 𝒮 v k) = patchedMap x fun i => ordinaryHeckeOperator _ _ _ _ (v.st i.2) k := by
  have := complete l
  have res : Function.Surjective ((residue A).comp f) := (residue_surjective.comp l.surj).forall.2 fun a => by
    choose w n using fun i : StageIndex₂ => exists_near W (st i.1) (a i)
    exact ⟨Pat.lim W Γ fun i => algebraMap W _ (w i), Ideal.Quotient.eq.2 ((FixedFieldPlaces.mem_max l st _).2 ⟨_, n, by simp only [ef, AlgHom.commutes, ← x.map_sub]; rfl⟩)⟩
  choose L hL z t using fun i : StageIndex₂ => Pat.Ex.exists_ordLift (φ := (φ i).toRingHom) (δ' := χ i) (F.side i.2) (Pat.isChar W δ i) (fun k a => eχ i k _) (Pat.isSupp_supp i.2 𝒮)
  obtain ⟨M, -, hM⟩ := Pat.Ex.exists_lift_patched_completedBaseChange (Pat.isLim W Γ) l res (ψ := fun i => (φ i).toRingHom) (fun a => (ef a).symm) L hL
  refine ⟨M, fun T le l hl => (hM _).trans (congrArg (patchedMap x) (funext fun i => ?_)), fun v n k => (hM _).trans (l.map_congr ?_)⟩
  · exact z i _ (κ.ker F _ _ i.2) (κ.ker F _ _ i.2) _ (S.st_mono T le _) (T.isLev_st _) (Pat.isKernel_ker κ i) (isKernel (κ F i.2) (st _).nil) (fun _ _ => (φ i).commutes _) ((Pat.approx_spec hl).cls i)
  · exact (Pat.StageUltrafilter₃.of_forall (P := fun i => v.st i.2 ∈ S.st i.2 ↔ v ∈ S.primes) fun _ => S.mem_st v).mono fun i e => t i _ (mt e.1 n) k

omit l in
theorem lift_iso {f : B →+* A} {Y Y' Y''} (M : ArtinAllFields.OperatorCalculus.Lift f Y Y') (e : Y' ≅ Y'') :
    ∃ L : ArtinAllFields.OperatorCalculus.Lift f Y Y'', ∀ (a : Y ⟶ Y) (b : Y' ⟶ Y') (c : End Y''), M.map a = b → b ≫ e.hom = e.hom ≫ c → L.map a = c := by
  refine ⟨⟨M.C, M.e ≪≫ e⟩, ?_⟩
  rintro a _ c rfl h
  exact e.inv_comp_eq.2 h

end ArtinAllFields.EF.Sh.StageRingComparison
