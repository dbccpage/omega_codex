import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.AbelianCharacters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedCharacter.DegreeOneExtensions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedCharacter.ArtinIsobaricSum
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.CyclicStepCharacters
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

theorem iso_N {x : LocalCorrespondence.LF} {n : ℕ} {V U : WD x n} (h : V.Iso U) (h0 : V.N = 0) : U.N = 0 := by
  obtain ⟨X, hN, -⟩ := h
  rw [h0, Matrix.mul_zero] at hN
  calc U.N = U.N * ((X : Matrix (Fin n) (Fin n) ℂ) * ((X⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) := by
        rw [Units.mul_inv, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, hN, Matrix.zero_mul]

theorem iso_tr {x : LocalCorrespondence.LF} {n : ℕ} {V U : WD x n} (h : V.Iso U) : U.tr = V.tr := by
  obtain ⟨X, -, hX⟩ := h
  funext w
  exact ArtinGaloisProofs.InducedCharacterIsobaricSum.tr_conj X.isUnit (hX w)

theorem iso_cast_N {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (V : WD x n) (U : WD x m) (hi : (h ▸ V : WD x m).Iso U)
    (h0 : V.N = 0) : U.N = 0 ∧ U.tr = V.tr := by
  subst h
  exact ⟨iso_N hi h0, iso_tr hi⟩

theorem iso_cast_tr {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (V : WD x n) (U : WD x m) (hi : (h ▸ V : WD x m).Iso U) :
    U.tr = V.tr := by
  subst h
  exact iso_tr hi

theorem sum_N {x : LocalCorrespondence.LF} {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {z : ι → ℂ} {U : WD x n}
    (h : WD.IsSum V z U) (h0 : ∀ i, (V i).N = 0) : U.N = 0 := by
  obtain ⟨-, j, hs, hj⟩ := h
  have hk : (⊤ : Submodule ℂ (Fin n → ℂ)) ≤ LinearMap.ker U.N.mulVecLin := by
    rw [← hs]
    refine iSup_le fun i => LinearMap.range_le_ker_iff.2 ?_
    rw [← Matrix.mulVecLin_mul, (hj i).1, h0 i, Matrix.mul_zero, Matrix.mulVecLin_zero]
  refine Matrix.toLin'.injective ?_
  rw [map_zero]
  exact LinearMap.ext fun z => hk (Submodule.mem_top : z ∈ ⊤)

section fam
variable {F : Type} [Field F] [NumberField F]

theorem trace_eq_of_family_iso₂ {φ ψ : Fam F} (h : IsLocallyIsomorphicFamily φ ψ) (v : RamanujanSelberg.Pl F) : (ψ.fin v).tr = (φ.fin v).tr :=
  iso_cast_tr h.2.1 _ _ (h.2.2 v)

theorem family_iso_sameSemisimplification {φ ψ : Fam F} (h : IsLocallyIsomorphicFamily φ ψ) : SameSemisimplification φ ψ :=
  ⟨fun v => (trace_eq_of_family_iso₂ h v).symm, h.1⟩

end fam

theorem ofArtin_of_family_iso {F : DworkFamily.St.Fld} [NumberField F] {n : ℕ} {ρ : DworkFamily.St.AbsGaloisRat → GL (Fin n) ℂ} {A B : Fam F}
    (hA : OfArtin F ρ A) (h : IsLocallyIsomorphicFamily A B) : OfArtin F ρ B := by
  obtain ⟨hn, hf, hr, hc⟩ := hA
  obtain ⟨⟨hre, hco⟩, hAB, hv⟩ := h
  refine ⟨hAB.symm.trans hn, fun v i hi => ?_, fun w hw c j hcF hjc hjw => ?_, fun w hw => ?_⟩
  · obtain ⟨h0, htr⟩ := iso_cast_N hAB _ _ (hv v) (hf v i hi).1
    exact ⟨h0, fun w g hg => by rw [htr]; exact (hf v i hi).2 w g hg⟩
  · rw [← hre]; exact hr w hw c j hcF hjc hjw
  · rw [← hco, hc w hw]

section deg1
variable {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]

theorem algebraMap_bijective_of_finrank_one (h1 : Module.finrank A B = 1) : Function.Bijective (algebraMap A B) :=
  ⟨(algebraMap A B).injective, fun b => by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : B) one_ne_zero).1 h1 b
    exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]⟩⟩

theorem comap_inj1 (h1 : Module.finrank A B = 1) {x y : InfinitePlace B}
    (h : x.comap (algebraMap A B) = y.comap (algebraMap A B)) : x = y := by
  refine InfinitePlace.ext _ _ fun b => ?_
  obtain ⟨a, rfl⟩ := (algebraMap_bijective_of_finrank_one h1).2 b
  rw [← InfinitePlace.comap_apply, ← InfinitePlace.comap_apply, h]

theorem comap_isReal_iff_of_finrank_one (h1 : Module.finrank A B = 1) (w : InfinitePlace B) :
    (w.comap (algebraMap A B)).IsReal ↔ w.IsReal := by
  have e : (RingEquiv.ofBijective (algebraMap A B) (algebraMap_bijective_of_finrank_one h1) : A →+* B) = algebraMap A B := RingHom.ext fun _ => rfl
  rw [← InfinitePlace.isReal_comap_iff (RingEquiv.ofBijective (algebraMap A B) (algebraMap_bijective_of_finrank_one h1)), e]

theorem comap_isComplex_of_finrank_one (h1 : Module.finrank A B = 1) (w : InfinitePlace B) (hw : w.IsComplex) :
    (w.comap (algebraMap A B)).IsComplex :=
  InfinitePlace.not_isReal_iff_isComplex.1 fun h => InfinitePlace.not_isReal_iff_isComplex.2 hw ((comap_isReal_iff_of_finrank_one h1 w).1 h)

omit [NumberField A] [NumberField B] in
theorem orient_orient (v : InfinitePlace A) (w : InfinitePlace B) (P : Multiset (ℤ × ℂ)) :
    orient v w (orient v w P) = P := by
  unfold orient; split_ifs <;> simp [Multiset.map_map, Function.comp_def]

omit [NumberField A] [NumberField B] in
theorem orient_sum {ι : Type} [Fintype ι] (v : InfinitePlace A) (w : InfinitePlace B) (P : ι → Multiset (ℤ × ℂ)) :
    orient v w (∑ i, P i) = ∑ i, orient v w (P i) := by
  unfold orient; split_ifs
  · rfl
  · exact map_sum (Multiset.mapAddMonoidHom fun a : ℤ × ℂ => (-a.1, a.2)) P Finset.univ

theorem sum_one (h1 : Module.finrank A B = 1) {M : Type} [AddCommMonoid M] (w : InfinitePlace B)
    {_ : Fintype {x : InfinitePlace B // x.comap (algebraMap A B) = w.comap (algebraMap A B)}}
    (f : {x : InfinitePlace B // x.comap (algebraMap A B) = w.comap (algebraMap A B)} → M) :
    ∑ x, f x = f ⟨w, rfl⟩ := by
  haveI : Subsingleton {x : InfinitePlace B // x.comap (algebraMap A B) = w.comap (algebraMap A B)} :=
    ⟨fun x y => Subtype.ext (comap_inj1 h1 (x.2.trans y.2.symm))⟩
  exact Fintype.sum_subsingleton f ⟨w, rfl⟩

def IsFamilyRestriction (φ : Fam A) (φ' : Fam B) : Prop :=
  (∀ (w : RamanujanSelberg.Pl B) (e : LocalCorrespondence.Ext (lf (w.under (𝓞 A))) (lf w)), e.Over → ∀ b a, e.Im b a →
    (φ'.fin w).tr b = (φ.fin (w.under (𝓞 A))).tr a) ∧
  (∀ (w : InfinitePlace B) (hw : w.IsReal) (hv : (w.comap (algebraMap A B)).IsReal), φ'.re w hw = φ.re (w.comap (algebraMap A B)) hv) ∧
  ∀ (w : InfinitePlace B) (hw : w.IsComplex) (hv : (w.comap (algebraMap A B)).IsComplex),
    φ'.co w hw = orient (w.comap (algebraMap A B)) w (φ.co (w.comap (algebraMap A B)) hv)

theorem trace_relation_of_restriction {φ : Fam A} {φ' : Fam B} (h : Res φ φ') : IsFamilyRestriction φ φ' := by
  obtain ⟨hn, hf, hre, -, hco⟩ := h
  exact ⟨fun w e he b a hab => ArtinGaloisProofs.InducedCharacterIsobaricSum.res_local e _ _ hn (hf w e he) b a hab, hre, hco⟩

theorem trace_relation_of_induction (hD : ArtinGalois.AbelianUnramifiedComparison.Deg) (h1 : Module.finrank A B = 1) {φ' : Fam B} {φ : Fam A} (h : Ind φ' φ) :
    IsFamilyRestriction φ φ' := by
  refine ⟨fun w e he b a hab => (ArtinGaloisProofs.InducedCharacterIsobaricSum.ind_tr hD h1 h w e he b a hab).symm, fun w hw hv => ?_,
    fun w hw hv => ?_⟩
  · have e := h.2.1 _ hv
    rw [sum_one h1 w] at e
    exact (e.trans (dif_pos hw)).symm
  · have e := h.2.2 _ hv
    rw [sum_one h1 w] at e
    rw [e.trans (dif_pos hw), orient_orient]

theorem trace_relation_sum {ι : Type} [Fintype ι] {φ : Fam A} {φ' : Fam B} {ψ : ι → Fam A} {ψ' : ι → Fam B}
    (h : ∀ i, IsFamilyRestriction (ψ i) (ψ' i))
    (h1 : ∀ v, (φ.fin v).tr = ∑ i, ((ψ i).fin v).tr) (h2 : ∀ w hw, φ.re w hw = ∑ i, (ψ i).re w hw)
    (h3 : ∀ w hw, φ.co w hw = ∑ i, (ψ i).co w hw)
    (h1' : ∀ v, (φ'.fin v).tr = ∑ i, ((ψ' i).fin v).tr) (h2' : ∀ w hw, φ'.re w hw = ∑ i, (ψ' i).re w hw)
    (h3' : ∀ w hw, φ'.co w hw = ∑ i, (ψ' i).co w hw) : IsFamilyRestriction φ φ' := by
  refine ⟨fun w e he b a hab => ?_, fun w hw hv => ?_, fun w hw hv => ?_⟩
  · rw [h1', h1, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (h i).1 w e he b a hab
  · rw [h2', h2]
    exact Finset.sum_congr rfl fun i _ => (h i).2.1 w hw hv
  · rw [h3', h3, orient_sum]
    exact Finset.sum_congr rfl fun i _ => (h i).2.2 w hw hv

theorem sameSemisimplification_above (hL : LocalCorrespondence.LLC) (h1 : Module.finrank A B = 1) {φ ψ : Fam A} {φ' ψ' : Fam B} (hφ : IsFamilyRestriction φ φ')
    (hψ : IsFamilyRestriction ψ ψ') (h : SameSemisimplification φ ψ) : SameSemisimplification φ' ψ' := by
  refine ⟨fun w => ?_, funext fun w => funext fun hw => ?_, funext fun w => funext fun hw => ?_⟩
  · obtain ⟨e, he⟩ := hL.2.1.2.2 A B w
    funext b
    obtain ⟨a, ha, -⟩ := hL.2.1.2.1 _ _ e b
    rw [hφ.1 w e he b a ha, hψ.1 w e he b a ha, h.1]
  · have hv := InfinitePlace.IsReal.comap (algebraMap A B) hw
    rw [hφ.2.1 w hw hv, hψ.2.1 w hw hv, h.2.1]
  · have hv := comap_isComplex_of_finrank_one h1 w hw
    rw [hφ.2.2 w hw hv, hψ.2.2 w hw hv, h.2.2]

theorem sameSemisimplification_below (hD : ArtinGalois.AbelianUnramifiedComparison.Deg) (h1 : Module.finrank A B = 1) {φ ψ : Fam A} {φ' : Fam B} (hφ : IsFamilyRestriction φ φ')
    (hψ : IsFamilyRestriction ψ φ') : SameSemisimplification φ ψ := by
  refine ⟨fun v => ?_, funext fun v => funext fun hv => ?_, funext fun v => funext fun hv => ?_⟩
  · obtain ⟨w, rfl⟩ := ArtinGaloisProofs.InducedCharacterIsobaricSum.over_surj (F := A) (K := B) h1 v
    obtain ⟨e, he, hd, hq, -⟩ := ArtinGaloisProofs.InducedCharacterIsobaricSum.over_one hD h1 w
    funext a
    obtain ⟨b, hb⟩ := ArtinGaloisProofs.InducedCharacterIsobaricSum.im_surj e hd hq a
    rw [← hφ.1 w e he b a hb, ← hψ.1 w e he b a hb]
  · obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (k := A) (K := B) v
    have hw := (comap_isReal_iff_of_finrank_one h1 w).1 hv
    rw [← hφ.2.1 w hw hv, ← hψ.2.1 w hw hv]
  · obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (k := A) (K := B) v
    have hw : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 fun h =>
      InfinitePlace.not_isReal_iff_isComplex.2 hv ((comap_isReal_iff_of_finrank_one h1 w).2 h)
    have e1 := hφ.2.2 w hw hv
    have e2 := hψ.2.2 w hw hv
    have e3 := congrArg (orient (w.comap (algebraMap A B)) w) (e1.symm.trans e2)
    rwa [orient_orient, orient_orient] at e3

end deg1

theorem family_iso_of_sameSemisimplification (h21 : SmallIsoOfTraceEq) {F : Type} [Field F] [NumberField F] {φ ψ : Fam F} (hs : SameSemisimplification φ ψ) (hφ : Small φ)
    (hψ : Small ψ) : IsLocallyIsomorphicFamily φ ψ :=
  ⟨hs.2, ArtinGaloisProofs.InducedCharacterIsobaricSum.n_eq hs.1, fun v => ArtinGaloisProofs.InducedCharacterIsobaricSum.iso_of h21 _ _ _ (hφ.1 v) (hψ.1 v) (hs.1 v)⟩

end ArtinGaloisProofs.CyclicStepCharacters
