import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicHeckeCharacters.PrincipalIdele
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.NormParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.ArchimedeanCharacters
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace ArtinGaloisProofs.RankOneValueAtP
open ArtinGalois.Fam.F8B_hk2 ArtinGalois.AutZ

variable {K : DworkFamily.St.Fld} [NumberField K]

omit [NumberField K] in
theorem conj_conj (φ : K →+* ℂ) : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) = φ := by
  ext x; simp

theorem par_eq (hCP : CenParC) {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hk : IsUnitaryHeckeCharacter₆ c) {χ : RamanujanSelberg.G K 1 → ℂ}
    (hcs : ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan χ, Cen ψ c) {w : InfinitePlace K} {hw : w.IsComplex} {q : ℤ × ℂ}
    (hP : ArtinGalois.Aut.HasComplexLocalParameter w hw χ {q}) (z : ℂˣ) : (c (uC w hw z) : ℂ) = AutomorphicRepresentationsGL.chC q.1 q.2 z := by
  obtain ⟨q', hq, hq'⟩ := ArtinGaloisProofs.F8B_hk2.typeOf hCP hk hcs hP
  rw [hq' z, ← Multiset.singleton_inj.1 hq]

theorem s_conj [IsTotallyComplex K] (hCP : CenParC) {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hk : IsUnitaryHeckeCharacter₆ c) {χ : RamanujanSelberg.G K 1 → ℂ}
    (hcs : ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan χ, Cen ψ c) (s : (K →+* ℂ) → ℤ)
    (hpar : ∀ e, ArtinGalois.Fam.HasEmbeddingParameter e χ {(2 * s e, 0)}) (e : K →+* ℂ) :
    s (ComplexEmbedding.conjugate e) = - s e := by
  set w := InfinitePlace.mk e
  have hw : w.IsComplex := IsTotallyComplex.isComplex w
  have key : ∀ a b : ℤ, ArtinGalois.Aut.HasComplexLocalParameter w hw χ {(2 * a, 0)} → ArtinGalois.Aut.HasComplexLocalParameter w hw χ {(-(2 * b), 0)} → b = -a := by
    intro a b ha hb
    have h := ArtinGaloisProofs.e_comp.complexCharacter_parameter_injective (p := (2 * a, (0 : ℂ))) (q := (-(2 * b), (0 : ℂ))) fun z hz => by
      have h1 := par_eq hCP hk hcs ha (Units.mk0 z hz)
      have h2 := par_eq hCP hk hcs hb (Units.mk0 z hz)
      simp only [Units.val_mk0] at h1 h2
      exact h1.symm.trans h2
    have h3 := congrArg Prod.fst h
    simp only at h3
    omega
  have flip : ∀ t : ℤ, ({(t, (0 : ℂ))} : Multiset (ℤ × ℂ)).map (fun x => (-x.1, x.2)) = {(-t, 0)} :=
    fun t => by simp
  rcases InfinitePlace.embedding_mk_eq e with h | h
  · have ha := ((hpar e) w hw).1 h.symm
    have hb := ((hpar (ComplexEmbedding.conjugate e)) w hw).2 (by rw [h])
    rw [flip] at hb
    exact key _ _ ha hb
  · have ha := ((hpar (ComplexEmbedding.conjugate e)) w hw).1 h.symm
    have hb := ((hpar e) w hw).2 (by rw [h, conj_conj])
    rw [flip] at hb
    have h4 := key _ _ ha hb
    omega

theorem hcC_of [IsTotallyComplex K] (hCP : CenParC) {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hk : IsUnitaryHeckeCharacter₆ c) {χ : RamanujanSelberg.G K 1 → ℂ}
    (hcs : ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan χ, Cen ψ c) (s : (K →+* ℂ) → ℤ)
    (hpar : ∀ e, ArtinGalois.Fam.HasEmbeddingParameter e χ {(2 * s e, 0)}) (w : InfinitePlace K) (hw : w.IsComplex) (z : ℂˣ) :
    (c (uC w hw z) : ℂ) = AutomorphicRepresentationsGL.chC (2 * s w.embedding) 0 z :=
  par_eq hCP hk hcs (((hpar w.embedding) w hw).1 rfl) z

omit [NumberField K] in
theorem emb_ne {w : InfinitePlace K} (hw : w.IsComplex) :
    w.embedding ≠ ComplexEmbedding.conjugate w.embedding := fun h =>
  (InfinitePlace.not_isReal_iff_isComplex.2 hw) (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 h.symm))

theorem fiber (w : InfinitePlace K) :
    Finset.univ.filter (fun e : K →+* ℂ => InfinitePlace.mk e = w) =
      {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  rw [show (InfinitePlace.mk e = w) ↔ InfinitePlace.mk e = InfinitePlace.mk w.embedding by
    rw [InfinitePlace.mk_embedding], InfinitePlace.mk_eq_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right; rw [← h, conj_conj]
  · rintro (h | h)
    · exact Or.inl h
    · right; rw [h, conj_conj]

theorem prod_emb [IsTotallyComplex K] (f : (K →+* ℂ) → ℂ) :
    ∏ e, f e = ∏ w : InfinitePlace K, (f w.embedding * f (ComplexEmbedding.conjugate w.embedding)) := by
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk f]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [fiber w, Finset.prod_pair (emb_ne (IsTotallyComplex.isComplex w))]

theorem inf_prod [IsTotallyComplex K] (hCP : CenParC) {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hk : IsUnitaryHeckeCharacter₆ c) {χ : RamanujanSelberg.G K 1 → ℂ}
    (hcs : ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan χ, Cen ψ c) (s : (K →+* ℂ) → ℤ)
    (hpar : ∀ e, ArtinGalois.Fam.HasEmbeddingParameter e χ {(2 * s e, 0)}) (x : Kˣ) :
    (c (ofInf (Units.map (algebraMap K (InfiniteAdeles₂ K)).toMonoidHom x)) : ℂ) = ∏ e : K →+* ℂ, (e (x : K)) ^ (s e) := by
  have htc : ∀ w : InfinitePlace K, w.IsComplex := fun w => IsTotallyComplex.isComplex w
  rw [ArtinGaloisProofs.HeckeCharacterAlgebraicity.c_ofInf c htc (fun w => s w.embedding) (hcC_of hCP hk hcs s hpar) x, prod_emb]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hz : w.embedding (x : K) ≠ 0 := (map_ne_zero _).2 x.ne_zero
  rw [ArtinGaloisProofs.HeckeCharacterAlgebraicity.chC_eq_div_conj_zpow _ hz, s_conj hCP hk hcs s hpar, zpow_neg, div_zpow, div_eq_mul_inv,
    ComplexEmbedding.conjugate_coe_eq]

end ArtinGaloisProofs.RankOneValueAtP
