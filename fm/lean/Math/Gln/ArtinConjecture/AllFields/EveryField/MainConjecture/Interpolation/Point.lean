import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Integers
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.PointAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Coefficients
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitDefs
noncomputable section
namespace ArtinAllFields.EF.MC.Interpolation₂
open ArtinSoluble ArtinSoluble.CA IsLocalRing
open Pat (OO ultraLimitHom)
variable {p : ℕ} [Fact p.Prime] {W A R I : Type} [CommRing W] [IsScal p W] [Ints p W] [CommRing A] [IsCNL A] [IsDomain A] [Algebra ℤ_[p] A]
  [CommRing R] [IsCNL R] [IsDomain R] [PComplete p R] [Algebra (OO W) R] (φ : A →+* R) [IsLocalHom φ]
  {O₀ : I → Type} [∀ a, CommRing (O₀ a)] [∀ a, IsDomain (O₀ a)] [∀ a, IsCNL (O₀ a)] [∀ a, Algebra ℤ_[p] (O₀ a)] [∀ a, Module.Finite ℤ_[p] (O₀ a)]
  (z : ∀ a, A →ₐ[ℤ_[p]] O₀ a) [∀ a, IsLocalHom (z a)]

variable (p) in
theorem PointDensity.facts (O : Type) [CommRing O] [IsCNL O] [Ints p O] :
    ∃ (_ : IsCNL (OO O)) (_ : IsDomain (OO O)), IsDiscreteValuationRing (OO O) ∧ ¬ IsUnit (p : OO O) ∧ (p : OO O) ≠ 0 := by
  have := Ints.isDomain p O; have := Ints.isDiscreteValuationRing_integers₂ p O; have := Ints.charZero p O
  have := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective O (UltraRing O))
  have := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective (UltraRing O) (UltraRing (UltraRing O)))
  have m := map_nonunit (algebraMap _ (UltraRing (UltraRing O))) _ (map_nonunit (algebraMap O (UltraRing O)) _ (Ints.p_mem p O))
  rw [map_natCast, map_natCast] at m
  exact ⟨({} : IsCNL (UltraRing (UltraRing O))), inferInstanceAs (IsDomain (UltraRing (UltraRing O))),
    inferInstanceAs (IsDiscreteValuationRing (UltraRing (UltraRing O))), m, NeZero.ne (p : UltraRing (UltraRing O))⟩

open scoped PointDensity in
theorem exists_point (resA : ∀ x : A, ∃ c : ℤ, x - c ∈ maximalIdeal A) (res : ∀ r : R, ∃ c : OO W, r - algebraMap _ R c ∈ maximalIdeal R)
    (rad : ((maximalIdeal A).map φ).radical = maximalIdeal R) (dim : ringKrullDim R = ringKrullDim A) (flat : ∀ a, (p : O₀ a) ≠ 0)
    (dense : ∀ x ≠ 0, ∃ a, z a x ≠ 0) {q : Polynomial A} (hq : q.Monic) {r : R} (ne : r ≠ 0) :
    ∃ (a : I) (O O' : Type) (_ : CommRing O) (_ : IsCNL O) (_ : PComplete p O) (_ : Ints p O) (_ : CommRing O') (_ : IsCNL O') (_ : IsDomain O')
      (f : W →+* O) (i : O₀ a →+* O) (u : OO O →+* O') (y : R →+* O'), IsLocalHom f ∧ IsLocalHom i ∧ IsLocalHom u ∧ IsLocalHom y ∧
      (Ints.e (p := p)).comp f = Ints.e ∧ (q.map (i.comp (z a).toRingHom)).Splits ∧ Function.Injective u ∧ y r ≠ 0 ∧
      (∀ x, y (φ x) = u (ultraLimitHom O fun _ => i (z a x))) ∧ ∀ c, y (algebraMap _ R (ultraLimitHom W c)) = u (ultraLimitHom O (f ∘ c)) := by
  obtain ⟨_, _, _, pV, p0⟩ := PointDensity.facts p W
  have : Algebra ℤ_[p] (OO W) := (((ultraLimitHom W).comp (Pi.constRingHom _ _)).comp (padicIntHom p W)).toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective ℤ_[p] (OO W)).2 (PointDensity.injective_of_dvr_of_natCast_ne_zero PadicInt.p_nonunit p0 _)
  obtain ⟨n, α, su⟩ := PointDensity.exists_onto p resA
  obtain ⟨κ, ι, big⟩ := PointDensity.exists_big (Fin n) pV p0
  obtain ⟨a, w, w0, H⟩ := big.point su (algebraMap _ R) φ z res rad dim dense ne
  obtain ⟨Q, m, emb⟩ := PointDensity.exists_emb (flat a) (hq.map (z a).toRingHom) w0
  obtain ⟨O, _, cO, pO, iO, f, lf, he, sp⟩ := Ints.exists_splits (p := p) (m.map (padicIntHom p W))
  rw [Polynomial.map_map] at sp
  obtain ⟨g, hg⟩ : ∃ g : OO W →+* OO O, ∀ c, g (ultraLimitHom W c) = ultraLimitHom O (f ∘ c) := ⟨UltraRing.map (UltraRing.map f), fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : O →+* OO O, ∀ x, c x = ultraLimitHom O fun _ => x := ⟨(ultraLimitHom O).comp (Pi.constRingHom _ _), fun _ => rfl⟩
  obtain ⟨_, _, -, pT, t0⟩ := PointDensity.facts p O
  have := Ints.isDomain p O; have := Ints.isDiscreteValuationRing_integers₂ p O
  let := (f.comp (padicIntHom p W)).toAlgebra
  let := (c.comp (algebraMap ℤ_[p] O)).toAlgebra
  have loc {T : Type} [CommRing T] (n : ¬ IsUnit (p : T)) (j : O₀ a →+* T) : IsLocalHom j :=
    ⟨fun x u => by_contra fun m => (PointDensity.dvd_pow p j m).elim fun k d => n (isUnit_of_dvd_unit d (u.pow k))⟩
  obtain ⟨i, sp, k⟩ := emb O (OO O) ⟨c, fun _ => rfl⟩ ⟨g, PointDensity.padicInt_ringHom_ext_of_mem_maximalIdeal₂ pT (g.comp (algebraMap _ _)) _⟩ t0 (PointDensity.injective_of_dvr_of_natCast_ne_zero (Ints.p_mem p O) t0 c) (PointDensity.injective_of_dvr_of_natCast_ne_zero pV t0 g) sp
  rw [Polynomial.map_map] at sp
  obtain ⟨O', _, cO', dO', u, y, lu, ly, inj, yr, e1, e2⟩ := H _ _ _ (loc pT _) k
  exact ⟨a, O, O', _, cO, pO, iO, _, cO', dO', f, i.toRingHom, u, y, lf, loc (Ints.p_mem p O) _, lu, ly, he, sp, inj, yr,
    fun x => (e1 x).trans (congrArg u (hc _)), fun x => (e2 _).trans (congrArg u (hg x))⟩

end ArtinAllFields.EF.MC.Interpolation₂
