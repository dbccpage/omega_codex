import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Support.Main
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportsClosed
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂
open ArtinSoluble Gal RankInduction₂ Filter
open ArtinSoluble.L (PField)
open EveryFieldAutomorphy (Dom IntegerSubring₂ InV PrimeOutsideSet Pins IsPin)
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {O W C : Type} [CommRing O] [IsScal p O] [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {S : D.K.Lev}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [CharZero C] [IsAlgClosed C] [Algebra O C] {n : ℕ} {E 𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦]

theorem phi [Algebra (OO W) C] {𝔱 : ComplexChoices W D} (ov : Over C 𝔱) (deep : S.IsDeep) : ∃ E₀ : PField p, FiniteDimensional ℚ_[p] E₀ ∧
    ∀ E ≥ E₀, ∀ (B : Dom E) (P : EveryFieldAutomorphy.Sol D.K (2 * D.b) B) (π m J b₀), EveryFieldAutomorphy.IsSol S P → IsMarked π m → JetsOn C (𝔱.family (2 * D.b) 0 S J) (datOf π P) b₀ →
      ∀ b : B.Pt, (𝔱.V.Φ S (b.f π.w) (m · · b)).SupportContains (fun v => π.δ v) P b.f := by
  obtain ⟨E₀, fd, Z, _, _, ζ, j, a, i, fin, ha, hi, ai⟩ := CriticalSupport.exists_scalars 𝔱 ((algebraMap (OO W) C).comp (RankInduction₂.Fr.const W)) (algebraMap _ C) ov.j
  refine ⟨E₀, fd, fun E le B P π m J b₀ sol mk jets b => by_contra fun no => ?_⟩
  obtain ⟨U, _, _, _, c, y, w, un⟩ := CriticalSupport.exists_univ (2 * D.b) S fin
  have := (c.comp ζ).toAlgebra
  obtain ⟨ψ, Q, ψc, ψco, ne, H⟩ := CriticalSupport.to_dom un deep 𝔱.V mk sol b j ((Subring.inclusion (S := IntegerSubring₂ E₀) (T := IntegerSubring₂ E) fun _ h => ⟨le h.1, h.2⟩).comp i) hi no (Sh.top D.N 𝔱.𝔫.K)
  obtain ⟨G, k, Gc, Gco, mem⟩ := CriticalSupport.exists_pow_mem_family un deep 𝔱 j a ha H
  obtain ⟨R, f, lin, cen, ne⟩ := CriticalSupport.exists_jet C b₀ (pow_ne_zero k (mul_ne_zero (NeZero.ne (p : B)) ne))
  obtain ⟨_, _⟩ : ∃ _ : Algebra (OO W) R, IsScalarTower (OO W) C R := letI i := ((algebraMap C R).comp (algebraMap (OO W) C)).toAlgebra; ⟨i, .of_algebraMap_eq' rfl⟩
  obtain ⟨l, g, ker, e⟩ := jets R f lin cen
  have eq : f.comp ψ = g.toRingHom.comp G := by
    refine RingHom.ext (un.ext _ _ (fun x => ?_) (fun x => ?_) fun k => ?_)
    · change g (G (c x)) = f (ψ (c x))
      rw [Gc, ψc, lin, g.commutes, IsScalarTower.algebraMap_apply (OO W) C R]; exact congrArg _ (ai x)
    · have := IsArtinianRing.of_finite C R
      have : PComplete p B := .of_mem (IsLocalRing.maximalIdeal B) B.p_nonunit
      have zp (z : ℤ_[p] →+* B) : b₀.f.comp z = algebraMap _ _ := by
        rw [padicIntHom_unique (f := z), ← padicIntHom_unique (f := (algebraMap _ B).comp (EveryFieldAutomorphy.DomainFamilyAlgebra.zp E))]; exact RingHom.ext fun x => b₀.lin (EveryFieldAutomorphy.DomainFamilyAlgebra.zp E x)
      obtain ⟨q, mo, z⟩ := EveryFieldAutomorphy.DomainFamilyAlgebra.integral_iff.2 (b₀.le (ψ x))
      obtain ⟨n, h⟩ := (Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal (x := f (q.eval₂ (ψ.comp (c.comp ζ)) (ψ x)))).2 fun u =>
        (u.map R.r).ne_zero (by rw [cen, Polynomial.hom_eval₂, zp, z, map_zero])
      exact ⟨q.map ζ ^ n, (mo.map ζ).pow n, by rw [Polynomial.eval₂_pow, Polynomial.eval₂_map, ← h, Polynomial.hom_eval₂]; rfl⟩
    · rw [RingHom.comp_apply, ψco, CriticalSupport.CriticalCoordinate.map_dat, ← e]
      exact (((RingHom.sub_mem_ker_iff g).1 (ker (CriticalSupport.rel₀_le 𝔱 _ _ _ (Gco k)))).trans (CriticalSupport.CriticalCoordinate.map_dat g.toRingHom _ k)).symm
  have ev : f ∘ CriticalSupport.HeckeIndex.val (S := S) (datOf π P) = g.toRingHom ∘ CriticalSupport.HeckeIndex.val (uT _ _ _) := funext fun _ =>
    (RankInduction₂.Fr.map_rev f (P := datOf π P) (P' := (datOf π P).map f) (fun _ => rfl) _).trans (RankInduction₂.Fr.map_rev g.toRingHom (P := uT _ _ _) (fun _ => by rw [← e]; rfl) _).symm
  have z : g.toRingHom _ = 0 := ker (mem J l)
  rw [map_pow, map_mul, map_natCast, MvPolynomial.eval₂_comp_left] at z ne
  exact ne (by rwa [eq, ev])

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂
