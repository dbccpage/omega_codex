import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CompletedRepresentations
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Slopes.PowersInOpenSubgroup
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeries.AlgebraicIsConstant
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
set_option autoImplicit false
open IsLocalRing Polynomial
noncomputable section
namespace ArtinGaloisProofs.CharpolyRevPullback

theorem pow_p_pow_sub_one_mem {p : ℕ} {A : Type} [CommRing A] (J : Ideal A) (hp : (p : A) ∈ J) (u : A)
    (hu : u - 1 ∈ J) : ∀ n, u ^ p ^ n - 1 ∈ J ^ (n + 1)
  | 0 => by simpa using hu
  | n + 1 => by
    have ih := pow_p_pow_sub_one_mem J hp u hu n
    rw [pow_succ p n, pow_mul, ← geom_sum_mul (u ^ p ^ n) p, pow_succ' J]
    refine Ideal.mul_mem_mul ?_ ih
    have h1 : u ^ p ^ n - 1 ∈ J := Ideal.pow_le_self (Nat.succ_ne_zero n) ih
    rw [← Ideal.Quotient.eq_zero_iff_mem] at h1 hp ⊢
    rw [map_sub, map_one, sub_eq_zero] at h1
    rw [map_natCast] at hp
    simp [h1, hp]

theorem exists_univ {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [ArtinGalois.ReciprocityTheoremAssembly.IsO p O] (m : ℕ) :
    ∃ θ : Multiplicative (Fin m → ℤ_[p]) →* (MvPowerSeries (Fin m) O)ˣ, ArtinGalois.ReciprocityTheoremAssembly.IsUniv θ := by
  let Φ := ArtinSoluble.Iwasawa.coords ℤ_[p] (ContinuousMulEquiv.refl (Multiplicative (Fin m → ℤ_[p])))
  let f : ArtinSoluble.Iwasawa ℤ_[p] (Multiplicative (Fin m → ℤ_[p])) →+* MvPowerSeries (Fin m) O :=
    (MvPowerSeries.map (algebraMap ℤ_[p] O)).comp Φ.toAlgHom.toRingHom
  let θ : Multiplicative (Fin m → ℤ_[p]) →* (MvPowerSeries (Fin m) O)ˣ :=
    (Units.map f.toMonoidHom).comp (ArtinSoluble.Iwasawa.univChar ℤ_[p] _)
  have hθ : ∀ x, (θ x : MvPowerSeries (Fin m) O) =
      MvPowerSeries.map (algebraMap ℤ_[p] O) (Φ (ArtinSoluble.Iwasawa.of ℤ_[p] x)) := fun x => by
    simp [θ, f]
  have := ArtinGaloisProofs.PadicCharacterResidue.res_charP p O
  have hp : (p : O) ∈ maximalIdeal O := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  refine ⟨θ, fun i => ?_, fun x n => ⟨_, rfl, ?_⟩⟩
  · rw [hθ]
    have h := ArtinSoluble.Iwasawa.coords_of_basis (A := ℤ_[p])
      (ContinuousMulEquiv.refl (Multiplicative (Fin m → ℤ_[p]))) i
    simp only [Φ]
    have hs : ∀ x, (ContinuousMulEquiv.refl (Multiplicative (Fin m → ℤ_[p]))).symm x = x := fun _ => rfl
    rw [hs] at h
    rw [h, map_add, map_one, MvPowerSeries.map_X]
  · rw [ringJacobson_eq_maximalIdeal, map_pow, Units.val_pow_eq_pow_val]
    have h1 : MvPowerSeries.constantCoeff (θ x : MvPowerSeries (Fin m) O) = 1 := by
      rw [hθ, MvPowerSeries.constantCoeff_map, ArtinSoluble.Iwasawa.constantCoeff_coords]
      simp
    refine Ideal.pow_le_pow_right n.le_succ (pow_p_pow_sub_one_mem _ ?_ _ ?_ n)
    · rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, map_natCast]
      exact hp
    · rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, map_sub, h1]
      simp

theorem isLocalHom_mvPowerSeries_algHom {O : Type} [CommRing O] [IsLocalRing O] {ι κ : Type}
    (s : MvPowerSeries ι O →ₐ[O] MvPowerSeries κ O) : IsLocalHom s.toRingHom := by
  refine ⟨fun x hx => ?_⟩
  have hx : IsUnit (MvPowerSeries.constantCoeff (s x)) :=
    MvPowerSeries.isUnit_iff_constantCoeff.1 (by simpa using hx)
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  by_contra hc
  let c := MvPowerSeries.constantCoeff (s x)
  have hu : IsUnit (x - algebraMap O _ c) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, MvPowerSeries.algebraMap_apply]
    simp only [MvPowerSeries.constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply]
    by_contra h
    have h2 := (maximalIdeal O).sub_mem ((mem_maximalIdeal _).2 hc) ((mem_maximalIdeal _).2 h)
    rw [sub_sub_cancel] at h2
    exact (mem_maximalIdeal _).1 h2 hx
  have h := MvPowerSeries.isUnit_iff_constantCoeff.1 (hu.map s)
  rw [map_sub, AlgHom.commutes, map_sub, MvPowerSeries.algebraMap_apply] at h
  simp [c] at h

theorem local_of_comm {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing A'] [IsLocalRing B'] [Algebra A B] [Algebra A' B']
    [Module.Finite A B] [Module.Finite A' B'] (s : A' →+* A) [IsLocalHom s] (b : B' →+* B)
    (hb : ∀ a, b (algebraMap A' B' a) = algebraMap A B (s a)) : IsLocalHom b := by
  let Q : Ideal B' := (maximalIdeal B).comap b
  have hQ : Q.comap (algebraMap A' B') = maximalIdeal A' := by
    rw [show Q.comap (algebraMap A' B') = ((maximalIdeal B).comap (algebraMap A B)).comap s from
      Ideal.ext fun a => by simp [Q, hb]]
    have h1 : ((maximalIdeal B).comap (algebraMap A B)).IsMaximal :=
      CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
    rw [eq_maximalIdeal h1]
    ext a
    simp [mem_maximalIdeal, mem_nonunits_iff]
  have hm : Q.IsMaximal :=
    CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A') Q (by rw [hQ]; infer_instance)
  refine ⟨fun x hx => ?_⟩
  by_contra h
  have hx' : x ∈ Q := by rw [eq_maximalIdeal hm]; exact (mem_maximalIdeal _).2 h
  exact (mem_maximalIdeal _).1 hx' hx

section roots
variable {L : Type} [Field L]

def pr (s : Multiset L) : L[X] := (s.map fun a => 1 - C a * X).prod

theorem natDegree_le_and_reflect_eq_prod_X_sub_C (s : Multiset L) : (pr s).natDegree ≤ s.card ∧
    reflect s.card (pr s) = (s.map fun a => X - C a).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [pr]
  | cons a s ih =>
    have h1 : (1 - C a * X : L[X]).natDegree ≤ 1 := by compute_degree
    have e : reflect 1 (1 - C a * X : L[X]) = X - C a := by
      ext n
      rcases n with _ | _ | n <;> simp [coeff_X, coeff_C]
    have hp : pr (a ::ₘ s) = (1 - C a * X) * pr s := by simp [pr]
    rw [hp, Multiset.card_cons, Nat.add_comm s.card 1]
    refine ⟨natDegree_mul_le.trans (add_le_add h1 ih.1), ?_⟩
    rw [reflect_mul _ _ h1 ih.1, e, ih.2, Multiset.map_cons, Multiset.prod_cons]

theorem multiset_eq_of_reverseProd_eq {s t : Multiset L} (hc : s.card = t.card) (h : pr s = pr t) : s = t := by
  rw [← roots_multiset_prod_X_sub_C s, ← roots_multiset_prod_X_sub_C t, ← (natDegree_le_and_reflect_eq_prod_X_sub_C s).2, ← (natDegree_le_and_reflect_eq_prod_X_sub_C t).2, hc, h]

theorem charpolyRev_eq [IsAlgClosed L] {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n L) :
    M.charpolyRev = pr M.charpoly.roots ∧ M.charpoly.roots.card = Fintype.card n := by
  have hs : M.charpoly.Splits := IsAlgClosed.splits _
  have hc : M.charpoly.roots.card = Fintype.card n := by
    rw [← hs.natDegree_eq_card_roots, M.charpoly_natDegree_eq_dim]
  refine ⟨?_, hc⟩
  rw [← Matrix.reverse_charpoly, Polynomial.reverse, M.charpoly_natDegree_eq_dim]
  conv_lhs => rw [hs.eq_prod_roots_of_monic M.charpoly_monic, ← (natDegree_le_and_reflect_eq_prod_X_sub_C _).2, ← hc, reflect_reflect]

theorem charpolyRev_pow [IsAlgClosed L] {n : Type} [Fintype n] [DecidableEq n] {N : ℕ} (hN : Fintype.card n = N)
    (M : Matrix n n L) (α : Fin N → L) (h : M.charpolyRev = ∏ i, (1 - C (α i) * X)) (e : ℕ) :
    (M ^ e).charpolyRev = ∏ i, (1 - C (α i ^ e) * X) := by
  have hp : ∀ β : Fin N → L, ∏ i, (1 - C (β i) * X) = pr (Finset.univ.val.map β) := fun β => by
    rw [pr, Multiset.map_map]; rfl
  have hroots : M.charpoly.roots = Finset.univ.val.map α :=
    multiset_eq_of_reverseProd_eq (by simp [(charpolyRev_eq M).2, hN]) (by rw [← (charpolyRev_eq M).1, h, hp])
  let σ : n ≃ Fin N := Fintype.equivFinOfCardEq hN
  have hre : ∀ A : Matrix n n L, (Matrix.reindexAlgEquiv L L σ A).charpoly = A.charpoly := fun A =>
    Matrix.charpoly_reindex σ A
  have hpow : (M ^ e).charpoly.roots = M.charpoly.roots.map (· ^ e) := by
    rw [← hre (M ^ e), ← hre M, map_pow]
    exact ArtinGaloisProofs.SlopeUniqueness.roots_pow _ e
  rw [(charpolyRev_eq _).1, hpow, hroots, Multiset.map_map, hp]
  rfl

end roots

theorem map_charpolyRev {R S n : Type} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n] (h : R →+* S)
    (M : Matrix n n R) : M.charpolyRev.map h = (M.map h).charpolyRev := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, ← coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases e : i = j <;> simp [e]

end ArtinGaloisProofs.CharpolyRevPullback
