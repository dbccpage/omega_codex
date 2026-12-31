import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.TwistByCharacter
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.Vector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.VolumeDefs
noncomputable section
open IsLocalRing Function
namespace ArtinSoluble.L.KuriharaNumbers.Fn
open Iwasawa Rep
variable {p : ℕ} [Fact p.Prime] {G Λ A A' R : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [CommRing A] [CommRing A']
  [CommRing R] {k : ℕ}

section
variable [PComplete p A] (ν : G →* R) (h : ∀ g, ν g ^ p ^ k = 1)
include h

theorem isOpen_ker : IsOpen (ν.ker : Set G) := Subgroup.isOpen_mono (by rintro _ ⟨g, rfl⟩; simp [h]) (IsFiniteZpModule.isOpen_range_pow G k)

theorem exists_ev (f : A →+* R) : ∃ F : Iwasawa A G →+* R, (∀ a, F (algebraMap _ _ a) = f a) ∧ ∀ g, F (of A g) = ν g :=
  ⟨Iwasawa.eval f ⊥ ν.toHomUnits (.of_isOpen_ker _ (by rw [ν.ker_toHomUnits]; exact isOpen_ker ν h)), by simp, by simp⟩

theorem ev_ext (F F' : Iwasawa A G →+* R) (a : ∀ a, F (algebraMap A _ a) = F' (algebraMap A _ a)) (b : ∀ g, F (of A g) = ν g)
    (c : ∀ g, F' (of A g) = ν g) (x) : F x = F' x :=
  DFunLike.congr_fun (ringHom_ext (p := p) ⊥ (F := F) (F' := F') (fun _ => ⟨⟨_, isOpen_ker ν h⟩, fun g (e : ν g = 1) => by simp [b, e]⟩) a (by simp [b, c])) x

theorem exists_finite [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [CA.IsCNL A] [Algebra A R] [Nontrivial R] {E : Edge p G}
    {f f' : E.𝔸 Λ →+* R} (ak : Edge.Akin f' f) (e : ∀ g, f' (E.univ Λ g) = f (E.univ Λ g) * ν g) (j : Iwasawa Λ G →+* A) (loc : IsLocalHom j)
    (hj : ∀ a, f (algebraMap _ _ a) = algebraMap A R (j a)) :
    ∃ (A' : Type) (_ : CommRing A') (_ : CA.IsCNL A') (_ : Algebra A A') (_ : Algebra A' R) (_ : IsScalarTower A A' R) (_ : Module.Finite A A')
      (_ : IsLocalHom (algebraMap A A')) (j : Iwasawa Λ G →+* A'), IsLocalHom j ∧ ∀ a, f' (algebraMap _ _ a) = algebraMap A' R (j a) := by
  obtain ⟨F, F1, F2⟩ := exists_ev ν h f
  obtain rfl : f' = F.comp (E.comul Λ) := by
    refine ak.eq ⟨k, E.isHom_ppow k, fun a => ?_⟩ fun g => (e g).trans (by simp [Edge.coe_univ, Edge.comul_algebraMap, F1, F2])
    have := ev_ext (k := 0) 1 (by simp) (F.comp ((mapCoeff G (Edge.map (E.isHom_ppow k) (.id Λ))).comp (push _ (.id G ^ p ^ k)).toRingHom))
      ((f.comp (Edge.map (E.isHom_ppow k) (.id Λ))).comp (aug _ G).toRingHom) (by simp [F1]) (by simp [F2, h]) (by simp) (E.comul Λ a)
    simpa [Edge.aug_comul, Edge.comul_map] using this
  let S := Algebra.adjoin A (.range ν)
  obtain ⟨P, P1, P2⟩ := exists_ev (k := k) (ν.codRestrict S fun g => Algebra.subset_adjoin ⟨g, rfl⟩) (fun g => Subtype.ext (h g)) (algebraMap A S)
  have sur : Surjective P := fun x => (Algebra.adjoin_le (S := (S.val.comp ⟨P, P1⟩).range)
    (Set.range_subset_iff.2 fun g => ⟨_, congrArg Subtype.val (P2 g)⟩) x.2).imp fun _ => Subtype.ext
  have : CA.IsCNL (Iwasawa A G) := {}
  have lP := IsLocalHom.of_surjective P sur
  have fin : (Set.range ν).Finite :=
    have := Subgroup.quotient_finite_of_isOpen _ (isOpen_ker ν h)
    (Set.finite_range (QuotientGroup.lift ν.ker ν le_rfl)).subset fun _ ⟨g, e⟩ => ⟨g, e⟩
  refine ⟨S, inferInstance, CA.isCNL_of_surjective_of_nontrivial P sur, inferInstance, inferInstance, inferInstance,
    Algebra.finite_adjoin_of_finite_of_isIntegral fin (Set.forall_mem_range.2 fun g => .of_pow (NeZero.pos (p ^ k)) (h g ▸ isIntegral_one)),
    ⟨fun a u => .of_map (algebraMap A _) a (lP.1 _ (P1 a ▸ u))⟩, (P.comp (mapCoeff G j)).comp (Edge.comul₀ G Λ), ⟨fun a u => ?_⟩, fun a => ?_⟩
  · simpa [aug_mapCoeff, Edge.aug_comul₀] using (lP.1 _ u).map (aug A G)
  · rw [RingHom.comp_apply, Edge.comul_algebraMap]
    exact ev_ext ν h (F.comp (mapCoeff G (algebraMap _ _))) ((algebraMap S R).comp (P.comp (mapCoeff G j))) (by simp [F1, P1, hj])
      (by simp [F2]) (by simp [P2]) (Edge.comul₀ G Λ a)

end

variable [CA.IsCNL A] [CA.IsCNL A'] [Algebra A A'] [Module.Finite A A']

theorem isCont_of_finite {T X : Type} [TopologicalSpace T] [AddCommGroup X] [Module A X] [Module A' X] [IsScalarTower A A' X] {h : T → X} :
    IsCont A' h → IsCont A h := by
  rintro ⟨N, fg, m, c⟩
  have : Ring.jacobson A' ≤ ((Ring.jacobson A).map (algebraMap A A')).radical := by
    rw [Ideal.radical_eq_sInf, ringJacobson_eq_maximalIdeal A]
    refine le_sInf fun P ⟨le, _⟩ => ?_
    have := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) P
      ((maximalIdeal.isMaximal A).eq_of_le Ideal.IsPrime.ne_top' (Ideal.map_le_iff_le_comap.1 le) ▸ maximalIdeal.isMaximal A)
    exact Ring.jacobson_le_of_isMaximal P
  obtain ⟨k, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg this (IsNoetherian.noetherian _)
  refine ⟨N.restrictScalars A, fg.restrictScalars, m, fun n t => (c (k * n) t).mono fun _ e => ?_⟩
  rw [← Ideal.smul_restrictScalars, Ideal.map_pow, Submodule.restrictScalars_mem]
  rw [pow_mul] at e
  exact Submodule.smul_mono_left (Ideal.pow_right_mono le n) e

variable {K : LimitField p} {ν κ : Type} [Fintype ν] [DecidableEq ν] [DecidableEq κ] [Algebra A R]

theorem indep_of_finite [Algebra A' R] [IsScalarTower A A' R] {W : MatRep K.toSubgroup ν R} {c : κ → Chain K R ν} : Indep A' W c → Indep A W c :=
  fun ⟨v, a, b, d⟩ => ⟨v, a, b, fun i => (d i).imp fun _ => .imp_left fun h => ⟨h.mul, isCont_of_finite h.cont, h.unr⟩⟩

variable (R) in
theorem exists_detAt [Fintype κ] {W : MatRep K.toSubgroup ν A} {T Z} (M : GModel A W T Z κ) :
    ∃ M' : GModel A (W.base R) T Z κ, ∀ c, M.detAt (algebraMap A R) c = M'.det c :=
  ⟨⟨M.z, M.mem, M.n, M.B.map (algebraMap A R), fun t => (M.u t).map (algebraMap A R), M.presents.base_symbol R⟩, fun _ => rfl⟩

end ArtinSoluble.L.KuriharaNumbers.Fn
