import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.Basic
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
open ArtinSoluble ArtinSoluble.CA Gal EisensteinContinuation₃.SelmerMatrixPencil Iwasawa IsLocalRing
open Fld.Lev (isFn_one isFn_dε isFn_of_mem)
variable {p m : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (S : F.Lev) {A R : Type} [CommRing A] [PComplete p A] [CommRing R] [PComplete p R]

def Null (P : Ideal A) (μ : Iwasawa A S.LevelClassGroup) : Prop := S.int μ 1 ∈ P ∧ S.int μ F.dε ∈ P
def Sim (P : Ideal A) (μ : Iwasawa A S.LevelClassGroup) : Prop := Null S P μ ∧ ∃ η ξ : S.homs ℤ_[p], S.int μ η * S.int μ (F.dε * ξ.1) - S.int μ ξ * S.int μ (F.dε * η.1) ∉ P
def univ (ρ : MatRep F.G (Fin m) A) : MatRep F.G (Fin m) (Iwasawa A S.LevelClassGroup) :=
  (ρ.map (algebraMap _ _)).twist ((univChar A S.LevelClassGroup).comp (ArtinSoluble.toCl F.G S.set).toMonoidHom)

variable {S} {P : Ideal A} {μ ν : Iwasawa A S.LevelClassGroup} {ρ : MatRep F.G (Fin m) A}

theorem null_map (f : A →+* R) {P} : Null S P (mapCoeff _ f μ) ↔ Null S (P.comap f) μ := by
  simp only [Null, Ideal.mem_comap, S.map_int μ isFn_one, S.map_int μ isFn_dε]

theorem sim_map (f : A →+* R) {P} : Sim S P (mapCoeff _ f μ) ↔ Sim S (P.comap f) μ := by
  simp only [Sim, null_map, Ideal.mem_comap, map_sub, map_mul, fun η : S.homs ℤ_[p] => S.map_int μ (isFn_of_mem η.2) f,
    fun η : S.homs ℤ_[p] => S.map_int μ (isFn_dε.mul (isFn_of_mem η.2)) f]

theorem Null.dvd (h : Null S P μ) (d : μ ∣ ν) : Null S P ν := by
  obtain ⟨ν, rfl⟩ := d
  simp only [Null, S.int_one, S.int_dε_mul, ← Ideal.Quotient.eq_zero_iff_mem] at h ⊢
  simp [h]

theorem Null.sim_mul [P.IsPrime] (h : Null S P μ) (hp : (p : A) ∈ P) : Sim S P (μ * ν) ↔ aug A _ ν ∉ P ∧ Sim S P μ := by
  have a (η : S.homs ℤ_[p]) := (isFn_of_mem η.2).int_mul μ ν ![η, 1] ![1, η] (by simp [isFn_one, isFn_of_mem η.2]) (by simp [η.2.1])
  have b (η : S.homs ℤ_[p]) := (isFn_dε.mul (isFn_of_mem η.2)).int_mul μ ν ![F.dε * η.1, F.dε, η, 1, (F.q : ℤ_[p]) • (F.dε * η.1), (F.q : ℤ_[p]) • F.dε]
    ![1, η, F.dε, F.dε * η.1, F.dε, F.dε * η.1] (by simp [Fin.forall_fin_succ, isFn_one, isFn_dε, isFn_of_mem η.2, isFn_dε.mul (isFn_of_mem η.2), Fld.Lev.IsFn.smul])
    fun _ _ => by simp [Fin.sum_univ_succ, η.2.1, F.dε_mul, F.ε_eq]; ring
  simp only [Sim, h, h.dvd (dvd_mul_right μ ν), true_and, ← exists_and_left]
  have q := P.mem_of_dvd (Nat.cast_dvd_cast (p_dvd_q (F := F))) hp
  simp only [Null, ← Ideal.Quotient.eq_zero_iff_mem] at h q ⊢
  refine exists₂_congr fun η ξ => ?_
  rw [← not_or, ← pow_eq_zero_iff (a := Ideal.Quotient.mk P (aug A _ ν)) two_ne_zero, ← mul_eq_zero]
  refine not_congr (Eq.congr_left ?_)
  simp [a, b, S.int_one ν, Fin.sum_univ_succ, h, (map_natCast _ _).symm.trans q, isFn_dε.int_smul μ, fun η : S.homs ℤ_[p] => (isFn_dε.mul (isFn_of_mem η.2)).int_smul μ]
  ring

theorem taylor_aug : ArtinAllFields.Pt.taylor ((aug R S.LevelClassGroup).toRingHom : ArtinAllFields.Pt R S.LevelClassGroup R) = RingHom.id _ := by
  refine ringHom_ext' (pIdeal p R S.LevelClassGroup) natCast_mem_pIdeal (fun g => ?_) ?_ ?_
  · simpa [Pt.taylor_of, Pt.coe_chr] using of_sub_one_mem_adicIdeal (A := R) (Ideal.span {(p : R)}) g
  all_goals simp [Pt.taylor_of, Pt.coe_chr]

variable (S A) in
theorem exists_derivation_iwasawa : ∃ d : S.homs ℤ_[p] → Derivation ℤ (Iwasawa A S.LevelClassGroup) (Iwasawa A S.LevelClassGroup), (∀ η x f, S.IsFn f → S.int (d η x) f = S.int x (η.1 * f)) ∧
    ∀ η g r, d η (of A (S.toCl g) * algebraMap A _ r) = algebraMap A _ (padicIntHom p A (η.1 g)) * (of A (S.toCl g) * algebraMap A _ r) := by
  have ex (η : S.homs ℤ_[p]) : ∃ d : Derivation ℤ (Iwasawa A S.LevelClassGroup) (Iwasawa A S.LevelClassGroup), ∀ x, d x = S.int ((Pt.univ A S.LevelClassGroup).taylor x) η := by
    suffices ∀ (B : Type) [CommRing B] [PComplete p B] (t : B →+* Iwasawa B S.LevelClassGroup), (∀ x, aug B _ (t x) = x) → ∃ d : B →+ B, (∀ x y, d (x * y) = x * d y + y * d x) ∧ ∀ x, d x = S.int (t x) η by
      obtain ⟨d, h, e⟩ := this _ _ (Pt.univ A S.LevelClassGroup).aug_taylor
      exact ⟨.mk' d.toIntLinearMap h, e⟩
    refine fun B _ _ t h => ⟨.mk' (fun x => S.int (t x) η) fun x y => by rw [map_add]; exact moment_add_left _ _ (isFn_of_mem η.2).continuous, fun x y => ?_, fun _ => rfl⟩
    simpa [S.int_one, h, mul_comm y] using (isFn_of_mem η.2).int_mul (t x) (t y) ![1, η] ![η, 1] (by simp [isFn_one, isFn_of_mem η.2]) (by simp [η.2.1, add_comm])
  choose d hd using ex
  refine ⟨d, fun η x f h => ?_, fun η g r => ?_⟩
  · have := moment_moment_taylor₂ x (isFn_of_mem η.2).continuous h.continuous (aug A S.LevelClassGroup).toRingHom
    rw [taylor_aug] at this
    rw [hd]; exact this
  · obtain ⟨c, e⟩ := isFn_of_mem η.2
    rw [hd, mul_comm, e, S.int_comp, moment_taylor_dirac c.continuous, map_mul, Function.comp]; ring

theorem univ_apply (g i l) : univ S ρ g i l = of A (S.toCl g) * algebraMap A _ (ρ g i l) := rfl

variable [IsCNL A] [IsCNL R] (rep : ρ.IsRep A S.set)
include rep

theorem univ_rep : (univ S ρ).IsRep (Iwasawa A S.LevelClassGroup) S.set := by
  refine (rep.localHom _).twist_cl (isCont_char_iff.2 fun n => ?_)
  obtain ⟨U, hU⟩ := adicCont_univChar S.LevelClassGroup (maximalIdeal A) (PComplete.mem_maximalIdeal p _) n
  rw [Iwasawa.maximalIdeal_eq]
  exact Filter.mem_of_superset U.mem_nhds_one hU

variable (S ρ μ) in
def Gen : Prop := (univ S ρ).selmerDetIdeal (Iwasawa A S.LevelClassGroup) S.set (S.set \ E.P) = .span {μ}

theorem Gen.map (h : Gen S μ ρ) (f : A →+* R) [IsLocalHom f] : Gen S (mapCoeff _ f μ) (ρ.map f) := by
  rw [Gen, show univ S (ρ.map f) = (univ S ρ).map (mapCoeff _ f) from MonoidHom.ext fun g => Matrix.ext fun i l => by simp [univ_apply],
    (univ_rep rep).selmerDetIdeal_map (IsBalanced.xi F.le S.isLevel) (mapCoeff S.LevelClassGroup f) (mapCoeff S.LevelClassGroup f) fun _ => rfl, h, Ideal.map_span, Set.image_singleton]

omit rep in
theorem Gen.dvd (h : Gen S μ ρ) (k : Gen S ν ρ) : μ ∣ ν := Ideal.span_singleton_le_span_singleton.1 (k.symm.trans h).le

theorem Gen.seed [IsDomain A] (h : Gen S μ ρ) (odd : p ≠ 2) (hp : (p : A) = 0) (x : Fin m → ArtinAllFields.Pt ℤ_[p] S.LevelClassGroup A) (e : ∀ g i, ρ g i i = (x i).chr (S.toCl g))
    (sm : ∀ g i, ρ g i i - 1 ∈ maximalIdeal A) (tri : (∀ g i l, l < i → ρ g i l = 0) ∨ ∀ g i l, i < l → ρ g i l = 0) {j} (L : S.IsLink (RingHom.ker (x j)))
    (one : ∀ i, x i S.zeta = 0 → i = j) : Sim S ⊥ μ := by
  have : IsCNL ℤ_[p] := {}
  have bal := IsBalanced.xi F.le S.isLevel
  have loc (i) : IsLocalHom (x i).taylor := ⟨fun a u => (Iwasawa.isUnit_iff a).2 (by_contra fun n => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p.le n)
    have le : RingHom.ker (aug ℤ_[p] S.LevelClassGroup) ≤ (maximalIdeal A).comap (x i) := by
      rw [ker_aug]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨g, -, rfl⟩
      have := sm (S.out g) i
      rw [e, S.toCl_out] at this
      rwa [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_one]
    exact @le (a - p * algebraMap _ _ c) (by simp [hc]) (by simpa [hp] using u.map (aug A S.LevelClassGroup)))⟩
  obtain ⟨r, hr, er, sp⟩ : ∃ r : MatRep F.G Unit (Iwasawa ℤ_[p] S.LevelClassGroup), r.IsRep (Iwasawa ℤ_[p] S.LevelClassGroup) S.set ∧ (∀ g, r g = .diagonal fun _ => of ℤ_[p] (S.toCl g)) ∧
      .span {S.zeta} = r.selmerDetIdeal (Iwasawa ℤ_[p] S.LevelClassGroup) S.set (S.set \ E.P) :=
    have := C.isRep_universalChar (W := ℤ_[p]) S.isLevel
    ⟨_, this, fun g => Matrix.ext fun _ _ => mul_one (of ℤ_[p] (S.toCl g)), this.span_selDet bal⟩
  have k : Gen S (∏ i, (x i).taylor S.zeta) ρ := by
    rw [Gen, ArtinSoluble.Selmer.selIdeal_prod odd bal (univ_rep rep) (fun i => hr.localHom (x i).taylor), ← Ideal.prod_span_singleton]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [hr.selmerDetIdeal_map bal (x i).taylor (x i).taylor fun _ => rfl, ← sp, Ideal.map_span, Set.image_singleton]
    intro g
    trans ∏ i, (Polynomial.X - Polynomial.C (univ S ρ g i i))
    · obtain t | t := tri
      · exact Matrix.charpoly_of_upperTriangular _ fun i l h => by simp [univ_apply, t g i l h]
      · rw [← Matrix.charpoly_transpose]; exact Matrix.charpoly_of_upperTriangular _ fun i l h => by simp [univ_apply, t g l i h]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [MatRep.map_apply, er, Matrix.diagonal_map (map_zero _), Matrix.charpoly_diagonal, Fintype.prod_unique, Pt.taylor_of, univ_apply, e, mul_comm]
  have N : Null S ⊥ ((x j).taylor S.zeta) := ⟨by rw [S.int_one, Pt.aug_taylor]; exact L.zeta_mem, by rw [← S.apply_zetaMul isFn_dε]; exact L.zeta'_mem⟩
  have s : Sim S ⊥ (∏ i, (x i).taylor S.zeta) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), N.sim_mul hp, map_prod]
    obtain ⟨η, a, ξ, b, n⟩ := L.exists_minor
    refine ⟨Finset.prod_ne_zero_iff.2 fun i m => by rw [Pt.aug_taylor]; exact mt (one i) (Finset.ne_of_mem_erase m), N, ⟨η, a⟩, ⟨ξ, b⟩, ?_⟩
    rwa [RingHom.mem_ker, map_sub, map_mul, map_mul, S.apply_zetaMul (isFn_of_mem a), S.apply_zetaMul (isFn_of_mem b), S.apply_zetaMul (isFn_dε.mul (isFn_of_mem a)),
      S.apply_zetaMul (isFn_dε.mul (isFn_of_mem b))] at n
  obtain ⟨c, e⟩ := h.dvd k
  exact (((s.1.dvd (k.dvd h)).sim_mul hp).1 (e ▸ s)).2

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
