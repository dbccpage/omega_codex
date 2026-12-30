import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.LocalRing
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa IsLocalRing Order Module
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {m R : ℕ}

namespace CutAux
variable {B Ω : Type} [CommRing B] [Field Ω]

theorem rank_isOpen {ι Q : Type} [Finite Q] (v : ι → Q → B) (y : B →+* Ω) :
    ∃ b, y b ≠ 0 ∧ ∀ (Ω' : Type) [Field Ω'] (x : B →+* Ω'), x b ≠ 0 →
      finrank Ω (Submodule.span Ω (Set.range fun i q => y (v i q))) ≤ finrank Ω' (Submodule.span Ω' (Set.range fun i q => x (v i q))) := by
  have h := Submodule.exists_fun_fin_finrank_span_eq Ω (Set.range fun i q => y (v i q))
  generalize finrank Ω (Submodule.span Ω (Set.range fun i q => y (v i q))) = n at h ⊢
  obtain ⟨f, hf, -, hl⟩ := h
  have h := Submodule.exists_fun_fin_finrank_span_eq Ω (Set.range (flip f))
  rw [span_flip_eq_top_iff_linearIndependent.2 hl, finrank_top, finrank_fin_fun] at h
  obtain ⟨g, hg, -, hl⟩ := h
  choose r hr using hf
  choose c hc using hg
  obtain rfl := funext hc
  obtain rfl := funext hr
  refine ⟨(Matrix.of fun i j => v (r i) (c j)).det, ?_, fun Ω' _ x hx => ?_⟩
  · rw [RingHom.map_det, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_cols_iff_isUnit.1 hl
  rw [RingHom.map_det] at hx
  have : LinearIndependent Ω' fun i q => x (v (r i) q) :=
    .of_comp (LinearMap.funLeft Ω' Ω' c) (Matrix.linearIndependent_rows_of_det_ne_zero hx)
  refine ((finrank_span_eq_card this).trans (Fintype.card_fin n)).ge.trans (Submodule.finrank_mono (Submodule.span_mono ?_))
  exact Set.range_subset_iff.2 fun i => ⟨r i, rfl⟩

def vec (U : OpenSubgroup Γ) : Iwasawa B Γ →ₗ[B] Γ ⧸ U.toSubgroup → B where
  toFun x q := (proj U x).coeff q
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem map_vec (U : OpenSubgroup Γ) (J : Ideal (Iwasawa B Γ)) (y : B →+* Ω) :
    ((J.map (mapCoeff Γ y)).restrictScalars Ω).map (vec U) = Submodule.span Ω (Set.range fun (j : J) q => y (vec U j.1 q)) := by
  have e (j : Iwasawa B Γ) : (fun q => y (vec U j q)) = vec U (mapCoeff Γ y j) := funext fun q => (coeff_proj_mapCoeff y j U q).symm
  rw [show (fun (j : J) q => y (vec U j.1 q)) = fun j => vec U (mapCoeff Γ y j.1) from funext fun j => e j.1]
  refine le_antisymm ?_ (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨_, Ideal.mem_map_of_mem _ j.2, rfl⟩))
  rintro _ ⟨x, hx : x ∈ Ideal.span _, rfl⟩
  let L : Level Ω U →ₗ[Ω] Γ ⧸ U.toSubgroup → Ω := ⟨⟨fun x q => x.coeff q, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  suffices h : ∀ a, L (a * proj U x) ∈ Submodule.span Ω (Set.range fun j : J => vec U (mapCoeff Γ y j.1)) by
    have := h 1; rwa [one_mul] at this
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    intro a
    induction a using Level.induction with
    | single g a =>
      have : MonoidAlgebra.single (g : Γ ⧸ U.toSubgroup) a = a • proj U (mapCoeff Γ y (of B g)) := by simp
      rw [this, smul_mul_assoc, ← map_mul, ← map_mul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, J.mul_mem_left (of B g) hj⟩, rfl⟩)
    | add a b ha hb => rw [add_mul, map_add]; exact add_mem ha hb
  | zero => simp
  | add x z _ _ hx hz => intro a; rw [map_add, mul_add, map_add]; exact add_mem (hx a) (hz a)
  | smul c x _ hx => intro a; rw [smul_eq_mul, map_mul (proj U), ← mul_assoc]; exact hx _

theorem of_sub_one_mem [IsLocalRing B] [PComplete p B] (x : Γ) : of B x - 1 ∈ maximalIdeal _ := by
  rw [maximalIdeal_eq]; exact of_sub_one_mem_adicIdeal _ _

variable (Γ) in
theorem exists_level_le (n : ℕ) : ∃ U : OpenSubgroup Γ, ∀ (Ω : Type) [Field Ω] [CharP Ω p] (x : Iwasawa Ω Γ),
    proj U x = 0 → x ∈ maximalIdeal _ ^ n := by
  refine ⟨⟨_, IsFiniteZpModule.isOpen_range_pow Γ n⟩, fun Ω _ _ x hx => augIdeal_le.2 ?_ ((ker_proj _).le hx)⟩
  rintro _ ⟨g, rfl⟩
  rw [powMonoidHom_apply, map_pow]
  exact pow_pow_sub_one_mem (by simp) (of_sub_one_mem g) n

variable [CharP Ω p]
include p

theorem coheight_le_iff_rank (U : OpenSubgroup Γ) (hU : ∀ x : Iwasawa Ω Γ, proj U x = 0 → x ∈ maximalIdeal _ ^ (R + 1))
    (K : Ideal (Iwasawa Ω Γ)) : coheight K ≤ R ↔ Nat.card (Γ ⧸ U.toSubgroup) ≤ R + finrank Ω ((K.restrictScalars Ω).map (vec U)) := by
  have := Fintype.ofFinite (Γ ⧸ U.toSubgroup)
  have h1 : coheight K ≤ R ↔ coheight (K ⊔ RingHom.ker (proj (A := Ω) U)) ≤ R :=
    ⟨(coheight_anti le_sup_left).trans, fun h => coheight_le_of_le_sup h (sup_le_sup_left hU _)⟩
  have hs : Function.Surjective (vec (B := Ω) U) := fun v =>
    (proj_surjective U (.ofCoeff (Finsupp.equivFunOnFinite.symm v))).imp fun x hx => by ext; simp [vec, hx]
  let N := (K.restrictScalars Ω).map (vec U)
  have hk : LinearMap.ker (N.mkQ ∘ₗ vec U) = (K ⊔ RingHom.ker (proj (A := Ω) U)).restrictScalars Ω := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_map_eq, Submodule.restrictScalars_sup]
    congr 1
    ext x
    exact ⟨fun h => RingHom.mem_ker.2 (by ext q; exact congrFun h q), fun h : proj U x = 0 => funext fun q => by simp [vec, h]⟩
  have hr : Function.Surjective (algebraMap (ResidueField Ω) (ResidueField (Iwasawa Ω Γ))) := residue_surjective.forall.2 fun x =>
    ⟨residue Ω (aug Ω Γ x), (Ideal.Quotient.eq (x := algebraMap Ω (Iwasawa Ω Γ) (aug Ω Γ x))).2 (by simp [Iwasawa.isUnit_iff])⟩
  have h2 := ((N.mkQ ∘ₗ vec U).quotKerEquivOfSurjective (N.mkQ_surjective.comp hs)).length_eq
  rw [hk, (Submodule.Quotient.restrictScalarsEquiv Ω _).length_eq, IsLocalRing.length_restrictScalars Ω (Iwasawa Ω Γ),
    Module.length_eq_of_surjective hr, Module.length_eq_one (ResidueField _), mul_one, Module.length_quotient, Module.length_eq_finrank] at h2
  rw [h1, h2, Nat.cast_le, Nat.card_eq_fintype_card, ← finrank_fintype_fun_eq_card Ω, ← N.finrank_quotient_add_finrank]
  exact Nat.add_le_add_iff_right.symm

theorem coheight_isOpen {J : Ideal (Iwasawa B Γ)} (y : B →+* Ω) (h : coheight (J.map (mapCoeff Γ y)) ≤ R) :
    ∃ b, y b ≠ 0 ∧ ∀ (Ω' : Type) [Field Ω'] [CharP Ω' p] (x : B →+* Ω'), x b ≠ 0 → coheight (J.map (mapCoeff Γ x)) ≤ R := by
  obtain ⟨U, hU⟩ := exists_level_le Γ (R + 1)
  obtain ⟨b, hb, H⟩ := rank_isOpen (fun j : J => vec U j.1) y
  refine ⟨b, hb, fun Ω' _ _ x hx => ?_⟩
  rw [coheight_le_iff_rank U (hU _), map_vec] at h ⊢
  exact h.trans (Nat.add_le_add_left (H Ω' x hx) _)
end CutAux
open CutAux

theorem Cuts.isOpen {B Ω : Type} [CommRing B] [Field Ω] [CharP Ω p] {J : Ideal (Iwasawa B Γ)} (y : B →+* Ω)
    (h : Cuts (J.map (mapCoeff Γ y)) m R) :
    ∃ b, y b ≠ 0 ∧ ∀ (Ω' : Type) [Field Ω'] [CharP Ω' p] [Infinite Ω'] (x : B →+* Ω'), x b ≠ 0 →
      Cuts (J.map (mapCoeff Γ x)) m R := by
  classical
  obtain ⟨U, hU⟩ := exists_level_le Γ (R + 1)
  have := Fintype.ofFinite (Γ ⧸ U.toSubgroup)
  obtain ⟨f, hf, h⟩ := cuts_iff.1 h
  obtain ⟨J', e⟩ : ∃ J' : Ideal (Iwasawa (MvPolynomial (Fin m × Γ ⧸ U.toSubgroup) B) Γ), ∀ (K : Type) [CommRing K] (x : B →+* K) u,
      J'.map (mapCoeff Γ (MvPolynomial.eval₂Hom x u)) =
        J.map (mapCoeff Γ x) ⊔ Ideal.span (Set.range fun i => ∑ q, u (i, q) • (of K q.out - 1)) := by
    refine ⟨J.map (mapCoeff Γ MvPolynomial.C) ⊔ Ideal.span (Set.range fun i : Fin m => ∑ q : Γ ⧸ U.toSubgroup,
      algebraMap _ _ (MvPolynomial.X (R := B) (i, q)) * (of _ q.out - 1)), fun K _ x u => ?_⟩
    rw [Ideal.map_sup, Ideal.map_map, CA.map_span_range]
    congr 2
    · exact RingHom.ext fun z => by simp [mapCoeff_mapCoeff]
    · simp [Algebra.smul_def]
  obtain ⟨c, hc, H⟩ := coheight_isOpen (J := J') (R := R) (MvPolynomial.eval₂Hom y fun u => (proj U (f u.1)).coeff u.2) (by
    rw [e]
    refine coheight_le_of_le_sup h (sup_le (le_sup_left.trans le_sup_left) (CA.span_range_le.2 fun i => ?_))
    refine Submodule.mem_sup.2 ⟨_, Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩), _, hU Ω _ ?_, add_sub_cancel _ _⟩
    have h1 : proj U (∑ q, (proj U (f i)).coeff q • of Ω q.out) = proj U (f i) := by ext q; simp
    have h2 : aug Ω Γ (f i) = 0 := by simpa [Iwasawa.isUnit_iff] using hf i
    rw [aug_eq U, ← h1, ← aug_eq] at h2
    simp only [map_sum, map_smul, aug_of, smul_eq_mul, mul_one] at h2
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h2, zero_smul, sub_zero, map_sub, h1, sub_self])
  obtain ⟨d, hd⟩ := CompatibilityTheory.MvPolynomial.ne_zero_iff.1 (show c.map y ≠ 0 from fun h0 => hc (by simp [← MvPolynomial.eval_map, h0]))
  refine ⟨c.coeff d, by rwa [CompatibilityTheory.MvPolynomial.coeff_map] at hd, fun Ω' _ _ _ x hx => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, MvPolynomial.eval₂Hom x u c ≠ 0 := by
    contrapose! hx
    rw [← CompatibilityTheory.MvPolynomial.coeff_map, show c.map x = 0 from MvPolynomial.funext fun u => by simpa using hx u, CompatibilityTheory.MvPolynomial.coeff_zero]
  have := H Ω' _ hu
  rw [e] at this
  exact cuts_iff.2 ⟨_, fun i => sum_mem fun q _ => Submodule.smul_of_tower_mem _ _ (of_sub_one_mem _), this⟩

end ArtinAllFields.BaseChange₃
