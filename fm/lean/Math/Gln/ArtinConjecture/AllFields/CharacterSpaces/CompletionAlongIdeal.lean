import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
noncomputable section
namespace ArtinAllFields.Sheet
open ArtinSoluble IsLocalRing
variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

theorem complete_of_surjective [IsNoetherianRing A] {I : Ideal A} (h : IsAdicComplete I A) {g : A →+* B} (hg : Function.Surjective g) :
    IsAdicComplete (I.map g) B := by
  let := g.toAlgebra
  have : Module.Finite A B := RingHom.Finite.of_surjective g hg
  exact (IsAdicComplete.map_algebraMap_iff (S := B) _ _).2 (CA.isAdicComplete_of_finite I)

open AdicCompletion in
theorem completion_dense {I : Ideal A} (fg : I.FG) (b : AdicCompletion I A) (k : ℕ) :
    ∃ a, b - algebraMap A _ a ∈ I.map (algebraMap A (AdicCompletion I A)) ^ k := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (eval I A k b)
  have : b - algebraMap A _ a ∈ (I ^ k • ⊤ : Submodule A (AdicCompletion I A)) := by
    rw [pow_smul_top_eq_ker_eval fg, LinearMap.mem_ker, map_sub, ← ha]; exact sub_self _
  rw [Ideal.smul_top_eq_map, Ideal.map_pow] at this
  exact ⟨a, this⟩

open AdicCompletion in
theorem completion_lift {I : Ideal A} (fg : I.FG) (y : A →+* R) [IsAdicComplete (I.map y) R] :
    ∃! g : AdicCompletion I A →+* R, y = g.comp (algebraMap A _) := by
  refine existsUnique_of_exists_of_unique ?_ fun g g' e e' => ?_
  · have le (n : ℕ) : I ^ n ≤ (I.map y ^ n).comap y := Ideal.map_le_iff_le_comap.1 (Ideal.map_pow ..).le
    refine ⟨IsAdicComplete.liftRingHom (I.map y) (fun n => (Ideal.quotientMap _ y (le n)).comp (evalₐ I n).toRingHom) fun {m n} h => ?_, ?_⟩
    · refine RingHom.ext fun b => ?_
      obtain ⟨s, rfl⟩ := mk_surjective I A b
      have := congrArg (Ideal.quotientMap _ y (le m)) (AdicCompletion.Ideal.mk_eq_mk I h s)
      simpa using this
    · refine DFunLike.coe_injective (IsHausdorff.funext' (I.map y) fun n a => ?_)
      erw [RingHom.comp_apply, IsAdicComplete.mk_liftRingHom]
      simp
  · refine DFunLike.coe_injective (IsHausdorff.funext' (I.map y) fun n b => ?_)
    obtain ⟨a, ha⟩ := completion_dense fg b n
    have k (g : AdicCompletion I A →+* R) (e : y = g.comp (algebraMap A _)) : Ideal.Quotient.mk (I.map y ^ n) (g b) = Ideal.Quotient.mk _ (y a) := by
      have := Ideal.mem_map_of_mem g ha
      rw [Ideal.map_pow, Ideal.map_map, map_sub, ← RingHom.comp_apply, ← e] at this
      exact Ideal.Quotient.eq.2 this
    rw [k g e, k g' e']

theorem exists_along_local (p : ℕ) [Fact p.Prime] [IsNoetherianRing A] [FFinite p A] [IsLocalRing A] {I : Ideal A} (le : I ≤ maximalIdeal A) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (x : A →+* B), IsNoetherianRing B ∧ FFinite p B ∧ IsAdicComplete (I.map x) B ∧
      x.Flat ∧ PEtale p x ∧ (maximalIdeal A).map x = maximalIdeal B ∧ (∀ b (k : ℕ), ∃ a, b - x a ∈ I.map x ^ k) ∧
      ∀ (R : Type) [CommRing R] (y : A →+* R), IsAdicComplete (I.map y) R → ∃! g : B →+* R, y = g.comp x := by
  have fg : I.FG := IsNoetherian.noetherian I
  obtain ⟨B, _, x, h₁, h₂, h₃, h₄, h₅, d, u⟩ : ∃ (B : Type) (_ : CommRing B) (x : A →+* B), IsNoetherianRing B ∧ FFinite p B ∧
      IsAdicComplete (I.map x) B ∧ x.Flat ∧ PEtale p x ∧ (∀ b (k : ℕ), ∃ a, b - x a ∈ I.map x ^ k) ∧
      ∀ (R : Type) [CommRing R] (y : A →+* R), IsAdicComplete (I.map y) R → ∃! g : B →+* R, y = g.comp x :=
    ⟨AdicCompletion I A, _, algebraMap _ _, inferInstance, inferInstance, AdicCompletion.isAdicComplete_self I fg,
      RingHom.flat_algebraMap_iff.2 inferInstance, .adicCompletion p A I, completion_dense fg, fun _ _ y _ => completion_lift fg y⟩
  obtain ⟨g, hg, -⟩ := u _ (residue A) (by rw [(Ideal.map_eq_bot_iff_le_ker _).2 (le.trans ker_residue.ge)]; infer_instance)
  have ne : (maximalIdeal A).map x ≠ ⊤ := ne_top_of_le_ne_top (RingHom.ker_ne_top g) <| by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, ← hg, ker_residue]
  have key (M : Ideal B) (hM : M.IsMaximal) : M = (maximalIdeal A).map x := hM.eq_of_le ne fun b hb => by
    obtain ⟨a, ha⟩ := d b 1
    rw [pow_one] at ha
    have : x a ∈ M := (M.sub_mem_iff_right hb).1 (Ideal.mem_sInf.1 (IsAdicComplete.le_jacobson_bot _ ha) ⟨bot_le, hM⟩)
    exact (Submodule.sub_mem_iff_left _ (Ideal.mem_map_of_mem x (I := maximalIdeal A)
      fun h => hM.ne_top (M.eq_top_of_isUnit_mem this (h.map x)))).1 (Ideal.map_mono le ha)
  obtain ⟨M, hM, -⟩ := Ideal.exists_le_maximal _ ne
  have : IsLocalRing B := .of_unique_max_ideal ⟨M, hM, fun N hN => (key N hN).trans (key M hM).symm⟩
  exact ⟨B, _, this, x, h₁, h₂, h₃, h₄, h₅, (key _ inferInstance).symm, d, u⟩

structure IsAlong (p : ℕ) [IsLocalRing B] (I 𝔰 : Ideal A) (x : A →+* B) : Prop where
  noetherian : IsNoetherianRing B
  isFFinite : FFinite p B
  complete : IsAdicComplete (I.map x) B
  flat : x.Flat
  etale : PEtale p x
  comap : (maximalIdeal B).comap x = 𝔰
  map : 𝔰.map x = maximalIdeal B
  dense : ∀ b (k : ℕ), ∃ c ∉ 𝔰, ∃ a, x c * b - x a ∈ I.map x ^ k
  lift : ∀ (R : Type) [CommRing R] (y : A →+* R), IsAdicComplete (I.map y) R → (∀ a ∉ 𝔰, IsUnit (y a)) → ∃! g : B →+* R, y = g.comp x

theorem exists_along (p : ℕ) [Fact p.Prime] [IsNoetherianRing A] [FFinite p A] {I 𝔰 : Ideal A} [𝔰.IsPrime] (le : I ≤ 𝔰) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (x : A →+* B), IsAlong p I 𝔰 x := by
  obtain ⟨B, _, _, x, h₁, h₂, h₃, h₄, h₅, m, d, u⟩ := exists_along_local p ((Ideal.map_mono le).trans (Localization.AtPrime.map_eq_maximalIdeal (I := 𝔰)).le)
  simp only [Ideal.map_map] at h₃ d u
  refine ⟨B, _, ‹_›, x.comp (algebraMap A _), h₁, h₂, h₃, .comp (RingHom.flat_algebraMap_iff.2 inferInstance) h₄, h₅.comp .of_formallyEtale, ?_, ?_, fun b k => ?_,
    fun R _ y c hu => ?_⟩
  · rw [← Ideal.comap_comap, ← (maximalIdeal.isMaximal _).eq_of_le (Ideal.IsPrime.ne_top inferInstance) (Ideal.map_le_iff_le_comap.1 m.le)]
    exact Localization.AtPrime.under_maximalIdeal
  · rw [← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal, m]
  · obtain ⟨z, hz⟩ := d b k
    obtain ⟨⟨a, c⟩, e⟩ := IsLocalization.surj 𝔰.primeCompl z
    refine ⟨c, c.2, a, ?_⟩
    convert Ideal.mul_mem_left _ (x (algebraMap A _ c)) hz using 1
    simp only [RingHom.comp_apply, ← e, map_mul]; ring
  · obtain ⟨y', rfl⟩ : ∃ y' : Localization.AtPrime 𝔰 →+* R, y'.comp (algebraMap A _) = y :=
      ⟨_, IsLocalization.lift_comp (M := 𝔰.primeCompl) fun a => hu a a.2⟩
    obtain ⟨g, rfl, k⟩ := u R y' c
    exact ⟨g, rfl, fun g' e => k g' (IsLocalization.ringHom_ext 𝔰.primeCompl e)⟩

namespace IsAlong
variable {p : ℕ} [IsLocalRing B] {I 𝔰 : Ideal A} {x : A →+* B} (h : IsAlong p I 𝔰 x)
include h

theorem map_comap {J : Ideal B} {k : ℕ} (le : I.map x ^ k ≤ J) : (J.comap x).map x = J := by
  refine Ideal.map_comap_le.antisymm fun b hb => ?_
  obtain ⟨c, hc, a, e⟩ := h.dense b k
  have ha : x a ∈ J := (J.sub_mem_iff_right (J.mul_mem_left _ hb)).1 (le e)
  rw [← Ideal.map_pow] at le e
  rw [← h.comap] at hc
  exact (Ideal.unit_mul_mem_iff_mem _ (not_not.1 hc)).1 <|
    (Submodule.sub_mem_iff_left _ (Ideal.mem_map_of_mem x (I := J.comap x) ha)).1 (Ideal.map_mono (Ideal.map_le_iff_le_comap.1 le) e)

theorem mem_of_mul_mem [IsNoetherianRing R] [IsLocalRing R] {g : B →+* R} (hf : (g.comp x).Flat) (ne : (I.map x).map g ≠ ⊤) {J : Ideal B} {t : A}
    (reg : ∀ b, x t * b ∈ J → b ∈ J) {r : R} (hr : g (x t) * r ∈ J.map g) : r ∈ J.map g := by
  have := h.noetherian
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul (I.map x) (J ⊔ Ideal.span {x t})
  have key (k : ℕ) : r ∈ (J ⊔ I.map x ^ k).map g := by
    let := (g.comp x).toAlgebra
    have : Module.Flat A R := hf
    have e (k : ℕ) : (J ⊔ I.map x ^ k).map g = ((J ⊔ I.map x ^ k).comap x).map (algebraMap A R) := by
      conv_lhs => rw [← h.map_comap (J := J ⊔ I.map x ^ k) le_sup_right, Ideal.map_map]
      rfl
    refine (e k).ge (FlatColon.mem (a := t) (fun a ha => ?_) ((e (k + c)).le (Ideal.map_mono le_sup_left hr)))
    obtain ⟨j, hj, i, hi, e⟩ := Submodule.mem_sup.1 (Ideal.mem_comap.1 ha)
    rw [map_mul] at e
    have : i ∈ I.map x ^ k * (J ⊔ Ideal.span {x t}) := by
      have := (hc (k + c) (by omega)).le (x := i) ⟨by simpa using hi, by
        rw [eq_sub_of_add_eq' e]
        exact sub_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 (dvd_mul_right _ _))) (Ideal.mem_sup_left hj)⟩
      rw [Nat.add_sub_cancel] at this
      exact Ideal.mul_mono_right inf_le_right this
    rw [Ideal.mul_sup] at this
    obtain ⟨j', hj', _, hy, e'⟩ := Submodule.mem_sup.1 this
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_mul_span_singleton.1 hy
    refine Ideal.mem_comap.2 (Submodule.mem_sup.2 ⟨x a - z, reg _ ?_, z, hz, sub_add_cancel _ _⟩)
    convert J.add_mem hj (Ideal.mul_le_inf hj').2 using 1
    linear_combination -e - e'
  refine Ideal.Quotient.eq_zero_iff_mem.1 ((Submodule.mem_bot R).1 ?_)
  rw [← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ ne, Submodule.mem_iInf]
  intro k
  rw [Ideal.smul_top_eq_map]
  refine Ideal.mem_quotient_iff_mem_sup.2 ?_
  simpa only [Ideal.map_sup, Ideal.map_pow, sup_comm] using key k
end IsAlong

theorem comap_map_of_flat {g : A →+* B} (hg : g.Flat) {P : Ideal A} (hP : P.IsPrime) (ne : P.map g ≠ ⊤) : (P.map g).comap g = P := by
  let := g.toAlgebra
  have : Module.Flat A B := hg
  refine Ideal.le_comap_map.antisymm' fun a ha => not_not.1 fun n => ne ((Ideal.eq_top_iff_one _).2 (FlatColon.prime hP n ?_))
  rwa [mul_one]

end ArtinAllFields.Sheet
