import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
import Gln.ArtinConjecture.AllFields.EveryField.BaseField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspLineDefs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.ParallelLoci.FiniteHeckeLoci
open ArtinSoluble Gal RankInduction₂ LocalAtP NumberField
variable {p : ℕ} [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K)

theorem ofQ_smul (g : GQ) : Place.ofQ p (g • D.B.v₀) = D.B.place (ofAbsGaloisRat p g)⁻¹ := by
  rw [ArtinSoluble.L.Base.place, inv_inv, Place.ofAbsGaloisRat_smul_ofQ]

theorem wild_iff (P : QPlace) : Wild (D.K.prime (.ofQ p P)) ↔ ∃ g : GQ, g • D.B.v₀ = P := by
  rw [Wild, ← D.K.mover_smul, Place.smul_mem_pPlaces]
  refine ⟨fun h => QPlace.exists_smul_eq ?_, ?_⟩
  · rw [D.B.v₀_eq, D.B.toZ.char_inducedPlace]
    exact (Filter.Germ.const_inj.1 ((Place.char_ofSeq _).symm.trans h)).symm
  · rintro ⟨g, rfl⟩; rw [ofQ_smul]; exact D.B.place_mem _

theorem mem_V (g : GQ) : (D.K.prime (.ofQ p (g • D.B.v₀))).place ∈ D.V ↔ D.sgn (ofAbsGaloisRat p g) = 1 := by
  rw [← D.K.mover_smul, ← inv_inv (D.K.mover _), ofQ_smul, ← D.B.place_mul, D.place_mem_V, map_mul, D.sgn_inv, D.sgn_inv,
    D.sgn_F _ (D.K_le_F (D.K.mover_mem _)), mul_one]

theorem exists_real : ∃ a : AlgebraicIntegers₃, a.1 ∈ 𝔫.fld ∧ (∀ φ : Qb →+* ℂ, (φ a).im = 0) ∧ ∀ g : GQ, a ∈ (g • D.B.v₀).ideal ↔ D.sgn (ofAbsGaloisRat p g) = 1 := by
  let s := D.sgn.comp (ofAbsGaloisRat p)
  have le : 𝔫.fld.fixingSubgroup ≤ s.ker := fun g m => D.sgn_F (ofAbsGaloisRat p g) (D.K_le_F (by
    rw [𝔫.eq]; show toAbsoluteGalois p _ ∈ 𝔫.fld.fixingSubgroup; rwa [toAbsGaloisRat_ofAbsGaloisRat]))
  obtain ⟨L, _, e⟩ := C.Zeta.exists_field (Subgroup.isOpen_mono le 𝔫.fld.fixingSubgroup_isOpen)
  let q (g : GQ) := C.Zeta.pl L (g • D.B.v₀)
  have eq {g h} (k : s g = s h) : q g = q h := (C.Zeta.place_eq_iff_exists_smul L).2 ⟨h * g⁻¹, by
    rw [e, s.mem_ker, map_mul, map_inv, k, mul_inv_cancel], by rw [mul_smul, inv_smul_smul]⟩
  have one {g} (k : q 1 = q g) : s g = 1 := by
    obtain ⟨h, m, k⟩ := (C.Zeta.place_eq_iff_exists_smul L).1 k
    rw [one_smul] at k
    exact (mem_V D g).1 (k ▸ (mem_V D h).2 (e.le m))
  obtain ⟨a, m, out⟩ := Set.not_subset.1 ((Ideal.subset_union_prime_finite (I := (q 1).asIdeal) (f := fun g => (q g).asIdeal)
    ((Set.finite_range (Function.invFun s)).inter_of_left {g | s g ≠ 1}) 1 1 fun _ _ _ _ => inferInstance).not.2
    fun ⟨g, m, l⟩ => m.2 (one (IsDedekindDomain.HeightOneSpectrum.ext ((q 1).isMaximal.eq_of_le (q g).isPrime.ne_top l))))
  have fix {g} (k : s g = 1) : g (a.1 : Qb) = a.1 := e.ge k a.1
  refine ⟨algebraMap _ _ a, ?_, fun φ => ?_, fun g => ⟨fun h => by_contra fun k => ?_, fun k => ?_⟩⟩
  · rw [← InfiniteGalois.fixedField_fixingSubgroup 𝔫.fld]; exact fun g => fix (le g.2)
  · obtain ⟨g, rfl⟩ : ∃ g : GQ, _ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) Qb.toC φ (Subsingleton.elim _ _)
    have := fix (g := g * Qb.conj * g⁻¹) (D.sgn_F (ofAbsGaloisRat p _) (by rw [map_mul, map_mul, map_inv]; exact D.real _))
    exact Complex.conj_eq_iff_im.1 ((Qb.toComplex_conj _).symm.trans (congrArg Qb.toC (g.eq_symm_apply.2 this)))
  · have i : s (Function.invFun s (s g)) = s g := Function.invFun_eq ⟨g, rfl⟩
    exact out (Set.mem_iUnion₂.2 ⟨_, ⟨⟨s g, rfl⟩, i.trans_ne k⟩, by rw [eq i]; exact h⟩)
  · rw [eq (s.map_one.trans k.symm)] at m; exact m

theorem exists_spaced (n b : ℕ) : ∃ k : D.K.Prime → ℕ → ℤ, 𝔫.Spaced (fun v (i : Fin (n + 1)) => k v i) ∧
    (∀ v i j, i < j → if up v then k v j + 2 ≤ k v i else k v i + 2 ≤ k v j) ∧
    (∀ (v : WildPrime D.K) i, k v i = (if up v.1 then 1 else -1) * k (base D v) i) ∧ ∀ v i h, (RankInduction₂.blk D b).wt v i = some h → k v i = h := by
  obtain ⟨a, mem, re, ha⟩ := exists_real D 𝔫
  obtain ⟨m, two, lt⟩ : ∃ m, 2 ≤ m ∧ 2 * D.K.d * (n + 1) * (D.κ * (D.b + b + n)) < m := ⟨_ + 2, by omega, Nat.lt_add_of_pos_right two_pos⟩
  refine ⟨fun v i => (if up v then 1 else -1) * (if v.place ∈ D.V then D.κ else m) * (D.b + b - i),
    ⟨a, _, m, mem, re, lt, fun q => ?_, ?_⟩, fun v i j l => ?_, fun v i => ?_, fun v i h e => ?_⟩
  · obtain ⟨g, e⟩ := D.sgn_onto (if q then 1 else -1)
    have := D.sgn_F _ (D.K_le_F (D.fixed_K (ofAbsGaloisRat p (toAbsoluteGalois p g) * g⁻¹) (by simp)))
    rw [map_mul, map_inv, mul_inv_eq_one] at this
    refine ⟨_, (wild_iff D _).2 ⟨toAbsoluteGalois p g, rfl⟩, ?_⟩
    rw [ha, this, e]
    split_ifs with h
    exacts [iff_of_true rfl h, iff_of_false (by decide) h]
  · rintro P _ rfl w i
    obtain ⟨g, rfl⟩ := (wild_iff D P).1 w
    have : |(D.b + b - i.1 : ℤ)| ≤ D.b + b + n := abs_le.2 (by omega)
    have := mul_le_mul_of_nonneg_left this D.κ.cast_nonneg
    simp only [ha, mem_V]
    split_ifs <;> simp [abs_mul, this]
  · have := D.two_le_κ
    zify at l this two
    dsimp only
    split_ifs <;> nlinarith
  · have : (base D v).1.place ∈ D.V ↔ v.1.place ∈ D.V := (base_spec v).2.2.2.2
    simp only [this, (base_spec v).1, if_true]; ring
  · obtain ⟨c, e⟩ := Option.ite_some_none_eq_some.1 e
    simpa only [if_pos (show v.1.place ∈ D.V from c.1)] using e

end ArtinAllFields.EF.ParallelLoci.FiniteHeckeLoci
