import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.TautologicalCharacterTwist
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.GroupDeterminant
noncomputable section
namespace ArtinSoluble.L.SliceTheory.Inst
open IsLocalRing Iwasawa Fix.Grp
open MonoidAlgebra (single mapRingHom)
variable {p : ℕ} [Fact p.Prime] {U G H Λ : Type} [CommGroup U] [Fintype U] (hU : IsPGroup p U)
variable [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommRing Λ] [CA.IsCNL Λ]
  [PComplete p Λ] {E : Edge p G} {F : Edge p H} {φ : G →ₜ* H}

theorem tw_one (x : E.𝔸 Λ) : tw hU 1 E.isHom_id x = single 1 x := by
  have k : tw₀ Λ hU (.id G) 1 = MonoidAlgebra.singleOneRingHom := (exists_tw₀ Λ hU (.id G) 1).unique (by simp) (by simp)
  refine DFunLike.congr_fun (Bdry.hom_ext (rad U (E.𝕀 Λ)) (F' := MonoidAlgebra.singleOneRingHom) (fun y hy => ?_) fun y => ?_) x
  · rw [tw_algebraMap]; exact I_le Λ hU 1 E.isHom_id hy
  · simp [tw_algebraMap, k]

theorem dvd_prod_twist [IsDomain Λ] {ζ : Λ} (hζ : IsPrimitiveRoot ζ p) (η : G →* Λˣ) (hη : ∀ (i : ℕ) g, ((η ^ i) g : Λ) - 1 ∈ maximalIdeal Λ) (pw : ∀ g, η g ^ p = 1) (x) :
    (p : E.𝔸 Λ) ∣ ∏ i ∈ Finset.range p, E.twist (η ^ i) (hη i) x - x ^ p := by
  let _ := Fintype.ofFinite (rootsOfUnity p Λ)
  have c := hζ.card_rootsOfUnity.trans (pow_one p).symm
  have hU := IsPGroup.of_card c
  rw [Nat.card_eq_fintype_card] at c
  let α (i : ℕ) := (rootsOfUnity p Λ).subtype ^ i
  have v (π : G →* _) (i) := ((val_tw hU π E.isHom_id (.id Λ) (α i) x).trans (E.spec_id _)).trans (congrArg _ (E.spec_id x))
  have v₀ := (v 1 0).trans (Eq.trans (by simp only [α, pow_zero, MonoidHom.one_comp]) (v (η.codRestrict (rootsOfUnity p Λ) pw) 0).symm)
  replace v (i) : _ = E.twist (η ^ i) (hη i) x := v (η.codRestrict (rootsOfUnity p Λ) pw) i
  rw [tw_one, val_single, map_one, mul_one, E.spec_id] at v₀
  generalize tw hU _ E.isHom_id x = y at v v₀
  have s (χ) : val (E.spec (.id Λ)) χ y = ∑ u, (MonoidAlgebra.basis _ (E.𝔸 Λ)).repr y u * χ u := by
    conv_lhs => rw [← (MonoidAlgebra.basis _ (E.𝔸 Λ)).sum_repr y, map_sum]
    simp [E.spec_id]
  convert Z.dvd_groupDet_sub c ((MonoidAlgebra.basis _ (E.𝔸 Λ)).repr y) using 2
  · rw [Z.groupDet_eq_prod (algebraMap Λ _) (α := fun i : Fin p => (Units.coeHom Λ).comp (α i))
      (fun i j e => Fin.ext (hζ.pow_inj i.2 j.2 (DFunLike.congr_fun e hζ.toRootsOfUnity))) (c.trans (by simp)), Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ => (v i).symm.trans (s _)
  · rw [v₀, s]; simp [α]

variable {𝔫 : Ideal (E.𝔸 Λ)} [pr : 𝔫.IsPrime] (le : E.𝕀 Λ ≤ 𝔫) {x : E.𝔸 Λ} (n : x ∉ 𝔫)
include le n

theorem primitive_map (h : E.IsHom F φ) (sur : Function.Surjective φ) (hD : F.D ≤ E.D.map φ.toMonoidHom) {X : Set G}
    (ker : φ.toMonoidHom.ker = (Subgroup.closure X).topologicalClosure) (hX : ∀ g ∈ X, (E.univ Λ g).1 - 1 ∈ 𝔫) : (Edge.map h (.id Λ) x).Primitive := by
  rintro ⟨m, hm⟩
  obtain ⟨a, i, ha⟩ := Bdry.approx_one (x ^ m)
  refine n (pr.mem_of_pow_mem m ((𝔫.sub_mem_iff_left (𝔫.mul_mem_right _ ?_)).1 (le ha)))
  have := (Edge.extends_map (.id Λ) h).mem ha
  rw [map_sub, map_pow, Submodule.sub_mem_iff_right _ hm, map_mul,
    Ideal.mul_unit_mem_iff_mem _ (((IsUnit.of_mul_eq_one_right _ (Bdry.T_mul_inv _ _)).pow i).map _), Edge.map_algebraMap,
    Bdry.algebraMap_mem_ideal] at this
  have sub : F.I Λ ≤ (E.I Λ).map (push Λ φ) := F.I_le (fun a m => by simpa using Ideal.mem_map_of_mem (push Λ φ) (E.algebraMap_mem_I m)) fun d md e => by
    obtain ⟨d, m, rfl⟩ := hD md
    simpa using Ideal.mem_map_of_mem (push Λ φ) (E.of_sub_one_mem_I Λ m ((h.ker d m).1 e))
  have : a ∈ ((E.I Λ).map (push Λ φ)).comap (push Λ φ) := sub (by simpa using this)
  rw [Ideal.comap_map_of_surjective' _ (push_surjective (p := p) sur), ker_push (p := p)] at this
  refine (sup_le (Ideal.map_le_iff_le_comap.1 le) ?_ : _ ≤ 𝔫.comap (algebraMap _ _)) this
  change augIdeal Λ (φ.toMonoidHom.ker : Set G) ≤ _
  rw [ker, augIdeal_topologicalClosure (p := p)]
  exact augIdeal_le.2 fun g m => by simpa using hX g m

end ArtinSoluble.L.SliceTheory.Inst
