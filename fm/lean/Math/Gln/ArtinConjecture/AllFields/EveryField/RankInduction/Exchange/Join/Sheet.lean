import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.NeighbourhoodDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.OrderingAction
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.SheetLemmas.SheetOverWeights
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂
open CategoryTheory IsLocalRing Gal Ex Function
open Pat (OO ultraLimitHom StageIndex₂)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W A B B' H K : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S : D.K.Lev}
  [CommRing A] [CommRing B] [CommRing B'] [CommRing H] [Field K]
  {𝔶 𝔭 : Ideal (𝒰 (OO W) D.K n)}

theorem Ex.SheetLemmas.regular (𝔣 : Frame W n S) : IsRegularLocalRing (OO 𝔣.Λ) :=
  let ⟨e, _⟩ := 𝔣.exists_equiv
  let ⟨f, _⟩ := Ser.exists_equiv (O := OO W) (σ := Fin 𝔣.r)
  .of_ringEquiv (e.trans f.toRingEquiv).symm

theorem Ex.SheetLemmas.exists_scalar (𝔣 : Frame W n S) (c : OO W) : ∃ a, 𝔣.ι a = algebraMap _ _ c :=
  let ⟨e, h⟩ := 𝔣.exists_equiv; ⟨e.symm (algebraMap _ _ c), by rw [h, e.apply_symm_apply, AlgHom.commutes]⟩

theorem Ex.SheetLemmas.exists_wt (𝔣 : Frame W n S) (v g i h) : ∃ a, 𝔣.ι a - ((uT (OO W) D.K n).δ v g i - epow (OO W) g.1 h) ∈ rel₀ _ n S := by
  obtain ⟨a, e⟩ : ∃ a, 𝔣.ι a = epow (OO W) g.1 h := exists_scalar 𝔣 _
  exact ⟨𝔣.δR v g i - a, by rw [map_sub, e, sub_sub_sub_cancel_right]; exact 𝔣.δ v g i⟩

theorem Frame.exists_nbhd (𝔣 : Frame W n S) {J 𝔮 : Ideal (𝕋 (OO W) D.K n)} (fin : ((Ideal.Quotient.mk J).comp 𝔣.ι).Finite) (rl : rels _ D n S ≤ J) (q : 𝔮.IsPrime) (l : J ≤ 𝔮)
    (h0 : (p : 𝕋 (OO W) D.K n) ∉ 𝔮)
    (un : ∀ d ∈ Tan (Ideal.Quotient.mkₐ (OO W) 𝔮) (rels (OO W) D n S), (∀ c : TCo D.K n, (∀ v i, c = .a v i → v.1 ∈ S.primes) → d (Ser.X _ c) = 0) → d = 0) :
    ∃ (N : _) (B H : Type) (_ : CommRing B) (_ : CommRing H) (_ : IsCNL B) (ρ : _) (π : B →+* H) (g : _), IsNbhd 𝔣.ι N 𝔮 ρ π g ∧ rel₀ _ n S ≤ N ∧
      (∀ σ : CharacterOrdering D n, N.comap (permuteCharacters _ σ) ≤ J) ∧ IsRegularLocalRing B ∧ ρ 𝔣.wInLimitRing ∉ maximalIdeal B ^ 2 ∧ NeighbourhoodExistence.Lifts ρ := by
  have := SheetLemmas.regular 𝔣
  have r0 : rel₀ _ n S ≤ rels (OO W) D n S := le_sup_left.trans le_sup_left
  obtain ⟨N, fin, mem⟩ := SheetLemmas.finite_inf (ι := 𝔣.ι) (fun σ : CharacterOrdering D n => (Ideal.Quotient.mk J).comp (permuteCharacters (OO W) σ).toRingHom) fun σ => by
    have s : Surjective (𝔣.framePermuteCharacters σ) := fun a => ⟨𝔣.framePermuteCharacters σ⁻¹ a, by rw [← RingHom.comp_apply, ← 𝔣.framePermuteCharacters_mul, mul_inv_cancel, 𝔣.framePermuteCharacters_one, RingHom.id_apply]⟩
    exact SheetLemmas.finite_twist fin s fun a => rl (r0 (𝔣.iota_framePermuteCharacters σ a))
  have mem (r) : r ∈ N ↔ ∀ σ : CharacterOrdering D n, permuteCharacters (OO W) σ r ∈ J := (mem r).trans (forall_congr' fun _ => Ideal.Quotient.eq_zero_iff_mem)
  have le : N ≤ 𝔮 := fun r m => l (by simpa only [permuteCharacters_one, AlgHom.id_apply] using (mem r).1 m 1)
  have ge : rels _ D n S ≤ N := fun r m => (mem r).2 fun σ => rl ((comap_permuteCharacters_rels σ).ge m)
  obtain ⟨B, H, _, _, c, ρ, π, g, reg, nb, li⟩ := exists_isNbhd' fin q le (SheetLemmas.charZero q h0) (SheetLemmas.unram fin q le (SheetLemmas.charZero q h0) fun d hd c z x => by
    obtain ⟨d', h, e⟩ := Smo.Der.tan (g := Ideal.Quotient.mkₐ (OO W) 𝔮) (s := rels (OO W) D n S) hd (fun a => (SheetLemmas.exists_scalar 𝔣 a).elim fun b e => e ▸ c b) fun x m => z x (ge m)
    rw [← e, un d' h fun v k => ?_, LinearMap.zero_apply]
    obtain ⟨a, m⟩ := 𝔣.exists_var k
    rw [e, ← c a, ← sub_add_cancel (𝔣.ι a) (Ser.X _ v), hd.add, z _ (ge (r0 m)), zero_add])
  refine ⟨N, B, H, _, _, c, ρ, π, g, nb, r0.trans ge, fun σ r m => ?_, reg, ?_, li⟩
  · have := (mem _).1 (Ideal.mem_comap.1 m) σ⁻¹
    rwa [← AlgHom.comp_apply, ← permuteCharacters_mul, inv_mul_cancel, permuteCharacters_one] at this
  · obtain ⟨d, hd, e⟩ := Ser.exists_tan (.id (OO W) (𝕋 (OO W) D.K n)) fun _ => 1
    exact SheetLemmas.notMem_sq nb (d := d) ⟨d.map_add, hd.1⟩ (by rw [𝔣.iota_wR]; exact e _)

theorem Frame.exists_frame_weight_generators (𝔣 : Frame W n S) (U : IsUnobstructed₃ 𝔶 S) (fin : ((Ideal.Quotient.mk (hecke (Cond.locus {} 𝔶 S))).comp 𝔣.ι).Finite)
    (h : Inner (Cond.locus {} 𝔶 S) 𝔭 𝔶) (𝔠 : Cond D.K) :
    ∃ (m : ℕ) (t : Fin m → OO 𝔣.Λ) (d : Fin m → Tan (Ideal.Quotient.mkₐ (OO W) (hecke 𝔭)) (hecke (Cond.locus {} 𝔶 S))),
      𝔣.weightIdeal₂ 𝔠 = .span (Set.range t) ∧ (Matrix.of fun i k => (d i).1 (𝔣.ι (t k))).det ≠ 0 := by
  have := SheetLemmas.regular 𝔣
  obtain ⟨κ, ret, z, wt⟩ := 𝔣.exists_retr
  obtain ⟨m, t, d, w, e, det⟩ := SheetLemmas.exists_relWt_generators U (SheetLemmas.noeth fin) h (κ := κ) (fun a => ⟨_, RingHom.congr_fun ret a⟩) z 𝔠
  refine ⟨m, fun k => κ (t k), d, (wt 𝔠).symm.trans e, ?_⟩
  suffices ∀ i k, (d i).1 (𝔣.ι (κ (t k))) = (d i).1 (t k) by simpa only [this] using det
  intro i k
  obtain ⟨v, g, j, x, e⟩ := w k
  obtain ⟨a, m⟩ := SheetLemmas.exists_wt 𝔣 v g j x
  rw [← e] at m
  rw [← (RingHom.sub_mem_ker_iff κ).1 (z m), ← κ.comp_apply, ret, RingHom.id_apply, ← sub_eq_zero, ← LinearMap.map_sub]
  exact (d i).2.2 _ (SheetLemmas.rel₀_le U m)

theorem Ex.at_blk (U : IsUnobstructed₃ 𝔶 S) (σ : CharacterOrdering D n) (b) : (σ.blk b).At 𝔶 ∧ Cond.locus {} 𝔶 S ≤ (σ.blk b).locus 𝔶 S := SheetLemmas.at_blk U σ b

theorem Frame.sat_frame_weightIdeal (𝔣 : Frame W n S) {A : D.Cls} (y : IsBase A 𝔶) (hS : D.IsLevel A.set S) (U : IsUnobstructed₃ 𝔶 S) [IsNoetherianRing (_ ⧸ hecke (Cond.locus {} 𝔶 S))]
    {σ : CharacterOrdering D n} (h : Inner ((σ.blk b).locus 𝔶 S) 𝔭 𝔶) :
    sat (hecke (Cond.locus {} 𝔶 S) ⊔ (𝔣.weightIdeal₂ (σ.blk b)).map 𝔣.ι) (hecke 𝔭) = hecke ((σ.blk b).locus 𝔶 S) := by
  rw [← SheetLemmas.sat_sup_relWt U y hS h]
  refine congrArg (sat · _) (le_antisymm (sup_le le_sup_left (Ideal.map_comap_le.trans (sup_le_sup_right (SheetLemmas.rel₀_le U) _))) (sup_le le_sup_left (Ideal.span_le.2 fun r k => ?_)))
  have ⟨v, g, i, x, _, _, e⟩ := k
  obtain ⟨a, m⟩ := SheetLemmas.exists_wt 𝔣 v g i x
  rw [← e] at m
  exact (Submodule.sub_mem_iff_right _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem 𝔣.ι (I := 𝔣.weightIdeal₂ _) (x := a)
    ((Submodule.sub_mem_iff_left _ (Ideal.mem_sup_right (Ideal.subset_span k))).1 (Ideal.mem_sup_left m))))).1 (Ideal.mem_sup_left (SheetLemmas.rel₀_le U m))

theorem Ex.exists_clear (U : IsUnobstructed₃ 𝔶 S) (b) : ∃ 𝔵 : Ideal _, 𝔵.IsPrime ∧ hecke ((blk D b).diag.locus 𝔶 S) ≤ 𝔵 ∧ (p : 𝕋 (OO W) D.K n) ∈ 𝔵 ∧
    ∀ (v : WildPrime D.K) (I J : Finset (Fin (n + 1))), (∃ i ∈ J, i ∉ I ∧ b + 2 * D.b < i) →
      ∃ g : Dec v.1, g.1.1 ∈ v.1.place.I ∧ ∏ i ∈ I, (uT _ D.K n).δ v g i - ∏ i ∈ J, (uT _ D.K n).δ v g i ∉ 𝔵 := SheetLemmas.exists_clear U b

end ArtinAllFields.EF.RankInduction₂
