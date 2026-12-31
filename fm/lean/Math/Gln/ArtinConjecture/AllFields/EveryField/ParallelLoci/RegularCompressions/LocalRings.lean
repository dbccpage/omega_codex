import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
namespace ArtinAllFields.EF.ParallelLoci.RegularCompressions
open IsLocalRing LocalRingUniversalProperty
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {J Y 𝔭 : Ideal R} {G : ℕ → Ideal R} {w : R} {m : ℕ} {y : R →+* A}

theorem exists_germ [IsNoetherianRing (R ⧸ J)] (q : 𝔭.IsPrime) (l : J ≤ 𝔭) : ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A) (y : R →+* A),
    IsGerm J 𝔭 y ∧ ∀ {B : Type} [CommRing B] (x : R →+* B), J ≤ RingHom.ker x → (∀ r ∉ 𝔭, IsUnit (x r)) → ∃ j : A →+* B, j.comp y = x := by
  obtain ⟨P, _, i⟩ : ∃ P : Ideal (R ⧸ J), P.IsPrime ∧ ∀ r, Ideal.Quotient.mk J r ∉ P ↔ r ∉ 𝔭 :=
    ⟨𝔭.map (Ideal.Quotient.mk J), Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker]), fun _ => (Ideal.mem_quotient_iff_mem l).not⟩
  refine ⟨Localization.AtPrime P, inferInstance, inferInstance, inferInstance, (algebraMap _ _).comp (Ideal.Quotient.mk J),
    ⟨q, (IsLocalization.AtPrime.isUnit_to_map_iff _ P _).trans (i _), fun x => ?_, @fun r => ?_⟩, fun x k u => ?_⟩
  · obtain ⟨⟨⟨a⟩, ⟨b⟩, m⟩, e⟩ := IsLocalization.surj P.primeCompl x
    exact ⟨a, b, (i b).1 m, (mul_comm _ _).trans e⟩
  · rw [sat_iff q, RingHom.comp_apply, IsLocalization.map_eq_zero_iff P.primeCompl, Subtype.exists, Ideal.Quotient.mk_surjective.exists]
    exact exists_congr fun u => exists_prop.trans (and_congr (i u) (Ideal.Quotient.eq_zero_iff_mem (a := u * r)))
  · exact ⟨IsLocalization.lift (M := P.primeCompl) (g := Ideal.Quotient.lift J x k) (by rintro ⟨⟨r⟩, m⟩; exact u r ((i r).1 m)), by rw [← RingHom.comp_assoc, IsLocalization.lift_comp]; rfl⟩

theorem germ_comap [IsLocalRing A] (g : IsGerm J 𝔭 y) : (maximalIdeal A).comap y = 𝔭 := Ideal.ext fun _ => g.unit.not_left

theorem ker_res [IsLocalRing A] (h : (maximalIdeal A).comap y = 𝔭) : RingHom.ker ((residue A).comp y) = 𝔭 := by rw [← RingHom.comap_ker, ker_residue, h]

variable (rb : IsRibbon w G Y)
include rb

theorem germ_ker (g : IsGerm (G m) 𝔭 y) (l : Y ≤ 𝔭) : RingHom.ker y = G m :=
  le_antisymm (fun r h => let ⟨u, a, b⟩ := (sat_iff g.prime).1 (g.ker.1 h); rb.cancel m r u (mt (@l u) a) b) fun _ => g.zero

theorem exists_generic [IsNoetherianRing (R ⧸ G m)] (pos : 0 < m) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsArtinianRing A) (y : R →+* A), (maximalIdeal A).comap y = Y ∧ RingHom.ker y = G m := by
  obtain ⟨A, _, _, _, y, g, -⟩ := exists_germ (J := G m) rb.prime ((rb.anti pos).trans rb.one.le)
  refine ⟨A, _, ‹_›, ?_, y, germ_comap g, germ_ker rb g le_rfl⟩
  rw [isArtinianRing_iff_isNilpotent_maximalIdeal, Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _), ← g.max, Ideal.map_le_iff_le_comap]
  intro r h
  obtain ⟨u, hu, s, e⟩ := rb.flat m r (rb.one.ge h)
  replace e := g.zero e
  rw [map_sub, sub_eq_zero, map_mul, map_mul] at e
  rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ (g.unit.2 hu), e]
  exact Ideal.mul_mem_right _ _ ⟨m, by simpa using g.zero ((rb.pow_mul m 0 1).2 (rb.zero.ge trivial))⟩

theorem exists_sub [IsNoetherianRing (R ⧸ G m)] [IsLocalRing B] {x : R →+* B} (c : (maximalIdeal B).comap x = Y) (k : RingHom.ker x = G m) (q : 𝔭.IsPrime) (l : Y ≤ 𝔭) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A) (y : R →+* A) (j : A →+* B), IsGerm (G m) 𝔭 y ∧ Function.Injective j ∧ j.comp y = x := by
  obtain ⟨A, _, _, _, y, g, un⟩ := exists_germ q (k.ge.trans ((Ideal.ker_le_comap x).trans (c.le.trans l)))
  obtain ⟨j, rfl⟩ := un x k.ge fun r h => not_not.1 fun u => h (l (c.le u))
  refine ⟨A, _, ‹_›, ‹_›, y, j, g, (injective_iff_map_eq_zero j).2 fun a z => ?_, rfl⟩
  obtain ⟨r, u, hu, rfl⟩ := g.assoc a
  rw [map_mul, (hu.map j).mul_right_eq_zero] at z
  rw [g.zero (k.le z), mul_zero]

end ArtinAllFields.EF.ParallelLoci.RegularCompressions
