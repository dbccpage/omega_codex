import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.FrobeniusSumTorsion
open ArtinSoluble ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal
variable {p : ℕ} [hp : Fact p.Prime]

theorem eps_eq_one_of_clKer {L : Subgroup (𝔾 p)} (mu : ∀ g ∈ L, (p : ℤ_[p]) ∣ eps p g - 1) {x : L}
    (hx : x ∈ clKer L Set.univ) : eps p (x : 𝔾 p) = 1 := by
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun m => ?_)
  let f : L →* (ZMod (p ^ m))ˣ :=
    (Units.map (PadicInt.toZModPow m).toMonoidHom).comp ((eps p).toMonoidHom.comp L.subtype)
  have hf : ∀ x, x ∈ f.ker ↔ (eps p x : ℤ_[p]) - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ m} := fun x => by
    rw [← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, map_one]; exact Units.ext_iff
  have : clKer L Set.univ ≤ f.ker := by
    refine sInf_le ⟨?_, Abelianization.commutator_subset_ker _, ⟨m, fun x => (hf _).2 (Ideal.mem_span_singleton.2 ?_)⟩,
      fun w hw => absurd (Set.mem_univ w) hw⟩
    · have := (IsUltrametricDist.isOpen_closedBall (1 : ℤ_[p]) (zpow_ne_zero (-m) (Nat.cast_ne_zero.2 hp.out.ne_zero))).preimage
          (f := fun x : L => (eps p x : ℤ_[p])) (Units.continuous_val.comp ((eps p).continuous.comp continuous_subtype_val))
      convert this
      ext x
      rw [SetLike.mem_coe, hf, ← PadicInt.norm_le_pow_iff_mem_span_pow]; rfl
    · simpa using (pow_dvd_pow _ m.le_succ).trans (dvd_sub_pow_of_dvd_sub (mu x x.2) m)
  simpa [f] using congrArg Units.val (this hx)

theorem eps_pow_of_tors {E : ImagQuad p} {F : Fld E} {v : F.Prime} {g : F.G} (h : g ∈ Tors v) :
    ∃ m : ℕ, 0 < m ∧ eps p (g : 𝔾 p) ^ m = 1 := by
  obtain ⟨hd, ht⟩ := h
  have hD : (g : 𝔾 p) ∈ v.D := ⟨hd, g.2⟩
  obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 ht
  refine ⟨m, hm, ?_⟩
  rw [cl_of_mem hD, ← map_pow] at e
  have := eps_eq_one_of_clKer (L := v.D) (fun g hg => F.mu g hg.2) ((QuotientGroup.eq_one_iff _).1 e)
  simpa using this

theorem exists_nontorsion_subsemigroup (D : Setting p) (v : WildPrime D.K) :
    ∃ (h : Dec v.1) (M : Set (Dec v.1)), (∀ x ∈ M, ∀ y ∈ M, x * y ∈ M) ∧ h ∈ M ∧
      (∀ y ∈ M, ↑y ∉ Tors v.1) ∧ ∀ g : Dec v.1, ↑g ∈ Tors v.1 → g * h ∈ M := by
  obtain ⟨γ, -, hγ⟩ := D.B.exists_place (show v.1.place ∈ pPlaces p from v.2)
  have unit : IsUnit ((1 + p ^ D.a : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hlt => ?_)
    rw [PadicInt.norm_natCast_lt_one_iff] at hlt
    have : p ∣ 1 := (Nat.dvd_add_left (dvd_pow_self p D.a_pos.ne')).1 hlt
    exact hp.out.ne_one (Nat.dvd_one.1 this)
  obtain ⟨u, hu⟩ := unit
  obtain ⟨s, hs, es⟩ := (D.eps_loc γ u).1 (by rw [hu]; push_cast; simp)
  have hD : (D.B.dec γ s) ∈ v.1.place.D := hγ ▸ D.B.mem_D.2 ⟨s, rfl⟩
  let h : Dec v.1 := ⟨⟨D.B.dec γ s, D.dec_mem_K γ hs⟩, hD⟩
  have he : eps p ((h : D.K.G) : 𝔾 p) = u := es
  have inf : ∀ m : ℕ, 0 < m → u ^ m ≠ 1 := fun m hm e => by
    have e' : (((1 + p ^ D.a) ^ m : ℕ) : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) := by
      rw [Nat.cast_pow, ← hu, ← Units.val_pow_eq_pow_val, e, Units.val_one, Nat.cast_one]
    have := Nat.cast_injective e'
    have := (Nat.pow_eq_one.1 this).resolve_right hm.ne'
    have : 0 < p ^ D.a := pow_pos hp.out.pos _
    omega
  refine ⟨h, {y | ∃ m b : ℕ, 0 < m ∧ 0 < b ∧ eps p ((y : D.K.G) : 𝔾 p) ^ m = u ^ b}, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨m, b, hm, hb, e⟩ y ⟨m', b', hm', hb', e'⟩
    refine ⟨m * m', b * m' + b' * m, Nat.mul_pos hm hm', Nat.add_pos_left (Nat.mul_pos hb hm') _, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, mul_pow, pow_mul, e, mul_comm m m', pow_mul, e', ← pow_mul, ← pow_mul, ← pow_add]
  · exact ⟨1, 1, one_pos, one_pos, by rw [he]⟩
  · rintro y ⟨m, b, hm, hb, e⟩ ht
    obtain ⟨k, hk, e'⟩ := eps_pow_of_tors ht
    refine inf (b * k) (Nat.mul_pos hb hk) ?_
    rw [pow_mul, ← e, ← pow_mul, mul_comm, pow_mul, e', one_pow]
  · intro g ht
    obtain ⟨k, hk, e'⟩ := eps_pow_of_tors ht
    exact ⟨k, k, hk, hk, by rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, mul_pow, e', one_mul, he]⟩

end ArtinAllFieldsProofs.FrobeniusSumTorsion
