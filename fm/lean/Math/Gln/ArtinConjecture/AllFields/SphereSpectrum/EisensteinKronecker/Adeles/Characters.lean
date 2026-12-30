import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.ContinuousMeasures
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.AdelicLine.Line
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AdelicCoordinates
noncomputable section
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂.AdelicCharacters₂
open PerfectRings Topology Filter NumberField
open ArtinSoluble.Z.K (Af Pl idem CMTypeData)
open ArtinSoluble.Z.K.Ad (val ev ev_idem val_eq)
variable {p : ℕ} [hp : Fact p.Prime] {E k J : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [Field k] [CharP k p]

theorem exists_generates (T : Set (Pl E)) : ∃ s : Finset (J → half T), Generates s ∧ ∀ u ∈ s, ∃ v : J → E, line (half T) v 1 = u := by
  classical
  obtain ⟨s, hs, nh⟩ := AdelicHalfLine.fg T (AdelicHalfLine.lat T)
  refine ⟨Finset.image₂ (fun (i : J) (u : half T) => (Pi.single i u : J → half T)) .univ s, fun C cl h => ?_, Finset.forall_mem_image₂.2 fun i _ u hu => ?_⟩
  · have key (i : J) : ∀ᶠ y : half T in 𝓝 0, Pi.single i y ∈ C := by
      choose! n n0 hn using Finset.forall_mem_image₂.1 h i (Finset.mem_univ i)
      obtain ⟨m, m0, dv⟩ : ∃ m, m ≠ 0 ∧ ∀ u ∈ s, n u ∣ m := ⟨_, Finset.prod_ne_zero_iff.2 n0, fun u => Finset.dvd_prod_of_mem n⟩
      let D := C.comap (m • AddMonoidHom.single (fun _ : J => half T) i)
      have le : AddSubgroup.closure (s : Set (half T)) ≤ D := (AddSubgroup.closure_le _).2 fun u hu => by
        obtain ⟨r, e⟩ := dv u hu
        show m • Pi.single i u ∈ C
        rw [e, mul_nsmul]; exact nsmul_mem (hn u hu) r
      have hD : (D : Set (half T)) ∈ 𝓝 0 := mem_of_superset nh (closure_minimal le (cl.preimage ((continuous_single (A := fun _ : J => half T) i).nsmul m)))
      filter_upwards [((continuous_const_smul (m : E)⁻¹).tendsto' (0 : half T) 0 (smul_zero _)).eventually_mem hD] with y hy
      have hy : m • Pi.single i ((m : E)⁻¹ • y) ∈ C := hy
      rwa [← Pi.single_smul, ← Nat.cast_smul_eq_nsmul E, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)] at hy
    filter_upwards [eventually_all.2 fun i => ((continuous_apply i).tendsto (0 : J → half T)).eventually (key i)] with y hy
    rw [← Finset.univ_sum_single y]
    exact C.sum_mem fun i _ => hy i
  · obtain ⟨a, rfl⟩ := (hs hu).2
    exact ⟨Pi.single i a, funext fun j => by simp [line_apply, Pi.single_apply]⟩

lemma exists_char [IsAlgClosed k] {Q : Type} [AddCommGroup Q] (x : Q) (ζ : Additive kˣ) (h : addOrderOf ζ ∣ addOrderOf x) :
    ∃ f : Q →+ Additive kˣ, f x = ζ := by
  have : DivisibleBy (Additive kˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} n0 a => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : k) (Nat.pos_of_ne_zero n0)
    exact ⟨.ofMul (Units.mk0 z (ne_zero_pow n0 (hz ▸ a.toMul.ne_zero))), Units.ext hz⟩
  have := AddGroup.divisibleByIntOfDivisibleByNat (Additive kˣ)
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible (Additive kˣ)).extension_property_addMonoidHom _ (QuotientAddGroup.kerLift_injective (zmultiplesHom Q x))
    (QuotientAddGroup.lift _ (zmultiplesHom _ ζ) fun n hn =>
      addOrderOf_dvd_iff_zsmul_eq_zero.1 ((Int.natCast_dvd_natCast.2 h).trans (addOrderOf_dvd_iff_zsmul_eq_zero.2 hn)))
  exact ⟨f, by simpa using show f ((1 : ℤ) • x) = (1 : ℤ) • ζ from DFunLike.congr_fun hf (QuotientAddGroup.mk 1)⟩

lemma forall_char_iff [IsAlgClosed k] [TopologicalSpace k] [DiscreteTopology k] {U : Type} [AddCommGroup U] [TopologicalSpace U] [Tate U] (l : U) :
    (∀ ξ : AddChar U k, Continuous ξ → ξ l = 1) ↔ ∀ N ∈ 𝓝 (0 : U), ∃ a : ℕ, p ^ a • l ∈ N := by
  refine ⟨fun h N hN => ?_, fun h ξ c => ?_⟩
  · obtain ⟨L, hL⟩ := Tate.small N hN
    have := QuotientAddGroup.discreteTopology (N := L.toAddSubgroup) L.isOpen
    have mem (n : ℕ) : addOrderOf (l : U ⧸ L.toAddSubgroup) ∣ n ↔ n • l ∈ L :=
      addOrderOf_dvd_iff_nsmul_eq_zero.trans (QuotientAddGroup.eq_zero_iff (n • l))
    obtain ⟨n, n0, hn⟩ := absorb_one l (Q := (· ∈ L)) L.mem_nhds_zero
    refine ⟨_, hL ((mem _).1 (Nat.eq_prime_pow_of_unique_prime_dvd (ne_zero_of_dvd_ne_zero n0 ((mem n).2 hn)) fun {q} hq dv => ?_).dvd)⟩
    by_contra ne
    have : NeZero (q : k) := ⟨CharP.cast_ne_zero_of_ne_of_prime k hq (Ne.symm ne)⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k q
    obtain ⟨ζ, rfl⟩ := hζ.isUnit hq.ne_zero
    obtain ⟨f, hf⟩ := exists_char (l : U ⧸ L.toAddSubgroup) (.ofMul ζ) (by rwa [addOrderOf_ofMul_eq_orderOf, ← orderOf_units, ← hζ.eq_orderOf])
    refine hζ.ne_one hq.one_lt ?_
    simpa [hf] using h ⟨fun y => ((f y).toMul : kˣ), by simp, by simp⟩
      ((continuous_of_discreteTopology (f := fun y => (((f y).toMul : kˣ) : k))).comp QuotientAddGroup.continuous_mk)
  · obtain ⟨a, ha : ξ _ = 1⟩ := h _ (((isOpen_discrete {1}).preimage c).mem_nhds ξ.map_zero_eq_one)
    exact (iterateFrobenius k p a).injective (by rw [map_one, ← ha, ξ.map_nsmul_eq_pow]; rfl)

lemma val_one {w : Pl E} {n : ℕ} (h : (n : 𝓞 E) ∉ w.asIdeal) : w.valuation E n = 1 := by
  simpa using (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := E) w).2 h

lemma pPrimary_iff_idempotent_mul_eq_zero {T : Set (Pl E)} (l : J → half T) :
    (∀ N ∈ 𝓝 (0 : J → half T), ∃ a : ℕ, p ^ a • l ∈ N) ↔ ∀ i, idem (ArtinAllFields.Cx.wild p E)ᶜ * (l i).1 = 0 := by
  have sm (n : ℕ) (i) : ((n • l) i).1 = n * (l i).1 := nsmul_eq_mul n (l i).1
  refine ⟨fun h i => ArtinSoluble.Z.K.Ad.ev_ext fun w => ?_, fun h N hN => ?_⟩
  · by_cases hw : w ∈ ArtinAllFields.Cx.wild p E
    · simp [ev_idem, hw]
    suffices ev w (l i).1 = 0 by simp [this]
    by_contra ne
    obtain ⟨a, ha⟩ := h {y | ‖ev w (y i).1‖ < ‖ev w (l i).1‖} ((isOpen_lt ((ArtinSoluble.Z.K.Ad.continuous_ev w).comp
      (continuous_subtype_val.comp (continuous_apply i))).norm continuous_const).mem_nhds (by simpa [zero_lt_iff] using ne))
    have one := (ArtinSoluble.Z.K.Ad.v_le (w := w) (z := 1) (m := (p : E))).1 (by rw [val_one hw, map_one])
    rw [norm_one, map_natCast] at one
    rw [Set.mem_setOf_eq, sm, map_mul, map_natCast, norm_mul, Nat.cast_pow, norm_pow] at ha
    exact ha.not_ge (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one))
  · have ind : IsInducing fun (y : J → half T) i => (y i).1 := .piMap fun _ => .subtypeVal
    have B := ind.basis_nhds (x := 0) (ArtinSoluble.Z.K.Ad.hasBasis_box (0 : J → Af E))
    obtain ⟨m, m0, sub⟩ := B.mem_iff.1 hN
    obtain ⟨n, n0, hn⟩ := absorb_one l (B.mem_of_mem m0)
    obtain ⟨a, r, hr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p hp.out.ne_one
    refine ⟨a, sub (ArtinSoluble.Z.K.Ad.mem_box.2 fun i w t => le_of_eq_of_le ?_ (ArtinSoluble.Z.K.Ad.mem_box.1 hn i w t))⟩
    simp only [sm, Pi.zero_apply, sub_zero, Nat.cast_mul, map_mul]
    by_cases hw : w ∈ ArtinAllFields.Cx.wild p E
    · obtain ⟨x, y, e⟩ : IsCoprime (p : 𝓞 E) r := (hp.out.coprime_iff_not_dvd.2 hr).cast
      rw [ArtinSoluble.Z.K.Ad.val_nat r, val_one (n := r) fun m => w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
        (e ▸ add_mem (Ideal.mul_mem_left _ _ hw) (Ideal.mul_mem_left _ _ m))), mul_one]
    · have : ev w (l i).1 = 0 := by simpa [ev_idem, hw] using congrArg (ev w) (h i)
      rw [val_eq (l i).1, this, map_zero, mul_zero, mul_zero]

theorem conn_subset_wild (X : CMTypeData E p) : X.conn ⊆ ArtinAllFields.Cx.wild p E := by
  rintro w ⟨σ, _, h⟩
  refine (h p).2 ?_
  rw [show ((p : 𝓞 E) : E) = p from rfl, map_natCast, map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  exact Padic.norm_p_lt_one

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂.AdelicCharacters₂
