import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Part07

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField Module
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
open ProPGrothendieck.AbsoluteGenusZero.N.Pf
variable {l : ℕ} [Fact l.Prime] {Ω κ F F' : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] [Field F'] [Algebra Ω F'] [Algebra F F'] [IsScalarTower Ω F F'] {b : ConstantFieldWithResidueMap l Ω κ}
theorem c1_pi (M : GaussModel b F) (M' : GaussModel b F') (ht : M'.t = algebraMap F F' M.t) (w : Fin M'.n) : ∃ i, (M'.V w).comap (algebraMap F F') = M.V i := by
  obtain ⟨i, e⟩ := (M.ff.2.2.2 _).1 ((gauss_algebraMap_iff_comap M.t (M'.V w)).1 (by rw [← ht]; exact (M'.ff.2.2.2 _).2 ⟨w, rfl⟩))
  exact ⟨i, e.symm⟩
theorem c1_up (M : GaussModel b F) (M' : GaussModel b F') (ht : M'.t = algebraMap F F' M.t) (i : Fin M.n) : ∃ w, (M'.V w).comap (algebraMap F F') = M.V i := by
  obtain ⟨V', e⟩ := c1_ext (M.V i) (algebraMap F F')
  obtain ⟨w, rfl⟩ := (M'.ff.2.2.2 V').1 (by rw [ht]; exact (gauss_algebraMap_iff_comap M.t V').2 (by rw [e]; exact (M.ff.2.2.2 _).2 ⟨i, rfl⟩))
  exact ⟨w, e⟩
theorem cyclicCover_split_of_power (M : GaussModel b F) (M' : GaussModel b F') {q : ℕ} (hq : q.Prime) (ql : q ≠ l) (c : PadicSections.O.CycCov (k := Ω) (F := F) q F') (ht : M'.t = algebraMap F F' M.t) {i : Fin M.n}
    (pw : ∃ h, (M.V i).valuation (h ^ q / c.f - 1) < 1) : ∃ f : Fin q → Fin M'.n, Function.Injective f ∧ ∀ k, (M'.V (f k)).comap (algebraMap F F') = M.V i := by
  have aΩ : IsAlgClosed Ω := b.ok.1.1
  have cz : CharZero Ω := RingHom.charZero b.j
  have nz : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω q
  obtain ⟨h, hh⟩ := pw
  obtain ⟨w0, ov⟩ := c1_up M M' ht i
  have f0 := c1_f0 M.ff.1 c
  have hζF : IsPrimitiveRoot (algebraMap Ω F ζ) q := hζ.map_of_injective (algebraMap Ω F).injective
  have hζ' : IsPrimitiveRoot (algebraMap Ω F' ζ) q := hζ.map_of_injective (algebraMap Ω F').injective
  choose σ hσ using fun k : Fin q => c1_aut hq c.pow c.gen c.deg hζF (ξ := algebraMap Ω F ζ ^ k.1) (by rw [← pow_mul, mul_comm, pow_mul, hζF.pow_eq_one, one_pow])
  have sc : ∀ k (x : Ω), σ k (algebraMap Ω F' x) = algebraMap Ω F' x := fun k x => by rw [IsScalarTower.algebraMap_apply Ω F F', (σ k).commutes]
  have g0 : LiesOverGaussPoint₂ b M'.t (M'.V w0) := (M'.ff.2.2.2 _).2 ⟨w0, rfl⟩
  have gs : ∀ k, LiesOverGaussPoint₂ b M'.t ((M'.V w0).comap (σ k).toAlgHom.toRingHom) := fun k =>
    ⟨fun x => by
      rw [ValuationSubring.mem_comap]
      show σ k (algebraMap Ω F' x) ∈ _ ↔ _
      rw [sc]; exact g0.1 x, fun x hx => by
      rw [valuation_comap_eq_one_iff₂]
      show (M'.V w0).valuation (σ k (M'.t - algebraMap Ω F' x)) = 1
      rw [map_sub, sc, ht, (σ k).commutes, ← ht]; exact g0.2 x hx⟩
  choose W hW using fun k => (M'.ff.2.2.2 _).1 (gs k)
  refine ⟨W, Function.Injective.of_lt_imp_ne fun j k lt e => ?_, fun k => ?_⟩
  swap
  · rw [hW k, ← ov]
    ext x
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    show σ k (algebraMap F F' x) ∈ _ ↔ _
    rw [(σ k).commutes]
  have U : (M'.V w0).comap (σ j).toAlgHom.toRingHom = (M'.V w0).comap (σ k).toAlgHom.toRingHom := by rw [← hW j, ← hW k, e]
  have vu : (M.V i).valuation (h ^ q / c.f) = 1 := by
    have := Valuation.map_one_add_of_lt _ hh
    rwa [add_sub_cancel] at this
  have u0 := ((c1_v1 _).1 vu).1
  have h0 : h ≠ 0 := fun e => u0 (by simp [e, hq.ne_zero])
  have lt' : (M.V i).valuation (c.f / h ^ q - 1) < 1 := by
    have e : c.f / h ^ q - 1 = -(h ^ q / c.f - 1) / (h ^ q / c.f) := by first | (field_simp; ring) | field_simp
    rw [e, map_div₀, vu, div_one, Valuation.map_neg]; exact hh
  have vz : (M'.V w0).valuation ((c.y / algebraMap F F' h) ^ q - 1) < 1 := by
    rw [show (c.y / algebraMap F F' h) ^ q - 1 = algebraMap F F' (c.f / h ^ q - 1) by rw [div_pow, c.pow, map_sub, map_div₀, map_pow, map_one], ← valuation_comap_lt_one_iff₃, ov]
    exact lt'
  obtain ⟨m, -, hm⟩ := exists_valuation_sub_rootOfUnity_lt_one (M'.V w0) hq.pos hζ' vz
  have v1 : (M'.V w0).valuation (algebraMap Ω F' ζ) = 1 := valuation_eq_one_of_pow_eq_one₄ _ hq.ne_zero (by rw [← map_pow, hζ'.pow_eq_one, map_one])
  have key : ∀ k : Fin q, ((M'.V w0).comap (σ k).toAlgHom.toRingHom).valuation (c.y / algebraMap F F' h - algebraMap Ω F' ζ ^ (k.1 + m)) < 1 := fun k => by
    rw [valuation_comap_lt_one_iff₃]
    show (M'.V w0).valuation (σ k (c.y / algebraMap F F' h - algebraMap Ω F' ζ ^ (k.1 + m))) < 1
    rw [show σ k (c.y / algebraMap F F' h - algebraMap Ω F' ζ ^ (k.1 + m)) = algebraMap Ω F' ζ ^ k.1 * (c.y / algebraMap F F' h - algebraMap Ω F' ζ ^ m) by
      rw [map_sub, map_div₀, hσ, (σ k).commutes, map_pow, map_pow, sc, ← IsScalarTower.algebraMap_apply, pow_add]; ring, map_mul, map_pow, v1, one_pow, one_mul]
    exact hm
  have d := Valuation.map_sub_lt _ (key j) (U ▸ key k)
  rw [sub_sub_sub_cancel_left, valuation_comap_lt_one_iff₃] at d
  have ζm : ζ ∈ b.O := ((c1_v1 _).1 (valuation_eq_one_of_pow_eq_one₄ b.O hq.ne_zero (by rw [← map_pow, hζ.pow_eq_one, map_one]))).2.1
  have d' : (M'.V w0).valuation (algebraMap Ω F' ((⟨ζ, ζm⟩ : b.O) ^ (k.1 + m) - ⟨ζ, ζm⟩ ^ (j.1 + m) : b.O)) < 1 := by
    have : σ j (algebraMap Ω F' ζ ^ (k.1 + m) - algebraMap Ω F' ζ ^ (j.1 + m)) = algebraMap Ω F' ((⟨ζ, ζm⟩ : b.O) ^ (k.1 + m) - ⟨ζ, ζm⟩ ^ (j.1 + m) : b.O) := by
      rw [map_sub, map_pow, map_pow, sc]; simp
    rw [← this]; exact d
  have r0 : b.r ((⟨ζ, ζm⟩ : b.O) ^ (k.1 + m) - ⟨ζ, ζm⟩ ^ (j.1 + m)) = 0 := by
    by_contra ne
    have := valuation_eq_one_of_red_ne_zero₂ M' w0 _ (by rw [(c1_rc M' w0 _).2]; exact (_root_.map_ne_zero _).2 ne)
    exact d'.ne this
  obtain ⟨t, t0, kt⟩ : ∃ t : ℕ, t ≠ 0 ∧ k.1 = j.1 + t := ⟨k.1 - j.1, (Nat.sub_pos_of_lt lt).ne', (Nat.add_sub_cancel' (le_of_lt lt)).symm⟩
  have cp : CharP κ l := ((hM0 l Ω F).2 κ b).1
  have qκ : (q : κ) ≠ 0 := fun z => ql ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 ((CharP.cast_eq_zero_iff κ l q).1 z)).symm
  have pq : (⟨ζ, ζm⟩ : b.O) ^ q = 1 := Subtype.ext hζ.pow_eq_one
  refine c1_mu b.r qκ (μ := (⟨ζ, ζm⟩ : b.O) ^ t) (by rw [← pow_mul, mul_comm, pow_mul, pq, one_pow]) (fun e => hζ.pow_ne_one_of_pos_of_lt t0 (by have := k.2; omega) (congrArg Subtype.val e)) ?_
  have rz : b.r ⟨ζ, ζm⟩ ≠ 0 := fun z => by
    have := congrArg b.r pq
    rw [map_pow, z, zero_pow hq.ne_zero, map_one] at this
    exact zero_ne_one this
  have r1 : b.r ⟨ζ, ζm⟩ ^ (k.1 + m) - b.r ⟨ζ, ζm⟩ ^ (j.1 + m) = 0 := by rw [← map_pow, ← map_pow, ← map_sub]; exact r0
  have e : b.r ⟨ζ, ζm⟩ ^ (j.1 + m) * (b.r ⟨ζ, ζm⟩ ^ t - 1) = 0 := by
    rw [kt] at r1
    rw [← r1]; ring
  rw [map_pow]
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left (pow_ne_zero _ rz))
end ProPGrothendieck.PlaceModelReduction.L.K
