import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.Existence
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ImaginaryQuadraticFields
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace BaseChangeAndInduction.QuadraticRadicalTower
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La AutomorphicTensorProduct

theorem gal_adj {r : Qb} {g : G} : g ∈ Gal (IntermediateField.adjoin ℚ {r}) ↔ g r = r := by
  refine ⟨fun h => mem_Gal.1 h r (IntermediateField.mem_adjoin_simple_self ℚ r), fun h => mem_Gal.2 fun x hx => ?_⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact h
  | algebraMap q => exact g.commutes q
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

theorem nat_dvd_mem {R : Type} [CommRing R] {I : Ideal R} {a b : ℕ} (h : a ∣ b) (ha : (a : R) ∈ I) : (b : R) ∈ I := by
  obtain ⟨e, rfl⟩ := h
  rw [Nat.cast_mul]; exact I.mul_mem_right _ ha

theorem ex_primes {k : Fld} [NumberField k] (R : Finset (AutomorphicTensorProduct.Pl k)) : ∃ (p₁ p₂ c₁ c₂ : ℕ) (r₁ r₂ : Qb), p₁.Prime ∧ p₂.Prime ∧
    4 * c₁ = p₁ + 1 ∧ 4 * c₂ = p₂ + 1 ∧ p₁ % 8 = 7 ∧ p₂ % 8 = 7 ∧ p₂ ∣ c₁ ∧ r₁ ^ 2 = -(p₁ : Qb) ∧ r₂ ^ 2 = -(p₂ : Qb) ∧
    ∀ v ∈ R, (c₁ : 𝓞 k) ∈ v.asIdeal ∧ (c₂ : 𝓞 k) ∈ v.asIdeal := by
  set M := ∏ v ∈ R, Ideal.absNorm v.asIdeal with hMd
  have hM : 0 < M := Finset.prod_pos fun v _ => Nat.pos_of_ne_zero (by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  obtain ⟨p₂, h2, ⟨a, ha⟩, r₂, hr₂, -⟩ := UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.exists_dp (⊥ : Fld) (8 * M) (by omega)
  have hp₂ := h2.pos
  obtain ⟨p₁, h1, ⟨b, hb⟩, r₁, hr₁, -⟩ := UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.exists_dp (⊥ : Fld) (8 * M * p₂)
    (by nlinarith [Nat.mul_le_mul hM hp₂])
  have ha' : p₂ + 1 = 8 * (M * a) := by rw [ha]; ring
  have hb' : p₁ + 1 = 8 * (M * p₂ * b) := by rw [hb]; ring
  refine ⟨p₁, p₂, 2 * (M * p₂ * b), 2 * (M * a), r₁, r₂, h1, h2, by omega, by omega, by omega, by omega,
    ⟨2 * M * b, by ring⟩, hr₁, hr₂, fun v hv => ?_⟩
  have hd : Ideal.absNorm v.asIdeal ∣ M := Finset.dvd_prod_of_mem _ hv
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 k) ∈ v.asIdeal := Ideal.absNorm_mem _
  exact ⟨nat_dvd_mem (hd.trans ⟨2 * p₂ * b, by ring⟩) h0, nat_dvd_mem (hd.trans ⟨2 * a, by ring⟩) h0⟩

theorem ex_max {p : ℕ} (hp : p.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P := by
  have hm : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible
  obtain ⟨Q, hQ, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) (Ideal.span {(p : ℤ)})
  refine ⟨Q, hQ, ?_⟩
  have : (p : ℤ) ∈ Q.under ℤ := by
    rw [← hl.over]; exact Ideal.mem_span_singleton_self _
  simpa [Ideal.under, Ideal.mem_comap] using this

theorem one_not {P : Ideal Zb} (hP : P.IsMaximal) {a b : ℕ} (h : a + 1 = b) (ha : (a : Zb) ∈ P) (hb : (b : Zb) ∈ P) :
    False := by
  subst h
  refine hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have := P.sub_mem hb ha
  simpa using this

theorem cond_nu (x : WeilDeligneTheory.Pt) (z : ℂ) : WeilDeligneTheory.cond x (nu x z) = 0 := by
  have h := WeilDeligneTheory.E.conductor_mul_normQuasicharacter (x := x) 1 z
  have e : (1 * WeilDeligneTheory.E.om x z : x.Kˣ →* ℂˣ) = WeilDeligneTheory.E.om x z := MonoidHom.ext fun a => one_mul _
  rw [e] at h
  show WeilDeligneTheory.cond x (WeilDeligneTheory.E.om x z) = 0
  rw [h]
  exact Nat.sInf_eq_zero.2 (Or.inl fun u _ _ => rfl)

theorem localChar_ne_unramified_of_ramified {k k' : Fld} [NumberField k] [NumberField k'] {s σ η} (C : CycExt k k' 2 s σ η) {v : AutomorphicTensorProduct.Pl k}
    (h : ¬ AutomorphicTensorProduct.UnrIn C.le v) (z : ℂ) : lch η v ≠ nu (WeilDeligneTheory.ptV k v) z := fun e => h (by
  obtain ⟨-, -, -, h4, -⟩ := AutomorphicTensorProduct.places k k' 2 s σ η C Nat.prime_two v
  refine h4.2 ?_
  have : WeilDeligneTheory.cond (WeilDeligneTheory.ptV k v) (η.loc v) = WeilDeligneTheory.cond (WeilDeligneTheory.ptV k v) (nu (WeilDeligneTheory.ptV k v) z) := congrArg _ e
  rw [this, cond_nu])

theorem card_one {K : Type} [Field K] [NumberField K]
    (h : Module.finrank ℚ K = 1 ∨ (Module.finrank ℚ K = 2 ∧ IsTotallyComplex K)) :
    Fintype.card (InfinitePlace K) = 1 := by
  have e1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  have e2 := InfinitePlace.card_add_two_mul_card_eq_rank K
  rcases h with h | ⟨h, t⟩
  · omega
  · have := IsTotallyComplex.nrRealPlaces_eq_zero K
    omega
end BaseChangeAndInduction.QuadraticRadicalTower
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace BaseChangeAndInduction.QuadraticRadicalTower
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La AutomorphicTensorProduct

theorem tr_bot : TR (⊥ : Fld) :=
  ⟨inferInstance, IsTotallyReal.ofRingEquiv (IntermediateField.botEquiv ℚ Qb).symm.toRingEquiv⟩

theorem splitImaginaryQuadraticTower_exists : QuadraticBaseChangeDatum.SplitImaginaryQuadraticTowerExists := by
  intro R
  obtain ⟨p₁, p₂, c₁, c₂, r₁, r₂, h1, h2, hc₁, hc₂, m₁, m₂, hd, hr₁, hr₂, hR⟩ := ex_primes (k := MaassForm.RatAsTotallyRealField.K) R
  have n₁ : r₁ ≠ 0 := UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.ne_zero_of_sq h1.ne_zero hr₁
  have n₂ : r₂ ≠ 0 := UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.ne_zero_of_sq h2.ne_zero hr₂
  have hne : p₁ ≠ p₂ := fun e => by
    obtain ⟨f, hf⟩ := hd
    have : p₂ ∣ 1 := (Nat.dvd_add_right (dvd_refl p₂)).1 (by rw [← e, e, ← e, ← hc₁, e, hf]; exact ⟨4 * f, by ring⟩)
    exact h2.one_lt.ne' (Nat.dvd_one.1 this)
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : Fld, E₀ = IntermediateField.adjoin ℚ {r₁} := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Fld, F = IntermediateField.adjoin ℚ {r₁ * r₂} := ⟨_, rfl⟩
  have gE₀ : ∀ g : G, g ∈ Gal E₀ ↔ g r₁ = r₁ := fun g => hE₀ ▸ gal_adj
  have gF : ∀ g : G, g ∈ Gal F ↔ g (r₁ * r₂) = r₁ * r₂ := fun g => hF ▸ gal_adj
  have iq : ImaginaryQuadratic E₀ := ⟨p₁, r₁, h1.pos, hr₁, hE₀⟩
  have trF : TR F := hF ▸ UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.tr_adj h1.pos h2.pos hr₁ hr₂
  obtain ⟨plus, cmE⟩ := plus_sup trF iq
  have cm0 : IsCMField E₀ := by
    have := (plus_sup tr_bot iq).2
    rwa [bot_sup_eq] at this
  obtain ⟨E, hE⟩ : ∃ E : Fld, E = F ⊔ E₀ := ⟨_, rfl⟩
  rw [← hE] at plus cmE
  have leE : E₀ ≤ E := hE ▸ le_sup_right
  letI i0 : NumberField E₀ := { to_finiteDimensional := hE₀ ▸ fd_adjoin r₁ }
  letI i1 : NumberField E := { to_finiteDimensional := plus.1 }
  have gE : ∀ g : G, g ∈ Gal E ↔ g r₁ = r₁ ∧ g r₂ = r₂ := fun g => by
    rw [hE, Q.gal_sup, Subgroup.mem_inf, gF, gE₀, map_mul]
    refine ⟨fun ⟨a, b⟩ => ⟨b, ?_⟩, fun ⟨a, b⟩ => ⟨by rw [a, b], a⟩⟩
    rw [b] at a
    exact mul_left_cancel₀ n₁ a
  obtain ⟨P₁, mP₁, hp₁⟩ := ex_max h1
  obtain ⟨P₂, mP₂, hp₂⟩ := ex_max h2
  haveI := mP₁
  haveI := mP₂
  have dec₁ : ∀ P : Ideal Zb, P.IsMaximal → (c₁ : Zb) ∈ P → ∀ g ∈ Dec P, g r₁ = r₁ := fun P m hc g hg =>
    haveI := m.isPrime; dec_fix hr₁ hc₁ hc hg
  have dec₂ : ∀ P : Ideal Zb, P.IsMaximal → (c₂ : Zb) ∈ P → ∀ g ∈ Dec P, g r₂ = r₂ := fun P m hc g hg =>
    haveI := m.isPrime; dec_fix hr₂ hc₂ hc hg
  have no₁ : ∀ P : Ideal Zb, P.IsMaximal → (p₁ : Zb) ∈ P → (c₁ : Zb) ∈ P → False := fun P m a b =>
    one_not m rfl a (by rw [← hc₁]; exact nat_dvd_mem ⟨4, by ring⟩ b)
  have no₂ : ∀ P : Ideal Zb, P.IsMaximal → (p₂ : Zb) ∈ P → (c₂ : Zb) ∈ P → False := fun P m a b =>
    one_not m rfl a (by rw [← hc₂]; exact nat_dvd_mem ⟨4, by ring⟩ b)
  have cop : ∀ P : Ideal Zb, P.IsMaximal → (p₁ : Zb) ∈ P → (p₂ : Zb) ∉ P := fun P m a b => no₁ P m a (nat_dvd_mem hd b)
  have unr : IsUnramifiedCMField E := (Q.unramifiedCM_iff_inertia_le plus).2 fun P m g hg => by
    haveI := m.isPrime
    have hgF : g r₁ * g r₂ = r₁ * r₂ := by
      rw [← map_mul]; exact (gF g).1 hg.2
    refine (gE g).2 ?_
    by_cases a : (p₁ : Zb) ∈ P
    · have b : g r₂ = r₂ := inertia_apply_eq_self hr₂ hc₂ (cop P m a) hg.1
      rw [b] at hgF
      exact ⟨mul_right_cancel₀ n₂ hgF, b⟩
    · have b : g r₁ = r₁ := inertia_apply_eq_self hr₁ hc₁ a hg.1
      rw [b] at hgF
      exact ⟨b, mul_left_cancel₀ n₁ hgF⟩
  let v₁ := placeUnderMaximalIdeal₃ MaassForm.RatAsTotallyRealField.K P₁
  let v₂ := placeUnderMaximalIdeal₃ MaassForm.RatAsTotallyRealField.K P₂
  have a₁ : (p₁ : 𝓞 MaassForm.RatAsTotallyRealField.K) ∈ v₁.asIdeal := nat_mem.2 hp₁
  have a₂ : (p₂ : 𝓞 MaassForm.RatAsTotallyRealField.K) ∈ v₂.asIdeal := nat_mem.2 hp₂
  have b₁ : (p₁ : 𝓞 MaassForm.RatAsTotallyRealField.K) ∉ v₁.asIdeal ^ 2 :=
    no_sq a₁ (Nat.cast_ne_zero.2 h1.ne_zero) (under_le (k := MaassForm.RatAsTotallyRealField.K) rfl h1 hp₁)
  have b₂ : (p₂ : 𝓞 MaassForm.RatAsTotallyRealField.K) ∉ v₂.asIdeal ^ 2 :=
    no_sq a₂ (Nat.cast_ne_zero.2 h2.ne_zero) (under_le (k := MaassForm.RatAsTotallyRealField.K) rfl h2 hp₂)
  obtain ⟨s, hs⟩ : ∃ s : G, s r₁ ≠ r₁ := by
    by_contra hh
    push_neg at hh
    have : r₁ ∈ MaassForm.RatAsTotallyRealField.K := mem_of_fixed fun g _ => hh g
    exact b₁ (sq_mem hr₁ this hp₁)
  have rE₀ : r₁ ∈ E₀ := mem_of_fixed fun g hg => (gE₀ g).1 hg
  obtain ⟨σ, η, C₀⟩ := cyc_of (k := MaassForm.RatAsTotallyRealField.K) (k' := E₀) bot_le ((show s ∈ Gal (⊥ : Fld) from mem_Gal.2 fun x hx => by obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx; exact s.commutes q)) hs (fun g _ => sign hr₁ g)
    (fun g _ => gE₀ g)
  have sp₂ : SplitIn C₀.le v₂ := (Q.splitIn_iff C₀.le v₂).2 fun P m hP g hg =>
    (gE₀ g).2 (dec₁ P m (nat_dvd_mem hd (nat_mem.1 (hP ▸ a₂))) g hg.1)
  let w₀ := placeUnderMaximalIdeal₃ E₀ P₂
  have a₂' : (p₂ : 𝓞 E₀) ∈ w₀.asIdeal := nat_mem.2 hp₂
  have b₂' : (p₂ : 𝓞 E₀) ∉ w₀.asIdeal ^ 2 := split_sq C₀.le (P := P₂) rfl sp₂ a₂ b₂
  have hw₀ : und C₀.le w₀ = v₂ := HeightOneSpectrum.ext (under_eq_placeUnder_of_under (h := C₀.le) (P := P₂) (w := w₀) rfl).symm
  obtain ⟨s', hs', hs'r⟩ : ∃ s' ∈ Gal E₀, s' r₂ ≠ r₂ := by
    by_contra hh
    push_neg at hh
    have : r₂ ∈ E₀ := mem_of_fixed hh
    exact b₂' (sq_mem hr₂ this hp₂)
  obtain ⟨σ', η', C⟩ := cyc_of (k := E₀) (k' := E) leE hs' hs'r (fun g _ => sign hr₂ g)
    (fun g hg => (gE g).trans ⟨And.right, fun h => ⟨(gE₀ g).1 hg, h⟩⟩)
  have rE₁ : r₁ ∈ E := mem_of_fixed fun g hg => ((gE g).1 hg).1
  have rE₂ : r₂ ∈ E := mem_of_fixed fun g hg => ((gE g).1 hg).2
  have unr₁ : ¬ UnrIn C₀.le v₁ := not_unr C₀.le (P := P₁) rfl a₁ b₁ (sq_mem hr₁ rE₀ hp₁)
  have unr₂ : ¬ UnrIn C.le w₀ := not_unr C.le (P := P₂) rfl a₂' b₂' (sq_mem hr₂ rE₂ hp₂)
  have nsq : ¬ IsSquare (p₁ * p₂) := by
    rintro ⟨a, ha⟩
    have h3 : p₁ ∣ a := by
      rcases (Nat.Prime.dvd_mul h1).1 (show p₁ ∣ a * a from ha ▸ dvd_mul_right _ _) with x | x <;> exact x
    obtain ⟨b, rfl⟩ := h3
    have h4 : p₂ = p₁ * (b * b) := mul_left_cancel₀ h1.ne_zero (by rw [ha]; ring)
    exact hne ((Nat.prime_dvd_prime_iff_eq h1 h2).1 ⟨_, h4⟩)
  obtain ⟨c, hcx⟩ := exists_complexConjugation₂
  have tc0 : IsTotallyComplex E₀ := inferInstance
  have fr : Module.finrank ℚ E₀ = 2 := by
    have := AutomorphicTensorProduct.relfinrank_cyc C₀ Nat.prime_two
    rwa [show MaassForm.RatAsTotallyRealField.K = ⊥ from rfl, IntermediateField.relfinrank_bot_left] at this
  refine ⟨E₀, E, i0, i1, cmE, s, σ, η, s', σ', η', C₀, C, tc0, inferInstance,
    card_one (.inl (IntermediateField.finrank_bot)), card_one (.inr ⟨fr, tc0⟩),
    ⟨unr, E₀, iq, leE, ⟨p₁ * p₂, r₁ * r₂, nsq, mul_mem rE₁ rE₂, ?_⟩, p₁, r₁, m₁, rE₀, hr₁⟩, ?_,
    ⟨v₁, fun hv => no₁ P₁ mP₁ hp₁ (nat_mem.1 (hR _ hv).1), localChar_ne_unramified_of_ramified C₀ unr₁⟩,
    ⟨w₀, ?_, localChar_ne_unramified_of_ramified C unr₂⟩⟩
  · rw [mul_pow, hr₁, hr₂]; push_cast; ring
  · intro v hv
    have cP : ∀ P : Ideal Zb, P.under (𝓞 MaassForm.RatAsTotallyRealField.K) = v.asIdeal → (c₁ : Zb) ∈ P ∧ (c₂ : Zb) ∈ P := fun P hP =>
      ⟨nat_mem.1 (hP ▸ (hR v hv).1), nat_mem.1 (hP ▸ (hR v hv).2)⟩
    refine ⟨(Q.splitIn_iff C₀.le v).2 fun P m hP g hg => (gE₀ g).2 (dec₁ P m (cP P hP).1 g hg.1), fun w₁ hw₁ => ?_⟩
    have cP' : ∀ P : Ideal Zb, P.under (𝓞 E₀) = w₁.asIdeal → (c₁ : Zb) ∈ P ∧ (c₂ : Zb) ∈ P := fun P hP =>
      cP P (by rw [← hw₁]; exact under_eq_placeUnder_of_under hP)
    refine ⟨(Q.splitIn_iff C.le w₁).2 fun P m hP g hg =>
      (gE g).2 ⟨dec₁ P m (cP' P hP).1 g hg.1, dec₂ P m (cP' P hP).2 g hg.1⟩, fun w hw => ?_⟩
    obtain ⟨P, m, hPw, hPw₁⟩ := Q.exists_max C.le (v := w₁) (q := w.asIdeal) (by
      letI := (AutomorphicRepresentationsGL.incl C.le).toAlgebra
      exact (Q.fib C.le w₁ ⟨w, hw⟩).2)
    haveI := m
    exact (Q.split_iff plus hcx w hPw).2 fun g hg =>
      (gE g).2 ⟨dec₁ P m (cP' P hPw₁).1 g hg.1, dec₂ P m (cP' P hPw₁).2 g hg.1⟩
  · rw [hw₀]
    exact fun hv => no₂ P₂ mP₂ hp₂ (nat_mem.1 (hR _ hv).2)
end BaseChangeAndInduction.QuadraticRadicalTower
end
end
