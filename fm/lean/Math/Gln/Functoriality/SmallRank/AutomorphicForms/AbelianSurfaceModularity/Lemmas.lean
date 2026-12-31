import Gln.Functoriality.SmallRank.Assembly.AbelianSurfaces.PotentiallyAbelian
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
section
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial CategoryTheory Filter
open scoped Classical MonObj
noncomputable section
namespace AbelianSurfaceModularity.ExactModularityEndLemmas
open IsobaricTransportTorsionCharpoly
theorem charpoly_tateMatrix_of_torsion_charpoly {M : Type} [AddCommGroup M] {φ : Module.End ℤ M} {f : ℤ[X]} (l : ℕ) [Fact l.Prime] (hc : HasTorsionCardRank l 4 M)
    (b : Module.Basis (Fin 4) ℤ_[l] (TateModule l M)) (H : ∀ k, HasTorsionCharpoly φ f (l ^ k)) :
    (mat b φ).charpoly = f.map (Int.castRingHom _) := by
  refine Polynomial.ext fun i => PadicInt.ext_of_toZModPow.1 fun k => ?_
  obtain ⟨E, T, inj, sur, tor, ha, hT⟩ := H k
  choose π hπ using fun x : TateModule l M => sur (TateModule.proj l M k x)
    (by rw [← natCast_zsmul]; exact TateModule.torsionBy_proj k x)
  let z := PadicInt.toZModPow (p := l) k
  let L : TateModule l M →ₛₗ[z] (Fin 4 → ZMod (l ^ k)) :=
    { toFun := π
      map_add' := fun x y => inj (by rw [map_add, hπ, hπ, hπ, map_add])
      map_smul' := fun a x => inj (by
        rw [show z a = (a.appr k : ZMod (l ^ k)) from rfl, Nat.cast_smul_eq_nsmul, map_nsmul, hπ, hπ, ← natCast_zsmul]; rfl) }
  let U : Matrix (Fin 4) (Fin 4) (ZMod (l ^ k)) := Matrix.of fun i j => π (b j) i
  have hU : ∀ x, π x = U.mulVec fun j => z (b.repr x j) := fun x => by
    have : L x = ∑ j, z (b.repr x j) • L (b j) := by
      conv_lhs => rw [← b.sum_repr x, map_sum]
      simp only [map_smulₛₗ]
    funext i
    rw [show π x = L x from rfl, this]
    simp [Matrix.mulVec, dotProduct, U, L, mul_comm]
  obtain ⟨u, hu⟩ : IsUnit U := Matrix.mulVec_surjective_iff_isUnit.1 fun a => by
    obtain ⟨t, ht⟩ := (TateModule.nonempty_basis_and_forall_exists_proj_eq_of_natCard_torsionBy_eq_pow l M 4 hc).2 k (E a)
      (by rw [natCast_zsmul]; exact tor a)
    exact ⟨_, (hU t).symm.trans (inj ((hπ t).trans ht))⟩
  have e : T * U = U * (mat b φ).map z := by
    ext i j
    have : T.mulVec (π (b j)) = π (TateModule.rep l M (Module.End ℤ M) φ (b j)) := inj (by rw [← ha, hπ, hπ]; rfl)
    have := congrFun (this.trans (hU _)) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, U, mat, LinearMap.toMatrix_apply] using this
  have e' : T = u.val * (mat b φ).map z * u⁻¹.val := by rw [hu, ← e, ← hu, Units.mul_inv_cancel_right]
  rw [e', Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_map] at hT
  have := congrArg (coeff · i) hT
  simpa [z] using this
theorem hc_of {A : Over (AlgebraicGeometry.Spec (.of ℚ))} [GrpObj A] {M : Type} [AddCommGroup M] (e : Additive (Pts A) ≃+ M)
    {φ : Module.End ℤ M} {σ : Γ} (h : ∀ x, e (.ofMul (act σ x)) = φ (e (.ofMul x))) {f : ℤ[X]} {n : ℕ}
    (H : HasCharpoly A n σ f) : HasTorsionCharpoly φ f n := by
  obtain ⟨E, T, inj, sur, add, ha, hc⟩ := H
  have key : ∀ x : Pts A, x ∈ Set.range E ↔ n • e (.ofMul x) = 0 := fun x => by
    rw [sur, ← map_nsmul, ← ofMul_pow, EmbeddingLike.map_eq_zero_iff]; rfl
  refine ⟨AddMonoidHom.mk' (fun a => e (.ofMul (E a))) fun a b => by rw [add, ofMul_mul, map_add], T,
    fun a b hab => inj (e.injective hab), fun x hx => ?_, fun a => (key _).1 ⟨a, rfl⟩,
    fun a => (h _).symm.trans (by rw [ha]; rfl), hc⟩
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨a, ha⟩ := (key y.toMul).2 hx
  exact ⟨a, congrArg (fun x => e (.ofMul x)) ha⟩
theorem hodge {t : Multiset ℂ} (h4 : t.card = 4) (hn : t = t.map (-·))
    (h : ∀ z ∈ t, ∃ a : ℕ, a ≤ 1 ∧ z = ((1 : ℕ) : ℂ) / 2 - a) : t = {1 / 2, 1 / 2, -1 / 2, -1 / 2} := by
  have e := (Multiset.filter_add_not (· = (1 / 2 : ℂ)) t).symm
  have s : t.sum = 0 := by
    have := congrArg Multiset.sum hn
    rw [Multiset.sum_map_neg'] at this
    linear_combination this / 2
  rw [Multiset.eq_replicate_card (s := t.filter (· = 1 / 2)).2 fun z hz => (Multiset.mem_filter.1 hz).2,
    Multiset.eq_replicate_card (a := -1 / 2) (s := t.filter (¬ · = 1 / 2)).2 fun z hz => by
      obtain ⟨h1, h2⟩ := Multiset.mem_filter.1 hz
      obtain ⟨a, ha, rfl⟩ := h z h1
      interval_cases a <;> simp at h2 ⊢; norm_num] at e
  obtain ⟨m, n, rfl⟩ : ∃ m n, t = Multiset.replicate m (1 / 2) + Multiset.replicate n (-1 / 2) := ⟨_, _, e⟩
  simp only [Multiset.card_add, Multiset.card_replicate, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul] at h4 s
  have : m = n := by
    have : (m : ℂ) = n := by linear_combination 2 * s
    exact_mod_cast this
  obtain rfl : m = 2 := by omega
  subst this
  rfl
theorem euler (c : ℂ → ℂ) (x : ℂ) (a : Multiset ℂ) :
    ((a.map fun z => X - C (c z)).prod).reverse.eval x = (a.map fun z => 1 - c z * x).prod := by
  induction a using Multiset.induction_on with
  | empty => simp [← C_1, -map_one]
  | cons z a ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, eval_mul, ih, Multiset.map_cons, Multiset.prod_cons,
      reverse, natDegree_X_sub_C]
    simp
theorem exists_isobaric_transport_satake_infinity {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k] (σ : K ≃+* k) :
    ∃ pl : RamanujanSelberg.Pl k ≃ RamanujanSelberg.Pl K, (∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (σ : K →+* k) x ∈ v.asIdeal) ∧
      ∀ S : RamanujanSelberg.RealIsobaricSum k, S.Unitary → ∃ S' : RamanujanSelberg.RealIsobaricSum K, S'.rank = S.rank ∧ S'.Unitary ∧ (∀ v a, S.HasIsobaricSatakeParameters v a → S'.HasIsobaricSatakeParameters (pl v) a) ∧
        ∀ τ t, S.HasIsobaricInfinitesimalCharacter τ t → S'.HasIsobaricInfinitesimalCharacter (τ.comp (σ : K →+* k)) t := by
  obtain ⟨pl, hpl, htr⟩ := RamanujanSelberg.tr K k σ
  have key : ∀ f : RamanujanSelberg.Form k, ∃ f' : RamanujanSelberg.Form K, f'.n = f.n ∧ (∀ v a, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.Sat (pl v) f'.φ a) ∧
      ∀ τ t, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ t → RamanujanSelberg.HasInfinitesimalCharacter (τ.comp (σ : K →+* k)) f'.φ t := fun f => by
    obtain ⟨π, hu, hl⟩ := RamanujanSelberg.down k f
    obtain ⟨p', hn, hi, hv⟩ := htr ⟨⟨f.n, π⟩, f.pos, hu⟩
    obtain ⟨f', hfn, hf, hf'⟩ := RamanujanSelberg.up K p'
    refine ⟨f', hfn.trans hn, fun v a ha => ?_, fun τ t ht => ((hi τ).trans (hl.2 τ t ht)) ▸ hf' _⟩
    have h1 := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k f.n f.φ π v hl).1 a ha
    exact (((hv v).2.1 h1.1).trans h1.2) ▸ hf (pl v) ((hv v).1.2 h1.1)
  refine ⟨pl, hpl, fun S hS => ?_⟩
  choose F hn hF hI using key
  refine ⟨⟨S.r, fun i => F (S.f i), fun _ => 0⟩, by simp [RamanujanSelberg.RealIsobaricSum.rank, hn], fun _ => rfl,
    fun v a ⟨b, hb, e⟩ => ⟨b, fun i => hF _ v _ (hb i), ?_⟩, fun v a ⟨b, hb, e⟩ => ⟨b, fun i => hI _ v _ (hb i), ?_⟩⟩ <;>
  exact e.trans (Finset.sum_congr rfl fun i _ => by simp [hS i])
theorem gen (v : RamanujanSelberg.Pl ℚ) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 ℚ) ∈ v.asIdeal ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → P.under (𝓞 ℚ) = v.asIdeal := by
  have s : v.asIdeal = Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : 𝓞 ℚ)} := by
    have := congrArg (Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm) (Rat.HeightOneSpectrum.span_natGenerator v)
    rw [Ideal.map_span, Ideal.map_symm, Ideal.comap_map_of_bijective _ (RingEquiv.bijective _)] at this
    simpa using this.symm
  refine ⟨_, Rat.HeightOneSpectrum.prime_natGenerator v, s ▸ Ideal.mem_span_singleton_self _, fun P hP h =>
    (v.isMaximal.eq_of_le (Ideal.comap_ne_top _ hP.ne_top) ?_).symm⟩
  rw [s, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
  exact h
theorem cof (B : Finset ℕ) : ∀ᶠ v : RamanujanSelberg.Pl ℚ in cofinite, ∀ q ∈ B, q.Prime → (q : 𝓞 ℚ) ∉ v.asIdeal := by
  refine (eventually_all_finset B).2 fun q _ => ?_
  by_cases hq : q = 0
  · simp [hq, Nat.not_prime_zero]
  filter_upwards [(Ideal.finite_factors (I := Ideal.span {(q : 𝓞 ℚ)}) (by simpa using hq)).compl_mem_cofinite] with v h _ h'
  exact h (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 h'))
end AbelianSurfaceModularity.ExactModularityEndLemmas
end
end
section
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial CategoryTheory Filter
open EllipticTateModule (normOfPlaceUnder IsComplexConjugation₄)
open scoped Classical MonObj
noncomputable section
namespace AbelianSurfaceModularity
namespace ExactModularityEndLemmas
open IsobaricTransportTorsionCharpoly
variable {A : Over (AlgebraicGeometry.Spec (.of ℚ))} [GrpObj A]
def IsSystemOfAbelianSurface (A : Over (AlgebraicGeometry.Spec (.of ℚ))) [GrpObj A] (S : Sys) : Prop := S.Ok ∧ ∃ (A' : AV ℚ 2)
  (e : Additive (Pts A) ≃+ A'.Pt Qb) (b : ∀ (l : ℕ) [Fact l.Prime], Module.Basis (Fin 4) ℤ_[l] (TateModule l (A'.Pt Qb))),
  (∀ σ x, e (.ofMul (act σ x)) = A'.act σ (e (.ofMul x))) ∧ ∀ (l : ℕ) [Fact l.Prime] g, (S.ρ l g).val = mat (b l) (A'.act g)
def IsFrobeniusPolynomial (A : Over (AlgebraicGeometry.Spec (.of ℚ))) [GrpObj A] (v : RamanujanSelberg.Pl ℚ) (f : ℤ[X]) : Prop :=
  ∀ (P : Ideal (𝓞 Qbar)) (σ : Γ) (n : ℕ), P.IsPrime → P.under (𝓞 ℚ) = v.asIdeal →
    (∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P) → (n : 𝓞 Qbar) ∉ P → HasCharpoly A n σ f
def sr (v : RamanujanSelberg.Pl ℚ) (f : ℤ[X]) : Multiset ℂ := (f.map (Int.castRingHom ℂ)).roots.map (· / ((√(RamanujanSelberg.q v) : ℝ) : ℂ))
def IsProdNormalizedRoots (v : RamanujanSelberg.Pl ℚ) (f : ℤ[X]) : Prop :=
  f.map (Int.castRingHom ℂ) = ((sr v f).map fun z : ℂ => X - C (((√(RamanujanSelberg.q v) : ℝ) : ℂ) * z)).prod
theorem q_pos (v : RamanujanSelberg.Pl ℚ) : 0 < RamanujanSelberg.q v := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
theorem setup (hP : IsProperSurface A) : ∃ S, IsSystemOfAbelianSurface A S ∧ (PotentiallyAbelian A → ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ (l : ℕ) [Fact l.Prime], ∀ g ∈ Gal N, ∀ h ∈ Gal N, S.ρ l g * S.ρ l h = S.ρ l h * S.ρ l g) ∧
    (EndRealNeInt A → ∃ c u, S.IsRealNonscalarEndomorphism c u) := by
  have hA := proj A hP.smooth hP.connected hP.proper
  obtain ⟨n, i, hi⟩ := hA.projective
  obtain ⟨M, h1, h2⟩ := SystemToSurfaceStatement.pres (f := A.hom) i hi
  obtain ⟨S, b, i, hok, -, hr, -, hb⟩ := L.sys (SystemToSurfaceStatement.av hA M h1 h2)
  have he := fun σ x => SystemToSurfaceStatement.pe_act_eq_act_pe hA M h1 h2 σ (.ofMul x)
  refine ⟨S, ⟨hok, _, SystemToSurfaceStatement.pe hA M h1 h2, b, he, fun l _ g => (hb l).1 g⟩,
    fun ⟨L, fd, hc⟩ => ⟨L, fd, fun l _ g hg h hh => Units.ext ?_⟩, fun hE => ?_⟩
  · rw [Units.val_mul, Units.val_mul, (hb l).1, (hb l).1]
    refine mat_comm _ _ _ fun n x hx => ?_
    obtain ⟨y, rfl⟩ := (SystemToSurfaceStatement.pe hA M h1 h2).surjective x
    rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff] at hx
    exact congrArg (fun x => SystemToSurfaceStatement.pe hA M h1 h2 (.ofMul x)) (hc g hg h hh y.toMul
      (isOfFinOrder_iff_pow_eq_one.2 ⟨l ^ n, pow_pos (Fact.out : l.Prime).pos n, hx⟩))
  obtain ⟨c, φ, hc, hφ, hcm, hne⟩ := RelativeGroupLawSpecialization.real hA M h1 h2 hE
  obtain ⟨ψ, hψ, hψc, hψn⟩ := L.nilpotentGivesRealProjector_holds _ c φ hc hφ hcm hne
  obtain ⟨x, rfl⟩ := (hr ψ).1 hψ
  refine ⟨c, x, hc, ?_, fun m hn => hψn m (by simpa using hn.map i)⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := hok.eqv 2 c x
  rw [show (S.ρ 2 c).val * S.τ 2 x = S.τ 2 x * (S.ρ 2 c).val by
    rw [(hb 2).1, (hb 2).2, ← mat_mul, ← mat_mul, hψc]] at h1
  exact hok.inj 2 ((Units.mul_left_inj (S.ρ 2 c)).1 h1)
theorem nmem {l p : ℕ} {P : Ideal Zb} (hP : P.IsMaximal) (hl : l.Prime) (h : LiesOverPrimeNe l p P) : (l : Zb) ∉ P := fun h' => by
  obtain ⟨a, b, e⟩ := ((Nat.coprime_primes hl h.1).2 h.2.1).cast (R := Zb)
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ P.add_mem (P.mul_mem_left a h') (P.mul_mem_left b h.2.2)))
theorem core {S : Sys} {p : ℕ} (h : IsSystemOfAbelianSurface A S) (hM : S.MdC p) : ∃ S' : RamanujanSelberg.RealIsobaricSum ℚ, S'.rank = 4 ∧ S'.Unitary ∧
    (∀ τ, S'.HasIsobaricInfinitesimalCharacter τ {1 / 2, 1 / 2, -1 / 2, -1 / 2}) ∧ ∃ B : Finset ℕ, ∀ v f, IsFrobeniusPolynomial A v f →
      (∀ q ∈ B, q.Prime → (q : 𝓞 ℚ) ∉ v.asIdeal) ∨ (p.Prime ∧ (p : 𝓞 ℚ) ∈ v.asIdeal ∧ S.IsUnramifiedOverPrime p) →
      S'.HasIsobaricSatakeParameters v (sr v f) ∧ IsProdNormalizedRoots v f := by
  obtain ⟨hok, A', e, b, he, hρ⟩ := h
  obtain ⟨l, hl, jj, lp, S₀, u₀, r₀, ⟨t, ht⟩, B, hS₀⟩ := hM
  obtain ⟨pl, hpl, hT⟩ := exists_isobaric_transport_satake_infinity s0
  obtain ⟨S', r', u', hs, hi⟩ := hT S₀ u₀
  refine ⟨S', r'.trans r₀, u', fun τ => ?_, insert l B, fun v f hf hv => ?_⟩
  · let τ' := τ.comp (s0.symm : (⊥ : Fld) →+* ℚ)
    obtain ⟨h1, h2, h3⟩ := ht τ'
    rw [show ComplexEmbedding.conjugate τ' = τ' from
      (RingHom.cancel_right (f := (s0 : ℚ →+* (⊥ : Fld))) s0.surjective).1 (RingHom.ext_rat _ _)] at h2
    rw [← hodge ?_ h2 h3, RingHom.ext_rat τ (τ'.comp s0)]
    · exact hi _ _ h1
    obtain ⟨c, hc, e⟩ := h1
    rw [e, ← r₀]
    simp [RamanujanSelberg.RealIsobaricSum.rank, fun i => RamanujanSelberg.ParameterCardinality.inf_card (hc i)]
  obtain ⟨P, hPm, hPu⟩ := WeilDeligneTheory.exists_over (⊥ : Fld) (pl.symm v)
  have hPv : P.under (𝓞 ℚ) = v.asIdeal := by simpa using (under_iff hpl (pl.symm v) P).2 hPu
  have mem : ∀ q : ℕ, (q : 𝓞 ℚ) ∈ v.asIdeal ↔ (q : Zb) ∈ P := fun q => by
    rw [← hPv, Ideal.under_def, Ideal.mem_comap, map_natCast]
  obtain ⟨φ, hφ⟩ := exists_frob ⊥ P
  have hq : normOfPlaceUnder ⊥ P = Ideal.absNorm v.asIdeal := by rw [nrm, hPv]
  obtain ⟨hlP, a, ha, hr⟩ : (l : Zb) ∉ P ∧ _ := hv.elim
    (fun o => ⟨fun h => o l (by simp) hl.out ((mem l).2 h), hS₀ P hPm
      (.inl fun q hq hp h => o q (by simp [hq]) hp ((mem q).2 h)) φ hφ⟩)
    fun ⟨h1, h2, h3⟩ => have o : LiesOverPrimeNe l p P := ⟨h1, lp, (mem p).1 h2⟩
      ⟨nmem hPm hl.out o, hS₀ P hPm (.inr ⟨o, fun g hg => by simp [up, h3 l P hPm o g hg, Matrix.charpoly_one]⟩) φ hφ⟩
  rw [show TotallyRealModularity.pl ⊥ P hPm = pl.symm v from HeightOneSpectrum.ext hPu] at ha
  have hcp := charpoly_tateMatrix_of_torsion_charpoly l ((bas ℚ 2 A' Qb).2.2.2.2.1 l hl.out (Nat.cast_ne_zero.2 hl.out.ne_zero)) (b l) fun k =>
    hc_of e (he φ) (hf P φ (l ^ k) hPm.isPrime hPv (hq ▸ hφ.2) fun h =>
      hlP (hPm.isPrime.mem_of_pow_mem k (by simpa using h)))
  have hW : ((up (S.ρ l) φ).val.charpoly.map jj.toRingHom) = f.map (Int.castRingHom ℂ) := by
    rw [show (up (S.ρ l) φ).val = (S.ρ l φ).val.map (zq l) from rfl, Matrix.charpoly_map, hρ, hcp, Polynomial.map_map,
      Polynomial.map_map]
    exact congrArg (f.map ·) (RingHom.ext_int _ _)
  rw [hq] at hr
  have h0 : ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ≠ 0 := by simpa using (Real.sqrt_pos.2 (q_pos v)).ne'
  have ea : sr v f = a := by
    rw [sr, ← hW, ← hr, Multiset.map_map]
    exact (Multiset.map_congr rfl fun z _ => by
      simp only [Function.comp, pow_one]; exact mul_div_cancel_left₀ z h0).trans (Multiset.map_id' a)
  rw [IsProdNormalizedRoots, ea, ← hW]
  exact ⟨by simpa using hs _ a ha, poly ((Matrix.charpoly_monic _).map _) hr⟩
theorem fin (hE : T.IsobaricLFunctionEntire) {T : Set (RamanujanSelberg.Pl ℚ)} (hT : T.Finite) (S : RamanujanSelberg.RealIsobaricSum ℚ) (f : RamanujanSelberg.Pl ℚ → ℤ[X]) (r : S.rank = 4)
    (u : S.Unitary) (hi : ∀ τ, S.HasIsobaricInfinitesimalCharacter τ {1 / 2, 1 / 2, -1 / 2, -1 / 2})
    (h : ∀ v ∉ T, IsFrobeniusPolynomial A v (f v) ∧ S.HasIsobaricSatakeParameters v (sr v (f v)) ∧ IsProdNormalizedRoots v (f v)) : ModularOff A T := by
  obtain ⟨L, hL, hp⟩ := hE T (fun v => sr v (f v)) _ S hT u hi (by simp) fun v hv => (h v hv).2.1
  refine ⟨hT, S, f, r, u, hi, fun v hv => ⟨_, (h v hv).2.1, (h v hv).2.2, (h v hv).1⟩, L, hL, fun s hs => ?_⟩
  convert hp s hs using 3 with v
  rw [aeval_def, eval₂_eq_eval_map, reverse, ← reflect_map, ← natDegree_map_eq_of_injective (f := algebraMap ℤ ℂ)
    Int.cast_injective, ← reverse, show (f v).map (algebraMap ℤ ℂ) = _ from (h v v.2).2.2, euler]
  refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
  rw [sub_eq_add_neg (1 / 2 : ℂ), Complex.cpow_add _ _ (by simpa using (q_pos v.1).ne'), Real.sqrt_eq_rpow,
    Complex.ofReal_cpow (q_pos v.1).le]
  push_cast; ring
theorem good (hG : T.IsobaricSumGluing) (hE : T.IsobaricLFunctionEntire) (hO : T.TorsionAtGoodPrime) (hF : {v | ¬ Good A v}.Finite) {S : Sys} (h : IsSystemOfAbelianSurface A S)
    (hM : ∀ p, S.IsUnramifiedOverPrime p → S.MdC p) : ModularOff A {v | ¬ Good A v} := by
  choose! f hf using hO A
  have fa : ∀ v, Good A v → IsFrobeniusPolynomial A v (f v) := fun v g P σ n a b c d => (hf v g P σ n a b d).2 c
  have ae : ∀ {B : Finset ℕ} {S' : RamanujanSelberg.RealIsobaricSum ℚ} {q : RamanujanSelberg.Pl ℚ → Prop}, (∀ v f, IsFrobeniusPolynomial A v f →
      (∀ q ∈ B, q.Prime → (q : 𝓞 ℚ) ∉ v.asIdeal) ∨ q v → S'.HasIsobaricSatakeParameters v (sr v f) ∧ IsProdNormalizedRoots v f) →
      ∀ᶠ v in cofinite, S'.HasIsobaricSatakeParameters v (sr v (f v)) := fun {B} _ _ H => by
    filter_upwards [cof B, hF.compl_mem_cofinite] with v h1 h2 using (H v _ (fa v (not_not.1 h2)) (.inl h1)).1
  have loc : ∀ v ∉ {v | ¬ Good A v}, IsProdNormalizedRoots v (f v) ∧ ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, S.Unitary ∧
      (∀ᶠ w in cofinite, S.HasIsobaricSatakeParameters w (sr w (f w))) ∧ S.HasIsobaricSatakeParameters v (sr v (f v)) := fun v hv => by
    obtain ⟨p, pp, pv, hp⟩ := gen v
    have U : S.IsUnramifiedOverPrime p := fun l hl P hP o g hg => by
      obtain ⟨-, A', e, b, he, hρ⟩ := h
      rw [Units.ext_iff, hρ, Units.val_one, ← LinearMap.toMatrix_id (b l)]
      refine congrArg (LinearMap.toMatrix _ _) (LinearMap.ext fun x => Subtype.ext (funext fun n => ?_))
      obtain ⟨y, hy⟩ := e.surjective (x.1 n)
      have ht := TateModule.torsion x n
      rw [natCast_zsmul, ← hy, ← map_nsmul, EmbeddingLike.map_eq_zero_iff] at ht
      have := he g y.toMul
      rw [(hf v (not_not.1 hv) P g (l ^ n) hP.isPrime (hp P hP o.2.2) fun h =>
        nmem hP hl.out o (hP.isPrime.mem_of_pow_mem n (by simpa using h))).1 hg.1 _ ht, ofMul_toMul, hy] at this
      exact this.symm
    obtain ⟨S', -, u, -, B, H⟩ := core h (hM p U)
    have := H v _ (fa v (not_not.1 hv)) (.inr ⟨pp, pv, U⟩)
    exact ⟨this.2, S', u, ae H, this.1⟩
  obtain ⟨S₀, r, u, i, B, H⟩ := core h (hM 0 fun _ _ _ _ o => absurd o.1 Nat.not_prime_zero)
  obtain ⟨S', u', r', i', H'⟩ := hG _ (fun v => sr v (f v)) _ S₀ u i (ae H) fun v hv => (loc v hv).2
  exact fin hE hF S' f (r'.trans r) u' i' fun v hv => ⟨fa v (not_not.1 hv), H' v hv, (loc v hv).1⟩
end ExactModularityEndLemmas
open ExactModularityEndLemmas
theorem ef : T.EF := fun h3 h4 hG hE hO hF A _ hP h => by
  obtain ⟨S, hS, a, b⟩ := setup hP
  exact good hG hE hO (hF A hP) hS fun p U => h.elim (fun h => h3 S p hS.1 (a h))
    fun h => (b h).elim fun c h => h.elim fun u h => h4 p S c u hS.1 U h
theorem eg3 : T.GoodPrimesImplication := fun h3 hG hE hO hF A _ hP h => by
  obtain ⟨S, hS, a, -⟩ := setup hP
  exact good hG hE hO (hF A hP) hS fun p _ => h3 S p hS.1 (a h)
theorem el0 : T.MainLImplication := fun h3 h4 hE A _ hP h => by
  obtain ⟨S, hS, a, b⟩ := setup hP
  have hM : S.MdC 0 := h.elim (fun h => h3 S 0 hS.1 (a h)) fun h => (b h).elim fun c h => h.elim fun u h =>
    h4 S c u hS.1 (fun _ _ _ _ o => absurd o.1 Nat.not_prime_zero) h
  obtain ⟨S', r, u, i, B, H⟩ := core hS hM
  obtain ⟨hok, A', e, b, he, hρ⟩ := hS
  obtain ⟨l, hl, jj, -, S₀, u₀, r₀, -, B₀, h₀⟩ := hM
  obtain ⟨_, -, -, hm⟩ := IsobaricTransportTorsionCharpoly.modular_of_system_modular bas A' e he S hok b hρ ⟨l, hl, jj, S₀, u₀, r₀, B₀, fun P hP o => h₀ P hP (.inl o)⟩
  have hm' : ∀ᶠ v in cofinite, ∃ f, IsFrobeniusPolynomial A v f := hm.mono fun v ⟨_, f, h⟩ => ⟨f, h.2.2⟩
  choose! f hf using fun v (h : ∃ f, IsFrobeniusPolynomial A v f) => h
  exact ⟨_, ExactModularityEndLemmas.fin hE (hm'.and (cof B)) S' f r u i fun v hv =>
    have := not_not.1 hv; ⟨hf v this.1, H v _ (hf v this.1) (.inl this.2)⟩⟩
end AbelianSurfaceModularity
end
end
