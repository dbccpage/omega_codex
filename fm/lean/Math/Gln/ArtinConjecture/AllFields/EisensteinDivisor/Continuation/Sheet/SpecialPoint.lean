import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.Derivations
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.Algebra
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.Sh
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
open Sheet hiding IsCoord ev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S : F.Lev} {n k N : ℕ} {j : Fin (n + 1)} {R : Type} [CommRing R]

theorem moved (k : Type) [Field k] : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (g : k →+* K), IsMoved g :=
  let g := (algebraMap _ (AlgebraicClosure (ResidueField (UltraRing (AlgebraicClosure k))))).comp (residue (UltraRing (AlgebraicClosure k)))
  ⟨_, _, inferInstance, g.comp ((algebraMap _ _).comp (algebraMap k (AlgebraicClosure k))), _, _, inferInstance, algebraMap k _, g, fun _ => rfl⟩

theorem tors_le_prime {𝔰 : Ideal (S.𝔸 O N)} (h : 𝔰.IsPrime) (le : S.eis O N ≤ 𝔰) : tors O _ ≤ 𝔰 := by
  have key {A : Type} [CommRing A] {P : Ideal A} (_ : P.IsPrime) (hp : (p : A) ∈ P) {a : A} {k : ℕ} (e : a ^ p ^ k = 1) : a - 1 ∈ P := by
    have : CharP (A ⧸ P) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 hp)
    refine Ideal.Quotient.eq_zero_iff_mem.1 (IsNilpotent.eq_zero ⟨p ^ k, ?_⟩)
    rw [map_sub, sub_pow_char_pow, ← map_pow, e]; simp
  refine augIdeal_le.2 fun g hg => ?_
  obtain ⟨k, e⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) hg
  exact key h (le p_mem_eis) (k := k) (by rw [← map_pow, e, map_one])

theorem dvd_val [PComplete p R] (x : ℤ_[p]) : (p : R) ∣ (PadicInt.toZMod x).val - padicIntHom p R x := by
  simpa only [map_natCast, map_sub] using map_dvd (padicIntHom p R)
    (Sd.p_dvd (a := ((PadicInt.toZMod x).val : ℤ_[p]) - x) (by rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]))

theorem low_le [IsLocalRing R] {x : Pt O (S.Tor (n + 2)) R} {K : Ideal R} : lowIdeal Th j x ⊔ links j x ≤ K ↔
    Th.sheet (x.pull (head S (j + 1) _)) ≤ K ∧ (tors O _).map x ≤ K ∧ (∀ i ≥ j.succ, (S.GlobalCharacterIdeal O i).map x ≤ K) ∧
      ∀ i > j, rat x i.castSucc i.succ S.zeta ∈ K ∧ rat x i.castSucc i.succ S.zeta' ∈ K := by
  simp only [lowIdeal, links, Ideal.map_sup, Ideal.map_iSup, sup_le_iff, iSup_le_iff, Ideal.map_span, Set.image_pair, pair_le, and_assoc]

theorem spot (P : Th.ComplexesTheorems) (f1 : F.F1) (deep : S.IsDeep) (hS : S.Large) {K : Type} [Field K] [IsAlgClosed K] (z : Pt O (S.Tor (n + 2)) K)
    (moved : IsMoved z) (le : S.eis O _ ≤ RingHom.ker z) (sp : IsRegularChainOffColumn S j (S.ratios (RingHom.ker z))) :
    ∃ (σ : Spot Th S j) (g : ResidueField σ.B ≃+* K), ∀ μ, g (residue _ (σ.δ μ)) = z μ := by
  have := isFFinite_coef O
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast z p).symm.trans (le p_mem_eis))
  obtain ⟨B, _, (δ : Pt O _ B), r, st, rfl⟩ := exists_isStalk p z
  have := st.cnl
  have kr := ker_eq_maximalIdeal r st.surj
  obtain ⟨g, hg⟩ : ∃ g : ResidueField B ≃+* K, ∀ b, g (residue B b) = r b :=
    ⟨(Ideal.quotEquivOfEq kr.symm).trans (RingHom.quotientKerEquivOfSurjective st.surj), fun _ => rfl⟩
  have := IsAlgClosed.of_ringEquiv _ _ g.symm
  rw [← RingHom.comap_ker, kr] at le sp
  have near := near_low (x := δ) le sp
  obtain ⟨θ, katz⟩ := (P.atLevel hS j).exists_katz _ near.seed
  obtain ⟨Λ, _, _, π, onto, ker⟩ := exists_completeNoetherianLocal_quotient (low_le.2 ⟨le_maximalIdeal (P.sheet_ne_top hS near),
    Ideal.map_le_of_le_comap (tors_le_prime (Ideal.comap_isPrime _ _) le), fun i _ => Ideal.map_le_of_le_comap ((IU_le_eis_ideal i).trans le),
    fun i hi => have l := sp.link i.castSucc i.succ rfl (Fin.succ_lt_succ_iff.2 hi).ne'; ⟨mem_ratios.1 l.zeta_mem, mem_ratios.1 l.zeta'_mem⟩⟩)
  have near' := near.map_finite (.of_surjective π onto)
  have := near'.pComplete
  have der (a : S.U₀) : ∃ d : Derivation ℤ Λ Λ, ∀ i h g, S.art h = S.toCl g →
      (p : Λ) ∣ d (π (δ.chr (S.emb i h))) + if j.succ ≤ i then (S.kummerClass a g).val * π (δ.chr (S.emb i h)) else 0 := by
    obtain ⟨f, hf⟩ := exists_hom (P.hypU hS) a
    obtain ⟨D, t⟩ := exists_tw (j + 1) π f (x := δ) st.etale
    obtain ⟨k₁, k₂, k₃, k₄⟩ := low_le.1 ker.ge
    have k := low_le.2 ⟨t.sheet_le (P.atLevel hS j) near near' k₁, t.tors_le k₂, fun i hi => t.map_IU_le_firstOrderComap (k₃ i hi), fun i hi =>
      have z := t.rat_zero (a := i.castSucc) (c := i.succ) (iff_of_true hi (Nat.le_succ_of_le hi)); ⟨⟨(k₄ i hi).1, z _⟩, (k₄ i hi).2, z _⟩⟩
    obtain ⟨D', h', e⟩ := IsDer.descend (z := algebraMap Λ Λ) t.der onto (ker.trans (Ideal.span_eq _).symm) fun _ m => (k m).2
    obtain ⟨d, rfl⟩ := IsDer.iff.1 h'
    refine ⟨d, fun i h g eq => ?_⟩
    simp only [e, t.chr, tw_emb, Fin.le_def, Fin.val_succ, eq, hf, Function.comp_apply, cls]
    split_ifs
    · rw [toAdd_inv, map_neg, mul_comm (π _), ← add_mul, neg_add_eq_sub]; exact (dvd_val _).mul_right _
    · simp only [toAdd_one, map_zero, mul_zero, add_zero, dvd_zero]
  choose der der_eq using der
  have pow : ∃ e, F.q = p ^ (e + 1) := let ⟨e, h, k⟩ := F.q_spec; ⟨e - 1, by rwa [Nat.sub_add_cancel h]⟩
  obtain ⟨K₀, _, c, z₀, g₀, e⟩ := moved
  exact ⟨{
    B, Λ, δ, π, θ, f1, deep, onto, ker, katz, der_eq
    eis := ⟨p, F.q, Fact.out, F.odd, pow, _, _, der⟩
    large := hS, stalk := ⟨st.cnl, residue_surjective, st.etale, st.flat⟩
    moved := ⟨K₀, _, c, z₀, g.symm.toRingHom.comp g₀, fun μ => g.eq_symm_apply.2 ((hg _).trans (e μ))⟩
    eis_le := le, sp1 := sp, p_eq := rfl, q_eq := rfl, L_eq := rfl, L'_eq := rfl }, g, fun _ => hg _⟩

variable (σ : Spot Th S j)

theorem spot_near : S.Near (σ.δ.pull (head S (j + 1) _)) := near_low σ.eis_le σ.sp1

theorem spot_tw [CharP R p] (g : σ.Λ →+* R) {a : S.U₀} {f : S.LevelClassGroup →* _} (hf : S.kummerClass a = PadicInt.toZMod ∘ cls f) :
    IsTwistingDerivation (j + 1) (g.comp σ.π) (fun b => g (σ.eis.der a (σ.π b))) f σ.δ := by
  refine .of_chr (der_comp ((IsDer.iff.2 ⟨σ.eis.der a, rfl⟩).map g) σ.π) fun i h => ?_
  have e := map_dvd g (σ.der_eq a i h (S.out (S.art h)) (S.toCl_out _).symm)
  have v := dvd_val (R := R) (f (S.art h)).toAdd
  rw [CharP.cast_eq_zero, zero_dvd_iff, sub_eq_zero] at v
  simpa only [map_natCast, CharP.cast_eq_zero R p, zero_dvd_iff, g.map_add, apply_ite g, g.map_mul, g.map_zero, hf, Function.comp_apply, cls, toCl_out, v,
    Fin.le_def, Fin.val_succ, RingHom.comp_apply] using e

theorem p_dvd_dL_sub_der_kummerClass_of_hypU (hU : S.HasSplitArtinAndInjectiveUnits) (a : S.U₀) : (p : σ.Λ) ∣ σ.eis.dL a - σ.π (S.der (σ.θ.L (σ.δ.pull (head S (j + 1 + 1) _))) (S.kummerClass a)) := by
  have := (spot_near σ).pComplete
  have := ((spot_near σ).map_finite (.of_surjective σ.π σ.onto)).pComplete
  obtain ⟨R, _, _, _, q, _, su, k⟩ := AdicCompletionLimits.exists_quot ((Ideal.span_singleton_le_iff_mem _).2 (PComplete.mem_maximalIdeal p σ.Λ))
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast q p).symm.trans (k.ge (Ideal.mem_span_singleton_self _)))
  obtain ⟨f, hf⟩ := exists_hom hU a
  have e := map_dvd (q.comp σ.π) (der_toZMod (σ.θ.L (σ.δ.pull (head S (j + 1 + 1) _))) (cls_mem f))
  rw [map_natCast, CharP.cast_eq_zero, zero_dvd_iff, RingHom.map_sub, sub_eq_zero] at e
  rw [← Ideal.mem_span_singleton, ← k, RingHom.sub_mem_ker_iff, Eis.dL, σ.L_eq, hf]
  exact ((spot_tw σ q hf).aug_L hU (by omega) (spot_near σ) ((spot_near σ).map_finite (.of_surjective (q.comp σ.π) (su.comp σ.onto))) σ.θ).trans e.symm

end ArtinAllFields.EisensteinContinuation₃.Sh
