import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockRegularity.RegularityCriterion
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockRegularity.Coinvariants
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DecompositionCharacterLifts
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter Function ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂
open scoped Topology
open Ideal.Quotient (mkₐ mk_surjective eq_zero_iff_mem)
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

theorem exists_wt (v : DistinguishedWildPrimes D) (i : Fin D.N) :
    ∃ h : ℤ, (RankInduction₂.blk D 0).wt v i = some h ∧ h = (if up v.1.1 then 1 else -1) * D.κ * (D.b - i : ℤ) := by
  refine ⟨_, ?_, rfl⟩
  simp only [RankInduction₂.blk]
  rw [if_pos ⟨v.2, Nat.zero_le _, by simp [i.2]⟩]
  congr 1

theorem exists_sep (v : DistinguishedWildPrimes D) (m : ℤ) (hm : m ≠ 1) :
    ∃ g : Dec v.1.1, g.1.1 ∈ v.1.1.place.I ∧ padicIntHom p O ↑(D.K.ε g.1 ^ m) - padicIntHom p O ↑(D.K.ε g.1) ≠ 0 := by
  obtain ⟨u, hu⟩ : IsUnit ((p + 1 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
  obtain ⟨g, hg, e⟩ := exists_mem_I_eps_eq v.1.2 u
  obtain ⟨a, a0, -, ha⟩ := D.K.G.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
  refine ⟨⟨⟨_, ha⟩, v.1.1.place.I_le_D (pow_mem hg a)⟩, pow_mem hg a, fun h => hm ?_⟩
  have inj : Injective (padicIntHom p O) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    by_contra x0
    obtain ⟨n, u', hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible x0 PadicInt.irreducible_p
    rw [hn, map_mul, map_pow, map_natCast, ((u'.isUnit).map _).mul_right_eq_zero] at hx
    exact NeZero.ne p (by exact_mod_cast (pow_eq_zero_iff'.1 hx).1)
  have ε1 : D.K.ε ⟨g ^ a, ha⟩ = u ^ a := by
    change eps p (g ^ a) = _
    rw [map_pow, e]
  rw [ε1] at h
  have h1 : (u ^ a) ^ (m - 1) = 1 := by
    rw [zpow_sub_one, show (u ^ a) ^ m = u ^ a from Units.ext (inj (sub_eq_zero.1 h)), mul_inv_cancel]
  by_contra hm
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, sub_ne_zero.2 hm, h1⟩)
  have h2 : (((p + 1) ^ (a * n) : ℕ) : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) := by
    rw [Nat.cast_pow, ← hu, ← Units.val_pow_eq_pow_val, pow_mul, hn, Units.val_one, Nat.cast_one]
  have h3 : 1 < (p + 1) ^ (a * n) := Nat.one_lt_pow (Nat.mul_ne_zero a0.ne' n0.ne') (by simpa using NeZero.pos p)
  exact absurd (Nat.cast_injective h2) h3.ne'

theorem isUnit_of_sub_one {R n : Type} [CommRing R] [IsLocalRing R] [Fintype n] [DecidableEq n] {X : Matrix n n R}
    (h : ∀ i k, (X - 1) i k ∈ maximalIdeal R) : IsUnit X := by
  refine (Matrix.isUnit_iff_isUnit_det X).2 (isUnit_of_map_unit (residue R) _ ?_)
  rw [RingHom.map_det, show (residue R).mapMatrix X = 1 from Matrix.ext fun i k => ?_, Matrix.det_one]
  · exact isUnit_one
  · have := (residue_eq_zero_iff _).2 (h i k)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    simpa [Matrix.one_apply, apply_ite (residue R)] using this

variable {𝔩 : Ideal (𝔹 O D)}

theorem algebraMap_notMem [pr : 𝔩.IsPrime] (h0 : (p : 𝔹 O D) ∉ 𝔩) {z : O} (hz : z ≠ 0) : algebraMap O (𝔹 O D) z ∉ 𝔩 := fun h => by
  have q : (𝔩.comap (algebraMap O (𝔹 O D))).IsPrime := Ideal.comap_isPrime _ _
  have e := IsLocalRing.eq_maximalIdeal (q.isMaximal fun b => hz (by rw [← Ideal.mem_bot, ← b]; exact h))
  have m : (p : O) ∈ 𝔩.comap (algebraMap O (𝔹 O D)) := e ▸ IsScal.p_mem
  rw [Ideal.mem_comap, map_natCast] at m
  exact h0 m

theorem regAt_core [pr : 𝔩.IsPrime] (h0 : (p : 𝔹 O D) ∉ 𝔩)
    (out : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i k : Fin D.N), Out (n := 2 * D.b) (up v.1.1) i k → (uB O D).c v g i k ∈ 𝔩)
    (diag : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i : Fin D.N), (uB O D).c v g i i - (uB O D).δ v g i ∈ 𝔩)
    (J : Ideal (𝔹 O D)) (hb : blks O D ≤ J) (hJ : J ≤ 𝔩) (Z : DistinguishedWildPrimes D → Supp D.N)
    (hST : ∀ v i k, (Z v).S i k → i ≠ k → (Z v).T i k)
    (hS : ∀ v g i k, ¬(Z v).S i k → (uB O D).c v g i k ∈ J)
    (hT : ∀ v g i, ¬(Z v).T i i → (uB O D).c v g i i - (uB O D).δ v g i ∈ J)
    (uni : ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] (f : 𝔹 O D →ₐ[O] B) [IsLocalHom f], IsBlk O ((uB O D).map f) →
      ((uB O D).w ∈ J → f (uB O D).w = 0) → (∀ v g i k, ¬(Z v).S i k → f ((uB O D).c v g i k) = 0) →
      (∀ v g i, ¬(Z v).T i i → f ((uB O D).c v g i i) = f ((uB O D).δ v g i)) → J ≤ RingHom.ker f) :
    RegAt J 𝔩 := by
  classical
  let U := 𝔹 O D ⧸ J
  have : Nontrivial U := Ideal.Quotient.nontrivial_iff.2 fun e => pr.ne_top (top_le_iff.1 (e ▸ hJ))
  have : IsCNL U := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.factor hb) (Ideal.Quotient.factor_surjective hb)
  have : IsLocalHom (Ideal.Quotient.mk J) := .of_surjective _ mk_surjective
  obtain ⟨n, π, sπ, hC⟩ := Smo.exists_pres (algebraMap O U) (mk_surjective.forall.2 fun r => ⟨Ser.const O r, by
    have := map_nonunit (Ideal.Quotient.mk J) _ (Ideal.span_le.2 (Set.range_subset_iff.2 Ser.X_mem) (Ser.sub_const_mem r))
    rwa [map_sub, Ideal.Quotient.mk_algebraMap] at this⟩)
  choose hh hwt hval using fun v => exists_wt (D := D) v
  have sep (v : DistinguishedWildPrimes D) (i k : Fin D.N) : hh v i - hh v k ≠ 1 := by
    rw [hval, hval]
    have := D.two_le_κ
    intro e
    have hd : (D.κ : ℤ) ∣ 1 := ⟨(if up v.1.1 then 1 else -1) * ((k : ℤ) - i), e.symm.trans (by ring)⟩
    have := Int.le_of_dvd one_pos hd
    omega
  choose gg hgI hgz using fun v i k => exists_sep (O := O) v _ (sep v i k)
  let za (x : DistinguishedWildPrimes D × Fin D.N × Fin D.N) : O :=
    padicIntHom p O ↑(D.K.ε (gg x.1 x.2.1 x.2.2).1 ^ (hh x.1 x.2.1 - hh x.1 x.2.2)) - padicIntHom p O ↑(D.K.ε (gg x.1 x.2.1 x.2.2).1)
  have := Fintype.ofFinite (DistinguishedWildPrimes D)
  let z : O := ∏ x, za x
  have z0 : z ^ (2 * D.N) ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun x _ => hgz _ _ _)
  refine regAt_of_pres pr hJ π sπ (algebraMap_notMem h0 z0) (u' := MvPowerSeries.C (z ^ (2 * D.N))) (by rw [hC]; rfl) fun r rK rQ => ?_
  let Q := (𝔩.map (Ideal.Quotient.mk J)).comap π
  let K := RingHom.ker π
  have KQ : K ≤ Q := fun x hx => by simp [Q, Ideal.mem_comap, show π x = 0 from hx]
  have hQ1 : Q ≠ ⊤ := fun e => pr.ne_top ((Ideal.eq_top_iff_one _).2 ((Ideal.mem_quotient_iff_mem hJ).1 (by
    simpa [Q] using (Ideal.eq_top_iff_one _).1 e)))
  refine of_derivations hQ1 _ (fun N hN Nm hm => ?_) r rK rQ
  let A := Smo.PS n O ⧸ N
  have : Nontrivial A := Ideal.Quotient.nontrivial_iff.2 fun e => (maximalIdeal.isMaximal _).ne_top (top_le_iff.1 (e ▸ Nm))
  have : IsLocalRing A := .of_surjective' _ mk_surjective
  have : IsArtinianRing A := by
    obtain ⟨m, hm⟩ := hm
    refine (isArtinianRing_iff_isNilpotent_maximalIdeal A).2 ⟨m, ?_⟩
    have e : maximalIdeal A = (maximalIdeal (Smo.PS n O)).map (Ideal.Quotient.mk N) :=
      (IsLocalRing.map_maximalIdeal_of_surjective _ mk_surjective).symm
    rw [Ideal.zero_eq_bot, e, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hm
  have : IsLocalHom (Ideal.Quotient.mk N) := .of_surjective _ mk_surjective
  have lO : IsLocalHom (algebraMap O A) := ⟨fun o h => by
    have h1 : IsUnit ((algebraMap O (Smo.PS n O)) o) := isUnit_of_map_unit (Ideal.Quotient.mk N) _ (by rwa [Ideal.Quotient.mk_algebraMap])
    have h2 := MvPowerSeries.isUnit_iff_constantCoeff.1 h1
    rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, MvPowerSeries.constantCoeff_C] at h2⟩
  let V : Ideal A := K.map (Ideal.Quotient.mk N)
  let Q' : Ideal A := Q.map (Ideal.Quotient.mk N)
  have hQV : ∀ q ∈ Q', ∀ a ∈ V, q * a = 0 := fun q hq a ha => by
    obtain ⟨q, hq', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ mk_surjective).1 hq
    obtain ⟨a, ha', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ mk_surjective).1 ha
    rw [← map_mul, eq_zero_iff_mem]
    exact hN (Ideal.mul_mem_mul hq' ha')
  have VQ : V ≤ Q' := Ideal.map_mono KQ
  have V2 : ∀ a ∈ V, ∀ b ∈ V, a * b = 0 := fun a ha => hQV a (VQ ha)
  have Vm : V ≤ maximalIdeal A := by
    refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
    exact map_nonunit (Ideal.Quotient.mk N) x (le_maximalIdeal (fun e => hQ1 (top_le_iff.1 (e ▸ KQ))) hx)
  let B := A ⧸ V
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.2 fun e => (maximalIdeal.isMaximal A).ne_top (top_le_iff.1 (e ▸ Vm))
  have : IsLocalRing B := .of_surjective' _ mk_surjective
  have : IsArtinianRing B := mk_surjective.isArtinianRing (f := Ideal.Quotient.mk V)
  have : IsCNL B := completeNoetherianLocal_of_artinian B
  have : IsLocalHom (Ideal.Quotient.mk V) := .of_surjective _ mk_surjective
  let α : Smo.PS n O →+* B := (Ideal.Quotient.mk V).comp (Ideal.Quotient.mk N)
  have αK : K ≤ RingHom.ker α := fun x hx => by
    rw [RingHom.mem_ker, RingHom.comp_apply, eq_zero_iff_mem]; exact Ideal.mem_map_of_mem _ hx
  let θ : U →+* B := RingHom.liftOfSurjective π sπ ⟨α, αK⟩
  have θπ : ∀ x, θ (π x) = α x := fun x => RingHom.liftOfRightInverse_comp_apply π _ _ ⟨α, αK⟩ x
  let ψ : 𝔹 O D →ₐ[O] B :=
    { toRingHom := θ.comp (Ideal.Quotient.mk J)
      commutes' := fun o => by
        change θ (Ideal.Quotient.mk J (algebraMap O _ o)) = algebraMap O B o
        rw [Ideal.Quotient.mk_algebraMap, ← hC, θπ]
        rfl }
  have ψs : Surjective ψ := fun b => by
    obtain ⟨a, rfl⟩ := mk_surjective b
    obtain ⟨x, rfl⟩ := mk_surjective a
    obtain ⟨r, hr⟩ := mk_surjective (π x)
    exact ⟨r, show θ (Ideal.Quotient.mk J r) = _ by rw [hr, θπ]; rfl⟩
  have lψ : IsLocalHom ψ.toRingHom := .of_surjective _ ψs
  have : IsLocalHom ψ := ⟨fun x h => lψ.1 x h⟩
  have ψJ : ∀ r ∈ J, ψ r = 0 := fun r hr => by
    change θ (Ideal.Quotient.mk J r) = 0
    rw [eq_zero_iff_mem.2 hr, map_zero]
  have hB : IsBlk O ((uB O D).map ψ) := (blks_le_ker_iff_isBlk ψ).1 fun r hr => ψJ r (hb hr)
  have memQ : ∀ (x : A) (r : 𝔹 O D), Ideal.Quotient.mk V x = ψ r → r ∈ 𝔩 → x ∈ Q' := fun x r e hr => by
    obtain ⟨y, hy⟩ := sπ (Ideal.Quotient.mk J r)
    have yQ : y ∈ Q := by
      change π y ∈ 𝔩.map _
      rw [hy]
      exact Ideal.mem_map_of_mem _ hr
    have : x - Ideal.Quotient.mk N y ∈ V := by
      rw [← Ideal.Quotient.eq, e]
      change θ _ = _
      rw [← hy, θπ]; rfl
    simpa using Q'.add_mem (VQ this) (Ideal.mem_map_of_mem (Ideal.Quotient.mk N) yQ)
  obtain ⟨m, hm⟩ : IsNilpotent (maximalIdeal B) := IsLocalRing.jacobson_eq_maximalIdeal (R := B) ⊥ bot_ne_top ▸ IsArtinianRing.isNilpotent_jacobson_bot
  have δ1 (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i : Fin D.N) : ψ ((uB O D).δ v g i) - 1 ∈ maximalIdeal B := by
    have := map_nonunit ψ.toRingHom _ (Ser.X_mem (O := O) (BlockCoordinate.δ (D := D) v g i))
    simpa [uB, Blk.of] using this
  have c1 (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i k : Fin D.N) : (((uB O D).c v g).map ψ - 1) i k ∈ maximalIdeal B := by
    have := map_nonunit ψ.toRingHom _ (Ser.X_mem (O := O) (BlockCoordinate.c (D := D) v g i k))
    simpa [uB, Blk.of, Matrix.one_apply, apply_ite ψ] using this
  choose δ' hδ sδ hδI hδV using fun v i => exists_char_lift (O := O) (Ideal.Quotient.mkₐ O V) mk_surjective (hB.chr v i) (fun g => δ1 v g i)
    (Rep.smooth hm (hB.chr v i).cont) (hh v i) (fun g hg => hB.wt v g i (hh v i) (hwt v i) hg)
  let sec : B → A := surjInv mk_surjective
  have hsec : ∀ b, Ideal.Quotient.mk V (sec b) = b := surjInv_eq mk_surjective
  let s (v : DistinguishedWildPrimes D) (g : Dec v.1.1) : Matrix (Fin D.N) (Fin D.N) A := .of fun i k =>
    if ¬(Z v).S i k then 0 else if i = k ∧ ¬(Z v).T i i then δ' v i g else sec (ψ ((uB O D).c v g i k))
  have hs (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i k) : Ideal.Quotient.mk V (s v g i k) = ψ ((uB O D).c v g i k) := by
    simp only [s, Matrix.of_apply]
    split_ifs with a b
    · obtain ⟨rfl, b⟩ := b
      rw [← sub_eq_zero]
      have := ψJ _ (hT v g i b)
      rw [map_sub, sub_eq_zero] at this
      rw [this, sub_eq_zero]
      exact hδV v i g
    · exact hsec _
    · rw [map_zero, ψJ _ (hS v g i k a)]
  have s0 (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i k) (h : ¬(Z v).S i k) : s v g i k = 0 := by simp [s, h]
  have sd (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i) (h : ¬(Z v).T i i) : s v g i i = δ' v i g := by simp [s, h, (Z v).refl i]
  have hs' (v : DistinguishedWildPrimes D) (g : Dec v.1.1) : (s v g).map (Ideal.Quotient.mk V) = ((uB O D).c v g).map ψ := Matrix.ext fun i k => hs v g i k
  let L (v : DistinguishedWildPrimes D) : Lift v.1.1 (Z v) V :=
    { s := s v
      supp := s0 v
      defect := fun a b i k => by
        refine ⟨eq_zero_iff_mem.1 ?_, fun t => ?_⟩
        · have := congrFun (congrFun (hB.mul v a b) i) k
          rw [Blk.map_c, Blk.map_c, Blk.map_c, ← hs', ← hs', ← hs', ← Matrix.map_mul] at this
          simp only [Matrix.map_apply] at this
          rw [Matrix.sub_apply, map_sub, ← this, sub_self]
        · rw [Matrix.sub_apply]
          by_cases q : (Z v).S i k
          · obtain rfl : i = k := by by_contra e; exact t (hST v i k q e)
            rw [Matrix.mul_apply, Finset.sum_eq_single i (fun j _ ne => ?_) (fun h => absurd (Finset.mem_univ _) h), sd v a i t,
              sd v b i t, sd v _ i t, (hδ v i).mul, sub_self]
            by_cases q1 : (Z v).S i j
            · rw [s0 v b j i fun q2 => t ((Z v).right i j i (hST v i j q1 (Ne.symm ne)) q2), mul_zero]
            · rw [s0 v a i j q1, zero_mul]
          · rw [s0 v _ i k q, sub_zero, Matrix.mul_apply]
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases q1 : (Z v).S i j
            · rw [s0 v b j k fun q2 => q ((Z v).trans i j k q1 q2), mul_zero]
            · rw [s0 v a i j q1, zero_mul]
      one := fun i k => by
        refine ⟨eq_zero_iff_mem.1 ?_, fun t => absurd trivial t⟩
        have e1 : (((uB O D).map ψ).c v 1) * ((uB O D).map ψ).c v 1 = ((uB O D).map ψ).c v 1 := by rw [← hB.mul, mul_one]
        have e2 : ((uB O D).c v 1).map ψ = 1 := (isUnit_of_sub_one (c1 v 1)).mul_left_cancel (by rw [mul_one]; exact e1)
        rw [Matrix.sub_apply, map_sub, hs, ← Matrix.map_apply (f := ψ) (M := (uB O D).c v 1), e2, sub_eq_zero]
        simp [Matrix.one_apply, apply_ite (Ideal.Quotient.mk V)]
      lc := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
        have e : ∀ᶠ g' in 𝓝 g, ∀ i k, ψ ((uB O D).c v g' i k) = ψ ((uB O D).c v g i k) :=
          eventually_all.2 fun i => eventually_all.2 fun k => (Rep.smooth hm (hB.cont v i k)).eventually_eq g
        have e' : ∀ᶠ g' in 𝓝 g, ∀ i, δ' v i g' = δ' v i g := eventually_all.2 fun i => (sδ v i).eventually_eq g
        exact (e.and e').mono fun g' h => Matrix.ext fun i k => by simp [s, h.1 i k, h.2 i] }
  let f : ℤ_[p] →+* A := (algebraMap O A).comp (padicIntHom p O)
  obtain ⟨a, ha⟩ : IsNilpotent (maximalIdeal A) := IsLocalRing.jacobson_eq_maximalIdeal (R := A) ⊥ bot_ne_top ▸ IsArtinianRing.isNilpotent_jacobson_bot
  have pa : (p : A) ^ a = 0 := by
    have := Ideal.pow_mem_pow (p_mem (O := O) (A := A) (p := p)) a
    rwa [ha, Ideal.zero_eq_bot, Ideal.mem_bot] at this
  have hp (v : DistinguishedWildPrimes D) : IsTorsionKilledByPow p (supportedIdealMatrices V (Z v).T) := ptors_of pa
  let u : A := algebraMap O A (z ^ (2 * D.N))
  have rel (v : DistinguishedWildPrimes D) (m : supportedIdealMatrices V (Z v).T) : u • m ∈ Submodule.span A
      {x | ∃ (g : Dec v.1.1) (m' : supportedIdealMatrices V (Z v).T), x = (L v).ad V2 g m' - pmul ((eps p g.1.1 : ℤ_[p]ˣ) : ℤ_[p]) m'} := by
    rw [show u = algebraMap O A z ^ (2 * D.N) from map_pow _ _ _]
    have memS : ∀ g i k, Out (n := 2 * D.b) (up v.1.1) i k → (L v).s g i k ∈ Q' := fun g i k h => memQ _ _ (hs v g i k) (out v g i k h)
    refine rel_mem (L v) V2 (hp v) f Q' hQV (if up v.1.1 then fun i : Fin D.N => (i : ℕ) else fun i => D.N - 1 - (i : ℕ)) (fun i => ?_) (fun i k h => ?_)
      (fun g a i h => memS g a i ?_) _ (fun i k _ => ?_) m
    · have := i.2; split_ifs <;> simp only <;> omega
    · have := i.2; have := k.2; split_ifs at h <;> simp only at h <;> exact Fin.ext (by omega)
    · have := i.2; have := a.2
      revert h
      cases up v.1.1 <;> simp [Out] <;> omega
    · let g := gg v i k
      refine ⟨g, algebraMap O A (za (v, i, k)), ?_, map_dvd _ (Finset.dvd_prod_of_mem za (Finset.mem_univ _))⟩
      have dQ : ∀ (g : Dec v.1.1) j, s v g j j - δ' v j g ∈ Q' := fun g j => by
        refine memQ _ ((uB O D).c v g j j - (uB O D).δ v g j) ?_ (diag v g j)
        rw [map_sub, map_sub, hs]
        exact congrArg _ (hδV v j g)
      have ek : δ' v i g * δ' v k g⁻¹ = algebraMap O A (padicIntHom p O ↑(D.K.ε g.1 ^ (hh v i - hh v k))) := by
        rw [hδI v i g (hgI v i k), hδI v k g⁻¹ (inv_mem (hgI v i k))]
        simp only [epow, Subgroup.coe_inv, map_inv, inv_zpow', zpow_sub, ← map_mul, ← Units.val_mul]
        rw [zpow_neg]
      have em : s v g i i * s v g⁻¹ k k - δ' v i g * δ' v k g⁻¹ ∈ Q' := by
        rw [show s v g i i * s v g⁻¹ k k - δ' v i g * δ' v k g⁻¹ = s v g i i * (s v g⁻¹ k k - δ' v k g⁻¹) + (s v g i i - δ' v i g) * δ' v k g⁻¹ by ring]
        exact Q'.add_mem (Q'.mul_mem_left _ (dQ _ _)) (Q'.mul_mem_right _ (dQ _ _))
      convert em using 1
      simp only [L, za, f, map_sub, RingHom.comp_apply, ek]
      change s v g i i * s v g⁻¹ k k - algebraMap O A (padicIntHom p O ↑(D.K.ε g.1)) - _ = _
      ring
  obtain ⟨E, _, P, hE, hι, hres⟩ := exists_push V Vm V2 u
  let : Algebra O E := (P.ι.comp (algebraMap O A)).toAlgebra
  have lE : IsLocalHom (algebraMap O E) := RingHom.isLocalHom_comp P.ι (algebraMap O A)
  choose c sc mc c0 cd cres using fun v => exists_corrected P V2 (L v) (hp v) (rel v)
  let w : A := if (uB O D).w ∈ J then 0 else sec (ψ (uB O D).w)
  have hw : Ideal.Quotient.mk V w = ψ (uB O D).w := by
    simp only [w]
    split_ifs with a
    · rw [map_zero, ψJ _ a]
    · exact hsec _
  let R : Blk D E := ⟨P.ι w, fun v g i => P.ι (δ' v i g), fun v g => c v g⟩
  let ρ : E →ₐ[O] B :=
    { toRingHom := P.res
      commutes' := fun o => (P.res_ι _).trans rfl }
  have hR : R.map ρ = (uB O D).map ψ := by
    ext <;> simp only [Blk.map_w, Blk.map_δ, Blk.map_c, Matrix.map_apply]
    · exact (P.res_ι w).trans hw
    · exact (P.res_ι _).trans (hδV _ _ _)
    · exact (cres _ _ _ _).trans (hs _ _ _ _)
  have hco : ∀ x, ρ (R.co x) = ψ (Ser.X O x) := fun x => by
    rw [← Rep.blk_co_map, hR, Rep.blk_co_map, uB, Rep.blk_co_of]
  have mco : ∀ x, R.co x ∈ maximalIdeal E := fun x => by
    refine (mem_maximalIdeal _).2 fun h => ?_
    have h' := h.map ρ
    rw [hco] at h'
    exact (mem_maximalIdeal _).1 (map_nonunit ψ.toRingHom _ (Ser.X_mem x)) h'
  let F := R.hom O
  have hF : (uB O D).map F = R := Blk.map_hom mco
  have FX : ∀ x, F (Ser.X O x) = R.co x := Ser.ev_X mco
  have : IsLocalHom F := (Ser.isLocalHom_iff F).2 fun x => FX x ▸ mco x
  have : IsLocalHom (algebraMap O B) := RingHom.isLocalHom_comp (Ideal.Quotient.mk V) (algebraMap O A)
  have ρF : ρ.comp F = ψ := (Ser.hom_ext ψ (ρ.comp F) fun x => by rw [AlgHom.comp_apply, FX, hco]).symm
  have hblk : IsBlk O ((uB O D).map F) := by
    rw [hF]
    refine ⟨fun v i => ⟨fun a b => ?_, isCont_of_lc ((sδ v i).comp P.ι), fun g hg => ?_⟩, fun v g i h e hg => ?_, mc, fun v i k =>
      isCont_of_lc ((sc v).comp fun X => X i k)⟩
    · exact (congrArg P.ι ((hδ v i).mul a b)).trans (map_mul _ _ _)
    · exact (congrArg P.ι ((hδ v i).tors g hg)).trans (map_one _)
    · obtain rfl : hh v i = h := Option.some.inj ((hwt v i).symm.trans e)
      exact congrArg P.ι (hδI v i g hg)
  have kerF : J ≤ RingHom.ker F := uni E F hblk (fun hJw => by
      rw [show F (uB O D).w = P.ι w from congrArg Blk.w hF]; simp [w, hJw])
    (fun v g i k h => by
      rw [show F ((uB O D).c v g i k) = c v g i k from congrFun (congrFun (congrFun (congrFun (congrArg Blk.c hF) v) g) i) k]
      exact c0 v g i k h)
    (fun v g i h => by
      rw [show F ((uB O D).c v g i i) = c v g i i from congrFun (congrFun (congrFun (congrFun (congrArg Blk.c hF) v) g) i) i,
        show F ((uB O D).δ v g i) = P.ι (δ' v i g) from congrFun (congrFun (congrFun (congrArg Blk.δ hF) v) g) i, cd v g i h]
      exact congrArg P.ι (sd v g i h))
  let G : U →+* E := Ideal.Quotient.lift J F.toRingHom kerF
  have hG : ∀ x, P.res (G x) = θ x := mk_surjective.forall.2 fun r => by
    exact DFunLike.congr_fun ρF r
  have ex : ∀ x : Smo.PS n O, ∃ m : V, P.j m = P.ι (Ideal.Quotient.mk N x) - G (π x) := fun x =>
    P.exact _ (by rw [map_sub, P.res_ι, hG, θπ]; exact sub_self _)
  choose d hd using ex
  refine ⟨{ toFun := fun x => (d x).1
            map_zero' := congrArg Subtype.val (show d 0 = 0 from P.inj (by rw [hd]; simp))
            map_add' := fun a b => congrArg Subtype.val (show d (a + b) = d a + d b from P.inj (by
              rw [map_add P.j, hd, hd, hd, map_add, map_add, map_add, map_add]; abel)) },
    fun x => (d x).2, fun a b => ?_, fun k hk => ?_⟩
  · refine congrArg Subtype.val (show d (a * b) = Ideal.Quotient.mk N a • d b + Ideal.Quotient.mk N b • d a from P.inj ?_)
    rw [map_add P.j, P.j_smul, P.j_smul, hd (a * b), map_mul, map_mul, map_mul, map_mul]
    have := P.j_mul (d a) (d b)
    rw [hd a, hd b] at this ⊢
    linear_combination -this
  · have kV : Ideal.Quotient.mk N k ∈ V := Ideal.mem_map_of_mem _ hk
    refine congrArg Subtype.val (show d k = u • (⟨_, kV⟩ : V) from P.inj ?_) |>.trans ?_
    · rw [hd, show π k = 0 from hk, map_zero, sub_zero]; exact P.ι_V ⟨_, kV⟩
    · simp only [Submodule.coe_smul, smul_eq_mul, u]
      rw [map_mul]
      rfl

end ArtinAllFieldsProofs.DecompositionCharacterLifts
