import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.PoitouTateCriterion
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CMCharacters
section
open NumberField IsDedekindDomain
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
theorem exists_xi (hC : Chebotarev) (hPT : PoitouTate) (k : Fld) [NumberField k] {r : ℕ} (hr : r.Prime)
    (v₀ : HeightOneSpectrum (𝓞 k)) (h0 : (r : 𝓞 k) ∉ v₀.asIdeal) :
    ∃ ξ : Gal k →* Multiplicative (ZMod r), IsOpen (ξ.ker : Set (Gal k)) ∧ RealTrivial ξ ∧
      UnramHom ξ v₀ ∧ FrobVal ξ v₀ (Multiplicative.ofAdd 1) ∧
      ∀ᶠ v in Filter.cofinite, UnramHom ξ v := by
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb r
  have := fd_adjoin ζ
  let N := k ⊔ k ⊔ IntermediateField.adjoin ℚ {ζ}
  have hN : GalOver k N := galOver_N ⟨le_rfl, fun g a h b => mul_mem (mul_mem a b) (inv_mem a)⟩ le_rfl hr hζ
  have l4 : IntermediateField.adjoin ℚ {ζ} ≤ N := le_sup_right
  have hplc : ∀ (P : Ideal Zb) [P.IsMaximal] (p : ℕ), (p : 𝓞 k) ∈ (placeUnderMaximalIdeal₃ k P).asIdeal ↔ (p : Zb) ∈ P :=
    fun P _ p => nat_mem_under k P p
  obtain ⟨P₀, _, e₀⟩ := CharactersWithLocalConditions.exists_over v₀
  obtain ⟨p₀, pp, pQ⟩ := exists_prime_under P₀
  have hB : ∀ p ∈ ({p₀, r} : Finset ℕ), p.Prime := by simp [pp, hr]
  obtain ⟨S, hS⟩ := exists_places k {p₀, r} hB
  have vS : v₀ ∈ S := (hS _).2 ⟨p₀, by simp, e₀ ▸ (hplc _ _).2 pQ⟩
  obtain ⟨U, hU⟩ := vFinite k r hr.pos S
  choose y hy using fun u : kˣ => IsAlgClosed.exists_pow_nat_eq ((u : k) : Qb) hr.pos
  choose Q hQ hQB hQs hQy using fun u : kˣ => exists_t hC hN.1 {p₀, r} hB (y u)
  let T := U.image fun u => placeUnderMaximalIdeal₃ k (Q u)
  have hST : Disjoint S T := Finset.disjoint_left.2 fun v hv hT => by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨p, hp, h⟩ := (hS _).1 hv
    exact hQB u p hp ((hplc _ _).1 h)
  obtain ⟨ξ, ho, hre, hun, hfr⟩ := criterion_of_PT hPT k r hr S T hST
    (fun v hv => (hS v).2 ⟨r, by simp, hv⟩) (fun v => if v = v₀ then 1 else 0) (by
      intro u hu hT
      obtain ⟨u₀, hu₀, b, rfl⟩ := hU u hu
      have hyN : y u₀ ∈ N := by
        by_contra hc
        obtain ⟨φ, hφ, hne⟩ := hQy u₀ hc
        obtain ⟨z, hz⟩ := hT _ (Finset.mem_image_of_mem _ hu₀)
        refine hne (fix_of_loc (hQB u₀ r (by simp)) u₀
          (z / CharactersWithLocalConditions.loc _ b) ?_ (hy u₀) hφ.2 hφ.1 fun e he => NumberField.RingOfIntegers.ext ?_)
        · rw [div_pow, ← hz, map_mul, map_pow, mul_div_cancel_right]
        · exact fix_mu hr hζ (mem_Gal_adjoin.1 (Gal_anti l4 (hQs u₀ hφ)))
            (congrArg (fun x : Zb => (x : Qb)) he)
      refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs with hv
      · rw [hv, ← e₀, one_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
        refine dvd_ord hN (fun g hg => ?_) _ (y := y u₀ * ((b : k) : Qb))
          (mul_mem hyN (hN.1 (b : k).2)) (by rw [mul_pow, hy]; simp)
        rw [Gal_sup, Gal_sup]
        refine ⟨⟨hg.2, hg.2⟩, mem_Gal_adjoin.2 (congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃
          (fun h => h0 (e₀ ▸ (hplc _ _).2 h)) hζ.toInteger_isPrimitiveRoot.pow_eq_one hg.1))⟩
      · simp)
  exact ⟨ξ, ho, hre, hun _ (Finset.disjoint_left.1 hST vS), by simpa using hfr _ vS,
    T.eventually_cofinite_notMem.mono hun⟩
theorem kummer2 (H : Subgroup G) (r : Qb) (h : ∀ g ∈ H, g (r ^ 2) = r ^ 2) :
    ∃ θ : H →* ℂˣ, ∀ g : H, (θ g = 1 ∧ (g : G) r = r) ∨ (θ g = -1 ∧ (g : G) r = -r) := by
  have a : ∀ g : H, (g : G) r = r ∨ (g : G) r = -r := fun g =>
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, h g g.2])
  by_cases r0 : r = 0
  · exact ⟨1, fun g => .inl ⟨rfl, by simp [r0]⟩⟩
  have n : -r ≠ r := fun e => r0 (by linear_combination (-1 / 2 : Qb) * e)
  refine ⟨MonoidHom.mk' (fun g => if (g : G) r = r then 1 else -1) fun g g' => ?_, fun g => ?_⟩
  · rcases a g with e | e <;> rcases a g' with e' | e' <;> simp [e, e', n]
  · rcases a g with e | e <;> simp [e, n]
theorem unif_unr (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] : ∃ ϖ : 𝓞 k, algebraMap _ Zb ϖ ∈ P ∧
    ∀ (N : Fld) [FiniteDimensional ℚ N], k ≤ N → LocalInertiaGroup k P ≤ Gal N → ∀ b : 𝓞 N,
      algebraMap _ Zb b = algebraMap _ Zb ϖ → b ∉ P.under (𝓞 N) ^ 2 := by
  set p := P.under (𝓞 k)
  have h0 : p ≠ ⊥ := under_ne_bot k P
  obtain ⟨π, hπ, hπ2⟩ := Ideal.exists_mem_pow_notMem_pow_succ p h0 Ideal.IsPrime.ne_top' 1
  have e : Ideal.span {π} ⊔ p ^ 2 = p ^ 1 := Ideal.eq_prime_pow_of_succ_lt_of_le h0
    (right_lt_sup.2 fun h => hπ2 (h (Ideal.mem_span_singleton_self _)))
    (sup_le ((Ideal.span_singleton_le_iff_mem _).2 hπ) (Ideal.pow_le_pow_right (by norm_num)))
  rw [pow_one] at e hπ
  refine ⟨π, hπ, fun N _ h hI b hb hm => ?_⟩
  have := nf N
  let _ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower k N Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : (P.under (𝓞 N)).LiesOver p := ⟨rfl⟩
  have r := ram_eq k N P
  rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal, Subgroup.relIndex_eq_one.2 (show Ine P ⊓ Gal k ≤ _ from hI),
    ← Ideal.ramificationIdx'_eq_ramificationIdx p _ h0] at r
  have l : p.map (algebraMap (𝓞 k) (𝓞 N)) ≤ P.under (𝓞 N) := Ideal.map_le_iff_le_comap.2 fun a ha => ha
  refine (Ideal.ramificationIdx'_ne_one_iff l).2 ?_ r
  rw [← e, Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
  refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) (Ideal.pow_right_mono l 2)
  rwa [show algebraMap (𝓞 k) (𝓞 N) π = b from FaithfulSMul.algebraMap_injective _ Zb hb.symm]
theorem false_of_inertia_fixes_sqrt_product {k M : Fld} [FiniteDimensional ℚ M] {P : Ideal Zb} [hP : P.IsMaximal] {t : G} {x ϖ r : Zb}
    (le : k ≤ M) (ht : t ∈ Gal k) (nm : ∀ g ∈ Gal M, t * g * t⁻¹ ∈ Gal M) (h2 : ((2 : ℕ) : Zb) ∈ P)
    (ha : t⁻¹ • x - x ∉ P) (fx : ∀ g ∈ Gal M, g • x = x) (hp : ϖ ∈ P) (fp : ∀ g ∈ Gal k, g • ϖ = ϖ)
    (hϖ : ∀ (N : Fld) [FiniteDimensional ℚ N], k ≤ N → LocalInertiaGroup k P ≤ Gal N → ∀ b : 𝓞 N,
      algebraMap _ Zb b = ϖ → b ∉ P.under (𝓞 N) ^ 2) (hr : r ^ 2 = 1 + ϖ * x) (hI : LocalInertiaGroup k P ≤ Gal M)
    (H : ∀ g ∈ LocalInertiaGroup k P, g (r * t⁻¹ r) = r * t⁻¹ r) : False := by
  let y := r * t⁻¹ • r
  have := fd_adjoin (y : Qb)
  obtain ⟨N, _, l1, l2, hN⟩ : ∃ (N : Fld) (_ : FiniteDimensional ℚ N), M ≤ N ∧ (y : Qb) ∈ N ∧ LocalInertiaGroup k P ≤ Gal N :=
    ⟨M ⊔ IntermediateField.adjoin ℚ {(y : Qb)}, inferInstance, le_sup_left,
      SetLike.le_def.1 le_sup_right (IntermediateField.mem_adjoin_simple_self ℚ _), fun g hg => by
        rw [Gal_sup]; exact ⟨hI hg, mem_Gal_adjoin.2 (H g hg)⟩⟩
  have inN : ∀ z : Zb, (∀ g ∈ Gal M, g • z = z) → ∃ b : 𝓞 N, algebraMap _ Zb b = z := fun z hz =>
    exists_alg z (l1 (mem_of_fixed fun g hg => congrArg (fun x : Zb => (x : Qb)) (hz g hg)))
  obtain ⟨bp, ep⟩ := inN ϖ fun g hg => fp g (Gal_anti le hg)
  obtain ⟨bx, ex⟩ := inN x fx
  obtain ⟨bx', ex'⟩ := inN (t⁻¹ • x) fun g hg => by
    conv_rhs => rw [← fx _ (nm g hg)]
    simp [mul_smul]
  obtain ⟨b, eb⟩ := exists_alg (k := N) y l2
  have hy : (y - 1) * (y + 1) = (x + t⁻¹ • x + ϖ * x * t⁻¹ • x) * ϖ := by
    have : (t⁻¹ • r) ^ 2 = 1 + ϖ * t⁻¹ • x := by
      rw [← smul_pow', hr, smul_add, smul_mul', smul_one, fp _ (inv_mem ht)]
    simp only [y]
    linear_combination (t⁻¹ • r) ^ 2 * hr + (1 + ϖ * x) * this
  have y1 : y - 1 ∈ P ∧ y + 1 ∈ P := by
    rcases hP.isPrime.mem_or_mem (hy ▸ P.mul_mem_left _ hp) with h | h
    · exact ⟨h, by convert add_mem h h2 using 1; push_cast; ring⟩
    · exact ⟨by convert sub_mem h h2 using 1; push_cast; ring, h⟩
  have hb : (bx + bx' + bp * bx * bx') * bp ∈ P.under (𝓞 N) ^ 2 := by
    rw [show (bx + bx' + bp * bx * bx') * bp = (b - 1) * (b + 1) from FaithfulSMul.algebraMap_injective _ Zb (by
      simp only [map_mul, map_add, map_sub, map_one, ep, ex, ex', eb, hy]), pow_two]
    exact Ideal.mul_mem_mul (by simpa [Ideal.under, eb] using y1.1) (by simpa [Ideal.under, eb] using y1.2)
  have := nf N
  rcases Ideal.IsPrime.mul_mem_pow _ hb with h | h
  · refine ha ?_
    have h : x + t⁻¹ • x + ϖ * x * t⁻¹ • x ∈ P := by simpa [Ideal.under, ep, ex, ex'] using h
    convert sub_mem (sub_mem h (P.mul_mem_right (x * t⁻¹ • x) hp)) (P.mul_mem_right x h2) using 1
    push_cast; ring
  · exact hϖ N (le.trans l1) hN bp ep h
theorem exists_dyadic_quadratic_character (hC : Chebotarev) (hPT : PoitouTate) (k : Fld) [NumberField k] (hk0 : IsTotallyReal k)
    (v₀ : HeightOneSpectrum (𝓞 k)) (P : Ideal Zb) (hP : P.IsMaximal) (ov : P.under (𝓞 k) = v₀.asIdeal)
    (m : ℕ) (hm : m.Prime) (m2 : m ≠ 2) (hv : ((2 : ℕ) : 𝓞 k) ∈ v₀.asIdeal) :
    ∃ (M : Fld) (_ : FiniteDimensional ℚ M) (_ : IsTotallyReal M) (ξ : G → Multiplicative (ZMod m))
    (θ : Gal M →* ℂˣ) (N : Fld) (t : G), k ≤ M ∧
    IsHom (Gal k) ξ ∧ (∀ g ∈ Gal k, ξ g = 1 ↔ g ∈ Gal M) ∧ FiniteDimensional ℚ N ∧
    (∀ g : Gal M, (g : G) ∈ Gal N → θ g = 1) ∧ (∀ g, θ g ^ 2 = 1) ∧ t ∈ WW k P ∧
    ξ t = Multiplicative.ofAdd 1 ∧ ∃ g g' : Gal M, (g : G) ∈ WW k P ∧ (g' : G) = t * g * t⁻¹ ∧
      θ g' ≠ θ g := by
  have h2 : ((2 : ℕ) : Zb) ∈ P := (nat_mem_under k P 2).1 (ov ▸ hv)
  obtain ⟨ξ, ho, hre, hun, hfr, -⟩ := exists_xi hC hPT k hm v₀
    fun h => m2 (prime_unique v₀.isPrime.ne_top hm Nat.prime_two h hv)
  obtain ⟨M, hs, hM, hk⟩ := cut_field hk0 ξ ho hre
  have := hs.2.1
  obtain ⟨t, ht⟩ := exists_frob k P
  have xt : ξ ⟨t, ht.1⟩ = Multiplicative.ofAdd 1 := hfr P hP ov _ ht
  have hI : LocalInertiaGroup k P ≤ Gal M := fun g hg => (hk ⟨g, hg.2⟩).2 (hun P hP ov ⟨g, hg.2⟩ hg.1)
  have nm : ∀ g ∈ Gal M, t * g * t⁻¹ ∈ Gal M := fun g hg => conj_mem_of_eq_ker ξ (Gal_anti hs.1) hk ht.1 hg
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 M, t⁻¹ • algebraMap _ Zb a - algebraMap _ Zb a ∉ P := by
    by_contra! c
    obtain ⟨h, hh, hi⟩ := exists_mul_mem_inertia₄ M P t⁻¹ c
    have := mul_mem (hI ⟨hi, (Gal k).mul_mem (inv_mem ht.1) (Gal_anti hs.1 hh)⟩) (inv_mem hh)
    rw [mul_inv_cancel_right, inv_mem_iff] at this
    have := xt.symm.trans ((hk ⟨t, ht.1⟩).1 this)
    have := Fact.mk hm.one_lt
    exact one_ne_zero (α := ZMod m) (ofAdd_eq_one.1 ‹_›)
  have fx : ∀ g ∈ Gal M, g • algebraMap _ Zb a = algebraMap _ Zb a := fun g hg => smul_alg hg a
  generalize algebraMap _ Zb a = x at ha fx
  obtain ⟨p, hp, hϖ⟩ := unif_unr k P
  have fp : ∀ g ∈ Gal k, g • algebraMap _ Zb p = algebraMap _ Zb p := fun g hg => smul_alg hg p
  generalize algebraMap _ Zb p = ϖ at hp hϖ fp
  obtain ⟨r, hr⟩ : ∃ r : Zb, r ^ 2 = 1 + ϖ * x := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((1 + ϖ * x : Zb) : Qb) two_pos
    exact ⟨⟨r, IsIntegral.of_pow two_pos (hr ▸ (1 + ϖ * x : Zb).2)⟩, RingOfIntegers.ext hr⟩
  obtain ⟨θ, hθ⟩ := kummer2 (Gal M) r fun g hg => by
    have : g • r ^ 2 = r ^ 2 := by rw [hr, smul_add, smul_mul', smul_one, fx g hg, fp g (Gal_anti hs.1 hg)]
    exact congrArg (fun x : Zb => (x : Qb)) this
  have n1 : (1 : ℂˣ) ≠ -1 := fun e => by
    have := congrArg Units.val e
    norm_num at this
  have r0 : (r : Qb) ≠ -r := fun e => by
    have : r = 0 := RingOfIntegers.ext (show (r : Qb) = 0 by linear_combination (1 / 2 : Qb) * e)
    rw [this] at hr
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (by
      rw [show (1 : Zb) = -(ϖ * x) by linear_combination -hr]; exact neg_mem (P.mul_mem_right _ hp)))
  refine ⟨M, this, hM, fun g => if h : g ∈ Gal k then ξ ⟨g, h⟩ else 1, θ, _, t, hs.1,
    fun a ha b hb => ?_, fun g hg => ?_, fd_adjoin (r : Qb), fun g hg => ?_, fun g => ?_, mem_weilGroup_of_isFrob ht, ?_, ?_⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb), ← map_mul]; rfl
  · simp only [dif_pos hg]; exact (hk ⟨g, hg⟩).symm
  · exact (hθ g).elim (·.1) fun h => absurd ((mem_Gal_adjoin.1 hg).symm.trans h.2) r0
  · rcases hθ g with h | h <;> simp [h.1]
  · simp only [dif_pos ht.1]; exact xt
  by_contra! c
  refine false_of_inertia_fixes_sqrt_product hs.1 ht.1 nm h2 ha fx hp fp hϖ hr hI fun g hg => ?_
  have e := c ⟨g, hI hg⟩ ⟨_, nm g (hI hg)⟩ (localInertiaGroup_le_weilGroup hg) rfl
  have f : ∀ s : Qb, (t * g * t⁻¹) r = s → g (t⁻¹ r) = t⁻¹ s := fun s h => by simp [← h]
  rcases hθ ⟨g, hI hg⟩ with h | h <;> rcases hθ ⟨_, nm g (hI hg)⟩ with h' | h'
  · rw [map_mul, h.2, f _ h'.2]
  · exact absurd (h.1.symm.trans (e.symm.trans h'.1)) n1
  · exact absurd (h'.1.symm.trans (e.trans h.1)) n1
  · rw [map_mul, h.2, f _ h'.2]; simp
theorem dyadicQuadraticCharacter_of_poitouTate (hC : Chebotarev) (hPT : PoitouTate) : T.DyadicQuadraticCharacter := fun K v₀ m hm m2 hv =>
  let ⟨M, a, b, h⟩ := exists_dyadic_quadratic_character hC hPT K.K K.tr v₀ _ (pt K v₀).max (pt K v₀).ov m hm m2 hv
  ⟨⟨M, a, b⟩, h⟩
end AutomorphicRepresentationsGL
end
end
section
namespace AutomorphicRepresentationsGL
theorem hka (C : WeilDeligneTheory.CFT) (W : WeilGroupTheorems) (B : Bas) (G' : GlobalGLTheorems) : T.ArtinFiniteOrderGaloisToHeckeCharacter ∧ T.CycOf ∧ T.HeckeCM ∧ T.DyadicQuadraticCharacter :=
  ⟨art C B.locF B.locInf G'.loc.ht, cycOf C, heckeCM W B G'.loc.ht (GaloisRepresentationBasics.parOps B G'),
    dyadicQuadraticCharacter_of_poitouTate W.cheb (WeilDeligneTheory.poitouTate C.gr W.hecke W.rc W.weil)⟩
end AutomorphicRepresentationsGL
end
