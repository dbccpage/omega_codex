import Gln.Functoriality.SmallRank.NumberFields.SUnits.Chevalley
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.CuspidalRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.SplitPlaces
section
open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions
noncomputable section
namespace ChebotarevDegreeOne

lemma exists_t1 (hC : Chebotarev) {k N : Fld} [NumberField k] [FiniteDimensional ℚ N] (hN : k ≤ N)
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (y : Qb) :
    ∃ Q : Ideal Zb, Q.IsMaximal ∧ (∀ p ∈ B, (p : Zb) ∉ Q) ∧ Dec Q ≤ Gal k ∧
      (∀ σ : G, Ine (σ • Q) ≤ Gal k) ∧ (y ∉ N → ∃ φ ∈ Dec Q, φ ∈ Gal N ∧ φ y ≠ y) := by
  have := fd_adjoin y
  have := nf (⊥ : Fld)
  obtain ⟨N', hf, hle, hn⟩ := exists_normal (N ⊔ IntermediateField.adjoin ℚ {y})
  obtain ⟨g, hg, hgy⟩ : ∃ g ∈ Gal N, y ∉ N → g y ≠ y := by
    by_cases h : y ∈ N
    · exact ⟨1, one_mem _, fun h' => (h' h).elim⟩
    · by_contra! hc
      exact h (mem_of_fixed fun g hg => (hc g hg).2)
  have h1 : N ≤ N' := le_sup_left.trans hle
  obtain ⟨Q, hQ, hQB, hI, φ, hφ, hφg⟩ := hC ⊥ N' hf ⟨bot_le, fun g _ h hh => hn g h hh⟩ g
    (AutomorphyLiftingStatement.Gal_bot g) B hB
  have hφN : φ ∈ Gal N := by
    simpa using mul_mem hg (inv_mem (Gal_anti h1 hφg))
  have hIN : Ine Q ≤ Gal N' := fun x hx => hI ⟨hx, AutomorphyLiftingStatement.Gal_bot x⟩
  refine ⟨Q, hQ, hQB, fun d hd => ?_, fun σ x hx => ?_, fun hy => ⟨φ, frob_Dec hφ, hφN, fun e => hgy hy ?_⟩⟩
  · obtain ⟨j, i, hi, n, hn', rfl⟩ := cyc N' bot_le hφ (AutomorphyLiftingStatement.Gal_bot d) hd
    have hk : Gal N' ≤ Gal k := Gal_anti (hN.trans h1)
    exact mul_mem (mul_mem (pow_mem (Gal_anti hN hφN) j) (hk (hIN hi.1))) (hk hn')
  · have h2 := hIN (AutomorphyLiftingStatement.mem_Ine_smul.1 hx)
    have h3 := hn σ _ h2
    rw [show σ * (σ⁻¹ * x * σ) * σ⁻¹ = x by group] at h3
    exact Gal_anti (hN.trans h1) h3
  · have := mem_Gal_adjoin.1 (Gal_anti (le_sup_right.trans hle) hφg)
    rw [← e]; conv_rhs => rw [← this, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
    rw [e]

end ChebotarevDegreeOne
end
end
section
open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions WeilDeligneTheory.B
noncomputable section
namespace ChebotarevDegreeOne

lemma exists_degree_one_place_selection (hC : Chebotarev) {k N : Fld} [NumberField k] [FiniteDimensional ℚ N] (hN : k ≤ N)
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) {α : Type} (y : α → Qb) (U : Finset α) :
    ∃ Q : α → Ideal Zb, (∀ u, (Q u).IsMaximal) ∧ ∀ u ∈ U, (∀ p ∈ B, (p : Zb) ∉ Q u) ∧ Dec (Q u) ≤ Gal k ∧
      (∀ σ : G, Ine (σ • Q u) ≤ Gal k) ∧ (y u ∉ N → ∃ φ ∈ Dec (Q u), φ ∈ Gal N ∧ φ (y u) ≠ y u) ∧
      ∀ u' ∈ U, ∀ p : ℕ, p.Prime → (p : Zb) ∈ Q u → (p : Zb) ∈ Q u' → Q u = Q u' := by
  induction U using Finset.induction_on with
  | empty =>
    obtain ⟨M, hM⟩ := Ideal.exists_maximal Zb
    exact ⟨fun _ => M, fun _ => hM, by simp⟩
  | insert a U ha ih =>
    obtain ⟨Q, hm, hQ⟩ := ih
    choose pr hpr hprQ using fun u => @exists_prime_under (Q u) (hm u)
    obtain ⟨Q₀, h0, hB0, hD0, hI0, hy0⟩ := exists_t1 hC hN (B ∪ U.image pr) (by
      intro p hp; rcases Finset.mem_union.1 hp with h | h
      · exact hB p h
      · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h; exact hpr u) (y a)
    have key : ∀ u ∈ U, ∀ p : ℕ, p.Prime → (p : Zb) ∈ Q₀ → (p : Zb) ∈ Q u → False :=
      fun u hu p hp h1 h2 => by
        have e := prime_unique (Ideal.IsMaximal.ne_top (hm u)) hp (hpr u) h2 (hprQ u)
        exact hB0 (pr u) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)) (e ▸ h1)
    refine ⟨Function.update Q a Q₀, fun u => ?_, fun u hu => ?_⟩
    · by_cases h : u = a
      · rw [h, Function.update_self]; exact h0
      · rw [Function.update_of_ne h]; exact hm u
    rcases Finset.mem_insert.1 hu with h | hu
    · rw [h, Function.update_self]
      refine ⟨fun p hp => hB0 p (Finset.mem_union_left _ hp), hD0, hI0, hy0, fun u' hu' p hp h1 h2 => ?_⟩
      rcases Finset.mem_insert.1 hu' with h' | hu'
      · rw [h', Function.update_self]
      · have hne : u' ≠ a := fun e => ha (e ▸ hu')
        rw [Function.update_of_ne hne] at h2
        exact (key u' hu' p hp h1 h2).elim
    · have hne : u ≠ a := fun e => ha (e ▸ hu)
      obtain ⟨a1, a2, a3, a4, a5⟩ := hQ u hu
      rw [Function.update_of_ne hne]
      refine ⟨a1, a2, a3, a4, fun u' hu' p hp h1 h2 => ?_⟩
      rcases Finset.mem_insert.1 hu' with h' | hu'
      · rw [h', Function.update_self] at h2
        exact (key u hu p hp h2 h1).elim
      · have hne' : u' ≠ a := fun e => ha (e ▸ hu')
        rw [Function.update_of_ne hne'] at h2 ⊢
        exact a5 u' hu' p hp h1 h2

lemma exists_T2 (hC : Chebotarev) (k : Fld) [NumberField k] (S : Finset (HeightOneSpectrum (𝓞 k)))
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) {m : ℕ} (hm : 0 < m) {ζ : Qb} (hζ : IsPrimitiveRoot ζ m) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 k)), Disjoint T S ∧
      (∀ t ∈ T, ∃ (Q : Ideal Zb) (_ : Q.IsMaximal), placeUnderMaximalIdeal₃ k Q = t ∧ Dec Q ≤ Gal k ∧ ∃ p : ℕ, p.Prime ∧ p ∉ B ∧
        (p : Zb) ∈ Q ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Ine P ≤ Gal k) ∧
      (∀ t ∈ T, ∀ t' ∈ T, ∀ p : ℕ, p.Prime → (p : 𝓞 k) ∈ t.asIdeal → (p : 𝓞 k) ∈ t'.asIdeal → t = t') ∧
      ∀ u : kˣ, (∀ v ∉ S, (m : ℤ) ∣ ord v u) →
      (∀ t ∈ T, ∃ c : k, t.valuation k (c ^ m / u - 1) < 1) →
      ∃ y : Qb, y ^ m = ((u : k) : Qb) ∧ ∀ h ∈ Gal k, h ζ = ζ → h y = y := by
  have := fd_adjoin ζ
  obtain ⟨B', hB', -, hBS⟩ := exists_B S hm.ne'
  obtain ⟨U, hU⟩ := vFinite k m hm S
  choose y hy using fun u : kˣ => IsAlgClosed.exists_pow_nat_eq ((u : k) : Qb) hm
  obtain ⟨Q, hm', hQ⟩ := exists_degree_one_place_selection hC (le_sup_left : k ≤ k ⊔ IntermediateField.adjoin ℚ {ζ}) (B' ∪ B)
    (fun p hp => (Finset.mem_union.1 hp).elim (hB' p) (hB p)) y U
  haveI := hm'
  choose pr hpr hprQ using fun u => exists_prime_under (Q u)
  have av : ∀ u ∈ U, ∀ p ∈ B', (p : Zb) ∉ Q u := fun u hu p hp => (hQ u hu).1 p (Finset.mem_union_left _ hp)
  refine ⟨U.image fun u => placeUnderMaximalIdeal₃ k (Q u), Finset.disjoint_left.2 fun v hv => ?_, fun t ht => ?_,
    fun t ht t' ht' p hp h1 h2 => ?_, fun u hu hT => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    exact (hBS _ (av u hu)).1
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨a1, a2, a3, -, -⟩ := hQ u hu
    refine ⟨Q u, hm' u, rfl, a2, pr u, hpr u, fun h => a1 _ (Finset.mem_union_right _ h) (hprQ u),
      hprQ u, fun P hP h => ?_⟩
    obtain ⟨g, rfl⟩ := AutomorphyLiftingStatement.same_bot (hpr u) (hm' u) hP (hprQ u) h
    exact a3 g
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 ht'
    have e := (hQ u hu).2.2.2.2 u' hu' p hp ((nat_mem_under k _ p).1 h1) ((nat_mem_under k _ p).1 h2)
    simp only [e]
  obtain ⟨u₀, hu₀, b, rfl⟩ := hU u hu
  obtain ⟨a1, a2, a3, a4, a5⟩ := hQ u₀ hu₀
  have hyN : y u₀ ∈ k ⊔ IntermediateField.adjoin ℚ {ζ} := by
    by_contra hc
    obtain ⟨φ, hφD, hφN, hne⟩ := a4 hc
    obtain ⟨c, hz⟩ := hT _ (Finset.mem_image_of_mem _ hu₀)
    refine hne (root_fixed_of_approximation₂ (hBS _ (av u₀ hu₀)).2 u₀ (c := c / b) ?_ (hy u₀) (Gal_anti le_sup_left hφN) hφD
      fun e he => NumberField.RingOfIntegers.ext ?_)
    · rw [div_pow, div_div, mul_comm]; simpa using hz
    · exact fix_mu' hm hζ (mem_Gal_adjoin.1 (Gal_anti le_sup_right hφN))
        (congrArg (fun x : Zb => (x : Qb)) he)
  refine ⟨y u₀ * ((b : k) : Qb), by rw [mul_pow, hy]; simp, fun h hh e => ?_⟩
  rw [map_mul, mem_Gal.1 hh _ (b : k).2,
    mem_Gal.1 (show h ∈ Gal _ by rw [Gal_sup]; exact ⟨hh, mem_Gal_adjoin.2 e⟩) _ hyN]

end ChebotarevDegreeOne
end
end
section
open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions WeilDeligneTheory.B
noncomputable section
namespace ChebotarevDegreeOne

def principalUnits₂ {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) : Subgroup (v.adicCompletion k)ˣ where
  carrier := {x | Valued.v ((x : v.adicCompletion k) - 1) < 1}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_setOf_eq, Units.val_mul] at *
    have h1 : Valued.v (x : v.adicCompletion k) = 1 := by
      simpa using Valuation.map_one_add_of_lt _ hx
    have e : (x : v.adicCompletion k) * y - 1 = x * (y - 1) + (x - 1) := by ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ hx
    rw [map_mul, h1, one_mul]; exact hy
  inv_mem' {x} hx := by
    simp only [Set.mem_setOf_eq, Units.val_inv_eq_inv_val] at *
    have h1 : Valued.v (x : v.adicCompletion k) = 1 := by
      simpa using Valuation.map_one_add_of_lt _ hx
    have e : (x : v.adicCompletion k)⁻¹ - 1 = -(x - 1) * (x : v.adicCompletion k)⁻¹ := by
      field_simp; ring
    rw [e, map_mul, Valuation.map_neg, map_inv₀, h1, inv_one, mul_one]; exact hx

lemma mem_principalUnits {k : Fld} [NumberField k] {v : HeightOneSpectrum (𝓞 k)} {x : (v.adicCompletion k)ˣ} :
    x ∈ principalUnits₂ v ↔ Valued.v ((x : v.adicCompletion k) - 1) < 1 := Iff.rfl

lemma approx2 {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) {r : ℕ} (u : kˣ)
    (z e : (v.adicCompletion k)ˣ) (h : loc v u = z ^ r * e) (he : e ∈ principalUnits₂ v) :
    ∃ c : k, v.valuation k (c ^ r / u - 1) < 1 := by
  obtain ⟨p, hp⟩ := v.valuation_exists_uniformizer k
  set K := v.adicCompletion k
  have hp' : Valued.v (algebraMap k K p) = WithZero.exp (-1 : ℤ) := by rw [valued_loc, hp]
  have hlt : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hn := Valued.locally_const (x := algebraMap k K p) (by rw [hp']; exact WithZero.exp_ne_zero)
  have hu : algebraMap k K u = (z : K) ^ r * e := congrArg Units.val h
  have hu0 : algebraMap k K u ≠ 0 := by
    rw [hu]; exact mul_ne_zero (pow_ne_zero _ z.ne_zero) e.ne_zero
  have hc : Continuous fun w : K => w ^ r / algebraMap k K u - (e : K)⁻¹ + algebraMap k K p := by
    fun_prop
  have hz : (fun w : K => w ^ r / algebraMap k K u - (e : K)⁻¹ + algebraMap k K p) z = algebraMap k K p := by
    simp only; rw [hu, div_mul_eq_div_div, div_self (pow_ne_zero _ z.ne_zero), one_div, sub_self, zero_add]
  have hn' := (hc.tendsto' (z : K) _ hz) hn
  obtain ⟨c, hc⟩ := (HeightOneSpectrum.denseRange_algebraMap k v).mem_nhds hn'
  refine ⟨c, ?_⟩
  rw [← valued_loc]
  have e1 : algebraMap k K (c ^ r / u - 1) =
      ((algebraMap k K c ^ r / algebraMap k K u - (e : K)⁻¹ + algebraMap k K p) - algebraMap k K p) +
        ((e : K)⁻¹ - 1) := by
    simp
  rw [e1]
  have h1 : Valued.v (e : K) = 1 := by
    have := Valuation.map_one_add_of_lt _ (mem_principalUnits.1 he); simpa using this
  refine Valuation.map_add_lt _ (Valuation.map_sub_lt _ ?_ (hp' ▸ hlt)) ?_
  · have : Valued.v (algebraMap k K c ^ r / algebraMap k K u - (e : K)⁻¹ + algebraMap k K p) =
      Valued.v (algebraMap k K p) := hc
    rw [this, hp']; exact hlt
  · have e2 : (e : K)⁻¹ - 1 = -((e : K) - 1) * (e : K)⁻¹ := by field_simp; ring
    rw [e2, map_mul, Valuation.map_neg, map_inv₀, h1, inv_one, mul_one]; exact mem_principalUnits.1 he

end ChebotarevDegreeOne
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WithZero WeilDeligneTheory WeilDeligneTheory.B
noncomputable section
namespace ChebotarevDegreeOne

def IsKummerPlaces (k : Fld) [NumberField k] (B : Finset ℕ) (T : Finset (HeightOneSpectrum (𝓞 k))) : Prop :=
  (∀ t ∈ T, ∃ (Q : Ideal Zb) (_ : Q.IsMaximal), placeUnderMaximalIdeal₃ k Q = t ∧ Dec Q ≤ Gal k ∧ ∃ p : ℕ, p.Prime ∧ p ∉ B ∧
    (p : Zb) ∈ Q ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Ine P ≤ Gal k) ∧
  (∀ t ∈ T, ∀ t' ∈ T, ∀ p : ℕ, p.Prime → (p : 𝓞 k) ∈ t.asIdeal → (p : 𝓞 k) ∈ t'.asIdeal → t = t')

lemma exists_kummerPlaces_pow_of_local_pow (hC : Chebotarev) (k : Fld) [NumberField k] (S : Finset (HeightOneSpectrum (𝓞 k)))
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) {r : ℕ} (hr : r.Prime) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 k)), Disjoint T S ∧ IsKummerPlaces k B T ∧ ∀ u : kˣ,
      (∀ v ∉ S, (r : ℤ) ∣ ord v u) → (∀ t ∈ T, loc t u ∈ (powMonoidHom r).range ⊔ principalUnits₂ t) →
      ∃ w, u = w ^ r := by
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb r
  obtain ⟨T, h1, hp, hd, h2⟩ := exists_T2 hC k S B hB hr.pos hζ
  refine ⟨T, h1, ⟨hp, hd⟩, fun u hu hT => ?_⟩
  obtain ⟨y, hy, hf⟩ := h2 u hu fun t ht => by
    obtain ⟨a, ⟨z, rfl⟩, e, he, hae⟩ := Subgroup.mem_sup.1 (hT t ht)
    exact approx2 t u z e hae.symm he
  obtain ⟨d, j, e, hj, w, hw⟩ := sah_lemma_cyclotomic hr.pos hζ u hy hf
  rcases (Nat.dvd_prime hr).1 ⟨j, e⟩ with rfl | rfl
  · exact ⟨w, by simpa using hw⟩
  · obtain rfl : j = 1 := (Nat.mul_eq_left hr.ne_zero).1 e.symm
    have : y ∈ k := mem_of_fixed fun g hg => hf g hg (mem_Gal.1 hg _ (by simpa using hj))
    have h0 : (⟨y, this⟩ : k) ≠ 0 := fun h => by
      rw [show y = 0 from congrArg Subtype.val h, zero_pow hr.ne_zero] at hy
      simpa using hy.symm
    exact ⟨Units.mk0 _ h0, Units.ext (Subtype.ext (by simpa using hy.symm))⟩

lemma eventually_mem_principalUnits {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) :
    ∀ᶠ x : (v.adicCompletion k)ˣ in 𝓝 1, x ∈ principalUnits₂ v := by
  obtain ⟨p, hp⟩ := v.valuation_exists_uniformizer k
  set K := v.adicCompletion k
  have hp' : Valued.v (algebraMap k K p) = WithZero.exp (-1 : ℤ) := by rw [valued_loc, hp]
  have hlt : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hn := Valued.locally_const (x := algebraMap k K p) (by rw [hp']; exact WithZero.exp_ne_zero)
  have hc : Continuous fun x : Kˣ => ((x : K) - 1) + algebraMap k K p := by fun_prop
  have hz : (fun x : Kˣ => ((x : K) - 1) + algebraMap k K p) 1 = algebraMap k K p := by simp
  filter_upwards [(hc.tendsto' 1 _ hz) hn] with x hx
  have hx' : Valued.v (((x : K) - 1) + algebraMap k K p) = Valued.v (algebraMap k K p) := hx
  rw [mem_principalUnits, show (x : K) - 1 = (((x : K) - 1) + algebraMap k K p) - algebraMap k K p by ring]
  exact Valuation.map_sub_lt _ (by rw [hx', hp']; exact hlt) (by rw [hp']; exact hlt)

lemma mu_T2 (hC : Chebotarev) {k : Fld} [NumberField k] {r : ℕ} (hr : r.Prime)
    (S : Finset (HeightOneSpectrum (𝓞 k))) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (l : IdeleGroup₄ k →* Multiplicative (ZMod r)) (hl : ∀ᶠ a in 𝓝 1, l a = 1) :
    ∃ (μ : IdeleGroup₄ k →* Multiplicative (ZMod r)) (T : Finset (HeightOneSpectrum (𝓞 k))), Disjoint T S ∧
      IsKummerPlaces k B T ∧ IsOpen (μ.ker : Set (IdeleGroup₄ k)) ∧ (∀ u, μ (principalIdele₄ k u) = 1) ∧
      ∀ a, (∀ v ∉ S, Valued.v (evI v a : v.adicCompletion k) = 1) → (∀ t ∈ T, evI t a ∈ principalUnits₂ t) →
        μ a = l a := by
  obtain ⟨T, hd, hTo, hT⟩ := exists_kummerPlaces_pow_of_local_pow hC k S B hB hr
  let U : Subgroup (IdeleGroup₄ k) :=
    IdelesUnitOutside₂ (S : Set _) ⊓ ⨅ t, ⨅ _ : t ∈ T, ((powMonoidHom r).range ⊔ principalUnits₂ t).comap (evI t)
  have mU : ∀ a, a ∈ U ↔ a ∈ IdelesUnitOutside₂ (S : Set _) ∧ ∀ t ∈ T, evI t a ∈ (powMonoidHom r).range ⊔ principalUnits₂ t :=
    fun a => by simp only [U, Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
  obtain ⟨μ, hμ, hU⟩ := extend_U hr U (principalIdele₄ k) l fun b hb u z hz => by
    have e : ∀ v, CharactersWithLocalConditions.loc v u = evI v (principalIdele₄ k u) := fun v => (ideleComponent_principalIdele₂ v u).symm
    obtain ⟨w, rfl⟩ := hT u (fun v hv => by
      have := congrArg (fun a => Valued.v (evI v a : v.adicCompletion k)) hz
      simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
        mem_idelesUnitOutside₂.1 ((mU b).1 hb).1 v hv, one_mul] at this
      rw [ord_eq, dvd_neg, e, this, log_pow]
      exact Dvd.intro _ rfl) fun t ht => by
      have h1 := ((mU b).1 hb).2 t ht
      have h2 : evI t z ^ r ∈ (powMonoidHom r).range ⊔ principalUnits₂ t := Subgroup.mem_sup_left ⟨evI t z, rfl⟩
      have : CharactersWithLocalConditions.loc t u = (evI t b)⁻¹ * evI t z ^ r := by
        rw [e, ← map_pow, ← hz, map_mul, inv_mul_cancel_left]
      rw [this]; exact mul_mem (inv_mem h1) h2
    rw [map_pow, map_pow, pow_r]
  refine ⟨μ, T, hd, hTo, Subgroup.isOpen_of_mem_nhds _ (g := 1) (by
    have : ∀ᶠ a : IdeleGroup₄ k in 𝓝 1, ∀ v ∈ T, evI v a ∈ principalUnits₂ v := (eventually_all_finset T).2 fun v _ =>
      (continuous_ideleComponent₄ v).continuousAt.eventually (by rw [map_one]; exact eventually_mem_principalUnits v)
    filter_upwards [this, hl, (isOpen_idelesUnitOutside (S : Set _)).mem_nhds (one_mem _)] with a h h' ha
    show μ a = 1
    rw [hU a ((mU a).2 ⟨ha, fun t ht => Subgroup.mem_sup_right (h t ht)⟩), h']), hμ,
    fun a ha ht => hU a ((mU a).2 ⟨mem_idelesUnitOutside₂.2 fun v hv => ha v hv, fun t ht' => Subgroup.mem_sup_right (ht t ht')⟩)⟩

end ChebotarevDegreeOne
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WeilDeligneTheory WeilDeligneTheory.B
noncomputable section
namespace ChebotarevDegreeOne

lemma real_root {n : ℕ} (hn : Odd n) (x : ℝ) : ∃ y : ℝ, y ^ n = x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  rcases le_or_gt 0 x with hx | hx
  · exact ⟨x ^ ((n : ℝ)⁻¹), Real.rpow_inv_natCast_pow hx hn0⟩
  · refine ⟨-((-x) ^ ((n : ℝ)⁻¹)), ?_⟩
    rw [Odd.neg_pow hn, Real.rpow_inv_natCast_pow (by linarith) hn0, neg_neg]

set_option maxHeartbeats 100000 in
lemma arch_pow {k : Type} [Field k] [NumberField k] {n : ℕ} (hn : Odd n)
    (x : ({w : InfinitePlace k // w.IsReal} → ℝˣ) × ({w : InfinitePlace k // w.IsComplex} → ℂˣ)) :
    ∃ y, y ^ n = x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hr : ∀ a : ℝˣ, ∃ b : ℝˣ, b ^ n = a := fun a => by
    obtain ⟨b, hb⟩ := real_root hn (a : ℝ)
    have : b ≠ 0 := by rintro rfl; rw [zero_pow hn0] at hb; exact a.ne_zero hb.symm
    exact ⟨Units.mk0 b this, Units.ext (by simpa using hb)⟩
  have hc : ∀ a : ℂˣ, ∃ b : ℂˣ, b ^ n = a := fun a => by
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ) (Nat.pos_of_ne_zero hn0)
    have : b ≠ 0 := by rintro rfl; rw [zero_pow hn0] at hb; exact a.ne_zero hb.symm
    exact ⟨Units.mk0 b this, Units.ext (by simpa using hb)⟩
  choose fr hfr using hr
  choose fc hfc using hc
  exact ⟨(fun w => fr (x.1 w), fun w => fc (x.2 w)),
    Prod.ext (funext fun w => by simp [hfr]) (funext fun w => by simp [hfc])⟩

set_option maxHeartbeats 50000 in
lemma ideleComponent_localIdele_self {k : Type} [Field k] [NumberField k] (w : HeightOneSpectrum (𝓞 k))
    (y : (w.adicCompletion k)ˣ) : evI w (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y) = y :=
  Units.ext (AutomorphicRepresentationsGL.ev_update_self w 1 y.val)

set_option maxHeartbeats 50000 in
lemma ideleComponent_localIdele_of_ne₂ {k : Type} [Field k] [NumberField k] {v w : HeightOneSpectrum (𝓞 k)} (h : v ≠ w)
    (y : (w.adicCompletion k)ˣ) : evI v (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y) = 1 :=
  Units.ext ((AutomorphicRepresentationsGL.ev_update_ne h 1 y.val).trans (map_one (AutomorphicRepresentationsGL.ev v)))


end ChebotarevDegreeOne
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WeilDeligneTheory WeilDeligneTheory.B
noncomputable section
namespace ChebotarevDegreeOne
set_option maxHeartbeats 50000 in
lemma rationalIdele_snd_eq_principal_snd {k : Type} [Field k] [NumberField k] (a : kˣ) : (AutomorphicRepresentationsGL.principalIdele₂ k a).2 = (principalIdele₄ k a).2 := by
  simp only [AutomorphicRepresentationsGL.principalIdele₂, principalIdele₄, MonoidHom.prod_apply]
end ChebotarevDegreeOne
namespace LocalGlobalTorsion.T

theorem chebotarev_degree_one_places_holds : Chr := by
  intro F _ _ n Z χ B hn hn2 hχ
  have hC := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  have hodd : Odd n := hn.odd_of_ne_two hn2
  let l : IdeleGroup₄ F →* Multiplicative (ZMod n) := ∏ v ∈ Z, (χ v).comp (evI v)
  have hl : ∀ a, l a = ∏ v ∈ Z, χ v (evI v a) := fun a => MonoidHom.finsetProd_apply _ _ _
  obtain ⟨μ, T, hd, ⟨hT1, hT2⟩, ho, hpr, hag⟩ := ChebotarevDegreeOne.mu_T2 hC hn Z (B.filter Nat.Prime)
    (fun p hp => (Finset.mem_filter.1 hp).2) l (by
      have : ∀ᶠ a : IdeleGroup₄ F in 𝓝 1, ∀ v ∈ Z, evI v a ∈ ChebotarevDegreeOne.principalUnits₂ v := (eventually_all_finset Z).2 fun v _ =>
        (continuous_ideleComponent₄ v).continuousAt.eventually (by rw [map_one]; exact ChebotarevDegreeOne.eventually_mem_principalUnits v)
      filter_upwards [this] with a h
      rw [hl]; exact Finset.prod_eq_one fun v hv => hχ v hv _ (h v hv))
  have harch : ∀ x, μ (x, 1) = 1 := fun x => by
    obtain ⟨y, rfl⟩ := ChebotarevDegreeOne.arch_pow hodd x
    rw [show ((y ^ n, 1) : IdeleGroup₄ F) = (y, 1) ^ n from Prod.ext rfl (one_pow n).symm, map_pow, pow_r]
  let θ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* Multiplicative (ZMod n) := μ.comp (MonoidHom.inr _ _)
  have hjI : ∀ w y, θ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = μ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y) := fun _ _ => rfl
  have key : ∀ (w : HeightOneSpectrum (𝓞 F)) (y : (w.adicCompletion F)ˣ), w ∉ Z →
      Valued.v (y : w.adicCompletion F) = 1 → (w ∈ T → y ∈ ChebotarevDegreeOne.principalUnits₂ w) →
      θ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = 1 := by
    intro w y hw hy hT
    rw [hjI, hag _ (fun v hv => ?_) (fun t ht => ?_), hl]
    · exact Finset.prod_eq_one fun v hv => by
        rw [ChebotarevDegreeOne.ideleComponent_localIdele_of_ne₂ (fun e : v = w => hw (by rw [← e]; exact hv)), map_one]
    · by_cases h : v = w
      · subst h; rw [ChebotarevDegreeOne.ideleComponent_localIdele_self]; exact hy
      · rw [ChebotarevDegreeOne.ideleComponent_localIdele_of_ne₂ h]; simp
    · by_cases h : t = w
      · subst h; rw [ChebotarevDegreeOne.ideleComponent_localIdele_self]; exact hT ht
      · rw [ChebotarevDegreeOne.ideleComponent_localIdele_of_ne₂ h]; exact one_mem _
  refine ⟨θ, ho.preimage (Continuous.prodMk_right 1), fun a => ?_, fun w hw y => ?_,
    fun w hw y hne hy => ?_⟩
  · have e : (((1 : _), (AutomorphicRepresentationsGL.principalIdele₂ F a).2) : IdeleGroup₄ F) = principalIdele₄ F a * (((principalIdele₄ F a).1)⁻¹, 1) :=
      Prod.ext (mul_inv_cancel _).symm (by rw [ChebotarevDegreeOne.rationalIdele_snd_eq_principal_snd]; exact (mul_one _).symm)
    show μ (1, (AutomorphicRepresentationsGL.principalIdele₂ F a).2) = 1
    rw [e, map_mul, hpr, harch, one_mul]
  · rw [hjI, hag _ (fun v hv => ?_) (fun t ht => ?_), hl]
    · rw [Finset.prod_eq_single w (fun v _ hne => by rw [ChebotarevDegreeOne.ideleComponent_localIdele_of_ne₂ hne, map_one])
        (fun h => (h hw).elim), ChebotarevDegreeOne.ideleComponent_localIdele_self]
    · rw [ChebotarevDegreeOne.ideleComponent_localIdele_of_ne₂ (fun e : v = w => hv (by rw [e]; exact hw))]; simp
    · rw [ChebotarevDegreeOne.ideleComponent_localIdele_of_ne₂ (fun e : t = w => Finset.disjoint_left.1 hd ht (by rw [e]; exact hw))]; exact one_mem _
  · have hwT : w ∈ T := by
      by_contra h
      exact hne (key w y hw hy (fun h' => (h h').elim))
    obtain ⟨Q, hQ, rfl, hD, p, hp, hpB, hpQ, hun⟩ := hT1 _ hwT
    refine ⟨p, hp, fun h => hpB (Finset.mem_filter.2 ⟨h, hp⟩), (UnitaryShimuraModels.GenericFibreUniqueness.deg_one F Q hD hp hpQ).1, hun,
      fun y' hy' => key _ y' hw ?_ (fun _ => hy'), fun w' hw' hne' hpw' y' hy' => key w' y' hw' hy' ?_⟩
    · simpa using Valuation.map_one_add_of_lt _ hy'
    · exact fun h => (hne' (hT2 w' h _ hwT p hp hpw' ((nat_mem_under F Q p).2 hpQ))).elim

end LocalGlobalTorsion.T

end
end
