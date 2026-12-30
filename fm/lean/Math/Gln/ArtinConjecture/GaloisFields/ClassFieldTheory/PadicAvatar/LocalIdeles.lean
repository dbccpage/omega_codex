import Gln.ArtinConjecture.GaloisFields.Statements.WeilRepresentation.SplittingCharacterAvatar
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinGaloisProofs.LocalIdeleConjugation
open AutomorphicRepresentationsGL (ev upd)
open AdelicSymplecticBasics (Fv toV)
open ArtinGalois.AutZ
variable {K : Type} [Field K] [NumberField K]

def sg (v : RamanujanSelberg.Pl K) (a : Fv K v) : AutomorphicRepresentationsGL.FiniteAdeles₄ K := upd v 0 a
theorem eval_finiteAdeleSingle (v u : RamanujanSelberg.Pl K) (a : Fv K v) : ev u (sg v a) = if h : u = v then h ▸ a else 0 := by
  by_cases h : u = v
  · subst h; simp [sg, AutomorphicRepresentationsGL.ev_update_self]
  · simp [sg, h, AutomorphicRepresentationsGL.ev_update_ne h]
theorem eval_finiteAdeleSingle_self (v : RamanujanSelberg.Pl K) (a : Fv K v) : ev v (sg v a) = a := AutomorphicRepresentationsGL.ev_update_self _ _ _
theorem eval_finiteAdeleSingle_of_ne {v u : RamanujanSelberg.Pl K} (h : u ≠ v) (a : Fv K v) : ev u (sg v a) = 0 := by
  simp [sg, AutomorphicRepresentationsGL.ev_update_ne h]
theorem sg_one_mul_self (v : RamanujanSelberg.Pl K) : sg v 1 * sg v 1 = sg v 1 := AutomorphicRepresentationsGL.ext_ev fun u => by
  by_cases h : u = v
  · subst h; simp [eval_finiteAdeleSingle_self]
  · simp [eval_finiteAdeleSingle_of_ne h]
theorem finiteAdeleSingle_one_mul_algebraMap (v : RamanujanSelberg.Pl K) (x : K) : sg v 1 * algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) x = sg v (toV v x) := AutomorphicRepresentationsGL.ext_ev fun u => by
  by_cases h : u = v
  · subst h; simp [eval_finiteAdeleSingle_self, AutomorphicRepresentationsGL.ev_alg]
  · simp [eval_finiteAdeleSingle_of_ne h]
theorem continuous_finiteAdeleSingle (v : RamanujanSelberg.Pl K) : Continuous (sg (K := K) v) := by
  refine AutomorphicRepresentationsGL.continuous_finiteAdeles_of_components₃ {v} (fun a u hu => ?_) fun u => ?_
  · rw [eval_finiteAdeleSingle_of_ne (by simpa using hu)]; simp
  · by_cases h : u = v
    · subst h; simp only [eval_finiteAdeleSingle_self]; exact continuous_id
    · simp only [eval_finiteAdeleSingle_of_ne h]; exact continuous_const

theorem norm_lt_one {v : RamanujanSelberg.Pl K} {x : 𝓞 K} (h : x ∈ v.asIdeal) : ‖toV v (x : K)‖ < 1 :=
  (FinitePlace.norm_lt_one_iff_mem K v x).2 h

theorem map_finiteAdeleSingle_one_eq_zero {L : Type*} [NormedField L] (φ : AutomorphicRepresentationsGL.FiniteAdeles₄ K →+* L) (hc : Continuous φ) {v : RamanujanSelberg.Pl K} {x : 𝓞 K}
    (hx : x ∈ v.asIdeal) (h1 : 1 ≤ ‖φ (algebraMap K _ (x : K))‖) : φ (sg v 1) = 0 := by
  by_contra h0
  have e : φ (sg v 1) = 1 := by
    refine mul_left_cancel₀ h0 ?_
    rw [← map_mul, sg_one_mul_self, mul_one]
  have t : Tendsto (fun n : ℕ => φ (sg v (toV v (x : K) ^ n))) atTop (𝓝 0) := by
    have t1 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_lt_one hx)
    have h00 : sg v (0 : Fv K v) = 0 := AutomorphicRepresentationsGL.ext_ev fun u => by
      by_cases h : u = v
      · subst h; simp [eval_finiteAdeleSingle_self]
      · simp [eval_finiteAdeleSingle_of_ne h]
    have t2 := ((hc.comp (continuous_finiteAdeleSingle v)).tendsto 0).comp t1
    simpa [Function.comp_def, h00] using t2
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.1 t) 1 one_pos
  have := hn n le_rfl
  rw [dist_zero_right, ← map_pow, ← finiteAdeleSingle_one_mul_algebraMap, map_mul, e, one_mul, map_pow, map_pow, norm_pow] at this
  exact absurd this (not_lt.2 (one_le_pow₀ h1))

def evU (v : RamanujanSelberg.Pl K) : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ →* (Fv K v)ˣ := Units.map (ev v).toMonoidHom
theorem finiteLocalIdele_eq_snd_localIdele (w : RamanujanSelberg.Pl K) (y : (Fv K w)ˣ) : finId w y = (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 := by
  refine Units.ext (AutomorphicRepresentationsGL.ext_ev fun u => ?_)
  show ev u ((RamanujanSelberg.finitePlaceEmbedding (n := 1) w (RamanujanSelberg.blockScalarDiagonal 1 y)).val.det).2 = ev u (upd w 1 (y : Fv K w))
  rw [Matrix.det_fin_one]
  show 1 + RestrictedProduct.single (fun x : RamanujanSelberg.Pl K => x.adicCompletionIntegers K) w
    ((RamanujanSelberg.blockScalarDiagonal (n := 1) 1 y).val 0 0 - 1) u = _
  by_cases h : u = w
  · subst h
    rw [RestrictedProduct.single_eq_same, AutomorphicRepresentationsGL.ev_update_self]
    simp [RamanujanSelberg.blockScalarDiagonal]
  · rw [RestrictedProduct.single_eq_of_ne _ _ h, AutomorphicRepresentationsGL.ev_update_ne h, map_one, add_zero]
theorem ev_finId_self (w : RamanujanSelberg.Pl K) (y : (Fv K w)ˣ) : ev w (finId w y).val = y := by
  rw [finiteLocalIdele_eq_snd_localIdele]; exact AutomorphicRepresentationsGL.ev_update_self _ _ _
theorem ev_finId_ne {w u : RamanujanSelberg.Pl K} (h : u ≠ w) (y : (Fv K w)ˣ) : ev u (finId w y).val = 1 := by
  rw [finiteLocalIdele_eq_snd_localIdele]; show ev u (upd w 1 (y : Fv K w)) = 1
  rw [AutomorphicRepresentationsGL.ev_update_ne h, map_one]
theorem finId_one {L : Type*} [Field L] (φ : AutomorphicRepresentationsGL.FiniteAdeles₄ K →+* L) {w : RamanujanSelberg.Pl K} (h : φ (sg w 1) = 0) (y : (Fv K w)ˣ) :
    φ (finId w y).val = 1 := by
  have e : (finId w y).val * (1 - sg w 1) = 1 - sg w 1 := AutomorphicRepresentationsGL.ext_ev fun u => by
    by_cases h : u = w
    · subst h; simp [eval_finiteAdeleSingle_self]
    · simp [eval_finiteAdeleSingle_of_ne h, ev_finId_ne h]
  simpa [h] using congrArg φ e

theorem tendsto_finiteAdele_truncation (x : AutomorphicRepresentationsGL.FiniteAdeles₄ K) (a : Finset (RamanujanSelberg.Pl K) → AutomorphicRepresentationsGL.FiniteAdeles₄ K)
    (ha : ∀ T u, ev u (a T) = if u ∈ T then ev u x else 1) : Tendsto a atTop (𝓝 x) := by
  obtain ⟨T0, hT0⟩ := AutomorphicRepresentationsGL.exists_mem_integralOutside x
  have hev : ∀ᶠ T in atTop, x - a T ∈ (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) :=
    (eventually_ge_atTop T0).mono fun T hT u => by
      rw [map_sub, ha]; split_ifs with h
      · simp
      · rw [sub_eq_add_neg]
        exact SymplecticTransfer.norm_add_le_of_le_local (hT0 u fun h' => h (hT h')) (by simp)
  have t : Tendsto (fun T => x - a T) atTop (𝓝 0) :=
    AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.tendsto_nhds_of_unique_mapClusterPt hev fun y _ hy => AutomorphicRepresentationsGL.ext_ev fun v => by
      have h1 := hy.continuousAt_comp (AutomorphicRepresentationsGL.ev_cont v).continuousAt
      have h2 : Tendsto (ev v ∘ fun T => x - a T) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' ((eventually_ge_atTop {v}).mono fun T hT => by
          simp [ha, Finset.singleton_subset_iff.1 hT])
      rw [map_zero]
      exact eq_of_nhds_neBot (h1.clusterPt.mono h2)
  simpa using t.const_sub x

theorem mem_of_local (H : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) (hH : IsClosed (H : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ)) (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ)
    (h : ∀ v, finId v (evU v z) ∈ H) : z ∈ H := by
  let P : Finset (RamanujanSelberg.Pl K) → (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ := fun T => ∏ v ∈ T, finId v (evU v z)
  have hP : ∀ T u, ev u (P T).val = if u ∈ T then ev u z.val else 1 := fun T u => by
    simp only [P, Units.coe_prod, map_prod]
    split_ifs with hu
    · rw [Finset.prod_eq_single u (fun v _ hv => ev_finId_ne (Ne.symm hv) _) (fun h => absurd hu h), ev_finId_self]
      rfl
    · exact Finset.prod_eq_one fun v hv => ev_finId_ne (by rintro rfl; exact hu hv) _
  have hPi : ∀ T u, ev u ((P T)⁻¹).val = if u ∈ T then ev u (z⁻¹).val else 1 := fun T u => by
    rw [map_units_inv, map_units_inv, hP]; split_ifs <;> simp
  refine hH.mem_of_tendsto (f := P) (b := atTop) ?_ (.of_forall fun T => prod_mem fun v _ => h v)
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  exact (tendsto_finiteAdele_truncation _ _ hP).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp (tendsto_finiteAdele_truncation _ _ hPi))

theorem denseRange_algebraMap_finiteAdele : DenseRange (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) := fun x => by
  choose q h1 h2 using fun p : Finset (RamanujanSelberg.Pl K) × ℕ =>
    SymplecticTransfer.IteratedFiniteDifferences.strong_approx (fun v => ev v x) (AutomorphicRepresentationsGL.ev_int x) p.1 (ε := 1 / ((p.2 : ℝ) + 1)) Nat.one_div_pos_of_nat
  have t : Tendsto (fun p => x - algebraMap K _ (q p)) atTop (𝓝 0) :=
    AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.tendsto_nhds_of_unique_mapClusterPt (.of_forall fun p v => by
      rw [map_sub]
      by_cases h : v ∈ p.1
      · exact (h1 p v h).trans (div_le_one_of_le₀ (by simp) (by positivity))
      · exact h2 p v h) fun y _ hy => AutomorphicRepresentationsGL.ext_ev fun v => by
      have a := hy.continuousAt_comp (AutomorphicRepresentationsGL.ev_cont v).continuousAt
      have b : Tendsto (ev v ∘ fun p => x - algebraMap K _ (q p)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (f := fun p : Finset (RamanujanSelberg.Pl K) × ℕ => p.2) (by rw [← prod_atTop_atTop_eq]; exact tendsto_snd))
        filter_upwards [eventually_ge_atTop (({v}, 0) : Finset (RamanujanSelberg.Pl K) × ℕ)] with p hp
        rw [Function.comp, map_sub]
        exact h1 p v (hp.1 (Finset.mem_singleton_self v))
      rw [map_zero]
      exact eq_of_nhds_neBot (a.clusterPt.mono b)
  refine mem_closure_of_tendsto (f := fun p => algebraMap K _ (q p)) (b := atTop) ?_ (.of_forall fun p => ⟨_, rfl⟩)
  simpa using t.const_sub x

theorem ring_ext {X : Type*} [TopologicalSpace X] [T2Space X] {f g : AutomorphicRepresentationsGL.FiniteAdeles₄ K → X} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ a, f (algebraMap K _ a) = g (algebraMap K _ a)) : f = g :=
  denseRange_algebraMap_finiteAdele.equalizer hf hg (funext h)

theorem exists_prime_mem (v : RamanujanSelberg.Pl K) : ∃ l : ℕ, l.Prime ∧ (l : 𝓞 K) ∈ v.asIdeal := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  haveI := v.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  refine ⟨ringChar (𝓞 K ⧸ v.asIdeal), CharP.char_is_prime (𝓞 K ⧸ v.asIdeal) _, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
  rw [map_natCast]; exact ringChar.Nat.cast_ringChar

theorem norm_nat {p : ℕ} [Fact p.Prime] {l : ℕ} (hl : l.Prime) (h : l ≠ p) : ‖(l : ℂ_[p])‖ = 1 := by
  have e : (l : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (l : ℚ_[p]) := (map_natCast _ l).symm
  rw [e, norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes (Fact.out) hl).2 (Ne.symm h))
end ArtinGaloisProofs.LocalIdeleConjugation
