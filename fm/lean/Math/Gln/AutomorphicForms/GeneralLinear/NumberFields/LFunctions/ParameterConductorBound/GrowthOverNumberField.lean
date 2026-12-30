import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.ContinuationSizes
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverRationals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.LocalFactorComparison
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Characters

open NumberField Filter Complex RamanujanSelberg GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top GeneralLinearForms.Link.G GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.B.growthK
open GeneralLinearForms.Proofs₂.GammaFactorReduction (finiteOrder_fun_mul)
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
open GeneralLinearForms.Arcs (Bdd Growth)
open scoped Classical

theorem GeneralLinearForms.B.s_growthK : GeneralLinearForms.B.St_growthK := by
  intro size cond Z θ X A H n φ hn hφ
  obtain ⟨e, he⟩ := Cmp.rat_places
  have hq v := (he v).1
  refine ⟨(eventually_cofinite.1 (H.const n φ hφ)).toFinset, fun K _ _ P a hP ha M ϑ hϑ => ?_⟩
  have hc (p) (hp : p ∉ P) : ∀ k : ℕ+, ∀ u ∈ (X p).T k, φ u = φ (θ p ^ (k : ℕ)) := by simpa using mt (@hP p) hp
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl ℚ), ∀ v, v ∈ S ↔ e v ∈ P := ⟨P.map e.symm.toEmbedding, by simp⟩
  have nm (w : Pl K) (i) : ‖a i w‖ = if w.under (𝓞 ℚ) ∈ S then 0 else 1 := by simpa only [hS] using (ha _ w ((above hq w _).2 rfl)).1 i
  have bd : Bdd a := fun i w => by rw [nm]; split_ifs <;> simp
  obtain ⟨δ, rfl⟩ : ∃ δ, ϑ = 1 + 2 * δ := ⟨(ϑ - 1) / 2, by ring⟩
  have δ0 : 0 < δ := by linarith
  obtain ⟨c, c0, B⟩ := cond Z θ X A H n φ M δ hn hφ δ0
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop.const_mul_atTop δ0).eventually_ge_atTop 1] with k hk hδ
  have k1 := Nat.le_ceil ((1 + δ) * k)
  have k2 := Nat.ceil_lt_add_one (show 0 ≤ (1 + δ) * k by positivity)
  generalize ⌈(1 + δ) * k⌉₊ = k' at k1 k2
  have k3 : (k : ℝ) ≤ k' := by linarith
  choose c₁ p₁ up using fun m => size k (n * m) hk
  choose c₂ p₂ low using fun m => size k' m (hk.trans (by exact_mod_cast k3))
  let C (m : ℕ) := c₁ m * (c ^ k / c ^ (n * (1 + δ) * k) * (c ^ k' * c₂ m) ^ n) * ∏ v ∈ S, (1 + q v ^ (-(1 / 2 - k : ℝ))) ^ (n * m)
  obtain ⟨C', hC⟩ := ((Set.finite_Iic M).image C).bddAbove
  refine ⟨C', fun m ψ β m1 mM hψ β0 hβ h0 => mono ?_ (hC ⟨m, mM, rfl⟩)⟩
  have hχ : Automorphic.IsChar (n * m) (φ * ψ) := hφ.mul hψ
  have o := H.ok m ψ hψ
  have o' := H.ok _ _ hχ
  have vd {x y : Multiset ℂ} (hx : 0 ∉ x) (hy : ∀ z ∈ y, z ≠ 0 ∧ ‖z‖ ≤ 1) (h : ∀ j : ℕ+, ps j x = ps j y) : x = y :=
    vandermonde_moment_uniqueness.2 x y (fun z => (Multiset.mem_add.1 z).elim hx fun z => (hy 0 z).1 rfl) fun j hj => h ⟨j, hj⟩
  have eβ (v) : inductionToRat β v = (A ψ).β (e v) := vd (fun z => let ⟨w, f, f0, _, z⟩ := of_mem_ind z; β0 w (by rwa [zero_pow f0] at z)) (o.roots _).2 fun j => by
    rw [← (he v).2, LocalRootsTwistInduction.localSum_induced_eq, ← hβ, H.terms m ψ hψ]
  have bβ := down (β := β) fun v => eβ v ▸ o.roots _
  set γ : Sys K := fun w => ten ((Multiset.range n).map (a · w)) (β w)
  have zero (v z) (hz : z ∈ inductionToRat γ v) : z = 0 ↔ v ∈ S := by
    obtain ⟨w, f, f0, rfl, h⟩ := of_mem_ind hz
    simp only [γ, ten, Multiset.mem_bind, Multiset.mem_map] at h
    obtain ⟨_, ⟨i, -, rfl⟩, y, hy, h⟩ := h
    rw [← pow_eq_zero_iff f0, ← h, mul_eq_zero, or_iff_left (fun h : y = 0 => β0 w (h ▸ hy)), ← norm_eq_zero, nm]; simp
  have fac (v) (hv : v ∉ S) : inductionToRat γ v = (A (φ * ψ)).β (e v) := by
    refine vd (fun z => hv ((zero v 0 z).1 rfl)) (o'.roots _).2 fun j => ?_
    rw [hS] at hv
    rw [← (he v).2, LocalRootsTwistInduction.localSum_induced_eq, ← H.terms _ _ hχ, (X (e v)).smul (φ := φ * ψ) fun u hu => congrArg (· * ψ u) (hc _ hv j u hu), hβ, sm, sm, mul_finsum_mem]
    refine finsum_mem_congr rfl fun w hw => ?_
    split_ifs with d
    · have := (ha _ w hw).2 hv ⟨j / primeDegreeK w, Nat.div_pos (Nat.le_of_dvd j.pos d) (Nat.pos_of_dvd_of_pos d j.pos)⟩
      rw [PNat.mk_coe, Nat.mul_div_cancel' d] at this
      rw [← this, mul_left_comm]
      exact congrArg _ ((FunctorialLifts₂.powerSum_tensor₅ ..).trans (by rw [FunctorialLifts₂.ps, Multiset.map_map]; rfl))
    · simp
  have T0 : (A (φ * ψ)).T = 0 := by simpa [h0] using (h0.symm.trans (H.poles _ _ hχ)).symm
  have le (v) : ∀ z ∈ (A (φ * ψ)).β (e v), ‖z‖ ≤ 1 := fun z hz => ((o'.roots _).2 z hz).2
  refine ⟨fun s => (A (φ * ψ)).L s * ∏ v ∈ S, eulerFactorPolynomial ((A (φ * ψ)).β (e v)) (qs v s), (A ψ).L, finiteOrder_fun_mul _ _ (finiteOrder_lFunction o' T0) (finiteOrder_multiset_prod S.val fun v => finiteOrder_eulerFactor v _),
    ⟨(std o).1, (std o).2, 1, fun s hs => ?_⟩, ⟨1, fun s hs => ?_⟩, fun s hs => ?_⟩
  · refine (places hq o hs).unique ?_
    simpa [ten, eβ] using tw (a := fun _ => 1) (n := 1) (fun _ _ => by simp) bβ hs
  · refine HasProd.unique ?_ (tw bd bβ hs)
    convert (places hq o' hs).mul (hasProd_prod_of_ne_finset_one (s := S) (f := fun v => if v ∈ S then eulerFactorPolynomial ((A (φ * ψ)).β (e v)) (qs v s) else 1)
      fun v hv => by simp [hv]) using 2 with v
    · split_ifs with hv
      · rw [inv_mul_cancel₀ (Proofs₂.SelbergMembership_one.eul_ne v ((numberFieldPlaces_residueCard_holds ℚ).1 v) _ (le v) s (by linarith)), inv_eq_one]
        exact Multiset.prod_eq_one (Multiset.forall_mem_map_iff.2 fun z hz => by simp [(zero v z hz).2 hv])
      · rw [fac v hv, mul_one]
    · exact Finset.prod_congr rfl fun v hv => by simp [hv]
  · obtain ⟨y0, u, -⟩ := up m _ s.im o'
    obtain ⟨x0, -, t, ht, l⟩ := low m _ s.im o
    obtain ⟨b1, b2⟩ := B m ψ s.im m1 mM hψ
    rw [show (1 / 2 - k + s.im * I : ℂ) = s from Complex.ext (by simp [hs]) (by simp)] at u
    refine ⟨1 / 2 - k' + t * I, ⟨by simp; linarith, by simp; linarith, by simpa using ht⟩, ?_⟩
    have b := u.trans (mul_le_mul_of_nonneg_left (bound c0 x0 y0 b1 b2 k1 l) (p₁ m).le)
    rw [norm_mul, norm_prod, mul_right_comm, mul_assoc (c₁ m)]
    refine mul_le_mul b (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_) (by positivity) ((norm_nonneg _).trans b)
    simpa only [qs, norm_cpow_eq_rpow_re_of_pos (q_pos v), neg_re, hs] using eul_le (o'.roots _).1 (le v) (qs v s)
