import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.TwistedMeans
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.AlmostOrthonormalBases
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.ExponentialComparison
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist PadicHodge.G P.DeRhamPeriods₂
open PadicHodge hiding io
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] {H V : Subgroup (Γ p)} {n : ℕ} {θ : Γ p → (Qp p)ˣ}
open Polynomial (nthRootsFinset mem_nthRootsFinset)

theorem pos_of_coprime (h : p.Coprime n) : 0 < n := Nat.pos_of_ne_zero fun e => hp.out.ne_one (by simpa [e] using h)

theorem deg_of_fix {g : Γ p} (h : ∀ (ω : Qp p) n, p.Coprime n → ω ^ n = 1 → g ω = ω) : Deg g 0 0 := fun x hx => by
  suffices ∃ ω, g ω = ω ∧ ‖x - ω‖ < 1 by
    obtain ⟨ω, e, l⟩ := this
    have := (norm_add_le_max (g (x - ω)) (-(x - ω))).trans_lt (by rwa [norm_gal, norm_neg, max_self])
    simpa [e] using this
  obtain l | e := hx.lt_or_eq
  · exact ⟨0, by simpa⟩
  obtain ⟨n, n0, l⟩ := P.exists_pow_near e one_pos
  obtain ⟨k, n, c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0.ne' p hp.out.ne_one
  have c := hp.out.coprime_iff_not_dvd.2 c
  have n0 := pos_of_coprime c
  have := NeZero.of_pos n0
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) n
  rw [pow_mul'] at l
  have l := P.Log.near_of_pow l
  rw [← one_pow n (M := Qp p), hζ.pow_sub_pow_eq_prod_sub_mul _ _ n0, norm_prod] at l
  contrapose! l
  exact Finset.one_le_prod₀ fun ω m => by simpa using l ω (h ω n c ((mem_nthRootsFinset n0 1).1 m))

theorem exists_root_fix (hH : IsOpen (H : Set (Γ p))) (hV : IsOpen (V : Set (Γ p))) (h : ∀ g ∈ H, Deg g 0 0 → g ∈ V) :
    ∃ (ω : Qp p) (n : ℕ), p.Coprime n ∧ ω ^ n = 1 ∧ ∀ g ∈ H, g ω = ω → g ∈ V := by
  obtain ⟨s, hs⟩ := ((H.isClosed_of_isOpen hH).isCompact.diff hV).elim_finite_subfamily_closed
    (fun i : {i : Qp p × ℕ // p.Coprime i.2 ∧ i.1 ^ i.2 = 1} => stab i.1.1) (fun i => Subgroup.isClosed_of_isOpen _ (stab_open _))
    (Set.disjoint_iff_inter_eq_empty.2 <| Set.eq_empty_of_forall_notMem fun g m => m.1.2 (h g m.1.1 (deg_of_fix fun ω n c e => Set.mem_iInter.1 m.2 ⟨(ω, n), c, e⟩)))
  have c : p.Coprime (∏ i ∈ s, i.1.2) := .prod_right fun i _ => i.2.1
  have := NeZero.of_pos (pos_of_coprime c)
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) (∏ i ∈ s, i.1.2)
  refine ⟨ω, _, c, hω.pow_eq_one, fun g hg e => by_contra fun n => hs.inter_eq.le ⟨⟨hg, n⟩, Set.mem_iInter₂.2 fun i hi => ?_⟩⟩
  obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one (root_dvd i.2.2 (Finset.dvd_prod_of_mem _ hi))
  show g _ = _; rw [← hk, map_pow, e]

theorem exists_fourier (c : p.Coprime n) {F : Qp p → Qp p} (le : ∀ x, ‖F x‖ ≤ 1) :
    ∃ a : Fin n → Qp p, (∀ i, ‖a i‖ ≤ 1) ∧ ∀ x, x ^ n = 1 → F x = ∑ i, a i * x ^ i.1 := by
  have n0 := pos_of_coprime c
  have n1 : ‖(n : Qp p)‖ = 1 := by rwa [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  refine ⟨fun i => ∑ y ∈ nthRootsFinset n 1, F y / n * y⁻¹ ^ i.1, fun i => norm_sum_le_of_forall_le_of_nonneg zero_le_one fun y m => ?_, fun x e => ?_⟩
  · simp [n1, norm_root n0.ne' ((mem_nthRootsFinset n0 1).1 m), le]
  simp only [Finset.sum_mul, mul_assoc, ← mul_pow]
  have x0 := ne_zero_pow n0.ne' (e.trans_ne one_ne_zero)
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem x ((mem_nthRootsFinset n0 1).2 e) fun y m ne => ?_]
  · simp [x0, mul_div_cancel₀, n0.ne']
  · rw [← Finset.mul_sum, ← Finset.sum_range, geom_sum_eq (mt eq_of_inv_mul_eq_one ne)]; simp [mul_pow, e, (mem_nthRootsFinset n0 1).1 m]

theorem exists_unr_sum (hH : IsOpen (H : Set (Γ p))) (ch : P.IsChar H θ) (one : ∀ᶠ g in 𝓝 1, θ g = 1) (un : ∀ g ∈ H, Deg g 0 0 → θ g = 1) (s : Γ p) :
    ∃ (n : ℕ) (a : Fin n → Qp p) (w : Fin n → Ainf p), (∀ i, ‖a i‖ ≤ 1) ∧ ∀ g ∈ H, fD p (θ g) = ∑ i, fD p (a i) * σDp (cj s g) (aD p (w i)) := by
  let χ : H →* (Qp p)ˣ := .mk' (θ ·) fun a b => ch.1 a a.2 b b.2
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  have n1 (g : H) : ‖(θ g).1‖ = 1 := P.Log.norm_char (⟨χ, Units.isEmbedding_val₀.continuous_iff.2 ch.2.restrict⟩ : H →ₜ* (Qp p)ˣ) g
  obtain ⟨ω, n, c, e, h⟩ := exists_root_fix (V := χ.ker.map H.subtype) hH (Subgroup.isOpen_of_mem_nhds _ (g := 1) (by
    filter_upwards [one, hH.mem_nhds H.one_mem] with g e m using ⟨⟨g, m⟩, e, rfl⟩)) fun g m d => ⟨⟨g, m⟩, un g m d, rfl⟩
  have fac : Function.FactorsThrough (fun g : H => (θ g).1) fun g => s (g.1 ω) := fun a b e => congrArg Units.val <| χ.eq_iff.2 <|
    (Subgroup.mem_map_iff_mem H.subtype_injective).1 (h _ (b⁻¹ * a).2 (b.1.symm_apply_eq.2 (s.injective e)))
  obtain ⟨a, le, ha⟩ := exists_fourier c (F := Function.extend (fun g : H => s (g.1 ω)) (fun g => (θ g).1) 0) fun x => by
    rw [Function.extend]; split_ifs; exacts [(n1 _).le, by simp]
  obtain ⟨y, -, hy⟩ := Rec.ReciprocityPeriods.fD_digit_eq_teichmuller (a := s ω) (Nat.totient_pos.2 (pos_of_coprime c)) (by
    rw [← map_pow, pow_eq_pow_of_modEq (Nat.ModEq.pow_totient c) e, pow_one])
  refine ⟨n, a, fun i => tm y ^ i.1, le, fun g m => ?_⟩
  rw [show (θ g).1 = _ from (fac.extend_apply 0 ⟨g, m⟩).symm.trans (ha _ (by simp only [← map_pow, e, map_one]))]
  simp [← hy, galois_algClosureToBdRPlus, cj]

theorem IsCyc.one (h : IsCyc H n θ) (hH : IsOpen (H : Set (Γ p))) : ∀ᶠ g in 𝓝 1, θ g = 1 := by
  obtain ⟨k, hk⟩ := h.finite
  have o := hH.mem_nhds H.one_mem
  filter_upwards [o, h.char.2.continuousAt o (((nthRootsFinset (p ^ k) (1 : Qp p)).finite_toSet.diff (t := {1})).isClosed.compl_mem_nhds
    (by simp [char_one h.char]))] with g m n
  exact Units.ext (by_contra fun e => n ⟨(mem_nthRootsFinset (NeZero.pos _) 1).2 (by rw [← Units.val_pow_eq_pow_val, hk g m]; rfl), e⟩)

structure IsPure (n : ℕ) (θ : Γ p →* Qp p) : Prop where
  ker : ∀ g ∈ CyclotomicLevelSubgroup₂ p n, θ g = 1
  fix : ∀ᶠ γ : Γ p in 𝓝 1, θ γ = 1 ∧ ∀ g, γ (θ g) = θ g

theorem IsCyc.split (h : IsCyc H n θ) (hH : IsOpen (H : Set (Γ p))) (n0 : n ≠ 0) (s : Γ p) : ∃ θ₀, IsPure n θ₀ ∧ ∃ (m : ℕ) (a : Fin m → Qp p)
    (w : Fin m → Ainf p), (∀ i, ‖a i‖ ≤ 1) ∧ ∀ g ∈ H, fD p (θ g / θ₀ (cj s g)) = ∑ i, fD p (a i) * σDp (cj s g) (aD p (w i)) := by
  obtain ⟨c, hc, e⟩ := h.cyc
  obtain ⟨χ, ker, e⟩ : ∃ χ : Γ p →* (Qp p)ˣ, (∀ g ∈ CyclotomicLevelSubgroup₂ p n, χ g = 1) ∧ ∀ g ∈ H, Deg g 0 0 → θ g = χ g :=
    ⟨c.comp ((cyclotomicCharacter (Qp p) p).comp (MulSemiringAction.toRingAut (Γ p) (Qp p))), fun g m =>
      have d := Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 (PhiModuleTheory.T.CyclotomicGenerator.mem_cyclotomicLevelSubgroup.1 m))
      (hc _ ((dvd_pow_self _ n0).trans d)).2 d, e⟩
  have one := eventually_of_mem ((PhiModuleTheory.T.CyclotomicGenerator.isOpen_cyclotomicLevelSubgroup₂ n).mem_nhds (CyclotomicLevelSubgroup₂ p n).one_mem) ker
  have ch (H) : P.IsChar H χ := ⟨by simp, (continuous_of_continuousAt_one ((Units.coeHom _).comp χ)
    (tendsto_nhds_of_eventually_eq (one.mono fun g e => by simp [e]))).continuousOn⟩
  refine ⟨(Units.coeHom _).comp χ, ⟨by simpa using ker, by simpa using one.and (continuousOnInFiniteExtension_char (H := ⊤) isOpen_univ (ch _)).fix⟩, ?_⟩
  have k (g) : χ (cj s g) = χ g := by simp [cj]
  simpa [k] using exists_unr_sum hH (char_div h.char (ch H)) (by filter_upwards [one, h.one hH] with g a b; simp [a, b])
    (fun g m d => by simp [e g m d]) s

end ArtinSoluble.C.Deep
