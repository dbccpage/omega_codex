import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalDefs
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalFrobenius
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Stabilisers.CyclotomicCharacter

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
open NumberField Filter Matrix
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (ProfiniteInt₂ ex PwA chA)

namespace NoNodes

section groups
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem exists_forall_pow_mem [CompactSpace G] {U : Subgroup G} (hU : IsOpen (U : Set G)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x, x ^ n ∈ U :=
  have := U.quotient_finite_of_isOpen hU
  have := U.finiteIndex_of_finite_quotient
  ⟨U.normalCore.index, Subgroup.FiniteIndex.index_ne_zero,
    fun x => U.normalCore_le (U.normalCore.pow_index_mem x)⟩

theorem exists_le_of_index_dvd_two {S : Finset G}
    (hS : (Subgroup.closure (S : Set G)).topologicalClosure = ⊤) :
    ∃ O : OpenSubgroup G, ∀ U : Subgroup G, IsOpen (U : Set G) → U.index ∣ 2 → ∀ x ∈ O, x ∈ U := by
  let T := {U : OpenSubgroup G // U.toSubgroup.index ∣ 2}
  have hmul (U : T) (a b : G) : a * b ∈ U.1 ↔ (a ∈ U.1 ↔ b ∈ U.1) := by
    rcases (Nat.dvd_prime Nat.prime_two).1 U.2 with h | h
    · simp only [← OpenSubgroup.mem_toSubgroup, Subgroup.index_eq_one.1 h, Subgroup.mem_top]
    · exact Subgroup.mul_mem_iff_of_index_two h
  have : Finite T := Finite.of_injective (fun (U : T) (x : S) => x.1 ∈ U.1) fun U U' h => by
    let A : Subgroup G :=
      { carrier := {x | x ∈ U.1 ↔ x ∈ U'.1}
        one_mem' := iff_of_true (one_mem _) (one_mem _)
        mul_mem' := fun ha hb => (hmul U _ _).trans ((iff_congr ha hb).trans (hmul U' _ _).symm)
        inv_mem' := fun ha => inv_mem_iff.trans (Iff.trans ha inv_mem_iff.symm) }
    have hA : IsOpen (A : Set G) :=
      Subgroup.isOpen_mono (H₁ := (U.1 ⊓ U'.1).toSubgroup) (fun _ hx => iff_of_true hx.1 hx.2)
        (U.1 ⊓ U'.1).isOpen
    have htop : ⊤ ≤ A := hS ▸ Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le _).2 fun x hx => (congrFun h ⟨x, hx⟩).to_iff) (A.isClosed_of_isOpen hA)
    exact Subtype.ext (OpenSubgroup.ext fun x => htop (Subgroup.mem_top x))
  refine ⟨⟨⨅ U : T, U.1.toSubgroup, ?_⟩, fun U hU h x hx => Subgroup.mem_iInf.1 hx ⟨⟨U, hU⟩, h⟩⟩
  change IsOpen ((⨅ U : T, U.1.toSubgroup : Subgroup G) : Set G)
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun U => U.1.isOpen

theorem conj_pow_cyclotomic [T2Space G] {ℓ : ℕ} [Fact ℓ.Prime] {σ : GaloisGroup ℚ_[ℓ]} {e y : G}
    (h : PwA y (chA ℓ σ) (e * y * e⁻¹)) (n : ℕ) :
    PwA y (chA ℓ (σ ^ n)) (e ^ n * y * (e ^ n)⁻¹) := by
  induction n with
  | zero => simpa [AbsoluteGrothendieck.NodalCurveGraphOfGroups.profiniteCyclotomicChar_one] using AbsoluteGrothendieck.NodalCurveGraphOfGroups.profinitePow_one_self_of_profinitePow h
  | succ n ih =>
    simpa only [pow_succ, AbsoluteGrothendieck.NodalCurveGraphOfGroups.profiniteCyclotomicChar_mul, _root_.mul_inv_rev, mul_assoc] using
      AbsoluteGrothendieck.NodalCurveGraphOfGroups.profinitePow_trans ih (AbsoluteGrothendieck.NodalCurveGraphOfGroups.profinitePow_conj (e ^ n) h)

end groups

variable {K : Type} [Field K] {X : Extension K} {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

theorem map_cyclotomic {M : Type} [NormedAddCommGroup M] [NormedSpace ℚ_[p] M] (f : ProfiniteInt₂ →+ M)
    (hf : Continuous f) {σ : GaloisGroup ℚ_[ℓ]} {q : ℕ}
    (hσ : ∀ (k : ℕ) (ζ : PadicAlgCl ℓ), ζ ^ p ^ k = 1 → σ ζ = ζ ^ q) :
    f (chA ℓ σ) = (q : ℚ_[p]) • f 1 := by
  have hle (k : ℕ) : ‖f (chA ℓ σ) - (q : ℚ_[p]) • f 1‖ ≤ ‖(p : ℚ_[p])‖ ^ k * ‖f 1‖ := by
    let n : ℕ+ := ⟨p ^ k, NeZero.pos _⟩
    obtain ⟨ζ, hζ⟩ := AbsoluteGrothendieck.NodalCurveGraphOfGroups.exists_isPrimitiveRoot_padicAlgClosure ℓ n
    refine AbsoluteGrothendieck.NodalCurveGraphOfGroups.denseRange_natCast_profiniteInt.induction_on (p := fun u => ex u n ≡ q [MOD n] →
      ‖f u - (q : ℚ_[p]) • f 1‖ ≤ ‖(p : ℚ_[p])‖ ^ k * ‖f 1‖) (chA ℓ σ)
      (isClosed_imp (AbsoluteGrothendieck.NodalCurveGraphOfGroups.isLocallyConstant_profiniteInt_residue n {a | a ≡ q [MOD n]})
        (isClosed_le (by fun_prop) continuous_const)) (fun a ha => ?_)
      (AbsoluteGrothendieck.NodalCurveGraphOfGroups.modEq_of_isPrimitiveRoot_pow_eq hζ ((AbsoluteGrothendieck.NodalCurveGraphOfGroups.profiniteCyclotomicChar_spec σ n ζ hζ.pow_eq_one).symm.trans (hσ k ζ hζ.pow_eq_one)))
    obtain ⟨c, hc⟩ := (ha.symm.trans (AbsoluteGrothendieck.NodalCurveGraphOfGroups.profiniteInt_residue_natCast_modEq a n)).dvd
    have hc' : (a - q : ℚ_[p]) = (p : ℚ_[p]) ^ k * c := by
      simpa [n] using congrArg (Int.cast : ℤ → ℚ_[p]) hc
    rw [← nsmul_one a, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[p], ← sub_smul, norm_smul, hc',
      norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one c)) (norm_nonneg _)
  rw [← sub_eq_zero, ← norm_le_zero_iff, ← zero_mul ‖f 1‖]
  exact ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    Padic.norm_p_lt_one).mul_const _) hle

theorem mulVec_cls_pow {Y : X.Level} (V : Y.Layer p) {n q : ℕ} (hn : ∀ x : X.E, x ^ n ∈ Y.R)
    {y : X.E} (hy : y ∈ X.Δ) (r : Y.R) {σ : GaloisGroup ℚ_[ℓ]}
    (hr : PwA y (chA ℓ σ) (r * y * (r : X.E)⁻¹))
    (hσ : ∀ (k : ℕ) (ζ : PadicAlgCl ℓ), ζ ^ p ^ k = 1 → σ ζ = ζ ^ q) :
    (V.ρ (Y.proj r)).val *ᵥ V.cls (y ^ n) = (q : ℚ_[p]) • V.cls (y ^ n) := by
  obtain ⟨e, he, rfl, hconj⟩ := hr
  have hmem (u) : e u ^ n ∈ Y.geom := ⟨hn _, X.Δ.pow_mem (Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.2 hy) X.isClosed_Δ (AbsoluteGrothendieck.NodalCurveGraphOfGroups.profiniteIntHom_mem_procyclic e he u)) n⟩
  rw [← V.cls_conj, ← conj_pow, ← hconj]
  refine map_cyclotomic (.mk' (fun u => V.cls (e (.ofAdd u) ^ n)) fun a b => ?_)
    (V.continuousOn_cls.comp_continuous ((he.comp continuous_ofAdd).pow n) fun _ => hmem _) hσ
  rw [← V.cls_mul (hmem _) (hmem _), ← ((Commute.all _ _).map e).mul_pow, ← map_mul, ofAdd_add]

theorem cls_ne_zero (hX : X.cuspGroups = ∅) {Y : X.Level} (V : Y.Layer p) {f : Y.proj.ker → ℚ_[p]}
    (hc : Continuous f) (hf : ∀ x y, f (x * y) = f x + f y) (x : Y.proj.ker) (hx : f x ≠ 0) :
    V.cls x.1.1 ≠ 0 := fun h => by
  rw [Extension.Level.Layer.cls, dif_pos ⟨x.1.2, (Y.mem_ker_proj _).1 x.2⟩] at h
  have hzero : LinearMap.proj x ∘ₗ (Y.H1 p).subtype = 0 := V.basis.ext (congrFun h)
  exact hx (LinearMap.congr_fun hzero ⟨f, hc, hf, by simp [Extension.cuspidal, hX]⟩)

def toLocal (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl ℓ) :
    X.Δ →* (localProj X ι).ker where
  toFun x := ⟨⟨(x, 1), fun y => by simp [MonoidHom.mem_ker.1 x.2]⟩, rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_toLocal (ι : AlgebraicClosure K →+* PadicAlgCl ℓ) : Continuous (toLocal X ι) :=
  ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _

theorem toLocal_surjective (ι : AlgebraicClosure K →+* PadicAlgCl ℓ) :
    Function.Surjective (toLocal X ι) := by
  rintro ⟨⟨⟨x, s⟩, hx⟩, hs⟩
  obtain rfl : s = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 hs)
  exact ⟨⟨x, AlgEquiv.ext fun y => ι.injective (hx y)⟩, rfl⟩

section nodal
variable {ι : AlgebraicClosure K →+* PadicAlgCl ℓ} [CompactSpace (localProj X ι).ker] {g k : ℕ}
  {G : AbsoluteGrothendieck.MarkedGraphOfGroups.CuspidalGraphOfGroups (localProj X ι).ker k 0}

theorem exists_cls_edge_ne_zero (cycle : VanishingCycle) (hX : X.cuspGroups = ∅)
    (hG : AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.LeglessNodalConclusion ℓ (localProj X ι) g G) {Y : X.Level} (V : Y.Layer p)
    (hY : ∀ U : Subgroup X.Δ, IsOpen (U : Set X.Δ) → U.index ∣ 2 → ∀ x : X.Δ, x.1 ∈ Y.R → x ∈ U)
    {n : ℕ} (hn : n ≠ 0) (hpow : ∀ x : X.E, x ^ n ∈ Y.R) :
    ∃ (b : _) (y : X.Δ), toLocal X ι y = G.y b ∧ V.cls (y.1 ^ n) ≠ 0 := by
  obtain ⟨hk, hstructure, -, -, hpresentation, -⟩ := hG
  obtain ⟨b, U, hb, φ, hU, hindex, hc, hφ, hne⟩ := cycle _ k G p hk hstructure hpresentation
  obtain ⟨y, hy⟩ := toLocal_surjective ι (G.y b)
  let i (x : Y.proj.ker) : U := ⟨toLocal X ι ⟨x.1.1, (Y.mem_ker_proj _).1 x.2⟩,
    hY (U.comap (toLocal X ι)) (hU.preimage (continuous_toLocal ι))
      (by rwa [U.index_comap_of_surjective (toLocal_surjective ι)]) _ x.1.2⟩
  have hi : Continuous i := ((continuous_toLocal ι).comp (by fun_prop)).subtype_mk _
  let x : Y.proj.ker := ⟨⟨y.1 ^ n, hpow _⟩, (Y.mem_ker_proj _).2 (y ^ n).2⟩
  have hx : i x = ⟨_, hb⟩ ^ n := Subtype.ext ((map_pow (toLocal X ι) y n).trans (by rw [hy]; rfl))
  have hφn : φ (⟨_, hb⟩ ^ n) = n • φ ⟨_, hb⟩ :=
    map_nsmul (AddMonoidHom.mk' (fun u : Additive U => φ u.toMul) fun _ _ => hφ _ _) n
      (.ofMul ⟨_, hb⟩)
  refine ⟨b, y, hy, cls_ne_zero hX V (hc.comp hi) (fun x y => hφ (i x) (i y)) x ?_⟩
  rw [Function.comp_apply, hx, hφn]
  exact smul_ne_zero hn hne

theorem exists_lift_cyclotomic [CompactSpace (localGroup X ι)]
    (hopen : IsOpen (decomposition ι : Set (GaloisGroup ℚ_[ℓ])))
    (hsurj : Function.Surjective (localProj X ι)) (hG : AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.LeglessNodalConclusion ℓ (localProj X ι) g G)
    {b : AbsoluteGrothendieck.MarkedGraphOfGroups.GraphFlag k 0} {y : X.Δ} (hy : toLocal X ι y = G.y b) (R : OpenSubgroup X.E)
    (φ : GaloisGroup ℚ_[ℓ]) : ∃ (m : ℕ) (r : R), m ≠ 0 ∧ (∀ x, ι (X.proj r x) = (φ ^ m) (ι x)) ∧
      PwA y.1 (chA ℓ (φ ^ m)) (r * y * (r : X.E)⁻¹) := by
  obtain ⟨-, hstructure, -, -, -, -, -, hfix, -, hvertex, hcurve⟩ := hG
  obtain ⟨m₁, hm₁, h₁⟩ := exists_forall_pow_mem hopen
  obtain ⟨m₂, hm₂, h₂⟩ := exists_forall_pow_mem hfix
  obtain ⟨m₃, hm₃, h₃⟩ := exists_forall_pow_mem R.isOpen
  obtain ⟨z, hz⟩ := hsurj ⟨_, h₁ φ⟩
  obtain ⟨s, hs⟩ := AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.graphFixing_conj_flag_eq_pow_cyclotomic hstructure b (hcurve _) (hvertex _).1 (h₂ z)
  let e := s.1⁻¹ * z ^ m₂
  have he : localProj X ι e = localProj X ι (z ^ m₂) := by simp [e, MonoidHom.mem_ker.1 s.2]
  have hφ : (e ^ m₃).1.2 = φ ^ (m₁ * m₂ * m₃) := by
    change (localProj X ι (e ^ m₃)).1 = _
    rw [map_pow, he, map_pow, hz, pow_mul, pow_mul]
    rfl
  have hconj : PwA y.1 (chA ℓ (localProj X ι e).1) (e.1.1 * y * e.1.1⁻¹) := by
    rw [← hy] at hs
    rw [he, show e.1.1 * y * e.1.1⁻¹ = s.1.1.1⁻¹ * (z.1.1 ^ m₂ * y * (z.1.1 ^ m₂)⁻¹) * s.1.1.1 by
      simp [e, mul_assoc]]
    exact AbsoluteGrothendieck.NodalCurveGraphOfGroups.profinitePow_map
      (((MonoidHom.fst _ _).comp (localGroup X ι).subtype).comp (localProj X ι).ker.subtype)
      (continuous_subtype_val.comp continuous_subtype_val).fst hs
  refine ⟨m₁ * m₂ * m₃, ⟨_, h₃ e.1.1⟩, by positivity, ?_⟩
  rw [← hφ]
  exact ⟨(e ^ m₃).2, conj_pow_cyclotomic hconj m₃⟩

end nodal

open Cardinal in
private theorem nonempty_ringEquiv (p : ℕ) [Fact p.Prime] : Nonempty (PadicAlgCl p ≃+* ℂ) := by
  have hle : Cardinal.mk ℚ_[p] ≤ 𝔠 :=
    calc Cardinal.mk ℚ_[p] ≤ Cardinal.mk (CauSeq ℚ (padicNorm p)) := mk_quotient_le
      _ ≤ Cardinal.mk (ℕ → ℚ) := mk_subtype_le _
      _ = 𝔠 := by simp
  have h : Cardinal.mk (PadicAlgCl p) = 𝔠 := le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le hle aleph0_le_continuum))
    (continuum_le_cardinal_of_module ℚ_[p] _)
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (h ▸ aleph0_lt_continuum)
    (Cardinal.eq.1 (h.trans mk_complex.symm))

theorem eq_zero_of_pureAt [NumberField K] {N m : ℕ} {ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[p]}
    {v : Place K} (h : PureAt ρ v) {σ : GaloisGroup K} (hσ : IsFrobenius v σ) (hm : m ≠ 0)
    {c : Fin N → ℚ_[p]} (hc : (ρ (σ ^ m)).val *ᵥ c = ((v.asIdeal.absNorm ^ m : ℕ) : ℚ_[p]) • c) :
    c = 0 := by
  by_contra hne
  have hroot := (Module.End.hasEigenvalue_of_hasEigenvector (f := toLin' (ρ (σ ^ m)).val)
    ⟨Module.End.mem_eigenspace_iff.2 hc, hne⟩).mem_spectrum
  rw [spectrum_toLin', mem_spectrum_iff_isRoot_charpoly] at hroot
  replace hroot := hroot.map (f := algebraMap ℚ_[p] (PadicAlgCl p))
  rw [← charpoly_map, ← mem_spectrum_iff_isRoot_charpoly, map_natCast, map_pow,
    Units.val_pow_eq_pow_val, Matrix.map_pow, spectrum.map_pow_of_pos _ (Nat.pos_of_ne_zero hm)]
    at hroot
  obtain ⟨α, hα, hpow⟩ := hroot
  obtain ⟨ι⟩ := nonempty_ringEquiv p
  have hnorm : ‖ι α‖ = _ := (h.2 σ hσ α ((Polynomial.mem_roots (charpoly_monic _).ne_zero).2
    (mem_spectrum_iff_isRoot_charpoly.1 hα))).2 ι
  have hq : (1 : ℝ) < v.asIdeal.absNorm := mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hsqrt : √(v.asIdeal.absNorm : ℝ) ^ m = (v.asIdeal.absNorm : ℝ) ^ m := by
    simpa [hnorm] using congrArg (‖ι ·‖) hpow
  exact (pow_lt_pow_left₀ ((Real.sqrt_lt' (by linarith)).2 (by nlinarith)) (Real.sqrt_nonneg _)
    hm).ne hsqrt

theorem natCast_mem_of_induces [NumberField K] {ι : AlgebraicClosure K →+* PadicAlgCl ℓ}
    {v : Place K} (h : Induces ι v) : (ℓ : 𝓞 K) ∈ v.asIdeal := by
  obtain ⟨r, -, -, hr, hprime, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have hnorm : ‖(r : PadicAlgCl ℓ)‖ < 1 := by simpa using h _ hr
  rw [← map_natCast (algebraMap ℚ_[ℓ] _), norm_algebraMap', Padic.norm_natCast_lt_one_iff] at hnorm
  exact Ideal.mem_of_dvd _
    (Nat.cast_dvd_cast ((Nat.prime_dvd_prime_iff_eq Fact.out hprime).1 hnorm).symm.dvd) hr

end NoNodes

open NoNodes in
theorem finitelyManyNodal (basics : LocalBasics) (cycle : VanishingCycle) : FinitelyManyNodal := by
  intro K _ _ X p _ g hg htype hpure
  have hX : X.IsClosedSurface := ⟨g, hg, htype⟩
  obtain ⟨S, hS⟩ := hX.isHyperbolic.exists_finset_generating
  obtain ⟨O, hO⟩ := exists_le_of_index_dvd_two hS
  obtain ⟨Y, hY⟩ := X.exists_level_geom O
  obtain ⟨V⟩ := hX.isHyperbolic.nonempty_layer Y p
  obtain ⟨n, hn, hpow⟩ := exists_forall_pow_mem Y.R.isOpen
  obtain ⟨N, hN, hgood⟩ := eventually_iff_exists_nat.1 (hpure Y V)
  refine eventually_iff_exists_nat.2 ⟨N * p, mul_ne_zero hN (NeZero.ne p), ?_⟩
  rintro v hv ℓ hprime ι - hι ⟨k, G, hG⟩
  have hℓ : ¬ ℓ ∣ N * p := fun h =>
    hv (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast h) (natCast_mem_of_induces hι))
  have := basics.compact K X ℓ ι
  have := (toLocal_surjective (X := X) ι).compactSpace (continuous_toLocal ι)
  obtain ⟨-, -, hopen, -, hsurj, -⟩ := basics.surface K X ℓ ι g hg htype
  obtain ⟨b, y, hy, hne⟩ := exists_cls_edge_ne_zero cycle hX.cuspGroups hG V
    (fun U hU h x hx => hO U hU h x ((hY x).1 hx)) hn hpow
  obtain ⟨w, σ, φ, hw, hσ, hroots, hinertia⟩ := exists_local_frobenius (ι.comp Y.τ.toRingHom)
  obtain ⟨m, r, hm, hr, hconj⟩ := exists_lift_cyclotomic hopen hsurj hG hy Y.R φ
  have hV : PureAt V.ρ w := hgood w fun h => hℓ ((dvd_of_natCast_mem hprime.out hw h).mul_right p)
  have hρ := hV.1 _ (hinertia m (Y.proj r) fun x => (congrArg ι (Y.proj_apply r x)).trans (hr _))
  rw [map_mul, map_inv, mul_inv_eq_one] at hρ
  refine hne (eq_zero_of_pureAt hV hσ hm ?_)
  rw [← hρ]
  exact mulVec_cls_pow V hpow y.2 r hconj fun i ζ =>
    hroots m _ ζ fun h => hℓ ((hprime.out.dvd_of_dvd_pow h).mul_left N)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
