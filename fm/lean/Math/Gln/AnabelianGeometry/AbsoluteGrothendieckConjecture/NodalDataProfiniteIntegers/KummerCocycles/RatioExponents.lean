import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.ProfiniteIntegers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.RatioResidues

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (Qb p) K] {O : ValuationSubring K} {ε : ℕ+ → Qb p}

theorem rootsOfUnity_pow_exponent_add (hε : IsCompatiblePrimitiveRootSystem₃ ε) (m : ℕ+) (a b : ProfiniteInt₂) : ε m ^ ex (a + b) m = ε m ^ ex a m * ε m ^ ex b m := by
  rw [← pow_add]
  exact pow_eq_pow_of_pow_eq_one_of_modEq (hε.1 m).pow_eq_one (profiniteInt_residue_add_modEq a b m)

theorem modEq_of_rootsOfUnity_pow_eq (hε : IsCompatiblePrimitiveRootSystem₃ ε) (m : ℕ+) {a b : ℕ} (h : ε m ^ a = ε m ^ b) : a ≡ b [MOD m] := by
  rwa [((hε.1 m).isOfFinOrder m.pos.ne').pow_eq_pow_iff_modEq, ← (hε.1 m).eq_orderOf] at h

theorem rootsOfUnity_pow_ne_zero (hε : IsCompatiblePrimitiveRootSystem₃ ε) (m : ℕ+) (a : ℕ) : ε m ^ a ≠ 0 := pow_ne_zero _ ((hε.1 m).ne_zero m.pos.ne')

theorem e_chi (hε : IsCompatiblePrimitiveRootSystem₃ ε) {σ : padicAbsGaloisGroup p} {c : ProfiniteInt₂} (hχ : IsChi p σ c) (m : ℕ+) (a : ProfiniteInt₂) :
    σ (ε m ^ ex a m) = ε m ^ ex (c * a) m := by
  rw [map_pow, hχ m _ (hε.1 m).pow_eq_one, ← pow_mul]
  exact pow_eq_pow_of_pow_eq_one_of_modEq (hε.1 m).pow_eq_one (profiniteInt_residue_mul_modEq c a m).symm

variable (p) in
def compatibleRootsModUnits (O : ValuationSubring K) (s : K) (r : ℕ+ → K) : Prop :=
  ∀ m : ℕ+, r m ≠ 0 ∧ congruentToConstant O (r m ^ (m : ℕ) / s) (1 : Qb p) ∧
    ∀ m' : ℕ+, congruentToConstant O (r (m * m') ^ (m' : ℕ) / r m) (1 : Qb p)

theorem exists_exponent_of_compatible_units (hR : constantsSurjectOnResidue p O) (hε : IsCompatiblePrimitiveRootSystem₃ ε) {u : ℕ+ → K}
    (hu1 : ∀ m : ℕ+, congruentToConstant O (u m ^ (m : ℕ)) (1 : Qb p))
    (hu2 : ∀ m m' : ℕ+, congruentToConstant O (u (m * m') ^ (m' : ℕ) / u m) (1 : Qb p)) :
    ∃ x : ProfiniteInt₂, ∀ m : ℕ+, congruentToConstant O (u m) (ε m ^ ex x m) := by
  have hk := hR.1
  have hj : ∀ m : ℕ+, ∃ j : ℕ, congruentToConstant O (u m) (ε m ^ j) := by
    intro m
    obtain ⟨c, hc, hcu⟩ := exists_rootOfUnity_congruent_of_residue_surj hR m.pos.ne' (hu1 m)
    have : NeZero (m : ℕ) := ⟨m.pos.ne'⟩
    obtain ⟨j, -, hje⟩ := (hε.1 m).eq_pow_of_pow_eq_one hc
    exact ⟨j, hje ▸ hcu⟩
  choose j hju using hj
  obtain ⟨x, hx⟩ := exists_profiniteInt_residue_modEq j fun m m1 hd => by
    obtain ⟨m', rfl⟩ := PNat.dvd_iff.2 hd
    have h2 := congruentToConstant_div hk (rootsOfUnity_pow_ne_zero hε m _) (congruentToConstant_pow hk (hju (m * m')) m') (hju m)
    have h3 := congruentToConstant_unique hk (hu2 m m') h2
    rw [← pow_mul, mul_comm (j _), pow_mul, hε.2] at h3
    exact modEq_of_rootsOfUnity_pow_eq hε m ((div_eq_one_iff_eq (rootsOfUnity_pow_ne_zero hε m _)).1 h3.symm)
  refine ⟨x, fun m => ?_⟩
  rw [pow_eq_pow_of_pow_eq_one_of_modEq (hε.1 m).pow_eq_one (hx m)]
  exact hju m

theorem exists_exponent_ratio_of_compatibleRoots (hR : constantsSurjectOnResidue p O) {T : K ≃+* K} {σ : padicAbsGaloisGroup p} (hT : preservesValuationOver p O T σ) (hε : IsCompatiblePrimitiveRootSystem₃ ε)
    {s : K} (hs0 : s ≠ 0) (hs : T s = s) {r : ℕ+ → K} (hr : compatibleRootsModUnits p O s r) :
    ∃ x : ProfiniteInt₂, ∀ m : ℕ+, congruentToConstant O (T (r m) / r m) (ε m ^ ex x m) := by
  refine exists_exponent_of_compatible_units hR hε (fun m => ?_) fun m m' => ?_
  · obtain ⟨hr0, hr1, -⟩ := hr m
    have e : (T (r m) / r m) ^ (m : ℕ) = T (r m ^ (m : ℕ) / s) / (r m ^ (m : ℕ) / s) := by
      rw [map_div₀, map_pow, hs, div_pow, div_div_div_cancel_right₀ hs0]
    rw [e]
    have := congruentToConstant_div hR.1 one_ne_zero (congruentToConstant_one_map hT hr1) hr1
    rwa [div_one] at this
  · obtain ⟨hr0, -, hq⟩ := hr m
    obtain ⟨hr0', -, -⟩ := hr (m * m')
    have h1 := congruentToConstant_div hR.1 one_ne_zero (congruentToConstant_one_map hT (hq m')) (hq m')
    rw [div_one] at h1
    have e : T (r (m * m') ^ (m' : ℕ) / r m) / (r (m * m') ^ (m' : ℕ) / r m) =
        (T (r (m * m')) / r (m * m')) ^ (m' : ℕ) / (T (r m) / r m) := by
      rw [map_div₀, map_pow, div_pow]
      field_simp
    rwa [e] at h1

theorem modEq_of_congruentToConstant_pow (hk : ∀ c : Qb p, algebraMap (Qb p) K c ∈ O) (hε : IsCompatiblePrimitiveRootSystem₃ ε)
    {m : ℕ+} {z : K} {a b : ℕ} (ha : congruentToConstant O z (ε m ^ a)) (hb : congruentToConstant O z (ε m ^ b)) : a ≡ b [MOD m] :=
  modEq_of_rootsOfUnity_pow_eq hε m (congruentToConstant_unique hk ha hb)

theorem exponent_unique_of_congruentToConstant (hk : ∀ c : Qb p, algebraMap (Qb p) K c ∈ O) (hε : IsCompatiblePrimitiveRootSystem₃ ε)
    {z : ℕ+ → K} {x y : ProfiniteInt₂} (hx : ∀ m : ℕ+, congruentToConstant O (z m) (ε m ^ ex x m))
    (hy : ∀ m : ℕ+, congruentToConstant O (z m) (ε m ^ ex y m)) : x = y :=
  profiniteInt_eq_of_residue_modEq fun m => modEq_of_congruentToConstant_pow hk hε (hx m) (hy m)

theorem congruentToConstant_ratio_comp_exponent {T1 T2 : K ≃+* K} {σ1 : padicAbsGaloisGroup p} {c : ProfiniteInt₂} (hχ : IsChi p σ1 c)
    (hk : ∀ c : Qb p, algebraMap (Qb p) K c ∈ O)
    (hT1 : preservesValuationOver p O T1 σ1) (hε : IsCompatiblePrimitiveRootSystem₃ ε) {r : K} (hr : r ≠ 0) {m : ℕ+}
    {x1 x2 : ProfiniteInt₂} (h1 : congruentToConstant O (T1 r / r) (ε m ^ ex x1 m)) (h2 : congruentToConstant O (T2 r / r) (ε m ^ ex x2 m)) :
    congruentToConstant O (T1 (T2 r) / r) (ε m ^ ex (x1 + c * x2) m) := by
  have e : T1 (T2 r) / r = T1 (T2 r / r) * (T1 r / r) := by
    rw [map_div₀]
    have : T1 r ≠ 0 := (map_ne_zero_iff T1 T1.injective).2 hr
    field_simp
  rw [e]
  have h3 := congruentToConstant_map₂ hT1 h2
  rw [e_chi hε hχ] at h3
  have h4 := congruentToConstant_mul hk h3 h1
  rwa [← rootsOfUnity_pow_exponent_add hε, add_comm] at h4

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
