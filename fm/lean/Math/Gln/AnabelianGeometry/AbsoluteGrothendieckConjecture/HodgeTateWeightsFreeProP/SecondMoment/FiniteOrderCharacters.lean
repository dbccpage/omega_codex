import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

open AbsoluteGrothendieck.FreeProPHodgeTateWeights Polynomial

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem pow_mod_prime_pow_eq_of_pow_eq_one {G : Type*} [Monoid G] {n : ℕ} {ζ : G} (hζ : ζ ^ (p ^ n) = 1) (m : ℕ) :
    ζ ^ (m % p ^ n) = ζ ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m (p ^ n), pow_add, pow_mul, hζ, one_pow, one_mul]

def rootsOfUnityExpHom {G : Type*} [CommGroup G] (n d : ℕ) (ζ : Fin d → G)
    (hζ : ∀ j, ζ j ^ (p ^ n) = 1) : Multiplicative (Fin d → ZMod (p ^ n)) →* G where
  toFun x := ∏ j, ζ j ^ (Multiplicative.toAdd x j).val
  map_one' := by simp
  map_mul' x y := by
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [toAdd_mul, Pi.add_apply, ZMod.val_add, pow_mod_prime_pow_eq_of_pow_eq_one p (hζ j), pow_add]

theorem rootsOfUnityExpHom_single {G : Type*} [CommGroup G] (n d : ℕ) (ζ : Fin d → G)
    (hζ : ∀ j, ζ j ^ (p ^ n) = 1) (i : Fin d) :
    rootsOfUnityExpHom p n d ζ hζ (Multiplicative.ofAdd (Pi.single i 1)) = ζ i := by
  classical
  show ∏ j, ζ j ^ ((Pi.single i (1 : ZMod (p ^ n)) : Fin d → ZMod (p ^ n)) j).val = ζ i
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, ZMod.val_zero,
    pow_zero]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same,
    ZMod.val_one_eq_one_mod, pow_mod_prime_pow_eq_of_pow_eq_one p (hζ i), pow_one]

theorem isPGroup_exp (n d : ℕ) : IsPGroup p (Multiplicative (Fin d → ZMod (p ^ n))) :=
  fun x => ⟨n, by
    apply Multiplicative.toAdd.injective
    funext j
    simp [toAdd_pow]⟩

theorem isPGroup_roots (n : ℕ) : IsPGroup p (rootsOfUnity (p ^ n) ℂ_[p]) :=
  fun ζ => ⟨n, Subtype.ext (by simpa using (mem_rootsOfUnity _ _).1 ζ.2)⟩

def basisExponentHom {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {d : ℕ} {g : Fin d → V}
    (hF : IsFreeProPBasis p V d g) (n : ℕ) : V →* Multiplicative (Fin d → ZMod (p ^ n)) :=
  (hF _ (isPGroup_exp p n d) (fun i => Multiplicative.ofAdd (Pi.single i 1))).exists.choose

theorem basisExponentHom_spec {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {d : ℕ}
    {g : Fin d → V} (hF : IsFreeProPBasis p V d g) (n : ℕ) :
    IsLocallyConstant (basisExponentHom p hF n) ∧
      ∀ i, basisExponentHom p hF n (g i) = Multiplicative.ofAdd (Pi.single i 1) :=
  (hF _ (isPGroup_exp p n d) (fun i => Multiplicative.ofAdd (Pi.single i 1))).exists.choose_spec

theorem char_eq_prod_pow_basisExponentHom {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {d : ℕ}
    {g : Fin d → V} (hF : IsFreeProPBasis p V d g) (n : ℕ) (ψ : V →* ℂ_[p]ˣ)
    (hψ : IsLocallyConstant ψ) (hpow : ∀ v, ψ v ^ (p ^ n) = 1) (v : V) :
    (ψ v : ℂ_[p]) =
      ∏ j, (ψ (g j) : ℂ_[p]) ^ (Multiplicative.toAdd (basisExponentHom p hF n v) j).val := by
  let ψ' : V →* rootsOfUnity (p ^ n) ℂ_[p] :=
    ψ.codRestrict (rootsOfUnity (p ^ n) ℂ_[p]) (fun v => (mem_rootsOfUnity _ _).2 (hpow v))
  have hψ' : IsLocallyConstant ψ' :=
    IsLocallyConstant.desc _ (Subtype.val : rootsOfUnity (p ^ n) ℂ_[p] → ℂ_[p]ˣ) hψ
      Subtype.val_injective
  have hζ : ∀ j, ψ' (g j) ^ (p ^ n) = 1 := fun j =>
    Subtype.ext (hpow (g j))
  let R := (rootsOfUnityExpHom p n d (fun j => ψ' (g j)) hζ).comp (basisExponentHom p hF n)
  have hR : IsLocallyConstant R :=
    (basisExponentHom_spec p hF n).1.comp (rootsOfUnityExpHom p n d (fun j => ψ' (g j)) hζ)
  have hRg : ∀ i, R (g i) = ψ' (g i) := fun i => by
    simp only [R, MonoidHom.comp_apply, (basisExponentHom_spec p hF n).2 i, rootsOfUnityExpHom_single]
  have huniq := (hF _ (isPGroup_roots p n) (fun i => ψ' (g i))).unique
    ⟨hψ', fun i => rfl⟩ ⟨hR, hRg⟩
  have h1 : ψ' v = R v := by rw [huniq]
  have h2 := congrArg (fun u : rootsOfUnity (p ^ n) ℂ_[p] => ((u : ℂ_[p]ˣ) : ℂ_[p])) h1
  simp only [ψ', R, MonoidHom.comp_apply] at h2
  rw [show ((ψ.codRestrict (rootsOfUnity (p ^ n) ℂ_[p]) _ v : ℂ_[p]ˣ) : ℂ_[p]) = ψ v from rfl]
    at h2
  rw [h2]
  show (((∏ j, ψ' (g j) ^ _ : rootsOfUnity (p ^ n) ℂ_[p]) : ℂ_[p]ˣ) : ℂ_[p]) = _
  push_cast
  rfl

theorem char_exists {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {d : ℕ}
    {g : Fin d → V} (hF : IsFreeProPBasis p V d g) (n : ℕ) (ζ : Fin d → ℂ_[p])
    (hζ : ∀ j, ζ j ^ (p ^ n) = 1) :
    ∃ ψ : PPowerTorsionChars p V n, ∀ j, (ψ.1 (g j) : ℂ_[p]) = ζ j := by
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have h0 : ∀ j, ζ j ≠ 0 := fun j h => by
    have := hζ j
    rw [h, zero_pow hN.ne'] at this
    exact zero_ne_one this
  let u : Fin d → rootsOfUnity (p ^ n) ℂ_[p] := fun j =>
    ⟨Units.mk0 (ζ j) (h0 j), (mem_rootsOfUnity _ _).2 (Units.ext (by simpa using hζ j))⟩
  obtain ⟨f, hf, hfg⟩ := (hF _ (isPGroup_roots p n) u).exists
  refine ⟨⟨(rootsOfUnity (p ^ n) ℂ_[p]).subtype.comp f,
    hf.comp (rootsOfUnity (p ^ n) ℂ_[p]).subtype, fun v => ?_⟩, fun j => ?_⟩
  · exact (mem_rootsOfUnity _ _).1 (f v).2
  · simp [hfg j, u]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
