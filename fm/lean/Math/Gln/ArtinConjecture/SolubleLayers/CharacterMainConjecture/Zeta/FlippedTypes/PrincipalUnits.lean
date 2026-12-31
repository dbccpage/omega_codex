import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.LocalClassFieldTheory
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.Proj
open Filter Topology Rec
open PadicHodge (Qp)
variable {p : ℕ} [hp : Fact p.Prime] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]

section
variable {K : Type} [NormedField K]
variable (K) in
abbrev LocalUnitsType : Type := Metric.sphere (0 : K) 1
theorem coe_unit_ne_zero₂ (u : LocalUnitsType K) : (u : K) ≠ 0 := ne_zero_of_mem_unit_sphere u
def toU : LocalUnitsType K →ₜ* Kˣ := ⟨unitSphereToUnits K, Continuous.of_coeHom_comp (f := unitSphereToUnits K) continuous_subtype_val⟩
@[simp] theorem val_toUnits (u : LocalUnitsType K) : (toU u : K) = u := rfl

variable (p) in
structure IsRho (art : Kˣ →ₜ* 𝒢) (π : Kˣ) (Δ : Subgroup (LocalUnitsType K)) (ρ : 𝒢 →ₜ* LocalUnitsType K) : Prop where
  card : ¬ p ∣ Nat.card Δ
  ker : ∀ ζ ∈ Δ, art (toU ζ) = 1
  sec : ∀ u, ∃ ζ ∈ Δ, ρ (art (toU u)) = u / ζ
  unif : ρ (art π) = 1

theorem exists_rho_aux [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (U : Unif p K) {art : Kˣ →ₜ* 𝒢} (d : DenseRange art)
    {Y : Type} [CommGroup Y] [TopologicalSpace Y] [T2Space Y] (j : LocalUnitsType K →ₜ* Y) (inj : Function.Injective j) (χ : 𝒢 →ₜ* Y)
    (h1 : χ (art (.mk0 U.π U.ne)) = 1) (h2 : ∀ u : LocalUnitsType K, ‖(u : K) - 1‖ < 1 → χ (art (toU u)) = j u) :
    ∃ Δ ρ, IsRho p art (.mk0 U.π U.ne) Δ ρ := by
  have := FiniteDimensional.proper ℚ_[p] K
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne (p ^ U.f))
  have nd : ¬ p ∣ N := fun h => hp.out.not_dvd_one ((Nat.dvd_add_right h).1 (hN ▸ dvd_pow_self p U.f_pos.ne'))
  have : NeZero N := ⟨by rintro rfl; simp at nd⟩
  let Δ := (powMonoidHom (α := LocalUnitsType K) N).ker
  have mem : ∀ ζ, ζ ∈ Δ ↔ ζ ^ N = 1 := fun _ => .rfl
  have : Finite Δ := .of_injective (β := rootsOfUnity N K) (fun ζ => ⟨toU ζ.1, by rw [mem_rootsOfUnity, ← map_pow, (mem _).1 ζ.2, map_one]⟩)
    fun a b e => Subtype.ext (Subtype.ext (congrArg (·.1.1) e))
  have ker : ∀ ζ ∈ Δ, art (toU ζ) = 1 := fun ζ m => by
    have e : art (toU ζ) ^ N = 1 := by rw [← map_pow, ← map_pow, (mem _).1 m, map_one, map_one]
    obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_eq_one (isOfFinOrder_iff_pow_eq_one.2 ⟨N, NeZero.pos N, e⟩)
    exact (pow_eq_one_iff_of_coprime (hp.out.coprime_pow_of_not_dvd nd)).1 ⟨e, hn⟩
  have sec : ∀ u, ∃ ζ ∈ Δ, χ (art (toU u)) = j (u / ζ) := fun u => by
    obtain ⟨t, e, l⟩ := (U.existsUnique_digit (norm_eq_of_mem_sphere u).le).exists
    have t0 : t ≠ 0 := by rintro rfl; simp at l
    rw [hN, pow_succ, mul_eq_right₀ t0] at e
    have n := (isOfFinOrder_iff_pow_eq_one.2 ⟨N, NeZero.pos N, e⟩).norm_eq_one
    have m : ⟨t, by simpa⟩ ∈ Δ := (mem _).2 (Subtype.ext e)
    refine ⟨_, m, ?_⟩
    rw [← h2 _ (by simpa [div_sub_one t0, n]), map_div, map_div, ker _ m, div_one]
  have ce := (map_continuous j).isClosedEmbedding inj
  have : ∀ g, ∃ u, j u = χ g := fun g => d.induction_on g (ce.isClosed_range.preimage χ.continuous) fun a => by
    obtain ⟨n, hn⟩ := U.exists_zpow a.ne_zero
    obtain ⟨u, rfl⟩ : ∃ u, a = toU u * .mk0 U.π U.ne ^ n :=
      ⟨⟨a / U.π ^ n, by simp [← hn]⟩, Units.ext (by simp [zpow_ne_zero n U.ne])⟩
    obtain ⟨ζ, -, e⟩ := sec u
    exact ⟨u / ζ, by simp only [map_mul, map_zpow, h1, e, one_zpow, mul_one]⟩
  choose ρ hρ using this
  refine ⟨Δ, ⟨.mk' ρ fun a b => inj (by simp [hρ]), ce.continuous_iff.2 (χ.continuous.congr fun g => (hρ g).symm)⟩, fun h => ?_, ker,
    fun u => (sec u).imp fun ζ h => ⟨h.1, inj ((hρ _).trans h.2)⟩, inj ((hρ _).trans (h1.trans (map_one j).symm))⟩
  obtain ⟨ζ, e⟩ := exists_prime_orderOf_dvd_card' p h
  exact nd (e ▸ orderOf_dvd_of_pow_eq_one (Subtype.ext ζ.2))
end

theorem exists_rho {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K] (A : Ab K 𝒢) (U : Unif p K) :
    ∃ Δ ρ, IsRho p A.art (.mk0 U.π U.ne) Δ ρ := by
  obtain ⟨r, r1, r2⟩ := ClassFieldTheory₂.exists_retract p
  obtain ⟨j, hj⟩ : ∃ j : Kˣ →ₜ* (Qp p)ˣ, ∀ a, (j a : Qp p) = (a : K) :=
    ⟨⟨Units.map (algebraMap K (Qp p)).toMonoidHom, Continuous.units_map _ continuous_subtype_val⟩, fun _ => rfl⟩
  obtain ⟨χ, e⟩ := A.artin_universal (r.comp j) fun a => r1 _
  obtain ⟨θ, t1, t2, -⟩ := A.exists_unr U (ClassFieldTheory₂.norm_sub_one χ _ ▸ χ.norm_sub_one (A.art (.mk0 U.π U.ne)))
  have i : ∀ {a : Kˣ} {b : (Qp p)ˣ}, θ.on A.art a = algebraMap (Qp p) ℂ_[p] b → θ (A.art a) = b := fun h =>
    Units.ext ((algebraMap (Qp p) ℂ_[p]).injective ((ClassFieldTheory₂.on_unit ..).symm.trans h))
  refine exists_rho_aux U A.artin_dense (j.comp toU)
    (fun a b e => Subtype.ext (Subtype.ext ((hj (toU a)).symm.trans ((congrArg Units.val e).trans (hj (toU b)))))) (χ / θ)
    (div_eq_one.2 (i (a := .mk0 U.π U.ne) t1).symm) fun u h => ?_
  change χ _ / θ _ = _
  rw [i (a := toU u) (b := 1) (t2 _ (norm_eq_of_mem_sphere u)), div_one]
  exact (DFunLike.congr_fun e (toU u)).trans (r2 (j (toU u)) (show ‖(j (toU u) : Qp p) - 1‖ < 1 by rw [hj]; exact h))

end ArtinSoluble.C.Zeta.Flip.Proj
