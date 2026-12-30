import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization

theorem comp_nsmul_left {R : Type} [CommRing R] {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''}
    (ψ : Hom Y Z) (φ : Hom X Y) (K : ℕ) : Hom.comp (K • ψ) φ = K • Hom.comp ψ φ :=
  Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact app_nsmul ψ K X.f φ.1)

theorem comp_nsmul_right {R : Type} [CommRing R] {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''}
    (ψ : Hom Y Z) (φ : Hom X Y) (K : ℕ) : Hom.comp ψ (K • φ) = K • Hom.comp ψ φ :=
  Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact map_nsmul (Hom.app ψ X.f) K φ.1)

variable {k : Type} [Field k] [NumberField k]

theorem psi_move (D : Dat k) (a : ℕ) (x y : D.V) : D.ψ x (a • y) = D.ψ (a • x) y := by
  rw [map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply]

theorem g_rat (D : Dat k) (δ : D.G) (q : ℚ) (y : D.V) : δ • (q • y) = q • δ • y :=
  map_rat_smul (DistribSMul.toAddMonoidHom D.V δ) q y

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization

theorem sim_calc {k : Type} [Field k] [NumberField k] (D : Dat k) (δ : D.G) (c : ℚ) (u : RatModInt ≃+ RatModInt)
    (hu : ∀ y y', D.ψ (δ • y) (δ • y') = u (D.ψ (c • y) y')) (hc : 0 < c) (n r : ℕ) (y y' : D.V) :
    D.ψ ((1 * r) • ((c.den * n) • δ • y)) ((c.den * n) • δ • y') =
      u (D.ψ ((c.num.toNat * c.den * n ^ 2 * r) • y) y') := by
  rw [one_mul, smul_smul, ← g_nsmul, ← g_nsmul, hu, psi_move]
  congr 2
  have hnum : 0 ≤ c.num := (Rat.num_pos.2 hc).le
  have hS : ((c.num.toNat : ℕ) : ℚ) = (c.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnum
  have hcq : c * (c.den : ℚ) = c.num := Rat.mul_den_eq_num c
  simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 2
  push_cast
  rw [hS]
  linear_combination ((c.den : ℚ) * (n : ℚ) ^ 2 * (r : ℚ)) * hcq

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization

theorem pol_of (hCl : ClCalc) (h1 : PolPull) (h2 : PolRoot) : Pol := by
  intro k _ _ D Ω _ _ _ s p δ m X' i' φ ψ n η' hm hn hOL hψφ hφψ hlin hker hsur hrel
  obtain ⟨c, u, hc, hu⟩ := D.G_sim δ
  have hqpos : 0 < c.den := c.den_pos
  have hnum : 0 < c.num := Rat.num_pos.2 hc
  have hKpos : 0 < m * c.den := Nat.mul_pos hm hqpos
  have hn'pos : 0 < m * c.den * n := Nat.mul_pos hKpos hn
  have e1 : Hom.comp ((m * c.den) • ψ) φ = (m * c.den * n) • Hom.id p.X := by
    rw [comp_nsmul_left, hψφ, smul_smul]
  have e2 : Hom.comp φ ((m * c.den) • ψ) = (m * c.den * n) • Hom.id X' := by
    rw [comp_nsmul_right, hφψ, smul_smul]
  obtain ⟨hRos, hPos, hSame1, hpair⟩ :=
    h1 Ω D.g p.X X' D.O p.i i' φ ((m * c.den) • ψ) (m * c.den * n) p.L hn'pos hOL e1 e2 p.inv p.ros p.pos
  have hψη : ∀ y, Hom.app ((m * c.den) • ψ) (spm (algebraMap Ω Ω)) (η' y) =
      p.μ.η ((c.den * n) • δ • y) := by
    intro y
    have hy : η' y = η' (m • ((m : ℚ)⁻¹ • y)) := by rw [nsmul_inv D m hm]
    rw [hy, ← hrel, ← Hom.comp_app, e1, app_nsmul, app_id, ← map_nsmul, g_rat]
    congr 1
    rw [show m * c.den * n = c.den * n * m by ring, ← smul_smul, nsmul_inv D m hm]
  have tors : ∀ (r : ℕ) y, r • y ∈ D.Λ → r • η' y = 0 := fun r y hy => by
    rw [← map_nsmul, (hker _).2 hy]
  have memΛ : ∀ (r : ℕ) y, r • y ∈ D.Λ → r • ((c.den * n) • δ • y) ∈ D.Λ := fun r y hy => by
    rw [← p.μ.ker, map_nsmul, ← hψη, ← map_nsmul, tors r y hy, map_zero]
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  let ζ' : Multiplicative RatModInt →* Ωˣ := ζ.comp (AddEquiv.toMultiplicative u).toMonoidHom
  have hζ' : Function.Injective ζ' := hζ.comp (AddEquiv.toMultiplicative u).injective
  have hSpos : 0 < c.num.toNat * c.den * n ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (Int.lt_toNat.2 hnum) hqpos) (pow_pos hn 2)
  have hwN : ∀ (r : ℕ) (y y' : D.V), 0 < r → r • y ∈ D.Λ → r • y' ∈ D.Λ →
      RiemannForm.IsLevelPairingValue X'.f X'.L (pb (Hom.m ((m * c.den) • ψ)) p.L) r (η' y) (η' y')
        (ζ' (Multiplicative.ofAdd (D.ψ ((c.num.toNat * c.den * n ^ 2 * r) • y) y')) : Ωˣ) := by
    intro r y y' hr hy hy'
    apply hpair r _ _ _ hr (tors r y hy) (tors r y' hy')
    rw [hψη, hψη]
    have hv : (ζ' (Multiplicative.ofAdd (D.ψ ((c.num.toNat * c.den * n ^ 2 * r) • y) y')) : Ωˣ) =
        ζ (Multiplicative.ofAdd (D.ψ ((1 * r) • ((c.den * n) • δ • y)) ((c.den * n) • δ • y'))) := by
      rw [sim_calc D δ c u hu hc n r y y']; rfl
    rw [hv]
    exact hw r _ _ hr (memΛ r y hy) (memΛ r y' hy')
  obtain ⟨L', hinv', hK1, hnrm, hros', hpos', hsame2, ζ'', hζ'', hw''⟩ :=
    h2 k D Ω X' i' _ η' _ ζ' hSpos (Cl.invertible_pullback _ p.inv) hRos hPos hlin hker hsur hζ' hwN
  refine ⟨L', (m * c.den * n) ^ 2, c.num.toNat * c.den * n ^ 2, hinv', hK1, hnrm, hros', hpos',
    pow_pos hn'pos 2, hSpos, ?_, ζ'', hζ'', hw''⟩
  exact (hCl Ω D.g D.g p.X p.X).1.trans (x := ⟨_, Cl.invertible_tensorPower (Cl.invertible_pullback _ hinv') _⟩)
    (y := ⟨_, Cl.invertible_pullback _ (Cl.invertible_pullback _ p.inv)⟩) (z := ⟨_, Cl.invertible_tensorPower p.inv _⟩) (hsame2 D.g p.X φ) hSame1

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
