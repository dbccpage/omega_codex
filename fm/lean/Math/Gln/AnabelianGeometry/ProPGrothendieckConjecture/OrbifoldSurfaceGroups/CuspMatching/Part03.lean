import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.Sections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition)

theorem Mx_exists_conj_eq_j {p : ℕ} [Fact p.Prime] {g n : ℕ} {B P E : Type} [Group B] [TopologicalSpace B] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E]
    {χ : B →* ℤ_[p]ˣ} (N : Mx χ g n P E) (e : E) (q : P) : ∃ s, e * N.j q * e⁻¹ = N.j s := by
  obtain ⟨s, h⟩ := (N.ex (e * N.j q * e⁻¹)).1 (by rw [map_mul, map_mul, (N.ex _).2 ⟨q, rfl⟩]; simp)
  exact ⟨s, h.symm⟩

theorem cuspGraphLemma_holds : CuspGraphLemma := by
  rintro p _ g n B F E P E₁ E₂ B' P' E' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ χ M U r A ι A' α hg hr hι
    ⟨a1, a2, -, a4⟩ ⟨b1, b2, -, b4⟩
  change ∀ q, U.φ q = A.φ q at a1
  have ce := (unitriangular_CU_holds p g (n + 1) P A.N.S (by omega)).1
  let Γ : Subgroup (E' × E₁) :=
    { carrier := {x | A.f x.2 = A'.f x.1 ∧ ∀ q, ∃ s, (A'.N.j s, A.N.j (α s)) = x * (A'.N.j q, A.N.j (α q)) * x⁻¹}
      one_mem' := ⟨by simp, fun q => ⟨q, by simp⟩⟩
      mul_mem' := by
        rintro x y ⟨x1, x2⟩ ⟨y1, y2⟩
        refine ⟨by simp [x1, y1], fun q => ?_⟩
        obtain ⟨s, hs⟩ := y2 q
        obtain ⟨t, ht⟩ := x2 s
        exact ⟨t, by rw [ht, hs]; group⟩
      inv_mem' := by
        rintro x ⟨x1, x2⟩
        refine ⟨by simp [x1], fun q => ?_⟩
        obtain ⟨s, hs⟩ := Mx_exists_conj_eq_j A'.N x.1⁻¹ q
        obtain ⟨t, ht⟩ := x2 s
        have : t = q := A'.N.inj (by
          have := congrArg Prod.fst ht
          simp only [Prod.fst_mul, Prod.fst_inv] at this
          rw [this, ← hs]; group)
        exact ⟨s, by rw [← this, ht]; group⟩ }
  have mem : ∀ x, x ∈ Γ ↔ A.f x.2 = A'.f x.1 ∧ ∀ q, ∃ s, (A'.N.j s, A.N.j (α s)) = x * (A'.N.j q, A.N.j (α q)) * x⁻¹ := fun _ => Iff.rfl
  have : Pf (E' × E₁) := {}
  have uq : ∀ x ∈ Γ, ContinuousMonoidHom.fst E' E₁ x = 1 → x = 1 := by
    rintro ⟨x, y⟩ ⟨x1, x2⟩ (rfl : x = 1)
    obtain ⟨z, rfl⟩ := (A.N.ex y).1 (by
      have := A.base y
      rw [hr, show A.f y = 1 by simpa using x1, map_one] at this
      exact this.symm)
    have : z ∈ Subgroup.center P := Subgroup.mem_center_iff.2 fun w => by
      obtain ⟨q, rfl⟩ := α.surjective w
      obtain ⟨s, hs⟩ := x2 q
      simp only [Prod.mk_mul_mk, Prod.inv_mk, Prod.mk.injEq, one_mul, inv_one, mul_one] at hs
      obtain rfl := A'.N.inj hs.1
      apply A.N.inj
      rw [map_mul, map_mul]
      exact (eq_mul_inv_iff_mul_eq).1 hs.2
    rw [ce, Subgroup.mem_bot] at this
    simp [this, Prod.ext_iff]
  obtain ⟨ρ, r1, r2, r3⟩ := exists_continuous_section_range_eq (ContinuousMonoidHom.fst E' E₁) Γ (by
      refine IsClosed.inter (isClosed_eq (A.f.continuous.comp continuous_snd) (A'.f.continuous.comp continuous_fst)) ?_
      change IsClosed {x : E' × E₁ | ∀ q, x * (A'.N.j q, A.N.j (α q)) * x⁻¹ ∈ Set.range fun s => (A'.N.j s, A.N.j (α s))}
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun q => (isCompact_range (A'.N.j.continuous.prodMk (A.N.j.continuous.comp α.continuous))).isClosed.preimage
        (by fun_prop)) uq
    (fun e => by
      obtain ⟨y', y1, y2, y3⟩ := b4 e trivial
      obtain ⟨e0, h0⟩ := A.N.surj (ι (A'.N.π e))
      obtain ⟨y, z1, z2, z3⟩ := a4 e0 trivial
      obtain ⟨q, hq⟩ := (U.N.ex (y' * y⁻¹)).1 (by rw [map_mul, map_inv, y1, z1, h0]; simp)
      obtain rfl : y' = U.N.j q * y := by rw [hq]; group
      refine ⟨(e, A.N.j q * e0), ⟨?_, fun w => ?_⟩, rfl⟩
      · show A.f (A.N.j q * e0) = A'.f e
        rw [← y2, map_mul, map_mul, A.fj, U.fj, a1, z2]
      · obtain ⟨s, hs⟩ := Mx_exists_conj_eq_j A'.N e w
        obtain ⟨t, ht⟩ := Mx_exists_conj_eq_j A.N e0 (α w)
        have h1 := y3 _ _ hs
        have h2 : y * U.N.j (α w) * y⁻¹ = U.N.j t := z3 _ _ ht
        have h3 : α s = q * t * q⁻¹ := U.N.inj (by rw [← h1, map_mul, map_mul, map_inv, ← h2]; group)
        refine ⟨s, Prod.ext hs.symm ?_⟩
        show A.N.j (α s) = A.N.j q * e0 * A.N.j (α w) * (A.N.j q * e0)⁻¹
        rw [h3, map_mul, map_mul, map_inv, ← ht]; group)
  change ∀ x, (ρ x).1 = x at r2
  let κ : E' →ₜ* E₁ := ⟨(MonoidHom.snd E' E₁).comp ρ, continuous_snd.comp r1⟩
  have k1 : ∀ e, A.f (κ e) = A'.f e := fun e => by
    have := ((mem _).1 (r3 ▸ ⟨e, rfl⟩ : ρ e ∈ Γ)).1
    rwa [r2] at this
  have k2 : ∀ q, κ (A'.N.j q) = A.N.j (α q) := fun q => by
    have : (A'.N.j q, A.N.j (α q)) ∈ ρ.range := by
      rw [r3]
      exact ⟨by show A.f _ = A'.f _; rw [A.fj, A'.fj, ← a1, b1], fun w => ⟨q * w * q⁻¹, by simp⟩⟩
    obtain ⟨x, hx⟩ := this
    have h := r2 x
    rw [hx] at h
    rw [show A'.N.j q = x from h]
    exact congrArg Prod.snd hx
  have cu : ∀ b, ∃ w, ∀ t, α (A'.N.S.c b t) = w * A.N.S.c b t * w⁻¹ := fun b => by
    obtain ⟨w, hw⟩ := isConj_iff.1 ((a2 b).symm.trans (b2 b))
    refine ⟨w, fun t => padicInt_hom_ext_of_continuous (fun s => α (A'.N.S.c b (ofAdd s))) (fun s => w * A.N.S.c b (ofAdd s) * w⁻¹)
      (α.continuous.comp ((A'.N.S.c b).continuous.comp continuous_ofAdd))
      ((continuous_const.mul ((A.N.S.c b).continuous.comp continuous_ofAdd)).mul continuous_const)
      (fun x y => by simp [ofAdd_add]) (fun x y => by simp [ofAdd_add, mul_assoc]) hw.symm (toAdd t)⟩
  refine ⟨κ, (injective_iff_map_eq_one κ).2 fun e he => ?_, k1, k2, Set.ext fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨q, rfl⟩ := (A'.N.ex e).1 (hι (by
      have := A'.base e
      rw [← k1, he, map_one, map_one, MonoidHom.comp_apply, hr] at this
      rw [← this, map_one]))
    rw [k2, ← map_one A.N.j] at he
    have := A.N.inj he
    rw [← map_one α] at this
    rw [α.injective this, map_one]
  · rintro ⟨_, ⟨b, q, t, rfl⟩, rfl⟩
    obtain ⟨w, hw⟩ := cu b
    exact ⟨b, α q * w, t, by rw [k2, map_mul α, map_mul α, map_inv α, hw]; congr 1; group⟩
  · rintro ⟨b, q, t, rfl⟩
    obtain ⟨w, hw⟩ := cu b
    refine ⟨_, ⟨b, α.symm (q * w⁻¹), t, rfl⟩, ?_⟩
    rw [k2, map_mul α, map_mul α, map_inv α, hw, α.apply_symm_apply]; congr 1; group
end ProPGrothendieck.OrbifoldSurfaceGroup
