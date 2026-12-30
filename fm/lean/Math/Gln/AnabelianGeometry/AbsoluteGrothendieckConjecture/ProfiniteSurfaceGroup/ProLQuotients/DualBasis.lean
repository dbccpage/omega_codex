import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.OpenSubgroupCharacterCount

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section
variable (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G]

def locallyConstantZModChars : Subgroup (G →* Multiplicative (ZMod l)) where
  carrier := {χ | IsLocallyConstant χ}
  one_mem' := IsLocallyConstant.const _
  mul_mem' := fun {χ ψ} h h' => by
    show IsLocallyConstant (fun x => χ x * ψ x); exact h.mul h'
  inv_mem' := fun {χ} h => by
    show IsLocallyConstant (⇑χ⁻¹); exact (h.comp (fun w : Multiplicative (ZMod l) => w⁻¹) : _)

variable {l G}

def gr_ev {k : ℕ} (x : Fin k → G) : locallyConstantZModChars l G →* (Fin k → Multiplicative (ZMod l)) where
  toFun ψ := fun j => (ψ : G →* Multiplicative (ZMod l)) (x j)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem gr_ev_apply {k : ℕ} (x : Fin k → G) (ψ : locallyConstantZModChars l G) (j : Fin k) :
    gr_ev x ψ j = (ψ : G →* Multiplicative (ZMod l)) (x j) := rfl

theorem gr_coe_pow (ψ : locallyConstantZModChars l G) (n : ℕ) (g : G) :
    ((ψ ^ n : locallyConstantZModChars l G) : G →* Multiplicative (ZMod l)) g = ((ψ : G →* Multiplicative (ZMod l)) g) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; rfl

theorem gr_map_lprod {k : ℕ} (φ : G →* Multiplicative (ZMod l)) (x : Fin k → G) (n : Fin k → ℕ) :
    φ (List.ofFn fun j => x j ^ n j).prod = ∏ j, φ (x j) ^ n j := by
  rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
  simp [map_pow]

theorem gr_pow_one (n : ℕ) : (Multiplicative.ofAdd (1 : ZMod l)) ^ n = Multiplicative.ofAdd (n : ZMod l) := by
  rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]

theorem gr_delta_prod {k : ℕ} (φ : G →* Multiplicative (ZMod l)) (x : Fin k → G) (n : Fin k → ℕ) (i : Fin k)
    (h : ∀ j, φ (x j) = Multiplicative.ofAdd (if j = i then 1 else 0)) :
    ∏ j, φ (x j) ^ n j = Multiplicative.ofAdd ((n i : ℕ) : ZMod l) := by
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [h j, if_neg hj, ofAdd_zero, one_pow])
    (fun hi => absurd (Finset.mem_univ i) hi), h i, if_pos rfl, gr_pow_one]

theorem gr_step (D : ℕ) (hc : Nat.card (locallyConstantZModChars l G) = l ^ D) {k : ℕ} (hk : k < D) (x : Fin k → G)
    (χ : Fin k → locallyConstantZModChars l G)
    (hx : ∀ i j, (χ i : G →* Multiplicative (ZMod l)) (x j) = Multiplicative.ofAdd (if j = i then 1 else 0)) :
    ∃ (x' : Fin (k + 1) → G) (χ' : Fin (k + 1) → locallyConstantZModChars l G), ∀ i j,
      (χ' i : G →* Multiplicative (ZMod l)) (x' j) = Multiplicative.ofAdd (if j = i then 1 else 0) := by
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  have : NeZero l := ⟨by omega⟩
  have hfin : Finite (locallyConstantZModChars l G) := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  have : Finite (Multiplicative (ZMod l)) := Finite.of_equiv _ Multiplicative.ofAdd
  have hne : (gr_ev (l := l) x).ker ≠ ⊥ := by
    intro hb
    have h2 := gr_card_hom (gr_ev (l := l) x)
    rw [hb, Subgroup.card_bot, mul_one, hc] at h2
    have h3 : Nat.card (gr_ev (l := l) x).range ≤ l ^ k := by
      calc Nat.card (gr_ev (l := l) x).range ≤ Nat.card (⊤ : Subgroup (Fin k → Multiplicative (ZMod l))) :=
            Subgroup.card_le_of_le le_top
        _ = l ^ k := by rw [Subgroup.card_top, Nat.card_fun, gr_card_A, Nat.card_fin]
    have h4 : l ^ k < l ^ D := Nat.pow_lt_pow_right hl hk
    omega
  obtain ⟨⟨ψ, hψk⟩, hψ1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 hne
  have hψ1' : ψ ≠ 1 := fun h => hψ1 (Subtype.ext h)
  have hψx : ∀ j, (ψ : G →* Multiplicative (ZMod l)) (x j) = 1 := fun j => congrFun (MonoidHom.mem_ker.1 hψk) j
  obtain ⟨y, hy⟩ : ∃ y, (ψ : G →* Multiplicative (ZMod l)) y ≠ 1 := by
    by_contra h
    push Not at h
    exact hψ1' (Subtype.ext (MonoidHom.ext fun g => h g))
  have hc0 : Multiplicative.toAdd ((ψ : G →* Multiplicative (ZMod l)) y) ≠ 0 := fun h => hy (by
    rw [← ofAdd_toAdd ((ψ : G →* Multiplicative (ZMod l)) y), h, ofAdd_zero])
  let y' := y ^ ((Multiplicative.toAdd ((ψ : G →* Multiplicative (ZMod l)) y))⁻¹).val
  have hψy : (ψ : G →* Multiplicative (ZMod l)) y' = Multiplicative.ofAdd 1 := by
    show (ψ : G →* Multiplicative (ZMod l)) (y ^ _) = _
    rw [map_pow, ← ofAdd_toAdd ((ψ : G →* Multiplicative (ZMod l)) y), ← ofAdd_nsmul, nsmul_eq_mul,
      ZMod.natCast_zmod_val, toAdd_ofAdd, inv_mul_cancel₀ hc0]
  let n : Fin k → ℕ := fun j => (Multiplicative.toAdd ((χ j : G →* Multiplicative (ZMod l)) y')).val
  let z := (List.ofFn fun j => x j ^ n j).prod
  refine ⟨Fin.snoc x (y' * z⁻¹), Fin.snoc χ ψ, fun i j => ?_⟩
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, if_pos, map_mul, map_inv]
      rw [gr_map_lprod, hψy]
      simp [hψx]
    | cast j0 =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [hψx, if_neg (Fin.castSucc_lt_last j0).ne, ofAdd_zero]
  | cast i0 =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, map_mul, map_inv]
      rw [gr_map_lprod, gr_delta_prod _ x n i0 (hx i0), if_neg (Fin.castSucc_lt_last i0).ne', ofAdd_zero]
      simp only [n, ZMod.natCast_zmod_val, ofAdd_toAdd, mul_inv_cancel]
    | cast j0 =>
      simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
      exact hx i0 j0

theorem gr_fam (D : ℕ) (hc : Nat.card (locallyConstantZModChars l G) = l ^ D) : ∀ k ≤ D, ∃ (x : Fin k → G) (χ : Fin k → locallyConstantZModChars l G),
    ∀ i j, (χ i : G →* Multiplicative (ZMod l)) (x j) = Multiplicative.ofAdd (if j = i then 1 else 0) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    obtain ⟨x, χ, hx⟩ := ih (by omega)
    exact gr_step D hc (by omega) x χ hx

theorem gr_basis (D : ℕ) (hc : Nat.card (locallyConstantZModChars l G) = l ^ D) : ∃ (x : Fin D → G) (χ : Fin D → locallyConstantZModChars l G),
    (∀ i j, (χ i : G →* Multiplicative (ZMod l)) (x j) = Multiplicative.ofAdd (if j = i then 1 else 0)) ∧
    ∀ ψ : locallyConstantZModChars l G, (∀ j, (ψ : G →* Multiplicative (ZMod l)) (x j) = 1) → ψ = 1 := by
  obtain ⟨x, χ, hx⟩ := gr_fam D hc D le_rfl
  refine ⟨x, χ, hx, fun ψ hψ => ?_⟩
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  have : NeZero l := ⟨by omega⟩
  have : Finite (locallyConstantZModChars l G) := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  have : Finite (Multiplicative (ZMod l)) := Finite.of_equiv _ Multiplicative.ofAdd
  have hs : Function.Surjective (gr_ev (l := l) x) := by
    intro v
    refine ⟨∏ i, χ i ^ (Multiplicative.toAdd (v i)).val, funext fun j => ?_⟩
    rw [map_prod, Finset.prod_apply]
    simp only [gr_ev_apply, gr_coe_pow]
    rw [Finset.prod_eq_single j (fun i _ hi => by rw [hx i j, if_neg (fun h => hi h.symm), ofAdd_zero, one_pow])
      (fun hj => absurd (Finset.mem_univ j) hj), hx j j, if_pos rfl, gr_pow_one, ZMod.natCast_zmod_val,
      ofAdd_toAdd]
  have hcard : Nat.card (locallyConstantZModChars l G) = Nat.card (Fin D → Multiplicative (ZMod l)) := by
    rw [hc, Nat.card_fun, gr_card_A, Nat.card_fin]
  obtain ⟨eqv⟩ := Finite.card_eq.1 hcard
  have hi := (Finite.injective_iff_surjective_of_equiv eqv).2 hs
  apply hi
  rw [map_one]
  funext j
  exact hψ j
end

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
