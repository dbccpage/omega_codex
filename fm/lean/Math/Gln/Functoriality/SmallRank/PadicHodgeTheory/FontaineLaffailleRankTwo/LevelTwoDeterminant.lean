import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LevelTwoTraces
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TotallyRealModularity.FontaineLaffaille.h
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.v
variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_levelTwoCharacter_le_one {π : Qp p} (hπ : π ^ (p ^ 2 - 1) = p) (g : PadicHodge.Γ p) : ‖om π g‖ ≤ 1 := (Tm_om hπ g).n.le
theorem levelTwoCharacter_pow_sq_sub_one {π : Qp p} (hπ : π ^ (p ^ 2 - 1) = p) (g : PadicHodge.Γ p) : om π g ^ (p ^ 2 - 1) = 1 := by
  rw [om, div_pow, ← map_pow, hπ, map_natCast, div_self (by exact_mod_cast hp.out.ne_zero)]
theorem nat_le (n : ℕ) : ‖(n : Qp p)‖ ≤ 1 := by
  have : ((n : Ol p) : Qp p) = n := by simp
  rw [← this]; exact mem_padicClosureIntegers_iff_norm_le_one₂.1 (n : Ol p).2

theorem tr_det {π : Qp p} (hπ : π ^ (p ^ 2 - 1) = p) (R : PadicHodge.Γ p →* GL (Fin 2) (kl p)) (hL : L2 p fun g => R g)
    {g : PadicHodge.Γ p} (d : Deg g 0 0) :
    (R g).val.trace = rs (om π g⁻¹) + rs (om π g⁻¹) ^ p := by
  have d' : Deg g⁻¹ 0 0 := (PadicHodge.Z.InertiaSubgroup₂ p).inv_mem (show g ∈ PadicHodge.Z.InertiaSubgroup₂ p from d)
  obtain ⟨n, a, b⟩ := hL π hπ g⁻¹ d'
  have a' : ‖(n : Qp p) - (om π g⁻¹ + om π g⁻¹ ^ p)‖ < 1 := a
  rw [← map_inv, inv_inv] at b
  rw [b, ← padicResidue_natCast, padicResidue_eq_of_norm_sub_lt_one (nat_le n) (norm_add_le_of_le₅ (norm_levelTwoCharacter_le_one hπ _) (by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_levelTwoCharacter_le_one hπ _))) a',
    padicResidue_add (norm_levelTwoCharacter_le_one hπ _) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_levelTwoCharacter_le_one hπ _)), padicResidue_pow (norm_levelTwoCharacter_le_one hπ _)]

theorem det_of {π : Qp p} (hπ : π ^ (p ^ 2 - 1) = p) (R : PadicHodge.Γ p →* GL (Fin 2) (kl p))
    (hc : ∀ g, Deg g 0 0 → ∀ n : ℕ, (∀ ζ : Qp p, ζ ^ p = 1 → g ζ = ζ ^ n) → (R g)⁻¹.val.det = n)
    {g : PadicHodge.Γ p} (d : Deg g 0 0) : (R g).val.det = rs (om π g⁻¹) ^ (p + 1) := by
  have d' : Deg g⁻¹ 0 0 := (PadicHodge.Z.InertiaSubgroup₂ p).inv_mem (show g ∈ PadicHodge.Z.InertiaSubgroup₂ p from d)
  obtain ⟨n, hn⟩ := ex_n g⁻¹
  have b := hc _ d' n hn
  rw [← map_inv, inv_inv] at b
  rw [b, ← padicResidue_natCast, padicResidue_eq_of_norm_sub_lt_one (nat_le n) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_levelTwoCharacter_le_one hπ _))
    (det_res hπ d' hn), padicResidue_pow (norm_levelTwoCharacter_le_one hπ _)]
end TotallyRealModularity.FontaineLaffaille.v
namespace TotallyRealModularity.FontaineLaffaille
open TotallyRealModularity.FontaineLaffaille.v
theorem u2 (p) [Fact p.Prime] : U2 p := by
  have hp : Fact p.Prime := inferInstance
  intro ρ ρ' U _ hρ hρ' hU hUt hdt hc hL hL'
  let R : PadicHodge.Γ p →* GL (Fin 2) (kl p) := MonoidHom.mk' ρ fun a b => hρ a trivial b trivial
  let R' : PadicHodge.Γ p →* GL (Fin 2) (kl p) := MonoidHom.mk' ρ' fun a b => hρ' a trivial b trivial
  have eR : ∀ g, R g = ρ g := fun _ => rfl
  have eR' : ∀ g, R' g = ρ' g := fun _ => rfl
  have hc' : ∀ g, Deg g 0 0 → ∀ n : ℕ, (∀ ζ : Qp p, ζ ^ p = 1 → g ζ = ζ ^ n) → (R' g)⁻¹.val.det = n := fun g d n h => by
    have := hc g d n h
    rw [← this, eR', coe_units_inv, coe_units_inv, det_nonsing_inv, det_nonsing_inv, hdt]
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qp p) (n := p ^ 2 - 1) (Nat.pos_of_ne_zero (h.n0 cop))
  obtain ⟨ω, hω, hF, hd⟩ := exists_isPrimitiveRoot_sq_sub_one_galois_orbit (p := p)
  have Tω : h.Tm ω := ⟨_, cop, hω.pow_eq_one⟩
  obtain ⟨g₀, d₀, e₀⟩ := exists_om_eq_of_pow_eq_one hπ hω.pow_eq_one
  let Z₀ : Subgroup (PadicHodge.Γ p) := Subgroup.closure ((PadicHodge.Z.InertiaSubgroup₂ p : Set (PadicHodge.Γ p)) ∪ U)
  have hle : U ≤ Z₀ := fun x hx => Subgroup.subset_closure (Or.inr hx)
  have hZ : IsOpen (Z₀ : Set (PadicHodge.Γ p)) := Subgroup.isOpen_mono hle hU
  obtain ⟨f, hfω, hgen⟩ := ex_fr hZ (fun g d => Subgroup.subset_closure (Or.inl d)) hω hF hd
  have nI : (PadicHodge.Z.InertiaSubgroup₂ p).Normal := inferInstance
  have hinv : ∀ {g : PadicHodge.Γ p}, g ∈ PadicHodge.Z.InertiaSubgroup₂ p → Deg g⁻¹ 0 0 := fun h => (PadicHodge.Z.InertiaSubgroup₂ p).inv_mem h
  have N0 : NeZero (p ^ 2 - 1) := ⟨h.n0 cop⟩
  have pp : ω ^ (p * p) = ω := by
    have l : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
    rw [← sq, show p ^ 2 = p ^ 2 - 1 + 1 by omega, pow_succ, hω.pow_eq_one, one_mul]
  obtain ⟨C, c1, c2⟩ := glue (I := PadicHodge.Z.InertiaSubgroup₂ p) (v := fun g => rs (om π g⁻¹)) (q := p) (a := rs ω) (g₁ := g₀⁻¹) (f := f) R R'
    (fun g _ k hk => by
      show rs (om π (g * k)⁻¹) = _
      rw [_root_.mul_inv_rev, levelTwoCharacter_mul_of_inertia hπ (hinv hk), padicResidue_mul (norm_levelTwoCharacter_le_one hπ _) (norm_levelTwoCharacter_le_one hπ _), mul_comm])
    (hinv d₀) (by show rs (om π g₀⁻¹⁻¹) = _; rw [inv_inv, e₀])
    (fun g _ => by
      obtain ⟨i, -, e⟩ := hω.eq_pow_of_pow_eq_one (levelTwoCharacter_pow_sq_sub_one hπ g⁻¹)
      exact ⟨i, by show rs (om π g⁻¹) = _; rw [← e, padicResidue_pow Tω.n.le]⟩)
    (fun k g hg e => ⟨nI.conj_mem g hg k, by
      have e' : om π g⁻¹ = 1 := eq_of_Tm_of_rs_eq (Tm_om hπ _) ⟨1, by simp, one_pow _⟩ (e.trans padicResidue_one.symm)
      show rs (om π (k * g * k⁻¹)⁻¹) = 1
      rw [show (k * g * k⁻¹)⁻¹ = k * g⁻¹ * k⁻¹ by group, levelTwoCharacter_conj hπ (hinv hg) k, e', map_one, padicResidue_one]⟩)
    (nI.conj_mem _ (hinv d₀) f)
    (by
      show rs (om π (f * g₀⁻¹ * f⁻¹)⁻¹) = _
      rw [show (f * g₀⁻¹ * f⁻¹)⁻¹ = f * g₀ * f⁻¹ by group, levelTwoCharacter_conj hπ d₀ f, e₀, hfω, padicResidue_pow Tω.n.le])
    (fun g hg => tr_det hπ R hL hg) (fun g hg => det_of hπ R hc hg)
    (fun g hg => tr_det hπ R' hL' hg) (fun g hg => det_of hπ R' hc' hg)
    (fun e => pow_ne_self_of_isPrimitiveRoot_sq_sub_one hω (eq_of_Tm_of_rs_eq ⟨_, cop, by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]⟩ Tω (by
      rw [padicResidue_pow Tω.n.le, e])))
    (fun e => by
      have := padicResidue_pow Tω.n.le (p ^ 2 - 1)
      rw [hω.pow_eq_one, padicResidue_one, e, zero_pow (h.n0 cop)] at this
      exact one_ne_zero this)
    (by rw [← padicResidue_pow Tω.n.le, pp]) (hdt f)
  let E : Subgroup (PadicHodge.Γ p) := MonoidHom.eqLocus R' ((MulAut.conj C).toMonoidHom.comp R)
  have hZE : Z₀ ≤ E := (Subgroup.closure_le _).2 fun x hx => hx.elim (fun hi => c1 x hi) fun hu => by
    show ρ' x = C * ρ x * C⁻¹
    rw [(hUt x hu).1, (hUt x hu).2]; simp
  have fE : f ∈ E := c2
  refine ⟨C, fun g => ?_⟩
  obtain ⟨j, hj⟩ := hgen g
  have : g ∈ E := by
    have e : g = f ^ j * ((f ^ j)⁻¹ * g) := by group
    rw [e]; exact E.mul_mem (E.pow_mem fE j) (hZE hj)
  exact this
end TotallyRealModularity.FontaineLaffaille
