import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part21

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter Topology
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] (X : Fr p)
theorem tame_inertia_trivial_on_ordinary_part (ζ : Qb p) (W : Subgroup X.P) (oW : IsOpen (W : Set X.P)) (T Z₀ : Submodule ℤ_[p] (W → ℤ_[p])) [Module.Finite ℤ_[p] T] (hT : T ≤ HomClassModule p) (sat : ∀ E, (p : ℤ_[p]) • E ∈ T → E ∈ T)
    (hZ : ∀ E, E ∈ Z₀ ↔ E ∈ T ∧ ∀ d, d.1 ∈ X.TowerInertiaSet X.v → E d = 0)
    (ml : ∀ E ∈ HomClassModule (P := W) p, (∃ ξ, IsFormOfClassModP X ζ W E ξ) ∧ ∀ ξ, IsFormOfClassModP X ζ W E ξ → (∀ E' ξ' ξ'', IsFormOfClassModP X ζ W E' ξ' → IsFormOfClassModP X ζ W (E - E') ξ'' → X.v (ξ - ξ' - ξ'') < 1) ∧
      ∀ N θ c E' ξ', IsTameInertialActing X ζ N θ c → IsClassMovedBy X W c E E' → (∀ d, c d ∈ W ↔ d ∈ W) ∧ (IsFormOfClassModP X ζ W E' ξ' → X.v (ξ - ξ') < 1))
    (op : ∀ E ∈ T, (∀ N θ c E', IsTameInertialActing X ζ N θ c → IsClassMovedBy X W c E E' → E' ∈ T) ∧ ∀ ξ, IsFormOfClassModP X ζ W E ξ → X.v ξ < 1 → ∃ z ∈ Z₀, ∀ d, (p : ℤ_[p]) ∣ E d - z d)
    (iz : ∀ E ∈ HomClassModule (P := W) p, (∀ d, d.1 ∈ X.TowerInertiaSet X.v → E d = 0) → ∀ N₁ θ c, IsTameInertialActing X ζ N₁ θ c → ∀ d d' : W, d'.1 = c d → E d' = E d)
    {N₁ : Subfield X.T.KK} {θ : RingAut X.T.KK} {c : MulAut X.P} (ti : IsTameInertialActing X ζ N₁ θ c) {E : W → ℤ_[p]} (hE : E ∈ T) (d d' : W) (e : d'.1 = c d) : E d' = E d := by
  obtain ⟨ξ0, h0⟩ := (ml 0 (Submodule.zero_mem _)).1
  have cW : ∀ d, c d ∈ W ↔ d ∈ W := (((ml 0 (Submodule.zero_mem _)).2 ξ0 h0).2 N₁ θ c 0 ξ0 ti fun _ _ _ => rfl).1
  let γ : W → W := fun d => ⟨c d, (cW d).2 d.2⟩
  have mv : ∀ E : W → ℤ_[p], IsClassMovedBy X W c E (E ∘ γ) := fun E d d' e => congrArg E (Subtype.ext e.symm)
  have st : ∀ E ∈ T, E ∘ γ ∈ T := fun E hE => (op E hE).1 N₁ θ c _ ti (mv E)
  have key : E ∘ γ = E := by
    refine v4_c1 T Z₀ γ st (fun E hE => ?_) (fun z hz => funext fun d => iz z (hT ((hZ z).1 hz).1) ((hZ z).1 hz).2 N₁ θ c ti d (γ d) rfl) (fun j => ?_) hE
    · obtain ⟨ξ, hξ⟩ := (ml E (hT hE)).1
      obtain ⟨ξ', hξ'⟩ := (ml _ (hT (st E hE))).1
      have hD : E - E ∘ γ ∈ T := T.sub_mem hE (st E hE)
      obtain ⟨ξ'', hξ''⟩ := (ml _ (hT hD)).1
      have s1 := ((ml E (hT hE)).2 ξ hξ).1 _ ξ' ξ'' hξ' hξ''
      have s2 := (((ml E (hT hE)).2 ξ hξ).2 N₁ θ c _ ξ' ti (mv E)).2 hξ'
      have s3 : X.v ξ'' < 1 := by
        have := towerValuation_sub_le_max X (ξ - ξ') (ξ - ξ' - ξ'')
        rw [sub_sub_cancel] at this
        exact this.trans_lt (max_lt s2 s1)
      obtain ⟨z, hz, dz⟩ := (op _ hD).2 ξ'' hξ'' s3
      choose t ht using dz
      have tT : t ∈ T := sat t (by
        have : (p : ℤ_[p]) • t = E - E ∘ γ - z := funext fun d => (ht d).symm
        rw [this]
        exact T.sub_mem hD ((hZ z).1 hz).1)
      refine ⟨-z, Z₀.neg_mem hz, -t, T.neg_mem tT, funext fun d => ?_⟩
      have := ht d
      simp only [Pi.sub_apply, Function.comp_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linear_combination -this
    · obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ_[p] T).FG)
      have oA : IsOpen (⋂ s ∈ S, {d : W | (p : ℤ_[p]) ^ j ∣ s.1 d}) := isOpen_biInter_finset fun s _ => by
        have : {d : W | (p : ℤ_[p]) ^ j ∣ s.1 d} = (fun d => PadicInt.toZModPow j (s.1 d)) ⁻¹' {0} := by
          ext d
          rw [Set.mem_preimage, Set.mem_singleton_iff, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
          rfl
        rw [this]
        exact (isOpen_discrete _).preimage ((CurveFamilyReduction.continuous_padicInt_toZModPow p j).comp (mem_homClassModule_iff.1 (hT s.2)).1)
      obtain ⟨N, -, -, ac⟩ := ti.1
      obtain ⟨m, pm, hm⟩ := v4_ord X ac (oW.isOpenMap_subtype_val _ oA) ⟨1, Set.mem_iInter₂.2 fun s _ => by
        show _ ∣ s.1 1
        rw [v4_one (hT s.2)]
        exact dvd_zero _, rfl⟩
      refine ⟨m, pm, fun E hE d => ?_⟩
      have it : ∀ m : ℕ, ((γ^[m] d : W) : X.P) = (c ^ m) d.1 := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', pow_succ', MulAut.mul_apply, ← ih]
      obtain ⟨w, hw, ew⟩ := hm d.1
      have ew' : w = d⁻¹ * γ^[m] d := Subtype.ext (by rw [ew, Subgroup.coe_mul, Subgroup.coe_inv, it])
      have all : ∀ x : T, (p : ℤ_[p]) ^ j ∣ x.1 w := fun x => by
        have hx : x ∈ Submodule.span ℤ_[p] (S : Set T) := hS ▸ Submodule.mem_top
        induction hx using Submodule.span_induction with
        | mem s hs => exact Set.mem_iInter₂.1 hw s hs
        | zero => exact dvd_zero _
        | add x y _ _ a b => exact dvd_add a b
        | smul r x _ a => exact Dvd.dvd.mul_left a r
      have : (p : ℤ_[p]) ^ j ∣ E w := all ⟨E, hE⟩
      rw [ew', (mem_homClassModule_iff.1 (hT hE)).2, v4_neg (hT hE)] at this
      rwa [neg_add_eq_sub] at this
  rw [← congrFun key d]
  exact congrArg E (Subtype.ext e)
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
