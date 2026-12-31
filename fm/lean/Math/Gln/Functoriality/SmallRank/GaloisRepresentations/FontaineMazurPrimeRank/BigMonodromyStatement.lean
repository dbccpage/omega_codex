import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.PerfectSubgroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.DiagonalTraceField
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.F
open DworkFamily.M
def GTq : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∀ (p f t u : ℕ) (k : Type) [Field k] [IsAlgClosed k]
  [CharP k p] (Γ Γg T : Subgroup (GL (Fin n) k)) (x φ : GL (Fin n) k) (ζ : k), p.Prime → 0 < f →
  (∀ c : kˣ, IsOfFinOrder c) → Finite Γ → Γg ≤ Γ → (∀ g ∈ Γ, ∀ h ∈ Γg, g * h * g⁻¹ ∈ Γg) → T ≤ Γ →
  Group.IsSolvable T → Γ ≤ Γg ⊔ T → t.Prime → LarsenPinkRootElements.J n < t → 23 ^ n ^ 2 < t → orderOf (u : ZMod t) = n →
  (∀ a b : ℕ, (p : ZMod t) ^ a * (u : ZMod t) ^ b ≠ -1) →
  (∀ a b : ℕ, (p : ZMod t) ^ a = (u : ZMod t) ^ b → (p : ZMod t) ^ a = 1) →
  IsPrimitiveRoot ζ t → x.val = Matrix.diagonal (fun j => ζ ^ u ^ j.val) → x ∈ Γ →
  φ ∈ Γ → φ * x * φ⁻¹ = x ^ u → (∀ g ∈ Γ, g.val.trace ^ (p ^ f) = g.val.trace) →
  (∀ g ∈ Γg, IsDiagonalGL g) ∨
  ((∀ g ∈ Γg, ∃ τ, LarsenPink.Mono g τ) ∧ ∀ i j : Fin n, ∃ g ∈ Γg, ∃ τ, LarsenPink.Mono g τ ∧ τ i = j) ∨
  ∃ (X : GL (Fin n) k) (f' : ℕ), 0 < f' ∧ f' ∣ f ∧ p ^ f' ≡ 1 [MOD t] ∧
    (∀ g : GL (Fin n) k, HasFrobeniusFixedEntries (p ^ f') g → g.val.det = 1 → X⁻¹ * g * X ∈ Γg) ∧
    ∀ g ∈ Γ, ∃ c : kˣ, HasFrobeniusFixedEntries (p ^ f') (c • (X * g * X⁻¹))
def BigMonodromyFq : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (N u e p f : ℕ) [Fact p.Prime] (j : Qb →+* Ql p)
  (J : Jac p j) (F : Fam N n u p j J), Par N n u → e.Prime → e ∣ N → orderOf (u : ZMod e) = n → PolarisedDeformation.PrimeOrderBound n < e →
  ¬ n ∣ N → 0 < f → p ^ f ≡ 1 [MOD N] → C < p →
  (∀ a b : ℕ, (p : ZMod e) ^ a * (u : ZMod e) ^ b ≠ -1) →
  (∀ a b : ℕ, (p : ZMod e) ^ a = (u : ZMod e) ^ b → (p : ZMod e) ^ a = 1) →
  ∃ (X : GL (Fin n) (kl p)) (f' : ℕ), 0 < f' ∧ f' ∣ f ∧ p ^ f' ≡ 1 [MOD e] ∧
    (∀ h : GL (Fin n) (kl p), M.HasFrobeniusFixedEntries (p ^ f') h → h.val.det = 1 → ∃ g, Geo g ∧ F.rhob g = X⁻¹ * h * X) ∧
    ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, M.HasFrobeniusFixedEntries (p ^ f') (c • (X * F.rhob g * X⁻¹))
def BigMonodromyGoursatFormFq : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (N u e p f l : ℕ) [Fact p.Prime] [Fact l.Prime]
  (jp : Qb →+* Ql p) (jl : Qb →+* Ql l) (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp)
  (Fl : Fam N n u l jl Jl), Par N n u → e.Prime → e ∣ N → orderOf (u : ZMod e) = n → PolarisedDeformation.PrimeOrderBound n < e → ¬ n ∣ N →
  0 < f → p ^ f ≡ 1 [MOD N] → l ≡ 1 [MOD N] → C < p → p ^ (f * n ^ 2) < l →
  (∀ a b : ℕ, (p : ZMod e) ^ a * (u : ZMod e) ^ b ≠ -1) →
  (∀ a b : ℕ, (p : ZMod e) ^ a = (u : ZMod e) ^ b → (p : ZMod e) ^ a = 1) →
  ∃ (Xp : GL (Fin n) (kl p)) (Xl : GL (Fin n) (kl l)) (f' : ℕ), 0 < f' ∧ f' ∣ f ∧ p ^ f' ≡ 1 [MOD e] ∧
    (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, M.HasFrobeniusFixedEntries (p ^ f') (c • (Xp * Fp.rhob g * Xp⁻¹))) ∧
    (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl l)ˣ, M.HasFrobeniusFixedEntries l (c • (Xl * Fl.rhob g * Xl⁻¹))) ∧
    (∀ h : GL (Fin n) (kl l), M.HasFrobeniusFixedEntries l h → h.val.det = 1 → ∃ g, Geo g ∧ Fl.rhob g = Xl⁻¹ * h * Xl) ∧
    ∀ h : GL (Fin n) (kl p), M.HasFrobeniusFixedEntries (p ^ f') h →
      (∃ a : kl p, a ^ (p ^ f') = a ∧ a ^ n = h.val.det) →
      ∃ g, Geo g ∧ (∃ c : (kl p)ˣ, Xp * Fp.rhob g * Xp⁻¹ = c • h) ∧ ∃ c' : (kl l)ˣ, Fl.rhob g = c' • 1
end DworkFamily.F
end
end
section

open scoped Matrix MatrixGroups

noncomputable section
namespace DworkFamily.F

open DworkFamily.M

theorem bigMonodromy_auxStatement_holds : GTq := by
  intro n hn h2 p f t u k _ _ _ Γ Γg T x φ ζ hp hf hfo hfin hgΓ hnorm hTΓ hsol hΓ ht hJ norms_le_uniformBound hu
    hneg hin hζ hx hxΓ hφΓ hφx htr
  by_cases hmono : ∃ g ∈ Γ, ¬ ∃ τ, LarsenPink.Mono g τ
  · right; right
    have hG : LarsenPink.GroupMain n (LarsenPinkRootElements.J n) := by
      rw [LarsenPinkRootElements.J, dif_pos ⟨hn, h2⟩]; exact (LarsenPinkRootElements.groupMain hn h2).choose_spec
    obtain ⟨ff, F', N₀, X, hq, hK, hN, hN1, hN2, hper, -⟩ :=
      hG p t u k Γ x φ ζ hp hfo hfin ht hJ norms_le_uniformBound hu hζ hx hxΓ hφΓ hφx hmono
    have hnt : n < t := by
      have h1 : n < 23 ^ n := Nat.lt_pow_self (by norm_num)
      have h3 : 23 ^ n ≤ 23 ^ n ^ 2 :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) n)
      omega
    have hn3 : 3 ≤ n := by have := hn.two_le; omega
    have hf0 : ff ≠ 0 := by
      rintro rfl
      norm_num at hq
    let c : GL (Fin n) k →* GL (Fin n) k := (MulAut.conj X⁻¹).toMonoidHom
    have hY : N₀.map c ≤ Γg := by
      apply PerfectSubgroupSoluble.perfect_le hgΓ hnorm hTΓ hsol hΓ
      · rw [← Subgroup.map_commutator, hper]
      · rintro _ ⟨g, hg, rfl⟩
        obtain ⟨w, hw, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hN1 hg)
        obtain ⟨γ, hγ, rfl⟩ := hw
        refine Subgroup.mem_sup_of_normal_right.2 ⟨γ, hγ, z, hz, ?_⟩
        have hz' : X * z = z * X := Subgroup.mem_center_iff.1 hz X
        show γ * z = X⁻¹ * ((X * γ * X⁻¹) * z) * X⁻¹⁻¹
        calc γ * z = X⁻¹ * (X * γ * X⁻¹ * (X * z)) := by group
          _ = _ := by rw [hz']; group
    have hNΓg : ∀ g ∈ N₀, X⁻¹ * g * X ∈ Γg := by
      intro g hg
      have := hY ⟨g, hg, rfl⟩
      have e : c g = X⁻¹ * g * X := by
        show X⁻¹ * g * X⁻¹⁻¹ = _
        rw [inv_inv]
      rwa [e] at this
    obtain ⟨hK, hQ1⟩ := DiagonalTraceField.kind_pos hn ht hnt hu hp hζ hneg hin x X hx F' hK (hN2 ⟨x, hxΓ, rfl⟩)
    have hq' : ∀ g : GL (Fin n) k, (∀ i j, g.val i j ^ p ^ ff = g.val i j) → g.val.det = 1 →
        g ∈ N₀ := by
      intro g hg hdet
      rw [hN]
      refine ⟨?_, ?_⟩
      · apply Units.ext
        rw [hK]
        ext i j
        simp [hg]
      · show g ∈ Matrix.GeneralLinearGroup.det.ker
        rw [MonoidHom.mem_ker]
        exact Units.ext hdet
    have hdvd : ff ∣ f := DiagonalTraceField.dvd_of_trace_frobenius_fixed hp hf0 hq hn3 (fun d hd hdet => by
      have h1 := htr _ (hgΓ (hNΓg d (hq' d hd hdet)))
      have e : (X⁻¹ * d * X).val.trace = d.val.trace := by
        show ((X⁻¹).val * d.val * X.val).trace = _
        rw [Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      rwa [e] at h1)
    refine ⟨X, ff, Nat.pos_of_ne_zero hf0, hdvd, ?_, fun g hg hdet => hNΓg _ (hq' g hg hdet),
      fun g hgΓ' => ?_⟩
    · rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      exact hQ1
    obtain ⟨y, hy, z, hz, e⟩ := Subgroup.mem_sup_of_normal_right.1 (hN2 ⟨g, hgΓ', rfl⟩)
    have hzi := Subgroup.inv_mem _ hz
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hzi
    obtain ⟨a, ha⟩ := hzi
    refine ⟨a, ?_⟩
    have hyy : ∀ i j, y.val i j ^ p ^ ff = y.val i j := by
      intro i j
      have h1 : F' y = y := hy
      have h3 := congrFun (congrFun ((hK y).symm.trans (congrArg Units.val h1)) i) j
      simpa using h3
    have e2 : X * g * X⁻¹ = y * z := e.symm
    have e3 : a • (X * g * X⁻¹) = y := by
      apply Units.ext
      have e4 : (a • (X * g * X⁻¹)).val = (X * g * X⁻¹).val * (z⁻¹).val := by
        rw [← ha]
        ext i j
        simp [Units.smul_def, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]
      rw [e4, ← Units.val_mul, e2]
      simp
    intro i j
    rw [e3]
    exact hyy i j
  · push Not at hmono
    obtain ⟨σ, hσ⟩ := hmono φ hφΓ
    rcases PerfectSubgroupSoluble.mono_case hn Γ Γg hgΓ hnorm hmono hφΓ hσ
      (PerfectSubgroupSoluble.shift hn ht hu hζ hx hσ hφx) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end DworkFamily.F
end
end
