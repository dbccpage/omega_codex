import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AnalyticStatements
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

namespace AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
open Module Polynomial
noncomputable section

theorem char_ker {F G V : Type} [Field F] [IsAlgClosed F] [CharZero F] [Group G] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : G →* Module.End F V) (N d : ℕ) (hN : 0 < N)
    (hc : ∀ u v : G, Commute (ρ u) (ρ v)) (hp : ∀ u : G, ρ u ^ N = 1) (hd : finrank F V ≤ d) :
    ρ.toHomUnits.ker.index ≠ 0 ∧ ρ.toHomUnits.ker.index ≤ N ^ d := by
  classical
  have hss : ∀ u, (ρ u).IsFinitelySemisimple := fun u =>
    (Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (X_pow_sub_one_separable_iff.2 (Nat.cast_ne_zero.2 hN.ne')).squarefree (by simp [hp u])).isFinitelySemisimple
  let E : (G → F) → Submodule F V := fun χ => ⨅ u, (ρ u).maxGenEigenspace (χ u)
  have htop : ⨆ χ, E χ = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute (fun u => ρ u)
      (fun u v _ => hc u v) fun u => Module.End.iSup_maxGenEigenspace_eq_top _
  have hind : iSupIndep E := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun u => ρ u)
    fun u v φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hc v u) φ
  have hE : ∀ χ, ∀ x ∈ E χ, ∀ u, ρ u x = χ u • x := fun χ x hx u => by
    have := (Submodule.mem_iInf _).1 hx u
    rw [(hss u).maxGenEigenspace_eq_eigenspace] at this
    exact Module.End.mem_eigenspace_iff.1 this
  let _ : Fintype {χ // E χ ≠ ⊥} := hind.fintypeNeBotOfFiniteDimensional
  have hcard : Fintype.card {χ // E χ ≠ ⊥} ≤ d := hind.subtype_ne_bot_le_finrank.trans hd
  have hroot : ∀ (χ : {χ // E χ ≠ ⊥}) (u : G), χ.1 u ∈ nthRootsFinset N (1 : F) := fun χ u => by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 χ.2
    rw [mem_nthRootsFinset hN]
    have h1 : ∀ n : ℕ, (ρ u ^ n) x = χ.1 u ^ n • x := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hE _ x hx, smul_smul, pow_succ]
    have h2 := h1 N
    rw [hp u, Module.End.one_apply] at h2
    exact smul_left_injective F hx0 (h2.symm.trans (one_smul F x).symm)
  let φ : G ⧸ ρ.toHomUnits.ker → {χ // E χ ≠ ⊥} → nthRootsFinset N (1 : F) :=
    fun g χ => ⟨χ.1 g.out, hroot χ _⟩
  have hφ : Function.Injective φ := by
    intro g g' hg
    have e : ρ g.out = ρ g'.out := by
      refine LinearMap.ext fun x => ?_
      have hx : x ∈ ⨆ χ, E χ := htop ▸ Submodule.mem_top
      refine Submodule.iSup_induction E (motive := fun x => ρ g.out x = ρ g'.out x) hx (fun χ x hx => ?_) (by simp)
        fun x y hx hy => by simp only [map_add, hx, hy]
      by_cases h0 : E χ = ⊥
      · rw [h0, Submodule.mem_bot] at hx; simp [hx]
      · have := congrArg Subtype.val (congrFun hg ⟨χ, h0⟩)
        rw [hE χ x hx, hE χ x hx]
        exact congrArg (· • x) this
    rw [← QuotientGroup.out_eq' g, ← QuotientGroup.out_eq' g', QuotientGroup.eq, MonoidHom.mem_ker, map_mul, map_inv,
      inv_mul_eq_one]
    exact Units.ext e
  have hfin : Finite (G ⧸ ρ.toHomUnits.ker) := Finite.of_injective φ hφ
  refine ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective φ hφ).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe]
  have h3 : (nthRootsFinset N (1 : F)).card ≤ N := (Multiset.toFinset_card_le _).trans (card_nthRoots N 1)
  exact (Nat.pow_le_pow_left h3 _).trans (Nat.pow_le_pow_right hN hcard)

theorem finiteExponentCharacterDecomposition_holds₂ (p : ℕ) [Fact p.Prime] : FiniteExponentCharacterDecomposition p := by
  intro G W _ _ _ _ r M k K hM hcomm hpow hK hdim
  let ρ : G →* Module.End ℂ_[p] (W ⧸ K) :=
    { toFun := fun u => K.mapQ K (r u) fun w hw => hK u w hw
      map_one' := by ext w; simp
      map_mul' := fun u v => by ext w; simp }
  have hρ : ∀ u w, ρ u (K.mkQ w) = K.mkQ (r u w) := fun _ _ => rfl
  have h1 : ∀ m ∈ M, ρ m = 1 := fun m hm => by
    ext w
    simpa [hM m hm] using hρ m w
  have hq := K.finrank_quotient_add_finrank
  obtain ⟨a, b⟩ := char_ker ρ (p ^ k) 3 (pow_pos (Fact.out : p.Prime).pos k) (fun u v => by
      have : u * v = (u * v * u⁻¹ * v⁻¹) * (v * u) := by group
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, this, map_mul, h1 _ (hcomm u v), one_mul])
    (fun u => by rw [← map_pow, h1 _ (hpow u)]) (by omega)
  refine ⟨ρ.toHomUnits.ker, fun m hm => Units.ext (h1 m hm), a, by rwa [mul_comm, pow_mul], fun u hu w => ?_⟩
  have e : ρ u = 1 := congrArg Units.val (MonoidHom.mem_ker.1 hu)
  have := hρ u w
  rw [e] at this
  exact (Submodule.Quotient.eq K).1 this.symm

end
end AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
