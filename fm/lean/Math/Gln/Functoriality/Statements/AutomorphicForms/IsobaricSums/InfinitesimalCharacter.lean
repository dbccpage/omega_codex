import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.TransferStatements
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.EquivariantMaps
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
section
open Matrix Complex
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory.InfinitesimalCharacterTransfer
section ops
variable {H : Type} [Group H] (V W V₁ : Submodule ℂ (H → ℂ)) (T : (H → ℂ) →ₗ[ℂ] (H → ℂ))
def Good (D : (H → ℂ) → (H → ℂ)) : Prop := (∀ φ ∈ V, D φ ∈ V) ∧ (∀ φ ∈ W, D φ ∈ W) ∧ (∀ f ∈ V₁, D f ∈ V₁) ∧
  (∀ a ∈ V, ∀ b ∈ V, D (a - b) = D a - D b) ∧ ∀ f ∈ V₁, T (D f) - D (T f) ∈ W
variable {V W V₁ T}
theorem good_zero : Good V W V₁ T fun _ => 0 :=
  ⟨fun _ _ => V.zero_mem, fun _ _ => W.zero_mem, fun _ _ => V₁.zero_mem, fun _ _ _ _ => (sub_zero _).symm,
    fun _ _ => by simp⟩
theorem good_id : Good V W V₁ T fun f => f :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ _ _ => rfl, fun _ _ => by simp⟩
theorem good_add {D₁ D₂ : (H → ℂ) → (H → ℂ)} (h₁ : Good V W V₁ T D₁) (h₂ : Good V W V₁ T D₂) :
    Good V W V₁ T fun f => D₁ f + D₂ f := by
  refine ⟨fun φ h => V.add_mem (h₁.1 φ h) (h₂.1 φ h), fun φ h => W.add_mem (h₁.2.1 φ h) (h₂.2.1 φ h),
    fun φ h => V₁.add_mem (h₁.2.2.1 φ h) (h₂.2.2.1 φ h), fun a ha b hb => ?_, fun f hf => ?_⟩
  · beta_reduce; rw [h₁.2.2.2.1 a ha b hb, h₂.2.2.2.1 a ha b hb]; abel
  · beta_reduce
    have := W.add_mem (h₁.2.2.2.2 f hf) (h₂.2.2.2.2 f hf)
    rw [map_add]; convert this using 1; abel
theorem good_smul (c : ℂ) {D : (H → ℂ) → (H → ℂ)} (h : Good V W V₁ T D) : Good V W V₁ T fun f => c • D f := by
  refine ⟨fun φ hφ => V.smul_mem c (h.1 φ hφ), fun φ hφ => W.smul_mem c (h.2.1 φ hφ),
    fun φ hφ => V₁.smul_mem c (h.2.2.1 φ hφ), fun a ha b hb => ?_, fun f hf => ?_⟩
  · beta_reduce; rw [h.2.2.2.1 a ha b hb, smul_sub]
  · beta_reduce
    have := W.smul_mem c (h.2.2.2.2 f hf)
    rw [map_smul]; rwa [smul_sub] at this
theorem good_comp (hWV : W ≤ V) (hTV : ∀ f ∈ V₁, T f ∈ V) {D₁ D₂ : (H → ℂ) → (H → ℂ)} (h₁ : Good V W V₁ T D₁)
    (h₂ : Good V W V₁ T D₂) : Good V W V₁ T fun f => D₁ (D₂ f) := by
  refine ⟨fun φ h => h₁.1 _ (h₂.1 φ h), fun φ h => h₁.2.1 _ (h₂.2.1 φ h), fun φ h => h₁.2.2.1 _ (h₂.2.2.1 φ h),
    fun a ha b hb => ?_, fun f hf => ?_⟩
  · beta_reduce; rw [h₂.2.2.2.1 a ha b hb, h₁.2.2.2.1 _ (h₂.1 a ha) _ (h₂.1 b hb)]
  · beta_reduce
    have g1 := h₂.2.2.1 f hf
    have A := h₁.2.2.2.2 _ g1
    have B := h₂.2.2.2.2 f hf
    have hB : D₁ (T (D₂ f)) - D₁ (D₂ (T f)) ∈ W := by
      rw [← h₁.2.2.2.1 _ (hTV _ g1) _ (h₂.1 _ (hTV f hf))]
      exact h₁.2.1 _ B
    have := W.add_mem A hB
    convert this using 1; abel
theorem good_sum {ι : Type} (s : Finset ι) {D : ι → (H → ℂ) → (H → ℂ)} (h : ∀ i, Good V W V₁ T (D i)) :
    Good V W V₁ T fun f => ∑ i ∈ s, D i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (good_zero (V := V) (W := W) (V₁ := V₁) (T := T))
  | insert a s ha ih =>
    have := good_add (h a) ih
    simpa [Finset.sum_insert ha] using this
theorem good_foldr (hWV : W ≤ V) (hTV : ∀ f ∈ V₁, T f ∈ V) {ι : Type} {S : ι → (H → ℂ) → (H → ℂ)}
    (h : ∀ b, Good V W V₁ T (S b)) (L : List ι) : Good V W V₁ T fun φ => L.foldr (fun b f => S b f) φ := by
  induction L with
  | nil => exact good_id
  | cons b L ih => exact good_comp hWV hTV (h b) ih
end ops
section cap
variable {H : Type} [Group H] {V W V₁ : Submodule ℂ (H → ℂ)} {T : (H → ℂ) →ₗ[ℂ] (H → ℂ)} {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def LieActionCompatible (V W V₁ : Submodule ℂ (H → ℂ)) (T : (H → ℂ) →ₗ[ℂ] (H → ℂ)) (j : GL (Fin n) 𝕜 →* H) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) 𝕜, (∀ φ ∈ V, RamanujanSelberg.lie j X φ ∈ V) ∧ (∀ φ ∈ W, RamanujanSelberg.lie j X φ ∈ W) ∧
    (∀ f ∈ V₁, RamanujanSelberg.lie j X f ∈ V₁) ∧
    (∀ a ∈ V, ∀ g, DifferentiableAt ℝ (fun t : ℝ => a (g * j (Matrix.isUnit_exp ((t : 𝕜) • X)).unit)) 0) ∧
    ∀ f ∈ V₁, T (RamanujanSelberg.lie j X f) - RamanujanSelberg.lie j X (T f) ∈ W
theorem good_lie {j : GL (Fin n) 𝕜 →* H} (h : LieActionCompatible V W V₁ T j) (X : Matrix (Fin n) (Fin n) 𝕜) :
    Good V W V₁ T (RamanujanSelberg.lie j X) := by
  obtain ⟨h1, h2, h3, hd, hc⟩ := h X
  refine ⟨h1, h2, h3, fun a ha b hb => ?_, hc⟩
  funext g
  simp only [RamanujanSelberg.lie, Pi.sub_apply]
  exact deriv_fun_sub (hd a ha g) (hd b hb g)
theorem good_elementaryDeriv_of_lieActionCompatible {j : GL (Fin n) 𝕜 →* H} (h : LieActionCompatible V W V₁ T j) (a b : Fin n) :
    Good V W V₁ T (RamanujanSelberg.elementaryLieDerivative j a b) := by
  have e : RamanujanSelberg.elementaryLieDerivative j a b = fun f => ((1 : ℂ) / (Module.finrank ℝ 𝕜 : ℂ)) • RamanujanSelberg.lie j (single a b 1) f +
      (-I / (Module.finrank ℝ 𝕜 : ℂ)) • RamanujanSelberg.lie j (single a b RCLike.I) f := by
    funext f g
    simp only [RamanujanSelberg.elementaryLieDerivative, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact good_add (good_smul _ (good_lie h _)) (good_smul _ (good_lie h _))
theorem good_cap (hWV : W ≤ V) (hTV : ∀ f ∈ V₁, T f ∈ V) {j : GL (Fin n) 𝕜 →* H} (h : LieActionCompatible V W V₁ T j) (u : ℂ) :
    Good V W V₁ T (RamanujanSelberg.capelli j u) := by
  have e : RamanujanSelberg.capelli j u = fun φ => ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) • (List.finRange n).foldr
      (fun b f => fun x => RamanujanSelberg.elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) φ := by
    funext φ g
    simp only [RamanujanSelberg.capelli, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  refine good_sum _ fun σ => good_smul _ (good_foldr hWV hTV (fun b => ?_) _)
  convert good_add (good_elementaryDeriv_of_lieActionCompatible h (σ b) b)
    (good_smul (if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) else 0) good_id) using 1
  funext f x
  split_ifs <;> simp
end cap
theorem multiset_eq_of_prod_add_eq {l l' : Multiset ℂ} (h : ∀ u : ℂ, (l.map (u + ·)).prod = (l'.map (u + ·)).prod) : l = l' := by
  have key : ∀ (s : Multiset ℂ) (u : ℂ), Polynomial.eval u ((s.map Neg.neg).map fun a => Polynomial.X - Polynomial.C a).prod =
      (s.map (u + ·)).prod := fun s u => by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  have hp : ((l.map Neg.neg).map fun a => Polynomial.X - Polynomial.C a).prod =
      ((l'.map Neg.neg).map fun a => Polynomial.X - Polynomial.C a).prod := by
    apply Polynomial.funext
    intro u
    rw [key, key, h]
  have := congrArg Polynomial.roots hp
  rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this
  exact Multiset.map_injective neg_injective this
end IsobaricSumTheory.InfinitesimalCharacterTransfer
end
end
section
open NumberField Matrix Complex
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory.InfinitesimalCharacterTransfer
variable {F : Type} [Field F] [NumberField F]
theorem along {N : ℕ} {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin N) 𝕜 →* RamanujanSelberg.G F N) (P : AutomorphicRepresentation.Rep F N)
    (V₁ : Submodule ℂ (AutomorphicRepresentation.AdelicFunction F N)) (T : AutomorphicRepresentation.AdelicFunction F N →ₗ[ℂ] AutomorphicRepresentation.AdelicFunction F N) (hTV : V₁.map T ⊔ P.W = P.V)
    (hL : LieActionCompatible P.V P.W V₁ T j) (L : Multiset ℂ) (hc : L.card = N)
    (hcap : ∀ f ∈ V₁, ∀ u g, RamanujanSelberg.capelli j u f g = (L.map (u + ·)).prod * f g) : IsobaricSumTheory.InfAlong P j L := by
  refine ⟨hc, fun u φ hφ => ?_⟩
  have hWV : P.W ≤ P.V := hTV ▸ le_sup_right
  have hTm : ∀ f ∈ V₁, T f ∈ P.V := fun f hf => hTV ▸ Submodule.mem_sup_left (Submodule.mem_map_of_mem hf)
  have G := good_cap hWV hTm hL u
  rw [← hTV] at hφ
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 hφ
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 hy
  have e1 : RamanujanSelberg.capelli j u f = (L.map (u + ·)).prod • f := funext fun g => by
    rw [Pi.smul_apply, smul_eq_mul, hcap f hf u g]
  have hadd : RamanujanSelberg.capelli j u (T f + w) = RamanujanSelberg.capelli j u (T f) + RamanujanSelberg.capelli j u w := by
    have := G.2.2.2.1 (T f + w) (P.V.add_mem (hTm f hf) (hWV hw)) w (hWV hw)
    rw [add_sub_cancel_right] at this
    rw [this]; abel
  have A := G.2.2.2.2 f hf
  rw [e1, map_smul] at A
  have B := G.2.1 w hw
  have C := P.W.smul_mem (L.map (u + ·)).prod hw
  convert P.W.sub_mem (P.W.sub_mem B C) A using 1
  rw [hadd, smul_add]; abel
theorem core (h0 : AutomorphicRepComparison.E0) (h1 : AutomorphicRepComparison.E1) (h3 : AutomorphicRepComparison.E3) (hD : AutomorphicRepComparison.DnR) (hO : AutomorphicRepComparison.FiniteVectorModuleTransfer) (hC : IsobaricSumTheory.InducedInfinitesimalCharacter)
    {𝕜 : Type} [RCLike 𝕜] (jn : ∀ n, GL (Fin n) 𝕜 →* RamanujanSelberg.G F n) (τ : F →+* ℂ)
    (hA : ∀ n (Q : ∀ (𝕜' : Type) [RCLike 𝕜'], (GL (Fin n) 𝕜' →* RamanujanSelberg.G F n) → Prop), AutomorphicRepresentation.AtInf Q → Q 𝕜 (jn n))
    (hI : ∀ n (φ : AutomorphicRepresentation.AdelicFunction F n) L, RamanujanSelberg.HasInfinitesimalCharacter τ φ L → RamanujanSelberg.InfAt (jn n) φ L)
    {r : ℕ} {m : Fin r → ℕ} (σ : ∀ i, AutomorphicRepresentation.Rep F (m i)) (P : AutomorphicRepresentation.Rep F (∑ i, m i)) (hσ : ∀ i, (σ i).Cuspidal)
    (hP : P.Constituent σ) (l : Fin r → Multiset ℂ) (hl : ∀ i, IsobaricSumTheory.InfAlong (σ i) (jn (m i)) (l i)) :
    IsobaricSumTheory.InfAlong P (jn _) (∑ i, l i) := by
  choose e he using RamanujanSelberg.exists_adelicModelComparison F
  have hm : ∀ i, 0 < m i := fun i => (hσ i).1
  have hπ : ∀ i, ∃ π, AutomorphicRepComparison.IsFiniteVectorModuleOf (e (m i)) (σ i) π := fun i => hD F (m i) (e _) (he _) (σ i) (hσ i)
  choose π hπ using hπ
  have hOf := fun i => hO F (m i) (e _) (he _) (hm i) (σ i) (π i) (hπ i)
  have hind : ∀ f : AutomorphicRepComparison.Fa F (∑ i, m i), AutomorphicRepresentation.InInd σ (f ∘ e _) ↔ AutomorphicRepComparison.InIndI π f :=
    h3 h0 h1 F r m e he σ π fun i => (hOf i).2.1
  have hl' : ∀ i, l i = (π i).inf τ := fun i => by
    have hne : (σ i).V ≠ ⊥ := by
      intro h
      have := (σ i).irr.2.2.1
      rw [h] at this
      exact not_lt_bot this
    obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hφ' : φ ∈ ((σ i).V : Set (AutomorphicRepresentation.AdelicFunction F (m i))) := hφ
    rw [(hOf i).2.1] at hφ'
    obtain ⟨ψ, hψ, rfl⟩ := hφ'
    have hinf := (RamanujanSelberg.infE RamanujanSelberg.isoB F (m i) (e _) ψ τ _ (he _)).2 (RamanujanSelberg.fin_inf F (m i) (π i) ψ hψ τ)
    have hat := hI _ _ _ hinf
    obtain ⟨g, hg⟩ := Function.ne_iff.1 hφ0
    apply multiset_eq_of_prod_add_eq
    intro u
    have h1 := (hl i).2 u _ hφ
    rw [(hσ i).2.1, Submodule.mem_bot, sub_eq_zero] at h1
    have h2 := hat.2.2 u g
    have h3 := congrFun h1 g
    rw [Pi.smul_apply, smul_eq_mul] at h3
    exact mul_right_cancel₀ hg (h3.symm.trans h2)
  obtain ⟨V₀, V₁, hI1, hInd, T, hTV, hT⟩ := hP
  have hcap : ∀ f ∈ V₁, ∀ u g, RamanujanSelberg.capelli (jn _) u f g = ((∑ i, l i).map (u + ·)).prod * f g := by
    intro f hf u g
    have ef : ((f ∘ (e (∑ i, m i)).symm) ∘ e _) = f := funext fun x => by simp
    have hf' : AutomorphicRepComparison.InIndI π (f ∘ (e (∑ i, m i)).symm) := (hind _).1 (by rw [ef]; exact hInd f hf)
    have hA' := hC F r m π hm _ hf' τ
    have hinf := (RamanujanSelberg.infE RamanujanSelberg.isoB F _ (e _) _ τ _ (he _)).2 hA'
    have hat := hI _ _ _ hinf
    have ef' : (fun x => (f ∘ (e (∑ i, m i)).symm) (e _ x)) = f := ef
    rw [ef'] at hat
    have hs : ∑ i, l i = ∑ i, (π i).inf τ := Finset.sum_congr rfl fun i _ => hl' i
    rw [hs]
    exact hat.2.2 u g
  have hL : LieActionCompatible P.V P.W V₁ T (jn _) := by
    intro X
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hAt⟩ := h0 F _ (e (∑ i, m i)) (he _)
    refine ⟨fun φ hφ => hA _ _ (P.irr.2.1 φ hφ).1 X, fun φ hφ => hA _ _ (P.irr.1 φ hφ).1 X,
      fun φ hφ => hA _ _ (hI1.2.1 φ hφ).1 X, fun a ha g => ?_, fun f hf => hA _ _ (hT f hf).2.1 X⟩
    have hfin : AutomorphicRepComparison.Fin' (a ∘ (e (∑ i, m i)).symm) := by
      refine ((h1 h0 F _ (e _) (he _) _).1).1 ?_
      have ea : (a ∘ (e (∑ i, m i)).symm) ∘ e _ = a := funext fun x => by simp
      rw [ea]
      exact (P.aut a ha).toSmFin
    have hd := hA _ _ ((hAt _).2 (AutomorphicRepComparison.End.differentiableAt_exp_of_smooth hfin.sm)) X (e _ g)
    have eq : (fun t : ℝ => a (g * jn _ (Matrix.isUnit_exp ((t : 𝕜) • X)).unit)) =
        fun t : ℝ => (a ∘ (e (∑ i, m i)).symm) (e _ g * ((e _).toMulEquiv.toMonoidHom.comp (jn _)) (AutomorphicRepresentationsGL.matrixExpGL X t)) := by
      funext t
      simp only [Function.comp_apply, MonoidHom.comp_apply]
      refine congrArg a ?_
      have : (e (∑ i, m i)) g * (e (∑ i, m i)).toMonoidHom ((jn (∑ i, m i)) (AutomorphicRepresentationsGL.matrixExpGL X t)) =
          (e (∑ i, m i)) (g * jn _ (AutomorphicRepresentationsGL.matrixExpGL X t)) := (map_mul (e _) _ _).symm
      rw [this, ContinuousMulEquiv.symm_apply_apply]
      rfl
    rw [eq]
    exact hd
  refine along (jn _) P V₁ T hTV hL _ ?_ hcap
  rw [Multiset.card_sum]
  exact Finset.sum_congr rfl fun i _ => (hl i).1
theorem main_aux : IsobaricSumTheory.InfinitesimalCharacterTransfer := by
  intro h0 h1 h2 h3 hD hO hS hC F _ _ r m σ P hσ hP τ l hl
  exact ⟨fun e' => core h0 h1 h3 hD hO hC (fun n => RamanujanSelberg.infinitePlaceEmbedding (n := n) _ e') τ (fun n Q hQ => (hQ _).1 e')
      (fun n φ L h => h.1 e') σ P hσ hP l fun i => (hl i).1 e',
    fun e' hc hτ => core h0 h1 h3 hD hO hC (fun n => RamanujanSelberg.infinitePlaceEmbedding (n := n) _ e') τ (fun n Q hQ => (hQ _).2 e' hc)
      (fun n φ L h => h.2 e' hc hτ) σ P hσ hP l fun i => (hl i).2 e' hc hτ⟩
end IsobaricSumTheory.InfinitesimalCharacterTransfer
namespace IsobaricSumTheory
theorem infinitesimal_character_holds : InfinitesimalCharacterTransfer := InfinitesimalCharacterTransfer.main_aux
end IsobaricSumTheory
end
end
