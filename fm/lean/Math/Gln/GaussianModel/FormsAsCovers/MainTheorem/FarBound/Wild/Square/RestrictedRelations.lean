import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ProductLengths

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Diagonal Diagonal.Seeds Model
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd spare)

variable {P R N N' F ι : Type} [Divisors P] [OpField F] {d : ℕ} {X : Model P d} [Ring R] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']

local notation "𝚽" => UltraPower X.F tripleUltrafilter

theorem exists_onEven (A : Site ↪ Site) : ∃ J : Site ↪ Site, (∀ t, J (even t) = even (A t)) ∧ ∀ t, J (odd t) = odd t :=
  ⟨TestsBoundedBy.halves.symm.toEmbedding.trans ((A.sumMap (.refl _)).trans TestsBoundedBy.halves.toEmbedding),
    fun t => congrArg (TestsBoundedBy.halves <| Sum.map A id ·) (TestsBoundedBy.halves.symm_apply_apply (.inl t)),
    fun t => congrArg (TestsBoundedBy.halves <| Sum.map A id ·) (TestsBoundedBy.halves.symm_apply_apply (.inr t))⟩

def aside : Site ↪ Site := (exists_onEven (exists_onEven odd).choose).choose

@[simp] theorem aside_spec (t) : aside (even (even t)) = even (even (odd t)) ∧ aside (even (odd t)) = even (odd t) ∧ aside (odd t) = odd t := by
  simp only [aside, (exists_onEven _).choose_spec, and_self]

theorem aside_ev (a : F) : moveHom aside (ev (ev a)) = ev (ev (od a)) := by
  change move aside (move even (move even a)) = move even (move even (move odd a))
  simp only [move_move']
  exact congrArg (move · a) (DFunLike.ext _ _ (by simp))

namespace Loom

variable (S : Loom X) [Module (UltraPower X.F tripleUltrafilter) N] [SMulCommClass (UltraPower X.F tripleUltrafilter) R N] [Module (UltraPower X.F tripleUltrafilter) N']
  [SMulCommClass (UltraPower X.F tripleUltrafilter) R N'] (G : Gauge R)

theorem exists_aside [Finite ι] (s : ι → X.self.Fn) (v : ι → S.gens) (ψ : S.U →ₗ[𝚽ᵐᵒᵖ] 𝚽) :
    ∃ χ : S.U →ₗ[𝚽ᵐᵒᵖ] 𝚽, ∀ i, χ (S.x (od (s i)) • (v i).1) = moveHom aside (ψ (S.x (s i) • (v i).1)) := by
  obtain ⟨⟨A, a, l⟩, B, b, k⟩ := And.intro (exists_lies s) (exists_lies fun i => ψ (S.x (s i) • (v i).1))
  obtain ⟨γ, e⟩ := Site.exists_extend (a.union (b.preimage (even.trans even).injective)) odd.injective.injOn
  obtain ⟨τ, left, right, fix⟩ := S.turn γ⁻¹
  refine ⟨⟨⟨fun u => spare (spare γ) • ψ (τ u), by simp⟩, fun c u => by simpa [smul_mul'] using congr(spare (spare γ) • ψ $(right c.unop u))⟩, fun i => ?_⟩
  change spare (spare γ) • ψ (τ _) = _
  rw [left, fix _ (v i).2, ← map_smul S.x, show od (s i) = _ from move_eq odd (l.apply i) fun t m => e t (.inl m), inv_smul_smul]
  refine (move_eq aside (k.apply i) fun t m => ?_).symm
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t
  · obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t
    exacts [by simp [e t (.inr m)], by simp]
  · simp

variable {A : Type} [AddCommGroup A] [Module R A] (mul : S.U →+ N →ₗ[R] A)

def total (f : X.self.Fn → X.self.Fn) : (X.self.Fn × S.gens →₀ N) →ₗ[R] A := Finsupp.lsum ℕ fun p => mul (S.x (f p.1) • p.2.1)

variable {mul} (exact : ∀ ψ : S.U →ₗ[(UltraPower X.F tripleUltrafilter)ᵐᵒᵖ] UltraPower X.F tripleUltrafilter, ∃ val : A →ₗ[R] N, ∀ u ξ, val (mul u ξ) = ψ u • ξ)
  (f : N' ≃ₗ[R] N) (eq : ∀ (φ : UltraPower X.F tripleUltrafilter) ξ, f (φ • ξ) = moveHom aside φ • f ξ)
include exact eq
omit [SMulCommClass (UltraPower X.F tripleUltrafilter) R N]

theorem gauge_total (U V : Submodule R (X.self.Fn × S.gens →₀ N')) : letI g := S.total mul od ∘ₗ Finsupp.mapRange.linearMap f.toLinearMap
    G (U.map (S.total (S.product R N').mul id)) (V.map (S.total (S.product R N').mul id)) ≤ G (U.map g) (V.map g) := by
  rw [G.map_map, G.map_map]
  refine G.anti_right (sup_le_sup_left (fun w (e : _ = _) => AddMonoidHom.ext fun ψ => f.injective ?_) _)
  obtain ⟨χ, k⟩ := S.exists_aside (fun p : w.support => p.1.1) (·.1.2) ψ
  obtain ⟨val, same⟩ := exact χ
  rw [LinearMap.comp_apply, total, Finsupp.lsum_apply, Finsupp.mapRange.linearMap_apply, Finsupp.sum_mapRange_index (by simp)] at e
  refine (congrArg f (AddMonoidHom.finsetSum_apply ..)).trans (.trans ?_ ((congrArg val e).trans (val.map_zero.trans f.map_zero.symm)))
  rw [Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun p m => (eq ..).trans ((same ..).trans (congrArg (· • _) (k ⟨p, m⟩))).symm

theorem gauge_aside {J : Type} [Fintype ι] {s : ι → J → X.self.Fn} (u : J → S.gens) (a : ι → Module.End R N') (W Y : Submodule R N') (D) :
    G (⨆ l, W.map (∑ i, (S.product R N').mul (S.x (s i l) • (u l).1) ∘ₗ a i)) ((S.product R N').prod (S.lat D) Y) ≤
      G (⨆ l, W.map (∑ i, mul (S.x (od (s i l)) • (u l).1) ∘ₗ f.toLinearMap ∘ₗ a i))
        (⨆ t ∈ X.self.secs D, ⨆ v ∈ S.gens, Y.map (mul (S.x (od t) • v) ∘ₗ f.toLinearMap)) := by
  have := S.gauge_total G exact f eq (⨆ l, W.map (∑ i, Finsupp.lsingle (s i l, u l) ∘ₗ a i)) (⨆ t ∈ X.self.secs D, ⨆ v, ⨆ m : v ∈ S.gens, Y.map (Finsupp.lsingle (t, ⟨v, m⟩)))
  simp only [Submodule.map_iSup, ← Submodule.map_comp] at this
  rw [Pairing.Product.prod, lat, iSup_image2]
  refine le_of_eq_of_le (congrArg₂ _ (iSup_congr fun _ => congrArg W.map ?_) (iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => congrArg Y.map ?_))
    (this.trans_eq (congrArg₂ _ (iSup_congr fun _ => congrArg W.map ?_) (iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => congrArg Y.map ?_))) <;>
  exact LinearMap.ext fun _ => by simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]; simp [total]

end Loom

end FormsAsCovers.Summit.Far.Halves
