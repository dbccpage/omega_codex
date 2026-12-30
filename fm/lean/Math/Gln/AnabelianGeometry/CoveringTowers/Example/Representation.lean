import Gln.AnabelianGeometry.CoveringTowers.Example.Definitions
import Gln.AnabelianGeometry.CoveringTowers.Surface.Example

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Example

open Matrix Function SurfaceGroup Tower.Profinite

theorem exists_eq_smul_of_similitude {l F : Type} [Fintype l] [DecidableEq l] [Field F]
    {v a : l ⊕ l → F} {m : F} (hv : v ≠ 0) (ha : a ≠ 0) (hva : v ⬝ᵥ a = 0)
    (h : (1 + vecMulVec v a) * J l F * (1 + vecMulVec v a)ᵀ = m • J l F) :
    ∃ c : F, a = c • J l F *ᵥ v := by
  have alternating : a ⬝ᵥ J l F *ᵥ a = 0 := by
    simp [J, fromBlocks_mulVec, dotProduct, neg_mulVec, mul_comm]
  have square : J l F *ᵥ J l F *ᵥ a = -a := by simp [J_squared, neg_mulVec]
  have apply (u w x : l ⊕ l → F) : (1 + vecMulVec u w) *ᵥ x = x + (w ⬝ᵥ x) • u := by
    simp [add_mulVec, vecMulVec_mulVec]
  have key (x) : J l F *ᵥ x + (v ⬝ᵥ x) • J l F *ᵥ a + (a ⬝ᵥ J l F *ᵥ x) • v = m • J l F *ᵥ x := by
    have := congrArg (· *ᵥ x) h
    simp only [← mulVec_mulVec, transpose_add, transpose_one, transpose_vecMulVec, apply] at this
    simpa [mulVec_add, mulVec_smul, alternating, smul_mulVec] using this
  obtain rfl : 1 = m := smul_left_injective F (m := J l F *ᵥ a) (fun e => ha (by simpa [e] using square))
    (by simpa [hva, alternating] using key a)
  obtain ⟨i, hi : v i ≠ 0⟩ := ne_iff.1 hv
  obtain ⟨x, hx⟩ : ∃ x, v ⬝ᵥ x = 1 := ⟨Pi.single i (v i)⁻¹, by simp [hi]⟩
  have e : J l F *ᵥ a + (a ⬝ᵥ J l F *ᵥ x) • v = 0 := by simpa [hx, add_assoc] using key x
  refine ⟨a ⬝ᵥ J l F *ᵥ x, neg_add_eq_zero.1 ?_⟩
  rw [← square, ← mulVec_smul, ← mulVec_add, e, mulVec_zero]

variable {p g n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}}

theorem IsHomologyMod.exists_linearEquiv {Δ : Type} [Group Δ] [TopologicalSpace Δ]
    {h : Δ →ₜ* Multiplicative (Fin n → ZMod p)} (H : IsHomologyMod h) (i : SurfaceGroup p g ≃ₜ* Δ) :
    ∃ L : (Fin g ⊕ Fin g → ZMod p) ≃ₗ[ZMod p] Fin n → ZMod p,
      ∀ x, L (PadicInt.toZMod ∘ (abelianize p g x).toAdd) = (h (i x)).toAdd := by
  have continuous : Continuous (PadicInt.toZMod (p := p)) := by
    refine continuous_of_continuousAt_zero _ (Filter.EventuallyEq.continuousAt (y := 0) ?_)
    filter_upwards [Metric.ball_mem_nhds (0 : ℤ_[p]) one_pos] with x hx
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
    exact PadicInt.mem_nonunits.2 (by simpa using hx)
  let b (x) := PadicInt.toZMod ∘ (abelianize p g x).toAdd
  have hb : Surjective b := (ZMod.ringHom_surjective _).comp_left.comp (abelianize_surjective p g)
  have add (x y) : b (x * y) = b x + b y := funext fun _ => by simp [b]
  have hc : Continuous b := continuous_pi fun j => continuous.comp <|
    (continuous_apply j).comp (continuous_toAdd.comp (map_continuous _))
  let L := Fintype.linearCombination (ZMod p) fun j => (h (i (gen p g j))).toAdd
  let f : SurfaceGroup p g →ₜ* Multiplicative (Fin n → ZMod p) :=
    ⟨.mk' (fun x => .ofAdd (L (b x))) (by simp [add]),
      continuous_ofAdd.comp ((continuous_of_discreteTopology (f := L)).comp hc)⟩
  have hL : ∀ x, L (b x) = (h (i x)).toAdd :=
    DFunLike.congr_fun <| hom_ext (f := f) (f' := h.comp i) fun j => by
      change L (b (gen p g j)) = (h (i (gen p g j))).toAdd
      simp [L, b, Fintype.linearCombination_apply, Pi.single_apply, -Fintype.sum_sum_type]
  refine ⟨.ofBijective L ⟨(injective_iff_map_eq_zero L).2 (hb.forall.2 fun x hx => funext fun j => ?_),
    (H.surjective.comp (EquivLike.surjective i)).forall.2 fun x => ⟨_, hL x⟩⟩, hL⟩
  have : b (i.symm (i x)) j = 0 := H.universal ⟨.mk' (fun y => .ofAdd (b (i.symm y) j)) (by simp [add]),
    continuous_ofAdd.comp ((continuous_apply j).comp (hc.comp i.symm.continuous))⟩ (i x)
    ((hL x).symm.trans hx)
  simpa using this

theorem HasVanishingCycles.eq_two_mul {Φ : Extension (SurfaceGroup p g) G}
    (H : HasVanishingCycles p n Φ.kernel) : n = 2 * g := by
  obtain ⟨h, H, -⟩ := H
  obtain ⟨L, -⟩ := H.exists_linearEquiv Φ.nonempty_equiv.some.symm
  simpa [two_mul] using L.finrank_eq.symm

theorem exists_similitudes (hg : 0 < g) (Φ : Extension (SurfaceGroup p g) G)
    (i : SurfaceGroup p g ≃ₜ* Φ.kernel) :
    ∃ (r : G →ₜ* Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p]) (m : G →ₜ* ℤ_[p]),
      (∀ γ, r γ * J (Fin g) ℤ_[p] * (r γ)ᵀ = m γ • J (Fin g) ℤ_[p]) ∧ ∀ e x,
        (abelianize p g (i.symm (MulAut.conjNormal e (i x)))).toAdd =
          r (Φ.proj e) *ᵥ (abelianize p g x).toAdd := by
  obtain ⟨ρ, hρ⟩ := exists_fullRepresentation (p := p) hg
  let c := ContinuousAut.conjugation i
  have inner : ∀ e : Φ.kernel, ρ.hom (c e) = 1 := (EquivLike.surjective i).forall.2 fun y =>
    hρ ▸ homologyMatrix_eq (by simp [c])
  have hker : Φ.kernel ≤ (ρ.hom.comp c).toMonoidHom.ker := fun e he => inner ⟨e, he⟩
  refine ⟨descend Φ.proj Φ.proj_surjective (ρ.hom.comp c) hker,
    descend Φ.proj Φ.proj_surjective (ρ.multiplier.comp c) fun e he => ?_,
    Φ.proj_surjective.forall.2 fun e => ?_, fun e x => ?_⟩
  · have := congrFun₂ (ρ.similitude (c e)) (.inr ⟨0, hg⟩) (.inl ⟨0, hg⟩)
    change ρ.multiplier (c e) = 1
    simpa [inner ⟨e, he⟩, J] using this.symm
  · rw [descend_apply, descend_apply]
    exact ρ.similitude _
  · rw [descend_apply, hρ]
    exact abelianize_aut_apply (c e) x

theorem HasVanishingCycles.exists_liesOver (full : FullImageStep) (hg : 2 ≤ g) (hp : 5 ≤ p)
    {Φ : Extension (SurfaceGroup p g) G} (H : HasVanishingCycles p n Φ.kernel) :
    ∃ ρ : FullRepresentation p g G, Φ.LiesOver ρ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by have := H.eq_two_mul; omega)
  obtain ⟨h, H, cycles⟩ := H
  have i : SurfaceGroup p g ≃ₜ* Φ.kernel := Φ.nonempty_equiv.some.symm
  obtain ⟨L, hL⟩ := H.exists_linearEquiv i
  obtain ⟨r, m, hm, hr⟩ := exists_similitudes (by omega) Φ i
  let v := Module.Basis.ofEquivFun L
  have hv (j) : L (v j) = Pi.single j 1 := by simp [v]
  have key (j) : (∀ k, k ≠ j → v k ⬝ᵥ J (Fin g) (ZMod p) *ᵥ v j ≠ 0) ∧ ∃ (γ : G) (c : ZMod p), c ≠ 0 ∧
      (r γ).map PadicInt.toZMod = 1 + c • vecMulVec (v j) (J (Fin g) (ZMod p) *ᵥ v j) := by
    obtain ⟨e, a, ha, he⟩ := cycles j
    obtain ⟨b, hb⟩ : ∃ b, ∀ w, b ⬝ᵥ w = a ⬝ᵥ L w :=
      ⟨a ᵥ* LinearMap.toMatrix' L.toLinearMap, fun w => by simp [← dotProduct_mulVec]⟩
    have hb₀ (k) : v k ⬝ᵥ b = 0 ↔ k = j := by simp [dotProduct_comm _ b, hb, hv, ha]
    obtain ⟨k, hk⟩ := exists_ne j
    have hne : b ≠ 0 := fun e => hk ((hb₀ k).1 (by simp [e]))
    have matrix : (r (Φ.proj e)).map PadicInt.toZMod = 1 + vecMulVec (v j) b := by
      have onto : Surjective fun x => PadicInt.toZMod ∘ (abelianize p g x).toAdd :=
        (ZMod.ringHom_surjective _).comp_left.comp (abelianize_surjective p g)
      refine mulVec_injective (funext (onto.forall.2 fun x => L.injective ?_))
      have reduce (w) : (r (Φ.proj e)).map PadicInt.toZMod *ᵥ (PadicInt.toZMod ∘ w) =
          PadicInt.toZMod ∘ (r (Φ.proj e) *ᵥ w) := funext fun _ => (RingHom.map_mulVec ..).symm
      rw [reduce, ← hr, hL, i.apply_symm_apply, he]
      simp [add_mulVec, vecMulVec_mulVec, hb, hL, hv, ← Pi.single_smul]
    have hJ : (J (Fin g) ℤ_[p]).map PadicInt.toZMod = J (Fin g) (ZMod p) := by simp
    obtain ⟨c, rfl⟩ := exists_eq_smul_of_similitude (m := (m (Φ.proj e)).toZMod) (v.ne_zero j) hne
      ((hb₀ j).2 rfl) (by
        rw [← matrix, ← hJ, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hm]
        ext
        exact PadicInt.toZMod.map_mul _ _)
    exact ⟨fun k hk e => hk ((hb₀ k).1 (by simp [e])), Φ.proj e, c, left_ne_zero_of_smul hne,
      by rw [matrix, vecMulVec_smul]⟩
  refine ⟨⟨r, m, hm, full p g n G r v hg hp (fun γ => ⟨_, hm γ⟩) v.span_eq (fun k j => (key j).1 k)
    fun j => (key j).2⟩, (abelianize p g).comp i.symm, (abelianize_surjective p g).comp i.symm.surjective,
    fun e x => ?_⟩
  simpa using hr e (i.symm x)

end MainClauses.AnabelianReciprocity.Tower.Example
