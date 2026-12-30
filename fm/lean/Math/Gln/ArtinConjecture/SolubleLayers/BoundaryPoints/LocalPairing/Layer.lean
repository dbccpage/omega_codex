import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Local.CriticalPoint
noncomputable section
namespace ArtinSoluble.D.Tests
open PadicHodge (Qp Γ)
open Local
variable {p : ℕ} [hp : Fact p.Prime] {D : Fields p} {Y : Data D} {L : D.TotallyRealLayer} (𝒯 : Torus Y L)

def πAt (g : 𝔾 p) (s : Γ p) (i : Fin 𝒯.k) : ℤ_[p] := 𝒯.l i (L.loc g s)

theorem isHom_πAt (g) : P.IsHom (L.H g) (πAt 𝒯 g) :=
  isHom_loc L (l := fun g i => 𝒯.l i g) (fun a b => funext fun i => (𝒯.coord i).hom.1 a b) 𝒯.π.continuous g

theorem continuous_half (L : D.TotallyRealLayer) : Continuous fun g => (L.half zq g : Qp p) :=
  Units.continuous_val.comp ((sqrtCyclotomicChar D).continuous.comp (continuous_inclusion L.le))

theorem isChar_twist (ξ g) : P.IsChar (L.H g) (𝒯.twist ξ ∘ L.loc g) :=
  isChar_loc L _ ((continuous_half L).mul (Units.continuous_val.comp (ξ.comp 𝒯.π).continuous)) g

theorem isChar_along (ξ g) : P.IsChar (L.H g) (P.along (πAt 𝒯 g) ξ) :=
  isChar_loc L (ξ.comp 𝒯.π).toMonoidHom (Units.continuous_val.comp (ξ.comp 𝒯.π).continuous) g

theorem wt_twist (ξ g s) : P.wt (𝒯.twist ξ ∘ L.loc g) s = 2⁻¹ + P.wt (P.along (πAt 𝒯 g) ξ) s := by
  rw [← (hasWt_half L g s).wt_eq]
  have := isChar_loc L _ (continuous_half L) g; have := isChar_along 𝒯 ξ g; have := isOpen_H L g
  apply P.wt_mul (μ := L.half zq ∘ L.loc g) (ν := P.along (πAt 𝒯 g) ξ) (H := L.H g) <;> assumption

theorem wt_move (ξ) {γ} (hγ : γ ∈ L.F ⊓ D.E.E) (g s t) :
    P.wt (P.along (πAt 𝒯 (γ * g * (D.loc t)⁻¹)) ξ) s = P.wt (P.along (πAt 𝒯 g) ξ) (s * t) := by
  rw [P.wt, P.wt, ← P.wtHom_conj]
  refine P.wtHom_congr ?_
  filter_upwards [ClassFieldsTheory.LA.ev_open (isOpen_H L (γ * g * (D.loc t)⁻¹)), ClassFieldsTheory.LA.ev_open (isOpen_H L (g * (D.loc t)⁻¹))] with u a b
  have b : t⁻¹ * u * t ∈ L.H g := by simpa [mem_H, mul_assoc] using b
  refine congrArg (fun x => P.padicLogarithm (ξ (.ofAdd x) : Qp p)) (funext fun i => ?_)
  rw [πAt, πAt, loc_eq L a, loc_eq L b]
  exact (𝒯.coord i).inv γ hγ (g • D.w) (by simpa using w_mem D) _ _ ((D.isLoc.smul g).mem_D _) (by simp [mul_assoc])

theorem over_mul {f : ℕ} {s t : Γ p} (h : P.Over f t 0) : P.Over f (s * t) = P.Over f s :=
  funext fun τ => propext (forall₂_congr fun x hx => by simp [h x hx])

theorem k_eq {s τ τ'} (h : P.Over (p := p) D.f s τ) (h' : P.Over D.f s τ') : Y.vert.k τ = Y.vert.k τ' :=
  (Y.vert.S2_max τ).unique <| by
    rw [Set.image_congr fun i hi => Int.cast_injective ((Y.vert.S2_wt i hi s τ h).symm.trans (Y.vert.S2_wt i hi s τ' h'))]
    exact Y.vert.S2_max τ'

structure IsLayer (Λ : P.Layer p D.f (Fin 𝒯.k)) : Prop where
  fits : Y.vert.Fits Λ
  H : Λ.H = L.H 1
  ℓ : Λ.ℓ = Pi.single 𝒯.ell 1
  μ₀ : Λ.μ₀ = L.half zq ∘ L.loc 1
  μ : ∀ ξ, Λ.μ ξ = 𝒯.twist ξ ∘ L.loc 1
  X : ∀ τ, Λ.X τ = 𝒯.X τ

theorem H_le (L : D.TotallyRealLayer) (g) : L.H g ≤ D.low.H g := fun _ h => ⟨h.1, F_le L h.2⟩

theorem exists_layer (sp : 𝒯.Spans) : ∃ Λ, IsLayer 𝒯 Λ := by
  classical
  obtain ⟨W, _, w₀, g, g1, hg, inj, surj⟩ : ∃ (W : Type) (_ : Fintype W) (w₀ : W) (g : W → 𝔾 p), g w₀ = 1 ∧ (∀ w, g w ∈ D.𝔨) ∧
      (∀ v w, g v • D.w ∈ (g w • D.w).prime L.F → w = v) ∧ ∀ x ∈ D.𝔨, ∃ w, x • D.w ∈ (g w • D.w).prime L.F := by
    let o (x : 𝔾 p) := MulAction.orbit L.F.toSubgroup (x • D.w)
    have e : ∀ x y, o x = o y ↔ x • D.w ∈ (y • D.w).prime L.F := fun x y =>
      MulAction.orbit_eq_iff.trans ⟨fun ⟨a, b⟩ => ⟨a, a.2, b⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
    have fin : (o '' D.𝔨).Finite := (Set.finite_range fun q : 𝔾 p ⧸ L.F.toSubgroup => o q.out⁻¹).subset <| by
      rintro _ ⟨x, -, rfl⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul L.F.toSubgroup x⁻¹
      exact ⟨QuotientGroup.mk x⁻¹, (e _ _).2 ⟨_, inv_mem k.2, by simp [hk, mul_smul]⟩⟩
    have : ∀ w : o '' D.𝔨, ∃ g ∈ D.𝔨, o g = w ∧ (o 1 = w → g = 1) := fun w => by
      by_cases h : o 1 = w
      exacts [⟨1, one_mem _, h, fun _ => rfl⟩, w.2.imp fun g k => ⟨k.1, k.2, fun a => (h a).elim⟩]
    choose g a b c using this
    exact ⟨_, fin.fintype, ⟨_, 1, one_mem _, rfl⟩, g, c _ rfl, a, fun v w h => Subtype.ext (by rw [← b, ← b, (e _ _).2 h]),
      fun x hx => ⟨⟨_, x, hx, rfl⟩, (e _ _).1 (b ⟨_, x, hx, rfl⟩).symm⟩⟩
  have mP : ∀ w, g w • D.w ∈ D.E.P := fun w =>
    let ⟨x, a, b⟩ := D.w_mem; ⟨g w * x, mul_mem (D.𝔨_le (hg w)) a, by rw [mul_smul, ← b]⟩
  have ek : ∀ {s τ}, P.Over (p := p) D.f s τ → Y.vert.k (Classical.epsilon (P.Over D.f s)) = Y.vert.k τ :=
    fun h => k_eq (Classical.epsilon_spec ⟨_, h⟩) h
  refine ⟨⟨W, fun w => L.H (g w), fun w => isExt_H L (hg w), w₀, fun w => πAt 𝒯 (g w), fun w => isHom_πAt 𝒯 _, fun l hl => ?_,
    Pi.single 𝒯.ell 1, fun s hs => ?_, L.half zq ∘ L.loc (g w₀), isChar_loc L _ (continuous_half L) _,
    fun _ s => -Y.vert.k (Classical.epsilon (P.Over D.f s)) - 2⁻¹, fun w s t ht => by
      rw [over_mul ((isExt_H L (hg w)).2 t ht)]⟩,
    ⟨?_, fun s τ h => ?_⟩, congrArg L.H g1, rfl, congrArg (L.half zq ∘ L.loc ·) g1,
    fun ξ => congrArg (𝒯.twist ξ ∘ L.loc ·) g1, fun τ => Set.ext fun ξ => ⟨fun h x hx s hs => ?_, fun h w s hs => ?_⟩⟩
  · choose f hf using fun w => exists_localHom L (hl w)
    choose c hc using fun w => sp _ (mP w) (f w)
    refine ⟨fun i => ∑ w, c w i, fun w s hs => ?_⟩
    simp only [Finset.sum_mul, πAt, loc_eq L hs]
    have m := (D.isLoc.smul (g w)).mem_D s
    rw [Finset.sum_comm, Fintype.sum_eq_single w]
    · exact ((hc w ⟨_, hs⟩).1 m).trans (hf w s _ rfl)
    · exact fun v n => (hc v ⟨_, hs⟩).2 _ ⟨mP w, fun h => n (inj _ _ h)⟩ m
  · simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, πAt, loc_eq L hs]
    rw [𝒯.ell_eq _ (mP w₀) _ ((D.isLoc.smul _).mem_D s), P.logEps, ← (D.isLoc.smul (g w₀)).eps]; rfl
  · exact (congrArg L.H g1).le.trans ((H_le L 1).trans Y.vert_H.ge)
  · simp only [ek h, (hasWt_half L _ s).wt_eq]
  · obtain ⟨w, γ, hγ, (e : γ • _ = _)⟩ := surj x hx
    obtain ⟨t, ht⟩ := D.isLoc.surj (x := x⁻¹ * γ * g w) (Place.mem_D.2 (by rw [mul_smul, mul_smul, e, inv_smul_smul]))
    have E : γ ∈ D.E.E := (mul_mem_cancel_left (inv_mem (D.𝔨_le hx))).1
      ((mul_mem_cancel_right (D.𝔨_le (hg w))).1 (ht ▸ loc_mem_E D t))
    rw [← over_mul ((D.loc_mem t).1 (ht ▸ mul_mem (mul_mem (inv_mem hx) (D.le_𝔨 ⟨F_le L hγ, E⟩)) (hg w)))] at hs
    rw [wt_twist, show x = γ * g w * (D.loc t)⁻¹ by simp [ht, mul_assoc], wt_move 𝒯 ξ ⟨hγ, E⟩, ← ek hs]
    exact eq_sub_iff_add_eq'.1 (h w _ hs)
  · exact eq_sub_iff_add_eq'.2 (by rw [ek hs, ← h _ (hg w) s hs, wt_twist])

end ArtinSoluble.D.Tests
