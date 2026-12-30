import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GeneralTransfer
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.OrdinarySystems
noncomputable section
open scoped Classical TensorProduct Pointwise
open Matrix NumberField Function
namespace ArtinAllFields.Cx
open Ch
namespace Side
variable {p N N₁ N₂ g : ℕ} [Fact p.Prime] [NeZero N] [NeZero N₁] [NeZero N₂] {K R R' W W' M : Type} [Field K] [NumberField K] [CommRing R] [CommRing R']
  [Algebra ℤ_[p] R] [Algebra ℤ_[p] R'] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W'] [AddCommGroup M] [Module R M] (X : Side p K)
  {S T : Set (Pl K)} {A A₀ : Set (Pos K)}

section Transfer
variable {𝒮 : Submodule R (GA K N₁ → W)} {c c' : Ker N₁ N₂ K R}

omit [NeZero N₁] [NeZero N₂] in
theorem exists_isOver (v : (X.sys 𝒮 A).Valid) : ∃ Ψ : OrdinaryCoefficientSystem N₂ K R R, X.IsOver (X.shape N₁ N₂ R) 𝒮 Ψ (.id _) id (X.sys 𝒮 A) ∧
    X.correspondenceSystemOf (X.shape N₁ N₂ R) 𝒮 Ψ (.id _) id (X.sys 𝒮 A) = X.corr N₂ 𝒮 A :=
  ⟨X.sys (coef ∅ ⊥ ⊥) ∅, ⟨Tr.isShape X, BorelIwasawa.valid_sys X, v, fun _ _ => rfl, rfl, rfl, fun γ => v.sub_act γ []⟩, by
    simp only [correspondenceSystemOf_sys, shapeCorrespondenceOver, Prod.map_id, List.map_id]; rfl⟩

theorem correspondenceSystem_valid (v : (X.sys 𝒮 A).Valid) : (X.corr N₂ 𝒮 A).Valid := by
  obtain ⟨Ψ, o, e⟩ := X.exists_isOver (N₂ := N₂) v
  exact e ▸ o.valid

theorem isCap_push (v : (X.sys 𝒮 A).Valid) (h : (X.site N₁ N₂ R).IsCochain c) : (X.corr N₂ 𝒮 A).IsCap (X.sys 𝒮 A) Prod.fst forget g (push c) := by
  obtain ⟨Ψ, o, e⟩ := X.exists_isOver (N₂ := N₂) v
  simpa only [e, Prod.map_id, List.map_id] using o.isCap (g := g) h

theorem isCocycle_push (v : (X.sys 𝒮 A).Valid) (h : (X.site N₁ N₂ R).IsCocycle g c) :
    (X.corr N₂ 𝒮 A).IsCocycle (X.sys 𝒮 A) Prod.fst forget g (push c) := by
  obtain ⟨Ψ, o, e⟩ := X.exists_isOver (N₂ := N₂) v
  simpa only [e, Prod.map_id, List.map_id] using o.isCocycle h

variable {Γ J B : Type} [Group Γ] [AddCommGroup B] [Module R B] (𝒮 A) (Ψ : Sys R Γ J B) (q : Γ →* GeneralLinearOver K N₂) (π : J → SubspaceFlagVertex K N₂)
  (k : B → Pt N₁ N₂ K → W) (ℓ : J → Pt N₁ N₂ K → Set (GA K N₁))

structure IsTransfer : Prop where
  base : Ψ.Valid
  valid : (X.sys 𝒮 A).Valid
  act : ∀ γ j, π (Ψ.act γ j) = q γ • π j
  lin : ∀ s, s ≠ [] → LinOn (Ψ.sub s) k
  eqv : ∀ γ₁ γ j, ∀ b ∈ Ψ.sub [j], (X.corr N₂ 𝒮 A).ρ (γ₁, q γ) (k b) = k (Ψ.ρ γ b)
  lat : ∀ j, ∀ b ∈ Ψ.sub [j], ∀ z, k b z ≠ 0 → ℓ j z ∈ X.good ∧ ∀ γ₁ γ, ℓ (Ψ.act γ j) (X.mv (γ₁, q γ) z) = X.latAct γ₁ (ℓ j z)
  fin : ∀ s, s ≠ [] → ∀ b ∈ Ψ.sub s, ∃ T : Finset _, ∀ z, k b z ≠ 0 → ∃ γ, s.map (fun j => X.latAct γ (ℓ j z)) ∈ T
  sub : ∀ s, s ≠ [] → ∀ b ∈ Ψ.sub s, ∀ a, {z | s.map (ℓ · z) = a}.indicator (k b) ∈ schwartzTensor _ 𝒮
  bd : ∀ j, ∀ b ∈ Ψ.sub [j], ∀ z, k b z ≠ 0 → ∀ F, X.Allows A F z.1 → (X.Stable .univ (F, ⊥) z.2 → F = ⊥) ∧ (X.Stable .univ (F, ⊤) z.2 → F = ⊤)
  null : ∀ s, s ≠ [] → ∀ b ∈ Ψ.sub s, b ∈ Ψ.null s → ∀ z : Pt N₁ N₂ K,
    (∀ F₂, Shares (s.map π) F₂ → ∃ F₁, X.Allows A F₁ z.1 ∧ X.Stable .univ (F₁, F₂) z.2) → k b z = 0

def correspondencePullback : Sys R (GeneralLinearOver K N₁ × Γ) (FibreVertex₂ K N₁ × J) (Pt N₁ N₂ K → W) :=
  ⟨fun γ => Prod.map (γ.1 • ·) (Ψ.act γ.2), fun γ => (X.corr N₂ 𝒮 A).ρ (γ.1, q γ.2), fun _ => schwartzTensor _ 𝒮,
    fun r => (X.corr N₂ 𝒮 A).null (r.map (Prod.map id π))⟩

def transferMap (g : ℕ) (c : Ker N₁ N₂ K R) : Ψ.Ch →ₗ[R] (X.sys 𝒮 A).Ch := Ψ.desc fun s b => X.transfer g c π ℓ (Sys.of _) s (k b)

variable {X 𝒮 A Ψ q π k ℓ} (h : X.IsTransfer A 𝒮 Ψ q π k ℓ)
include h

omit [NeZero N₁] [NeZero N₂] in
theorem IsTransfer.toShape : X.IsTransfer' (X.shape N₁ N₂ R) A 𝒮 Ψ q π k ℓ := { h with shape := Tr.isShape X }

omit [NeZero N₁] [NeZero N₂] in
theorem IsTransfer.onDom {O : Set (Mat K N₁ N₂)} (st : ∀ γ, ∀ y ∈ O, X.mvMat γ y ∈ O) (su : ∀ j, ∀ b ∈ Ψ.sub [j], ∀ z, k b z ≠ 0 → z.2 ∈ O) :
    X.IsTransfer' { X.shape N₁ N₂ R with dom := O } A 𝒮 Ψ q π k ℓ := { h with
  shape := { h.toShape.shape with dom := st }
  sub := fun s ne b m l => Tr.mem_testsOn_iff_isSch.2 <| (Lc.mem_schwartzTensor.1 (h.sub s ne b m l)).imp_left fun t => ⟨t.1, t.2, fun y n => by
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil s ne
    obtain ⟨a, n⟩ := Function.ne_iff.1 n
    exact su j b (h.base.sub_anti (by simp) (by simpa) m) (a, y) (Set.indicator_apply_ne_zero.1 n).2⟩ }

theorem IsTransfer.isPull : (fib K N₁ N₂).IsPull X.latAct X.good Ψ (X.correspondencePullback A 𝒮 Ψ q π) (fun γ => X.mv (γ.1, q γ.2)) k ℓ := h.toShape.isPull

theorem IsTransfer.isCo (hc : (X.site N₁ N₂ R).IsCochain c) {η : _ → _ → M} (hη : (X.sys 𝒮 A).IsCo η) :
    (Ψ.IsCo fun s b => X.transfer g c π ℓ η s (k b)) ∧
      (Ψ.desc fun s b => X.transfer g c π ℓ η s (k b)) = Sys.desc _ η ∘ₗ X.transferMap A 𝒮 Ψ π k ℓ g c := 
  ⟨h.toShape.isTr.isCo hc hη, h.toShape.isTr.desc_eq hc hη⟩

theorem IsTransfer.isHom (hc : (X.site N₁ N₂ R).IsCocycle g c) : IsHom (dimX K N₁ - g : ℤ) (X.transferMap A 𝒮 Ψ π k ℓ g c) := h.toShape.isTr.isHom hc

theorem IsTransfer.linear (hc : (X.site N₁ N₂ R).IsCochain c) (hc' : (X.site N₁ N₂ R).IsCochain c') (r : R) :
    X.transferMap A 𝒮 Ψ π k ℓ g (r • c + c') = r • X.transferMap A 𝒮 Ψ π k ℓ g c + X.transferMap A 𝒮 Ψ π k ℓ g c' := h.toShape.isTr.linear hc hc' r

theorem IsTransfer.htpy_zero (hc : (X.site N₁ N₂ R).IsCocycle g c) {O} (o : IsOpen O) (st : ∀ γ, ∀ y ∈ O, X.mvMat γ y ∈ O)
    (su : ∀ j, ∀ b ∈ Ψ.sub [j], ∀ z, k b z ≠ 0 → z.2 ∈ O) (ex : Kron.Site.IsExact { X.site N₁ N₂ R with dom := O } c) :
    Htpy R (dimX K N₁ - g : ℤ) (X.transferMap A 𝒮 Ψ π k ℓ g c) 0 := (h.onDom st su).isTr.htpy_zero
  ⟨hc.nil, fun s a => (hc.dist s a).mono (Set.subset_univ _), fun s U a t => hc.supp s U a t.univ, fun g m s U a t => hc.sym g m s U a t.univ⟩ ex

end Transfer

end ArtinAllFields.Cx.Side
