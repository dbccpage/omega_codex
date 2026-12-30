import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Torus
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Tame
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {J B B' W : Finset (Marked p)} {q : Marked p}

namespace Torus
variable {𝒯 𝒯' 𝒯'' : Torus Y L}

def first {k k' : ℕ} (h : k ≤ k') : Multiplicative (Fin k' → ℤ_[p]) →ₜ* Multiplicative (Fin k → ℤ_[p]) :=
  ⟨.mk' (fun g => .ofAdd fun i => g.toAdd (Fin.castLE h i)) fun _ _ => rfl,
    continuous_ofAdd.comp (continuous_pi fun _ => (continuous_apply _).comp continuous_toAdd)⟩

def IsTorusEnlargement.proj (h : 𝒯.IsTorusEnlargement 𝒯') : 𝒯'.Λ →ₐ[Y.𝕋] 𝒯.Λ := Iwasawa.push _ (first h.k)

theorem IsTorusEnlargement.π (h : 𝒯.IsTorusEnlargement 𝒯') (g) : first h.k (𝒯'.π g) = 𝒯.π g :=
  congrArg Multiplicative.ofAdd (funext fun i => congrFun (h.l i) g)

theorem IsTorusEnlargement.twist (h : 𝒯.IsTorusEnlargement 𝒯') (ξ : P.Chars p _) : 𝒯'.twist (ξ.comp (first h.k)) = 𝒯.twist ξ :=
  congrArg (L.half zq * ·) (MonoidHom.ext fun g => congrArg ξ (h.π g))

theorem IsTorusEnlargement.refl (𝒯 : Torus Y L) : 𝒯.IsTorusEnlargement 𝒯 := ⟨subset_rfl, le_rfl, fun _ => rfl, fun i h => (h.not_gt i.2).elim, rfl, rfl⟩

theorem IsTorusEnlargement.trans (h : 𝒯.IsTorusEnlargement 𝒯') (k : 𝒯'.IsTorusEnlargement 𝒯'') : 𝒯.IsTorusEnlargement 𝒯'' := by
  refine ⟨h.S.trans k.S, h.k.trans k.k, fun i => (k.l _).trans (h.l i), fun i hi => ?_, by rw [k.ell, h.ell]; rfl, k.σ.trans h.σ⟩
  rcases le_or_gt 𝒯'.k i with a | a
  · exact k.tame i a
  · have := Tame.mono k.S (h.tame ⟨i, a⟩ hi)
    rwa [← k.l] at this

theorem TorusEnlargement.le (h : 𝒯.TorusEnlargement 𝒯') : 𝒯.IsTorusEnlargement 𝒯' := by
  induction h with
  | refl => exact .refl _
  | tail _ a b => exact b.trans a.1

theorem TorusEnlargement.refl (𝒯 : Torus Y L) : 𝒯.TorusEnlargement 𝒯 := Relation.ReflTransGen.refl
theorem TorusEnlargement.trans (h : 𝒯.TorusEnlargement 𝒯') (k : 𝒯'.TorusEnlargement 𝒯'') : 𝒯.TorusEnlargement 𝒯'' := Relation.ReflTransGen.trans h k

theorem Full.mono (h : 𝒯.Full) (k : 𝒯.S ⊆ 𝒯'.S) : 𝒯'.Full := fun J hJ => (h J hJ).imp fun _ a => a.mono subset_rfl k

variable (𝒯)

theorem exists_addPrimes {Q} (h : L.IsModulus (𝒯.S ∪ Q))
    (k : ∀ w ∈ Q, ∃ i, 𝒯.l i ∈ Tame L.K 𝒯.S ∧ ∃ g : L.G, ↑g ∈ w.D ∧ 𝒯.l i g ≠ 0) : ∃ 𝒯', 𝒯.TorusEnlargement 𝒯' ∧ 𝒯'.S = 𝒯.S ∪ Q :=
  have s : 𝒯.S ⊆ 𝒯.S ∪ Q := Set.subset_union_left
  ⟨{ 𝒯 with
      S := 𝒯.S ∪ Q
      modulus := h
      coord := fun i => ⟨Homs.mono s (𝒯.coord i).1, (𝒯.coord i).2, (𝒯.coord i).3⟩
      star := 𝒯.star.imp fun _ a => ⟨Tame.mono s a.1, a.2⟩
      deep := fun w hw => Exists.imp (fun _ a => ⟨Tame.mono s a.1, a.2⟩) (hw.1.elim (fun a => 𝒯.deep w ⟨a, hw.2⟩) (k w)) },
    .single ⟨⟨s, le_rfl, fun _ => rfl, fun i h => (h.not_gt i.2).elim, rfl, rfl⟩, .inr rfl⟩, rfl⟩

def snoc {l} (h : L.IsCoord 𝒯.S l) : Torus Y L where
  S := 𝒯.S
  modulus := 𝒯.modulus
  k := 𝒯.k + 1
  l := Fin.snoc 𝒯.l l
  coord := Fin.lastCases (by simpa) (by simpa using 𝒯.coord)
  ell := 𝒯.ell.castSucc
  ell_eq := by rw [Fin.snoc_castSucc]; exact 𝒯.ell_eq
  σ := 𝒯.σ
  σ_mem := 𝒯.σ_mem
  star := 𝒯.star.elim fun i a => ⟨i.castSucc, by rwa [Fin.snoc_castSucc]⟩
  deep w hw := (𝒯.deep w hw).elim fun i a => ⟨i.castSucc, by rwa [Fin.snoc_castSucc]⟩
  ξ₀ := 𝒯.ξ₀.comp (first 𝒯.k.le_succ)
  ξ₀_eq g := (congrArg (fun x => L.half zq g * 𝒯.ξ₀ (.ofAdd x))
    (funext fun i => congrFun (Fin.snoc_castSucc (α := fun _ => L.G → ℤ_[p]) l 𝒯.l i) g)).trans (𝒯.ξ₀_eq g)

theorem exists_addCoord {l} (h : l ∈ Tame L.K 𝒯.S) (a : ∀ g g' : L.G, (g' : 𝔾 p) = D.g₀ * g * D.g₀⁻¹ → l g' = -l g) :
    ∃ 𝒯', 𝒯.TorusEnlargement 𝒯' ∧ 𝒯'.S = 𝒯.S ∧ ∃ i : Fin 𝒯'.k, 𝒯.k ≤ i ∧ 𝒯'.l i = l := by
  have c : L.IsCoord 𝒯.S l := ⟨h.1, a, fun γ _ w hw g g' hg e => by
    rw [h.2 w hw g hg, h.2 (γ • w) (by simpa) g' (e ▸ Place.conj_mem_D_smul.2 hg)]⟩
  have e : (𝒯.snoc c).l (Fin.last 𝒯.k) = l := Fin.snoc_last (α := fun _ => L.G → ℤ_[p]) ..
  refine ⟨𝒯.snoc c, .single ⟨⟨subset_rfl, 𝒯.k.le_succ, Fin.snoc_castSucc (α := fun _ => L.G → ℤ_[p]) l 𝒯.l, fun i hi => ?_, rfl, rfl⟩,
    .inl rfl⟩, rfl, Fin.last 𝒯.k, le_rfl, e⟩
  obtain rfl : i = Fin.last 𝒯.k := Fin.last_le_iff.1 hi
  rwa [e]

end Torus
end ArtinSoluble.D
