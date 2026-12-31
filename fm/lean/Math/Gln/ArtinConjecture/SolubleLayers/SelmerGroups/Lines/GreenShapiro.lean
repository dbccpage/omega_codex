import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Basic
namespace ArtinSoluble.GreenShapiro
open Matrix Lines Charts
variable {p : ℕ} {K L : Subgroup (𝔾 p)} {ι ι' ν A k R : Type} [Fintype ν] [DecidableEq ν]
  [CommRing A] [CommRing k] [CommRing R] [Algebra A k] [Algebra k R] [Algebra A R] [IsScalarTower A k R]

lemma coord_conj {G : Type} [Group G] (ρ : MatRep G ν R) {h : G → ν → R}
    (hh : ∀ a b, h (a * b) = h a + ρ a *ᵥ h b) {ℓ : ν → R} {x : G} (hx : ℓ ᵥ* ρ x = ℓ) (g : G) :
    (ℓ ᵥ* ρ g⁻¹) ⬝ᵥ h (g * x * g⁻¹) = ℓ ⬝ᵥ h x := by
  have e := hh g⁻¹ (g * x * g⁻¹)
  rw [show g⁻¹ * (g * x * g⁻¹) = x * g⁻¹ by group, hh x] at e
  have := congrArg (ℓ ⬝ᵥ ·) e
  simp only [dotProduct_add, dotProduct_mulVec, hx] at this
  linear_combination -this

structure Above (ρ : MatRep K ν k) (L : Subgroup (𝔾 p)) (Q : ι → Marked p) (ℓ : ι → ν → k) (Q' : ι' → Marked p)
    (ℓ' : ι' → ν → k) (i : ι' → ι) (g : ι' → K) : Prop where
  gal : IsGaloisExt K L
  τ_mem : ∀ a, (Q a).τ ∈ L
  φ_mem : ∀ a, (Q a).φ ∈ L
  τ_fix : ∀ a, ℓ a ᵥ* ρ (inK K (Q a).τ) = ℓ a
  φ_fix : ∀ a, ℓ a ᵥ* ρ (inK K (Q a).φ) = ℓ a
  Q_eq : ∀ w, Q' w = (g w : 𝔾 p) • Q (i w)
  ℓ_eq : ∀ w, ℓ' w = ℓ (i w) ᵥ* ρ (g w)⁻¹
  primes_le : primes K Q ⊆ primes L Q'

variable {ρ : MatRep K ν k} {Q : ι → Marked p} {ℓ : ι → ν → k} {Q' : ι' → Marked p} {ℓ' : ι' → ν → k}
  {i : ι' → ι} {g : ι' → K} {S Z S' Z' : Set (Place p)} {η : K →* Rˣ}

theorem Above.res_mem (H : Above ρ L Q ℓ Q' ℓ' i g) (hη : ∀ x : K, ↑x ∈ L → η x = 1)
    (unr : ∀ x ∈ inertiaOff K S, ρ x = 1) (hZ : Z ⊆ Z') (hS : S' \ S ⊆ Z') {v : ι ⊕ ι → R}
    (hv : v ∈ ((ρ.base R).twist η).lineSpace A S' Z' Q fun a => algebraMap k R ∘ ℓ a) (θ : R →ₗ[k] k) :
    Sum.elim (fun w => θ (η (g w) * v (.inl (i w)))) (fun w => θ (η (g w) * v (.inr (i w)))) ∈
      (ρ.res H.gal.le).lineSpace A S Z Q' ℓ' := by
  obtain ⟨h, ⟨hc, ht⟩, rfl⟩ := hv
  replace hc := mem_contCocycles.1 hc
  have dot : ∀ (a : ν → k) (u : ν → R), θ ((algebraMap k R ∘ a) ⬝ᵥ u) = a ⬝ᵥ θ.compLeft ν u := by
    intro a u; simp [dotProduct, ← Algebra.smul_def]
  have act : ∀ (x : L) (u : ν → R), θ.compLeft ν (((ρ.base R).twist η).lin (Subgroup.inclusion H.gal.le x) u) =
      (ρ.res H.gal.le).lin x (θ.compLeft ν u) := by
    intro x u
    rw [MatRep.lin_apply, MatRep.twist_apply, hη _ x.2, Units.val_one, one_smul]
    ext a; exact dot _ _
  have triv : (fun x : L => θ.compLeft ν (h (Subgroup.inclusion H.gal.le x))) ∈ trivialOn (ρ.res H.gal.le).lin Z' := by
    intro z hz
    obtain ⟨u, hu⟩ := ht z hz
    exact ⟨θ.compLeft ν u, fun x hx => by beta_reduce; rw [hu _ (by exact hx), map_sub, act]⟩
  refine ⟨_, ⟨mem_contCocycles.2 ⟨fun a b => ?_, ?_, ?_⟩, fun z hz => triv z (hZ hz)⟩, ?_⟩
  · rw [map_mul, hc.mul, map_add, act]
  · exact (hc.cont.comp (continuous_inclusion H.gal.le)).map ((θ.compLeft ν).restrictScalars A)
  · rintro x ⟨w, hw, hx⟩
    by_cases hw' : w ∈ S'
    · obtain ⟨u, hu⟩ := triv w (hS ⟨hw', fun h => hw (.inl h)⟩)
      refine (hu x (Place.mem_D.1 (w.I_le_D hx))).trans ?_
      rw [MatRep.lin_apply, MatRep.pull_apply, unr _ ⟨w, fun h => hw (.inl h), hx⟩, one_mulVec, sub_self]
    · rw [hc.unr _ ⟨w, fun h => h.elim hw' fun h => hw (.inr (H.primes_le h)), hx⟩, map_zero]
  · have key : ∀ (a : ν → k) (x : 𝔾 p) (y : K), x ∈ L → a ᵥ* ρ (inK K x) = a →
        (a ᵥ* ρ y⁻¹) ⬝ᵥ θ.compLeft ν (h (Subgroup.inclusion H.gal.le (inK L (y * x * (y : 𝔾 p)⁻¹)))) =
          θ (η y * (algebraMap k R ∘ a) ⬝ᵥ h (inK K x)) := by
      intro a x y hx ha
      have vm : ∀ y : K, (algebraMap k R ∘ a) ᵥ* (ρ.base R).twist η y = (η y : R) • algebraMap k R ∘ (a ᵥ* ρ y) := by
        intro y; rw [MatRep.twist_apply, vecMul_smul]; congr 1; ext j; exact (RingHom.map_vecMul _ _ _ _).symm
      rw [inK_of_mem (H.gal.le hx)] at ha ⊢
      rw [← coord_conj ((ρ.base R).twist η) hc.mul (x := ⟨x, _⟩) (by rw [vm, ha, hη _ hx]; simp) y, vm,
        smul_dotProduct, smul_eq_mul, map_inv η, Units.mul_inv_cancel_left, dot,
        inK_of_mem (H.gal.conj_mem _ y.2 _ hx)]
      rfl
    ext (w | w)
    · rw [sf_inl_eq_dotProduct, H.Q_eq, H.ℓ_eq]; exact key _ _ _ (H.τ_mem _) (H.τ_fix _)
    · rw [sf_inr_eq_dotProduct, H.Q_eq, H.ℓ_eq]; exact key _ _ _ (H.φ_mem _) (H.φ_fix _)

lemma mem_graph_empty [Fintype ι] [DecidableEq ι] (G : Matrix ι ι R) (v : ι ⊕ ι → R) :
    v ∈ graph ∅ G ↔ v ∘ .inr = G *ᵥ (v ∘ .inl) := Iff.rfl

theorem Above.block_eq [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Module.Projective k R]
    (H : Above ρ L Q ℓ Q' ℓ' i g) (hη : ∀ x : K, ↑x ∈ L → η x = 1)
    (unr : ∀ x ∈ inertiaOff K S, ρ x = 1) (hZ : Z ⊆ Z') (hS : S' \ S ⊆ Z') {G : Matrix ι ι R} {G' : Matrix ι' ι' k}
    (hG : ((ρ.base R).twist η).lineSpace A S' Z' Q (fun a => algebraMap k R ∘ ℓ a) = graph ∅ G)
    (hG' : (ρ.res H.gal.le).lineSpace A S Z Q' ℓ' = graph ∅ G') (z : ι') (r : ι) :
    η (g z) * G (i z) r = ∑ w, if i w = r then G' z w • (η (g w) : R) else 0 := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro θ
  have := H.res_mem (A := A) hη unr hZ hS (v := Sum.elim (Pi.single r 1) fun a => G a r)
    (by rw [hG, mem_graph_empty]; ext; simp) θ
  rw [hG', mem_graph_empty] at this
  rw [map_sub, sub_eq_zero, map_sum]
  refine (congrFun this z).trans (Finset.sum_congr rfl fun w _ => ?_)
  by_cases h : i w = r <;> simp [h]

end ArtinSoluble.GreenShapiro
