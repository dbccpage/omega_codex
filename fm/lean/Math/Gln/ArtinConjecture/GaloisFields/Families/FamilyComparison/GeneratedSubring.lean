import Gln.ArtinConjecture.GaloisFields.Families.FamilyComparison.CombinationTransport
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F12_three
open ArtinGalois.Fam ArtinGalois.Fam.F12_three

theorem root_of_kap {R X T : Type} [CommRing R] [CommRing X] [CommRing T] [IsDomain T] (sx : R →+* X) (t : X)
    (𝒬 : Finset (Ideal X)) (m : Ideal X → R[X]) (hQall : ∀ Q : Ideal X, Q.IsPrime → Q.comap sx = ⊥ → Q ∈ 𝒬)
    (hm : ∀ Q ∈ 𝒬, (m Q).eval₂ sx t ∈ Q) (κ : X →+* T) (hinj : Function.Injective (κ.comp sx)) :
    RingHom.ker κ ∈ 𝒬 ∧ κ ((∏ Q ∈ 𝒬, m Q).eval₂ sx t) = 0 := by
  have hQ : RingHom.ker κ ∈ 𝒬 := by
    refine hQall _ (RingHom.ker_isPrime κ) ?_
    rw [RingHom.comap_ker]
    exact (RingHom.injective_iff_ker_eq_bot _).mp hinj
  exact ⟨hQ, RingHom.mem_ker.mp (prod_mem sx t 𝒬 m _ hQ (hm _ hQ))⟩

theorem ker_comp_inj {X T K : Type} [CommRing X] [CommRing T] [CommRing K] (κ : X →+* T) (ι : T →+* K)
    (hι : Function.Injective ι) : RingHom.ker (ι.comp κ) = RingHom.ker κ := by
  ext a
  simp only [RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply]
  exact ⟨fun h => hι (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

theorem agree {R X 𝕂 : Type} [CommRing R] [CommRing X] [Field 𝕂] (sx : R →+* X) (t : X) (𝒬 : Finset (Ideal X))
    (m : Ideal X → R[X]) (hm : ∀ Q ∈ 𝒬, (m Q).eval₂ sx t ∈ Q) (f g : X →+* 𝕂) (hfQ : RingHom.ker f ∈ 𝒬)
    (hgQ : RingHom.ker g ∈ 𝒬) (hs : f.comp sx = g.comp sx) (ht : f t = g t)
    (hd : (derivative (∏ Q ∈ 𝒬, m Q)).eval₂ sx t ∉ RingHom.ker g)
    (hgen : ∀ a, ∃ p q : R[X], q.eval₂ sx t ∉ RingHom.ker g ∧ q.eval₂ sx t * a - p.eval₂ sx t ∈ RingHom.ker g) :
    f = g := by
  have hfg : ∀ p : R[X], f (p.eval₂ sx t) = g (p.eval₂ sx t) := fun p => by
    rw [eval_hom, eval_hom, hs, ht]
  have hker : RingHom.ker f = RingHom.ker g := by
    by_contra hne
    apply hd
    rw [RingHom.mem_ker, eval_hom]
    refine deriv_prod_zero (g.comp sx) 𝒬 m _ _ hgQ hfQ hne (g t) ?_ ?_
    · rw [← eval_hom]; exact RingHom.mem_ker.mp (hm _ hgQ)
    · rw [← ht, ← hs, ← eval_hom]; exact RingHom.mem_ker.mp (hm _ hfQ)
  ext a
  obtain ⟨p, q, hq, hqa⟩ := hgen a
  have hg := RingHom.mem_ker.mp hqa
  have hf := RingHom.mem_ker.mp (hker ▸ hqa : _ ∈ RingHom.ker f)
  rw [map_sub, map_mul] at hg hf
  have hq0 : g (q.eval₂ sx t) ≠ 0 := fun h => hq (RingHom.mem_ker.mpr h)
  rw [hfg q, hfg p] at hf
  have := sub_eq_zero.mp hf
  have h2 := sub_eq_zero.mp hg
  exact mul_left_cancel₀ hq0 (this.trans h2.symm)

theorem map_generatedSubring {R R' T K : Type} [CommRing R] [CommRing R'] [CommRing T] [CommRing K] (f : R →+* T) (g : R' →+* T)
    (ι : T →+* K) : (SubringGeneratedByImages f g).map ι = Subring.closure (Set.range (ι.comp f) ∪ Set.range (ι.comp g)) := by
  rw [SubringGeneratedByImages, RingHom.map_closure, Set.image_union, RingHom.coe_comp, RingHom.coe_comp, Set.range_comp, Set.range_comp]

end ArtinGaloisProofs.F12_three
