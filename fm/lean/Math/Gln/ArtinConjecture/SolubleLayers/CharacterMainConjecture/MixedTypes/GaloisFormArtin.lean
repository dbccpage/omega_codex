import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.GaloisFormSymbols
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ArtinFormalism

noncomputable section
namespace ArtinSoluble.C.Mix.GaloisFormGerms
open Iwasawa System PowerSeries Lines

section
variable (W : Type) {G : Type} [CommRing W] [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem graph_of (n : ℕ) (g : G) : push W (graphPow n) (of W g) = push W (.inl G G) (of W g) ^ n * push W (graphPow 0) (of W g) := by
  rw [push_of, push_of, push_of, ← (of W).map_pow, ← (of W).map_mul]; exact congrArg _ (by simp)
theorem of_pair (g : G × G) : of W g = push W (graphPow 1) (of W g.1) * push W (graphPow 0) (of W (g.1⁻¹ * g.2)) := by
  rw [push_of, push_of, ← (of W).map_mul]; exact congrArg _ (by simp)
end

variable {p : ℕ} [Fact p.Prime] {K L : LimitField p} {T Z : Set (Place p)} {z : Place p} {ι : Type} [Fintype ι] [DecidableEq ι]
  {χ ψ : K.toSubgroup →* (𝕌 p)ˣ} (df : Gal.Defect K T Z z (Fintype.card ι)) (hψ : IsCh T ψ)
  (hL : ∀ g : K.toSubgroup, ↑g ∈ L ↔ ψ g = 1) {τ : Fin (orderOf ψ) → 𝔾 p} (hτ : IsCosetReps K.toSubgroup L τ)
include df hψ hL

theorem artin_rings {Λ Λ' A S : Type} [CommRing Λ] [CommRing Λ'] [CommRing A] [CommRing S] [CA.IsCNL Λ] [CA.IsCNL Λ'] [CA.IsCNL A] [Nontrivial S]
    {U : K.toSubgroup →* Λˣ} {U' : L.toSubgroup →* Λ'ˣ} (r : (MatRep.ofChar U).IsRep Λ T) (r' : (MatRep.ofChar U').IsRep Λ' T)
    {Δ : (ι → 𝔾 p) → Λ} {Δ' : (ι × Fin (orderOf ψ) → 𝔾 p) → Λ'} (h : Gal.IsGal Λ (.ofChar U) T Z z Δ) (h' : Gal.IsGal Λ' (.ofChar U') T Z z Δ')
    (Φ : A →+* S) (j : ℕ → Λ →+* A) (j' : Λ' →+* A) (i : Λ →+* A) (f : Λ →+* 𝕌 p) (lj : ∀ n, IsLocalHom (j n)) (lj' : IsLocalHom j')
    (hf : ∀ g, f (U g) = ψ g) (h0 : ∀ x, f x = 0 → Φ (i x) = 0) (hj : ∀ n g, j n (U g) = i (U g) ^ n * j 0 (U g))
    (hj' : ∀ g, j' (U' g) = j 0 (U (Subgroup.inclusion hτ.le g))) :
    ∃ u, IsUnit u ∧ ∀ (e : S →+* (𝕌 p)⟦X⟧) (φ' : Λ' →+* (𝕌 p)⟦X⟧) (φ : ℕ → Λ →+* (𝕌 p)⟦X⟧) (c : ι → 𝔾 p →₀ 𝕌 p),
      (∀ x, e (Φ (j' x)) = φ' x) → (∀ n x, e (Φ (j n x)) = φ n x) → (∀ i, ∀ g ∈ (c i).support, g ∈ L ∧ φ' (U' (inK _ g)) = 1) →
      ap φ' Δ' (fun x => (c x.1).mapDomain fun g => τ x.2 * g * (τ x.2)⁻¹) = e (Φ u) * ∏ n : Fin (orderOf ψ), ap (φ n) Δ c := by
  obtain ⟨R, _, q, Ψ, sq, hq, q0⟩ : ∃ (R : Type) (_ : CommRing R) (q : A →+* R) (Ψ : R →+* S), Function.Surjective q ∧
      (∀ x, Ψ (q x) = Φ x) ∧ ∀ x, Φ x = 0 → q x = 0 :=
    ⟨Φ.range, inferInstance, Φ.rangeRestrict, Φ.range.subtype, Φ.rangeRestrict_surjective, fun _ => rfl, fun _ h => Subtype.ext h⟩
  have := Ψ.domain_nontrivial
  have := IsLocalRing.of_surjective' q sq
  have := RingHom.ker_isPrime f
  let _ := q.toAlgebra
  obtain ⟨u, H⟩ := Gal.IsDet.artin (A := A) (ρ := (MatRep.ofChar U).map (q.comp (j 0))) (Δ' := q.comp j' ∘ Δ') (Δ := fun n => q.comp (j n.1) ∘ Δ) df hτ.le
    (fun w hw g hg => (hL ⟨g, hg.2⟩).2 (hψ.unr w hw _ hg.1)) ((r.localHom (j 0)).base R)
    (Ideal.Quotient.lift (RingHom.ker f) (q.comp i) fun x k => q0 _ (h0 x k))
    (η := fun n => (Units.map (Ideal.Quotient.mk _).toMonoidHom).comp (U ^ n.1))
    (fun a b e => Fin.ext (pow_injOn_Iio_orderOf a.2 b.2 (MonoidHom.ext fun g => Units.ext (by
      simpa [hf] using congrArg (fun x => f.kerLift (Units.val x)) (DFunLike.congr_fun e g)))))
    (fun n g hg => Units.ext (f.kerLift_injective (by simp [hf, (hL g).1 hg]))) hτ
    (by
      refine (congrArg (Gal.IsGal A · T Z z _) ?_).mp (h'.map (df.level.mono hτ.le).toIsPrimeSet (fun g k => df.stable g (hτ.le k)) r' (q.comp j') j' fun _ => rfl)
      exact MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [hj'])
    fun n => by
      refine (congrArg (Gal.IsGal A · T Z z _) ?_).mp (h.map df.level.toIsPrimeSet df.stable r (q.comp (j n)) (j n) fun _ => rfl)
      exact MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [hj n]
  obtain ⟨v, hv⟩ := sq u
  refine ⟨v, (IsLocalHom.of_surjective q sq).1 _ (hv ▸ u.isUnit), fun e φ' φ c e1 e2 hc => ?_⟩
  have := H _ (e.comp Ψ) (fun i => (c i).mapRange (algebraMap _ _) (map_zero _)) fun i =>
    ⟨fun g k => ⟨trivial, (hc i g (Finsupp.support_mapRange k)).1⟩, (Gal.val_eq _ _).trans (Finset.sum_eq_zero fun g k => mul_eq_zero_of_right _ (by
      have := (hc i g (Finsupp.support_mapRange k)).2
      rw [← e1, hj', ← hq] at this
      simpa [sub_eq_zero, mvec, Matrix.mulVec, dotProduct] using this))⟩
  simpa only [ap, ← hv, Function.comp_def, RingHom.comp_apply, hq, e1, e2, Finsupp.mapDomain_mapRange _ _ _ _ (map_add (algebraMap (𝕌 p) (𝕌 p)⟦X⟧))] using this

variable {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W]

theorem artin_groups {G G' : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFiniteZpModule p G]
    [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {U : K.toSubgroup →* (Iwasawa W G)ˣ} {U' : L.toSubgroup →* (Iwasawa W G')ˣ}
    (r : (MatRep.ofChar U).IsRep (Iwasawa W G) T) (r' : (MatRep.ofChar U').IsRep (Iwasawa W G') T)
    {Δ : (ι → 𝔾 p) → _} {Δ' : (ι × Fin (orderOf ψ) → 𝔾 p) → _} (h : Gal.IsGal (Iwasawa W G) (.ofChar U) T Z z Δ)
    (h' : Gal.IsGal (Iwasawa W G') (.ofChar U') T Z z Δ') (π : K.toSubgroup → G) (hπ : ∀ g, (U g).1 = of W (π g)) (m : G' →ₜ* G)
    (hm : ∀ g, push W m (U' g).1 = (U (Subgroup.inclusion hτ.le g)).1) (f : ℕ → Iwasawa W G →ₐ[W] 𝕌 p) (sm : ∀ n, Smooth (f n))
    (f' : _) (hf' : (f 0).comp (push W m) = f') (f₁ : Iwasawa W G →ₐ[W] 𝕌 p) (h1 : ∀ g, f₁ (of W (π g)) = ψ g) (c : ι → 𝔾 p →₀ 𝕌 p)
    (Φ : Iwasawa W (G × G) →+* (PolyFn (𝕌 p) (Dir p G))⟦X⟧) (hΦ : ∀ n x, Φ (push W (graphPow n) x) = tay p (f n) x)
    (h0 : ∀ x, f₁ x = 0 → Φ (push W (.inl _ _) x) = 0) :
    ∃ u, ‖u‖ = 1 ∧ ∀ l : Dir p G, (∀ i, ∀ g ∈ (c i).support, g ∈ L ∧ ser f' (l.comp m) (U' (inK _ g)) = 1) → ∃ q, constantCoeff q = u ∧
      ap (ser f' (l.comp m)) Δ' (fun x => (c x.1).mapDomain fun g => τ x.2 * g * (τ x.2)⁻¹) = q * ∏ n : Fin (orderOf ψ), ap (ser (f n) l) Δ c := by
  obtain ⟨u, hu, H⟩ := artin_rings df hψ hL hτ r r' h h' Φ (fun n => (push W (graphPow n)).toRingHom) (push W ((graphPow 0).comp m)).toRingHom
    (push W (.inl G G)).toRingHom f₁.toRingHom (fun _ => local_push (p := p) _) (local_push (p := p) _) (fun g => by rw [hπ]; exact h1 g) h0
    (fun n g => by rw [hπ]; exact graph_of W n (π g)) fun g => by rw [← hm]; exact (push_push ..).symm
  have k (n x) : PolyFn.ev 1 (constantCoeff (Φ (push W (graphPow n) x))) = f n x := by
    rw [hΦ, (sm n).constantCoeff_tay]; simp
  obtain ⟨F, hF⟩ : ∃ F : Iwasawa W (G × G) →ₐ[W] 𝕌 p, ∀ x, F x = PolyFn.ev 1 (constantCoeff (Φ x)) :=
    ⟨⟨(PolyFn.ev 1).toRingHom.comp (constantCoeff.comp Φ), fun a => by
      have := k 0 (algebraMap _ _ a); rwa [AlgHom.commutes, AlgHom.commutes] at this⟩, fun _ => rfl⟩
  obtain ⟨⟨U, U1⟩, V, V1⟩ := And.intro (sm 0) (sm 1)
  refine ⟨F u, norm_unit ⟨(U ⊓ V).prod U, fun g hg => ?_⟩ hu, fun l hc => ⟨_, ?_,
    H (PowerSeries.map (PolyFn.ev l).toRingHom) _ (fun n => ser (f n) l) c (fun x => ?_) (fun n x => ?_) hc⟩⟩
  · rw [of_pair W g,
      map_mul F, hF, hF, k, k, V1 _ hg.1.2, U1 _ (mul_mem (inv_mem hg.1.1) hg.2), mul_one]
  · obtain ⟨a, -, e⟩ := PolyFn.eq_of_isUnit ((hu.map Φ).map constantCoeff)
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hF, e]; simp
  · change PowerSeries.map _ (Φ (push W _ _)) = _
    rw [← push_push, hΦ, (sm 0).ev_tay, ser_push, hf']
  · exact (congrArg _ (hΦ n x)).trans ((sm n).ev_tay l x)

theorem artin_ser (hχ : IsCh T χ) {Δ : (ι → 𝔾 p) → _} {Δ' : (ι × Fin (orderOf ψ) → 𝔾 p) → _}
    (h : Gal.IsGal (Iwasawa W (Cl K.toSubgroup T)) (.ofChar (universalChar W K.toSubgroup T)) T Z z Δ)
    (h' : Gal.IsGal (Iwasawa W (Cl L.toSubgroup T)) (.ofChar (universalChar W L.toSubgroup T)) T Z z Δ') (c : ι → 𝔾 p →₀ 𝕌 p) :
    ∃ u, ‖u‖ = 1 ∧ ∀ l : Dir p (Cl K.toSubgroup T),
      letI φ := ser (pt W T (χ.comp (Subgroup.inclusion hτ.le))) (l.comp (Cl.map hτ.le subset_rfl))
      (∀ i, ∀ g ∈ (c i).support, g ∈ L ∧ φ (universalChar W L.toSubgroup T (inK _ g)) = 1) → ∃ q, constantCoeff q = u ∧
      ap φ Δ' (fun x => (c x.1).mapDomain fun g => τ x.2 * g * (τ x.2)⁻¹) = q * ∏ n : Fin (orderOf ψ), ap (ser (pt W T (χ * ψ ^ n.1)) l) Δ c := by
  have := zpFinite hχ.level
  have := zpFinite (hχ.level.mono hτ.le)
  obtain ⟨Φ, hΦ, h0⟩ := exists_common (W := W) hχ hψ
  have sm (n) := (hχ.mul (hψ.pow n)).smooth (W := W)
  have e := (hχ.res hτ.le).eq_pt ((pt W T (χ * ψ ^ 0)).comp (push W (Cl.map hτ.le (subset_refl T)))) fun g => by
    rw [pow_zero ψ, mul_one χ]; simp [hχ.pt_of]
  have H := artin_groups (W := W) (G := Cl K.toSubgroup T) (G' := Cl L.toSubgroup T) df hψ hL hτ (isRep_universalChar W hχ.level) (isRep_universalChar W (hχ.level.mono hτ.le)) h h'
    (toCl _ T) (fun _ => rfl) (Cl.map hτ.le (subset_refl T)) (by simp) (fun n => pt W T (χ * ψ ^ n)) sm _ e (pt W T ψ) hψ.pt_of c
  exact H Φ hΦ h0

end ArtinSoluble.C.Mix.GaloisFormGerms
