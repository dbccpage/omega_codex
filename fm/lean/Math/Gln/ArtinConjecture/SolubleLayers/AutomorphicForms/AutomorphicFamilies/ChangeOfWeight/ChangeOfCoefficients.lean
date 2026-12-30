import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.ChangeOfWeight.OrdinaryPart
noncomputable section
namespace ArtinSoluble.X.ChangeOfWeight₂
open ArtinGalois.Fam CategoryTheory ArtinGaloisProofs.LevelMatchingDescent ArtinGaloisProofs.LevelInclusion
variable {R : Type} [CommRing R]

open groupCohomology in
theorem transfer {G ι Ω : Type} [Group G] {X Y : Rep.{0} R G} (fX : ∀ i, Finite (groupCohomology X i)) (fY : ∀ i, Finite (groupCohomology Y i))
    {U : ι → (X ⟶ X)} {U' : ι → (Y ⟶ Y)} {T : Ω → (X ⟶ X)} {T' : Ω → (Y ⟶ Y)} (a : X ⟶ Y) (aU : ∀ w, U w ≫ a = a ≫ U' w) (aT : ∀ w, T w ≫ a = a ≫ T' w)
    (c : ∀ w, (∀ v, U v ≫ U w = U w ≫ U v) ∧ ∀ v, T v ≫ U w = U w ≫ T v) (c' : ∀ w, (∀ v, U' v ≫ U' w = U' w ≫ U' v) ∧ ∀ v, T' v ≫ U' w = U' w ≫ T' v)
    (l) (ker : ∀ x, a.hom x = 0 → (fold U l).hom x = 0) (im : ∀ y, ∃ x, a.hom x = (fold U' l).hom y) {P op}
    (m : Matches P _ ι Empty (fun w => (cochainsFunctor R G).map (U' w)) (·.elim) Ω op fun t => (cochainsFunctor R G).map (T' t)) :
    Matches P _ ι Empty (fun w => (cochainsFunctor R G).map (U w)) (·.elim) Ω op fun t => (cochainsFunctor R G).map (T t) := by
  obtain ⟨b, ab, ba, k⟩ := exists_back a (fold_incl U U' a aU l) ker im
  have fX (i) : Finite (((cochainsFunctor R G).obj X).homology i) := fX i
  have fY (i) : Finite (((cochainsFunctor R G).obj Y).homology i) := fY i
  generalize cochainsFunctor R G = F at m fX fY ⊢
  refine matches_down _ _ _ _ _ _ _ (F.map a) (F.map b) (fun w => fmap_comm F (aU w)) (·.elim)
    (fun w => fmap_comm F (k _ _ (aU w) (fold_comm _ _ l fun v _ => (c v).1 w) (fold_comm _ _ l fun v _ => (c' v).1 w))) (·.elim)
    (fun w => fmap_comm F (k _ _ (aT w) (fold_comm _ _ l fun v _ => (c v).2 w) (fold_comm _ _ l fun v _ => (c' v).2 w))) (fun i => ?_) (fun i => ?_) m
  · rw [← F.map_comp, ba, ← fold_append, map_fold]
    exact (fold_good (κ := Empty) (fun w => F.map (U' w)) _ id (fun v w => fmap_comm F ((c' w).1 v)) (fun _ => (·.elim)) i (l ++ l)).2
  · rw [← F.map_comp, ab, ← fold_append, map_fold]
    exact fold_onto (κ := Empty) (fun w => F.map (U w)) _ id (fun v w => fmap_comm F ((c w).1 v)) (fun _ => (·.elim)) i (l ++ l)

variable {B : Base} {D : Datum B} {cc : ℕ} {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem exists_hom {K : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R K M} {σ : Representation R K N} (α : M →ₗ[R] N) (eq : ∀ u x, α (ρ u x) = σ u (α x)) :
    ∃ a : FuR D K ρ ⟶ FuR D K σ, (∀ f g, (a.hom f).1 g = α (f.1 g)) ∧ ∀ f : Fu D K σ, (∀ g, f.1 g ∈ α.range) → ∃ x, a.hom x = f := by
  refine ⟨Rep.ofHom ⟨(α.compLeft _).restrict fun f m u g => (congrArg α (m u g)).trans (eq ..), fun _ => rfl⟩, fun _ _ => rfl, fun f m => ?_⟩
  choose x e using m
  choose k hk using QuotientGroup.mk_out_eq_mul K
  refine ⟨⟨fun g => ρ (k g) (x (g * k g)), fun u g => ?_⟩, Subtype.ext (funext fun g => (eq ..).trans (by rw [e, f.2, σ.self_inv_apply]))⟩
  have : k (g * u) = u⁻¹ * k g := eq_inv_mul_of_mul_eq (Subtype.ext (mul_left_cancel (a := g) (by
    rw [K.coe_mul, ← mul_assoc, ← hk, ← hk, QuotientGroup.mk_mul_of_mem _ u.2])))
  simp [this, mul_assoc]

variable {π : ∀ w : PP D, w.1.adicCompletion D.K} {ρ : Representation R (LevelSubgroup D 0 cc) M} {z : PP D → Module.End R M}
  {T : PlaceOutsideLevel D 0 → Fin D.N → (FuR D _ ρ ⟶ FuR D _ ρ)} {U : PP D → (FuR D _ ρ ⟶ FuR D _ ρ)} (pos : 1 ≤ cc) (h : Sys π ρ z T U)
include pos h

theorem Sys.change [Finite M] [Finite N] {σ : Representation R (LevelSubgroup D 0 cc) N} {z' T' U'} (h' : Sys π σ z' T' U') (α : M →ₗ[R] N)
    (eq : ∀ u x, α (ρ u x) = σ u (α x)) (ez : ∀ w x, α (z w x) = z' w (α x)) {l} (nd : l.Nodup) {s : R} (nil : IsNilpotent s) {β : N →ₗ[R] M}
    {E : Module.End R M} {E' : Module.End R N} (e : zs z l = β ∘ₗ α + s • E) (e' : zs z' l = α ∘ₗ β + s • E') {P op}
    (m : Matches P (LevelCochainComplex₃ D _ σ) (PP D) Empty (fun w => cochainMapOfHom D (U' w)) (·.elim) (PlaceOutsideLevel D 0 × Fin D.N) op fun t => cochainMapOfHom D (T' t.1 t.2)) :
    Matches P (LevelCochainComplex₃ D _ ρ) (PP D) Empty (fun w => cochainMapOfHom D (U w)) (·.elim) (PlaceOutsideLevel D 0 × Fin D.N) op fun t => cochainMapOfHom D (T t.1 t.2) := by
  obtain ⟨a, ea, onto⟩ := exists_hom α eq
  obtain ⟨k, nil⟩ := nil
  have key {w t A A' ψ ψ'} (s : ArtinGaloisProofs.OperatorSupportExpansion.IsSupportedOnPlaces (· = w) t) (d : IsDoubleCosetOperatorOnReps D _ ρ t A ψ) (d' : IsDoubleCosetOperatorOnReps D _ σ t A' ψ') (c : ∀ x, α (A x) = A' (α x)) : ψ ≫ a = a ≫ ψ' := by
    obtain ⟨S, u, -, e⟩ := expand (R := R) pos s
    ext f g
    refine (ea (ψ.hom f) g).trans (.trans ?_ (e d' (a.hom f) g).symm)
    rw [e d, map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [eq, c, ea]
  have ker (j) (f : Fu D _ ρ) (m : ∀ g, α (f.1 g) = 0 ∧ s ^ j • f.1 g = 0) : (fold U (List.replicate j l).flatten).hom f = 0 := by
    induction j generalizing f with
    | zero => exact Subtype.ext (funext fun g => (one_smul R (f.1 g)).symm.trans (pow_zero s ▸ (m g).2))
    | succ j ih =>
      rw [List.replicate_succ, List.flatten_cons, fold_append]
      refine ih _ (h.fold_mem pos (K := α.ker ⊓ .torsionBy R M (s ^ j)) (fun u x ⟨(p : α x = 0), (q : s ^ j • x = 0)⟩ =>
        ⟨by simp [eq, p], show s ^ j • ρ u x = 0 by rw [← map_smul, q, map_zero]⟩) nd f fun g => ⟨?_, ?_⟩)
      · exact List.foldrRecOn (motive := fun Z : Module.End R M => ∀ x, α x = 0 → α (Z x) = 0) l _ (b := 1) (fun _ => id)
          (fun _ c w _ x e => c (z w x) (by rw [ez, e, map_zero])) _ (m g).1
      · change s ^ j • zs z l (f.1 g) = 0
        rw [e]; simpa [(m g).1, smul_smul, ← pow_succ] using congrArg E (m g).2
  have im (j) (f : Fu D _ σ) (g) : ((fold U' (List.replicate j l).flatten).hom f).1 g ∈ (α.coprod (s ^ j • .id)).range := by
    induction j generalizing g with
    | zero => exact ⟨(0, f.1 g), show _ = f.1 g by simp⟩
    | succ j ih =>
      rw [List.replicate_succ', List.flatten_concat, fold_append]
      refine h'.fold_mem pos (K := (α.coprod (s ^ (j + 1) • .id)).range) (fun u _ ⟨x, e⟩ => ⟨(ρ u x.1, σ u x.2), by simp [← e, eq]⟩) nd ((fold U' _).hom f) (fun g => ?_) g
      obtain ⟨x, ex⟩ := ih g
      rw [← ex, LinearMap.coprod_apply, map_add]
      refine add_mem ?_ ⟨(s ^ j • β x.2, E' x.2), by rw [e']; simp [smul_smul, pow_succ, mul_comm]⟩
      exact List.foldrRecOn (motive := fun Z : Module.End R N => ∀ x, Z (α x) ∈ (α.coprod (s ^ (j + 1) • .id)).range) l _ (b := 1) (fun x => ⟨(x, 0), by simp⟩)
        (fun _ c w _ x => by rw [Module.End.mul_apply, ← ez]; exact c _) _
  refine transfer (ArtinGaloisProofs.LevelCohomologyFinite.finite_level D 0 cc pos · M ρ) (ArtinGaloisProofs.LevelCohomologyFinite.finite_level D 0 cc pos · N σ) (U := U) (U' := U')
    (T := fun t : PlaceOutsideLevel D 0 × Fin D.N => T t.1 t.2) (T' := fun t => T' t.1 t.2) a (fun w => ?_) (fun v => ?_)
    (fun w => (h.comm pos w).imp_right fun c (t : PlaceOutsideLevel D 0 × Fin D.N) => c t.1 t.2) (fun w => (h'.comm pos w).imp_right fun c (t : PlaceOutsideLevel D 0 × Fin D.N) => c t.1 t.2) _
    (fun f e => ker k f fun g => ⟨by rw [← ea, e]; rfl, by rw [nil, zero_smul]⟩) (fun f => onto _ fun g => ?_) m
  · obtain ⟨t, l⟩ := h.exists_z w
    exact key l.2 ((h.uw w).2 t l) ((h'.uw w).2 t l) (ez w)
  · obtain ⟨p, u, t, l⟩ := exists_t v.1.1 (v.2.1 + 1)
    exact key l.2 (h.top _ _ p u t l) (h'.top _ _ p u t l) fun _ => rfl
  · have := im k f g
    rwa [nil, zero_smul, LinearMap.range_coprod, LinearMap.range_zero, sup_bot_eq] at this
end ArtinSoluble.X.ChangeOfWeight₂
