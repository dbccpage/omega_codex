import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.NeatLevels
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology.Glue
variable {G A H M : Type} [Group G] [AddCommGroup A] [Module ℂ A] [AddCommGroup H] [Module ℂ H] [AddCommGroup M] [Module ℂ M] {U V : Subgroup G}

def fix (π : Representation ℂ G A) (U : Subgroup G) : Submodule ℂ A where
  carrier := {x | ∀ u ∈ U, π u x = x}
  zero_mem' := by simp
  add_mem' a b u m := by rw [map_add, a u m, b u m]
  smul_mem' _ _ a u m := by rw [map_smul, a u m]

theorem fix_le {π : Representation ℂ G A} (h : V ≤ U) : fix π U ≤ fix π V := fun _ k u m => k u (h m)

theorem factor (f : M →ₗ[ℂ] A) (g : M →ₗ[ℂ] H) (h : ∀ x, f x = 0 → g x = 0) : ∃ c : A →ₗ[ℂ] H, ∀ x, c (f x) = g x := by
  obtain ⟨l, e⟩ := ((LinearMap.ker f).liftQ f le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  exact ⟨(LinearMap.ker f).liftQ g h ∘ₗ l, fun x => congrArg ((LinearMap.ker f).liftQ g h) (DFunLike.congr_fun e (Submodule.Quotient.mk x))⟩

theorem stable {π : Representation ℂ G A} {B : Submodule ℂ A} (h : ∀ g, ∀ x ∈ B, π g x ∈ B) (r) {x} (m : x ∈ B) : π.asAlgebraHom r x ∈ B := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simpa using B.add_mem a b
  | single g c => simpa using B.smul_mem c (h g x m)

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem mean (c : IsCompact (U : Set G)) (o : IsOpen (V : Set G)) : ∃ e, ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (π : Representation ℂ G M) y,
    (y ∈ fix π V → π.asAlgebraHom e y ∈ fix π U) ∧ (y ∈ fix π U → π.asAlgebraHom e y = y) := by
  obtain ⟨I, _, _, g, e⟩ := L.Op.Cl.exists_mean c o
  refine ⟨(Fintype.card I : ℂ)⁻¹ • ∑ i, .single (g i).1 1, fun π y => ?_⟩
  simp only [map_smul, map_sum, Representation.asAlgebraHom_single_one, LinearMap.smul_apply, LinearMap.sum_apply]
  refine ⟨fun h => Submodule.smul_mem _ _ fun u m => ?_, fun h => ?_⟩
  · simpa using e (π ·.1 y) (fun a b m => by simp [h _ m]) ⟨u, m⟩
  · simp [h _ (g _).2, ← Nat.cast_smul_eq_nsmul ℂ]

theorem move (o : IsOpen (U : Set G)) (r : MonoidAlgebra ℂ G) : ∃ W : Subgroup G, IsOpen (W : Set G) ∧
    ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (π : Representation ℂ G M), ∀ y ∈ fix π U, π.asAlgebraHom r y ∈ fix π W := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => exact ⟨U, o, by simp⟩
  | add _ _ a b =>
    obtain ⟨⟨V, o, a⟩, W, o', b⟩ := And.intro a b
    exact ⟨V ⊓ W, o.inter o', fun π y m => by rw [map_add]; exact add_mem (fix_le inf_le_left (a π y m)) (fix_le inf_le_right (b π y m))⟩
  | single g c =>
    refine ⟨U.comap (MulAut.conj g⁻¹).toMonoidHom, o.preimage (IsTopologicalGroup.continuous_conj _), fun π y h u m => ?_⟩
    simpa using congrArg (c • π g ·) (h _ m)

theorem exists_cl {π : Representation ℂ G A} {ρ : Representation ℂ G H} {B C : Submodule ℂ A} (sB : ∀ g, ∀ x ∈ B, π g x ∈ B) (sC : ∀ g, ∀ x ∈ C, π g x ∈ C)
    (sm : ∀ x ∈ C, ∃ U : Subgroup G, IsOpen (U : Set G) ∧ x ∈ fix π U) (ne : ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∃ x ∈ fix ρ U, x ≠ 0)
    (irr : ∀ S : Submodule ℂ H, (∀ g, ∀ x ∈ S, ρ g x ∈ S) → ∀ x ∈ S, x ≠ 0 → ∀ y, y ∈ S)
    (adm : ∀ U : Subgroup G, IsOpen (U : Set G) → FiniteDimensional ℂ (Representation.invariants (ρ.comp U.subtype)))
    (small : ∀ W : Subgroup G, IsOpen (W : Set G) → ∃ U ≤ W, IsOpen (U : Set G) ∧ IsCompact (U : Set G) ∧ ∀ r,
      (∀ (M : Type) [AddCommGroup M] [Module ℂ M] (π : Representation ℂ G M), ∀ y ∈ fix π U, π.asAlgebraHom r y ∈ fix π U) →
      ∃ cl : A →ₗ[ℂ] H, cl '' {η | η ∈ C ∧ η ∈ fix π U} = fix ρ U ∧
        ∀ η, η ∈ C ∧ η ∈ fix π U → (cl η = 0 ↔ η ∈ B) ∧ cl (π.asAlgebraHom r η) = ρ.asAlgebraHom r (cl η)) :
    ∃ cl : A →ₗ[ℂ] H, (∀ U : Subgroup G, IsCompact (U : Set G) → cl '' {η | η ∈ C ∧ η ∈ fix π U} = fix ρ U) ∧
      ∀ η ∈ C, (cl η = 0 ↔ η ∈ B) ∧ ∀ g, cl (π g η) = ρ g (cl η) := by
  have fin {U : Subgroup G} (o : IsOpen (U : Set G)) : FiniteDimensional ℂ (fix ρ U) :=
    have := adm U o
    Submodule.finiteDimensional_of_le (S₂ := Representation.invariants (ρ.comp U.subtype)) fun _ h u => h u u.2
  obtain ⟨s, z, zC, zB, ann⟩ : ∃ (s : Finset H), ∃ z ∈ C, z ∉ B ∧ ∀ r, (∀ x ∈ s, ρ.asAlgebraHom r x = 0) → π.asAlgebraHom r z ∈ B := by
    obtain ⟨W, o, x, m, n⟩ := ne
    obtain ⟨U, le, o, c, h⟩ := small W o
    obtain ⟨cl, im, k⟩ := h 1 (by simp)
    obtain ⟨z, hz, rfl⟩ := im.ge (fix_le le m)
    obtain ⟨s, sp⟩ := Module.Finite.iff_fg.1 (fin o)
    refine ⟨s, z, hz.1, (k z hz).1.not.1 n, fun r kill => ?_⟩
    obtain ⟨W, oW, mv⟩ := move o r
    obtain ⟨V, le, oV, -, h⟩ := small (U ⊓ W) (o.inter oW)
    rw [le_inf_iff] at le
    obtain ⟨e, he⟩ := mean c oV
    obtain ⟨cl, im, k⟩ := h (r * e) fun M _ _ π y m => by rw [map_mul]; exact fix_le le.2 (mv π _ ((he π y).1 m))
    have zV := hz.imp_right (fix_le le.1 ·)
    have := (k z zV).2
    simp only [map_mul, Module.End.mul_apply, (he π z).2 hz.2] at this
    exact (k _ ⟨stable sC r hz.1, fix_le le.2 (mv π z hz.2)⟩).1.1 <| this.trans <|
      (Submodule.span_le (p := LinearMap.ker (ρ.asAlgebraHom r))).2 kill (sp.ge ((he ρ _).1 (im.le ⟨z, zV, rfl⟩)))
  obtain ⟨x, q, qC, qB, an⟩ : ∃ x, ∃ q ∈ C, q ∉ B ∧ ∀ r, ρ.asAlgebraHom r x = 0 → π.asAlgebraHom r q ∈ B := by
    by_contra n
    induction s using Finset.cons_induction with
    | empty => exact zB (by simpa using ann 1)
    | cons x s _ ih => exact ih fun t k => by_contra fun m => n ⟨ρ.asAlgebraHom t x, _, stable sC t zC, m, fun r e => by
        simpa using ann (r * t) (by simp +contextual [e, k])⟩
  have gen {x} (n : x ≠ 0) : ∀ y, ∃ r, ρ.asAlgebraHom r x = y := irr (LinearMap.range (ρ.asAlgebraHom.toLinearMap.flip x))
    (by rintro g _ ⟨r, rfl⟩; exact ⟨.single g 1 * r, by simp⟩) x ⟨1, by simp⟩ n
  have x0 : x ≠ 0 := fun e => qB (by simpa [e] using an 1)
  obtain ⟨cl, cB, cq⟩ : ∃ cl : A →ₗ[ℂ] H, (∀ b ∈ B, cl b = 0) ∧ ∀ r, cl (π.asAlgebraHom r q) = ρ.asAlgebraHom r x := by
    obtain ⟨c, e⟩ := factor (B.mkQ ∘ₗ π.asAlgebraHom.toLinearMap.flip q) (ρ.asAlgebraHom.toLinearMap.flip x) fun r m => by_contra fun n => by
      obtain ⟨t, e⟩ := gen (x := ρ.asAlgebraHom r x) n x
      exact qB (by simpa using B.add_mem (an (1 - t * r) (by simp [e])) (stable sB t ((Submodule.Quotient.mk_eq_zero B).1 m)))
    exact ⟨c ∘ₗ B.mkQ, fun b m => by simp [(Submodule.Quotient.mk_eq_zero B).2 m], e⟩
  have onto {U : Subgroup G} (c : IsCompact (U : Set G)) : ↑(fix ρ U) ⊆ cl '' {η | η ∈ C ∧ η ∈ fix π U} := fun y m => by
    obtain ⟨r, rfl⟩ := gen x0 y
    obtain ⟨V, o, k⟩ := sm _ (stable sC r qC)
    obtain ⟨e, he⟩ := mean c o
    exact ⟨_, ⟨stable sC (e * r) qC, by simpa using (he π _).1 k⟩, by rw [cq, map_mul]; exact (he ρ _).2 m⟩
  have inj (η) (m : η ∈ C) (z : cl η = 0) : η ∈ B := by
    obtain ⟨W, o, f⟩ := sm η m
    obtain ⟨U, le, o, c, h⟩ := small W o
    obtain ⟨d, im, k⟩ := h 1 (by simp)
    have := fin o
    obtain ⟨ψ, e⟩ := factor (d ∘ₗ (C ⊓ fix π U).subtype) (cl ∘ₗ (C ⊓ fix π U).subtype) fun y z => cB _ ((k y y.2).1.1 z)
    obtain ⟨pr, hp⟩ := factor (fix ρ U).subtype .id fun _ e => Subtype.ext e
    have : Function.Injective (pr ∘ₗ ψ ∘ₗ (fix ρ U).subtype) := LinearMap.injective_iff_surjective.2 fun y => by
      obtain ⟨θ, m, s⟩ := onto c y.2
      exact ⟨⟨_, im.le ⟨θ, m, rfl⟩⟩, (congrArg pr ((e ⟨θ, m⟩).trans s)).trans (hp y)⟩
    have m := And.intro m (fix_le le f)
    exact (k η m).1.1 (congrArg Subtype.val ((injective_iff_map_eq_zero _).1 this ⟨_, im.le ⟨η, m, rfl⟩⟩ ((congrArg pr ((e ⟨η, m⟩).trans z)).trans pr.map_zero)))
  have eqv (η) (m : η ∈ C) (g) : cl (π g η) = ρ g (cl η) := by
    obtain ⟨r, e⟩ := gen x0 (cl η)
    have := cB _ (sB g _ (inj _ (C.sub_mem m (stable sC r qC)) (by simp [cq, e])))
    rw [map_sub, map_sub, sub_eq_zero] at this
    simpa [this, e] using cq (.single g 1 * r)
  refine ⟨cl, fun U c => (onto c).antisymm' ?_, fun η m => ⟨⟨inj η m, cB η⟩, eqv η m⟩⟩
  rintro _ ⟨η, m, rfl⟩ u k
  rw [← eqv η m.1, m.2 u k]

end ArtinSoluble.X.CuspidalCohomology.Glue
