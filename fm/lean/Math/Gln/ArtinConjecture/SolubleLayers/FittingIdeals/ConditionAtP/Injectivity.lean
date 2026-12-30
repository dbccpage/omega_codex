import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Representability.FreeFunctor

namespace ArtinSoluble.R.Lift
open Function

theorem exists_form {k M : Type} [CommRing k] [AddCommGroup M] [Module k M] [Module.Finite k M] [Module.Projective k M]
    (hk : ∀ a : k, ¬ IsUnit a → IsNilpotent a) {N : Submodule k M} (fg : N.FG) (ne : N ≠ ⊤) : ∃ φ : M →ₗ[k] k, φ ≠ 0 ∧ ∀ x ∈ N, φ x = 0 := by
  obtain ⟨P, hP, le⟩ := (eq_top_or_exists_le_coatom N).resolve_left ne
  obtain ⟨𝔪, max, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 hP)
  obtain ⟨φ, h⟩ := Module.projective_lifting_property 𝔪.mkQ (e.toLinearMap ∘ₗ P.mkQ) 𝔪.mkQ_surjective
  replace h : ∀ x, φ x ∈ 𝔪 ↔ x ∈ P := fun x => by simpa [Ideal.Quotient.eq_zero_iff_mem] using congr($h x = 0)
  obtain ⟨x, hx⟩ := not_forall.1 (mt Submodule.eq_top_iff'.2 hP.1)
  have u : IsUnit (φ x) := by_contra fun n => hx ((h x).1 (nilradical_le_prime 𝔪 (hk _ n)))
  obtain ⟨n, hn⟩ := (Ideal.FG.isNilpotent_iff_le_nilradical (fg.map φ)).2 (Submodule.map_le_iff_le_comap.2 fun y m =>
    hk _ fun u => max.ne_top (𝔪.eq_top_of_isUnit_mem ((h y).2 (le m)) u))
  induction n with
  | zero => exact (max.ne_top (top_unique (by simp at hn; simp [hn]))).elim
  | succ n ih =>
    refine (em _).elim ih fun ne => ?_
    obtain ⟨c, m, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    exact ⟨c • φ, fun e => c0 (u.mul_left_eq_zero.1 congr($e x)), fun y hy => hn.le (by rw [pow_succ]; exact Ideal.mul_mem_mul m ⟨y, hy, rfl⟩)⟩

theorem Fn.Frame.injective {C ι : Type} [CommRing C] [Fintype ι] {V M : Fn C} {𝔫 : Ideal C} (Φ : V.Frame 𝔫 ι)
    (hk : ∀ a : C ⧸ 𝔫, ¬ IsUnit a → IsNilpotent a) {n : ℕ} (hn : n ≠ 0) (hV : V.IsExact (𝔫 ^ n) 𝔫) (hM : M.IsExact (𝔫 ^ n) 𝔫) (α : V.Hom M)
    (inj : Injective (α.app (C ⧸ 𝔫))) : ∀ (E : Type) [AddCommGroup E] [Module C E], Kills (𝔫 ^ n) E → Injective (α.app E) := by
  classical
  have kk := (kills_quot 𝔫).anti (Ideal.pow_le_self hn)
  have kP : Kills (𝔫 ^ n) (ι → C ⧸ 𝔫) := fun a m x => funext fun i => kk a m _
  have one (E : Type) [AddCommGroup E] [Module C E] (k : Kills 𝔫 E) : Injective (α.app E) := by
    have tor : Module.IsTorsionBySet C E 𝔫 := fun x a => k a a.2 x
    let := tor.module
    have nE : Nil 𝔫 E := ⟨n, k.anti (Ideal.pow_le_self hn)⟩
    have nP : Nil 𝔫 (ι → C ⧸ 𝔫) := ⟨n, kP⟩
    refine (injective_iff_map_eq_zero _).2 ((Φ.iso nE).surjective.forall.2 fun x hx => ?_)
    let b := Pi.basisFun (C ⧸ 𝔫) ι
    obtain ⟨f, rfl⟩ : ∃ f : (ι → C ⧸ 𝔫) →ₗ[C ⧸ 𝔫] E, f.restrictScalars C ∘ b = x := ⟨b.constr ℕ x, funext (b.constr_basis ℕ x)⟩
    suffices f = 0 from this ▸ map_zero (Φ.iso _)
    by_contra f0
    rw [← Φ.nat nP, α.nat] at hx
    let K := LinearMap.ker (f.restrictScalars C)
    obtain ⟨y, hy⟩ := hM.half _ _ kP K.injective_subtype K.mkQ_surjective (LinearMap.exact_subtype_mkQ K) (α.app _ (Φ.iso nP b))
      (hM.mono (K.liftQ _ le_rfl) (k.anti (Ideal.pow_le_self hn)) (LinearMap.ker_eq_bot.1 (K.ker_liftQ_eq_bot _ _ le_rfl))
        (by rwa [M.map_map, map_zero]))
    obtain ⟨y, rfl⟩ := hM.epi (Finsupp.lsum C fun x : K => (Kills.sub (J := 𝔫) (fun a m x => funext fun i => kills_quot 𝔫 a m (x i)) K).point x)
      (kk.finsupp K) (fun x => ⟨Finsupp.single x 1, by simp⟩) y
    obtain ⟨s, hs⟩ := hM.finitary _ y
    obtain ⟨φ, φ0, hφ⟩ := exists_form hk (Submodule.fg_span (R := C ⧸ 𝔫) (s.finite_toSet.image Subtype.val))
      fun e => f0 (LinearMap.ext_on e (by rintro _ ⟨x, -, rfl⟩; exact x.2))
    have : Φ.iso (nil_one 𝔫) (φ.restrictScalars C ∘ b) = 0 := inj (by
      rw [← Φ.nat nP, α.nat, ← hy, ← hs, M.map_map, M.map_map, map_sum, map_zero]
      refine Finset.sum_eq_zero fun i m => ?_
      rw [M.map_map, show _ ∘ₗ Finsupp.lsingle i = 0 from ?_, map_zero]; rfl
      ext; simpa using hφ i (Submodule.subset_span ⟨i, m, rfl⟩))
    exact φ0 (b.ext (congrFun ((LinearEquiv.map_eq_zero_iff _).1 this)))
  refine devissage le_rfl _ (fun ι => one _ ((kills_quot 𝔫).finsupp ι)) (fun _ _ _ _ _ _ f s k _ => one _ (k.of_surjective f s))
    fun E _ _ N k h1 h2 => (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := hV.half _ _ k N.injective_subtype N.mkQ_surjective (LinearMap.exact_subtype_mkQ N) x (h2 (by simp [α.nat, hx]))
  rw [show y = 0 from h1 (hM.mono _ k N.injective_subtype (by rw [← α.nat, hx]; simp)), map_zero]

end ArtinSoluble.R.Lift
