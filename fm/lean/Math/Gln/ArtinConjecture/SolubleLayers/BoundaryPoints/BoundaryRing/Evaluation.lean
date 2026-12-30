import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.AutomaticContinuity

namespace ArtinSoluble.D.BoundaryPointRing

open P P.Disc IsLocalRing

variable {p : ℕ} [Fact p.Prime] {O R σ : Type} [CommRing O] [Algebra O (PadicAlgCl p)] [CommRing R] [Algebra O R] [Fintype σ]
  [IsInt p O] [CA.IsCNL O] [IsDomain O] [CA.IsCNL R] [Nonempty (R →ₐ[O] O)]

theorem norm_char_sub (χ : Chars p σ) (g) : ‖(χ g).1 - 1‖ < 1 := by
  have h : Continuous fun a : ℤ_[p] => Multiplicative.ofAdd (a • g.toAdd) := continuous_ofAdd.comp (by fun_prop)
  have k : Continuous fun g => (χ g).1 := by fun_prop
  obtain ⟨κ, e⟩ : ∃ κ : AddChar ℤ_[p] (PadicAlgCl p), ∀ a, (χ (.ofAdd (a • g.toAdd))).1 = κ a :=
    ⟨⟨fun a => (χ (.ofAdd (a • g.toAdd))).1, by simp, by simp [add_smul]⟩, fun _ => rfl⟩
  have k := k.comp' h
  simp only [e] at k
  have := norm_addChar_lt κ k
  rwa [← e, one_smul, ofAdd_toAdd] at this

theorem exists_point (x : R →ₐ[O] PadicAlgCl p) (χ : Chars p σ) : ∃ f : Iwasawa R (Multiplicative (σ → ℤ_[p])) →+* PadicAlgCl p,
    (∀ r, ‖f r‖ ≤ 1) ∧ (∀ a, f (algebraMap R _ a) = x a) ∧ ∀ g, f (Iwasawa.of R g) = χ g := by
  obtain ⟨n, t, t1, t2⟩ := pt_gen x
  obtain ⟨A, fin, hA⟩ : ∃ A : Subalgebra ℤ_[p] (PadicAlgCl p), A.toSubmodule.FG ∧ Set.range (Sum.elim t (coord χ)) ⊆ A :=
    ⟨_, fg_adjoin_of_finite (Set.finite_range _) (Set.forall_mem_range.2 fun i =>
      integral_of_norm_le _ (fun a h => ⟨⟨a, h⟩, rfl⟩) (by cases i; exacts [t1 _, (coord_lt χ _).le])), Algebra.subset_adjoin⟩
  have : Module.Finite ℤ_[p] A := Module.Finite.iff_fg.2 fin
  have : CA.IsCNL ℤ_[p] := {}
  have := CA.isCNL_of_finite_of_isDomain (algebraMap ℤ_[p] A) (RingHom.finite_algebraMap.2 ‹_›)
  have le (a : A) : ‖a.1‖ ≤ 1 := by
    obtain ⟨Q, h1, h2⟩ := IsIntegral.of_mem_of_fg A fin _ a.2
    exact norm_root_le (h1.map (algebraMap _ _)) zero_le_one (fun i _ => by
      rw [Polynomial.coeff_map, one_pow]; exact (norm_algebraMap' _ (Q.coeff i : ℚ_[p])).trans_le (Q.coeff i).2) (by rwa [Polynomial.eval_map])
  have mem (a : A) (h : ‖a.1‖ < 1) : a ∈ maximalIdeal A := fun u => h.not_ge (by
    obtain ⟨b, e⟩ := u.exists_right_inv
    have := norm_mul_le_of_le (le_refl ‖a.1‖) (le b)
    rwa [show a.1 * b = 1 from congrArg Subtype.val e, norm_one, mul_one] at this)
  have hx (a) : x a ∈ A := let ⟨c, e⟩ := t2 a; e ▸ sum_mem fun i _ => A.smul_mem (hA ⟨.inl i, rfl⟩) _
  have : ContinuousSMul ℤ_[p] (PadicAlgCl p) :=
    continuousSMul_of_algebraMap _ _ ((continuous_algebraMap ℚ_[p] _).comp continuous_subtype_val)
  have hχ (g) : (χ g).1 ∈ A := isClosed_property (p := fun g => (χ g).1 ∈ A) dense_ofNat
    ((Submodule.isCompact_of_fg fin).isClosed.preimage (Units.continuous_val.comp χ.continuous))
    (fun n => by rw [apply_ofNat]; exact prod_mem fun s _ => pow_mem (add_mem (one_mem _) (hA ⟨.inr s, rfl⟩)) _) g
  obtain ⟨F, h1, h2⟩ := Iwasawa.exists_ringHom (p := p) (x.toRingHom.codRestrict A hx) (maximalIdeal A) (mem _ norm_p_lt)
    (((Units.coeHom _).comp χ.toMonoidHom).codRestrict A hχ) fun g => mem _ (norm_char_sub χ g)
  exact ⟨A.val.toRingHom.comp F, fun _ => le _, fun a => congrArg Subtype.val (h1 a), fun g => congrArg Subtype.val (h2 g)⟩

end ArtinSoluble.D.BoundaryPointRing
