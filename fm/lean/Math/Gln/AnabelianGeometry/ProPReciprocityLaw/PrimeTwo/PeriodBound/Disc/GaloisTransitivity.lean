import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Generic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Disc

open Matrix MumfordTateTateForms.LG

variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g}

theorem cover_le {R : Subring (BaseFunction Φ)} (base : RegK Φ K₀ ≤ R) (root : ze Φ N ∈ R)
    (values : ∀ m i, dz Φ N m i 0 ∈ R) : LevelRing Φ K₀ N ≤ R :=
  Subring.closure_le.2 (Set.union_subset base (Set.insert_subset root fun _ ⟨m, i, e⟩ => e ▸ values m i))

variable (h : MumfordTateTateForms.LG.Std Φ K₀ l) (hN : N ≠ 0)
include h hN

theorem isIntegral_of_mem_cover {f : BaseFunction Φ} (hf : f ∈ LevelRing Φ K₀ N) : IsIntegral (RegK Φ K₀) f := by
  obtain ⟨c, hc, rel⟩ := exists_thetaJet_relations h
  have per := thetaJet_periodic h.fam hN
  exact cover_le (R := (integralClosure (RegK Φ K₀) (BaseFunction Φ)).toSubring)
    (fun f hf => isIntegral_algebraMap (x := (⟨f, hf⟩ : RegK Φ K₀)))
    (IsIntegral.of_pow (Nat.pos_of_ne_zero hN) (per.1 ▸ isIntegral_one)) ((rel N hN).integral per hN _ hc) hf

theorem finite_galoisGroup : Finite (ovr Φ K₀ N) := by
  have : NeZero N := ⟨hN⟩
  have per := thetaJet_periodic h.fam hN
  have roots : (Submonoid.powers (ze Φ N) : Set (BaseFunction Φ)).Finite :=
    (isOfFinOrder_iff_pow_eq_one.2 ⟨N, NeZero.pos N, per.1⟩).finite_powers
  have values : {f | ∃ m i, f = dz Φ N m i 0}.Finite := by
    refine (roots.mul (Set.finite_range fun a : (Fin (g + g) → ZMod N) × Φ.ι =>
      dz Φ N (fun s => (a.1 s).val) a.2 0)).subset ?_
    rintro _ ⟨m, i, rfl⟩
    obtain ⟨e, he⟩ := per.2 (fun s => (m s : ZMod N).val) m (by simp)
    exact ⟨_, ⟨e, rfl⟩, _, ⟨(fun s => m s, i), rfl⟩, (he i 0).symm⟩
  let X : Set (LevelRing Φ K₀ N) := Subtype.val ⁻¹' (Submonoid.powers (ze Φ N) ∪ {f | ∃ m i, f = dz Φ N m i 0})
  have : Finite X := (roots.union values).preimage Subtype.val_injective.injOn
  have maps (σ : ovr Φ K₀ N) (f : LevelRing Φ K₀ N) (hf : f ∈ X) : σ.1 f ∈ X := by
    obtain ⟨U, e, hU, he, -⟩ := levelRing_aut_symplectic_similitude_law h hN σ.1 σ.2
    rcases hf with ⟨k, hk⟩ | ⟨m, i, hm⟩
    · obtain rfl : ⟨_, rootOfUnity_mem_levelRing Φ K₀ N⟩ ^ k = f := Subtype.ext hk
      exact .inl ⟨e * k, by rw [map_pow, Subring.coe_pow, he, ← pow_mul]⟩
    · obtain rfl : f = ⟨_, thetaJet_zero_mem_levelRing Φ K₀ N m i⟩ := Subtype.ext hm
      exact .inr ⟨_, i, hU m i⟩
  refine Finite.of_injective (fun σ (f : X) => (⟨_, maps σ f.1 f.2⟩ : X)) fun σ σ' e => ?_
  have e (f) (hf : f ∈ X) : σ.1 f = σ'.1 f := congrArg Subtype.val (congrFun e ⟨f, hf⟩)
  exact Subtype.ext (RingEquiv.ext (levelRing_induction (P := fun f => σ.1 f = σ'.1 f)
    (fun f hf => (σ.2 f hf).trans (σ'.2 f hf).symm) (e _ (.inl ⟨1, pow_one _⟩))
    (fun m i => e _ (.inr ⟨m, i, rfl⟩)) (fun a b ha hb => by rw [map_add, map_add, ha, hb])
    fun a b ha hb => by rw [map_mul, map_mul, ha, hb]))

variable {E : Type} [Field E]

theorem exists_automorphism (φ ψ : LevelRing Φ K₀ N →+* E) (same : ∀ f : LevelRing Φ K₀ N, f.1 ∈ RegK Φ K₀ → ψ f = φ f) :
    ∃ σ : LevelRing Φ K₀ N ≃+* LevelRing Φ K₀ N, MumfordTateTateForms.LG.Over Φ K₀ σ ∧ ∀ f, ψ f = φ (σ f) :=
  have := finite_galoisGroup h hN
  conj_hom (ovr Φ K₀ N) φ ψ fun f hf => same f (mem_regular_of_isIntegral_of_fixed h hN f (isIntegral_of_mem_cover h hN f.2) hf)

theorem exists_label [CharZero E] {R : Subring (BaseFunction Φ)} (base : RegK Φ K₀ ≤ R) (root : ze Φ N ∈ R)
    (jets : ∀ m i α, dz Φ N m i α ∈ R) (ψ : R →+* E) (j : ℂ →+* E) (v : Φ.T)
    (same : ∀ f : R, f.1 ∈ RegK Φ K₀ → ψ f = j (f.1 v)) (fixed : ψ ⟨_, root⟩ = j (MumfordTateTateForms.ee (1 / N))) :
    ∃ U : Mx g ℤ, (Uᵀ * Φ.E * U).map (Int.cast : ℤ → ZMod N) = Φ.E.map Int.cast ∧
      ∀ m i α, ψ ⟨_, jets m i α⟩ = j (dz Φ N (U *ᵥ m) i α v) := by
  let φ : BaseFunction Φ →+* E := j.comp (Pi.evalRingHom _ v)
  obtain ⟨σ, hσ, eq⟩ := exists_automorphism h hN (φ.comp (Subring.subtype _))
    (ψ.comp (Subring.inclusion (cover_le base root fun m i => jets m i 0))) fun f hf => same _ hf
  obtain ⟨U, e, hU, he, weil⟩ := levelRing_aut_symplectic_similitude_law h hN σ hσ
  refine ⟨U, ?_, ?_⟩
  · have prim := isPrimitiveRoot_exp_one_div hN
    have : MumfordTateTateForms.ee (1 / N) ^ 1 = MumfordTateTateForms.ee (1 / N) ^ e := (pow_one _).trans
      (j.injective (fixed.symm.trans ((eq ⟨_, rootOfUnity_mem_levelRing Φ K₀ N⟩).trans (congrArg φ he))))
    rw [(prim.isOfFinOrder hN).pow_eq_pow_iff_modEq, ← prim.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at this
    rw [← this, Nat.cast_one, one_smul] at weil
    change (Uᵀ * Φ.E * U).map (Int.castRingHom _) = _
    rw [Matrix.map_mul, Matrix.map_mul]
    exact weil
  obtain ⟨c, hc, rel⟩ := exists_thetaJet_relations h
  obtain ⟨c, rfl⟩ := c.lift R (hc.mono fun _ hf => base hf)
  have relψ := (Rel.of_inj (c := c) (Z := fun m i α => ⟨_, jets m i α⟩) R.subtype Subtype.val_injective
    (rel N hN)).map ψ
  have coeffs : c.map ψ = (c.map R.subtype).map φ := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ : c.All fun f => ψ f = φ (R.subtype f) :=
      TowerCoefficients.All.mono (c := c) (P := fun f => f.1 ∈ RegK Φ K₀) hc same
    simp only [TowerCoefficients.map, h₁, h₂, h₃, h₄, h₅, h₆]
  rw [coeffs] at relψ
  classical
  have := (((rel N hN).map φ).comp U).unique relψ
    (fun m i => ((eq ⟨_, thetaJet_zero_mem_levelRing Φ K₀ N m i⟩).trans (congrArg φ (hU m i))).symm)
    (fun m => by
      obtain ⟨i, hi⟩ := exists_thetaJet_zero_ne_zero (N := N) h.fam (U *ᵥ m) v
      exact ⟨Pi.single i (j (dz Φ N (U *ᵥ m) i 0 v))⁻¹, fun _ => trivial, by simp [Pi.single_apply, φ, hi]⟩)
    ⟨_, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (mul_ne_zero two_ne_zero hN))⟩
  exact fun m i α => (congrFun₃ this m i α).symm

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Disc
