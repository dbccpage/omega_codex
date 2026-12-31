import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Reduction
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Rank.Level
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.Part01

set_option autoImplicit false

open Filter Fintype PadicInt

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Rank

open AbcFoundations TranscendenceDegreeOne TranscendenceDegreeOne.E TranscendenceDegreeOne.E.Cx MumfordTateTateForms.LG

variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

noncomputable def twisted {N : ℕ} (X : Tow Φ K N) (δ : ℕ) :
    X.G →* Module.End (ZMod N) (TensorCoordinates₂ g δ (ZMod N)) where
  toFun σ := X.χ σ⁻¹ ^ δ • FG.sp δ (X.r σ)
  map_one' := by rw [inv_one, map_one, map_one, map_one, one_pow, one_smul]
  map_mul' σ τ := by
    rw [mul_inv_rev, X.χ.map_mul, X.r.map_mul, (FG.sp δ).map_mul, smul_mul_smul_comm, mul_pow,
      mul_comm (_ ^ δ)]

theorem twisted_apply {N δ : ℕ} (X : Tow Φ K N) (σ : X.G) (v : TensorCoordinates₂ g δ (ZMod N)) :
    twisted X δ σ v = X.χ σ⁻¹ ^ δ • FG.sp δ (X.r σ) v := rfl

theorem reduce_act {l ν δ : ℕ} [Fact l.Prime] (X : Tow Φ K (l ^ ν)) (e : TensorCoordinates₂ g δ ℤ) {σ : X.G}
    {γ : Mx g ℤ_[l]} (h : X.r σ = γ.map (toZModPow ν)) :
    reduce ν (Raw.act γ e) = X.χ σ ^ δ • twisted X δ σ fun t => (e t : ZMod (l ^ ν)) := by
  rw [twisted_apply, smul_smul, ← mul_pow, ← X.χ.map_mul, mul_inv_cancel, X.χ.map_one, one_pow,
    one_smul, h]
  exact funext fun t => (FG.map_tensorPowerAction (toZModPow ν) γ _ t).trans (by simp only [map_intCast])

variable [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ}
  [Fact p.Prime] {c : TranscendenceDegreeOne.E.Cx A Φ K l k δ Ax}

theorem torsion_translation_twisted_sheet {j : ℕ} (σ σ' : (c.X j).G) (v : TensorCoordinates₂ g δ (c.Zn j)) (i : ℕ) :
    trs i σ (tn v) = trs i σ' (tn (twisted (c.X j) δ (σ' * σ⁻¹) v)) := by
  have : twisted (c.X j) δ σ⁻¹ v = twisted (c.X j) δ σ'⁻¹ (twisted (c.X j) δ (σ' * σ⁻¹) v) := by
    rw [← Module.End.mul_apply, ← MonoidHom.map_mul, inv_mul_cancel_left]
  rw [twisted_apply _ σ⁻¹, twisted_apply _ σ'⁻¹, inv_inv, inv_inv] at this
  exact FG.torsion_tensor_action_congr this i

variable [Fact l.Prime] (s : Bse c p) {ϱ C : ℕ} {D : ∀ j, Subgroup (c.X j).G}

noncomputable def turns (P : ∀ j, Classes (D j) C) (γ : ∀ j, Fin ϱ → D j) : Trn s.π s.lam ϱ where
  rep j := (P j).rep
  m := card (Option (Fin ϱ) → Fin C)
  cl j σ := equivFin _ fun a => (P j).cls ((a.elim 1 (γ j) : D j) * σ)
  d j x := (P j).lift ((equivFin (Option (Fin ϱ) → Fin C)).symm x none)
  s a := (equivFin _).permCongr ((Equiv.swap none a).arrowCongr (.refl _))

theorem turns_eq (P : ∀ j, Classes (D j) C) (γ : ∀ j, Fin ϱ → D j) (a : Option (Fin ϱ)) (j : ℕ)
    (σ : (c.X j).G) :
    (turns s P γ).d j ((turns s P γ).s a ((turns s P γ).cl j σ)) * (turns s P γ).rep j σ =
      (P j).point ((a.elim 1 (γ j) : D j) * σ) := by
  rw [Classes.point, (P j).rep_mul _ (a.elim 1 (γ j)).2]
  have (f : Option (Fin ϱ) → Fin C) : (equivFin (Option (Fin ϱ) → Fin C)).symm
      ((equivFin _).permCongr ((Equiv.swap none a).arrowCongr (.refl _)) (equivFin _ f)) none =
        f a := by simp
  exact congrArg (fun i => (P j).lift i * (P j).rep σ)
    (this fun a => (P j).cls ((a.elim 1 (γ j) : D j) * σ))

theorem inOneOrbit_turns (P : ∀ j, Classes (D j) C) (γ : ∀ j, Fin ϱ → D j) :
    InOneOrbit (turns s P γ) D := by
  refine ⟨C, .of_forall fun j => ?_⟩
  simp only [Trn.θ, turns_eq, Option.elim_none, OneMemClass.coe_one, one_mul]
  exact ⟨(P j).ncard_point_le fun σ => TranscendenceDegreeOne.E.Cx.θ j ((c.eG j).symm σ),
    fun a => ⟨_, (a.elim 1 (γ j)).2, fun _ => rfl⟩⟩

variable {s} in
def Adapted (T : Trn s.π s.lam ϱ) (j u : ℕ) {m ν : ℕ}
    (F : ((Uz δ).σ g δ → ZMod (l ^ m)) → Fin ϱ → ZMod (l ^ ν)) : Prop :=
  LiftsTranslations F ∧ ∀ (σ : (c.X j).G) (a : Fin ϱ), ∃ y, MovesAlong F u y a ∧ ∀ i t : ℕ,
    trs i σ (t • s.lam j) =
      trs i (T.d j (T.s a (T.cl j σ)) * T.rep j σ) (t • fun x => toZModPow (c.ν j) (y x))

theorem exists_adapted (e : TensorCoordinates₂ g δ ℤ) (q : TensorCoordinates₂ g δ ℤ_[l] →ₗ[ℤ_[l]] Fin ϱ → ℤ_[l]) (u I ν : ℕ → ℕ)
    (he : s.lam = fun j => tn fun t => (e t : c.Zn j))
    (h : ∀ᶠ j in c.UU, ∃ a : ℕ, ν j + a ≤ I j ∧ ∀ v : Fin ϱ → ℤ_[l],
      (l : ℤ_[l]) ^ a • v ∈ Submodule.span ℤ_[l] ((fun γ : Mx g ℤ_[l] => q (Raw.act γ e)) ''
        {γ | ∃ σ ∈ D j, (c.X j).r σ = γ.map (toZModPow (c.ν j))})) :
    ∃ (T : Trn s.π s.lam ϱ)
      (F : ∀ j, ((Uz δ).σ g δ → ZMod (l ^ (u j + I j))) → Fin ϱ → ZMod (l ^ ν j)),
      InOneOrbit T D ∧ ∀ᶠ j in c.UU, Adapted T j (u j) (F j) := by
  choose P hP using fun j =>
    exists_classes_orbit c.std.1.pos (D j) (twisted (c.X j) δ) fun t => (e t : c.Zn j)
  have := h.mono fun j hj => exists_movesAlong (hP j) q (u j) hj.choose_spec.1 fun v =>
    Submodule.span_le.2 (by
      rintro _ ⟨γ, ⟨σ, hσ, hγ⟩, rfl⟩
      refine Submodule.mem_map_of_mem (Submodule.mem_comap.2 ?_)
      rw [reduce_act _ e hγ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, hσ, rfl⟩)) (hj.choose_spec.2 v)
  obtain ⟨F, hF⟩ := Filter.skolem.1 this
  obtain ⟨γ, hγ⟩ := Filter.skolem.1 hF
  refine ⟨turns s P γ, fun j z => F j fun t => z (FG.ix t), inOneOrbit_turns s P γ,
    hγ.mono fun j hj => ⟨fun t => ?_, fun σ a => ?_⟩⟩
  · obtain ⟨w, hw⟩ := hj.1 t
    exact ⟨tn w, fun z => by simp only [Pi.add_apply, FG.tensor_apply_index]; exact hw _⟩
  · obtain ⟨y, hy, α, hα⟩ := hj.2 σ a
    refine ⟨tn y, ⟨α, fun z X => by simp only [FG.tensor_apply_index]; exact hα _ X⟩, fun i t => ?_⟩
    have := torsion_translation_twisted_sheet σ ((P j).point (γ j a * σ)) (t • fun x => (e x : c.Zn j)) i
    rw [map_nsmul, hy] at this
    rw [turns_eq, he]
    refine (congrArg _ (funext fun x => ?_)).trans (this.trans (congrArg _ (funext fun x => ?_)))
    all_goals
      obtain ⟨x, rfl⟩ := FG.tensorIndex_bijective.2 x
      simp only [FG.tensor_apply_index, Pi.smul_apply]
    rfl

end MainClauses.AnabelianReciprocity.ProP.Bound.Rank
