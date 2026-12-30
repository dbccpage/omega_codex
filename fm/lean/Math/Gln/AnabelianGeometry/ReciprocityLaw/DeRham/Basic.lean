import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open Filter Topology Matrix UniformSpace

variable {p : ℕ} [Fact p.Prime] {N : ℕ} (g h : LocalGroup p)

theorem continuous_act : Continuous (act g) := Completion.continuous_map

@[simp] theorem act_coe (x : PadicAlgCl p) : act g x = g x :=
  Completion.map_coe (isometry_localGroup g).uniformContinuous x

@[simp] theorem act_one (z : ℂ_[p]) : act 1 z = z :=
  Completion.induction_on z (isClosed_eq (continuous_act _) continuous_id) fun x => act_coe 1 x

theorem act_mul (z : ℂ_[p]) : act (g * h) z = act g (act h z) :=
  Completion.induction_on z (isClosed_eq (continuous_act _) ((continuous_act g).comp
    (continuous_act h))) fun x => by simp

@[simp] theorem norm_act (z : ℂ_[p]) : ‖act g z‖ = ‖z‖ :=
  Completion.induction_on z (isClosed_eq (continuous_act _).norm continuous_norm) fun x => by
    rw [act_coe, PadicComplex.norm_extends, PadicComplex.norm_extends]
    exact (spectralNorm_eq_of_equiv g x).symm

@[simp] theorem act_algebraMap (c : ℚ_[p]) : act g (algebraMap _ _ c) = algebraMap _ _ c :=
  (act_coe g (algebraMap _ _ c)).trans (congrArg _ (g.commutes c))

@[simp] theorem act_smul (c : ℚ_[p]) (z : ℂ_[p]) : act g (c • z) = c • act g z := by
  rw [Algebra.smul_def, map_mul, act_algebraMap, ← Algebra.smul_def]

theorem continuous_act_prod : Continuous fun x : LocalGroup p × ℂ_[p] => act x.1 x.2 := by
  refine continuous_prod_of_dense_continuous_lipschitzWith' _ 1 Completion.denseRange_coe
    (fun g => .mk_one fun x y => by rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_act]) ?_
  rintro _ ⟨x, rfl⟩
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun g => ?_)
  refine ⟨_, (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) x).preimage (continuous_const_mul g⁻¹),
    by simp, fun h hh => ?_⟩
  have : h x = g x := by simpa using congrArg g (show (g⁻¹ * h) x = x from hh)
  simp [this]

@[simp] theorem cyclotomic_one : cyclotomic (1 : LocalGroup p) = 1 := by
  change ((cyclotomicCharacter (PadicAlgCl p) p 1 : ℤ_[p]) : ℚ_[p]) = 1
  simp

theorem cyclotomic_mul : cyclotomic (g * h) = cyclotomic g * cyclotomic h := by
  change ((cyclotomicCharacter (PadicAlgCl p) p (g.toRingEquiv * h.toRingEquiv) : ℤ_[p]) : ℚ_[p]) = _
  simp [cyclotomic]

@[simp] theorem norm_cyclotomic : ‖cyclotomic g‖ = 1 := PadicInt.norm_units _

@[simp] theorem cyclotomic_ne_zero : cyclotomic g ≠ 0 := by
  simp [← norm_pos_iff]

theorem continuous_cyclotomic : Continuous (cyclotomic (p := p)) :=
  (continuous_subtype_val : Continuous ((↑) : ℤ_[p] → ℚ_[p])).comp
    ((Units.continuous_val (M := ℤ_[p])).comp (cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)))

theorem eventually_nhds_one_iff {Q : LocalGroup p → Prop} :
    (∀ᶠ g in 𝓝 1, Q g) ↔ ∃ G : OpenSubgroup (LocalGroup p), ∀ g ∈ G, Q g := by
  refine ⟨fun h => ?_, fun ⟨G, h⟩ => mem_of_superset G.mem_nhds_one h⟩
  obtain ⟨k, _, hk⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h
  exact ⟨⟨k.fixingSubgroup, k.fixingSubgroup_isOpen⟩, fun g hg => hk hg⟩

theorem IsRep.mono {G G' : OpenSubgroup (LocalGroup p)} {τ : LocalRep p N} (hτ : IsRep G τ)
    (h : G' ≤ G) : IsRep G' τ :=
  ⟨hτ.map_one, fun _ ha _ hb => hτ.map_mul _ (h ha) _ (h hb), hτ.continuousOn.mono h⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
