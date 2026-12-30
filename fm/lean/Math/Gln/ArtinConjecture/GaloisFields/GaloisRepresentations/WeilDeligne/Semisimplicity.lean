import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModuleHypotheses
set_option autoImplicit false
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.InertiaFiniteSemisimple

theorem conj_finite {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (f : G →* Multiplicative ℤ)
    (σ : G →* Module.End ℂ V) (hI : (σ '' (f.ker : Set G)).Finite) (hs : ∀ g, (σ g).IsSemisimple)
    (S : Submodule ℂ V) (hS : ∀ g y, y ∈ S → σ g y ∈ S) :
    ∃ p : Module.End ℂ V, LinearMap.IsProj S p ∧ (Set.range fun g => σ g * p * σ g⁻¹).Finite := by
  obtain ⟨⟨_, Φ, rfl⟩, hgen⟩ := IsCyclic.exists_generator (α := f.range)
  have dec : ∀ g, ∃ k : ℤ, (Φ ^ k)⁻¹ * g ∈ f.ker := by
    intro g
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨f g, g, rfl⟩)
    refine ⟨k, ?_⟩
    have hk' := congrArg Subtype.val hk
    simp only [SubgroupClass.coe_zpow] at hk'
    simp [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hk']
  have cinj : ∀ g (a b : Module.End ℂ V), σ g * a * σ g⁻¹ = σ g * b * σ g⁻¹ → a = b := by
    intro g a b h
    have := congrArg (fun c => σ g⁻¹ * c * σ g) h
    simpa [← mul_assoc, ← map_mul, mul_assoc _ (σ g⁻¹) (σ g)] using this
  let T := σ '' (f.ker : Set G)
  have : Finite T := hI.to_subtype
  have hmem : ∀ (a : ℕ) (t : T), σ (Φ ^ a) * (t : Module.End ℂ V) * σ (Φ ^ a)⁻¹ ∈ T := by
    rintro a ⟨_, i, hi, rfl⟩
    exact ⟨Φ ^ a * i * (Φ ^ a)⁻¹, f.normal_ker.conj_mem i hi _, by simp⟩
  obtain ⟨a, b, hab, he⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun a : ℕ => fun t : T => (⟨_, hmem a t⟩ : T))
  obtain ⟨m, hm, hT⟩ : ∃ m : ℕ, 0 < m ∧ ∀ t ∈ T, Commute (σ (Φ ^ m)) t := by
    have key : ∀ a b : ℕ, a < b → (∀ t : T, σ (Φ ^ a) * (t : Module.End ℂ V) * σ (Φ ^ a)⁻¹ =
        σ (Φ ^ b) * (t : Module.End ℂ V) * σ (Φ ^ b)⁻¹) → ∃ m : ℕ, 0 < m ∧ ∀ t ∈ T, Commute (σ (Φ ^ m)) t := by
      intro a b hlt h
      refine ⟨b - a, by omega, fun t ht => ?_⟩
      have hb : Φ ^ b = Φ ^ a * Φ ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      have h1 : t = σ (Φ ^ (b - a)) * t * σ (Φ ^ (b - a))⁻¹ := cinj (Φ ^ a) _ _ (by
        rw [h ⟨t, ht⟩, hb, mul_inv_rev, map_mul, map_mul]; simp only [mul_assoc])
      show _ * _ = _ * _
      conv_rhs => rw [h1, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    rcases hab.lt_or_gt with h | h
    · exact key a b h fun t => congrArg Subtype.val (congrFun he t)
    · exact key b a h fun t => (congrArg Subtype.val (congrFun he t)).symm
  obtain ⟨U, hU, hSU⟩ := Module.End.isSemisimple_iff.1 (hs (Φ ^ m)) S
    (fun y hy => hS _ y hy)
  let p : Module.End ℂ V := S.projection U hSU
  have hp : Commute (σ (Φ ^ m)) p := by
    apply LinearMap.ext
    intro y
    obtain ⟨s, hs', u, hu, rfl⟩ := Submodule.mem_sup.1 (show y ∈ S ⊔ U by simp [hSU.sup_eq_top])
    simp only [Module.End.mul_apply, map_add, p]
    rw [Submodule.projection_apply_of_mem_left hSU hs', Submodule.projection_apply_of_mem_right hSU hu,
      Submodule.projection_apply_of_mem_left hSU (hS _ s hs'),
      Submodule.projection_apply_of_mem_right hSU (hU hu), map_zero]
  refine ⟨p, ⟨fun y => Submodule.projection_apply_mem hSU y,
    fun y hy => Submodule.projection_apply_of_mem_left hSU hy⟩, ?_⟩
  refine (((Set.finite_Iio m).prod (hI.prod hI)).image
    (fun z => σ (Φ ^ z.1) * (z.2.1 * p * z.2.2) * σ (Φ ^ z.1)⁻¹)).subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨k, hk⟩ := dec g
  obtain ⟨r, hr⟩ : ∃ r : ℕ, k % (m : ℤ) = r := ⟨(k % m).toNat, (Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))).symm⟩
  set i := (Φ ^ k)⁻¹ * g with hi
  refine ⟨(r, σ i, σ i⁻¹), ⟨?_, ⟨i, hk, rfl⟩, ⟨i⁻¹, inv_mem hk, rfl⟩⟩, ?_⟩
  · have := Int.emod_lt_of_pos k (show (0 : ℤ) < m by omega)
    simp only [Set.mem_Iio]; omega
  have hg : g = Φ ^ r * (Φ ^ m) ^ (k / m) * i := by
    rw [hi, ← zpow_natCast Φ r, ← zpow_natCast Φ m, ← zpow_mul, ← zpow_add, ← hr, Int.emod_add_mul_ediv,
      mul_inv_cancel_left]
  set M := (Φ ^ m) ^ (k / m) with hM
  have hc : ∀ X, Commute (σ (Φ ^ m)) X → Commute X (σ M) := by
    intro X hX
    have := Commute.units_zpow_right (u := σ.toHomUnits (Φ ^ m)) (a := X) (by simpa using hX.symm) (k / m)
    rw [← map_zpow] at this
    rw [hM]
    exact this
  have hX : Commute (σ i * p * σ i⁻¹) (σ M) :=
    ((hc _ (hT _ ⟨i, hk, rfl⟩)).mul_left (hc _ hp)).mul_left (hc _ (hT _ ⟨i⁻¹, inv_mem hk, rfl⟩))
  show σ (Φ ^ r) * (σ i * p * σ i⁻¹) * σ (Φ ^ r)⁻¹ = σ g * p * σ g⁻¹
  have h2 : σ g * p * σ g⁻¹ = σ (Φ ^ r) * (σ M * (σ i * p * σ i⁻¹) * σ M⁻¹) * σ (Φ ^ r)⁻¹ := by
    rw [hg]; simp only [mul_inv_rev, map_mul, mul_assoc]
  rw [h2, ← hX.eq, mul_assoc _ (σ M) (σ M⁻¹), ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem compl_of_finite {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (σ : G →* Module.End ℂ V) (S : Submodule ℂ V) (hS : ∀ g y, y ∈ S → σ g y ∈ S)
    (p : Module.End ℂ V) (hp : LinearMap.IsProj S p) (hf : (Set.range fun g => σ g * p * σ g⁻¹).Finite) :
    ∃ S' : Submodule ℂ V, (∀ g y, y ∈ S' → σ g y ∈ S') ∧ IsCompl S S' := by
  let O := hf.toFinset
  let q : Module.End ℂ V := (O.card : ℂ)⁻¹ • ∑ X ∈ O, X
  have hproj : ∀ X ∈ O, LinearMap.IsProj S X := by
    intro X hX
    obtain ⟨g, rfl⟩ := hf.mem_toFinset.1 hX
    refine ⟨fun y => hS g _ (hp.map_mem _), fun y hy => ?_⟩
    simp only [Module.End.mul_apply, hp.map_id _ (hS g⁻¹ y hy)]
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hne : (O.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨p, hf.mem_toFinset.2 ⟨1, by simp⟩⟩)
  have hq : LinearMap.IsProj S q := by
    refine ⟨fun y => ?_, fun y hy => ?_⟩
    · simp only [q, LinearMap.smul_apply, LinearMap.sum_apply]
      exact S.smul_mem _ (S.sum_mem fun X hX => (hproj X hX).map_mem y)
    · simp only [q, LinearMap.smul_apply, LinearMap.sum_apply]
      rw [Finset.sum_congr rfl fun X hX => (hproj X hX).map_id y hy, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hcomm : ∀ g, σ g * q = q * σ g := by
    intro g
    simp only [q, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1
    have mem : ∀ g X, X ∈ O → σ g * X * σ g⁻¹ ∈ O := by
      intro g X hX
      obtain ⟨h, rfl⟩ := hf.mem_toFinset.1 hX
      exact hf.mem_toFinset.2 ⟨g * h, by simp only [mul_inv_rev, map_mul, mul_assoc]⟩
    refine Finset.sum_nbij' (fun X => σ g * X * σ g⁻¹) (fun X => σ g⁻¹ * X * σ g⁻¹⁻¹) (mem g) (mem g⁻¹) ?_ ?_ ?_
    all_goals intro X _
    · simp only [inv_inv, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    · simp only [inv_inv, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    · simp only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  refine ⟨LinearMap.ker q, fun g y hy => ?_, hq.isCompl⟩
  rw [LinearMap.mem_ker] at hy ⊢
  rw [← Module.End.mul_apply, ← hcomm, Module.End.mul_apply, hy, map_zero]

theorem inertia_finite {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) :
    (V.ρ '' ((((MonoidHom.snd _ (Multiplicative ℤ)).comp x.W.subtype).ker : Subgroup x.W) : Set x.W)).Finite := by
  set I := ((MonoidHom.snd _ (Multiplicative ℤ)).comp x.W.subtype).ker with hIdef
  obtain ⟨A, hA, hAU⟩ := isOpen_induced_iff.1 V.smooth
  have h1 : (1 : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) ∈ A := by
    have : (1 : x.W) ∈ Subtype.val ⁻¹' A := by rw [hAU]; exact map_one V.ρ
    simpa using this
  obtain ⟨A1, A2, hA1, hA2, h11, h12, hsub⟩ := isOpen_prod_iff.1 hA 1 1 h1
  obtain ⟨E, hE, hEA⟩ := (krullTopology_mem_nhds_one_iff _ _ A1).1 (hA1.mem_nhds h11)
  let R : I → (E →ₐ[x.K] x.Kb) := fun w => w.1.1.1.toAlgHom.comp E.val
  have hfac : Function.FactorsThrough (fun w : I => V.ρ w.1) R := by
    intro w w' hw
    have hfix : (w.1⁻¹ * w'.1).1.1 ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      have := (DFunLike.congr_fun hw ⟨z, hz⟩ : w.1.1.1 z = w'.1.1.1 z)
      simp [AlgEquiv.mul_apply, ← this]
    have hu : V.ρ (w.1⁻¹ * w'.1) = 1 := by
      have : (w.1⁻¹ * w'.1) ∈ Subtype.val ⁻¹' A := hsub ⟨hEA hfix, by
        have h : (w.1⁻¹ * w'.1).1.2 = 1 := (mul_mem (inv_mem w.2) w'.2 : w.1⁻¹ * w'.1 ∈ I)
        rw [h]; exact h12⟩
      rw [hAU] at this
      exact this
    calc V.ρ w.1 = V.ρ w.1 * V.ρ (w.1⁻¹ * w'.1) := by rw [hu, mul_one]
      _ = V.ρ w'.1 := by rw [← map_mul, mul_inv_cancel_left]
  refine (Set.finite_range (Function.extend R (fun w : I => V.ρ w.1) 1)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨R ⟨w, hw⟩, hfac.extend_apply _ ⟨w, hw⟩⟩

end ArtinGaloisProofs.InertiaFiniteSemisimple

theorem ArtinGalois.ParahoricJacquetModule.weilRepCompletelyReducible_holds : ArtinGalois.ParahoricJacquetModule.WeilRepCompletelyReducible := by
  intro x n V S hS
  let e : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv'
  let σ : x.W →* Module.End ℂ (Fin n → ℂ) := e.toAlgHom.toRingHom.toMonoidHom.comp V.ρ
  have hσ : ∀ w y, σ w y = V.ρ w *ᵥ y := fun _ _ => rfl
  have hS' : ∀ w y, y ∈ S → σ w y ∈ S := hS
  have hI := ArtinGaloisProofs.InertiaFiniteSemisimple.inertia_finite V
  obtain ⟨p, hp, hf⟩ := ArtinGaloisProofs.InertiaFiniteSemisimple.conj_finite _ σ
    (by
      refine (hI.image e).subset ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨V.ρ w, ⟨w, hw, rfl⟩, rfl⟩) (fun w => V.ss w) S hS'
  exact ArtinGaloisProofs.InertiaFiniteSemisimple.compl_of_finite σ S hS' p hp hf
