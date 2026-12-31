import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.GeometricAutomorphism.TrivialCentre

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
variable {G Γ E : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group E] [TopologicalSpace E] [T2Space E]
theorem exists_mulAut_of_ker_eq (a b : G →* E) (ac : Continuous a) (bc : Continuous b) (as : Function.Surjective a) (bs : Function.Surjective b) (k : ∀ g, a g = 1 ↔ b g = 1) :
    ∃ z : MulAut E, Continuous z ∧ ∀ g, z (a g) = b g := by
  obtain ⟨f, f1, f2⟩ := hs_via (.id E) a b continuous_id ac bc as fun g => (k g).1
  refine ⟨.ofBijective f ⟨(injective_iff_map_eq_one f).2 fun e h => ?_, fun e => ?_⟩, f1, fun g => f2 _ g rfl⟩
  · obtain ⟨g, rfl⟩ := as e
    exact (k g).2 ((f2 _ g rfl).symm.trans h)
  · obtain ⟨g, rfl⟩ := bs e
    exact ⟨_, f2 _ g rfl⟩
variable [IsTopologicalGroup G] [Group Γ] (ι : G →* Γ)
theorem exists_finiteIndex_conj_inv_mul_mem (n : ι.range.Normal) (W : Subgroup Γ) [W.Normal] (U : OpenSubgroup G) (u : ∀ g ∈ U, ι g ∈ W) :
    ∃ Δ : Subgroup Γ, Δ.index ≠ 0 ∧ ∀ s ∈ Δ, ∀ g, (s * ι g * s⁻¹)⁻¹ * ι g ∈ W := by
  let π := QuotientGroup.mk' W
  have : (π.comp ι).range.Normal := by
    rw [← MonoidHom.map_range]
    exact n.map π (QuotientGroup.mk'_surjective W)
  have := Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_mono (H₂ := (π.comp ι).ker) (fun g m => (QuotientGroup.eq_one_iff _).2 (u g m)) U.isOpen)
  have : Finite (π.comp ι).range := .of_equiv _ (QuotientGroup.quotientKerEquivRange _).toEquiv
  refine ⟨((MulAut.conjNormal (H := (π.comp ι).range)).comp π).ker, by rw [Subgroup.index_ker]; exact Nat.card_pos.ne', fun s m g => QuotientGroup.eq.1 ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.1 m) ⟨_, g, rfl⟩)
theorem exists_continuous_mulAut_of_mem_sup [TopologicalSpace Γ] [IsTopologicalGroup Γ] (c : Continuous ι) (N Z : Subgroup Γ) [n : N.Normal] [n' : Z.Normal] (c1 : IsClosed (N : Set Γ)) (c2 : IsClosed (Z : Set Γ)) (r : N ≤ ι.range)
    (j : G →* E) (jc : Continuous j) (js : Function.Surjective j) (k : ∀ g, j g = 1 ↔ ι g ∈ N ∧ ι g ∈ Z) (s : Γ) (h : ∀ g, (s * ι g * s⁻¹)⁻¹ * ι g ∈ N ⊔ Z) :
    ∃ z : MulAut E, Continuous z ∧ ∀ g, ∃ t, z (j g) = j t ∧ (ι g)⁻¹ * ι t ∈ N ∧ (s * ι g * s⁻¹)⁻¹ * ι t ∈ Z := by
  obtain ⟨R1, d1, r1⟩ := fg_cl _ c1 (ι.comp (.fst G G)) (ι.comp (.snd G G)) (c.comp continuous_fst) (c.comp continuous_snd)
  obtain ⟨R2, d2, r2⟩ := fg_cl _ c2 (((MulAut.conj s).toMonoidHom.comp ι).comp (.fst G G)) (ι.comp (.snd G G))
    (by fun_prop : Continuous fun x : G × G => s * ι x.1 * s⁻¹) (c.comp continuous_snd)
  obtain ⟨R, c3, q⟩ : ∃ R : Subgroup (G × G), IsClosed (R : Set (G × G)) ∧ ∀ x, x ∈ R ↔ (ι x.1)⁻¹ * ι x.2 ∈ N ∧ (s * ι x.1 * s⁻¹)⁻¹ * ι x.2 ∈ Z :=
    ⟨R1 ⊓ R2, d1.inter d2, fun x => and_congr (r1 x) (r2 x)⟩
  have : CompactSpace R := isCompact_iff_compactSpace.1 c3.isCompact
  have s1 : ∀ g, ∃ t, (g, t) ∈ R := fun g => by
    obtain ⟨a, a1, b, b1, e⟩ := (Subgroup.mul_normal Z N).le (sup_comm N Z ▸ h g)
    obtain ⟨m, rfl⟩ := r b1
    refine ⟨g * m⁻¹, (q _).2 ⟨by simpa using b1, ?_⟩⟩
    simp only [map_mul, map_inv, ← mul_assoc, ← e]
    simpa using a1
  have s2 : ∀ t, ∃ g, (g, t) ∈ R := fun t => by
    obtain ⟨a, a1, b, b1, e⟩ := (Subgroup.mul_normal N Z).le (h t)
    obtain ⟨m, o⟩ := r (n.conj_mem' a a1 s)
    refine ⟨t * m, (q _).2 ⟨by simpa [-mul_inv_rev] using (show (ι t * ι m)⁻¹ * ι t = (ι m)⁻¹ by group) ▸ inv_mem (o ▸ n.conj_mem' a a1 s), ?_⟩⟩
    convert (show b ∈ Z from b1) using 1
    simp only [map_mul, o]
    rw [eq_inv_mul_iff_mul_eq.2 e]
    group
  obtain ⟨z, z1, z2⟩ := exists_mulAut_of_ker_eq (j.comp ((MonoidHom.fst G G).comp R.subtype)) (j.comp ((MonoidHom.snd G G).comp R.subtype)) (jc.comp (continuous_fst.comp continuous_subtype_val))
    (jc.comp (continuous_snd.comp continuous_subtype_val)) (fun e => let ⟨g, o⟩ := js e; let ⟨_, w⟩ := s1 g; ⟨⟨_, w⟩, o⟩) (fun e => let ⟨g, o⟩ := js e; let ⟨_, w⟩ := s2 g; ⟨⟨_, w⟩, o⟩)
    fun ⟨⟨g, t⟩, m⟩ => by
      obtain ⟨a, b⟩ := (q _).1 m
      refine (k g).trans (.trans (and_congr ⟨fun o => by simpa using mul_mem o a, fun o => by simpa using mul_mem a (inv_mem o)⟩
        ⟨fun o => by simpa only [mul_inv_cancel_left] using mul_mem (n'.conj_mem _ o s) b, fun o => ?_⟩) (k t).symm)
      simpa [mul_assoc] using n'.conj_mem' _ (mul_mem o (inv_mem b)) s
  exact ⟨z, z1, fun g => let ⟨t, w⟩ := s1 g; ⟨t, z2 ⟨_, w⟩, (q _).1 w⟩⟩
end ProPGrothendieck.HyperbolicCurves
