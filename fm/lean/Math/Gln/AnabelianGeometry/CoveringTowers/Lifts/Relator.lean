import Gln.AnabelianGeometry.CoveringTowers.Lifts.Stage

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

namespace Lifts

open Function IsLocalRing Matrix Tower.Profinite

variable {p g k : ℕ} [Fact p.Prime]

section Free

variable {ι : Type} [DecidableEq ι] [Fintype ι] {u : FreeProP p ι}

omit [Fintype ι] in
theorem exponents_mem_maximalIdeal (hu : u ∈ proPFrattini p ⊤) (i : ι) :
    exponents u i ∈ maximalIdeal ℤ_[p] := by
  let V : Subgroup (FreeProP p ι) :=
    ((maximalIdeal ℤ_[p]).toAddSubgroup.comap (Pi.evalAddMonoidHom _ i)).toSubgroup.comap
      (FreeProP.abelianize p ι).toMonoidHom
  have hV : IsClosed (V : Set (FreeProP p ι)) :=
    (IsNoetherianRing.isClosed_ideal (maximalIdeal ℤ_[p])).preimage
      ((continuous_apply i).comp (continuous_toAdd.comp (FreeProP.abelianize p ι).continuous))
  refine (proPFrattini_le_iff hV).2 ⟨fun x _ => ?_, ?_⟩ hu
  · change (FreeProP.abelianize p ι (x ^ p)).toAdd i ∈ maximalIdeal ℤ_[p]
    rw [map_pow, toAdd_pow, Pi.smul_apply, nsmul_eq_mul]
    exact Ideal.mul_mem_right _ _ PadicInt.p_nonunit
  · exact (Abelianization.commutator_subset_ker _).trans (Subgroup.ker_le_comap _ _)

theorem quadraticPart_mul_sub_mem (hu : u ∈ derived (proPFrattini p ⊤) 1) (i j : ι)
    (w : FreeProP p ι) : quadraticPart (w * u) i j - quadraticPart w i j ∈ maximalIdeal ℤ_[p] := by
  have hq := isQuadraticPart (p := p) (ι := ι)
  let V : Subgroup (FreeProP p ι) :=
    { carrier := {u | ∀ w, quadraticPart (w * u) i j - quadraticPart w i j ∈ maximalIdeal ℤ_[p]}
      one_mem' w := by rw [mul_one, sub_self]; exact zero_mem _
      mul_mem' {a b} ha hb w := by
        simpa only [sub_add_sub_cancel, mul_assoc] using add_mem (hb (w * a)) (ha w)
      inv_mem' {a} ha w := by
        simpa only [neg_sub, inv_mul_cancel_right] using neg_mem (ha (w * a⁻¹)) }
  have hV : IsClosed (V : Set (FreeProP p ι)) := by
    change IsClosed {u | ∀ _, _}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun w => (IsNoetherianRing.isClosed_ideal (maximalIdeal ℤ_[p])).preimage
      (((hq.continuous.comp (continuous_const_mul w)).matrix_elem i j).sub continuous_const)
  refine (derived_one_le_iff hV).2 (fun x hx y _ w => ?_) hu w
  have hc : exponents (x * y * x⁻¹ * y⁻¹) = 0 :=
    (exponents_eq_zero_iff _).2 (commutator_mem_derived trivial trivial)
  have h := hq.map_mul (x * y * x⁻¹ * y⁻¹) (y * x)
  rw [show x * y * x⁻¹ * y⁻¹ * (y * x) = x * y by group, hq.map_mul x, hq.map_mul y, hc] at h
  replace h := congrFun₂ h i j
  convert sub_mem (Ideal.mul_mem_right (exponents y j) _ (exponents_mem_maximalIdeal hx i))
    (Ideal.mul_mem_left _ (exponents y i) (exponents_mem_maximalIdeal hx j)) using 1
  rw [hq.map_mul w, hc]
  simp only [Matrix.add_apply, vecMulVec_apply, Pi.zero_apply] at h ⊢
  linear_combination -h

theorem isUnit_quadraticPart_mul (hu : u ∈ derived (proPFrattini p ⊤) 1) {w : FreeProP p ι}
    (hw : IsUnit (quadraticPart w)) : IsUnit (quadraticPart (w * u)) := by
  rw [isUnit_iff_isUnit_det, ← isUnit_map_iff (residue ℤ_[p]), RingHom.map_det] at hw ⊢
  convert hw using 2
  ext i j
  exact Ideal.Quotient.eq.2 (quadraticPart_mul_sub_mem hu i j w)

end Free

theorem exists_surjective_of_ker_le {H A : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] [IsProP p H] [Group A] [TopologicalSpace A]
    [T2Space A] (π : H →ₜ* A) (θ : SurfaceGroup p g →ₜ* A) (hθ : Set.range θ = Set.range π)
    (hπ : ∀ x, π x = 1 → x ∈ derived (proPFrattini p ⊤) 1) :
    ∃ φ : SurfaceGroup p g →ₜ* H, Surjective φ := by
  choose x hx using fun i => hθ.subset ⟨SurfaceGroup.gen p g i, rfl⟩
  let ψ := FreeProP.lift p x
  have comm (u) : π (ψ u) = θ (SurfaceGroup.presentation p g u) :=
    DFunLike.congr_fun (FreeProP.hom_ext (f := π.comp ψ)
      (f' := θ.comp (SurfaceGroup.presentation p g)) fun i => by simp [ψ, hx]) u
  have hψ : Surjective ψ := IsProP.surjective_of_surjective_mod_proPFrattini p ψ fun y => by
    obtain ⟨u, hu⟩ := (SurfaceGroup.presentation_surjective p g).exists.1 (hθ.superset ⟨y, rfl⟩)
    exact ⟨u, derived_le (isClosed_proPFrattini _) 1 (hπ _ (by simp [comm, hu]))⟩
  obtain ⟨u, hu, hψu⟩ : (ψ (relator p g))⁻¹ ∈ (derived (proPFrattini p ⊤) 1).map ψ.toMonoidHom := by
    rw [map_derived, map_proPFrattini, Subgroup.map_top_of_surjective ψ.toMonoidHom hψ]
    refine inv_mem (hπ _ ?_)
    rw [comm, map_surfaceRelator]
    simp
  obtain ⟨α, hα⟩ := exists_equiv_relator (g := g) (w := relator p g * u) (by simp [two_mul])
    ((exponents_eq_zero_iff _).2
      (mul_mem ((exponents_eq_zero_iff _).1 (exponents_relator g)) (derived_mono le_top 1 hu)))
    (isUnit_quadraticPart_mul hu <| by
      rw [quadraticPart_relator]
      exact ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)).neg)
  refine ⟨_, SurfaceGroup.lift_surjective p ?_ ((FreeProP.topologicallyGenerates p _).range_comp
    (ψ.comp (α : _ →ₜ* _)) (hψ.comp α.surjective))⟩
  rw [← map_surfaceRelator]
  change ψ (α (relator p g)) = 1
  rw [hα, map_mul]
  exact mul_eq_one_iff_eq_inv'.2 hψu

variable {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G} {X : Level p g k G}

namespace Stage

variable {S : System X} {N : Cover X} [N.subgroup.Normal] {Y : ProfiniteGrp.{0}} {s : Stage S N Y}

variable (s) in
private theorem isClosed_above_proj {U : Subgroup X.group} (hU : IsClosed (U : Set X.group)) :
    IsClosed (above s.proj U : Set Y) :=
  have := isClosed_derived_succ N.subgroup 0
  (isClosed_map (quotientMap (derived N.subgroup 1)) hU).preimage s.proj.continuous

theorem Faithful.isProP (hs : s.Faithful) : IsProP p (above s.proj X.kernel) := by
  have := isClosed_derived_succ N.subgroup 0
  have := compactSpace_of_isClosed (s.isClosed_above_proj X.isClosed_kernel)
  let P := X.kernel.map (QuotientGroup.mk' (derived N.subgroup 1))
  have : IsProP p P := .of_surjective p
    (restrict (quotientMap _) fun _ => Subgroup.mem_map_of_mem (K := X.kernel) _)
    (MonoidHom.subgroupMap_surjective _ _)
  let f : above s.proj X.kernel →ₜ* P := restrict s.proj fun _ h => h
  have := compactSpace_of_isClosed (isClosed_ker f)
  have hf (x : f.toMonoidHom.ker) : s.proj x.1.1 = 1 := congrArg Subtype.val x.2
  let c : f.toMonoidHom.ker →* Multiplicative (S.complex N).module :=
    .mk' (fun x => .ofAdd (s.coord x.1.1)) fun x y => s.coord_mul _ _ (hf x) (hf y)
  have hc : Continuous fun x : f.toMonoidHom.ker => s.coord x.1.1 :=
    s.continuousOn.comp_continuous (by fun_prop) hf
  exact .of_ker p f <| .of_isInducing p c (hc.isClosedEmbedding <|
    (injective_iff_map_eq_one c).2 fun x hx => Subtype.ext (Subtype.ext (hs _ (hf x) hx))).isInducing

variable (s) in
theorem above_le_proPFrattini (hN : N.subgroup ≤ proPFrattini p X.kernel) :
    above s.proj N.subgroup ≤ proPFrattini p (above s.proj X.kernel) := by
  have := isClosed_derived_succ N.subgroup 0
  have hker : s.proj.toMonoidHom.ker ≤ proPFrattini p (above s.proj X.kernel) := fun y hy =>
    derived_one_le_proPFrattini _ (derived_mono
      (Subgroup.comap_mono (Subgroup.map_mono N.le_kernel)) 1 ((s.proj_eq_one y).1 hy))
  rw [← Subgroup.comap_map_eq_self hker, map_proPFrattini]
  refine Subgroup.comap_mono ?_
  rw [above, Subgroup.map_comap_eq_self_of_surjective s.proj_surjective]
  exact (Subgroup.map_mono hN).trans (map_proPFrattini_le (quotientMap _) _)

theorem Faithful.exists_surjective_of_le (hs : s.Faithful) (hN : N.subgroup ≤ proPFrattini p X.kernel) :
    ∃ φ : SurfaceGroup p g →ₜ* above s.proj X.kernel, Surjective φ := by
  have := isClosed_derived_succ N.subgroup 0
  have := compactSpace_of_isClosed (s.isClosed_above_proj X.isClosed_kernel)
  have := hs.isProP
  refine exists_surjective_of_ker_le (s.proj.comp (subtypeMap _)) ((quotientMap _).comp X.marking)
    (le_antisymm ?_ ?_) fun x hx => ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := s.proj_surjective (X.marking x)
    exact ⟨⟨y, _, X.marking_mem x, hy.symm⟩, hy⟩
  · rintro _ ⟨⟨y, e, he, hy⟩, rfl⟩
    obtain ⟨x, rfl⟩ := X.range_marking.ge he
    exact ⟨x, hy⟩
  · rw [← Subgroup.mem_map_iff_mem (f := (subtypeMap _).toMonoidHom) Subtype.val_injective,
      map_derived, map_proPFrattini]
    refine derived_mono ((s.above_le_proPFrattini hN).trans (proPFrattini_mono ?_)) 1
      ((s.proj_eq_one x).1 hx)
    exact fun y hy => ⟨⟨y, hy⟩, trivial, rfl⟩

theorem Faithful.exists_surjective_of_eq (hs : s.Faithful) (h : X.LiesOver ρ) (hN : N = .top X) :
    ∃ φ : SurfaceGroup p g →ₜ* above s.proj X.kernel, Surjective φ := by
  have := compactSpace_of_isClosed (s.isClosed_above_proj N.isClosed)
  obtain ⟨m, hcoord, hab⟩ := s.exists_marking
  have hm : m.Faithful := fun x hx hx' =>
    Subtype.ext (hs x ((hab x 1).1 (hx.trans (map_one _).symm)) (hcoord x ▸ hx'))
  subst hN
  obtain ⟨b, -⟩ := Level.exists_layerEquiv h
  obtain ⟨m₀⟩ := exists_surface_marking (g := g) (S.complex (.top X)) <|
    (Crowell.rank_eq_card _ ⟨b, fun _ => b.apply_symm_apply _⟩).trans (by simp [two_mul])
  obtain ⟨j, hj⟩ := m₀.exists_isHom m hm
  exact ⟨j, hj.surjective hm⟩

end Stage

theorem exists_surface_hom (h : Standing ρ X) (S : System X) :
    ∃ N₀ : Cover X, ∀ (N : Cover X) [N.subgroup.Normal], N.subgroup ≤ N₀.subgroup →
      ∀ (Y : ProfiniteGrp.{0}) (s : Stage S N Y), s.Faithful →
        ∃ φ : SurfaceGroup p g →ₜ* Y, φ.toMonoidHom.range = above s.proj X.kernel := by
  refine ⟨.frattini X 1, fun N _ hN Y s hs => ?_⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : SurfaceGroup p g →ₜ* above s.proj X.kernel, Surjective φ := by
    rcases le_or_gt k 1 with hk | hk
    · exact hs.exists_surjective_of_eq h.liesOver (N.eq_top hk)
    · exact hs.exists_surjective_of_le (hN.trans (sup_le le_rfl
        ((derived_antitone X.isClosed_kernel (by omega)).trans (derived_one_le_proPFrattini _))))
  exact ⟨(subtypeMap _).comp φ, SetLike.coe_injective ((hφ.range_comp _).trans Subtype.range_coe)⟩

end Lifts

end MainClauses.AnabelianReciprocity.Tower
