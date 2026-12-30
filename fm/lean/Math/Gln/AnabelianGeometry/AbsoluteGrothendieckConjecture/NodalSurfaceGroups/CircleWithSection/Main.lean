import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.CircleWithSection.Transport

namespace AbsoluteGrothendieck.NodalSurfaceGroup.CircleWithSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}

theorem sh_node (hπ : Continuous π) {c : π.ker} {G3 : Subgroup (padicAbsGaloisGroup p)} {s : G3 →* E}
    (ho : IsOpen (G3 : Set (padicAbsGaloisGroup p))) (hs : ∀ σ : G3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ ∧
      IsPadicPower₄ p c (chG p σ) (MulAut.conjNormal (s σ) c)) : HasFiniteConjClassOrbit π c := by
  classical
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have : Finite (E ⧸ Over π G3) :=
    (Over π G3).quotient_finite_of_isOpen (ho.preimage (continuous_subtype_val.comp hπ))
  have := Fintype.ofFinite (E ⧸ Over π G3)
  refine ⟨Finset.univ.image fun q : E ⧸ Over π G3 => MulAut.conjNormal q.out c, fun γ c' hc' =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (γ : E ⧸ Over π G3)), ?_⟩⟩
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (Over π G3) γ
  obtain ⟨k1, k2⟩ := hs ⟨_, κ⁻¹.2⟩
  generalize s ⟨_, κ⁻¹.2⟩ = r at k1 k2
  have k3 : (κ : E)⁻¹ * r⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv π r, show π r = π (κ : E)⁻¹ from Subtype.ext k1, mul_inv_cancel]
  have k4 : ConjCyc c (MulAut.conjNormal (κ : E)⁻¹ c) := ⟨⟨_, k3⟩, by
    rw [← cyc_eq_of_padicPower_unit (u := padicCyclotomicChar _) (padicPower_conj ⟨_, k3⟩ k2)]
    congr 1
    exact Subtype.ext (by simp [mul_assoc])⟩
  have h1 := conjProcyclic_map_mulEquiv (MulAut.conjNormal (γ : E ⧸ Over π G3).out : MulAut π.ker) (ProfiniteSurfaceGroupLocal.TowerChain.as_cont p π _) k4
  have h2 : MulAut.conjNormal (γ : E ⧸ Over π G3).out (MulAut.conjNormal (κ : E)⁻¹ c) = c' := Subtype.ext (by
    rw [MulAut.conjNormal_apply, MulAut.conjNormal_apply, hc', hκ]
    simp [mul_assoc])
  rwa [h2] at h1

variable (p) in
theorem circleSectionAction_of_tree (hT : TreeWithCharacterAction p) : CircleSectionCyclotomicAction p := by
  intro hp Γ E _ _ _ _ _ _ π g a b H ⟨c, G3, s, hc, ho, hsc, hs⟩
  have hN : HasNode π := ⟨c, hc, sh_node H.2.1 ho hs⟩
  obtain ⟨k, G, -, hG, -, hNo, hu⟩ := hT hp Γ E π g a b H hN
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p H.2.1
  have hP := H.2.2.2.1
  have hM := H.2.2.2.2.1
  choose u I hI hu using hu
  let χ : E →* ℤ_[p]ˣ := padicCyclotomicChar.comp (Γ.subtype.comp π)
  have hmul : ∀ x y, u (x * y) = u x * u y := fun x y => Units.ext (sh_uniq hM (hu (x * y)) (by
    rw [map_mul]
    exact sh_comp (ProfiniteSurfaceGroupLocal.TowerChain.as_cont p π x) (hu x) (hu y)))
  let ρ : E →* ℤ_[p]ˣ := MonoidHom.mk' (fun x => u x * (χ x)⁻¹) fun x y => by
    rw [hmul, map_mul, mul_inv, mul_mul_mul_comm]
  have hρ : ∀ x, x ∈ ρ.ker ↔ u x = χ x := fun x => mul_inv_eq_one
  have hker : π.ker ≤ ρ.ker := fun x hx => (hρ x).2 (by
    rw [show χ x = 1 by simp only [χ, MonoidHom.comp_apply, show π x = 1 from hx, map_one]]
    refine Units.ext (sh_uniq hM (hu x) fun l l' hl hl' => ?_)
    have e : ∀ z : π.ker, MulAut.conjNormal x z = ⟨x, hx⟩ * z * ⟨x, hx⟩⁻¹ := fun z => rfl
    simp only [e, ActionOnDouble.phi_conj p hl, ActionOnDouble.phi_conj p hl', Units.val_one, one_mul])
  let Γ0 : Subgroup (padicAbsGaloisGroup p) := ρ.ker.map (Γ.subtype.comp π)
  have hle : Γ0 ≤ Γ := by
    rintro _ ⟨x, -, rfl⟩
    exact (π x).2
  have hOv : ∀ x ∈ Over π Γ0, x ∈ ρ.ker := by
    rintro x ⟨y, hy, e⟩
    have k : y⁻¹ * x ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, show π y = π x from Subtype.ext e, inv_mul_cancel]
    simpa using ρ.ker.mul_mem hy (hker k)
  obtain ⟨l, l', hl, hl', h1⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hM
  have huc : Continuous fun x => (u x : ℤ_[p]) := by
    have cj : ∀ z : π.ker, Continuous fun x : E => (MulAut.conjNormal x z : π.ker) := fun z =>
      continuous_induced_rng.2 ((continuous_id.mul continuous_const).mul continuous_inv)
    have cl : Continuous l := by simpa using hl.1
    have cl' : Continuous l' := by simpa using hl'.1
    refine Continuous.congr (continuous_finsetSum Finset.univ fun i _ =>
      ((cl.comp (cj (a i))).mul (cl'.comp (cj (b i)))).sub ((cl.comp (cj (b i))).mul (cl'.comp (cj (a i)))))
      fun x => ?_
    have := hu x l l' hl hl'
    rwa [h1, mul_one] at this
  obtain ⟨e, he⟩ := (hNo c hc (not_mem_cusp_nl c)).1 (sh_node H.2.1 ho hs)
  have hΓ0 : IsOpen (Γ0 : Set (padicAbsGaloisGroup p)) := by
    refine Γ0.isOpen_of_mem_nhds (g := 1) ?_
    have hV : IsOpen {σ : G3 | (u (s σ) : ℤ_[p]) + (padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) ≠ 0} :=
      isOpen_ne_fun ((huc.comp hsc).add (padicCyclotomicChar_cont.comp continuous_subtype_val)) continuous_const
    refine Filter.mem_of_superset ((ho.isOpenMap_subtype_val _ hV).mem_nhds ⟨1, ?_, rfl⟩) ?_
    · change (u (s 1) : ℤ_[p]) + (padicCyclotomicChar (1 : padicAbsGaloisGroup p) : ℤ_[p]ˣ) ≠ 0
      rw [map_one, (hρ 1).1 ρ.ker.one_mem, map_one, map_one, Units.val_one, one_add_one_eq_two]
      exact two_ne_zero
    · rintro _ ⟨σ, hσ, rfl⟩
      refine ⟨s σ, (hρ _).2 (Units.ext ?_), (hs σ).1⟩
      exact ((unit_eq_or_add_eq_zero_of_edge_power hP hM hG.1 hG.2.1 _ (ProfiniteSurfaceGroupLocal.TowerChain.as_cont p π _) (χ := padicCyclotomicChar (σ : padicAbsGaloisGroup p)) (hI (s σ)) hc he
        (hs σ).2).resolve_right hσ).trans (congrArg (chG p) (hs σ).1.symm)
  obtain ⟨r1, r2⟩ := sh_res H hN Γ0 hΓ0 hle fun x hx => by
    have := hu x
    rwa [(hρ x).1 (hOv x hx)] at this
  refine ⟨Γ0, _, _, hle, ?_, r1, r2, fun i => ⟨rfl, rfl⟩⟩
  rw [show Γ0.subgroupOf Γ = ρ.ker.map π by
    rw [Subgroup.subgroupOf, show Γ0 = (ρ.ker.map π).map Γ.subtype from (Subgroup.map_map _ _ _).symm]
    exact Subgroup.comap_map_eq_self_of_injective Γ.subtype_injective _]
  exact Subgroup.Normal.map inferInstance π H.2.2.1

end
end AbsoluteGrothendieck.NodalSurfaceGroup.CircleWithSection
