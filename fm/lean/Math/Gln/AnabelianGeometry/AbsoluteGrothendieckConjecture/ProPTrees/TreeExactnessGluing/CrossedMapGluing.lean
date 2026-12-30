import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.TreeExactnessGluing.OpenOrbits

namespace AbsoluteGrothendieck.ProPTreeDecomposition.TreeExactModPrimePower
open AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap MulAction
noncomputable section
theorem df_glue_main : StabilizerHomsGlue := by
  intro F _ _ _ _ _ _ V _ _ _ _ _ _ R r hcov huniq n h hh
  classical
  have hker : ∀ ω, ∃ t : Set F, IsOpen t ∧ (1 : F) ∈ t ∧
      ∀ s ∈ stabilizer F (r ω), s ∈ t → h ω s = 0 := by
    intro ω
    have h10 : h ω 1 = 0 := by
      have e := (hh ω).2 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
      rw [one_mul] at e
      have e' : h ω 1 + 0 = h ω 1 + h ω 1 := by rw [add_zero]; exact e
      exact (add_left_cancel e').symm
    obtain ⟨t, ht, hte⟩ := isOpen_induced_iff.1 ((hh ω).1.isOpen_fiber (h ω 1))
    refine ⟨t, ht, ?_, ?_⟩
    · have h1 : (1 : stabilizer F (r ω)) ∈ Subtype.val ⁻¹' t := by rw [hte]; rfl
      exact h1
    · intro s hs hst
      have h1 : (⟨s, hs⟩ : stabilizer F (r ω)) ∈ Subtype.val ⁻¹' t := hst
      rw [hte] at h1
      rw [← h10]; exact h1
  choose t ht1 ht2 ht3 using hker
  have hW : IsOpen (⋂ ω, t ω) := isOpen_iInter_of_finite ht1
  have hW1 : (1 : F) ∈ ⋂ ω, t ω := Set.mem_iInter.2 ht2
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW hW1
  let U : Subgroup F := H.toSubgroup
  have hUn : U.Normal := H.isNormal'
  have hUo : IsOpen (U : Set F) := H.isOpen'
  have hk : ∀ ω, ∀ s ∈ stabilizer F (r ω), s ∈ U → h ω s = 0 :=
    fun ω s hs hsU => ht3 ω s hs (Set.mem_iInter.1 (hH hsU) ω)
  obtain ⟨ωf, T, hω, hωr, hT1, hT2, hT3⟩ := df_T_ex U r hcov huniq
  obtain ⟨Hf, hHeq⟩ : ∃ Hf : Fin R → F → ZMod n, ∀ ω {x s : F}, s ∈ stabilizer F (r ω) →
      x * s⁻¹ ∈ U → Hf ω x = h ω s :=
    ⟨fun ω => df_H U (stabilizer F (r ω)) (h ω),
      fun ω _ _ hs hx => df_H_eq U _ (h ω) (hh ω).2 (hk ω) hs hx⟩
  have hx : ∀ (g : F) v, ∃ s ∈ stabilizer F (r (ωf v)), (T v)⁻¹ * g * T (g⁻¹ • v) * s⁻¹ ∈ U := by
    intro g v
    obtain ⟨u1, hu1, e1⟩ := hT1 (g⁻¹ • v)
    obtain ⟨u2, hu2, e2⟩ := hT1 v
    rw [hω] at e1
    have hy : g * u1 * g⁻¹ * u2⁻¹ ∈ U := U.mul_mem (hUn.conj_mem u1 hu1 g) (U.inv_mem hu2)
    apply exists_stabilizer_mul_inv_mem U (hUn.conj_mem _ hy (T v)⁻¹)
    calc ((T v)⁻¹ * g * T (g⁻¹ • v)) • r (ωf v) = (T v)⁻¹ • g • u1 • g⁻¹ • v := by
          rw [mul_smul, mul_smul, e1]
      _ = (T v)⁻¹ • g • u1 • g⁻¹ • u2⁻¹ • (T v • r (ωf v)) := by rw [e2, inv_smul_smul]
      _ = ((T v)⁻¹ * (g * u1 * g⁻¹ * u2⁻¹) * (T v)⁻¹⁻¹) • r (ωf v) := by
          simp only [mul_smul, inv_inv]
  choose sf hsf1 hsf2 using hx
  have hval : ∀ g v, Hf (ωf v) ((T v)⁻¹ * g * T (g⁻¹ • v)) = h (ωf v) (sf g v) :=
    fun g v => hHeq _ (hsf1 g v) (hsf2 g v)
  have hlc : ∀ g : F, IsLocallyConstant fun v => Hf (ωf v) ((T v)⁻¹ * g * T (g⁻¹ • v)) := by
    intro g
    rw [IsLocallyConstant.iff_exists_open]
    intro v
    refine ⟨{w | ∃ u ∈ U, w = u • v}, df_orb_open U hUo r hcov v,
      ⟨1, U.one_mem, (one_smul F v).symm⟩, ?_⟩
    rintro w ⟨u, hu, rfl⟩
    have e : g⁻¹ • u • v = (g⁻¹ * u * g⁻¹⁻¹) • g⁻¹ • v := by
      simp only [mul_smul, inv_smul_smul]
    rw [hω, hT2 v u hu, e, hT2 _ _ (hUn.conj_mem u hu g⁻¹)]
  refine ⟨fun g => ⟨fun v => Hf (ωf v) ((T v)⁻¹ * g * T (g⁻¹ • v)), hlc g⟩, ?_, ⟨U, hUo, ?_⟩, ?_⟩
  · intro g g' v
    show Hf (ωf v) ((T v)⁻¹ * (g * g') * T ((g * g')⁻¹ • v)) =
      Hf (ωf v) ((T v)⁻¹ * g * T (g⁻¹ • v)) +
        Hf (ωf (g⁻¹ • v)) ((T (g⁻¹ • v))⁻¹ * g' * T (g'⁻¹ • g⁻¹ • v))
    have eB : (g * g')⁻¹ • v = g'⁻¹ • g⁻¹ • v := by rw [mul_inv_rev, mul_smul]
    have hs2 : sf g' (g⁻¹ • v) ∈ stabilizer F (r (ωf v)) := hω g⁻¹ v ▸ hsf1 g' (g⁻¹ • v)
    have hmem : (T v)⁻¹ * (g * g') * T (g'⁻¹ • g⁻¹ • v) * (sf g v * sf g' (g⁻¹ • v))⁻¹ ∈ U := by
      have e : (T v)⁻¹ * (g * g') * T (g'⁻¹ • g⁻¹ • v) * (sf g v * sf g' (g⁻¹ • v))⁻¹ =
          ((T v)⁻¹ * g * T (g⁻¹ • v) * (sf g v)⁻¹) * (sf g v *
            ((T (g⁻¹ • v))⁻¹ * g' * T (g'⁻¹ • g⁻¹ • v) * (sf g' (g⁻¹ • v))⁻¹) * (sf g v)⁻¹) := by
        group
      rw [e]
      exact U.mul_mem (hsf2 g v) (hUn.conj_mem _ (hsf2 g' (g⁻¹ • v)) _)
    rw [eB, hHeq (ωf v) ((stabilizer F (r (ωf v))).mul_mem (hsf1 g v) hs2) hmem, hval g v,
      hval g' (g⁻¹ • v), hω g⁻¹ v]
    exact (hh (ωf v)).2 _ (hsf1 g v) _ hs2
  · intro g u hu
    apply LocallyConstant.ext
    intro v
    show Hf (ωf v) ((T v)⁻¹ * (g * u) * T ((g * u)⁻¹ • v)) = Hf (ωf v) ((T v)⁻¹ * g * T (g⁻¹ • v))
    have eB : (g * u)⁻¹ • v = u⁻¹ • g⁻¹ • v := by rw [mul_inv_rev, mul_smul]
    rw [eB, hT2 _ _ (U.inv_mem hu), hval g v]
    apply hHeq (ωf v) (hsf1 g v)
    have e : (T v)⁻¹ * (g * u) * T (g⁻¹ • v) * (sf g v)⁻¹ =
        ((T v)⁻¹ * g * T (g⁻¹ • v) * (sf g v)⁻¹) *
          (sf g v * ((T (g⁻¹ • v))⁻¹ * u * (T (g⁻¹ • v))⁻¹⁻¹) * (sf g v)⁻¹) := by
      group
    rw [e]
    exact U.mul_mem (hsf2 g v) (hUn.conj_mem _ (hUn.conj_mem u hu _) _)
  · intro ω y hy
    show Hf (ωf (r ω)) ((T (r ω))⁻¹ * y * T (y⁻¹ • r ω)) = h ω y
    have hy' : y⁻¹ • r ω = r ω := by
      rw [inv_smul_eq_iff]; exact (mem_stabilizer_iff.1 hy).symm
    rw [hy', hT3, hωr]
    apply hHeq ω hy
    rw [inv_one, one_mul, mul_one, mul_inv_cancel]; exact U.one_mem
end
end AbsoluteGrothendieck.ProPTreeDecomposition.TreeExactModPrimePower
