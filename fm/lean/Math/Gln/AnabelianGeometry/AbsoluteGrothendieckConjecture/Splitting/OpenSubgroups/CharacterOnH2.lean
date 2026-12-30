import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.Degree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceForm.ProportionalForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupType.Main

namespace AbsoluteGrothendieck.WeightTowerSplitting.Sub
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.InertiaProjectiveLifting
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem sys_aut {V : Subgroup F} {g : ℕ} {a b : Fin g → V} (hS : SurfSys p V g a b)
    (e : MulAut F) (he : Continuous e) (he' : Continuous (e⁻¹ : MulAut F))
    (hK : ∀ u, e u ∈ V ↔ u ∈ V) :
    SurfSys p V g (fun i => ⟨e (a i), (hK _).2 (a i).2⟩) (fun i => ⟨e (b i), (hK _).2 (b i).2⟩) := by
  classical
  let f : V →* V :=
    { toFun := fun v => ⟨e v, (hK _).2 v.2⟩
      map_one' := Subtype.ext (map_one e)
      map_mul' := fun x y => Subtype.ext (map_mul e (x : F) (y : F)) }
  let f' : V →* V :=
    { toFun := fun v => ⟨(e⁻¹ : MulAut F) v, (hK _).1 (by rw [MulAut.apply_inv_self]; exact v.2)⟩
      map_one' := Subtype.ext (map_one (e⁻¹ : MulAut F))
      map_mul' := fun x y => Subtype.ext (map_mul (e⁻¹ : MulAut F) (x : F) (y : F)) }
  have hff' : ∀ v, f (f' v) = v := fun v => Subtype.ext (MulAut.apply_inv_self _ _ _)
  have hf'f : ∀ v, f' (f v) = v := fun v => Subtype.ext (MulAut.inv_apply_self _ _ _)
  have hfc : Continuous f := Continuous.subtype_mk (he.comp continuous_subtype_val) _
  have hf'c : Continuous f' := Continuous.subtype_mk (he'.comp continuous_subtype_val) _
  have hfa : ∀ i, f (a i) = ⟨e (a i), (hK _).2 (a i).2⟩ := fun _ => rfl
  have hfb : ∀ i, f (b i) = ⟨e (b i), (hK _).2 (b i).2⟩ := fun _ => rfl
  obtain ⟨h2, hrel, hU⟩ := hS
  refine ⟨h2, ?_, fun P _ _ hP α β hαβ => ?_⟩
  · have h := congrArg f hrel
    rw [map_one, map_list_prod, List.map_ofFn] at h
    simpa [Function.comp_def, hfa, hfb] using h
  · obtain ⟨t, ⟨htc, hta, htb⟩, htu⟩ := hU P hP α β hαβ
    refine ⟨t.comp f', ⟨htc.comp_continuous hf'c, fun i => ?_, fun i => ?_⟩, fun t' ⟨ht'c, ht'a, ht'b⟩ => ?_⟩
    · show t (f' (f (a i))) = α i
      rw [hf'f, hta]
    · show t (f' (f (b i))) = β i
      rw [hf'f, htb]
    · have := htu (t'.comp f) ⟨ht'c.comp_continuous hfc, fun i => ht'a i, fun i => ht'b i⟩
      ext v
      show t' v = t (f' v)
      rw [← this]
      show t' v = t' (f (f' v))
      rw [hff']
end

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}

theorem cupForm_action_eq_cyclotomicChar_mul (hP : ProP p F) (hA : isJointlyContinuousAction p H0 F ρ) {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)}
    (hS : SurfSys p ⊤ g a b) (hH2 : InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b) {V : Subgroup F} (hV : IsOpen (V : Set F))
    {g' : ℕ} {a' b' : Fin g' → V} (hS' : SurfSys p V g' a' b') (σ : H0) (hK : ∀ u, ρ σ u ∈ V ↔ u ∈ V)
    (l l' : F → ℤ_[p]) (hl : IsHom p V l) (hl' : IsHom p V l') :
    om p a' b' (fun x => l (ρ σ x)) (fun x => l' (ρ σ x)) = cyclotomicCharPadicInt₃ p σ * om p a' b' l l' := by
  have hc : ∀ τ : H0, Continuous (ρ τ) := fun τ => hA.comp (continuous_const.prodMk continuous_id)
  have hinv : Continuous ((ρ σ)⁻¹ : MulAut F) := by rw [← map_inv]; exact hc σ⁻¹
  have hS2 := sys_aut p hS' (ρ σ) (hc σ) hinv hK
  obtain ⟨d, -, hdu, hd⟩ := exists_ne_zero_cupForm_multiplier p hP hV hV le_rfl hS' hS2
  have hmv : ∀ (m m' : F → ℤ_[p]), om p a' b' (fun x => m (ρ σ x)) (fun x => m' (ρ σ x)) =
      om p (fun i => (⟨ρ σ (a' i), (hK _).2 (a' i).2⟩ : V)) (fun i => ⟨ρ σ (b' i), (hK _).2 (b' i).2⟩) m m' :=
    fun _ _ => rfl
  rw [hmv, hd l l' hl hl']
  congr 1
  obtain ⟨l0, m0, hl0, hm0, h01⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hS
  obtain ⟨ε, hε⟩ := cupForm_open_subgroup_eq_unit_mul_relIndex_mul p hP isOpen_univ hV le_top hS hS'
  have hres : ∀ m : F → ℤ_[p], IsHom p ⊤ m → IsHom p V m := fun m hm =>
    ⟨hm.1.mono (fun x _ => Set.mem_univ x), fun x hx y hy => hm.2 x trivial y trivial⟩
  have hmov : ∀ m : F → ℤ_[p], IsHom p ⊤ m → IsHom p ⊤ (fun x => m (ρ σ x)) := fun m hm =>
    ⟨(hm.1.comp_continuous (hc σ) (fun x => Set.mem_univ _)).continuousOn,
      fun x _ y _ => by simp only [map_mul]; exact hm.2 _ trivial _ trivial⟩
  have e1 := hd l0 m0 (hres _ hl0) (hres _ hm0)
  rw [← hmv, hε _ _ (hmov _ hl0) (hmov _ hm0), hε _ _ hl0 hm0, hH2 σ l0 m0 hl0 hm0, h01] at e1
  have hc0 : ((ε : ℤ_[p]) * (V.relIndex ⊤ : ℤ_[p])) ≠ 0 := by
    have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
    have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    refine mul_ne_zero ε.ne_zero (Nat.cast_ne_zero.2 ?_)
    rw [Subgroup.relIndex_top_right]
    exact Subgroup.FiniteIndex.index_ne_zero
  have : (ε : ℤ_[p]) * (V.relIndex ⊤ : ℤ_[p]) * (cyclotomicCharPadicInt₃ p σ - d) = 0 := by
    linear_combination e1
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hc0
  · exact (sub_eq_zero.1 h).symm
end
end
end AbsoluteGrothendieck.WeightTowerSplitting.Sub
