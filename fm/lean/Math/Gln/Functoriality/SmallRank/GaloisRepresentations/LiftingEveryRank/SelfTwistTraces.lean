import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.TowerBaseChange

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
namespace HalfExponentBaseChange
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

lemma tr_zero {K K' : Fld} [NumberField K] (gl : BaseChangeAndInduction.Glob) (fd' : FiniteDimensional ℚ K') {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ}
    {R : Rep n (Ol l)} (hn : 0 < n) (h : IsAttachedHalfExponent π ι e R) {χ : Gal K →* ℂˣ} {η : AutomorphicRepresentationsGL.Hecke K}
    (hχ : ∀ g : Gal K, χ g = 1 ↔ (g : G) ∈ Gal K') (a : AutomorphicRepresentationsGL.IsArt χ η) (ht : π.tw η = π) :
    ∀ g ∈ Gal K, g ∉ Gal K' → (gen R g).val.trace = 0 := by
  obtain ⟨r, s, f⟩ := isAttachedHalfExponent_iff.1 h
  have cl : IsClopen (Gal K' : Set G) :=
    ⟨Subgroup.isClosed_of_isOpen _ (isOpen_Gal K'), isOpen_Gal K'⟩
  have c0 : ContinuousOn (fun g => (gen R g).val.trace) (Gal K) := continuous_id.matrix_trace.comp_continuousOn r.2
  have c1 : ContinuousOn (fun g => if g ∈ Gal K' then (gen R g).val.trace else 0) (Gal K) :=
    ContinuousOn.if (fun a ha => by
      have := ha.2; rw [show {a | a ∈ Gal K'} = (Gal K' : Set G) from rfl, cl.frontier_eq] at this
      exact absurd this (Set.notMem_empty _)) (c0.mono Set.inter_subset_left) continuousOn_const
  intro g hg hg'
  have := AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob ka.cheb inferInstance c0 c1 (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and f s)
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_ram K' fd')) fun P m hP φ hφ => ?_) hg
  · simpa [hg'] using this
  have fr := hP.1.1.2
  have sp : (π.loc (pt K P m).v).Sph := hP.1.2.2
  by_cases hK : φ⁻¹ ∈ Gal K'
  · simp [hK]
  simp only [hK, if_false]
  have hφK : φ ∉ Gal K' := fun h => hK (inv_mem h)
  have t1 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (fr φ hφ) 1
  simp only [pow_one] at t1
  refine ι.toRingHom.injective (t1.trans ?_)
  rw [map_zero]
  have ef := ka.eta_frob fd' hχ a m (fun x hx => hP.2 hx.1) hφ
  have st := BaseChangeAndInduction.SupportCharacterSeparation.sat_tw gl π hn η sp (by rw [ht]; exact sp)
  rw [ht] at st
  have st := st.trans (congrArg (fun c : ℂˣ => Multiset.map (fun x => x * (c : ℂ)) (AutomorphicTensorProduct.sat (π.loc (pt K P m).v))) ef)
  have z1 : ((χ ⟨φ, hφ.1⟩)⁻¹ : ℂˣ) ≠ 1 := fun e => hφK ((hχ _).1 (inv_eq_one.1 e))
  have hS : (AutomorphicTensorProduct.sat (π.loc (pt K P m).v)).sum = 0 := by
    have := congrArg Multiset.sum st
    rw [Multiset.sum_map_mul_right, Multiset.map_id'] at this
    have z2 : (((χ ⟨φ, hφ.1⟩)⁻¹ : ℂˣ) : ℂ) ≠ 1 := fun e => z1 (Units.ext e)
    by_contra hne
    exact z2 ((mul_eq_left₀ hne).1 this.symm)
  simp only [tF, m, dite_true, Multiset.map_map, Function.comp_def]
  rw [Multiset.sum_map_mul_left, Multiset.map_id', hS, mul_zero]

theorem exists_unitary_baseChange_of_irreducible (gl : BaseChangeAndInduction.Glob) (hB : BaseChangeAndInduction.BCw) (hD : BaseChangeAndInduction.Desc) {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K']
    (st : Step d K K') {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} (hn : 0 < n)
    (u : π.Unitary) (h : IsAttachedHalfExponent π ι e R) (irr : Irr (Gal K') (gen R)) :
    ∃ π' : Cusp K' (Fin n), π'.Unitary ∧ IsWeakBaseChangeOf π π' := by
  obtain ⟨⟨⟨i1, c1⟩, ⟨i2, c2⟩⟩, s, σ, η, C⟩ := PolarisedDeformation.step_cyc st
  have hd : d.Prime := st.2.2.1
  have ua : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf π hn} := by simpa [AutomorphicTensorProduct.Unit] using u
  obtain ⟨A', uA, wA, -⟩ := hB K K' d s σ η C hd c1 c2 {AutomorphicTensorProduct.cf π hn} ua
  have F := (hD K K' d s σ η C hd c1 c2).1 (AutomorphicTensorProduct.cf π hn) A' ua uA wA
  by_cases ht : AutomorphicTensorProduct.twI η {AutomorphicTensorProduct.cf π hn} = {AutomorphicTensorProduct.cf π hn}
  · exfalso
    have ht' : π.tw η = π := eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 (Multiset.singleton_inj.1 ht))).2
    obtain ⟨ξ, hξ, hs⟩ := C.hom
    obtain ⟨χ, hχ, a⟩ := C.eta
    have : Fact d.Prime := ⟨hd⟩
    have s1 : s ∉ Gal K' := fun m => by
      have := (hξ ⟨s, C.mem⟩).2 m
      rw [hs] at this
      exact one_ne_zero (ofAdd_eq_one.1 this)
    exact ka.no_twist hn h.1 C.le irr C.mem s1 (tr_zero gl inferInstance hn h hχ a ht')
  · obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 (F.1 ht)
    have rk := ka.rank_eq gl C.le hn b wA
    obtain ⟨⟨m, π'⟩, hm⟩ := b
    change m = n at rk
    subst rk
    exact ⟨π', uA _ (Multiset.mem_singleton_self _), C.le, hn, wA⟩

theorem exists_unitary_baseChange_of_tower (gl : BaseChangeAndInduction.Glob) (hB : BaseChangeAndInduction.BCw) (hD : BaseChangeAndInduction.Desc) {K K' : Fld} [NumberField K] [NumberField K']
    {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {e : ℤ} {R : Rep n (Ol l)} (hn : 0 < n) (tw : FieldTower₃ K K') (u : π.Unitary)
    (h : IsAttachedHalfExponent π ι e R) (irr : Irr (Gal K') (gen R)) : ∃ π' : Cusp K' (Fin n), π'.Unitary ∧ IsWeakBaseChangeOf π π' := by
  have le : ∀ {a b : Fld}, FieldTower₃ a b → a ≤ b := fun t => by
    induction t with
    | refl => exact le_rfl
    | tail _ st ih => exact ih.trans st.choose_spec.2.2.2.1
  have key : ∀ c, FieldTower₃ K c → Gal K' ≤ Gal c →
      ∃ (_ : NumberField c) (π₂ : Cusp c (Fin n)), π₂.Unitary ∧ IsAttachedHalfExponent π₂ ι e R := by
    intro c t
    induction t with
    | refl => exact fun _ => ⟨inferInstance, π, u, h⟩
    | @tail b c _ st ih =>
      intro hc
      obtain ⟨d, st⟩ := st
      have hbc : b ≤ c := st.2.2.2.1
      obtain ⟨i, π₂, u₂, h₂⟩ := ih (hc.trans (Gal_anti hbc))
      have : FiniteDimensional ℚ c := st.2.1.1.fd
      have : NumberField c := NumberField.mk
      obtain ⟨π₃, u₃, b₃⟩ := exists_unitary_baseChange_of_irreducible gl hB hD st hn u₂ h₂ (irr.mono hc)
      exact ⟨inferInstance, π₃, u₃, (baseChange_iff_isAttachedHalfExponent hn h₂ π₃ hbc).1 b₃⟩
  obtain ⟨_i, π', u', h'⟩ := key K' tw le_rfl
  exact ⟨π', u', (baseChange_iff_isAttachedHalfExponent hn h π' (le tw)).2 h'⟩

end HalfExponentBaseChange
end AutomorphyLifting.E
