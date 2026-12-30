import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.DeterminantComparison
import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.CommutatorQuotient
import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.FiniteLevel
import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.Evaluation
noncomputable section
open Classical PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.AugmentationDecomposition PadicSections.G.TraceDivisibility PadicSections.G.CommutatorQuotient PadicSections.G.GroupRingUnitsFiniteLevel PadicSections.G.UnramifiedCoefficients PadicSections.G.Evaluation₅
namespace PadicSections.G.EqualDeterminants
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O] {si : O ≃+* O}
  {G : Fin 2 → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)]
  {De : ∀ i, Subgroup (G i)} {F : ∀ i, G i}
omit [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)] in
theorem pq (hF : ∀ i, Fre l (De i) (F i)) (N : ∀ i, OpenNormalSubgroup (G i)) {Γ : Type} [Group Γ] (p : Γ →* ∀ i, G i)
    (hp : ∀ g i, p g i ∈ De i) : IsPGroup l ((QuotientGroup.mk' (piN N).toSubgroup).comp p).range := by
  rintro ⟨_, g, rfl⟩
  obtain ⟨k, hk⟩ := ppow hF N (p g) (hp g)
  exact ⟨k, Subtype.ext ((QuotientGroup.eq_one_iff _).2 hk)⟩
theorem exists_augmentation_pow_eq_bot (h : IsUnramifiedWithFrobenius l O si) (hF : ∀ i, Fre l (De i) (F i)) (N : ∀ i, OpenNormalSubgroup (G i)) {Γ : Type} [Group Γ] (p : Γ →* ∀ i, G i)
    (hp : ∀ g i, p g i ∈ De i) {B : Type} [Ring B] [Algebra O B] (c : ℕ) (hc : ∀ x : B, l ^ c • x = 0) (ρ : (∀ i, G i) →* Bˣ)
    (hN : (piN N).toSubgroup ≤ ρ.ker) : ∃ n, 2 ≤ n ∧ AugmentationPower O (ρ.comp p) n = ⊥ := by
  have := h.2.1
  have : Finite ((∀ i, G i) ⧸ (piN N).toSubgroup) := inferInstance
  obtain ⟨n, hn⟩ := nil (O := O) (pq hF N p hp) c hc ((QuotientGroup.lift _ ρ hN).comp (Subgroup.subtype _))
  refine ⟨max n 2, le_max_right _ _, ik_eq_bot_of_le (eq_bot_iff.2 ?_) (le_max_left _ _)⟩
  have e : ρ.comp p = ((QuotientGroup.lift _ ρ hN).comp (Subgroup.subtype _)).comp
      ((QuotientGroup.mk' (piN N).toSubgroup).comp p).rangeRestrict := MonoidHom.ext fun _ => rfl
  rw [← hn, e]
  exact ik_comp_hom_le _ _ n
omit [Algebra ℤ_[l] O] in
theorem map_eq_of_conj_on_generators {Γ T B C : Type} [Group Γ] [Ring T] [Algebra O T] [Ring B] [Algebra O B] [CommMonoid C] {m : Γ →* Tˣ} {n : ℕ} (hT : IsTruncatedGroupRing O m n)
    (p : T →ₐ[O] B) (f : T →ₐ[O] T) (s : Bˣ) (h : ∀ g, p (f (m g)) = s * p (m g) * (s⁻¹).1) (D : B →* C) (t : T) : D (p (f t)) = D (p t) := by
  have : p (f t) = s * p t * (s⁻¹).1 := by
    obtain ⟨y, rfl⟩ := surj hT t
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, mul_add, add_mul]
    | single g c => rw [monoidAlgebraLiftUnits_single, map_smul, map_smul, map_smul, h, mul_smul_comm, smul_mul_assoc]
  rw [this, map_mul, map_mul, mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]
theorem main (hN : UnramifiedGroupAlgebraFact) (hM : MagnusExpansionExists) (g1 : G1) (g3 : G3) (g4 : G4) (h : IsUnramifiedWithFrobenius l O si) [Algebra O (PadicAlgCl l)] [IsScalarTower ℤ_[l] O (PadicAlgCl l)]
    [∀ i, TotallyDisconnectedSpace (G i)] (hF : ∀ i, Fre l (De i) (F i)) {B : Type} [Ring B] [Algebra O B] (c : ℕ) (hc : ∀ x : B, l ^ c • x = 0)
    (ρ : (∀ i, G i) →* Bˣ) (hρ : IsOpen (ρ.ker : Set (∀ i, G i))) : ∃ N : OpenNormalSubgroup (∀ i, G i), N.toSubgroup ≤ ρ.ker ∧
    ∀ u u' : MonoidAlgebra O (∀ i, G i), (∀ g ∈ u.coeff.support, ∀ i, g i ∈ De i) → (∀ g ∈ u'.coeff.support, ∀ i, g i ∈ De i) →
    (u.coeff.sum fun _ c => c) = 1 → (u'.coeff.sum fun _ c => c) = 1 →
    (∀ d' (τ : (∀ i, G i) →* GL (Fin d') (PadicAlgCl l)), N.toSubgroup ≤ τ.ker → (ev τ u).det = (ev τ u').det) →
    ∀ (C : Type) [CommMonoid C] (D : B →* C), ∃ g, IsUnit (monoidAlgebraLiftUnits O ρ u') ∧ D (monoidAlgebraLiftUnits O ρ u) = D (monoidAlgebraLiftUnits O ρ u') * D (ρ g) := by
  have := h.2.1
  choose r π π1 π2 π3 e₀ π4 using fun i => fac (hF i)
  choose χ N2 hN2 using fun i => π4 i (e₀ 0 + e₀ 1) (by revert i; simp [Fin.forall_fin_two])
  obtain ⟨N0, hN0⟩ := subN _ hρ
  obtain ⟨n, hn2, hn⟩ := exists_augmentation_pow_eq_bot h hF N0 (piH π) (fun g i => π1 i _) c hc ρ hN0
  obtain ⟨T, _, _, m, hT⟩ := hM l O si h r n hn2
  obtain ⟨fρ, hfρ⟩ := factor hT _ hn
  obtain ⟨c', hcore⟩ := core hN g1 g3 h hT (xg r) closure_range_xg_eq_top c (e₀ 0 + e₀ 1)
  obtain ⟨P, _, _, κ, hP, hκ⟩ := level (l := l) hT c'
  choose N1 hN1 using fun i => π3 i P hP (κ.comp (MonoidHom.mulSingle (fun i => FreeGroup (Fin (r i))) i))
  let N : ∀ i, OpenNormalSubgroup (G i) := fun i => N0 i ⊓ (N1 i ⊓ N2 i c')
  have hle : (piN N).toSubgroup ≤ ρ.ker := fun g hg => hN0 (mem_piOpenNormalSubgroup.2 fun i => (mem_piOpenNormalSubgroup.1 hg i).1)
  refine ⟨piN N, hle, fun u u' su su' au au' hdet C _ D => ?_⟩
  have : Finite ((∀ i, G i) ⧸ (piN N).toSubgroup) := inferInstance
  choose w hw using fun i j => π2 i (N i) _ ((hF i).1.conj_mem _ (π1 i (FreeGroup.of j)) (F i))
  choose f hf using fun i => factor hT (m.comp (ph w i)) (eq_bot_iff.2 ((ik_comp_hom_le _ _ _).trans (ik_eq_bot_of_tg hT).le))
  let p := QuotientGroup.mk' (piN N).toSubgroup
  let q := p.comp (piH π)
  have hs : ∀ d : ∀ i, G i, (∀ i, d i ∈ De i) → ∃ v, q v = p d := fun d hd => by
    choose v hv using fun i => π2 i (N i) _ (hd i)
    exact ⟨v, QuotientGroup.eq.2 (mem_piOpenNormalSubgroup.2 hv)⟩
  have hφ : ∀ i g, q (ph w i g) = p (Pi.mulSingle i (F i)) * q g * (p (Pi.mulSingle i (F i)))⁻¹ := fun i g =>
    QuotientGroup.eq.2 (substitution_conj_mem_piOpenNormalSubgroup N π F w hw i g)
  have hq : q.range.Normal := ⟨by
    rintro _ ⟨v, rfl⟩ s
    obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective _ s
    exact hs (s * piH π v * s⁻¹) fun i => (hF i).1.conj_mem _ (π1 i _) _⟩
  have hgen : ∀ H : Subgroup _, q.range ≤ H → (∀ i, p (Pi.mulSingle i (F i)) ∈ H) → H = ⊤ := by
    intro H h1 h2
    rw [eq_top_iff]
    intro s _
    obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective _ s
    refine mem_of_isOpen_of_generators_mem hF (H.comap p) (Subgroup.isOpen_mono (fun g hg => ?_) (piN N).isOpen) (fun d hd => h1 (hs d hd)) h2 s
    rw [Subgroup.mem_comap, show p g = 1 from (QuotientGroup.eq_one_iff _).2 hg]; exact one_mem _
  have hk : ∀ g, q g = 1 → ∃ y, (m g : T) - 1 = (l : O) ^ c' • y := fun g hg => hκ g <|
    Subgroup.pi_mem_of_mulSingle_mem (H := κ.ker) g fun i => hN1 i _ (mem_piOpenNormalSubgroup.1 ((QuotientGroup.eq_one_iff _).1 hg) i).2.1
  obtain ⟨v, av, ev1⟩ := lift_u q p u fun g hg => hs g (su g hg)
  obtain ⟨v', av', ev2⟩ := lift_u q p u' fun g hg => hs g (su' g hg)
  rw [au] at av; rw [au'] at av'
  let ρ' := QuotientGroup.lift _ ρ hle
  have e1 : ∀ v u, MonoidAlgebra.mapDomainAlgHom O O q v = MonoidAlgebra.mapDomainAlgHom O O p u → fρ (mp O m v) = monoidAlgebraLiftUnits O ρ u := by
    intro v u e
    have := congrArg (monoidAlgebraLiftUnits O ρ') e
    rw [monoidAlgebraLiftUnits_mapDomain, monoidAlgebraLiftUnits_mapDomain] at this
    rw [mp_eq, algHom_monoidAlgebraLiftUnits fρ hfρ]; exact this
  obtain ⟨j₀, hj⟩ := g4 l O si h _ q.range (MonoidAlgebra.mapDomainAlgHom O O q v) (MonoidAlgebra.mapDomainAlgHom O O q v')
    (pq hF N _ fun g i => π1 i _) (fun g hg => by
      simp only [Finset.mem_union] at hg
      exact hg.elim (supp_push q v g) (supp_push q v' g))
    ((aug_dom q v).trans av) (fun d τ => by
      rw [ev1, ev2, ev_eq, ev_eq, monoidAlgebraLiftUnits_mapDomain, monoidAlgebraLiftUnits_mapDomain, ← ev_eq, ← ev_eq]
      refine hdet d _ fun g hg => ?_
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, show p g = 1 from (QuotientGroup.eq_one_iff _).2 hg, map_one]) c'
  obtain ⟨g, hg⟩ := hcore (ph w) f hf (ph_xg_of_ne w) (fun i k => (χ i k).comp (Pi.evalMonoidHom _ i))
    (fun i k j => by
      have := hN2 i c' k j _ (hw i j).2.2
      simpa [ph_apply_self_eq_freeGroup_lift, xg] using this)
    (fun i j k g hij => by simp [substitution_apply_of_ne w hij.symm]) v v'
    (by simpa [av, mp_eq] using aug_mem m v) (by simpa [av', mp_eq] using aug_mem m v')
    ⟨j₀, fun j hj' a a' ha ha' => by
      obtain ⟨z, hz⟩ := hj j hj' _ _ (Am_push si l j q ha) (Am_push si l j q ha')
      rw [← map_sub] at hz
      rw [mp_eq, mp_eq, ← map_sub]
      exact cls m q hq _ hgen (ph w) hφ f hf _ hk _ z hz⟩
    C (D.comp (fρ : T →* B)) (fun y => by
      have : fρ (1 + (l : O) ^ c • y) = 1 := by
        rw [map_add, map_one, map_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hc, add_zero]
      exact (congrArg D this).trans D.map_one)
    (fun i t => map_eq_of_conj_on_generators hT fρ (f i) (ρ (Pi.mulSingle i (F i))) (fun g => by
      have := congrArg ρ' (hφ i g)
      rw [map_mul, map_mul, map_inv] at this
      rw [hf, MonoidHom.comp_apply, hfρ, hfρ]
      exact congrArg Units.val this) D t)
  refine ⟨piH π g, ?_⟩
  rw [← e1 _ _ ev1, ← e1 _ _ ev2]
  obtain ⟨U, hU, -⟩ := unit_of hT (u := mp O m v') (by simpa [av', mp_eq] using aug_mem m v')
  exact ⟨by rw [← hU]; exact U.isUnit.map fρ, hg.trans (congrArg (fun z => D (fρ (mp O m v')) * D z) (hfρ g))⟩
end PadicSections.G.EqualDeterminants
