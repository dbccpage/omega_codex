import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.MovingPart.InverseCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Constituents.ImagesSpannedBySections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.MovingPart.Saturation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Transport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.CocycleRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
def hasPureChain {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] (N : Set (V → V)) (ψ : Pt p V) (P : (_ _ : Submodule ℂ_[p] (V → ℂ_[p])) → Prop) : ℕ → Submodule ℂ_[p] (V → ℂ_[p]) → ℕ → Prop
  | 0, M, r => M = TwistedCoboundaries ψ ∧ r = 0
  | n + 1, M, r => ∃ (C : _) (t : Prop) (r' : ℕ), IsStableCocycleSubmodule N ψ C ∧ C ≤ M ∧ (∀ S', ∀ S ≤ M, C ≤ S' → IsSimpleStep₃ N ψ S' S → (P S' S ↔ t)) ∧ hasPureChain N ψ P n C r' ∧ r = r' + if t then finrank ℂ_[p] M - finrank ℂ_[p] C else 0
def T0I : Prop := ForAllGroupsAndCharacteristicLayers fun p _ _ _ _ _ G U₀ => ∃ B, ∀ O ≤ U₀, IsOpenCharacteristicSubgroup O → ∃ m ≤ B, ∃ n, HoldsForDeepGroups p G O fun N => HoldsOffThinSet fun ψ : Pt p O => hasPureChain N ψ (R2' O N ψ) n (ContinuousTwistedCocycles ψ) (m * O.relIndex U₀)
section
open Submodule LinearMap
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {N : Set (V → V)} {ψ : Pt p V} {S' S C D : Submodule ℂ_[p] (V → ℂ_[p])}
theorem le_of_tops_annihilator_ne [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] (c : IsStableCocycleSubmodule N ψ C) (d : IsStableCocycleSubmodule N ψ D) (h : ∀ S', IsSimpleStep₃ N ψ S' C → IsSimpleStep₃ N ψ (S' ⊔ D) (C ⊔ D) → an N (S' ⊔ D) (C ⊔ D) ≠ an N S' C) : C ≤ D := by
  by_contra n
  have i : ∀ {A B}, IsStableCocycleSubmodule N ψ A → IsStableCocycleSubmodule N ψ B → IsStableCocycleSubmodule N ψ (A ⊓ B) := fun a b => ⟨le_inf a.1 b.1, inf_le_left.trans a.2.1, fun k m x o => ⟨a.2.2 k m x o.1, b.2.2 k m x o.2⟩⟩
  obtain ⟨T, l, t⟩ := c0_co (i c d) c (inf_lt_left.2 n)
  have e : (T ⊔ D) ⊓ C = T := by rw [sup_inf_assoc_of_le _ t.2.2.1.le, inf_comm, sup_eq_left.2 l]
  refine h T t ⟨stable_sup₂ t.1 d, stable_sup₂ c d, (sup_le_sup_right t.2.2.1.le _).lt_of_ne fun o => t.2.2.1.ne (by rw [← e, o, inf_eq_right.2 le_sup_left]), fun X x a b => ?_⟩
    (Set.ext fun b => and_congr_right fun m => ⟨fun o x y => e.le ⟨o x (mem_sup_left y), c0_ac b x ▸ c0_as c m y⟩, fun o => ?_⟩)
  · have f : X = X ⊓ C ⊔ D := by rw [inf_sup_assoc_of_le _ (le_sup_right.trans a.le), inf_eq_left.2 b]
    rw [f, t.2.2.2 _ (i x c) ((le_inf (le_sup_left.trans a.le) t.2.2.1.le).lt_of_ne fun o => a.ne (by rw [o, ← f])) inf_le_right]
  · simp only [← c0_ac] at o ⊢
    exact (sup_le (fun x y => mem_sup_left (o x y)) fun x y => mem_sup_right (c0_as d m y) : _ ≤ (T ⊔ D).comap (combinationAction b))
variable {k k' : V →* V} (i : h6I k k')
include i
theorem comap_funLeft_comap_funLeft (S : Submodule ℂ_[p] (V → ℂ_[p])) : (S.comap (funLeft ℂ_[p] ℂ_[p] k')).comap (funLeft ℂ_[p] ℂ_[p] k) = S := Submodule.ext fun c => show (c ∘ k) ∘ k' ∈ S ↔ _ by rw [h6_f i]
variable (n : ∀ g ∈ N, k' ∘ g ∘ k ∈ N) (n' : ∀ g ∈ N, k ∘ g ∘ k' ∈ N)
include n
omit i [TopologicalSpace V] in
theorem support_mapDomain_comp_subset {b : (V → V) →₀ ℂ_[p]} (h : ↑b.support ⊆ N) : ↑(b.mapDomain (k' ∘ · ∘ k)).support ⊆ N := fun g m => by
  obtain ⟨g, o, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m)
  exact n g (h o)
theorem mapDomain_mem_an_of_mem_an_comap {b} (h : b ∈ an N (S'.comap (funLeft ℂ_[p] ℂ_[p] k)) (S.comap (funLeft ℂ_[p] ℂ_[p] k))) : b.mapDomain (k' ∘ · ∘ k) ∈ an N S' S := ⟨support_mapDomain_comp_subset n h.1, fun c m => by
  have := mem_comap.1 (h.2 (c ∘ k') ((comap_funLeft_comap_funLeft (transport_symm₃ i) S).ge m))
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  rwa [map_finsuppSum] at this⟩
include n'
theorem cn_comap_funLeft (h : IsSimpleStep₃ N (ψ.comp k) S' S) : IsSimpleStep₃ N ψ (S'.comap (funLeft ℂ_[p] ℂ_[p] k)) (S.comap (funLeft ℂ_[p] ℂ_[p] k)) := by
  have j := transport_symm₃ i
  have m : ∀ {k k' : V →* V}, h6I k k' → StrictMono (comap (funLeft ℂ_[p] ℂ_[p] k)) := fun i => Monotone.strictMono_of_injective (fun _ _ => comap_mono) (Function.LeftInverse.injective (comap_funLeft_comap_funLeft (transport_symm₃ i)))
  refine ⟨h6_st i n h.1, h6_st i n h.2.1, m i h.2.2.1, fun T t a b => ?_⟩
  rw [← h.2.2.2 _ (h6_st j n' (by rwa [h6_c i])) ((comap_funLeft_comap_funLeft j S').symm.trans_lt (m j a)) ((comap_mono b).trans_eq (comap_funLeft_comap_funLeft j S)), comap_funLeft_comap_funLeft i]
theorem kw_comap_funLeft {l : V → ℂ_[p]} (h : Kw N (ψ.comp k) S' S (l ∘ k)) : Kw N ψ (S'.comap (funLeft ℂ_[p] ℂ_[p] k)) (S.comap (funLeft ℂ_[p] ℂ_[p] k)) l := fun θ A b b' t o u v => by
  have j := transport_symm₃ i
  have e : ∀ g : V → V, k ∘ (k' ∘ g ∘ k) ∘ k' = g := fun g => funext fun y => by simp [i.2.2.1]
  have e' : ∀ g : V → V, k' ∘ (k ∘ g ∘ k') ∘ k = g := fun g => funext fun y => by simp [i.2.2.2]
  let F := (LinearEquiv.funCongrLeft (DualNumber ℂ_[p]) (DualNumber ℂ_[p]) (⟨k, k', i.2.2.2, i.2.2.1⟩ : V ≃ V))
  have z : (ContinuousTwistedCocycles θ).map F.toLinearMap = ContinuousTwistedCocycles (θ.comp k) := Submodule.ext fun c => ⟨by
    rintro ⟨c, m, rfl⟩
    exact mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp i.1, fun a b => show c (k _) = c (k a) + θ (k a) * c (k b) by rw [map_mul, (mem_Zc_iff_continuous_cocycle.1 m).2]⟩,
    fun m => ⟨c ∘ k', mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp i.2.1, fun a b => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2, i.2.2.1]⟩, funext fun y => congrArg c (i.2.2.2 y)⟩⟩
  have w : (TwistedCoboundaries θ).map F.toLinearMap = TwistedCoboundaries (θ.comp k) := by rw [TwistedCoboundaries, Submodule.map_span, Set.image_singleton]; rfl
  let E := F.ofSubmodules _ _ z
  let Φ : IR.TwistedFirstCohomology θ ≃ₗ[DualNumber ℂ_[p]] IR.TwistedFirstCohomology (θ.comp k) := Quotient.equiv _ _ E (Submodule.ext fun c => by
    obtain ⟨c, rfl⟩ := E.surjective c
    rw [mem_map_equiv, E.symm_apply_apply]
    show c.1 ∈ TwistedCoboundaries θ ↔ F c.1 ∈ TwistedCoboundaries (θ.comp k)
    rw [← w, mem_map_equiv, F.symm_apply_apply])
  have a : ∀ {T' T X' X}, an N (comap (funLeft ℂ_[p] ℂ_[p] k) T') (comap (funLeft ℂ_[p] ℂ_[p] k) T) = an N (comap (funLeft ℂ_[p] ℂ_[p] k) X') (comap (funLeft ℂ_[p] ℂ_[p] k) X) → an N T' T ⊆ an N X' X := fun q b m => by
    have := mapDomain_mem_an_of_mem_an_comap i n (q.le (mapDomain_mem_an_of_mem_an_comap j n' (b := b) (by rwa [comap_funLeft_comap_funLeft j, comap_funLeft_comap_funLeft j])))
    rwa [← Finsupp.mapDomain_comp, show _ ∘ _ = id from funext e', Finsupp.mapDomain_id] at this
  have := h (θ.comp k) (fun g => Φ.conj (A (k ∘ g ∘ k'))) (b.mapDomain (k' ∘ · ∘ k)) (b'.mapDomain (k' ∘ · ∘ k)) (fun y => t _) (fun g m c => by
    obtain ⟨c, rfl⟩ := E.surjective c
    obtain ⟨d, r, s⟩ := o _ (n' g m) c
    refine ⟨E d, funext fun y => (congrFun r (k y)).trans (congrArg (fun y => c.1 (k (g y))) (i.2.2.2 y)), ?_⟩
    show Φ (A _ (Φ.symm (Φ (Submodule.Quotient.mk c)))) = Φ (Submodule.Quotient.mk d)
    rw [Φ.symm_apply_apply, s]) (Set.union_subset (support_mapDomain_comp_subset n (Set.subset_union_left.trans u)) (support_mapDomain_comp_subset n (Set.subset_union_right.trans u)))
    fun T' T c q => (v _ _ (cn_comap_funLeft i n n' c) fun r => q ((a r).antisymm (a r.symm))).imp (mapDomain_mem_an_of_mem_an_comap i n) (mapDomain_mem_an_of_mem_an_comap i n)
  have inj := Function.LeftInverse.injective (g := (k ∘ · ∘ k')) e
  simp only [Finsupp.sum_mapDomain_index_inj inj, e, End.mul_eq_comp, ← LinearEquiv.conj_comp, trace_conj'] at this
  exact this
end
theorem stepClass_comp_of_comap {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O W : Subgroup Q} {N} {ψ : Pt p O} {S' S} {k k' : O →* O} (i : h6I k k') (n : ∀ g ∈ N, k' ∘ g ∘ k ∈ N) (n' : ∀ g ∈ N, k ∘ g ∘ k' ∈ N)
    {g : MulAut Q} (c : Continuous g) (w : ∀ y, g y ∈ W ↔ y ∈ W) (e : ∀ y, (k y : Q) = g y) (h : R2' W N ψ (S'.comap (LinearMap.funLeft ℂ_[p] ℂ_[p] k)) (S.comap (LinearMap.funLeft ℂ_[p] ℂ_[p] k))) : R2' W N (ψ.comp k) S' S :=
  let ⟨l, m, a, b, h⟩ := h
  ⟨l ∘ g, m ∘ g, ho_comp_mulAut a c w, ho_comp_mulAut b c w, fun s t o => h s t (kw_comap_funLeft i n n' (by convert o using 1; ext; simp [e]))⟩
theorem ev_iff_ek_rs {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G : Subgroup (MulAut Q)} {O : Subgroup Q} {R} : HoldsForDeepGroups p G O R ↔ HoldsForDeepAutomorphismGroups p G fun K => R (rs K O) := .rfl
theorem pureChains_of_ranksWithAlgebraicConstants (c0 : C0) (ie : RanksWithAlgebraicConstants) : T0I := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9
  have ks := saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds
  refine ⟨2 * (g - 1) * U₀.index, fun O le cr => ?_⟩
  obtain ⟨fv, -, s1, -, n1, zs, ek⟩ := (h3_c primitivesFromValuesAndPairing_holds ks p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9).2.2 O cr.1
  replace c0 := c0 p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 O h8 cr O le_rfl cr.1
  replace ie := fun M r => ie p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 O le cr.1 M r cr
  obtain ⟨_, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 O cr.1
  have := h3_dom fv
  have fd := fun ψ => ((h3_fd fv).choose_spec ψ).1
  have rk : ∀ M : Fa p O, sat M = M → ∃ r, HoldsOffThinSet fun ψ => finrank ℂ_[p] (M ψ) = r + 1 := fun M e => by
    obtain ⟨W, -, -, -, -, f⟩ := (ks p Q g a b G₀ h1 h2 h3 h4 h5 O (uc p O) M cr.1 vl_uc_apply fun _ _ => e ▸ le_sup_left).2.1
    have f := (f _ fun _ => .rfl).1
    generalize finrank (Br p O) W = r at f
    obtain ⟨ψ, -, c, o, q⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain f n1)
    have := Submodule.finiteDimensional_of_le (h3_sz (M := M) c)
    rw [e] at f
    cases r with
    | zero => exact absurd (MonoidHom.ext fun y => sub_eq_zero.1 (congrFun ((Submodule.finrank_eq_zero.1 o).le (Submodule.mem_sup_left (Submodule.subset_span rfl))) y)) q
    | succ r => exact ⟨r, f⟩
  generalize κ.range = G at *
  have key : ∀ r (M : Fa p O), IsRationalStableFamily G M → (∀ k : O →* O, ⇑k ∈ rs (U₀.map MulAut.conj) O → ∀ ψ : Pt p O, Continuous ψ → ∀ c ∈ M ψ, c ∘ k ∈ M (ψ.comp k)) → HoldsOffThinSet (fun ψ => finrank ℂ_[p] (M ψ) = r + 1) →
      ∃ m n, m * O.relIndex U₀ ≤ r ∧ HoldsForDeepGroups p G O fun N => HoldsOffThinSet fun ψ : Pt p O => hasPureChain N ψ (R2' O N ψ) n (M ψ) (m * O.relIndex U₀) := fun r => by
    induction r using Nat.strong_induction_on with | _ r ih
    intro M ra na f
    choose C rc lc hc using fun t => (c0 M t ra).2
    choose s hs using fun t => rk _ (rc t).1
    have fm : ∀ ψ : Pt p O, Continuous ψ → FiniteDimensional ℂ_[p] (M ψ) := fun ψ c => Submodule.finiteDimensional_of_le ((congrFun ra.1 ψ).ge.trans (h3_sz c))
    by_cases o : ∃ t, s t < r
    · obtain ⟨t, o⟩ := o
      have nc : ∀ k : O →* O, ⇑k ∈ rs (U₀.map MulAut.conj) O → ∀ ψ : Pt p O, Continuous ψ → ∀ c ∈ C t ψ, c ∘ k ∈ C t (ψ.comp k) := fun k m ψ _ => by
        obtain ⟨k', i⟩ := h6_inv cr.1 m
        obtain ⟨_, ⟨q, mq, rfl⟩, e⟩ := id m
        have e' : ∀ y, (k' y : Q) = MulAut.conj q⁻¹ y := fun y => (MulAut.conj q).injective (by rw [← e, i.2.2.1]; simp [mul_assoc])
        have cq : ∀ q : Q, Continuous (MulAut.conj q) := fun q => show Continuous fun v => q * v * q⁻¹ by fun_prop
        have wq : ∀ q y : Q, MulAut.conj q y ∈ O ↔ y ∈ O := fun q y => ⟨fun a => by simpa [mul_assoc] using cr.2 _ (cq q⁻¹) _ a, cr.2 _ (cq q) y⟩
        obtain ⟨K, ⟨-, -, nm⟩, v, w⟩ := HoldsForDeepAutomorphismGroups.ex (HoldsForDeepAutomorphismGroups.and ek (ev_iff_ek_rs.1 (ev_and₂ (rc t).2 (hc t))))
        have nn : ∀ {k k' : O →* O} {q : Q}, (∀ y, (k y : Q) = MulAut.conj q y) → (∀ y, (k' y : Q) = MulAut.conj q⁻¹ y) → ∀ g ∈ rs K O, k' ∘ g ∘ k ∈ rs K O := fun {k k' q} e e' _ ⟨u, a, b⟩ =>
          ⟨_, (Subgroup.mem_set_normalizer_iff.1 (nm (h8 ⟨q⁻¹, rfl⟩)) u).1 a, fun y => by simp [e, e', b]⟩
        have n := nn e e'
        have n' := nn (q := q⁻¹) e' (by simpa only [inv_inv] using e)
        have j := transport_symm₃ i
        refine ((rc t).1.ge.trans ((sat_mono_of_holdsOffThinSet_le (holdsOffThinSubset_mono (Th_and_of_isDomain w (h6_th i w)) fun ψ _ c z => le_of_tops_annihilator_ne (v ψ c) (h6_st i n (v _ (c.comp i.1))) fun S' a b d => ?_)).trans_eq (saturation_transportFamily_of_saturated i (rc t).1))) ψ
        have cn := cn_comap_funLeft j n' n (ψ := ψ.comp k) (by rw [h6_c i]; exact b)
        have l : C t ψ ⊔ transportFamily k (C t) ψ ≤ transportFamily k M ψ := sup_le (fun x o => na k m ψ c x (lc t ψ o)) (Submodule.comap_mono (lc t _))
        have y := z.2.2 _ _ ((Submodule.comap_mono l).trans_eq (comap_funLeft_comap_funLeft j _)) ((comap_funLeft_comap_funLeft j _).ge.trans (Submodule.comap_mono le_sup_right)) cn
        have y1 : R2' O (rs K O) ψ (S' ⊔ transportFamily k (C t) ψ) (C t ψ ⊔ transportFamily k (C t) ψ) ↔ R2' O (rs K O) ψ S' (C t ψ) := by simp only [R2', Kw, transportFamily, d]
        refine not_iff_self (y.symm.trans (Iff.trans ⟨fun r => ?_, fun r => stepClass_comp_of_comap i n n' (cq q) (wq q) e (by rwa [comap_funLeft_comap_funLeft i, comap_funLeft_comap_funLeft i])⟩ (y1.trans (z.1.1 S' a))))
        have := stepClass_comp_of_comap j n' n (cq q⁻¹) (wq q⁻¹) e' r
        rwa [h6_c i] at this
      obtain ⟨m, n, l, v⟩ := ih _ o _ (rc t) nc (hs t)
      obtain ⟨d, e⟩ := Nat.dvd_sub (ie M r ra.1 na f) (ie _ _ (rc t).1 nc (hs t))
      rw [mul_comm] at e
      refine ⟨m + if ¬ t then d else 0, n + 1, by rw [add_mul]; split_ifs <;> omega, ev_mono₃ (ev_and₂ (ev_and₂ v (hc t)) (rc t).2) fun N w =>
        holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain w.1.1 w.1.2) (Th_and_of_isDomain f (hs t))) fun ψ _ c z => ⟨_, ¬ t, _, w.2 ψ c, lc t ψ, z.1.2.2, z.1.1, ?_⟩⟩
      rw [add_mul, z.2.1, z.2.2]
      split_ifs <;> omega
    · push Not at o
      refine ⟨0, 0, by simp, ev_mono₃ (ev_and₂ (ev_and₂ (hc True) (hc False)) (ev_and₂ ra.2 (R' := fun N => ∀ ψ : Pt p O, Continuous ψ → IsStableCocycleSubmodule N ψ (TwistedCoboundaries ψ)) (ev_iff_ek_rs.2 (HoldsForDeepAutomorphismGroups.mono ek fun K w ψ c => ?_)))) fun N w =>
        holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain w.1.1 w.1.2) (Th_and_of_isDomain f (Th_and_of_isDomain (hs True) (hs False)))) fun ψ _ c z => ⟨by_contra fun q => ?_, by simp⟩⟩
      · obtain ⟨r, e, w⟩ := w.1
        refine ⟨le_rfl, coboundaries_le_cocycles₃ c, fun k m => ?_⟩
        obtain ⟨k, rfl⟩ := e.le m
        exact (Submodule.span_le (p := (TwistedCoboundaries ψ).comap (LinearMap.funLeft ℂ_[p] ℂ_[p] (r k)))).2 (by rintro _ rfl; exact Submodule.subset_span (funext fun y => congrArg (· - 1) ((w k).2.2 ψ c y)))
      · have := fm ψ c
        obtain ⟨T, -, y⟩ := c0_co (w.2.2 ψ c) (w.2.1 ψ c) ((w.2.1 ψ c).1.lt_of_ne' q)
        have e1 := Submodule.eq_of_le_of_finrank_le (lc True ψ) (by have := o True; omega)
        have e2 := Submodule.eq_of_le_of_finrank_le (lc False ψ) (by have := o False; omega)
        rw [e1, e2] at z
        exact (z.1.2.1 T y).1 ((z.1.1.1 T y).2 trivial)
  have ez : HoldsOffThinSet fun ψ : Pt p O => sat ContinuousTwistedCocycles ψ = ContinuousTwistedCocycles ψ := holdsOffThinSubset_mono n1 fun ψ _ c q => (h3_sz c).antisymm (zs ψ c q)
  obtain ⟨m, n, l, v⟩ := key (2 * (g - 1) * O.index) (sat ContinuousTwistedCocycles) ⟨(sat_mono_of_holdsOffThinSet_le (holdsOffThinSubset_mono ez fun _ _ _ => le_of_eq)).antisymm (sat_mono_of_holdsOffThinSet_le (holdsOffThinSubset_mono ez fun _ _ _ => ge_of_eq)), HoldsForDeepAutomorphismGroups.mono ek fun K w => h3_st fv w.1 (Th_of_forall_continuous fun ψ c => (stable_restrictedMaps_cocycles w.1 c).2.2)⟩
    (fun k m ψ _ => (h6_inv cr.1 m).elim fun k' i => h6_sat i (fun _ _ _ => comp_hom_mem_cocycles₃ i.1) ψ) (holdsOffThinSubset_mono (Th_and_of_isDomain ez (th_rk h1 h2 h3 u)) fun ψ _ _ z => by rw [z.1, z.2])
  have := O.quotient_finite_of_isOpen cr.1
  have i0 := O.index_ne_zero_of_finite
  rw [← Subgroup.relIndex_mul_index le] at l i0
  exact ⟨m, Nat.le_of_mul_le_mul_right (l.trans_eq (by ring)) (Nat.pos_of_ne_zero (left_ne_zero_of_mul i0)), n, ev_mono₃ v fun N w => holdsOffThinSubset_mono (Th_and_of_isDomain w ez) fun ψ _ _ z => z.2 ▸ z.1⟩
end ProPGrothendieck.VirtuallySolubleAction
