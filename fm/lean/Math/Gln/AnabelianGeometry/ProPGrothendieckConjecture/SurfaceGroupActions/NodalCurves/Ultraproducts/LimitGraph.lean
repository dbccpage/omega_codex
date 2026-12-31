import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Ultraproducts.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem ultrafilter_exists_eventually_of_finite₂ {I T : Type} [Finite T] {𝒰 : Ultrafilter I} {p : I → T → Prop}
    (h : ∀ᶠ i in 𝒰, ∃ t, p i t) : ∃ t, ∀ᶠ i in 𝒰, p i t := by
  by_contra hn
  have hn' : ∀ t, ¬ ∀ᶠ i in 𝒰, p i t := fun t ht => hn ⟨t, ht⟩
  have h2 : ∀ᶠ i in 𝒰, ∀ t, ¬ p i t := eventually_all.2 fun t => Ultrafilter.eventually_not.2 (hn' t)
  obtain ⟨i, ⟨t, ht⟩, h3⟩ := (h.and h2).exists
  exact h3 t ht

theorem ultrafilter_eventually_const_of_bounded {I : Type} {𝒰 : Ultrafilter I} (bd : ℕ) {g : I → ℕ} (hb : ∀ i, g i ≤ bd) :
    ∃ N, ∀ᶠ i in 𝒰, g i = N := by
  obtain ⟨t, ht⟩ := ultrafilter_exists_eventually_of_finite₂ (𝒰 := 𝒰) (p := fun i (t : Fin (bd + 1)) => g i = t.val)
    (Eventually.of_forall fun i => ⟨⟨g i, Nat.lt_succ_of_le (hb i)⟩, rfl⟩)
  exact ⟨t.val, ht⟩

def sigmaSndTransport {α : Type} {T : α → Type} (x : Σ w, T w) {w0 : α} (h : x.1 = w0) : T w0 := h ▸ x.2

theorem sigma_mk_sigmaSndTransport {α : Type} {T : α → Type} (x : Σ w, T w) {w0 : α} (h : x.1 = w0) :
    (⟨w0, sigmaSndTransport x h⟩ : Σ w, T w) = x := by
  subst h; rfl

theorem sum_ncard_fibre_eq_card {H V : Type} [Fintype H] [Fintype V] (s : H → V) :
    ∑ v, ({η | s η = v} : Set H).ncard = Fintype.card H := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := s) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext η
  simp

section
variable {C : Type} [Field C] [CharZero C] [IsAlgClosed C]

omit [CharZero C] [IsAlgClosed C] in
theorem component_genus_le {X : NodalCurve C} {B : Finset C} {h : ℕ} (hA : X.IsAdmissibleNodalCurve B h) (v : X.V) : gen C (X.C v).F ≤ h := by
  obtain ⟨-, hSs, heu, -⟩ := hA
  unfold GenusWeightedGraph.eu at heu
  have h1 : X.G.dg v ≤ ∑ w, X.G.dg w := Finset.single_le_sum (fun w _ => hSs w) (Finset.mem_univ v)
  have h2 := (show X.G.dg v = 2 * (gen C (X.C v).F : ℤ) - 2 + (({η | X.G.s η = v} : Set X.G.H).ncard : ℤ) from rfl)
  omega

omit [CharZero C] [IsAlgClosed C] in
theorem card_halfEdges_le_genus_add_vertices {X : NodalCurve C} {B : Finset C} {h n : ℕ} (hA : X.IsAdmissibleNodalCurve B h) (hV : Fintype.card X.V ≤ n) :
    Fintype.card X.H ≤ 2 * h + 2 * n := by
  obtain ⟨-, -, heu, -⟩ := hA
  unfold GenusWeightedGraph.eu at heu
  have hV' : Fintype.card X.G.V ≤ n := hV
  have key : ∀ v, (({η | X.G.s η = v} : Set X.G.H).ncard : ℤ) ≤ X.G.dg v + 2 := fun v => by
    have h2 := (show X.G.dg v = 2 * (gen C (X.C v).F : ℤ) - 2 + (({η | X.G.s η = v} : Set X.G.H).ncard : ℤ) from rfl)
    omega
  have h3 : ∑ v, (({η | X.G.s η = v} : Set X.G.H).ncard : ℤ) ≤ ∑ v, (X.G.dg v + 2) :=
    Finset.sum_le_sum fun v _ => key v
  rw [Finset.sum_add_distrib, heu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
  have h4 : (Fintype.card X.G.H : ℤ) = ∑ v, (({η | X.G.s η = v} : Set X.G.H).ncard : ℤ) := by
    rw [← sum_ncard_fibre_eq_card X.G.s, Nat.cast_sum]
  show Fintype.card X.G.H ≤ 2 * h + 2 * n
  have h5 : (Fintype.card X.G.V : ℤ) ≤ n := by exact_mod_cast hV'
  omega

end

theorem ultralimitCurveExists_of_ul1 : UltraproductFirstStatement → UltralimitCurveExists := by
  intro hul C _ _ _ K _ _ _ I 𝒰 κ hk X B h n hX
  have hVb : ∀ i, Fintype.card (X i).V ≤ n := fun i => by
    obtain ⟨hV, -, -⟩ := (hX i).2; exact hV
  have hHb : ∀ i, Fintype.card (X i).H ≤ 2 * h + 2 * n := fun i => card_halfEdges_le_genus_add_vertices (hX i).1 (hVb i)
  obtain ⟨N, hN⟩ := ultrafilter_eventually_const_of_bounded (𝒰 := 𝒰) n hVb
  obtain ⟨Mh, hM⟩ := ultrafilter_eventually_const_of_bounded (𝒰 := 𝒰) (2 * h + 2 * n) hHb
  obtain ⟨⟨s, ι⟩, hs0⟩ := ultrafilter_exists_eventually_of_finite₂ (𝒰 := 𝒰) (p := fun i (st : (Fin Mh → Fin N) × (Fin Mh → Fin Mh)) =>
      ∃ (E : (X i).V ≃ Fin N) (F : (X i).H ≃ Fin Mh),
        ∀ η, st.1 η = E ((X i).nd (F.symm η)).1 ∧ st.2 η = F ((X i).ι (F.symm η))) (by
    filter_upwards [hN, hM] with i h1 h2
    exact ⟨(fun η => Fintype.equivFinOfCardEq h1 ((X i).nd ((Fintype.equivFinOfCardEq h2).symm η)).1,
      fun η => Fintype.equivFinOfCardEq h2 ((X i).ι ((Fintype.equivFinOfCardEq h2).symm η))),
      Fintype.equivFinOfCardEq h1, Fintype.equivFinOfCardEq h2, fun η => ⟨rfl, rfl⟩⟩)
  have hs : ∀ᶠ i in 𝒰, ∃ (E : (X i).V ≃ Fin N) (F : (X i).H ≃ Fin Mh),
      ∀ η, s η = E ((X i).nd (F.symm η)).1 ∧ ι η = F ((X i).ι (F.symm η)) := hs0
  have hE : ∀ i, ∃ (e : Fin N → (X i).V) (pl : ∀ η : Fin Mh, ((X i).C (e (s η))).FunctionFieldPlace),
      (∃ (E : (X i).V ≃ Fin N) (F : (X i).H ≃ Fin Mh),
        ∀ η, s η = E ((X i).nd (F.symm η)).1 ∧ ι η = F ((X i).ι (F.symm η))) →
      e.Bijective ∧ ∃ r : Fin Mh ≃ (X i).H, ∀ η, (X i).ι (r η) = r (ι η) ∧ (X i).nd (r η) = ⟨e (s η), pl η⟩ := by
    intro i
    by_cases hg : ∃ (E : (X i).V ≃ Fin N) (F : (X i).H ≃ Fin Mh),
        ∀ η, s η = E ((X i).nd (F.symm η)).1 ∧ ι η = F ((X i).ι (F.symm η))
    · obtain ⟨E, F, hEF⟩ := hg
      have hq : ∀ η, ((X i).nd (F.symm η)).1 = E.symm (s η) := fun η => by
        rw [(hEF η).1, Equiv.symm_apply_apply]
      refine ⟨E.symm, fun η => sigmaSndTransport ((X i).nd (F.symm η)) (hq η),
        fun _ => ⟨E.symm.bijective, F.symm, fun η => ⟨?_, (sigma_mk_sigmaSndTransport _ (hq η)).symm⟩⟩⟩
      rw [(hEF η).2, Equiv.symm_apply_apply]
    · obtain ⟨hC, -⟩ := (hX i).1
      obtain ⟨v0⟩ : Nonempty (X i).V := hC.1
      obtain ⟨P0⟩ := exists_place (k := C) (F := ((X i).C v0).F)
      exact ⟨fun _ => v0, fun _ => P0, fun h' => absurd h' hg⟩
  choose e pl hepl using hE
  have hL := fun v : Fin N => hul C K I 𝒰 κ hk (fun i => (X i).C (e i v)) (max n h) (fun i => by
    obtain ⟨-, -, hdeg⟩ := (hX i).2
    exact ⟨(hdeg _).trans (le_max_left _ _), (component_genus_le (hX i).1 _).trans (le_max_right _ _)⟩)
  choose L fL qL hL using hL
  have hQ : ∀ η : Fin Mh, ∃ Q : (L (s η)).FunctionFieldPlace, ∀ᶠ i in 𝒰, qL (s η) Q i = pl i η :=
    fun η => ((hL (s η)).sq fun i => pl i η).exists
  choose Q hQ using hQ
  have hQall : ∀ᶠ i in 𝒰, ∀ η, qL (s η) (Q η) i = pl i η := eventually_all.2 hQ
  have hinv : ∀ η, ι (ι η) = η ∧ ι η ≠ η := by
    obtain ⟨i, E, F, hEF⟩ := hs.exists
    intro η
    rw [(hEF η).2, (hEF _).2, Equiv.symm_apply_apply, ((X i).inv _).1, Equiv.apply_symm_apply]
    refine ⟨rfl, fun h' => ((X i).inv (F.symm η)).2 ?_⟩
    have h'' := congrArg F.symm h'
    rw [Equiv.symm_apply_apply] at h''
    exact h''
  have hinj : (fun η : Fin Mh => (⟨s η, Q η⟩ : Σ v, (L v).FunctionFieldPlace)).Injective := by
    obtain ⟨i, hg, hQi⟩ := (hs.and hQall).exists
    obtain ⟨-, r, hr⟩ := hepl i hg
    intro η η' hh
    have h1 := congrArg (fun z : Σ v, (L v).FunctionFieldPlace => (⟨e i z.1, qL z.1 z.2 i⟩ : Σ w, ((X i).C w).FunctionFieldPlace)) hh
    simp only at h1
    rw [hQi η, hQi η', ← (hr η).2, ← (hr η').2] at h1
    exact r.injective ((X i).inj h1)
  refine ⟨{ V := Fin N, H := Fin Mh, C := L, nd := fun η => ⟨s η, Q η⟩, inj := hinj, ι := ι, inv := hinv },
    e, fL, qL, fun v => hL v, ?_⟩
  filter_upwards [hs, hQall] with i hg hQi
  obtain ⟨hb, r, hr⟩ := hepl i hg
  refine ⟨hb, r, fun η => ⟨(hr η).1, ?_⟩⟩
  rw [(hr η).2]
  show (⟨e i (s η), pl i η⟩ : Σ w, ((X i).C w).FunctionFieldPlace) = ⟨e i (s η), qL (s η) (Q η) i⟩
  rw [hQi η]

end ProPGrothendieck.NodalCurveReduction
