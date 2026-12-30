import Mathlib
set_option autoImplicit false
open Module
noncomputable section
namespace ArtinGaloisProofs.CrystallineCocycleBound

theorem ev_fin {E H Y : Type} [Field E] [AddCommGroup Y] [Module E Y] (W : Submodule E (H → Y))
    [FiniteDimensional E W] : ∃ s : Finset H, ∀ w ∈ W, (∀ h ∈ s, w h = 0) → w = 0 := by
  classical
  let K : Finset H → Submodule E (H → Y) := fun s =>
    { carrier := {w | w ∈ W ∧ ∀ h ∈ s, w h = 0}
      add_mem' := fun {a b} ha hb => ⟨W.add_mem ha.1 hb.1, fun h hh => by simp [ha.2 h hh, hb.2 h hh]⟩
      zero_mem' := ⟨W.zero_mem, fun _ _ => rfl⟩
      smul_mem' := fun c a ha => ⟨W.smul_mem c ha.1, fun h hh => by simp [ha.2 h hh]⟩ }
  have hK : ∀ s, K s ≤ W := fun s _ hx => hx.1
  have fK : ∀ s, FiniteDimensional E (K s) := fun s => Submodule.finiteDimensional_of_le (hK s)
  have ex : ∃ m, ∃ s, finrank E (K s) = m := ⟨_, ∅, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec ex
  refine ⟨s, fun w hw h0 => by_contra fun hne => ?_⟩
  have wK : w ∈ K s := ⟨hw, h0⟩
  obtain ⟨h, hh⟩ : ∃ h, w h ≠ 0 := by
    by_contra hc
    exact hne (funext fun x => by_contra fun hx => hc ⟨x, hx⟩)
  have lt : K (insert h s) < K s := by
    refine lt_of_le_of_ne (fun x hx => ⟨hx.1, fun i hi => hx.2 i (Finset.mem_insert_of_mem hi)⟩) fun e => hh ?_
    have : w ∈ K (insert h s) := e ▸ wK
    exact this.2 h (Finset.mem_insert_self h s)
  have h1 := Submodule.finrank_lt_finrank_of_lt lt
  have h2 := Nat.find_min' ex (⟨insert h s, rfl⟩ : ∃ s', finrank E (K s') = finrank E (K (insert h s)))
  omega

theorem lat {O E G H : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field E] [Algebra O E]
    [IsFractionRing O E] {n : ℕ} (f : H → G) (S : Set (G → Matrix (Fin n) (Fin n) O))
    (W : Submodule E (H → Matrix (Fin n) (Fin n) E)) [FiniteDimensional E W]
    (hW : ∀ z ∈ S, (fun h => (z (f h)).map (algebraMap O E)) ∈ W)
    (hs : ∀ z ∈ S, ∀ g, (∀ h, f h ≠ g) → z g = 0) :
    ∃ (d : ℕ) (w : Fin d → G → Matrix (Fin n) (Fin n) O), d ≤ finrank E W ∧
      (∀ i, w i ∈ Submodule.span O S) ∧ S ⊆ Submodule.span O (Set.range w) := by
  classical
  let M := Submodule.span O S
  let Φ : (G → Matrix (Fin n) (Fin n) O) →ₗ[O] (H → Matrix (Fin n) (Fin n) E) :=
    LinearMap.pi fun h => (Algebra.linearMap O E).mapMatrix ∘ₗ LinearMap.proj (f h)
  have hΦ : ∀ z h, Φ z h = (z (f h)).map (algebraMap O E) := fun _ _ => rfl
  have inj : Function.Injective (algebraMap O E) := IsFractionRing.injective O E
  have mW : ∀ z ∈ M, Φ z ∈ W.restrictScalars O := fun z hz => by
    refine Submodule.span_induction (fun x hx => ?_) (by simp) (fun x y _ _ hx hy => by
      rw [map_add]; exact Submodule.add_mem _ hx hy) (fun c x _ hx => by
      rw [map_smul]; exact Submodule.smul_mem _ c hx) hz
    exact hW x hx
  have mS : ∀ z ∈ M, ∀ g, (∀ h, f h ≠ g) → z g = 0 := fun z hz g hg => by
    refine Submodule.span_induction (p := fun x _ => x g = 0) (fun x hx => hs x hx g hg) rfl
      (fun x y _ _ hx hy => by simp [hx, hy]) (fun c x _ hx => by simp [hx]) hz
  obtain ⟨s, hsW⟩ := ArtinGaloisProofs.CrystallineCocycleBound.ev_fin W
  let ev : (G → Matrix (Fin n) (Fin n) O) →ₗ[O] (s → Matrix (Fin n) (Fin n) O) :=
    LinearMap.pi fun h => LinearMap.proj (f h)
  have zero_of : ∀ z ∈ M, (∀ h ∈ s, z (f h) = 0) → z = 0 := fun z hz h0 => by
    have e1 : Φ z = 0 := hsW _ (mW z hz) fun h hh => by rw [hΦ, h0 h hh, Matrix.map_zero _ (map_zero _)]
    funext g
    by_cases hg : ∃ h, f h = g
    · obtain ⟨h, rfl⟩ := hg
      have := congrFun e1 h
      rw [hΦ] at this
      ext a b
      exact inj (by simpa using congrFun (congrFun this a) b)
    · exact mS z hz g fun h e => hg ⟨h, e⟩
  have evInj : Function.Injective (ev ∘ₗ M.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact Subtype.ext (zero_of z z.2 fun h hh => congrFun hz ⟨h, hh⟩)
  have : IsNoetherian O M := isNoetherian_of_injective _ evInj
  have : Module.Finite O M := inferInstance
  have : Module.Free O M := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis O M
  let w : Fin (finrank O M) → G → Matrix (Fin n) (Fin n) O := fun i => (b i : G → Matrix (Fin n) (Fin n) O)
  have spw : Submodule.span O (Set.range w) = M := by
    have : Set.range w = M.subtype '' Set.range b := by
      ext x; simp [w]
    rw [this, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨finrank O M, w, ?_, fun i => (b i).2, by rw [spw]; exact Submodule.subset_span⟩
  have li : LinearIndependent O (fun i => Φ (w i)) := by
    have : LinearIndependent O w := b.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
    refine LinearIndependent.map' (f := Φ.domRestrict M) b.linearIndependent ?_
    rw [LinearMap.ker_eq_bot']
    intro z hz
    exact Subtype.ext (zero_of z z.2 fun h _ => by
      have := congrFun hz h
      simp only [LinearMap.domRestrict_apply, Pi.zero_apply] at this
      rw [hΦ] at this
      ext a b'
      exact inj (by simpa using congrFun (congrFun this a) b'))
  have liE : LinearIndependent E (fun i => Φ (w i)) := (LinearIndependent.iff_fractionRing O E).1 li
  have liW : LinearIndependent E (fun i => (⟨Φ (w i), mW _ (b i).2⟩ : W)) :=
    LinearIndependent.of_comp W.subtype liE
  simpa using liW.fintype_card_le_finrank

theorem card_lt {ι : Type} [Fintype ι] [LinearOrder ι] :
    Fintype.card {ab : ι × ι // ab.1 < ab.2} * 2 = Fintype.card ι * (Fintype.card ι - 1) := by
  classical
  have e1 : Fintype.card {ab : ι × ι // ab.1 < ab.2} = Fintype.card {ab : ι × ι // ab.2 < ab.1} :=
    Fintype.card_congr ⟨fun x => ⟨x.1.swap, x.2⟩, fun x => ⟨x.1.swap, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  have e2 : Fintype.card {ab : ι × ι // ab.1 = ab.2} = Fintype.card ι :=
    Fintype.card_congr ⟨fun x => x.1.1, fun i => ⟨(i, i), rfl⟩, fun x => by
      obtain ⟨⟨a, b⟩, h⟩ := x; simp only at h; subst h; rfl, fun _ => rfl⟩
  have e3 : Fintype.card {ab : ι × ι // ab.1 < ab.2} + Fintype.card {ab : ι × ι // ab.2 < ab.1} +
      Fintype.card {ab : ι × ι // ab.1 = ab.2} = Fintype.card ι * Fintype.card ι := by
    rw [← Fintype.card_prod]
    simp only [Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy x.1 x.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · refine Finset.disjoint_left.2 fun x hx hy => ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      rcases hx with h | h <;> simp [h.ne, h.ne'] at hy
    · refine Finset.disjoint_left.2 fun x hx hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact absurd hy (not_lt.2 hx.le)
  rw [e1, e2] at *
  have : Fintype.card ι * (Fintype.card ι - 1) = Fintype.card ι * Fintype.card ι - Fintype.card ι := by
    rw [Nat.mul_sub, mul_one]
  omega

end ArtinGaloisProofs.CrystallineCocycleBound
