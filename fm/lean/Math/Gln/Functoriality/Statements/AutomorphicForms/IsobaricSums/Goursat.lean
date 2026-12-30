import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
section
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
namespace GoursatGraph
variable {S : Type} [AddCommGroup S] [Module ℂ S] (B : Subalgebra ℂ (Module.End ℂ S))

theorem hull_le {N U : Submodule ℂ S} (h : ∀ b ∈ B, ∀ x ∈ N, b x ∈ U) : hull B N ≤ U := by
  unfold hull
  rw [Submodule.span_le]
  rintro _ ⟨b, hb, x, hx, rfl⟩
  exact h b hb x hx

theorem le_hull (N : Submodule ℂ S) : N ≤ hull B N := fun x hx =>
  Submodule.subset_span ⟨1, B.one_mem, x, hx, by simp⟩

theorem hull_invt (N : Submodule ℂ S) : Invt B (hull B N) := by
  intro b hb y hy
  unfold hull at hy ⊢
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b', hb', x, hx, rfl⟩ := hz
    exact Submodule.subset_span ⟨b * b', B.mul_mem hb hb', x, hx, rfl⟩
  | zero => simp
  | add z w _ _ hz hw => rw [map_add]; exact Submodule.add_mem _ hz hw
  | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ c hz

def graphSub (E : Module.End ℂ S) (Γe : Submodule ℂ (S × S)) (V₁ : Submodule ℂ S) : Submodule ℂ (S × S) where
  carrier := {q | q.1 ∈ V₁ ∧ q.2 ∈ hull B (Γe.map (LinearMap.snd ℂ S S)) ∧ ∀ b ∈ B, (E (b q.1), E (b q.2)) ∈ Γe}
  add_mem' := by
    rintro q q' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨Submodule.add_mem _ h1 h1', Submodule.add_mem _ h2 h2', fun b hb => ?_⟩
    have := Submodule.add_mem _ (h3 b hb) (h3' b hb)
    simpa using this
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _, fun b hb => by
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero]; exact Γe.zero_mem⟩
  smul_mem' := by
    rintro c q ⟨h1, h2, h3⟩
    refine ⟨Submodule.smul_mem _ c h1, Submodule.smul_mem _ c h2, fun b hb => ?_⟩
    have := Submodule.smul_mem _ c (h3 b hb)
    simpa using this

def lowerSub (E : Module.End ℂ S) (Γe : Submodule ℂ (S × S)) : Submodule ℂ S where
  carrier := {a | a ∈ hull B (Γe.map (LinearMap.snd ℂ S S)) ∧ ∀ b ∈ B, ((0 : S), E (b a)) ∈ Γe}
  add_mem' := by
    rintro a a' ⟨ha, h⟩ ⟨ha', h'⟩
    refine ⟨Submodule.add_mem _ ha ha', fun b hb => ?_⟩
    have := Submodule.add_mem _ (h b hb) (h' b hb)
    simpa using this
  zero_mem' := ⟨Submodule.zero_mem _, fun b hb => by simp only [map_zero]; exact Γe.zero_mem⟩
  smul_mem' := by
    rintro c a ⟨ha, h⟩
    refine ⟨Submodule.smul_mem _ c ha, fun b hb => ?_⟩
    have := Submodule.smul_mem _ c (h b hb)
    simpa using this

theorem graph {E : Module.End ℂ S} {Mp V₀ V₁ : Submodule ℂ S} (hirr : IsIrreducibleSubquotient₂ B V₀ V₁)
    (hE0 : ∀ x ∈ V₀, E x ∈ V₀) (hfix : ∀ y ∈ Mp, E y = y) {f : S} (hf1 : f ∈ V₁) (hf0 : f ∉ V₀)
    (hEf : E f = f) (Γe : Submodule ℂ (S × S))
    (h1 : ∀ b ∈ B, ∀ q ∈ Γe, (E (b q.1), E (b q.2)) ∈ Γe)
    (h2a : ∀ x, (x, (0 : S)) ∈ Γe → x ∈ V₀) (h2b : ∀ x ∈ V₀, (E x, (0 : S)) ∈ Γe)
    (h3 : ∃ y, (f, y) ∈ Γe) (h4 : ∀ q ∈ Γe, q.1 ∈ V₁ ∧ q.2 ∈ Mp) :
    ∃ (A₀ A₁ : Submodule ℂ S) (T : S →ₗ[ℂ] S), IsIrreducibleSubquotient₂ B A₀ A₁ ∧ A₁ ≤ hull B Mp ∧ V₁.map T ⊔ A₀ = A₁ ∧
      ∀ f ∈ V₁, (T f ∈ A₀ ↔ f ∈ V₀) ∧ ∀ b ∈ B, T (b f) - b (T f) ∈ A₀ := by
  obtain ⟨hI0, hI1, hlt, hmax⟩ := hirr
  set Y := Γe.map (LinearMap.snd ℂ S S) with hY
  set A₁ := hull B Y with hA₁
  set A₀ := lowerSub B E Γe with hA₀
  set G := graphSub B E Γe V₁ with hG
  have memG : ∀ u a, (u, a) ∈ G ↔ u ∈ V₁ ∧ a ∈ A₁ ∧ ∀ b ∈ B, (E (b u), E (b a)) ∈ Γe := fun _ _ => Iff.rfl
  have memA0 : ∀ a, a ∈ A₀ ↔ a ∈ A₁ ∧ ∀ b ∈ B, ((0 : S), E (b a)) ∈ Γe := fun _ => Iff.rfl
  have hYA : ∀ q ∈ Γe, q.2 ∈ A₁ := fun q hq => le_hull B Y (Submodule.mem_map_of_mem hq)
  have hinv : ∀ b ∈ B, ∀ u a, (u, a) ∈ G → (b u, b a) ∈ G := by
    intro b hb u a h
    obtain ⟨h1', h2', h3'⟩ := h
    exact ⟨hI1 b hb u h1', hull_invt B Y b hb a h2', fun b' hb' => h3' (b' * b) (B.mul_mem hb' hb)⟩
  have hsubG : ∀ u a u' a', (u, a) ∈ G → (u', a') ∈ G → (u - u', a - a') ∈ G := by
    intro u a u' a' h h'
    have := G.sub_mem h h'
    simpa using this
  have hG0' : ∀ a, ((0 : S), a) ∈ G ↔ a ∈ A₀ := by
    intro a
    rw [memG, memA0]
    constructor
    · rintro ⟨-, ha, h⟩
      exact ⟨ha, fun b hb => by simpa using h b hb⟩
    · rintro ⟨ha, h⟩
      exact ⟨V₁.zero_mem, ha, fun b hb => by simpa using h b hb⟩
  have hG0 : ∀ u, (u, (0 : S)) ∈ G ↔ u ∈ V₀ := by
    intro u
    constructor
    · rintro ⟨hu1, -, hu⟩
      by_contra hu0
      set W := hull B (Submodule.span ℂ {u}) ⊔ V₀ with hW
      have hWi : Invt B W := by
        intro b hb x hx
        obtain ⟨h, hh, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
        rw [map_add]
        exact Submodule.add_mem_sup (hull_invt B _ b hb h hh) (hI0 b hb v hv)
      have hW1 : W ≤ V₁ := sup_le (hull_le B fun b hb x hx =>
        hI1 b hb x ((Submodule.span_singleton_le_iff_mem u V₁).mpr hu1 hx)) hlt.le
      have huW : u ∈ W := Submodule.mem_sup_left (le_hull B _ (Submodule.mem_span_singleton_self u))
      rcases hmax W hWi le_sup_right hW1 with h | h
      · exact hu0 (h ▸ huW)
      · have hfW : f ∈ W := h ▸ hf1
        obtain ⟨h', hh, v, hv, hsum⟩ := Submodule.mem_sup.mp hfW
        have hK : hull B (Submodule.span ℂ {u}) ≤ Submodule.comap ((LinearMap.inl ℂ S S).comp E) Γe := by
          refine hull_le B fun b hb x hx => ?_
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          have := Γe.smul_mem c (hu b hb)
          simp only [map_zero, Prod.smul_mk, smul_zero] at this
          simpa using this
        have hEh : E h' ∈ V₀ := h2a _ (by simpa using hK hh)
        apply hf0
        rw [← hEf, ← hsum, map_add]
        exact V₀.add_mem hEh (hE0 v hv)
    · intro hu
      refine ⟨hlt.le hu, A₁.zero_mem, fun b hb => ?_⟩
      simpa using h2b _ (hI0 b hb u hu)
  have hfst : ∀ u ∈ V₁, ∃ a, (u, a) ∈ G := by
    set W := G.map (LinearMap.fst ℂ S S) with hW
    have hWi : Invt B W := by
      intro b hb x hx
      obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hx
      exact Submodule.mem_map_of_mem (f := LinearMap.fst ℂ S S) (hinv b hb q.1 q.2 hq)
    have hW0 : V₀ ≤ W := fun v hv => Submodule.mem_map.mpr ⟨(v, 0), (hG0 v).mpr hv, rfl⟩
    have hW1 : W ≤ V₁ := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hx
      exact hq.1
    obtain ⟨y, hy⟩ := h3
    have hfW : f ∈ W := Submodule.mem_map.mpr ⟨(f, y), ⟨hf1, hYA _ hy, fun b hb => h1 b hb _ hy⟩, rfl⟩
    rcases hmax W hWi hW0 hW1 with h | h
    · exact absurd (h ▸ hfW) hf0
    · intro u hu
      obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp (h ▸ hu : u ∈ W)
      exact ⟨q.2, hq⟩
  have hsnd : ∀ a ∈ A₁, ∃ u, (u, a) ∈ G := by
    set W := G.map (LinearMap.snd ℂ S S) with hW
    have hYW : ∀ b ∈ B, ∀ y ∈ Y, b y ∈ W := by
      intro b hb y hy
      obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hy
      have hqG : (q.1, q.2) ∈ G := ⟨(h4 q hq).1, hYA q hq, fun b' hb' => h1 b' hb' q hq⟩
      exact Submodule.mem_map.mpr ⟨_, hinv b hb _ _ hqG, rfl⟩
    intro a ha
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp (hull_le B hYW ha)
    exact ⟨q.1, hq⟩
  obtain ⟨T, hTG⟩ : ∃ T : S →ₗ[ℂ] S, ∀ u ∈ V₁, (u, T u) ∈ G := by
    let f₀ : G →ₗ[ℂ] V₁ := LinearMap.codRestrict V₁ ((LinearMap.fst ℂ S S).comp G.subtype) (fun q => q.2.1)
    have hr : LinearMap.range f₀ = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro v
      obtain ⟨a, ha⟩ := hfst v.1 v.2
      exact ⟨⟨(v.1, a), ha⟩, rfl⟩
    obtain ⟨g, hg⟩ := f₀.exists_rightInverse_of_surjective hr
    obtain ⟨T, hT⟩ := LinearMap.exists_extend ((LinearMap.snd ℂ S S).comp (G.subtype.comp g))
    refine ⟨T, fun u hu => ?_⟩
    have h1' : ((g ⟨u, hu⟩ : G) : S × S).1 = u := by
      have := congrArg (fun F : V₁ →ₗ[ℂ] V₁ => ((F ⟨u, hu⟩ : V₁) : S)) hg
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      exact this
    have h2' : T u = ((g ⟨u, hu⟩ : G) : S × S).2 := by
      have := LinearMap.congr_fun hT ⟨u, hu⟩
      simpa using this
    have : ((g ⟨u, hu⟩ : G) : S × S) ∈ G := (g ⟨u, hu⟩).2
    rw [h2']
    convert this using 1
    exact Prod.ext h1'.symm rfl
  have hA01 : A₀ ≤ A₁ := fun a ha => ha.1
  refine ⟨A₀, A₁, T, ⟨?_, hull_invt B Y, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro b hb a ha
    have := hinv b hb 0 a ((hG0' a).mpr ha)
    rw [map_zero] at this
    exact (hG0' _).mp this
  · refine lt_of_le_of_ne hA01 fun heq => ?_
    obtain ⟨y, hy⟩ := h3
    have hyA : y ∈ A₀ := by rw [heq]; exact hYA _ hy
    have h0 := ((memA0 y).mp hyA).2 1 B.one_mem
    rw [Module.End.one_apply, hfix y (h4 _ hy).2] at h0
    have := Γe.sub_mem hy h0
    simp only [Prod.mk_sub_mk, sub_zero, sub_self] at this
    exact hf0 (h2a f this)
  · intro U hUi hU0 hU1
    set W := (G ⊓ Submodule.prod ⊤ U).map (LinearMap.fst ℂ S S) with hW
    have memW : ∀ u, u ∈ W ↔ ∃ a ∈ U, (u, a) ∈ G := by
      intro u
      constructor
      · intro hu
        obtain ⟨q, ⟨hq, -, hqU⟩, rfl⟩ := Submodule.mem_map.mp hu
        exact ⟨q.2, hqU, hq⟩
      · rintro ⟨a, ha, h⟩
        exact Submodule.mem_map.mpr ⟨(u, a), ⟨h, trivial, ha⟩, rfl⟩
    have hWi : Invt B W := by
      intro b hb u hu
      obtain ⟨a, ha, h⟩ := (memW u).mp hu
      exact (memW _).mpr ⟨b a, hUi b hb a ha, hinv b hb u a h⟩
    have hW0 : V₀ ≤ W := fun v hv => (memW v).mpr ⟨0, U.zero_mem, (hG0 v).mpr hv⟩
    have hW1 : W ≤ V₁ := by
      intro u hu
      obtain ⟨a, -, h⟩ := (memW u).mp hu
      exact h.1
    rcases hmax W hWi hW0 hW1 with h | h
    · left
      refine le_antisymm (fun a ha => ?_) hU0
      obtain ⟨u, hu⟩ := hsnd a (hU1 ha)
      have huV : u ∈ V₀ := h ▸ (memW u).mpr ⟨a, ha, hu⟩
      have := hsubG u a u 0 hu ((hG0 u).mpr huV)
      rw [sub_self, sub_zero] at this
      exact (hG0' a).mp this
    · right
      refine le_antisymm hU1 (fun a ha => ?_)
      obtain ⟨u, hu⟩ := hsnd a ha
      have huW : u ∈ W := h ▸ hu.1
      obtain ⟨a', ha', hua'⟩ := (memW u).mp huW
      have := hsubG u a u a' hu hua'
      rw [sub_self] at this
      have h0 := hU0 ((hG0' _).mp this)
      have := U.add_mem h0 ha'
      rwa [sub_add_cancel] at this
  · refine hull_le B fun b hb x hx => Submodule.subset_span ⟨b, hb, x, ?_, rfl⟩
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hx
    exact (h4 q hq).2
  · refine le_antisymm (sup_le ?_ hA01) (fun a ha => ?_)
    · rintro _ ⟨u, hu, rfl⟩
      exact (hTG u hu).2.1
    · obtain ⟨u, hu⟩ := hsnd a ha
      have := hsubG u a u (T u) hu (hTG u hu.1)
      rw [sub_self] at this
      have h0 := (hG0' _).mp this
      have := Submodule.add_mem_sup (Submodule.mem_map_of_mem (f := T) hu.1) h0
      rwa [add_sub_cancel] at this
  · intro u hu
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun b hb => ?_⟩
    · have := hsubG u (T u) 0 (T u) (hTG u hu) ((hG0' _).mpr h)
      rw [sub_zero, sub_self] at this
      exact (hG0 u).mp this
    · have := hsubG u (T u) u 0 (hTG u hu) ((hG0 u).mpr h)
      rw [sub_self, sub_zero] at this
      exact (hG0' _).mp this
    · have := hsubG (b u) (T (b u)) (b u) (b (T u)) (hTG _ (hI1 b hb u hu)) (hinv b hb u (T u) (hTG u hu))
      rw [sub_self] at this
      exact (hG0' _).mp this
end GoursatGraph
end IsobaricSumTheory
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
namespace GoursatLemma
variable {S : Type} [AddCommGroup S] [Module ℂ S]

theorem loc_sub {B : Subalgebra ℂ (Module.End ℂ S)} {E : Module.End ℂ S}
    (hloc : ∀ (k : ℕ) (x : Fin k → S), ∃ b ∈ B, ∀ i, b (x i) = E (x i)) (N : Submodule ℂ S)
    [FiniteDimensional ℂ N] : ∃ b ∈ B, ∀ x ∈ N, b x = E x := by
  let bs := Module.finBasis ℂ N
  obtain ⟨b, hb, h⟩ := hloc _ (fun i => (bs i : S))
  refine ⟨b, hb, fun x hx => ?_⟩
  have : b.comp N.subtype = E.comp N.subtype := bs.ext fun i => h i
  exact LinearMap.congr_fun this ⟨x, hx⟩

theorem apply_mem_of_invariant {B : Subalgebra ℂ (Module.End ℂ S)} {E : Module.End ℂ S} {M M' : Submodule ℂ S}
    (hd : GoursatData B E M M') {V : Submodule ℂ S} (hV : Invt B V) : ∀ x ∈ V, E x ∈ V := by
  intro x hx
  obtain ⟨b, hb, h⟩ := hd.loc 1 (fun _ => x)
  rw [← h 0]
  exact hV b hb x hx

theorem cyclic_sup {B : Subalgebra ℂ (Module.End ℂ S)} {V₀ V₁ : Submodule ℂ S} (hirr : IsIrreducibleSubquotient₂ B V₀ V₁) {u : S}
    (hu1 : u ∈ V₁) (hu0 : u ∉ V₀) : hull B (Submodule.span ℂ {u}) ⊔ V₀ = V₁ := by
  obtain ⟨hI0, hI1, hlt, hmax⟩ := hirr
  set W := hull B (Submodule.span ℂ {u}) ⊔ V₀ with hW
  have hWi : Invt B W := by
    intro b hb x hx
    obtain ⟨h, hh, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (GoursatGraph.hull_invt B _ b hb h hh) (hI0 b hb v hv)
  have hW1 : W ≤ V₁ := sup_le (GoursatGraph.hull_le B fun b hb x hx =>
    hI1 b hb x ((Submodule.span_singleton_le_iff_mem u V₁).mpr hu1 hx)) hlt.le
  have huW : u ∈ W := Submodule.mem_sup_left (GoursatGraph.le_hull B _ (Submodule.mem_span_singleton_self u))
  rcases hmax W hWi le_sup_right hW1 with h | h
  · exact absurd (h ▸ huW) hu0
  · exact h

def pairAlg (B : Subalgebra ℂ (Module.End ℂ S)) (E : Module.End ℂ S) (Mm Mp : Submodule ℂ S) (hd : GoursatData B E Mm Mp) :
    Subalgebra ℂ (Module.End ℂ Mm × Module.End ℂ Mp) where
  carrier := {φ | ∃ b ∈ B, (∀ x : Mm, ((φ.1 x : Mm) : S) = E (b x)) ∧ ∀ y : Mp, ((φ.2 y : Mp) : S) = E (b y)}
  mul_mem' := by
    rintro φ ψ ⟨b, hb, h1, h2⟩ ⟨b', hb', h1', h2'⟩
    haveI := hd.fd
    haveI := hd.fd'
    obtain ⟨c, hc, hcE⟩ := loc_sub hd.loc ((Mm ⊔ Mp).map b')
    refine ⟨b * c * b', B.mul_mem (B.mul_mem hb hc) hb', fun x => ?_, fun y => ?_⟩
    · show ((φ.1 (ψ.1 x) : Mm) : S) = _
      rw [h1, h1', Module.End.mul_apply, Module.End.mul_apply,
        hcE _ (Submodule.mem_map_of_mem (Submodule.mem_sup_left x.2))]
    · show ((φ.2 (ψ.2 y) : Mp) : S) = _
      rw [h2, h2', Module.End.mul_apply, Module.End.mul_apply,
        hcE _ (Submodule.mem_map_of_mem (Submodule.mem_sup_right y.2))]
  add_mem' := by
    rintro φ ψ ⟨b, hb, h1, h2⟩ ⟨b', hb', h1', h2'⟩
    refine ⟨b + b', B.add_mem hb hb', fun x => ?_, fun y => ?_⟩
    · show (((φ.1 x + ψ.1 x : Mm)) : S) = _
      rw [Submodule.coe_add, h1, h1', LinearMap.add_apply, map_add]
    · show (((φ.2 y + ψ.2 y : Mp)) : S) = _
      rw [Submodule.coe_add, h2, h2', LinearMap.add_apply, map_add]
  algebraMap_mem' c := by
    haveI := hd.fd
    haveI := hd.fd'
    obtain ⟨b, hb, hbE⟩ := loc_sub hd.loc (Mm ⊔ Mp)
    refine ⟨c • b, B.smul_mem hb c, fun x => ?_, fun y => ?_⟩
    · simp [hbE _ (Submodule.mem_sup_left x.2), hd.fix _ x.2]
    · simp [hbE _ (Submodule.mem_sup_right y.2), hd.fix' _ y.2]

def pairAlgebraFstAction {B : Subalgebra ℂ (Module.End ℂ S)} {E : Module.End ℂ S} {Mm Mp : Submodule ℂ S} (hd : GoursatData B E Mm Mp) :
    pairAlg B E Mm Mp hd →+* Module.End ℂ Mm :=
  (RingHom.fst (Module.End ℂ Mm) (Module.End ℂ Mp)).comp (pairAlg B E Mm Mp hd).val.toRingHom

def homR {B : Subalgebra ℂ (Module.End ℂ S)} {E : Module.End ℂ S} {Mm Mp : Submodule ℂ S} (hd : GoursatData B E Mm Mp) :
    pairAlg B E Mm Mp hd →+* Module.End ℂ Mp :=
  (RingHom.snd (Module.End ℂ Mm) (Module.End ℂ Mp)).comp (pairAlg B E Mm Mp hd).val.toRingHom

theorem exists_subquotient_of_brauerNesbitt (hBN : BrauerNesbitt₂) {R M M' : Type} [Ring R] [Algebra ℂ R] [AddCommGroup M] [Module ℂ M] [Module R M]
    [IsScalarTower ℂ R M] [AddCommGroup M'] [Module ℂ M'] [Module R M'] [IsScalarTower ℂ R M']
    [FiniteDimensional ℂ M] [FiniteDimensional ℂ M']
    (hdet : ∀ r : R, LinearMap.det (Algebra.lsmul ℂ ℂ M r) = LinearMap.det (Algebra.lsmul ℂ ℂ M' r))
    {N₀ N₁ : Submodule R M} (hN : N₀ ≤ N₁) (hcov : N₀ ⋖ N₁) :
    ∃ (X : Type) (_ : AddCommGroup X), ∃ (_ : Module R X) (Y : Submodule R M') (cl : N₁ →ₗ[R] X)
      (p : Y →ₗ[R] X), Function.Surjective p ∧ ∀ x : N₁, cl x = 0 ↔ (x : M) ∈ N₀ := by
  haveI := (covBy_iff_quot_is_simple hN).mp hcov
  obtain ⟨Y, p, hp⟩ := hBN R M M' (N₁ ⧸ N₀.comap N₁.subtype) hdet
    ⟨N₁, (N₀.comap N₁.subtype).mkQ, Submodule.mkQ_surjective _⟩
  refine ⟨_, inferInstance, inferInstance, Y, (N₀.comap N₁.subtype).mkQ, p, hp, fun x => ?_⟩
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

theorem data_gen (hBN : BrauerNesbitt₂) {B : Subalgebra ℂ (Module.End ℂ S)} {E : Module.End ℂ S} {Mm Mp V₀ V₁ : Submodule ℂ S}
    (hd : GoursatData B E Mm Mp) (hirr : IsIrreducibleSubquotient₂ B V₀ V₁) (hE1 : ∀ x ∈ V₁, E x ∈ Mm) {f : S} (hf1 : f ∈ V₁)
    (hf0 : f ∉ V₀) (hEf : E f = f) {R : Type} [iRg : Ring R] [iAl : Algebra ℂ R] [iL : Module R Mm]
    [iT : IsScalarTower ℂ R Mm] [iR : Module R Mp] [iT' : IsScalarTower ℂ R Mp]
    (hrb : ∀ b ∈ B, ∃ r : R, (∀ x : Mm, ((r • x : Mm) : S) = E (b x)) ∧ ∀ y : Mp, ((r • y : Mp) : S) = E (b y))
    (hall : ∀ r : R, ∃ b ∈ B, ∀ x : Mm, ((r • x : Mm) : S) = E (b x))
    (hdet : ∀ r : R, LinearMap.det (Algebra.lsmul ℂ ℂ Mm r) = LinearMap.det (Algebra.lsmul ℂ ℂ Mp r)) :
    ∃ Γe : Submodule ℂ (S × S), (∀ b ∈ B, ∀ q ∈ Γe, (E (b q.1), E (b q.2)) ∈ Γe) ∧
      (∀ x, (x, (0 : S)) ∈ Γe → x ∈ V₀) ∧ (∀ x ∈ V₀, (E x, (0 : S)) ∈ Γe) ∧ (∃ y, (f, y) ∈ Γe) ∧
      ∀ q ∈ Γe, q.1 ∈ V₁ ∧ q.2 ∈ Mp := by
  have hirr' := hirr
  obtain ⟨hI0, hI1, hlt, hmax⟩ := hirr
  haveI := hd.fd
  haveI := hd.fd'
  have hsm : ∀ V : Submodule ℂ S, Invt B V → ∀ (r : R) (x : Mm), (x : S) ∈ V.map E →
      ((r • x : Mm) : S) ∈ V.map E := by
    intro V hV r x hx
    obtain ⟨b, hb, h1⟩ := hall r
    obtain ⟨v, hv, hxv⟩ := Submodule.mem_map.mp hx
    refine Submodule.mem_map.mpr ⟨b x, hV b hb x ?_, (h1 x).symm⟩
    rw [← hxv]
    exact apply_mem_of_invariant hd hV v hv
  let NS : ∀ V : Submodule ℂ S, Invt B V → Submodule R Mm := fun V hV =>
    { carrier := {x | (x : S) ∈ V.map E}
      add_mem' := fun {x y} hx hy => by
        show ((x + y : Mm) : S) ∈ V.map E
        rw [Submodule.coe_add]
        exact (V.map E).add_mem hx hy
      zero_mem' := by
        show ((0 : Mm) : S) ∈ V.map E
        rw [Submodule.coe_zero]
        exact (V.map E).zero_mem
      smul_mem' := fun r x hx => hsm V hV r x hx }
  let N₁ := NS V₁ hI1
  let N₀ := NS V₀ hI0
  have memN1 : ∀ x : Mm, x ∈ N₁ ↔ (x : S) ∈ V₁.map E := fun _ => Iff.rfl
  have memN0 : ∀ x : Mm, x ∈ N₀ ↔ (x : S) ∈ V₀.map E := fun _ => Iff.rfl
  have hN : N₀ ≤ N₁ := fun x hx => Submodule.map_mono hlt.le hx
  have hfM : f ∈ Mm := hEf ▸ hE1 f hf1
  have hfN : (⟨f, hfM⟩ : Mm) ∈ N₁ := (memN1 _).mpr (Submodule.mem_map.mpr ⟨f, hf1, hEf⟩)
  have hcov : N₀ ⋖ N₁ := by
    rw [covBy_iff_lt_and_eq_or_eq]
    refine ⟨lt_of_le_of_ne hN fun heq => ?_, fun U hU0 hU1 => ?_⟩
    · have : (⟨f, hfM⟩ : Mm) ∈ N₀ := heq ▸ hfN
      obtain ⟨v, hv, hv'⟩ := Submodule.mem_map.mp ((memN0 _).mp this)
      have := apply_mem_of_invariant hd hI0 v hv
      rw [hv'] at this
      exact hf0 this
    · by_cases hU : U ≤ N₀
      · left
        exact le_antisymm hU hU0
      · right
        refine le_antisymm hU1 fun z hz => ?_
        obtain ⟨x, hxU, hx0⟩ := SetLike.not_le_iff_exists.mp hU
        obtain ⟨v, hv, hxv⟩ := Submodule.mem_map.mp ((memN1 _).mp (hU1 hxU))
        have hx1 : (x : S) ∈ V₁ := hxv ▸ apply_mem_of_invariant hd hI1 v hv
        have hEx : E x = x := by rw [← hxv, ← Module.End.mul_apply, hd.idem]
        have hxV0 : (x : S) ∉ V₀ := fun h => hx0 ((memN0 _).mpr (Submodule.mem_map.mpr ⟨x, h, hEx⟩))
        have hW := cyclic_sup hirr' hx1 hxV0
        let U' : Submodule ℂ S := (U.restrictScalars ℂ).map Mm.subtype
        have hK : hull B (Submodule.span ℂ {(x : S)}) ≤ U'.comap E := GoursatGraph.hull_le B fun b hb y hy => by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
          obtain ⟨r, hr, -⟩ := hrb b hb
          rw [Submodule.mem_comap, map_smul, map_smul]
          exact U'.smul_mem c (Submodule.mem_map.mpr ⟨r • x, U.smul_mem r hxU, hr x⟩)
        obtain ⟨v₁, hv₁, hzv⟩ := Submodule.mem_map.mp ((memN1 _).mp hz)
        rw [← hW] at hv₁
        obtain ⟨h, hh, v₀, hv₀, rfl⟩ := Submodule.mem_sup.mp hv₁
        obtain ⟨u, huU, hu⟩ := Submodule.mem_map.mp (hK hh)
        have hw : (⟨E v₀, hE1 v₀ (hlt.le hv₀)⟩ : Mm) ∈ U :=
          hU0 ((memN0 _).mpr (Submodule.mem_map.mpr ⟨v₀, hv₀, rfl⟩))
        have hzu : z = u + ⟨E v₀, hE1 v₀ (hlt.le hv₀)⟩ := by
          apply Subtype.ext
          rw [Submodule.coe_add, ← hzv, map_add]
          congr 1
          exact hu.symm
        rw [hzu]
        exact U.add_mem huU hw
  obtain ⟨X, iX, iXm, Y', cl, p, hp, hcl⟩ := exists_subquotient_of_brauerNesbitt hBN hdet hN hcov
  have hcs : ∀ (c : ℂ) (m : Mm), ((algebraMap ℂ R c • m : Mm) : S) = c • (m : S) := by
    intro c m
    rw [algebraMap_smul, Submodule.coe_smul]
  let Γe : Submodule ℂ (S × S) :=
    { carrier := {q | ∃ (x : N₁) (y : Y'), ((x : Mm) : S) = q.1 ∧ ((y : Mp) : S) = q.2 ∧ cl x = p y}
      add_mem' := by
        rintro q q' ⟨x, y, hx, hy, hxy⟩ ⟨x', y', hx', hy', hxy'⟩
        refine ⟨x + x', y + y', ?_, ?_, ?_⟩
        · rw [Submodule.coe_add, Submodule.coe_add, hx, hx', Prod.fst_add]
        · rw [Submodule.coe_add, Submodule.coe_add, hy, hy', Prod.snd_add]
        · rw [map_add, map_add, hxy, hxy']
      zero_mem' := ⟨0, 0, rfl, rfl, by rw [map_zero, map_zero]⟩
      smul_mem' := by
        rintro c q ⟨x, y, hx, hy, hxy⟩
        refine ⟨algebraMap ℂ R c • x, algebraMap ℂ R c • y, ?_, ?_, ?_⟩
        · rw [Submodule.coe_smul, hcs, hx, Prod.smul_fst]
        · rw [Submodule.coe_smul, algebraMap_smul, Submodule.coe_smul, hy, Prod.smul_snd]
        · rw [map_smul, map_smul, hxy] }
  have memΓ : ∀ q, q ∈ Γe ↔ ∃ (x : N₁) (y : Y'), ((x : Mm) : S) = q.1 ∧ ((y : Mp) : S) = q.2 ∧ cl x = p y :=
    fun _ => Iff.rfl
  refine ⟨Γe, ?_, ?_, ?_, ?_, ?_⟩
  · rintro b hb q ⟨x, y, hx, hy, hxy⟩
    obtain ⟨r, hr1, hr2⟩ := hrb b hb
    refine ⟨r • x, r • y, ?_, ?_, ?_⟩
    · rw [Submodule.coe_smul, hr1, hx]
    · rw [Submodule.coe_smul, hr2, hy]
    · rw [map_smul, map_smul, hxy]
  · rintro z ⟨x, y, hx, hy, hxy⟩
    have hy0 : y = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      exact hy
    rw [hy0, map_zero, hcl] at hxy
    obtain ⟨v, hv, hxv⟩ := Submodule.mem_map.mp ((memN0 _).mp hxy)
    have hx' : ((x : Mm) : S) = z := hx
    rw [← hx', ← hxv]
    exact apply_mem_of_invariant hd hI0 v hv
  · intro z hz
    have hzM : E z ∈ Mm := hE1 z (hlt.le hz)
    have hz0 : (⟨E z, hzM⟩ : Mm) ∈ N₀ := (memN0 _).mpr (Submodule.mem_map.mpr ⟨z, hz, rfl⟩)
    refine ⟨⟨⟨E z, hzM⟩, hN hz0⟩, 0, rfl, rfl, ?_⟩
    rw [map_zero, hcl]
    exact hz0
  · obtain ⟨y, hy⟩ := hp (cl ⟨⟨f, hfM⟩, hfN⟩)
    exact ⟨_, ⟨⟨f, hfM⟩, hfN⟩, y, rfl, rfl, hy.symm⟩
  · rintro q ⟨x, y, hx, hy, hxy⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨v, hv, hxv⟩ := Submodule.mem_map.mp ((memN1 _).mp x.2)
      rw [← hx, ← hxv]
      exact apply_mem_of_invariant hd hI1 v hv
    · rw [← hy]
      exact (y : Mp).2

theorem data (hBN : BrauerNesbitt₂) {B : Subalgebra ℂ (Module.End ℂ S)} {E : Module.End ℂ S} {Mm Mp V₀ V₁ : Submodule ℂ S}
    (hd : GoursatData B E Mm Mp) (hirr : IsIrreducibleSubquotient₂ B V₀ V₁) (hE1 : ∀ x ∈ V₁, E x ∈ Mm) {f : S} (hf1 : f ∈ V₁)
    (hf0 : f ∉ V₀) (hEf : E f = f) :
    ∃ Γe : Submodule ℂ (S × S), (∀ b ∈ B, ∀ q ∈ Γe, (E (b q.1), E (b q.2)) ∈ Γe) ∧
      (∀ x, (x, (0 : S)) ∈ Γe → x ∈ V₀) ∧ (∀ x ∈ V₀, (E x, (0 : S)) ∈ Γe) ∧ (∃ y, (f, y) ∈ Γe) ∧
      ∀ q ∈ Γe, q.1 ∈ V₁ ∧ q.2 ∈ Mp := by
  have hirr' := hirr
  obtain ⟨hI0, hI1, hlt, hmax⟩ := hirr
  haveI := hd.fd
  haveI := hd.fd'
  let R := pairAlg B E Mm Mp hd
  letI iL : Module R Mm := Module.compHom Mm (pairAlgebraFstAction hd)
  letI iR : Module R Mp := Module.compHom Mp (homR hd)
  haveI : IsScalarTower ℂ R Mm := ⟨fun c r x => rfl⟩
  haveI : IsScalarTower ℂ R Mp := ⟨fun c r x => rfl⟩
  have hrb : ∀ b ∈ B, ∃ r : R, (∀ x : Mm, ((r • x : Mm) : S) = E (b x)) ∧ ∀ y : Mp, ((r • y : Mp) : S) = E (b y) := by
    intro b hb
    obtain ⟨h, h', -⟩ := hd.det b hb
    exact ⟨⟨((E * b).restrict h, (E * b).restrict h'), b, hb, fun x => rfl, fun y => rfl⟩, fun x => rfl, fun y => rfl⟩
  have hdet : ∀ r : R, LinearMap.det (Algebra.lsmul ℂ ℂ Mm r) = LinearMap.det (Algebra.lsmul ℂ ℂ Mp r) := by
    rintro ⟨φ, b, hb, h1, h2⟩
    obtain ⟨h, h', hd'⟩ := hd.det b hb
    have e1 : Algebra.lsmul ℂ ℂ Mm (⟨φ, b, hb, h1, h2⟩ : R) = (E * b).restrict h :=
      LinearMap.ext fun x => Subtype.ext (h1 x)
    have e2 : Algebra.lsmul ℂ ℂ Mp (⟨φ, b, hb, h1, h2⟩ : R) = (E * b).restrict h' :=
      LinearMap.ext fun y => Subtype.ext (h2 y)
    rw [e1, e2, hd']
  have hall : ∀ r : R, ∃ b ∈ B, ∀ x : Mm, ((r • x : Mm) : S) = E (b x) := by
    rintro ⟨φ, b, hb, h1, h2⟩
    exact ⟨b, hb, h1⟩
  exact data_gen hBN hd hirr' hE1 hf1 hf0 hEf (R := R) (iL := iL) (iR := iR) hrb hall hdet

theorem conditionalGoursat_aux : ConditionalGoursat := by
  intro hBN S _ _ B E M M' V₀ V₁ hd hirr hE1 ⟨f, hf1, hf0, hEf⟩
  obtain ⟨Γe, h1, h2a, h2b, h3, h4⟩ := data hBN hd hirr hE1 hf1 hf0 hEf
  exact GoursatGraph.graph B hirr (apply_mem_of_invariant hd hirr.1) hd.fix' hf1 hf0 hEf Γe h1 h2a h2b h3 h4

end GoursatLemma

theorem conditionalGoursat_holds : ConditionalGoursat := GoursatLemma.conditionalGoursat_aux

end IsobaricSumTheory
end
end
