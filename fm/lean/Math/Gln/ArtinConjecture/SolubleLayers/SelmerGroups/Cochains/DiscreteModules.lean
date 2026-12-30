import Mathlib
namespace ArtinSoluble.DiscreteCohomology
variable {G : Type} [Group G] [TopologicalSpace G] {K : Subgroup G}
  {R : Type} [Ring R] {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

instance instInhabitedOpenNormalSubgroup : Inhabited (OpenNormalSubgroup G) := ⟨⟨⊤, by simp only [OpenSubgroup.toSubgroup_top]; infer_instance⟩⟩

def Smooth (ρ : Representation R K M) : Prop :=
  ∀ m, ∃ U : OpenNormalSubgroup G, ∀ g : K, (g : G) ∈ U → ρ g m = m

def TrivialOn (ρ : Representation R K M) (N : Subgroup G) : Prop :=
  ∀ g : K, (g : G) ∈ N → ∀ m, ρ g m = m

structure IsFin (p : ℕ) (ρ : Representation R K M) : Prop where
  finite : Finite M
  smooth : Smooth ρ
  torsion : ∃ n : ℕ, ∀ m : M, p ^ n • m = 0

def EquivOn (ρ : Representation R K M) (ρ' : Representation R K M') (H : Subgroup G)
    (φ : M →ₗ[R] M') : Prop :=
  ∀ g : K, (g : G) ∈ H → ∀ m, φ (ρ g m) = ρ' g (φ m)

def SmoothOn {α : Type} (H : Subgroup G) (f : K → α) : Prop :=
  ∃ U : OpenNormalSubgroup G, ∀ a u : K, (a : G) ∈ H → (u : G) ∈ H → (u : G) ∈ U → f (a * u) = f a

def SmoothOn₂ {α : Type} (H : Subgroup G) (f : K → K → α) : Prop :=
  ∃ U : OpenNormalSubgroup G, ∀ a b u v : K, (a : G) ∈ H → (b : G) ∈ H → (u : G) ∈ H → (v : G) ∈ H →
    (u : G) ∈ U → (v : G) ∈ U → f (a * u) (b * v) = f a b

theorem SmoothOn.const {α : Type} (H : Subgroup G) (c : α) : SmoothOn H fun _ : K => c :=
  ⟨default, by simp⟩

theorem SmoothOn.comp₂ {α β γ : Type} {H : Subgroup G} {f : K → α} {g : K → β} (hf : SmoothOn H f)
    (hg : SmoothOn H g) (F : α → β → γ) : SmoothOn H fun a => F (f a) (g a) := by
  obtain ⟨U, hU⟩ := hf; obtain ⟨V, hV⟩ := hg
  exact ⟨U ⊓ V, fun a u ha hu h => by simp only [hU a u ha hu h.1, hV a u ha hu h.2]⟩

theorem SmoothOn.anti {α : Type} {H H' : Subgroup G} {f : K → α} (hf : SmoothOn H f) (h : H' ≤ H) :
    SmoothOn H' f := hf.imp fun _ hU a u ha hu => hU a u (h ha) (h hu)

theorem SmoothOn₂.comp₂ {α β γ : Type} {H : Subgroup G} {f : K → K → α} {g : K → K → β}
    (hf : SmoothOn₂ H f) (hg : SmoothOn₂ H g) (F : α → β → γ) :
    SmoothOn₂ H fun a b => F (f a b) (g a b) := by
  obtain ⟨U, hU⟩ := hf; obtain ⟨V, hV⟩ := hg
  exact ⟨U ⊓ V, fun a b u v ha hb hu hv h h' => by
    simp only [hU a b u v ha hb hu hv h.1 h'.1, hV a b u v ha hb hu hv h.2 h'.2]⟩

variable (ρ : Representation R K M) (H : Subgroup G)

def Z0 : Submodule R M where
  carrier := {m | ∀ g : K, (g : G) ∈ H → ρ g m = m}
  zero_mem' := by simp
  add_mem' ha hb g hg := by simp [ha g hg, hb g hg]
  smul_mem' r m hm g hg := by simp [hm g hg]

def Z1 : Submodule R (K → M) where
  carrier := {h | SmoothOn H h ∧ ∀ a b : K, (a : G) ∈ H → (b : G) ∈ H → h (a * b) = h a + ρ a (h b)}
  zero_mem' := ⟨.const H 0, by simp⟩
  add_mem' hf hg := ⟨hf.1.comp₂ hg.1 (· + ·), fun a b ha hb => by
    simp only [Pi.add_apply, hf.2 a b ha hb, hg.2 a b ha hb, map_add]; abel⟩
  smul_mem' r f hf := ⟨hf.1.comp₂ hf.1 fun x _ => r • x, fun a b ha hb => by simp [hf.2 a b ha hb]⟩

def B1 : Submodule R (K → M) where
  carrier := {h | ∃ m, ∀ a : K, (a : G) ∈ H → h a = ρ a m - m}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, fun a ha => by simp only [Pi.add_apply, hm a ha, hn a ha, map_add]; abel⟩
  smul_mem' := by
    rintro r f ⟨m, hm⟩
    exact ⟨r • m, fun a ha => by simp [hm a ha, smul_sub]⟩

def Z2 : Submodule R (K → K → M) where
  carrier := {f | SmoothOn₂ H f ∧ ∀ a b c : K, (a : G) ∈ H → (b : G) ∈ H → (c : G) ∈ H →
    f (a * b) c + f a b = ρ a (f b c) + f a (b * c)}
  zero_mem' := ⟨⟨default, by simp⟩, by simp⟩
  add_mem' hf hg := ⟨hf.1.comp₂ hg.1 (· + ·), fun a b c ha hb hc => by
    simp only [Pi.add_apply, map_add]
    rw [add_add_add_comm, hf.2 a b c ha hb hc, hg.2 a b c ha hb hc]; abel⟩
  smul_mem' r f hf := ⟨hf.1.comp₂ hf.1 fun x _ => r • x, fun a b c ha hb hc => by
    simp only [Pi.smul_apply, map_smul, ← smul_add, hf.2 a b c ha hb hc]⟩

def B2 : Submodule R (K → K → M) where
  carrier := {f | ∃ u : K → M, SmoothOn H u ∧
    ∀ a b : K, (a : G) ∈ H → (b : G) ∈ H → f a b = ρ a (u b) - u (a * b) + u a}
  zero_mem' := ⟨0, .const H 0, by simp⟩
  add_mem' := by
    rintro f g ⟨u, su, hu⟩ ⟨v, sv, hv⟩
    exact ⟨u + v, su.comp₂ sv (· + ·), fun a b ha hb => by
      simp only [Pi.add_apply, hu a b ha hb, hv a b ha hb, map_add]; abel⟩
  smul_mem' := by
    rintro r f ⟨u, su, hu⟩
    exact ⟨r • u, su.comp₂ su fun x _ => r • x, fun a b ha hb => by simp [hu a b ha hb, smul_sub]⟩

variable {ρ H} {H' : Subgroup G}

omit [TopologicalSpace G] in
theorem Z0_anti (h : H' ≤ H) : Z0 ρ H ≤ Z0 ρ H' := fun _ hm g hg => hm g (h hg)
theorem Z1_anti (h : H' ≤ H) : Z1 ρ H ≤ Z1 ρ H' :=
  fun _ hf => ⟨hf.1.anti h, fun a b ha hb => hf.2 a b (h ha) (h hb)⟩
omit [TopologicalSpace G] in
theorem B1_anti (h : H' ≤ H) : B1 ρ H ≤ B1 ρ H' := fun _ ⟨m, hm⟩ => ⟨m, fun a ha => hm a (h ha)⟩
theorem Z2_anti (h : H' ≤ H) : Z2 ρ H ≤ Z2 ρ H' :=
  fun _ hf => ⟨hf.1.imp fun _ hU a b u v ha hb hu hv => hU a b u v (h ha) (h hb) (h hu) (h hv),
    fun a b c ha hb hc => hf.2 a b c (h ha) (h hb) (h hc)⟩
theorem B2_anti (h : H' ≤ H) : B2 ρ H ≤ B2 ρ H' :=
  fun _ ⟨u, su, hu⟩ => ⟨u, su.anti h, fun a b ha hb => hu a b (h ha) (h hb)⟩

theorem Z1.map_one {h : K → M} (hh : h ∈ Z1 ρ H) : h 1 = 0 := by
  simpa using hh.2 1 1 H.one_mem H.one_mem

theorem exists_small {ι : Type} {s : Set ι} (hs : s.Finite) (U : ι → OpenNormalSubgroup G) :
    ∃ V : OpenNormalSubgroup G, ∀ i ∈ s, ∀ g ∈ V, g ∈ U i := by
  obtain ⟨V, hV⟩ := (hs.image U).bddBelow
  exact ⟨V, fun i hi g hg => hV ⟨i, hi, rfl⟩ hg⟩

theorem Smooth.finite (hρ : Smooth ρ) {s : Set M} (hs : s.Finite) :
    ∃ U : OpenNormalSubgroup G, ∀ g : K, (g : G) ∈ U → ∀ m ∈ s, ρ g m = m := by
  choose U hU using hρ
  obtain ⟨V, hV⟩ := exists_small hs U
  exact ⟨V, fun g hg m hm => hU m g (hV m hm _ hg)⟩

theorem Smooth.trivialOn [Finite M] (hρ : Smooth ρ) :
    ∃ U : OpenNormalSubgroup G, TrivialOn ρ U.toSubgroup :=
  (hρ.finite Set.finite_univ).imp fun _ h g hg m => h g hg m trivial

theorem smooth_of_isOpen [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (h : ∀ m, IsOpen {g : K | ρ g m = m}) : Smooth ρ := by
  intro m
  obtain ⟨t, ht, e⟩ := isOpen_induced_iff.1 (h m)
  have e' : ∀ g : K, (g : G) ∈ t ↔ ρ g m = m := fun g => Set.ext_iff.1 e g
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ht ((e' 1).2 (by simp))
  exact ⟨U, fun g hg => (e' g).1 (hU hg)⟩

theorem B1_le_Z1 (hρ : Smooth ρ) : B1 ρ H ≤ Z1 ρ H := by
  rintro h ⟨m, hm⟩
  refine ⟨(hρ m).imp fun U hU a u ha hu h' => ?_, fun a b ha hb => ?_⟩
  · rw [hm (a * u) (H.mul_mem ha hu), hm a ha]; simp [hU u h']
  · rw [hm (a * b) (H.mul_mem ha hb), hm a ha, hm b hb]; simp

end ArtinSoluble.DiscreteCohomology
