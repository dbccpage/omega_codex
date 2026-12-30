import Mathlib
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace ArtinGaloisProofs.f7_72

section lin
variable {L V T : Type} [Field L] [AddCommGroup V] [Module L V]

def Stab (Φ : T → Module.End L V) (F : Submodule L V) : Prop := ∀ t, ∀ v ∈ F, Φ t v ∈ F

def jointGenEigenspace (Φ : T → Module.End L V) (g : T → L) : Submodule L V := ⨅ t, Module.End.maxGenEigenspace (Φ t) (g t)

theorem mem_jointGenEigenspace {Φ : T → Module.End L V} {g : T → L} {v : V} :
    v ∈ jointGenEigenspace Φ g ↔ ∀ t, ∃ k : ℕ, ((Φ t - g t • 1) ^ k) v = 0 := by
  simp only [jointGenEigenspace, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]

theorem map_mem_jointGenEigenspace {Φ : T → Module.End L V} {g : T → L} (f : Module.End L V) (hf : ∀ t, Commute (Φ t) f) :
    ∀ v ∈ jointGenEigenspace Φ g, f v ∈ jointGenEigenspace Φ g := by
  intro v hv
  simp only [jointGenEigenspace, Submodule.mem_iInf] at hv ⊢
  exact fun t => Module.End.mapsTo_maxGenEigenspace_of_comm (hf t) (g t) (hv t)

theorem scal_eq {F : Submodule L V} {v : V} (hv : v ∉ F) {a b : L} {u : V} (ha : u - a • v ∈ F) (hb : u - b • v ∈ F) :
    a = b := by
  by_contra h
  refine hv ?_
  have : (a - b) • v ∈ F := by
    have := F.sub_mem hb ha
    rwa [sub_sub_sub_cancel_left, ← sub_smul] at this
  exact (F.smul_mem_iff (sub_ne_zero.2 h)).1 this

theorem eig_eq {A : Module.End L V} {F : Submodule L V} (hF : ∀ v ∈ F, A v ∈ F) {v : V} (hv : v ∉ F) {a e : L}
    (he : A v - e • v ∈ F) {k : ℕ} (hk : ((A - a • 1) ^ k) v = 0) : e = a := by
  have h : ∀ j : ℕ, ((A - a • 1) ^ j) v - (e - a) ^ j • v ∈ F := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : (A - a • 1) (((A - a • 1) ^ j) v - (e - a) ^ j • v) ∈ F := by
        rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        exact F.sub_mem (hF _ ih) (F.smul_mem _ ih)
      have h2 : ((A - a • 1) ^ (j + 1)) v - (e - a) ^ (j + 1) • v =
          (A - a • 1) (((A - a • 1) ^ j) v - (e - a) ^ j • v) + (e - a) ^ j • (A v - e • v) := by
        rw [pow_succ', Module.End.mul_apply, map_sub, map_smul]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, pow_succ']
        module
      rw [h2]
      exact F.add_mem h1 (F.smul_mem _ he)
  by_contra hne
  refine hv ((F.smul_mem_iff (pow_ne_zero k (sub_ne_zero.2 hne))).1 ?_)
  have := h k
  rwa [hk, zero_sub, neg_mem_iff] at this

theorem joint [IsAlgClosed L] [FiniteDimensional L V] (Φ : T → Module.End L V) (hc : ∀ s t, Commute (Φ s) (Φ t))
    {F P : Submodule L V} (hFP : F < P) (hF : Stab Φ F) (hP : Stab Φ P) :
    ∃ v ∈ P, v ∉ F ∧ ∃ e : T → L, ∀ t, Φ t v - e t • v ∈ F := by
  obtain ⟨Q, ⟨hFQ, hQP, hQ⟩, hmin⟩ :=
    (wellFounded_lt (α := Submodule L V)).has_min {Q | F < Q ∧ Q ≤ P ∧ Stab Φ Q} ⟨P, hFP, le_rfl, hP⟩
  obtain ⟨v₀, hv₀, hv₀F⟩ := SetLike.exists_of_lt hFQ
  have key : ∀ t, ∃ μ : L, ∀ u ∈ Q, Φ t u - μ • u ∈ F := by
    intro t
    let M := Q.map F.mkQ
    have hM : ∀ x ∈ M, F.mapQ F (Φ t) (fun v hv => hF t v hv) x ∈ M := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨Φ t u, hQ t u hu, by simp⟩
    have : Nontrivial M := by
      refine Submodule.nontrivial_iff_ne_bot.2 fun h => hv₀F ?_
      exact (Submodule.Quotient.mk_eq_zero F).1 ((Submodule.eq_bot_iff _).1 h _ ⟨v₀, hv₀, rfl⟩)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((F.mapQ F (Φ t) fun v hv => hF t v hv).restrict hM)
    obtain ⟨⟨x, u, hu, hux⟩, hx, hx0⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, Subtype.ext_iff] at hx
    simp only [LinearMap.restrict_coe_apply, SetLike.val_smul] at hx
    subst hux
    have huF : u ∉ F := fun h => hx0 (Subtype.ext ((Submodule.Quotient.mk_eq_zero F).2 h))
    have huμ : Φ t u - μ • u ∈ F := by
      refine (Submodule.Quotient.eq F).1 ?_
      simpa using hx
    refine ⟨μ, fun w hw => ?_⟩
    let Q' : Submodule L V := Q ⊓ F.comap (Φ t - μ • 1)
    have hle : F ≤ Q' := fun x hx => ⟨hFQ.le hx, F.sub_mem (hF t x hx) (F.smul_mem μ hx)⟩
    have hst : Stab Φ Q' := by
      rintro s x ⟨hxQ, hxF⟩
      refine ⟨hQ s x hxQ, ?_⟩
      change (Φ t - μ • 1) (Φ s x) ∈ F
      have e : Φ t (Φ s x) = Φ s (Φ t x) := LinearMap.congr_fun (hc t s) x
      have := hF s _ hxF
      simpa [e] using this
    have hlt : F < Q' := SetLike.lt_iff_le_and_exists.2 ⟨hle, u, show u ∈ Q' from ⟨hu, huμ⟩, huF⟩
    have hQQ : Q' = Q := by
      by_contra hne
      exact hmin Q' ⟨hlt, inf_le_left.trans hQP, hst⟩ (lt_of_le_of_ne inf_le_left hne)
    exact (hQQ.symm ▸ hw : w ∈ Q').2
  choose e he using key
  exact ⟨v₀, hQP hv₀, hv₀F, e, fun t => he t v₀ hv₀⟩

theorem filt [IsAlgClosed L] [FiniteDimensional L V] (Φ : T → Module.End L V) (hc : ∀ s t, Commute (Φ s) (Φ t))
    (g : T → L) {P : Submodule L V} (hP : Stab Φ P) (hPg : P ≤ jointGenEigenspace Φ g) {p : Submodule L V → Prop} (h0 : p ⊥)
    (step : ∀ F v, F ≤ P → v ∈ P → (∀ t, Φ t v - g t • v ∈ F) → p F → p (F ⊔ Submodule.span L {v})) : p P := by
  obtain ⟨F, ⟨hFP, hF, hpF⟩, hmax⟩ := (wellFounded_gt (α := Submodule L V)).has_min
    {F | F ≤ P ∧ Stab Φ F ∧ p F} ⟨⊥, bot_le, fun t v hv => by simp [(Submodule.mem_bot L).1 hv], h0⟩
  rcases eq_or_lt_of_le hFP with h | h
  · exact h ▸ hpF
  obtain ⟨v, hvP, hvF, e, he⟩ := joint Φ hc h hF hP
  have heg : ∀ t, Φ t v - g t • v ∈ F := fun t => by
    obtain ⟨k, hk⟩ := mem_jointGenEigenspace.1 (hPg hvP) t
    rw [← eig_eq (hF t) hvF (he t) hk]
    exact he t
  refine absurd ?_ (hmax (F ⊔ Submodule.span L {v}) ⟨sup_le hFP ((Submodule.span_singleton_le_iff_mem _ _).2 hvP),
    fun t x hx => ?_, step F v hFP hvP heg hpF⟩)
  · exact lt_of_le_of_ne le_sup_left fun h => hvF (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
  · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [map_add, map_smul]
    refine add_mem (Submodule.mem_sup_left (hF t y hy)) (Submodule.smul_mem _ a ?_)
    rw [← sub_add_cancel (Φ t v) (g t • v)]
    exact add_mem (Submodule.mem_sup_left (heg t)) (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))

theorem exists_char {T : Type} [CommRing T] (Φ : T →+* Module.End L V) {F : Submodule L V} (hF : Stab Φ F) {v : V}
    (hv : v ∉ F) {e : T → L} (he : ∀ t, Φ t v - e t • v ∈ F) :
    ∃ g : T →+* L, ∀ t, g t = e t := by
  have h1 : e 1 = 1 := scal_eq hv (he 1) (by simp)
  have hm : ∀ s t, e (s * t) = e s * e t := fun s t => scal_eq hv (he _) (by
    have h : Φ (s * t) v - (e s * e t) • v = Φ s (Φ t v - e t • v) + e t • (Φ s v - e s • v) := by
      simp only [map_mul, Module.End.mul_apply, map_sub, map_smul]; module
    rw [h]
    exact F.add_mem (hF s _ (he t)) (F.smul_mem _ (he s)))
  have ha : ∀ s t, e (s + t) = e s + e t := fun s t => scal_eq hv (he _) (by
    have h : Φ (s + t) v - (e s + e t) • v = (Φ s v - e s • v) + (Φ t v - e t • v) := by
      simp only [map_add, LinearMap.add_apply]; module
    rw [h]
    exact F.add_mem (he s) (he t))
  exact ⟨RingHom.mk' ⟨⟨e, h1⟩, hm⟩ ha, fun t => rfl⟩

end lin

section top
variable {L : Type} [Field L] [TopologicalSpace L] [IsTopologicalRing L] [T2Space L] {ι : Type} [Fintype ι]
  {l : Filter ℕ} [l.NeBot]

omit [T2Space L] [l.NeBot] in
theorem lim_fun (φ : Module.Dual L (ι → L)) {u : ℕ → ι → L} {x : ι → L} (h : Tendsto u l (𝓝 x)) :
    Tendsto (fun n => φ (u n)) l (𝓝 (φ x)) := (φ.continuous_on_pi.tendsto x).comp h

theorem lim_mem {P : Submodule L (ι → L)} {u : ℕ → ι → L} {x : ι → L} (hu : ∀ᶠ n in l, u n ∈ P)
    (h : Tendsto u l (𝓝 x)) : x ∈ P := by
  by_contra hx
  obtain ⟨φ, hφ, hφP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine hφ (tendsto_nhds_unique (lim_fun φ h) ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hu] with n hn
  exact ((Submodule.mem_bot L).1 (hφP ▸ Submodule.mem_map_of_mem hn)).symm

theorem lim_scal {P : Submodule L (ι → L)} {u : ℕ → ι → L} {x z : ι → L} (hx : x ∉ P) {a : ℕ → L}
    (hu : ∀ n, u n - a n • x ∈ P) (h : Tendsto u l (𝓝 z)) : ∃ c, Tendsto a l (𝓝 c) ∧ z - c • x ∈ P := by
  obtain ⟨φ, hφ, hφP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hP : ∀ v ∈ P, φ v = 0 := fun v hv => (Submodule.mem_bot L).1 (hφP ▸ Submodule.mem_map_of_mem hv)
  have ha : Tendsto a l (𝓝 (φ z / φ x)) := by
    have := (lim_fun φ h).div_const (φ x)
    refine this.congr fun n => ?_
    have h0 := hP _ (hu n)
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
    rw [h0, mul_div_assoc, div_self hφ, mul_one]
  exact ⟨_, ha, lim_mem (Eventually.of_forall hu) (h.sub (ha.smul_const x))⟩

end top
end ArtinGaloisProofs.f7_72
