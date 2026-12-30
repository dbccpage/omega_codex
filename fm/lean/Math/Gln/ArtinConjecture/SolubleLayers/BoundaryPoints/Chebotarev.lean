import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
noncomputable section
namespace ArtinSoluble.D
open Filter Topology Lines

def nd {X : Type} [TopologicalSpace X] (x : X) : Filter X := countableGenerate (𝓝 x).sets

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
instance (x : X) : CountableInterFilter (nd x) := by unfold nd; infer_instance
theorem countableNhds_le_nhds (x : X) : nd x ≤ 𝓝 x := fun _ h => CountableGenerateSets.basic h
theorem le_countableNhds {l : Filter X} [CountableInterFilter l] {x : X} (h : l ≤ 𝓝 x) : l ≤ nd x :=
  le_countableGenerate_iff_of_countableInterFilter.2 h
theorem tendsto_countableNhds {f : X → Y} {x : X} (h : ContinuousAt f x) : Tendsto f (nd x) (nd (f x)) :=
  le_countableNhds (h.mono_left (countableNhds_le_nhds x))

theorem eventually_eq [FirstCountableTopology Y] [T1Space Y] {f : X → Y} {x : X} (h : ContinuousAt f x) :
    ∀ᶠ y in nd x, f y = f x := by
  obtain ⟨U, hU⟩ := (𝓝 (f x)).exists_antitone_basis
  filter_upwards [(eventually_countable_forall (l := nd x) (p := fun y n => f y ∈ U n)).2
    fun n => countableNhds_le_nhds x (h (hU.mem n))] with y hy
  by_contra hne
  obtain ⟨n, hn⟩ := hU.mem_iff.1 (compl_singleton_mem_nhds (Ne.symm hne))
  exact hn (hy n) rfl

theorem eventually_eq_of_isCont {A M : Type} [CommRing A] [IsNoetherianRing A] [AddCommGroup M] [Module A M]
    {f : X → M} (h : IsCont A f) (x : X) : ∀ᶠ y in nd x, f y = f x := by
  obtain ⟨N, hN, -, h⟩ := h
  filter_upwards [eventually_countable_forall.2 fun n => (h n x).filter_mono (countableNhds_le_nhds x)] with y hy
  exact sub_eq_zero.1 (IsCont.krull hN hy)

def Steady {M : Type} (f : X → M) : Prop := ∀ x, ∀ᶠ y in nd x, f y = f x
end

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {g x : 𝔾 p} {q : Marked p}

structure IsStd (K : LimitField p) (q : Marked p) : Prop extends q.IsDeep K where
  tame : q.w.tame q.τ = 1

def Distinct (K : LimitField p) (Q : Finset (Marked p)) : Prop := ∀ a ∈ Q, ∀ b ∈ Q, ∀ g ∈ K, g • a.w = b.w → a = b

variable (p) in
def fresh : Filter (Marked p) := comap (fun q => q.w.char) cofinite

def near (K : LimitField p) (x : 𝔾 p) : Filter (Marked p) := comap Marked.φ (nd x) ⊓ fresh p ⊓ 𝓟 {q | IsStd K q}

@[simps] def bar (g : 𝔾 p) (q : Marked p) : Marked p := ⟨g • q.w, g * q.τ⁻¹ * g⁻¹, g * q.φ * g⁻¹⟩

theorem near_le_fresh : near K x ≤ fresh p := inf_le_left.trans inf_le_right
theorem near_std : ∀ᶠ q in near K x, IsStd K q := mem_inf_of_right (mem_principal_self _)
theorem near_φ : Tendsto Marked.φ (near K x) (nd x) := tendsto_iff_comap.2 (inf_le_left.trans inf_le_left)

theorem fresh_char {X : Set (Germ (NatHyperfilter : Filter ℕ) ℕ)} (h : X.Finite) : ∀ᶠ q in fresh p, q.w.char ∉ X :=
  tendsto_comap.eventually h.eventually_cofinite_notMem

theorem fresh_notMem {S : Set (Place p)} (h : (Place.char '' S).Finite) : ∀ᶠ q in fresh p, ∀ g : 𝔾 p, g • q.w ∉ S :=
  (fresh_char h).mono fun q h g k => h ⟨_, k, by simp⟩

theorem fresh_ne (J : Finset (Marked p)) : ∀ᶠ q in fresh p, ∀ a ∈ J, a.w.char ≠ q.w.char :=
  (fresh_char (J.finite_toSet.image fun a => a.w.char)).mono fun _ h a ha k => h ⟨a, ha, k⟩

theorem fresh_I_le (L : LimitField p) : ∀ᶠ q in fresh p, q.w.I ≤ L.toSubgroup := by
  obtain ⟨S, hS, h⟩ := L.exists_level
  exact (fresh_notMem hS.finite).mono fun q k => h _ (by simpa using k 1)

theorem tendsto_frobenius_near (x : K.toSubgroup) : Tendsto (fun q => inK K.toSubgroup q.φ) (near K x) (nd x) := by
  have : ContinuousAt (inK K.toSubgroup) x :=
    (K.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := x)).1 <| by
      exact (continuous_id.congr fun y : K.toSubgroup => (inK_coe _ y).symm).continuousAt
  have h := (tendsto_countableNhds this).comp (near_φ (K := K))
  rwa [inK_coe] at h

theorem Steady.near {M : Type} {f : K.toSubgroup → M} (h : Steady f) (x : K.toSubgroup) :
    ∀ᶠ q in near K x, f (inK K.toSubgroup q.φ) = f x := (tendsto_frobenius_near x).eventually (h x)

theorem eventually_eps (x : 𝔾 p) : ∀ᶠ y in nd x, eps p y = eps p x :=
  (eventually_eq (Units.continuous_val.comp (eps p).continuous).continuousAt).mono fun _ h => Units.ext h

theorem IsStd.of_frob (hm : q.w.IsMoving) (hτ : q.τ ∈ q.w.I ⊓ K) (ht : q.w.tame q.τ = 1) (hφ : q.w.IsFrob K q.φ)
    (he : eps p q.φ = 1) : IsStd K q :=
  ⟨⟨⟨hm, ⟨hτ, by simp [ht]⟩, hφ⟩, (hφ.isDeep_iff hm.not_mem_pPlaces).2 he⟩, ht⟩

theorem frequently_pow {n : ℕ} (hn : 0 < n) (hg : g ^ n ∈ K) (hmin : ∀ m, 0 < m → m < n → g ^ m ∉ K)
    (he : eps p (g ^ n) = 1) {s : Set (𝔾 p)} (hs : s ∈ nd g) :
    ∃ᶠ q in near K (g ^ n), ∃ y ∈ s, q.w.IsFrobQ y ∧ q.φ = y ^ n := by
  refine ((((nd (g ^ n)).basis_sets.comap Marked.φ).inf (hasBasis_cofinite.comap _)).inf_principal _).frequently_iff.2 ?_
  rintro ⟨t, X⟩ ⟨ht, hX⟩
  have hp := fun m => tendsto_countableNhds (continuous_pow m).continuousAt (x := g)
  have h1 : ∀ᶠ y in nd g, ∀ m : ℕ, y ^ m ∈ K ↔ g ^ m ∈ K := eventually_countable_forall.2 fun m => by
    by_cases h : g ^ m ∈ K
    · exact mem_of_superset (hp m (countableNhds_le_nhds _ (K.isOpen.mem_nhds h))) fun y k => iff_of_true k h
    · exact mem_of_superset (hp m (countableNhds_le_nhds _ (K.isClosed.isOpen_compl.mem_nhds h))) fun y k => iff_of_false k h
  obtain ⟨𝒰, h𝒰, hc, hsub⟩ := mem_countableGenerate_iff.1
    (((h1.and hs).and (hp n ht)).and ((hp n).eventually (eventually_eps _)))
  have : ∀ U : 𝒰, ∃ M : LimitField p, ∀ y ∈ M, g * y ∈ U.1 := fun U => by
    obtain ⟨V, hV, ho, hm⟩ := mem_nhds_iff.1 (h𝒰 U.2)
    obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (ho.preimage (continuous_const_mul g)) (by simpa)
    exact ⟨M.toOpenSubgroup, fun y hy => hV (hM hy)⟩
  choose M hM using this
  have := hc.to_subtype
  obtain ⟨w, y, hm, hw, hy, -, h⟩ := chebotarevQ g ((Set.countable_range M).insert K) hX.countable
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := @hsub y fun U hU => by simpa using hM ⟨U, hU⟩ _ (h _ (.inr ⟨_, rfl⟩)).2
  obtain ⟨τ, hτ, hτ1⟩ := Place.tame_surjOn hm.not_mem_pPlaces 1
  have hI := (h K (.inl rfl)).1
  refine ⟨⟨w, τ, y ^ n⟩, ⟨⟨h3, hw⟩, .of_frob hm ⟨hτ, hI hτ⟩ hτ1 ?_ (h4.trans he)⟩, y, h2, hy, rfl⟩
  have hf : w.IsFrob (⊤ : LimitField p) y := Place.isFrob_top.2 hy
  have hu : w.Unram (⊤ : LimitField p) K := inf_le_left.trans hI
  have hd := hf.pow_mem_iff le_top hu
  have d := (hd n).1 ((h1 n).2 hg)
  have := le_antisymm (Nat.le_of_dvd hn d) (not_lt.1 fun k =>
    hmin _ (Nat.pos_of_dvd_of_pos d hn) k ((h1 _).1 ((hd _).2 dvd_rfl)))
  exact this ▸ hf.pow le_top hu

theorem frequently_split (hx : x ∈ K) (he : eps p x = 1) : ∃ᶠ q in near K x, q.w.D ≤ K.toSubgroup := by
  have := frequently_pow (K := K) (g := x) one_pos (by simpa) (by omega) (by simpa) (countableNhds_le_nhds _ (K.isOpen.mem_nhds hx))
  rw [pow_one] at this
  refine (this.and_eventually (near_le_fresh (fresh_I_le K))).mono fun q ⟨⟨y, hy, hf, _⟩, hI⟩ => ?_
  have hf : q.w.IsFrob (⊤ : LimitField p) y := Place.isFrob_top.2 hf
  exact fun z hz => hf.D_le K.isClosed (inf_le_left.trans hI) hy ⟨hz, trivial⟩

theorem frequently_inert (hg : g ∉ K) (h2 : g * g ∈ K) (he : eps p g = -1) {s : Set (𝔾 p)} (hs : s ∈ nd g) :
    ∃ᶠ q in near K (g * g), ∃ y ∈ s, q.w.IsFrobQ y ∧ q.φ = y * y := by
  simpa only [sq] using frequently_pow (K := K) (g := g) two_pos (by rwa [sq])
    (fun m _ _ => by rwa [show m = 1 by omega, pow_one]) (by simp [he]) hs

theorem IsStd.bar (h : IsStd K q) (hg : ∀ x, g * x * g⁻¹ ∈ K ↔ x ∈ K) (he : eps p g = -1) : IsStd K (bar g q) := by
  have hτ := inv_mem h.isTau.1
  have e := Place.eps_eq_one_of_mem_I h.moving.not_mem_pPlaces hτ.1
  refine .of_frob (by simpa using h.moving) ⟨Place.conj_mem_I_smul.2 hτ.1, (hg _).2 hτ.2⟩ ?_ (h.isFrob.conj hg) ?_
  · have h1 := q.w.tame_mul q.τ⁻¹ q.τ
    have h0 : q.w.tame 1 = 0 := by simpa using q.w.tame_mul 1 1
    rw [inv_mul_cancel, h0, e, h.tame] at h1
    rw [bar_w, bar_τ, Place.tame_smul, q.w.tame_conj g e, he]
    push_cast at h1 ⊢
    linear_combination h1
  · simpa using (h.isFrob.isDeep_iff h.moving.not_mem_pPlaces).1 h.deep

theorem tendsto_bar_fresh (g : 𝔾 p) : Tendsto (bar g) (fresh p) (fresh p) :=
  tendsto_comap_iff.2 (by simpa [Function.comp_def, fresh] using tendsto_comap)

theorem tendsto_bar (hg : ∀ x, g * x * g⁻¹ ∈ K ↔ x ∈ K) (he : eps p g = -1) (x : 𝔾 p) :
    Tendsto (bar g) (near K x) (near K (g * x * g⁻¹)) :=
  tendsto_inf.2 ⟨tendsto_inf.2 ⟨tendsto_comap_iff.2
    ((tendsto_countableNhds (IsTopologicalGroup.continuous_conj g).continuousAt).comp near_φ),
    (tendsto_bar_fresh g).mono_left near_le_fresh⟩, tendsto_principal.2 (near_std.mono fun _ h => h.bar hg he)⟩

omit [Fact p.Prime] in
theorem Distinct.mono {P Q : Finset (Marked p)} (h : Distinct K Q) (k : P ⊆ Q) : Distinct K P :=
  fun a ha b hb => h a (k ha) b (k hb)

omit [Fact p.Prime] in
theorem Distinct.singleton (q : Marked p) : Distinct K {q} := by simp [Distinct]

noncomputable instance : DecidableEq (Marked p) := Classical.decEq _

theorem Distinct.union {P Q : Finset (Marked p)} (h : Distinct K P) (k : Distinct K Q)
    (d : ∀ b ∈ Q, ∀ a ∈ P, a.w.char ≠ b.w.char) : Distinct K (P ∪ Q) := by
  intro a ha b hb g hg e
  rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
  exacts [h a ha b hb g hg e, (d b hb a ha (by simp [← e])).elim, (d a ha b hb (by simp [← e])).elim, k a ha b hb g hg e]

theorem smul_ne_bar (hg : g ∉ K) (hq : q.w.D ≤ K) (hx : x ∈ K) : x • q.w ≠ g • q.w := fun e =>
  hg (by simpa using K.toSubgroup.mul_mem hx (hq (x := x⁻¹ * g) (Place.mem_D.2 (by rw [mul_smul, ← e, inv_smul_smul]))))

theorem ne_bar (hg : g ∉ K) (hq : q.w.D ≤ K) : q ≠ bar g q := fun e =>
  smul_ne_bar hg hq K.one_mem (by rw [one_smul]; exact congrArg Marked.w e)

theorem Distinct.pair (hg : g ∉ K) (hq : q.w.D ≤ K) : Distinct K {q, bar g q} := by
  simp only [Distinct, Finset.mem_insert, Finset.mem_singleton]
  rintro a (rfl | rfl) b (rfl | rfl) x hx e
  exacts [rfl, (smul_ne_bar hg hq hx e).elim, (smul_ne_bar hg hq (inv_mem hx) (inv_smul_eq_iff.2 e.symm)).elim, rfl]

structure IsConj (K : LimitField p) (g : 𝔾 p) : Prop where
  conj : ∀ x, g * x * g⁻¹ ∈ K ↔ x ∈ K
  not_mem : g ∉ K
  sq : g * g ∈ K
  eps : eps p g = -1

def IsConj.θ (h : IsConj K g) : K.toSubgroup →* K.toSubgroup :=
  ((MulAut.conj g).toMonoidHom.comp K.toSubgroup.subtype).codRestrict _ fun x => (h.conj x).2 x.2

@[simp] theorem IsConj.coe_θ (h : IsConj K g) (x : K.toSubgroup) : (h.θ x : 𝔾 p) = g * x * g⁻¹ := rfl

def IsConj.φ (h : IsConj K g) : K.toSubgroup := ⟨g * g, h.sq⟩

@[simp] theorem IsConj.coe_φ (h : IsConj K g) : (h.φ : 𝔾 p) = g * g := rfl

theorem IsConj.mul (h : IsConj K g) (hx : x ∈ K) (he : ArtinSoluble.eps p x = 1) : IsConj K (x * g) where
  conj y := by
    rw [show x * g * y * (x * g)⁻¹ = x * (g * y * g⁻¹) * x⁻¹ by group, mul_mem_cancel_right (inv_mem hx),
      mul_mem_cancel_left hx, h.conj]
  not_mem := by rw [mul_mem_cancel_left hx]; exact h.not_mem
  sq := by simpa [mul_assoc] using mul_mem (mul_mem hx ((h.conj x).2 hx)) h.sq
  eps := by simp [he, h.eps]

end ArtinSoluble.D
