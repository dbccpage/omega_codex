import Mathlib
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.CanonicalAverage
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.BruhatCells
import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.DoubleCosetOrdering
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.SiegelCharacter
import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.SymplecticBruhat
import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.SymplecticCartan
section
open Finset
namespace LocalHarmonicAnalysis.GelfandKazhdan
variable {m : ℕ} {α : Type} {π : Equiv.Perm (Fin m)} {e : Fin m → α}
theorem run (h : ∀ a b : Fin m, (b : ℕ) = a + 1 → π a < π b → (π b : ℕ) = π a + 1 ∧ e a = e b) (k : ℕ) :
    ∀ a b : Fin m, (b : ℕ) = a + k → π a ≤ π b → ∀ c, a ≤ c → c ≤ b → (π c : ℕ) + a = π a + c ∧ e c = e a := by
  induction k with
  | zero => intro a b e _ c x y; rw [show c = a from Fin.ext (by have : (a : ℕ) ≤ c := x; have : (c : ℕ) ≤ b := y; omega)]; simp
  | succ k ih =>
    intro a b eb l c x y
    let a' : Fin m := ⟨a + 1, by omega⟩
    have ea : (a' : ℕ) = a + 1 := rfl
    have ne : ∀ z : Fin m, (z : ℕ) ≠ a → (π z : ℕ) ≠ π a := fun z hz q => hz (congrArg _ (π.injective (Fin.ext q)))
    have l : (π a : ℕ) ≤ π b := l
    have := ne b (by omega)
    have := ne a' (by omega)
    rcases lt_or_ge (π a) (π a') with q | q
    · obtain ⟨q1, q2⟩ := h a a' rfl q
      rcases x.eq_or_lt with rfl | x
      · simp
      · obtain ⟨r1, r2⟩ := ih a' b (by omega) (by show (π a' : ℕ) ≤ π b; omega) c x y
        exact ⟨by omega, r2.trans q2.symm⟩
    · have q : (π a' : ℕ) ≤ π a := q
      have r := ih a' b (by omega) (by show (π a' : ℕ) ≤ π b; omega)
      have r1 := (r b (by show (a' : ℕ) ≤ b; omega) le_rfl).1
      let z : Fin m := ⟨a + 1 + (π a - π a'), by omega⟩
      have ez : (z : ℕ) = a + 1 + (π a - π a') := rfl
      have := (r z (by show (a' : ℕ) ≤ z; omega) (by show (z : ℕ) ≤ b; omega)).1
      exact (ne z (by omega) (by omega)).elim
theorem mirror (h : ∀ a b : Fin m, (b : ℕ) = a + 1 → π a < π b → (π b : ℕ) = π a + 1 ∧ e a = e b) (a : Fin m) :
    π (π a).rev = a.rev ∧ e (π a).rev = e a := by
  have R : ∀ a b : Fin m, a ≤ b → π a ≤ π b → ∀ c, a ≤ c → c ≤ b → (π c : ℕ) + a = π a + c ∧ e c = e a :=
    fun a b l => run h (b - a) a b (by have : (a : ℕ) ≤ b := l; omega)
  obtain ⟨s, s1, s2⟩ := (univ.filter fun b => b ≤ a ∧ π b ≤ π a).exists_min_image id ⟨a, by simp⟩
  obtain ⟨t, t1, t2⟩ := (univ.filter fun b => a ≤ b ∧ π a ≤ π b).exists_max_image id ⟨a, by simp⟩
  simp only [mem_filter, mem_univ, true_and, id] at s1 s2 t1 t2
  have r := R s t (s1.1.trans t1.1) (s1.2.trans t1.2)
  have c : (Iio (π s)).card = (Ioi t).card := by
    refine (card_bij (fun b _ => π b) (fun b hb => ?_) (fun _ _ _ _ => fun q => π.injective q) fun y hy => ?_).symm
    · rw [mem_Ioi] at hb
      rw [mem_Iio]
      by_contra k
      have k1 := (R s b ((s1.1.trans t1.1).trans hb.le) (not_lt.1 k) a s1.1 (t1.1.trans hb.le)).1
      have k2 := (R s b ((s1.1.trans t1.1).trans hb.le) (not_lt.1 k) b ((s1.1.trans t1.1).trans hb.le) le_rfl).1
      have : (a : ℕ) ≤ b := t1.1.trans hb.le
      exact hb.not_ge (t2 b ⟨this, by show (π a : ℕ) ≤ π b; omega⟩)
    · obtain ⟨b, rfl⟩ := π.surjective y
      rw [mem_Iio] at hy
      refine ⟨b, mem_Ioi.2 (not_le.1 fun k => ?_), rfl⟩
      rcases lt_or_ge b s with q | q
      · exact q.not_ge (s2 b ⟨q.le.trans s1.1, hy.le.trans s1.2⟩)
      · have := (r b q k).1
        have : (s : ℕ) ≤ b := q
        have : (π b : ℕ) < π s := hy
        omega
  rw [Fin.card_Iio, Fin.card_Ioi] at c
  have r1 := r a s1.1 t1.1
  have : (s : ℕ) ≤ a := s1.1
  have : (a : ℕ) ≤ t := t1.1
  have := t.2
  have ev : ((π a).rev : ℕ) = m - (π a + 1) := Fin.val_rev _
  have r2 := r (π a).rev (by show (s : ℕ) ≤ _; omega) (by show _ ≤ (t : ℕ); omega)
  exact ⟨Fin.ext (by rw [Fin.val_rev]; omega), r2.2.trans r1.2.symm⟩
end LocalHarmonicAnalysis.GelfandKazhdan
end
section
open Set Filter Topology MeasureTheory
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.GelfandKazhdan
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {κ : G → ℂ} {J J' N P : Subgroup G} {τ : G → G}
def SmoothFunctionSpace₂ (G : Type) [Group G] [TopologicalSpace G] : Submodule ℂ (G → ℂ) where
  carrier := {f | (∀ᶠ k in 𝓝 (1 : G), ∀ g, f (g * k) = f g) ∧ (∀ᶠ k in 𝓝 (1 : G), ∀ g, f (k * g) = f g) ∧
    ∃ C, IsCompact C ∧ ∀ g ∉ C, f g = 0}
  zero_mem' := ⟨by simp, by simp, ∅, isCompact_empty, by simp⟩
  add_mem' := fun ⟨a, b, C, c, d⟩ ⟨a', b', C', c', d'⟩ =>
    ⟨by filter_upwards [a, a'] with k x y g; simp [x, y], by filter_upwards [b, b'] with k x y g; simp [x, y],
      C ∪ C', c.union c', fun g h => by simp [d g fun x => h (.inl x), d' g fun x => h (.inr x)]⟩
  smul_mem' := fun c _ ⟨a, b, C, e, d⟩ => ⟨by filter_upwards [a] with k x g; simp [x],
    by filter_upwards [b] with k x g; simp [x], C, e, fun g h => by simp [d g h]⟩
theorem SmoothFunctionSpace₂.sm {f} (h : f ∈ SmoothFunctionSpace₂ G) : FSmooth f := smooth_of_eventually_rightTranslate_eq (h.1.mono fun _ e => funext e)
theorem SmoothFunctionSpace₂.cs {f} (h : f ∈ SmoothFunctionSpace₂ G) : HasCompactSupport f :=
  let ⟨_, a, b⟩ := h.2.2; HasCompactSupport.intro a b
theorem SmoothFunctionSpace₂.rinv : IsRightInvariantSpace (SmoothFunctionSpace₂ G) := fun x f h => ⟨Filter.Eventually.mono (((SmoothFunctionSpace₂.sm h).rt x).mem_nhds (rightTranslate_one₃ _))
    fun _ e g => congrFun e g, h.2.1.mono fun _ e g => by simp [mul_assoc, e],
  let ⟨C, a, b⟩ := h.2.2; ⟨_, (Homeomorph.mulRight x).isCompact_preimage.2 a, fun g hg => b _ hg⟩⟩
abbrev RR (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] :
  Representation ℂ G (SmoothFunctionSpace₂ G) := SmoothFunctionSpace₂.rinv.rep
theorem smooth_RR : Smooth (RR G) := fun f => by
  convert SmoothFunctionSpace₂.sm f.2 using 1
  simp only [FSmooth, Subtype.ext_iff, IsRightInvariantSpace.rep_val]
structure IsContinuousAntiInvolution (τ : G → G) : Prop where
  cont : Continuous τ
  mul : ∀ a b, τ (a * b) = τ b * τ a
  inv : ∀ a, τ (τ a) = a
theorem IsContinuousAntiInvolution.one (h : IsContinuousAntiInvolution τ) : τ 1 = 1 := by
  have := h.mul 1 1
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm
theorem isContinuousAntiInvolution_inv : IsContinuousAntiInvolution fun g : G => g⁻¹ := ⟨continuous_inv, mul_inv_rev, inv_inv⟩
theorem IsContinuousAntiInvolution.mem (h : IsContinuousAntiInvolution τ) {f} (hf : f ∈ SmoothFunctionSpace₂ G) : f ∘ τ ∈ SmoothFunctionSpace₂ G := by
  have t : Tendsto τ (𝓝 1) (𝓝 1) := by simpa [h.one] using h.cont.tendsto 1
  obtain ⟨a, b, C, c, d⟩ := hf
  refine ⟨(t.eventually b).mono fun k e g => by simp [h.mul, e], (t.eventually a).mono fun k e g => by
    simp [h.mul, e], _, c.image h.cont, fun g hg => d _ fun x => hg ⟨_, x, h.inv g⟩⟩
def IsContinuousAntiInvolution.T (h : IsContinuousAntiInvolution τ) : SmoothFunctionSpace₂ G →ₗ[ℂ] SmoothFunctionSpace₂ G where
  toFun f := ⟨f.1 ∘ τ, h.mem f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] theorem IsContinuousAntiInvolution.T_val (h : IsContinuousAntiInvolution τ) (f : SmoothFunctionSpace₂ G) (g) : (h.T f).1 g = f.1 (τ g) := rfl
@[simp] theorem IsContinuousAntiInvolution.TT (h : IsContinuousAntiInvolution τ) (f : SmoothFunctionSpace₂ G) : h.T (h.T f) = f := Subtype.ext (funext fun g => by simp [h.inv])
theorem IsContinuousAntiInvolution.lr (h : IsContinuousAntiInvolution τ) (a b : G) (f : SmoothFunctionSpace₂ G) : h.T (RR G a (h.T (RR G b f))) = RR G b (h.T (RR G a (h.T f))) :=
  Subtype.ext (funext fun g => by simp [h.inv, h.mul, mul_assoc])
def TwoSidedAverage (h : IsContinuousAntiInvolution τ) (A : AD (RR G) J κ) (f : SmoothFunctionSpace₂ G) : SmoothFunctionSpace₂ G := h.T (av A (h.T (av A f)))
variable (h : IsContinuousAntiInvolution τ) (A : AD (RR G) J κ) (A' : AD (RR G) J' κ)
theorem lr1 (b : G) (f : SmoothFunctionSpace₂ G) : h.T (av A (h.T (RR G b f))) = RR G b (h.T (av A (h.T f))) := by
  have := map_average_comm A (h.T ∘ₗ RR G b ∘ₗ h.T) (fun j _ y => by
    simpa using (h.lr b j y)) (h.T f)
  simp only [LinearMap.comp_apply, IsContinuousAntiInvolution.TT] at this
  rw [← this, IsContinuousAntiInvolution.TT]
theorem lr2 (f : SmoothFunctionSpace₂ G) : h.T (av A (h.T (av A' f))) = av A' (h.T (av A (h.T f))) :=
  map_average_comm A' (h.T ∘ₗ av A ∘ₗ h.T) (fun j _ y => lr1 h A j y) f
theorem T_EE_eq_neg_of_T_eq_neg {f : SmoothFunctionSpace₂ G} (e : h.T f = -f) : h.T (TwoSidedAverage h A f) = -TwoSidedAverage h A f := by
  rw [TwoSidedAverage, IsContinuousAntiInvolution.TT, lr2, e]; simp
theorem twoSidedAverage_twoSidedAverage_of_le (l : J' ≤ J) (f : SmoothFunctionSpace₂ G) : TwoSidedAverage h A (TwoSidedAverage h A' f) = TwoSidedAverage h A f := by
  rw [TwoSidedAverage, TwoSidedAverage, ← lr2 h A' A, IsContinuousAntiInvolution.TT, average_average_of_le A A' l, average_average_of_le A A' l, TwoSidedAverage]
theorem twoSidedAverage_mul_left {j} (hj : j ∈ J) (f : SmoothFunctionSpace₂ G) (g) : κ j * (TwoSidedAverage h A f).1 (τ j * g) = (TwoSidedAverage h A f).1 g := by
  simpa [TwoSidedAverage, h.mul, h.inv] using congrFun (congrArg Subtype.val (smul_action_average A hj (h.T (av A f)))) (τ g)
theorem twoSidedAverage_mul_right {j} (hj : j ∈ J) (f : SmoothFunctionSpace₂ G) (g) : κ j * (TwoSidedAverage h A f).1 (g * j) = (TwoSidedAverage h A f).1 g := by
  rw [TwoSidedAverage, lr2]
  simpa using congrFun (congrArg Subtype.val (smul_action_average A hj (h.T (av A (h.T f))))) g
def van (Ω : Set G) : Submodule ℂ (SmoothFunctionSpace₂ G) where
  carrier := {f | ∀ g ∈ Ω, f.1 g = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun a b g hg => by simp [a g hg, b g hg]
  smul_mem' := fun c _ a g hg => by simp [a g hg]
theorem EE_mem_van {Ω : Set G} (st : ∀ j ∈ J, ∀ g ∈ Ω, τ j * g ∈ Ω ∧ g * j ∈ Ω) {f : SmoothFunctionSpace₂ G} (hf : f ∈ van Ω) :
    TwoSidedAverage h A f ∈ van Ω := by
  have a : av A f ∈ van Ω := average_mem_submodule A fun j hj g hg => hf _ (st j hj g hg).2
  exact average_mem_submodule A (W := (van Ω).comap h.T) fun j hj g hg => by
    simpa [h.mul, h.inv] using a _ (st j hj g hg).1
theorem functional_EE_eq_of_invariant (D : SmoothFunctionSpace₂ G →ₗ[ℂ] ℂ) (r : ∀ j ∈ J, ∀ f, D (κ j • RR G j f) = D f)
    (l : ∀ j ∈ J, ∀ f, D (h.T (κ j • RR G j f)) = D (h.T f)) (f) : D (TwoSidedAverage h A f) = D f := by
  have := map_average_eq_of_forall A (D ∘ₗ h.T) (y := h.T (av A f)) fun j hj => l j hj _
  simp only [LinearMap.comp_apply, IsContinuousAntiInvolution.TT] at this
  rw [TwoSidedAverage, this, map_average_eq_of_forall A D fun j hj => r j hj f]
theorem cpt_cell (hP : IsClosed (P : Set G)) {s : G} (hZ : IsLocallyClosed ((P : Set G) * {s} * (P : Set G)))
    {C : Set G} (hC : IsCompact C) (l : C ⊆ (P : Set G) * {s} * (P : Set G)) :
    ∃ B, IsCompact B ∧ B ⊆ P ∧ ∀ g ∈ C, ∃ a ∈ B, ∃ b ∈ B, g = a * s * b := by
  suffices H : ∃ B, IsCompact B ∧ B ⊆ P ∧ ∀ g ∈ C, g ∈ (P : Set G) * {s} * (P : Set G) →
      ∃ a ∈ B, ∃ b ∈ B, g = a * s * b from let ⟨B, a, b, c⟩ := H; ⟨B, a, b, fun g x => c g x (l x)⟩
  refine hC.induction_on (p := fun C => ∃ B, IsCompact B ∧ B ⊆ P ∧ ∀ g ∈ C,
    g ∈ (P : Set G) * {s} * (P : Set G) → ∃ a ∈ B, ∃ b ∈ B, g = a * s * b)
    ⟨∅, isCompact_empty, by simp, by simp⟩ (fun _ _ t ⟨B, a, b, c⟩ => ⟨B, a, b, fun g x => c g (t x)⟩)
    (fun _ _ ⟨B, a, b, c⟩ ⟨B', a', b', c'⟩ => ⟨B ∪ B', a.union a', union_subset b b', ?_⟩) fun g hg => ?_
  · rintro g (x | x) z
    · obtain ⟨p, q, r, t, e⟩ := c g x z; exact ⟨p, .inl q, r, .inl t, e⟩
    · obtain ⟨p, q, r, t, e⟩ := c' g x z; exact ⟨p, .inr q, r, .inr t, e⟩
  obtain ⟨U, hU, U1⟩ := exists_compact_mem_nhds (1 : G)
  have e := WhittakerFunctionals.doubleCoset_eq_of_mem₂ (l hg)
  have := WhittakerFunctionals.orbit_open hP hP g (e ▸ hZ) U1
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_Z.1 (l hg)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds this, (· * a) '' (U ∩ P) ∪ (fun x => b * x⁻¹) '' (U ∩ P),
    ((hU.inter_right hP).image (by fun_prop)).union ((hU.inter_right hP).image (by fun_prop)), ?_, fun x hx z => ?_⟩
  · rintro _ (⟨x, y, rfl⟩ | ⟨x, y, rfl⟩)
    exacts [P.mul_mem y.2 ha, P.mul_mem hb (P.inv_mem y.2)]
  · obtain ⟨p, p1, q, q1, p2, q2, rfl⟩ := hx (e ▸ z)
    exact ⟨_, .inl ⟨p, ⟨p2, p1⟩, rfl⟩, _, .inr ⟨q⁻¹, ⟨q2, P.inv_mem q1⟩, rfl⟩, by simp [mul_assoc]⟩
end LocalHarmonicAnalysis.GelfandKazhdan
end
end
section
open Set Filter Topology MeasureTheory
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.GelfandKazhdan
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {κ : G → ℂ} {J J' N P : Subgroup G} {τ : G → G}
structure GelfandKazhdanData (P N : Subgroup G) (τ : G → G) (κ : G → ℂ) (d : P → G) (S : Finset G) : Prop where
  ai : IsContinuousAntiInvolution τ
  k : Chr N κ
  le : N ≤ P
  cP : IsClosed (P : Set G)
  exh : ∀ C, IsCompact C → C ⊆ N → ∃ J : Subgroup G, J ≤ N ∧ IsCompact (J : Set G) ∧ C ⊆ (J : Set G)
  τN : ∀ a ∈ N, τ a ∈ N ∧ κ (τ a) = κ a
  dc : Continuous d
  dl : ∀ p : P, p * (d p)⁻¹ ∈ N
  dr : ∀ p : P, (d p)⁻¹ * p ∈ N
  cov : ∀ g, ∃ s ∈ S, g ∈ (P : Set G) * {s} * (P : Set G)
  uniq : ∀ s ∈ S, ∀ p q p' q', ∀ a ∈ N, ∀ b ∈ N, d p' * s * d q' = a * (d p * s * d q) * b →
    d p' * s * d q' = d p * s * d q
  rel : ∀ s ∈ S, ∀ p q, τ (d p * s * d q) = d p * s * d q ∨
    ∃ a ∈ N, ∃ b ∈ N, a * (d p * s * d q) = d p * s * d q * b ∧ κ a ≠ κ b
variable {d : P → G} {S : Finset G}
theorem GelfandKazhdanData.ad (H : GelfandKazhdanData P N τ κ d S) (l : J ≤ N) (c : IsCompact (J : Set G)) : AD (RR G) J κ :=
  ⟨smooth_RR, c, H.k.mono l⟩
def ForLargeCompactSubgroups (N : Subgroup G) (p : (J : Subgroup G) → J ≤ N → IsCompact (J : Set G) → Prop) : Prop :=
  ∃ C, IsCompact C ∧ C ⊆ N ∧ ∀ (J : Subgroup G) l c, C ⊆ (J : Set G) → p J l c
theorem GelfandKazhdanData.step (H : GelfandKazhdanData P N τ κ d S) {s} (hs : s ∈ S) {O : Set G} (c : WhittakerFunctionals.Cell P P O s) {f : SmoothFunctionSpace₂ G}
    (an : H.ai.T f = -f) (hf : f ∈ van (O ∪ (P : Set G) * {s} * (P : Set G))ᶜ) :
    ∃ J l c, TwoSidedAverage H.ai (H.ad (J := J) l c) f ∈ van Oᶜ := by
  set Z := (P : Set G) * {s} * (P : Set G) with eZ
  have sZ : ∀ p ∈ P, ∀ q ∈ P, ∀ g ∈ Z, p * g * q ∈ Z := fun p hp q hq g hg => by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_Z.1 hg
    exact mem_Z.2 ⟨_, P.mul_mem hp ha, _, P.mul_mem hb hq, by group⟩
  have nO : ∀ g ∈ Z, g ∉ O := fun g hg => by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_Z.1 hg; exact c.hd a ha b hb
  have hZ : IsLocallyClosed Z := by
    rw [show Z = (O ∪ Z) ∩ Oᶜ from Set.ext fun g => ⟨fun h => ⟨.inr h, nO g h⟩, fun h => h.1.resolve_left h.2⟩]
    exact c.op'.isLocallyClosed.inter c.op.isClosed_compl.isLocallyClosed
  obtain ⟨C, C1, C2⟩ := f.2.2.2
  have cl : IsClosed {g | f.1 g ≠ 0} := (((SmoothFunctionSpace₂.sm f.2).isLocallyConstant.isClopen_fiber 0).compl).isClosed
  obtain ⟨B, B1, B2, B3⟩ := cpt_cell H.cP hZ ((C1.inter_right cl).inter_right c.op.isClosed_compl)
    fun g hg => (not_not.1 fun x => hg.1.2 (hf g x)).resolve_left hg.2
  have B' : IsCompact ((↑) ⁻¹' B : Set P) := H.cP.isClosedEmbedding_subtypeVal.isCompact_preimage B1
  have dc := H.dc
  have tc := H.ai.cont
  let C0 : Set G := (fun p : P => τ (p * (d p)⁻¹)) '' ((↑) ⁻¹' B) ∪ (fun p : P => (d p)⁻¹ * p) '' ((↑) ⁻¹' B)
  have c0 : IsCompact C0 := (B'.image (by fun_prop)).union (B'.image (by fun_prop))
  have c1 : C0 ⊆ N := by
    rintro _ (⟨p, -, rfl⟩ | ⟨p, -, rfl⟩)
    exacts [(H.τN _ (H.dl p)).1, H.dr p]
  let R : Set G := (fun x : P × P => d x.1 * s * d x.2) '' (((↑) ⁻¹' B) ×ˢ ((↑) ⁻¹' B))
  have cR : IsCompact R := (B'.prod B').image (by fun_prop)
  have sup : ∀ (J : Subgroup G) l c, C0 ⊆ J → ∀ g ∈ Z, (TwoSidedAverage H.ai (H.ad (J := J) l c) f).1 g ≠ 0 →
      ∃ a ∈ J, ∃ b ∈ J, ∃ r ∈ R, g = τ a * r * b := fun J l c' hJ g hg h0 => by
    by_contra k
    refine h0 (EE_mem_van H.ai _ (Ω := {g ∈ Z | ¬ ∃ a ∈ J, ∃ b ∈ J, ∃ r ∈ R, g = τ a * r * b}) ?_ ?_ g ⟨hg, k⟩)
    · rintro j hj x ⟨x1, x2⟩
      refine ⟨⟨by simpa using sZ _ (H.le (H.τN _ (l hj)).1) _ P.one_mem x x1, fun ⟨a, ha, b, hb, r, hr, e⟩ =>
        x2 ⟨a * j⁻¹, J.mul_mem ha (J.inv_mem hj), b, hb, r, hr, ?_⟩⟩,
        by simpa using sZ _ P.one_mem _ (H.le (l hj)) x x1, fun ⟨a, ha, b, hb, r, hr, e⟩ =>
        x2 ⟨a, ha, b * j⁻¹, J.mul_mem hb (J.inv_mem hj), r, hr, by rw [← mul_assoc, ← e]; simp⟩⟩
      rw [H.ai.mul, mul_assoc, mul_assoc, ← mul_assoc (τ a), ← e, ← mul_assoc, ← H.ai.mul]; simp [H.ai.one]
    · rintro x ⟨x1, x2⟩
      by_contra x0
      obtain ⟨p, hp, q, hq, e⟩ := B3 x ⟨⟨not_not.1 fun y => x0 (C2 x y), x0⟩, nO x x1⟩
      exact x2 ⟨_, hJ (.inl ⟨⟨p, B2 hp⟩, hp, rfl⟩), _, hJ (.inr ⟨⟨q, B2 hq⟩, hq, rfl⟩), _,
        ⟨(⟨p, B2 hp⟩, ⟨q, B2 hq⟩), ⟨hp, hq⟩, rfl⟩, by rw [H.ai.inv, e]; simp [mul_assoc]⟩
  have main : ForLargeCompactSubgroups N fun J l c => ∀ r ∈ R, r ∈ R → ∀ a ∈ N, ∀ b ∈ N, (TwoSidedAverage H.ai (H.ad (J := J) l c) f).1 (a * r * b) = 0 := by
    refine cR.induction_on (p := fun A => ForLargeCompactSubgroups N fun J l c => ∀ r ∈ A, r ∈ R → ∀ a ∈ N, ∀ b ∈ N,
      (TwoSidedAverage H.ai (H.ad (J := J) l c) f).1 (a * r * b) = 0) ⟨∅, isCompact_empty, by simp, by simp⟩
      (fun _ _ t ⟨C, a, b, e⟩ => ⟨C, a, b, fun J l c x r hr => e J l c x r (t hr)⟩)
      (fun _ _ ⟨C, a, b, e⟩ ⟨C', a', b', e'⟩ => ⟨C ∪ C', a.union a', union_subset b b', fun J l c x r hr =>
        hr.elim (e J l c (subset_union_left.trans x) r) (e' J l c (subset_union_right.trans x) r)⟩) ?_
    rintro _ ⟨⟨p, q⟩, -, rfl⟩
    obtain ⟨J0, l0, c0', h0, z⟩ : ∃ (J0 : Subgroup G) (l : J0 ≤ N) (c : IsCompact (J0 : Set G)), C0 ⊆ (J0 : Set G) ∧
        (TwoSidedAverage H.ai (H.ad (J := J0) l c) f).1 (d p * s * d q) = 0 := by
      rcases H.rel s hs p q with e | ⟨a, ha, b, hb, e, k⟩
      · obtain ⟨J, l, c, h⟩ := H.exh _ c0 c1
        have := congrFun (congrArg Subtype.val (T_EE_eq_neg_of_T_eq_neg H.ai (H.ad l c) an)) (d p * s * d q)
        rw [IsContinuousAntiInvolution.T_val, e] at this
        exact ⟨J, l, c, h, CharZero.eq_neg_self_iff.1 this⟩
      · obtain ⟨J, l, c, h⟩ := H.exh _ ((c0.insert (τ a)).insert b)
          (insert_subset hb (insert_subset (H.τN a ha).1 c1))
        have e1 := twoSidedAverage_mul_left H.ai (H.ad l c) (h (.inr (.inl rfl))) f (d p * s * d q)
        have e2 := twoSidedAverage_mul_right H.ai (H.ad l c) (h (.inl rfl)) f (d p * s * d q)
        rw [H.ai.inv, e, (H.τN a ha).2] at e1
        refine ⟨J, l, c, fun x y => h (.inr (.inr y)), ?_⟩
        rw [← e2, (mul_eq_mul_right_iff.1 (e1.trans e2.symm)).resolve_left k, mul_zero]
    have lc := (SmoothFunctionSpace₂.sm (TwoSidedAverage H.ai (H.ad l0 c0') f).2).isLocallyConstant
    refine ⟨_, mem_nhdsWithin_of_mem_nhds ((lc.isOpen_fiber 0).mem_nhds z), J0, c0', l0, ?_⟩
    rintro J l c hJ _ hr ⟨⟨p1, q1⟩, -, rfl⟩ a ha b hb
    rw [← twoSidedAverage_twoSidedAverage_of_le H.ai _ (H.ad l0 c0') hJ]
    refine EE_mem_van H.ai _ (Ω := {g | ∃ a ∈ N, ∃ b ∈ N, g = a * (d p1 * s * d q1) * b}) ?_ ?_ _ ⟨a, ha, b, hb, rfl⟩
    · rintro j hj _ ⟨a, ha, b, hb, rfl⟩
      exact ⟨⟨_, N.mul_mem (H.τN _ (l hj)).1 ha, b, hb, by group⟩, a, ha, _, N.mul_mem hb (l hj), by group⟩
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      by_contra k
      have dP : ∀ p, d p ∈ P := fun p => by simpa using P.mul_mem (P.inv_mem (H.le (H.dl p))) p.2
      obtain ⟨x, hx, y, hy, _, ⟨⟨p2, q2⟩, -, rfl⟩, e⟩ := sup J0 l0 c0' h0 _
        (sZ _ (H.le ha) _ (H.le hb) _ (mem_Z.2 ⟨_, dP p1, _, dP q1, rfl⟩)) k
      have := H.uniq s hs p1 q1 p2 q2 _ (N.mul_mem (N.inv_mem (H.τN _ (l0 hx)).1) ha) _
        (N.mul_mem hb (N.inv_mem (l0 hy))) (by
          rw [show d p2 * s * d q2 = (τ x)⁻¹ * (τ x * (d p2 * s * d q2) * y) * y⁻¹ by group, ← e]; group)
      have e1 := twoSidedAverage_mul_left H.ai (H.ad l0 c0') hx f (d p1 * s * d q1)
      have e2 := twoSidedAverage_mul_right H.ai (H.ad l0 c0') hy f (τ x * (d p1 * s * d q1))
      rw [show (TwoSidedAverage _ _ f).1 _ = 0 from hr, mul_eq_zero, or_iff_right (H.k.ne (l0 hx))] at e1
      rw [e1, mul_eq_zero, or_iff_right (H.k.ne (l0 hy))] at e2
      exact k (by rw [e]; simp only [this, e2])
  obtain ⟨C', a, b, e⟩ := main
  obtain ⟨J, l, c', h⟩ := H.exh _ (c0.union a) (union_subset c1 b)
  refine ⟨J, l, c', fun g hg => ?_⟩
  by_cases z : g ∈ Z
  · by_contra k
    obtain ⟨x, hx, y, hy, r, hr, rfl⟩ := sup J l c' (subset_union_left.trans h) g z k
    exact k (e J l c' (subset_union_right.trans h) r hr hr _ (H.τN _ (l hx)).1 _ (l hy))
  · have st : ∀ p ∈ P, ∀ q ∈ P, ∀ x ∈ (O ∪ Z)ᶜ, p * x * q ∈ (O ∪ Z)ᶜ := fun p hp q hq x hx k => hx (by
      rw [show x = p⁻¹ * (p * x * q) * q⁻¹ by group]
      exact k.imp (c.st _ (P.inv_mem hp) _ (P.inv_mem hq) _) (sZ _ (P.inv_mem hp) _ (P.inv_mem hq) _))
    exact EE_mem_van H.ai _ (fun j hj x hx => ⟨by simpa using st _ (H.le (H.τN _ (l hj)).1) _ P.one_mem x hx,
      by simpa using st _ P.one_mem _ (H.le (l hj)) x hx⟩) hf g fun k => k.elim hg z
theorem GelfandKazhdanData.inv (H : GelfandKazhdanData P N τ κ d S) (D : SmoothFunctionSpace₂ G →ₗ[ℂ] ℂ) (r : ∀ j ∈ N, ∀ f, D (κ j • RR G j f) = D f)
    (l : ∀ j ∈ N, ∀ f, D (H.ai.T (κ j • RR G j f)) = D (H.ai.T f)) (f) : D (H.ai.T f) = D f := by
  obtain ⟨M, w, a, b, c, e⟩ := WhittakerFunctionals.order_cells H.cP H.cP S ∅ isOpen_empty (by simp) fun g _ => H.cov g
  have cells : WhittakerFunctionals.Cells P P w := ⟨b, fun g => c g (by simp), fun j => by simpa only [empty_union, WhittakerFunctionals.OO] using e j⟩
  have : ∀ j ≤ M, ∀ f ∈ van (WhittakerFunctionals.OO P P w j)ᶜ, H.ai.T f = -f → D f = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ f hf _
      rw [show f = 0 from Subtype.ext (funext fun g => hf g (by simp [WhittakerFunctionals.OO])), map_zero]
    | succ j ih =>
      intro hj f hf an
      obtain ⟨J, l', c', h⟩ := H.step (a ⟨j, hj⟩).1 (cells.cell ⟨j, hj⟩) an (WhittakerFunctionals.OO_succ_eq_union_doubleCoset (P := P) (V := P) (w := w) ⟨j, hj⟩ ▸ hf)
      rw [← functional_EE_eq_of_invariant H.ai (H.ad l' c') D (fun j x => r j (l' x)) (fun j x => l j (l' x))]
      exact ih (by omega) _ h (T_EE_eq_neg_of_T_eq_neg _ _ an)
  rw [← sub_eq_zero, ← map_sub]
  exact this M le_rfl _ (by rw [cells.top]; exact fun _ h => (h trivial).elim) (by simp)
end LocalHarmonicAnalysis.GelfandKazhdan
end
end
section
open Set Filter Topology MeasureTheory
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.GelfandKazhdan
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V} {κ : G → ℂ} {K N P : Subgroup G} {τ : G → G}
def Small (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ s ∈ 𝓝 (1 : G), ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ (J : Set G) ⊆ s
theorem schur (ha : Admis π) (hi : Irred π) (A : V →ₗ[ℂ] V) (h : ∀ g x, A (π g x) = π g (A x)) :
    ∃ c : ℂ, ∀ x, A x = c • x := by
  have := hi.1
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  let J : Subgroup G :=
    { carrier := {g | π g x = x}
      one_mem' := by simp
      mul_mem' := fun {a b} (p : _ = _) (q : _ = _) => show _ = _ by rw [map_mul, Module.End.mul_apply, q, p]
      inv_mem' := fun {a} (p : _ = _) => show _ = _ by
        conv_lhs => rw [← p, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  obtain ⟨W, fW, hW⟩ := ha.2 J (ha.1 x)
  let X : Submodule ℂ V := ⨅ j : J, LinearMap.eqLocus (π j) LinearMap.id
  have hX : ∀ y, y ∈ X ↔ ∀ j ∈ J, π j y = y := fun y => by simp [X, Submodule.mem_iInf]
  have : FiniteDimensional ℂ X := Submodule.finiteDimensional_of_le fun y hy => hW y ((hX y).1 hy)
  have : Nontrivial X := ⟨⟨x, (hX x).2 fun _ e => e⟩, 0, fun e => hx (congrArg Subtype.val e)⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (A.restrict (p := X) (q := X) fun y hy =>
    (hX _).2 fun j hj => by rw [← h, (hX y).1 hy j hj])
  obtain ⟨z, hz⟩ := hc.exists_hasEigenvector
  have := (hi.2 (Module.End.eigenspace A c) fun g y hy => by
    rw [Module.End.mem_eigenspace_iff] at hy ⊢; rw [h, hy, map_smul]).resolve_left fun e =>
      hz.2 (Subtype.ext ((Submodule.eq_bot_iff _).1 e z.1 (Module.End.mem_eigenspace_iff.2
        (congrArg Subtype.val hz.apply_eq_smul))))
  exact ⟨c, fun y => Module.End.mem_eigenspace_iff.1 (this ▸ Submodule.mem_top)⟩
theorem irr_zero (hi : Irred π) {l : V →ₗ[ℂ] ℂ} (h0 : l ≠ 0) {x} (h : ∀ g, l (π g x) = 0) : x = 0 := by
  have := (hi.2 (⨅ g, LinearMap.ker (l ∘ₗ π g)) fun g y hy => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at hy ⊢
    exact fun g' => by simpa using hy (g' * g)).resolve_right fun e => h0 (LinearMap.ext fun y => by
      have h : y ∈ ⨅ g, LinearMap.ker (l ∘ₗ π g) := by rw [e]; trivial
      simpa using LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 h 1))
  exact (Submodule.eq_bot_iff _).1 this x ((Submodule.mem_iInf _).2 h)
structure UnitaryFormData (π : Representation ℂ G V) (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop where
  sm : Small G
  ad : Admis π
  pos : ∀ x, x ≠ 0 → 0 < (ip x x).re
  symm : ∀ x y, ip y x = starRingEnd ℂ (ip x y)
  inv : ∀ g x y, ip (π g x) (π g y) = ip x y
variable {ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (U : UnitaryFormData π ip)
include U
theorem UnitaryFormData.ext {x y : V} (h : ∀ z, ip x z = ip y z) : x = y := by
  by_contra c
  have := U.pos _ (sub_ne_zero.2 c)
  simp [h] at this
theorem UnitaryFormData.adj (g x y) : ip (π g x) y = ip x (π g⁻¹ y) := by
  rw [← U.inv g x, ← Module.End.mul_apply, ← map_mul]; simp
theorem UnitaryFormData.rz (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (l : V →ₗ[ℂ] ℂ) :
    ∃ u, (∀ x, ∃ y, (∀ k ∈ K, π k y = y) ∧ ip u x = ip u y) ∧ ∀ x, (∀ k ∈ K, π k x = x) → ip u x = l x := by
  let A : AD π K fun _ => 1 := ⟨U.ad.1, hc, chr_one _⟩
  obtain ⟨W, fW, hW⟩ := U.ad.2 K ho
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.1 fW
  obtain ⟨u, hu⟩ := G1.exists_inner_eq_on_finite_set ip U.pos S S.finite_toSet l
  have hu : ∀ y ∈ W, ip u y = l y := fun y hy => LinearMap.eqOn_span (f := ip u) hu (hS ▸ hy)
  have e : ∀ a x, (∀ k ∈ K, π k a = a) → ip a (av A x) = ip a x := fun a x h => map_average_eq_of_forall A (ip a) fun k hk => by
    conv_lhs => rw [one_smul, ← h k hk, U.inv]
  have f : ∀ x, ∀ k ∈ K, π k (av A x) = av A x := fun x k hk => by simpa using smul_action_average A hk x
  exact ⟨av A u, fun x => ⟨_, f x, (e _ _ (f u)).symm⟩, fun x hx => by
    rw [U.symm, e _ _ hx, ← U.symm, hu _ (hW x hx)]⟩
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem UnitaryFormData.exists_integratedAction (f : SmoothFunctionSpace₂ G) (x : V) : ∃ y, ∀ l : V →ₗ[ℂ] ℂ, l y = ∫ g, f.1 g * l (π g x) ∂μ := by
  obtain ⟨s, r, c, e⟩ := WhittakerFunctionals.quad' (μ := μ) (orb_lc U.ad.1 x) (SmoothFunctionSpace₂.sm f.2).isLocallyConstant (SmoothFunctionSpace₂.cs f.2)
  exact ⟨∑ m ∈ s, c m • π (r m) x, fun l => by simp [e l, map_sum]⟩
def UnitaryFormData.pf (f : SmoothFunctionSpace₂ G) (x : V) : V := (U.exists_integratedAction μ f x).choose
theorem UnitaryFormData.dual_integratedAction (f : SmoothFunctionSpace₂ G) (x : V) (l : V →ₗ[ℂ] ℂ) : l (U.pf μ f x) = ∫ g, f.1 g * l (π g x) ∂μ :=
  (U.exists_integratedAction μ f x).choose_spec l
theorem UnitaryFormData.action_integratedAction_of_invariant {f : SmoothFunctionSpace₂ G} {k} (h : ∀ g, f.1 (k * g) = f.1 g) (x) : π k (U.pf μ f x) = U.pf μ f x :=
  dual_ext fun l => by
    rw [show l (π k _) = _ from U.dual_integratedAction μ f x (l ∘ₗ π k), U.dual_integratedAction,
      ← integral_mul_left_eq_self (fun g => f.1 g * l (π g x)) k]
    simp [h]
omit U in
def st (f : SmoothFunctionSpace₂ G) : SmoothFunctionSpace₂ G := isContinuousAntiInvolution_inv.T ⟨fun g => starRingEnd ℂ (f.1 g), f.2.1.mono fun _ e g => by simp only [e],
  f.2.2.1.mono fun _ e g => by simp only [e], let ⟨C, a, b⟩ := f.2.2.2; ⟨C, a, fun g h => by simp [b g h]⟩⟩
omit U in
@[simp] theorem st_val (f : SmoothFunctionSpace₂ G) (g) : (st f).1 g = starRingEnd ℂ (f.1 g⁻¹) := rfl
theorem UnitaryFormData.inner_integratedOperator_adjoint (f : SmoothFunctionSpace₂ G) (a b) : ip (U.pf μ (st f) a) b = ip a (U.pf μ f b) := by
  have := haar_inv_of_right μ
  rw [U.symm, U.dual_integratedAction, U.dual_integratedAction, ← integral_conj, ← integral_inv_eq_self]
  simp [← U.symm, U.adj]
theorem UnitaryFormData.w_ex (l : V →ₗ[ℂ] ℂ) (f : SmoothFunctionSpace₂ G) : ∃ K : Subgroup G, (∀ k ∈ K, ∀ g, f.1 (k * g) = f.1 g) ∧
    ∃ u, (∀ x, (∀ k ∈ K, π k x = x) → ip u x = l x) ∧ ∀ x, ip (U.pf μ (st f) u) x = l (U.pf μ f x) := by
  obtain ⟨K, a, b, c⟩ := U.sm _ f.2.2.1
  obtain ⟨u, -, e⟩ := U.rz a b l
  exact ⟨K, c, u, e, fun x => by rw [U.inner_integratedOperator_adjoint, e _ fun k hk => U.action_integratedAction_of_invariant μ (c hk) x]⟩
def UnitaryFormData.w (l : V →ₗ[ℂ] ℂ) (f : SmoothFunctionSpace₂ G) : V := Classical.epsilon fun w => ∀ x, ip w x = l (U.pf μ f x)
theorem UnitaryFormData.inner_representer_eq_heckeAction (l : V →ₗ[ℂ] ℂ) (f : SmoothFunctionSpace₂ G) (x) : ip (U.w μ l f) x = l (U.pf μ f x) :=
  let ⟨_, _, _, _, e⟩ := U.w_ex μ l f
  Classical.epsilon_spec (p := fun w => ∀ x, ip w x = l (U.pf μ f x)) ⟨_, e⟩ x
theorem UnitaryFormData.w_app (l : V →ₗ[ℂ] ℂ) (f : SmoothFunctionSpace₂ G) (x) : ip (U.w μ l f) x = ∫ g, f.1 g * l (π g x) ∂μ := by
  rw [U.inner_representer_eq_heckeAction, U.dual_integratedAction]
theorem UnitaryFormData.representingVector_rightTranslate (l : V →ₗ[ℂ] ℂ) (f : SmoothFunctionSpace₂ G) (h) : U.w μ l (RR G h f) = π h (U.w μ l f) := U.ext fun x => by
  rw [U.adj, U.w_app, U.w_app, ← integral_mul_right_eq_self (fun g => f.1 g * l (π g (π h⁻¹ x))) h]
  simp [← Module.End.mul_apply, ← map_mul]
theorem UnitaryFormData.w_symm (l l' : V →ₗ[ℂ] ℂ) (f : SmoothFunctionSpace₂ G) : starRingEnd ℂ (l (U.w μ l' f)) = l' (U.w μ l (st f)) := by
  obtain ⟨K, a, u, b, c⟩ := U.w_ex μ l' f
  rw [U.ext fun x => (U.inner_representer_eq_heckeAction μ l' f x).trans (c x).symm, ← U.inner_representer_eq_heckeAction, ← U.symm, b]
  intro k hk
  rw [← U.representingVector_rightTranslate]; congr 1
  exact Subtype.ext (funext fun g => by simp [a _ (K.inv_mem hk)])
def UnitaryFormData.representingVectorMap (l : V →ₗ[ℂ] ℂ) : SmoothFunctionSpace₂ G →ₗ⋆[ℂ] V where
  toFun := U.w μ l
  map_add' f f' := U.ext fun x => by
    have i : ∀ f : SmoothFunctionSpace₂ G, Integrable (fun g => f.1 g * l (π g x)) μ := fun f => WhittakerFunctionals.int_cs μ
      (SmoothFunctionSpace₂.sm f.2).isLocallyConstant.continuous (SmoothFunctionSpace₂.cs f.2) ((orb_lc U.ad.1 x).comp l).continuous
    simp [U.w_app, add_mul, integral_add (i f) (i f')]
  map_smul' c f := U.ext fun x => by simp [U.w_app, mul_assoc, integral_const_mul]
def IsEquivariantFunctional (π : Representation ℂ G V) (N : Subgroup G) (κ : G → ℂ) (l : V →ₗ[ℂ] ℂ) : Prop :=
  ∀ u ∈ N, ∀ x, l (π u x) = κ u * l x
variable {d : P → G} {S : Finset G} (H : GelfandKazhdanData P N τ κ d S) (h1 : ∀ u ∈ N, κ u * starRingEnd ℂ (κ u) = 1)
include H h1
theorem UnitaryFormData.key (hi : Irred π) {l l' : V →ₗ[ℂ] ℂ} (hl : IsEquivariantFunctional π N κ l) (hl' : IsEquivariantFunctional π N κ l') (h0 : l ≠ 0) {f : SmoothFunctionSpace₂ G}
    (hf : U.w μ l f = 0) : U.w μ l' (st (H.ai.T f)) = 0 := irr_zero hi h0 fun h => by
  let D : SmoothFunctionSpace₂ G →ₗ[ℂ] ℂ := 
    { toFun := fun f => starRingEnd ℂ (l' (U.representingVectorMap μ l f))
      map_add' := by simp
      map_smul' := by simp }
  have eD : ∀ f, D f = starRingEnd ℂ (l' (U.w μ l f)) := fun _ => rfl
  have := H.inv D (fun j hj f => by
      rw [map_smul, eD, eD, U.representingVector_rightTranslate, hl' j hj, map_mul, smul_eq_mul, ← mul_assoc, h1 j hj, one_mul])
    (fun j hj f => by
      rw [eD, eD]; congr 2
      refine U.ext fun x => ?_
      have ⟨a, b⟩ := H.τN j hj
      rw [U.w_app, U.w_app, ← integral_mul_left_eq_self (fun g => (H.ai.T f).1 g * l (π g x)) (τ j)]
      simp [H.ai.mul, H.ai.inv, hl _ a, b, mul_assoc, mul_left_comm]) (RR G (τ h⁻¹) f)
  rw [eD, eD, U.representingVector_rightTranslate, hf, U.w_symm] at this
  rw [← U.representingVector_rightTranslate]
  convert this using 3
  · exact Subtype.ext (funext fun g => by simp [H.ai.mul])
  · simp
theorem UnitaryFormData.uniq (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (hi : Irred π) {l l' : V →ₗ[ℂ] ℂ} (hl : IsEquivariantFunctional π N κ l) (hl' : IsEquivariantFunctional π N κ l') (h0 : l ≠ 0) :
    ∃ c : ℂ, l' = c • l := by
  classical
  have k : ∀ f, U.w μ l f = 0 → U.w μ l' f = 0 := fun f hf => by
    convert U.key μ H h1 hi hl hl' h0 (U.key μ H h1 hi hl hl h0 hf) using 2
    refine Subtype.ext (funext fun g => ?_)
    have : (τ g⁻¹)⁻¹ = τ g := inv_eq_of_mul_eq_one_right (by rw [← H.ai.mul]; simp [H.ai.one])
    simp [this, H.ai.inv]
  have ind : ∀ x, ∃ f : SmoothFunctionSpace₂ G, ∃ c : ℂ, c ≠ 0 ∧ U.pf μ f x = c • x := fun x => by
    obtain ⟨K, a, b, c⟩ := U.sm _ ((U.ad.1 x).mem_nhds (by simp))
    refine ⟨⟨(K : Set G).indicator 1, mem_of_superset (a.mem_nhds K.one_mem) fun k hk g => ?_,
      mem_of_superset (a.mem_nhds K.one_mem) fun k hk g => ?_, K, b, fun g hg => indicator_of_notMem hg _⟩,
      (μ.real K : ℝ), ?_, dual_ext fun m => ?_⟩
    · simp [indicator, K.mul_mem_cancel_right hk]
    · simp [indicator, K.mul_mem_cancel_left hk]
    · exact_mod_cast (ENNReal.toReal_ne_zero.2 ⟨a.measure_ne_zero μ ⟨1, K.one_mem⟩, b.measure_lt_top.ne⟩)
    · rw [U.dual_integratedAction, show (fun g => _) = (K : Set G).indicator fun _ => m x from funext fun g => by
        by_cases h : g ∈ K
        · simp [h, show π g x = x from c h]
        · simp [h], integral_indicator_const _ a.measurableSet]
      simp
  have sj : (U.representingVectorMap μ l).range = ⊤ := (hi.2 _ (by rintro g _ ⟨f, rfl⟩; exact ⟨_, U.representingVector_rightTranslate μ l f g⟩)).resolve_left
    fun e => h0 (LinearMap.ext fun x => by
      obtain ⟨f, c, a, b⟩ := ind x
      have := U.inner_representer_eq_heckeAction μ l f x
      rw [show U.w μ l f = 0 from (Submodule.eq_bot_iff _).1 e _ ⟨f, rfl⟩, b] at this
      simpa [a] using this.symm)
  choose σ hσ using LinearMap.range_eq_top.1 sj
  have e : ∀ f f', U.representingVectorMap μ l f = U.representingVectorMap μ l f' → U.representingVectorMap μ l' f = U.representingVectorMap μ l' f' := fun f f' h => by
    rw [← sub_eq_zero, ← map_sub] at h ⊢; exact k _ h
  let A : V →ₗ[ℂ] V :=
    { toFun := fun x => U.representingVectorMap μ l' (σ x)
      map_add' := fun x y => by rw [← map_add]; exact e _ _ (by simp [hσ])
      map_smul' := fun c x => (e _ (starRingEnd ℂ c • σ x) (by simp [hσ])).trans (by simp) }
  obtain ⟨c, hc⟩ := schur U.ad hi A fun g x => (e _ (RR G g (σ x)) (by
    rw [hσ]; exact ((U.representingVector_rightTranslate μ l _ g).trans (congrArg _ (hσ x))).symm)).trans (U.representingVector_rightTranslate μ l' _ g)
  refine ⟨starRingEnd ℂ c, LinearMap.ext fun x => ?_⟩
  obtain ⟨f, a, a0, b⟩ := ind x
  have e1 := U.inner_representer_eq_heckeAction μ l' f x
  have e2 := U.inner_representer_eq_heckeAction μ l f x
  rw [show U.w μ l' f = c • U.w μ l f from (e _ _ (hσ _)).symm.trans (hc _)] at e1
  simp only [map_smulₛₗ, LinearMap.smul_apply, e2, b, smul_eq_mul, RingHom.id_apply] at e1
  exact mul_left_cancel₀ a0 (by simp [← e1, mul_left_comm])
end LocalHarmonicAnalysis.GelfandKazhdan
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.GelfandKazhdan
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
def lB (n : ℕ) : Fin n → ℤ := fun i => (n : ℤ) - i
theorem weight_borelCocharacter : wtL (lB n) = wtB n := funext fun a => by cases a <;> simp [wtL, wtB, lB]
theorem borelWeight_injective : Function.Injective (wtB n) := by
  rintro (a | a) (b | b) e <;> simp only [wtB, Sum.elim_inl, Sum.elim_inr] at e <;> have := a.2 <;> have := b.2
  · congr 1; ext; omega
  · omega
  · omega
  · congr 1; ext; omega
theorem char_lc (hc : Continuous χ) : IsLocallyConstant fun x => (χ x : ℂ) := by
  obtain ⟨η, hη, h⟩ := char_triv' χ hc
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [Metric.closedBall_mem_nhds x hη] with y hy
  have : y = x + (y - x) := by ring
  rw [this, χ.map_add_eq_mul, h (y - x) (by simpa [dist_eq_norm] using hy), mul_one]
theorem char_sep (h1 : χ ≠ 1) {x y : Fv F v} (h : ∀ c, χ (x * c) = χ (y * c)) : x = y := by
  by_contra k
  refine h1 (DFunLike.ext _ _ fun t => ?_)
  have := h (t / (x - y))
  rw [← mul_inv_eq_one, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul,
    mul_div_cancel₀ _ (sub_ne_zero.2 k)] at this
  exact this
theorem mon_uniq {r r' x y : Sp n (Fv F v)} {π : Equiv.Perm (SymplecticIndex₂ n)} (h : ∀ a, Sg r a (π a)) (h' : ∀ a, Sg r' a (π a))
    {lam} (hx : x ∈ localUnipotentRadicalSp v lam) (hy : y ∈ localUnipotentRadicalSp v lam) (e : r' = x * r * y) : r' = r := by
  have e : x⁻¹ * r' = r * y := by rw [e]; group
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  by_cases k : b = π a
  · have := congrFun (congrFun (congrArg Subtype.val e) a) (π a)
    rw [(h a).row, mem_uSp.1 hy _ _ le_rfl, mul_val, mul_apply, Finset.sum_eq_single a
      (fun c _ z => by rw [h' c _ (π.injective.ne z.symm), mul_zero]) (by simp),
      mem_uSp.1 (inv_mem hx) _ _ le_rfl] at this
    simpa [k] using this
  · rw [h a b k, h' a b k]
section lev
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {φ : G →* Sp n (Fv F v)} {ν : Fin n → ℤ} {τ : G → G} {κ : G → ℂ}
theorem exists_gelfandKazhdanData_comap (hφ : IsClosedEmbedding φ) (hr : ∀ g, g ∈ leviSp v ν ↔ ∃ a, φ a = g) (ai : IsContinuousAntiInvolution τ)
    (k : Chr ((localUnipotentRadicalSp v (lB n)).comap φ) κ)
    (τN : ∀ a ∈ (localUnipotentRadicalSp v (lB n)).comap φ, τ a ∈ (localUnipotentRadicalSp v (lB n)).comap φ ∧ κ (τ a) = κ a)
    (rel : ∀ r, ∀ π : Equiv.Perm (SymplecticIndex₂ n), (∀ a, Sg (φ r) a (π a)) → τ r = r ∨ ∃ a ∈ (localUnipotentRadicalSp v (lB n)).comap φ,
      ∃ b ∈ (localUnipotentRadicalSp v (lB n)).comap φ, a * r = r * b ∧ κ a ≠ κ b) :
    ∃ d S, GelfandKazhdanData ((parabolicSp v (lB n)).comap φ) ((localUnipotentRadicalSp v (lB n)).comap φ) τ κ d S := by
  choose d hd using fun p : (parabolicSp v (lB n)).comap φ => (hr _).1 (pj_mem_leviSp_of_mem_leviSp p.2 ((hr _).2 ⟨p.1, rfl⟩))
  have fin : (φ ⁻¹' {w | IsSignedPermutation v w}).Finite := finite_signedPermutations.preimage hφ.injective.injOn
  have sd : ∀ p a, Sg (φ (d p)) a a := fun p a b e => by
    rw [hd]; exact mem_leviSp.1 (leviProjection_mem_leviSp p.2) a b (by rw [weight_borelCocharacter]; exact borelWeight_injective.ne e.symm)
  have sg : ∀ s ∈ fin.toFinset, ∃ π : Equiv.Perm (SymplecticIndex₂ n), ∀ p q a, Sg (φ (d p * s * d q)) a (π a) := fun s hs =>
    let ⟨π, h⟩ := fin.mem_toFinset.1 hs
    ⟨π, fun p q a => by rw [map_mul, map_mul]; exact ((sd p a).mul (h a).2).mul (sd q _)⟩
  refine ⟨d, fin.toFinset, ai, k, Subgroup.comap_mono (uSp_le _), (parabolicSp_closed _).preimage hφ.continuous,
    exh hφ _, τN, hφ.isInducing.continuous_iff.2 ?_, fun p => ?_, fun p => ?_, fun g => ?_,
    fun s hs p q p' q' a ha b hb e => ?_, fun s hs p q => ?_⟩
  · exact (continuousOn_leviProjection.comp_continuous (hφ.continuous.comp continuous_subtype_val) fun p => p.2).congr
      fun p => (hd p).symm
  · have := inv_mem (pj_inv_mul_mem_uSp (inv_mem p.2))
    rw [Subgroup.mem_comap, map_mul, map_inv, hd]
    simpa [leviProjection_inv p.2] using this
  · rw [Subgroup.mem_comap, map_mul, map_inv, hd]; exact pj_inv_mul_mem_uSp p.2
  · obtain ⟨w, a, p, hp, q, hq, e⟩ := exists_bruhat_decomposition_leviSp ν (lB n) (lB n) ⟨φ g, (hr _).2 ⟨g, rfl⟩⟩
    obtain ⟨w', ew⟩ := (hr _).1 w.2
    obtain ⟨p', ep⟩ := (hr _).1 p.2
    obtain ⟨q', eq⟩ := (hr _).1 q.2
    exact ⟨w', fin.mem_toFinset.2 (show IsSignedPermutation v (φ w') from ew ▸ a), WhittakerFunctionals.mem_doubleCoset_iff_exists_mul.2 ⟨p', by rw [Subgroup.mem_comap, ep]; exact hp,
      q', by rw [Subgroup.mem_comap, eq]; exact hq, hφ.injective (by simpa [ew, ep, eq] using congrArg Subtype.val e)⟩⟩
  · obtain ⟨π, h⟩ := sg s hs
    exact hφ.injective (mon_uniq (h p q) (h p' q') ha hb (by rw [e, map_mul, map_mul]))
  · obtain ⟨π, h⟩ := sg s hs
    exact rel _ π (h p q)
end lev
theorem strictAnti_borelCocharacter : StrictAnti (lB n) := fun a b h => by simpa [lB] using h
theorem comap_siegelLevi_unipotentRadical : (localUnipotentRadicalSp v (lB n)).comap siegelLeviHom₂ = UpperUnipotentGroup n v := by
  ext u; exact (((isUnitriangular_iff_radical strictAnti_borelCocharacter).trans mem_unipotentRadicalGL.symm).trans G2.siegelLevi_mem_unipotentRadical_iff_radGL.symm).symm
theorem unitriangular_transvection {i j : Fin n} (h : i < j) (c : Fv F v) : UniT (tv h.ne c) := fun a b e => by
  rw [transvectionGL_val_apply, if_neg, add_zero]; rintro ⟨rfl, rfl⟩; exact h.not_ge e
theorem ite_add_zero_aux {A : Type} [AddMonoid A] (p : Prop) [Decidable p] (x y : A) :
    (if p then x + y else 0) = (if p then x else 0) + if p then y else 0 := by split_ifs <;> simp
theorem supA_tv_eq_ite_mul {i j : Fin n} (h : i ≠ j) (c : Fv F v) :
    supA (tv h c).val = (if (j : ℕ) = i + 1 then 1 else 0) * c := by
  have := superdiagonalSum_one (ι := Fin n) (A := Fv F v)
  rw [superdiagonalSum_fin] at this ⊢
  simp only [transvectionGL_val_apply, ite_add_zero_aux, Finset.sum_add_distrib, this, zero_add]
  rw [Finset.sum_eq_single i (fun a _ e => by simp [e.symm]) (by simp),
    Finset.sum_eq_single j (fun a _ e => by simp [e.symm]) (by simp)]
  simp
theorem small_GL {ι : Type} [Fintype ι] [DecidableEq ι] : Small (GL ι (Fv F v)) := fun _ h =>
  let ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL h; ⟨_, principalCongruenceSubgroupGL_open m, principalCongruenceSubgroupGL_compact m, hm⟩
theorem small_symplectic : Small (Sp n (Fv F v)) := fun _ h =>
  let ⟨m, hm⟩ := exists_Kvc h; ⟨_, Kvc_open m, Kvc_compact m, hm⟩
theorem chr_GL (hc : Continuous χ) : Chr (UpperUnipotentGroup n v) fun g => χ (supA g.val) :=
  ⟨(char_lc hc).comp_continuous (continuous_superdiagonalSum.comp Units.continuous_val), fun a ha b hb => by
    rw [superdiagonalSum_mul ha hb, AddChar.map_add_eq_mul, Circle.coe_mul], by simp⟩
theorem exists_gelfandKazhdanData_GL (hc : Continuous χ) (h1 : χ ≠ 1) : ∃ P d S, GelfandKazhdanData P (UpperUnipotentGroup n v) (fun g => starGL g⁻¹)
    (fun g => χ (supA g.val)) d S := by
  rw [← comap_siegelLevi_unipotentRadical]
  refine ⟨_, exists_gelfandKazhdanData_comap isClosedEmbedding_mSH mem_leviSp_one_iff_exists_mSH ⟨starGL_cont.comp continuous_inv, fun a b => by simp [starGL_mul],
    fun a => by simp [← starGL_inv]⟩ (by rw [comap_siegelLevi_unipotentRadical]; exact chr_GL hc) ?_ fun r π' hr => ?_⟩
  · rw [comap_siegelLevi_unipotentRadical]
    exact fun a ha => ⟨UniT.star (UniT.inv ha), by rw [superdiagonalSum_starGL (UniT.inv ha), superdiagonalSum_inv ha, neg_neg]⟩
  rw [comap_siegelLevi_unipotentRadical]
  have k : ∀ a, ∃ b, π' (.inl a) = .inl b := fun a => by
    rcases e : π' (.inl a) with b | b
    · exact ⟨b, rfl⟩
    · exact ((hr (.inl a)).ne (by rw [e]; rfl)).elim
  choose p hp using k
  have pi : Function.Injective p := fun a b e => Sum.inl_injective (π'.injective (by rw [hp, hp, e]))
  let π := Equiv.ofBijective p pi.bijective_of_finite
  have m : IsMonomialMatrix r π fun a => r.val a (π a) := ⟨fun a => by have := (hr (.inl a)).ne; rwa [hp] at this, fun a b => by
    split_ifs with e
    · rw [e]
    · exact hr (.inl a) (.inl b) (by rw [hp]; exact fun z => e (Sum.inl_injective z))⟩
  generalize (fun a => r.val a (π a)) = ε at m
  rw [or_iff_not_imp_right]
  intro H
  have := mirror (π := π) (e := ε) fun a b e l => by
    have ab : a < b := by show (a : ℕ) < b; omega
    have := char_sep h1 (x := ε a * (ε b)⁻¹) (y := if (π b : ℕ) = π a + 1 then 1 else 0) fun c => by
      have q : r * tv l.ne c * r⁻¹ = tv ab.ne (ε a * (ε b)⁻¹ * c) := Units.ext (Matrix.ext fun i j => by
        rw [m.conj, transvectionGL_val_apply, transvectionGL_val_apply]
        by_cases z : i = j
        · subst z; simp [m.1, show ¬ (a = i ∧ b = i) from fun x => ab.ne (x.1.trans x.2.symm)]
        · simp only [one_apply_ne z, one_apply_ne (π.injective.ne z), zero_add, EmbeddingLike.apply_eq_iff_eq]
          split_ifs with y
          · rw [y.1, y.2]; ring
          · simp)
      by_contra z
      refine H ⟨_, unitriangular_transvection ab (ε a * (ε b)⁻¹ * c), _, unitriangular_transvection l c, by rw [← q]; simp, ?_⟩
      simpa only [supA_tv_eq_ite_mul, if_pos e, one_mul, ne_eq, Circle.coe_inj] using z
    split_ifs at this with y
    · exact ⟨y, (mul_inv_eq_one₀ (m.1 b)).1 this⟩
    · simp [m.1] at this
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [starGL_val, inv_inv, m.2, m.2]
  by_cases e : b = π a
  · simp [e, this a]
  · rw [if_neg e, if_neg fun z => e ?_]
    rw [← (this a).1, π.apply_eq_iff_eq, Fin.rev_inj] at z
    exact z.symm
end LocalHarmonicAnalysis.GelfandKazhdan
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.GelfandKazhdan
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
def dd (v : Pl F) (n : ℕ) : SymplecticIndex₂ n → Fv F v := Sum.elim (fun _ => 1) fun i => (-1) ^ (n + 1 + i)
theorem diagonalSign_mul_self (a : SymplecticIndex₂ n) : dd v n a * dd v n a = 1 := by cases a <;> simp [dd, ← mul_pow]
def et (v : Pl F) (a : SymplecticIndex₂ n) : Fv F v := dd v n a * dd v n a.swap * sg _ a
theorem et_sq (a : SymplecticIndex₂ n) : et v a * et v a = 1 := by
  have := diagonalSign_mul_self (v := v) a; have := diagonalSign_mul_self (v := v) a.swap; have := symplecticSign_mul_self₂ (v := v) a
  unfold et; grind
theorem et_swap (a : SymplecticIndex₂ n) : et v a * et v a.swap = -1 := by cases a <;> simp [et, dd, sg, ← mul_pow]
def cη (g : Sp n (Fv F v)) : Sp n (Fv F v) := ⟨diagonal (et v) * g.val * diagonal (et v), by
  have e : diagonal (et v) * Matrix.J (Fin n) (Fv F v) * diagonal (et v) = -Matrix.J (Fin n) (Fv F v) :=
    Matrix.ext fun a b => by
      rw [mul_diagonal, diagonal_mul, neg_apply]
      by_cases h : b = a.swap
      · rw [mul_right_comm, h, et_swap]; simp
      · simp [not_not.1 (mt J_ne.1 h)]
  have := SymplecticGroup.mem_iff.1 g.2
  rw [SymplecticGroup.mem_iff]
  calc _ = diagonal (et v) * (g.val * (diagonal (et v) * Matrix.J (Fin n) (Fv F v) * diagonal (et v)) * g.valᵀ) *
      diagonal (et v) := by simp [Matrix.mul_assoc]
    _ = _ := by rw [e, Matrix.mul_neg, Matrix.neg_mul, this, Matrix.mul_neg, Matrix.neg_mul, e, neg_neg]⟩
theorem cη_val (g : Sp n (Fv F v)) (a b) : (cη g).val a b = et v a * g.val a b * et v b := by
  simp [cη]
theorem cη_mul (g h : Sp n (Fv F v)) : cη (g * h) = cη g * cη h := Subtype.ext (by
  have : diagonal (et v) * diagonal (et v (n := n)) = 1 := by simp [et_sq]
  simp only [mul_val, cη, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal _) (diagonal _), this, Matrix.one_mul])
theorem cη_cη (g : Sp n (Fv F v)) : cη (cη g) = g := Subtype.ext (Matrix.ext fun a b => by
  have := et_sq (v := v) a; have := et_sq (v := v) b
  rw [cη_val, cη_val]; grind)
theorem cη_one : cη (1 : Sp n (Fv F v)) = 1 := (mul_eq_left (a := cη 1)).1 (by rw [← cη_mul, mul_one])
theorem cη_inv (g : Sp n (Fv F v)) : cη g⁻¹ = (cη g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← cη_mul, inv_mul_cancel, cη_one])
theorem genericArgument_eq_sum (h : Fv F v) (x : Sp n (Fv F v)) : genericCharacterArg h x = (∑ i : Fin n, ∑ j : Fin n,
    if (j : ℕ) = i + 1 then x.val (.inl i) (.inl j) else 0) + (∑ i : Fin n, ∑ j : Fin n,
      if (i : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n then x.val (.inl i) (.inr j) else 0) * h := by
  simp only [genericCharacterArg, superdiagonalSum_fin, dotProduct, vecMul, eA, Finset.sum_mul, toBlocks₁₁, toBlocks₁₂, of_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp_all
theorem genericArgument_conj_eq_neg (h : Fv F v) (x : Sp n (Fv F v)) : genericCharacterArg h (cη x) = -genericCharacterArg h x := by
  simp only [genericArgument_eq_sum, neg_add, ← neg_mul, ← Finset.sum_neg_distrib, cη_val]
  congr 2
  · funext i; congr 1; funext j; split_ifs with e
    · simp [et, dd, sg, e, ← add_assoc, pow_succ, mul_right_comm, ← mul_pow]
    · simp
  · congr 1; funext i; congr 1; funext j; split_ifs with e
    · rw [show j = i from Fin.ext (by omega), mul_right_comm, show et v (.inr i) = et v (Sum.swap (.inl i)) from rfl,
        et_swap]; simp
    · simp
def rtE {a b : SymplecticIndex₂ n} (h : a ≠ b) (c : Fv F v) : Sp n (Fv F v) :=
  ⟨_, eichler (Pi.single a.swap (-sg _ a * c)) (Pi.single b 1) (by
    rw [single_dotProduct, J_vec, Sum.swap_swap, Pi.single_eq_of_ne h]; simp)⟩
theorem symplecticSign_swap₂ (a : SymplecticIndex₂ n) : sg (Fv F v) a.swap = -sg _ a := by cases a <;> simp [sg]
theorem swap_eq {a b : SymplecticIndex₂ n} : a.swap = b ↔ a = b.swap := ⟨fun e => by simp [← e], fun e => by simp [e]⟩
theorem rootElement_val₂ {a b : SymplecticIndex₂ n} (h : a ≠ b) (c : Fv F v) (i j) : (rtE h c).val i j = (1 : Matrix _ _ (Fv F v)) i j +
    (if i = a ∧ j = b then c else 0) + if i = b.swap ∧ j = a.swap then -(sg _ a * sg _ b * c) else 0 := by
  simp only [rtE, Matrix.add_apply, vecMulVec_apply, J_vec, Pi.single_apply, swap_eq, Sum.swap_swap]
  have := symplecticSign_mul_self₂ (v := v) a
  congr 1
  · congr 1
    by_cases x : i = a <;> by_cases y : j = b <;> simp [x, y, ← mul_assoc, this]
  · by_cases x : i = b.swap <;> by_cases y : j = a.swap <;> simp [x, y, symplecticSign_swap₂]
    ring
theorem borelWeight_swap (a : SymplecticIndex₂ n) : wtB n a.swap = -wtB n a := by rw [← weight_borelCocharacter, doubledWeight_swap]
theorem rootElement_mem_unipotentRadicalSp {a b : SymplecticIndex₂ n} (h : a ≠ b) (l : wtB n b < wtB n a) (c : Fv F v) : rtE h c ∈ unipotentRadicalSp (wtB n) _ :=
  mem_unipotentRadicalSp.2 fun i j e => by
    rw [rootElement_val₂, if_neg, if_neg, add_zero, add_zero]
    · rintro ⟨rfl, rfl⟩; simp only [borelWeight_swap] at e; omega
    · rintro ⟨rfl, rfl⟩; omega
def ρ (n : ℕ) : SymplecticIndex₂ n ≃ Fin (n + n) := (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv
theorem ρ_l (i : Fin n) : (ρ n (.inl i) : ℕ) = i := by simp [ρ]
theorem ρ_r (i : Fin n) : (ρ n (.inr i) : ℕ) = n + n - (i + 1) := by have := i.2; simp [ρ]; omega
theorem ρ_swap (a : SymplecticIndex₂ n) : ρ n a.swap = (ρ n a).rev := Fin.ext (by
  rcases a with a | a <;> have := a.2 <;> simp [ρ_l, ρ_r]; omega)
theorem ρ_lt {a b : SymplecticIndex₂ n} : ρ n a < ρ n b ↔ wtB n b < wtB n a := by
  rcases a with a | a <;> rcases b with b | b <;> have := a.2 <;> have := b.2 <;>
    simp only [Fin.lt_def, ρ_l, ρ_r, wtB, Sum.elim_inl, Sum.elim_inr] <;> omega
theorem sum_sum_ite_ite_eq₂ {i0 j0 : Fin n} (p : Fin n → Fin n → Prop) [∀ i j, Decidable (p i j)] (c : Fv F v) :
    (∑ i, ∑ j, if p i j then (if i = i0 ∧ j = j0 then c else 0) else 0) = if p i0 j0 then c else 0 := by
  rw [Finset.sum_eq_single i0 (fun a _ e => by simp [e]) (by simp),
    Finset.sum_eq_single j0 (fun a _ e => by simp [e]) (by simp)]
  simp
theorem genericArgument_rootElement {a b : SymplecticIndex₂ n} (h : a ≠ b) (l : ρ n a < ρ n b) (c : Fv F v) :
    genericCharacterArg 2⁻¹ (rtE h c) = (if (ρ n b : ℕ) = ρ n a + 1 then dd v n a * dd v n b else 0) * c := by
  have := genericCharacterArg_one (n := n) (2⁻¹ : Fv F v)
  rw [genericArgument_eq_sum] at this ⊢
  simp only [rootElement_val₂, ite_add_zero_aux, Finset.sum_add_distrib, add_mul]
  rw [show ∀ a b c d e f : Fv F v, a + b + c + (d + e + f) = (a + d) + (b + c + e + f) from by intros; ring]
  erw [this]
  rw [Fin.lt_def] at l
  rcases a with a | a <;> rcases b with b | b <;> have := a.2 <;> have := b.2 <;> simp only [ρ_l, ρ_r] at l ⊢
  · simp [sum_sum_ite_ite_eq₂, dd]
  · simp only [Sum.swap_inl, Sum.swap_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, if_false,
      ite_self, Finset.sum_const_zero, zero_add, sum_sum_ite_ite_eq₂]
    by_cases e : n + n - (b + 1) = a + 1
    · rw [if_pos e, if_pos (by omega), if_pos (by omega), show dd v n (.inr b) = 1 from
        Even.neg_one_pow ⟨n, by omega⟩]
      simp [dd, sg]; field_simp; ring
    · rw [if_neg e, if_neg (by omega), if_neg (by omega)]; simp
  · omega
  · simp only [Sum.swap_inr, Sum.inl.injEq, reduceCtorEq, false_and, and_false, if_false, ite_self,
      Finset.sum_const_zero, zero_add, zero_mul, add_zero, sum_sum_ite_ite_eq₂]
    by_cases e : (a : ℕ) = b + 1
    · rw [if_pos e, if_pos (by omega)]; simp [dd, sg, e, ← add_assoc, pow_succ, ← mul_pow]
    · rw [if_neg e, if_neg (by omega)]; simp
theorem character_unipotentRadicalSp (hc : Continuous χ) : Chr (unipotentRadicalSp (wtB n) (Fv F v)) fun g => (χ (genericCharacterArg 2⁻¹ g) : ℂ)⁻¹ :=
  ⟨((char_lc hc).comp_continuous (continuous_genericCharacterArg _)).comp (·⁻¹), fun a ha b hb => by
    rw [genericCharacterArg_mul _ ha hb, AddChar.map_add_eq_mul, Circle.coe_mul, mul_inv], by simp⟩
theorem exists_gelfandKazhdanData_symplectic (hc : Continuous χ) (h1 : χ ≠ 1) : ∃ P d S, GelfandKazhdanData P (unipotentRadicalSp (wtB n) (Fv F v)) (fun g => cη g⁻¹)
    (fun g => (χ (genericCharacterArg 2⁻¹ g) : ℂ)⁻¹) d S := by
  have eN : (localUnipotentRadicalSp v (lB n)).comap (MonoidHom.id _) = unipotentRadicalSp (wtB n) (Fv F v) := by rw [← weight_borelCocharacter]; rfl
  rw [← eN]
  refine ⟨_, exists_gelfandKazhdanData_comap (ν := 0) IsClosedEmbedding.id (fun g => ⟨fun _ => ⟨g, rfl⟩, fun _ => lev_zero g⟩)
    ⟨(continuous_symplectic_of_entries fun a b => by simp only [cη_val]; exact (continuous_const.mul (continuous_symplectic_entry a b)).mul continuous_const
      : Continuous cη).comp continuous_inv, fun a b => by simp [cη_mul],
    fun a => by simp [← cη_inv, cη_cη]⟩ (by rw [eN]; exact character_unipotentRadicalSp hc) ?_ fun r π hr => ?_⟩
  · rw [eN]
    refine fun a ha => ⟨mem_unipotentRadicalSp.2 fun i j e => ?_, by rw [genericArgument_conj_eq_neg, genericCharacterArg_inv _ ha, neg_neg]⟩
    rw [cη_val, mem_unipotentRadicalSp.1 (inv_mem ha) i j e]
    by_cases z : i = j
    · subst z; rw [one_apply_eq, mul_one, et_sq]
    · simp [one_apply_ne z]
  rw [eN]
  replace hr : ∀ a, Sg r a (π a) := hr
  obtain ⟨ε, hε⟩ : ∃ ε : SymplecticIndex₂ n → Fv F v, ∀ a, r.val a (π a) = ε a := ⟨_, fun _ => rfl⟩
  have e0 : ∀ a, ε a ≠ 0 := fun a => hε a ▸ (hr a).ne
  have sw : ∀ a, π a.swap = (π a).swap := fun a => not_not.1 fun k => by
    have := (hr a).one
    rw [symplectic_inv_apply, hr _ _ (Ne.symm k)] at this; simp at this
  have sy : ∀ a, ε a * (sg _ (π a) * sg _ a * ε a.swap) = 1 := fun a => by
    have := (hr a).one
    rwa [symplectic_inv_apply, ← sw, hε, hε] at this
  have cj : ∀ (x : Sp n (Fv F v)) i j, (r * x * r⁻¹).val i j = ε i * x.val (π i) (π j) * (ε j)⁻¹ := fun x i j => by
    have := congrFun (congrFun (congrArg Subtype.val (inv_mul_cancel_right (r * x) r)) i) (π j)
    rw [(hr i).row, mul_val, mul_apply, Finset.sum_eq_single j
      (fun c _ z => by rw [hr c _ (π.injective.ne z.symm), mul_zero]) (by simp), hε, hε] at this
    rw [← this, mul_inv_cancel_right₀ (e0 j)]
  rw [or_iff_not_imp_right]
  intro H
  have := mirror (π := (ρ n).symm.trans (π.trans (ρ n)))
      (e := fun x => ε ((ρ n).symm x) * dd v n ((ρ n).symm x) * dd v n (π ((ρ n).symm x))) fun a b e l => by
    obtain ⟨a, rfl⟩ := (ρ n).surjective a
    obtain ⟨b, rfl⟩ := (ρ n).surjective b
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at l ⊢
    have ab : ρ n a < ρ n b := by show (ρ n a : ℕ) < ρ n b; omega
    have n1 : a ≠ b := fun z => ab.ne (by rw [z])
    have n2 := π.injective.ne n1
    have := char_sep h1 (x := dd v n a * dd v n b * (ε a * (ε b)⁻¹))
        (y := if (ρ n (π b) : ℕ) = ρ n (π a) + 1 then dd v n (π a) * dd v n (π b) else 0) fun c => by
      have q : r * rtE n2 c * r⁻¹ = rtE n1 (ε a * (ε b)⁻¹ * c) := Subtype.ext (Matrix.ext fun i j => by
        rw [cj, rootElement_val₂, rootElement_val₂, mul_add, mul_add, add_mul, add_mul]
        simp only [← sw, EmbeddingLike.apply_eq_iff_eq]
        congr 1
        · congr 1
          · by_cases z : i = j
            · subst z; rw [one_apply_eq, one_apply_eq, mul_one, mul_inv_cancel₀ (e0 i)]
            · simp [one_apply_ne z, one_apply_ne (π.injective.ne z)]
          · split_ifs with y
            · rw [y.1, y.2]; ring
            · simp
        · split_ifs with y
          · have := sy a; have := sy b; have := e0 b; have := e0 a.swap
            have := symplecticSign_mul_self₂ (v := v) a; have := symplecticSign_mul_self₂ (v := v) b
            have := symplecticSign_mul_self₂ (v := v) (π a); have := symplecticSign_mul_self₂ (v := v) (π b)
            rw [y.1, y.2]; field_simp; grind
          · simp)
      by_contra z
      refine H ⟨_, rootElement_mem_unipotentRadicalSp n1 (ρ_lt.1 ab) (ε a * (ε b)⁻¹ * c), _, rootElement_mem_unipotentRadicalSp n2 (ρ_lt.1 l) c, by rw [← q]; simp, ?_⟩
      simpa only [genericArgument_rootElement n1 ab, genericArgument_rootElement n2 l, if_pos e, mul_assoc, ne_eq, _root_.inv_inj, Circle.coe_inj] using z
    have d0 : ∀ a, dd v n a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (diagonalSign_mul_self a)
    split_ifs at this with y
    · refine ⟨y, ?_⟩
      have := e0 b; have := diagonalSign_mul_self (v := v) b; have := diagonalSign_mul_self (v := v) (π a)
      field_simp at *; grind
    · simp [e0, d0] at this
  replace this : ∀ a, π (π a) = a ∧ ε (π a).swap * dd v n (π a).swap * dd v n a.swap =
      ε a * dd v n a * dd v n (π a) := fun a => by
    have := this (ρ n a)
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, ← ρ_swap, EmbeddingLike.apply_eq_iff_eq, sw] at this
    have e : π (π a) = a := by simpa using congrArg Sum.swap this.1
    exact ⟨e, by simpa only [e] using this.2⟩
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  rw [cη_val, symplectic_inv_apply]
  by_cases e : b = π a
  · have e1 := hε (π a).swap
    rw [sw, (this a).1] at e1
    have := (this a).2; have := symplecticSign_mul_self₂ (v := v) a; have := symplecticSign_mul_self₂ (v := v) (π a)
    have := diagonalSign_mul_self (v := v) a; have := diagonalSign_mul_self (v := v) (π a)
    rw [e, e1, hε, et, et]; grind
  · rw [hr a b e, hr b.swap a.swap fun z => e ?_]
    · simp
    · rw [sw] at z
      rw [show a = π b by simpa using congrArg Sum.swap z, (this b).1]
end LocalHarmonicAnalysis.GelfandKazhdan
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Set
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.GelfandKazhdan
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.GeometricLemmaDoubleCoset AdelicSymplecticBasics WhittakerFunctionals
section abs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {K : Subgroup G} [CompactSpace K]
theorem int_tau {τ : G → G} (ai : IsContinuousAntiInvolution τ) (hK : ∀ k ∈ K, τ k ∈ K) (f : K → ℂ) :
    ∫ k : K, f ⟨τ k, hK _ k.2⟩ ∂normalizedHaar K univ = ∫ k : K, f k ∂normalizedHaar K univ := by
  have iv : ∀ g, τ g⁻¹ = (τ g)⁻¹ := fun g => eq_inv_of_mul_eq_one_left (by rw [← ai.mul]; simp [ai.one])
  have c : Continuous fun k : K => (⟨τ k⁻¹, hK _ (K.inv_mem k.2)⟩ : K) :=
    (ai.cont.comp (by fun_prop)).subtype_mk _
  let e : K ≃ₜ* K :=
    { toFun := fun k => ⟨τ k⁻¹, hK _ (K.inv_mem k.2)⟩
      invFun := fun k => ⟨τ k⁻¹, hK _ (K.inv_mem k.2)⟩
      left_inv := fun k => Subtype.ext (by simp [iv, ai.inv])
      right_inv := fun k => Subtype.ext (by simp [iv, ai.inv])
      map_mul' := fun a b => Subtype.ext (by simp [ai.mul])
      continuous_toFun := c
      continuous_invFun := c }
  have := e.isHaarMeasure_map (normalizedHaar K univ)
  have h : (normalizedHaar K univ).map e = normalizedHaar K univ := eq_normalizedHaar_of_measure_eq_one _ (by
    rw [Measure.map_apply (show Measurable e from e.continuous.measurable) MeasurableSet.univ]; simp)
  conv_rhs => rw [← h]
  rw [← integral_inv_eq_self]
  exact (integral_map_equiv e.toHomeomorph.toMeasurableEquiv f).symm
theorem eK_rt_eK_rt_comm {τ : G → G} (ai : IsContinuousAntiInvolution τ) (hK : ∀ k ∈ K, τ k ∈ K)
    (hG : ∀ g : G, ∃ k ∈ K, ∃ k' ∈ K, τ g = k * g * k') {f : G → ℂ} (hs : FSmooth f)
    (hf : ∀ k ∈ K, rt k f = f) (g h : G) : eK K (rt g (eK K (rt h f))) = eK K (rt h (eK K (rt g f))) := by
  ext x
  let φ : G → ℂ := fun y => eK K (rt y f) x
  have p1 : ∀ k ∈ K, ∀ k' ∈ K, ∀ y, φ (k * y * k') = φ y := fun k hk k' hk' y => by
    simp only [φ, rightTranslate_mul₂, hf k' hk', eK_translate_of_mem _ hk]
  have p2 : ∀ y, φ (τ y) = φ y := fun y => let ⟨k, hk, k', hk', e⟩ := hG y; e ▸ p1 k hk k' hk' y
  have p3 : ∀ g h, eK K (rt g (eK K (rt h f))) x = ∫ k : K, φ (g * k.1 * h) ∂normalizedHaar K univ := fun g h => by
    simp only [eK, rt, φ, mul_assoc]
    have := hs.isLocallyConstant.continuous
    exact integral_integral_swap_of_hasCompactSupport (by unfold Function.uncurry; fun_prop)
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨a, ha, b, hb, e⟩ := hG g
  obtain ⟨c, hc, d, hd, e'⟩ := hG h
  rw [p3, p3, ← int_tau ai hK, ← integral_mul_left_eq_self (fun k : K => φ (h * k.1 * g)) ⟨d, hd⟩,
    ← integral_mul_right_eq_self (fun k : K => φ (h * (⟨d, hd⟩ * k : K).1 * g)) ⟨a, ha⟩]
  congr 1; ext k
  rw [← p2, ← p1 c hc b hb (h * _ * g)]
  simp [e, e', mul_assoc, ai.mul, ai.inv]
theorem sph_line' (ho : IsOpen (K : Set G)) {τ : G → G} (ai : IsContinuousAntiInvolution τ) (hK : ∀ k ∈ K, τ k ∈ K)
    (hG : ∀ g : G, ∃ k ∈ K, ∃ k' ∈ K, τ g = k * g * k')
    {𝒲 : Submodule ℂ (G → ℂ)} (h : IrrAdmFn 𝒲) {f f'} (m : f ∈ 𝒲) (m' : f' ∈ 𝒲) (h0 : f ≠ 0)
    (hf : ∀ k ∈ K, rt k f = f) (hf' : ∀ k ∈ K, rt k f' = f') : ∃ c : ℂ, f' = c • f := by
  obtain ⟨hR, -, hs, hi, ha⟩ := h
  obtain ⟨W, fW, hW⟩ := ha K ho
  let X : Submodule ℂ (G → ℂ) := 𝒲 ⊓ ⨅ k : K, LinearMap.eqLocus (rtL k.1) LinearMap.id
  have hX : ∀ x, x ∈ X ↔ x ∈ 𝒲 ∧ ∀ k ∈ K, rt k x = x := fun x => by
    simp only [X, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_eqLocus, Subtype.forall]; rfl
  have : FiniteDimensional ℂ X := Submodule.finiteDimensional_of_le fun x hx => hW x ((hX x).1 hx).1 ((hX x).1 hx).2
  let T : G → Module.End ℂ X := fun g =>
    { toFun := fun x => ⟨eK K (rt g x.1), (hX _).2 ⟨compactAverage_mem_of_smooth hR (hR g _ x.2.1) ((hs _ x.2.1).rt g),
        fun _ => translate_eK_of_mem _⟩⟩
      map_add' := fun x y => Subtype.ext (eK_add_of_fSmooth ((hs _ x.2.1).rt g) ((hs _ y.2.1).rt g))
      map_smul' := fun c x => Subtype.ext (eK_map_smul c (rt g x.1)) }
  have simple : ∀ Y : Submodule ℂ X, (∀ g, ∀ y ∈ Y, T g y ∈ Y) → ∀ y ∈ Y, y ≠ 0 → ∀ x, x ∈ Y := by
    intro Y hY y hy y0 x
    have le : Submodule.span ℂ (range fun g => rt g y.1) ≤ 𝒲 :=
      Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hR g _ y.2.1)
    have := (hi _ le (isRightInvariantSpace_span (by rintro g _ ⟨g', rfl⟩; exact Submodule.subset_span ⟨g * g', rightTranslate_mul₂ _ _ _⟩))).resolve_left
      fun e => y0 (Subtype.ext ((Submodule.eq_bot_iff _).1 e _ (Submodule.subset_span ⟨1, rightTranslate_one₃ _⟩)))
    have k : ∀ u ∈ Submodule.span ℂ (range fun g => rt g y.1), ∃ z ∈ Y, z.1 = eK K u := fun u hu => by
      induction hu using Submodule.span_induction with
      | mem _ h => obtain ⟨g, rfl⟩ := h; exact ⟨_, hY g y hy, rfl⟩
      | zero => exact ⟨0, zero_mem _, (eK_eq_self_of_invariant fun _ _ => rfl).symm⟩
      | add a b ha hb h h' =>
        obtain ⟨z, p, q⟩ := h
        obtain ⟨z', p', q'⟩ := h'
        exact ⟨z + z', add_mem p p', by rw [eK_add_of_fSmooth (hs _ (le ha)) (hs _ (le hb)), ← q, ← q']; rfl⟩
      | smul c a _ h =>
        obtain ⟨z, p, q⟩ := h
        exact ⟨c • z, Y.smul_mem c p, by rw [eK_map_smul, ← q]; rfl⟩
    obtain ⟨z, p, q⟩ := k x.1 (this ▸ x.2.1)
    rwa [show x = z from Subtype.ext (by rw [q, eK_eq_self_of_invariant ((hX _).1 x.2).2])]
  let y : X := ⟨f, (hX f).2 ⟨m, hf⟩⟩
  have y0 : y ≠ 0 := fun e => h0 (congrArg Subtype.val e)
  have : Nontrivial X := ⟨y, 0, y0⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (simple (Submodule.span ℂ {y}) (fun g x _ => by
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T g)
    obtain ⟨z, hz⟩ := hc.exists_hasEigenvector
    have := simple ((T g).eigenspace c) (fun g' u hu => by
      rw [Module.End.mem_eigenspace_iff] at hu ⊢
      rw [← map_smul, ← hu]
      exact Subtype.ext (eK_rt_eK_rt_comm ai hK hG (hs _ u.2.1) ((hX _).1 u.2).2 g g')) z hz.1 hz.2 x
    rw [Module.End.mem_eigenspace_iff.1 this]
    exact Submodule.smul_mem _ _ ‹_›) y (Submodule.mem_span_singleton_self y) y0 ⟨f', (hX f').2 ⟨m', hf'⟩⟩)
  exact ⟨c, (congrArg Subtype.val hc).symm⟩
theorem sph_ind {N : Subgroup G} {κ : G → ℂ} {Λ : Type} (t : Λ → G) (dom : Λ → Prop)
    (h : Λ → ℕ) (iwa : ∀ g, ∃ u ∈ N, ∃ μ, ∃ k ∈ K, g = u * t μ * k)
    (nd : ∀ μ, ¬ dom μ → ∃ k ∈ K, t μ * k * (t μ)⁻¹ ∈ N ∧ κ (t μ * k * (t μ)⁻¹) ≠ 1)
    (tri : ∀ μ ν, dom μ → dom ν → ∀ u ∈ N, ∀ k ∈ K, ∀ k' ∈ K, k * t μ = u * t ν * k' →
      (ν = μ ∧ κ u = 1) ∨ h ν < h μ) {W : G → ℂ} (hs : FSmooth W) (hW : ∀ u ∈ N, ∀ g, W (u * g) = κ u * W g)
    (hK : ∀ k ∈ K, rt k W = W) (z : ∀ g, eK K (rt g W) 1 = 0) : W = 0 := by
  have r : ∀ k ∈ K, ∀ g, W (g * k) = W g := fun k hk g => congrFun (hK k hk) g
  have n0 : ∀ μ, ¬ dom μ → W (t μ) = 0 := fun μ hμ => by
    obtain ⟨k, a, b, c⟩ := nd μ hμ
    have := hW _ b (t μ)
    rw [inv_mul_cancel_right, r k a] at this
    by_contra e
    exact c (mul_right_cancel₀ e (this.symm.trans (one_mul _).symm))
  have key : ∀ m μ, h μ = m → W (t μ) = 0 := fun m => by
    induction m using Nat.strong_induction_on with | _ m ih => ?_
    rintro μ rfl
    by_contra e
    have d : dom μ := not_not.1 fun x => e (n0 μ x)
    have oA : IsOpen {k : K | W (k.1 * t μ) ≠ 0} :=
      isOpen_ne.preimage (hs.isLocallyConstant.continuous.comp (by fun_prop))
    have : (fun k : K => rt (t μ) W (1 * k.1)) = {k : K | W (k.1 * t μ) ≠ 0}.indicator fun _ => W (t μ) :=
      funext fun k => by
        by_cases y : W (k.1 * t μ) = 0
        · simp [y]
        · obtain ⟨u, hu, ν, k', hk', q⟩ := iwa (k.1 * t μ)
          have y' : W (t ν) ≠ 0 := fun x => y (by rw [q, r _ hk', hW _ hu, x, mul_zero])
          obtain ⟨rfl, a⟩ := (tri μ ν d (not_not.1 fun x => y' (n0 ν x)) u hu _ k.2 _ hk' q).resolve_right
            fun x => y' (ih _ x ν rfl)
          rw [indicator_of_mem y, rightTranslate_apply₂, one_mul, q, r _ hk', hW _ hu, a, one_mul]
    have z := z (t μ)
    rw [eK, this, integral_indicator_const _ oA.measurableSet] at z
    have : (normalizedHaar K univ).real {k : K | W (k.1 * t μ) ≠ 0} ≠ 0 :=
      ENNReal.toReal_ne_zero.2 ⟨oA.measure_ne_zero _ ⟨1, by simp [e]⟩, measure_ne_top _ _⟩
    simp [this, e] at z
  funext g
  obtain ⟨u, hu, μ, k, hk, rfl⟩ := iwa g
  rw [r _ hk, hW _ hu, key _ μ rfl, mul_zero, Pi.zero_apply]
theorem sph_zero (ho : IsOpen (K : Set G)) {τ : G → G} (ai : IsContinuousAntiInvolution τ) (hK : ∀ k ∈ K, τ k ∈ K)
    (hG : ∀ g : G, ∃ k ∈ K, ∃ k' ∈ K, τ g = k * g * k') {𝒲 : Submodule ℂ (G → ℂ)} (h : IrrAdmFn 𝒲) {W}
    (m : W ∈ 𝒲) (h0 : W ≠ 0) (hf : ∀ k ∈ K, rt k W = W) (h1 : W 1 = 0) (g) : eK K (rt g W) 1 = 0 := by
  obtain ⟨c, hc⟩ := sph_line' ho ai hK hG h m (compactAverage_mem_of_smooth (K := K) h.1 (h.1 g W m) ((h.2.2.1 W m).rt g)) h0 hf
    fun k hk => translate_eK_of_mem _ hk
  simp [hc, h1]
end abs
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem exists_levi_mul_single_row {ν : Fin n → ℤ} (g : Sp n (Fv F v)) (hg : g ∈ leviSp v ν) (a0 b0 : SymplecticIndex₂ n) (h0 : g.val a0 b0 ≠ 0)
    (hm : ∀ b, ‖g.val a0 b‖ ≤ ‖g.val a0 b0‖) : ∃ T ∈ Kv n v ⊓ leviSp v ν, (g * T).val a0 b0 = g.val a0 b0 ∧
      Sg (g * T) a0 b0 ∧ ∀ b ≠ b0, (g.val a0 b.swap ≠ 0 → b.swap = b0) → Sg T b b := by
  obtain ⟨T, a, b, k, c⟩ := clear (g.val a0) b0 h0
  have l : ∀ b, g.val a0 b ≠ 0 → wtL ν b = wtL ν a0 := fun b hb =>
    not_not.1 fun e => hb (mem_leviSp.1 hg a0 b (Ne.symm e))
  have k' : ∀ x y, x ≠ y → T.val x y ≠ 0 → wtL ν x = wtL ν y := fun x y e hb => by
    rcases c x y (by rwa [one_apply_ne e]) with ⟨rfl, h⟩ | ⟨rfl, h, -⟩
    · exact (l _ h0).trans (l _ h).symm
    · have a := l _ h; have b := l _ h0
      simp only [doubledWeight_swap] at *; omega
  refine ⟨T, ⟨k hm, mem_leviSp.2 fun x y e => not_not.1 fun hb => e (k' x y (by rintro rfl; exact e rfl) hb)⟩, b, a, fun b e h y e' => not_not.1 fun hb => ?_⟩
  rcases c b y (by rwa [one_apply_ne e'.symm]) with ⟨x, -⟩ | ⟨-, x, y⟩
  exacts [e x, y (h x)]
theorem exists_levi_mul_mul_monomial {ν : Fin n → ℤ} (k : ℕ) : ∀ (R : Finset (SymplecticIndex₂ n)) (g : Sp n (Fv F v)), Rᶜ.card ≤ k → g ∈ leviSp v ν →
    (∀ a ∈ R, a.swap ∈ R) → (∀ a ∈ R, ∃ b, Sg g a b) →
    ∃ p ∈ Kv n v ⊓ leviSp v ν, ∃ q ∈ Kv n v ⊓ leviSp v ν, ∀ a, ∃ b, Sg (p * g * q) a b := by
  induction k with
  | zero =>
    intro R g hk _ _ h
    have : R = Finset.univ := by simpa using hk
    exact ⟨1, one_mem _, 1, one_mem _, fun a => by simpa using h a (by simp [this])⟩
  | succ k ih =>
    intro R g hk hg hs h
    classical
    rcases Rᶜ.eq_empty_or_nonempty with e | ⟨a1, m1⟩
    · exact ih R g (by simp [e]) hg hs h
    obtain ⟨⟨a0, b0⟩, m0, max⟩ := (Rᶜ ×ˢ Finset.univ).exists_max_image
      (fun p : SymplecticIndex₂ n × SymplecticIndex₂ n => ‖g.val p.1 p.2‖) ⟨(a1, a1), by simpa using m1⟩
    have m0 : a0 ∉ R := by simpa using m0
    replace max : ∀ a ∉ R, ∀ b, ‖g.val a b‖ ≤ ‖g.val a0 b0‖ := fun a ha b => max (a, b) (by simpa using ha)
    have col : ∀ {g : Sp n (Fv F v)}, (∀ a ∈ R, ∃ b, Sg g a b) → ∀ a ∈ R, ∀ b c, g.val a b ≠ 0 →
        g.val c b ≠ 0 → c = a := fun {g} h a ha b c h1 h2 => by
      obtain ⟨b', hb'⟩ := h _ (hs a ha)
      obtain ⟨b1, hb1⟩ := h a ha
      have e1 : b = b1 := not_not.1 fun e => h1 (hb1 b e)
      have e2 : b' = b.swap := not_not.1 fun e => by
        have := hb1.one
        rw [symplectic_inv_apply, ← e1, hb' _ (Ne.symm e)] at this; simp at this
      subst e2
      simpa using hb'.col (c := c) (by simpa using h2)
    have h0 : g.val a0 b0 ≠ 0 := fun z => by
      have : ∀ b, g.val a0 b = 0 := fun b => norm_le_zero_iff.1 (by simpa [z] using max a0 m0 b)
      exact Sg.ne (g := g) (a := a0) (b := a0) (fun b _ => this b) (this _)
    obtain ⟨T, t1, t2, t3, t4⟩ := exists_levi_mul_single_row g hg a0 b0 h0 (max a0 m0)
    have h1 : ∀ a ∈ R, ∃ b, Sg (g * T) a b := fun a ha => by
      obtain ⟨b, hb⟩ := h a ha
      refine ⟨b, hb.mul (t4 b (fun e => m0 (col h a ha b a0 hb.ne (e ▸ h0) ▸ ha)) fun x => ?_)⟩
      exact (m0 (hb.col x ▸ hs a ha)).elim
    have nR : ∀ a, (g * T).val a b0 ≠ 0 → a ∉ R := fun a x ha => m0 (col h1 a ha b0 a0 x t3.ne ▸ ha)
    have ns : ∀ a : SymplecticIndex₂ n, ‖sg (Fv F v) a‖ = 1 := fun a => by cases a <;> simp [sg]
    obtain ⟨S, s1, -, s3, s4⟩ := exists_levi_mul_single_row (g * T)⁻¹ (inv_mem (mul_mem hg t1.2)) b0.swap a0.swap (inv_ne.2 (by simpa using t3.ne)) fun b => by
      simp only [symplectic_inv_apply, norm_mul, ns, one_mul, Sum.swap_swap, t2]
      by_cases z : (g * T).val b.swap b0 = 0
      · simp [z]
      · rw [mul_val, mul_apply]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun c _ => ?_
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (mem_integralSp_iff.1 t1.1 c b0)).trans (max _ (nR _ z) c)
    obtain ⟨p, p1, q, q1, H⟩ := ih (insert a0 (insert a0.swap R)) (S⁻¹ * (g * T)) (by
        have : (insert a0 (insert a0.swap R))ᶜ ⊂ Rᶜ := Finset.compl_ssubset_compl.2
          ((Finset.ssubset_iff_of_subset (fun x hx => by simp [hx])).2 ⟨a0, by simp, m0⟩)
        have := Finset.card_lt_card this
        omega) (mul_mem (inv_mem s1.2) (mul_mem hg t1.2)) (by
        intro a ha
        simp only [Finset.mem_insert] at ha ⊢
        rcases ha with rfl | rfl | ha
        exacts [.inr (.inl rfl), .inl (by simp), .inr (.inr (hs a ha))]) (by
        intro a ha
        simp only [Finset.mem_insert] at ha
        rcases ha with rfl | rfl | ha
        · exact ⟨_, (s4 a (swap_ne a).symm fun _ => rfl).inv.mul t3⟩
        · exact ⟨_, by simpa using s3.inv⟩
        · obtain ⟨b, hb⟩ := h1 a ha
          refine ⟨b, (s4 a (fun e => m0 (by simpa [e] using hs a ha)) fun x => ?_).inv.mul hb⟩
          exact (nR a (by simpa using inv_ne.1 x) ha).elim)
    exact ⟨p * S⁻¹, mul_mem p1 (inv_mem s1), T * q, mul_mem t1 q1, by simpa only [mul_assoc] using H⟩
theorem cartan_GL (g : GL (Fin n) (Fv F v)) : ∃ k ∈ IntegralGLSubgroup v (Fin n), ∃ t, ∃ k' ∈ IntegralGLSubgroup v (Fin n), g = k * dg t * k' := by
  obtain ⟨p, p1, q, q1, H⟩ := exists_levi_mul_mul_monomial (ν := fun _ => 1) _ ∅ (mS g) le_rfl ((G2.mem_leviSp_one_iff_exists_mSH _).2 ⟨g, rfl⟩) (by simp) (by simp)
  obtain ⟨t, π, ht⟩ := mono_dec H
  have w1 : mS (dg t) * (p * mS g * q) ∈ Kv n v := mem_integralSp_iff.2 fun a b => by
    by_cases e : b = π a
    · rcases (ht a).1 with x | x <;> simp [e, x]
    · simp [(ht a).2 b e]
  obtain ⟨p, rfl⟩ := (G2.mem_leviSp_one_iff_exists_mSH _).1 p1.2
  obtain ⟨q, rfl⟩ := (G2.mem_leviSp_one_iff_exists_mSH _).1 q1.2
  simp only [siegelLeviHom_apply, ← siegelLevi_mul, siegelLevi_mem_Kv_iff] at w1
  exact ⟨p⁻¹, inv_mem (siegelLevi_mem_Kv_iff.1 p1.1), t⁻¹, _, mul_mem w1 (inv_mem (siegelLevi_mem_Kv_iff.1 q1.1)), by rw [diagonalGL_inv₃]; group⟩
def trG (g : GL (Fin n) (Fv F v)) : GL (Fin n) (Fv F v) := invTranspose g⁻¹
theorem isContinuousAntiInvolution_transpose : IsContinuousAntiInvolution (trG : GL (Fin n) (Fv F v) → _) :=
  ⟨cont_gl (fun i j => gl_entry_cont j i) fun i j => gl_inv_entry_cont j i,
    fun a b => Units.ext (transpose_mul a.val b.val), fun _ => rfl⟩
theorem transpose_mem_integralGL (k) (h : k ∈ IntegralGLSubgroup v (Fin n)) : trG k ∈ IntegralGLSubgroup v (Fin n) :=
  mem_integralGLSubgroup.2 ⟨fun i j => (mem_integralGLSubgroup.1 h).1 j i, fun i j => (mem_integralGLSubgroup.1 h).2 j i⟩
theorem transpose_mem_doubleCoset (g : GL (Fin n) (Fv F v)) : ∃ k ∈ IntegralGLSubgroup v (Fin n), ∃ k' ∈ IntegralGLSubgroup v (Fin n), trG g = k * g * k' := by
  obtain ⟨k, a, t, k', b, rfl⟩ := cartan_GL g
  refine ⟨_, mul_mem (transpose_mem_integralGL _ b) (inv_mem a), _, mul_mem (inv_mem b) (transpose_mem_integralGL _ a), ?_⟩
  rw [isContinuousAntiInvolution_transpose.mul, isContinuousAntiInvolution_transpose.mul, show trG (dg t) = dg t from Units.ext (diagonal_transpose _)]; group
end LocalHarmonicAnalysis.GelfandKazhdan
end
end
