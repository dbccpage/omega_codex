import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.CocycleCount
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LocalInvariant
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalSecondCohomologyAnnihilator
open ArtinSoluble ArtinSoluble.LocalPair Topology

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {w : Place p}

theorem exists_N {V : Set (LG K w)} (hV : V ∈ 𝓝 (1 : LG K w)) :
    ∃ N : OpenNormalSubgroup (𝔾 p), (N : Set (𝔾 p)) ⊆ (K : Set (𝔾 p)) ∧ ∀ d : LG K w, (d : 𝔾 p) ∈ N → d ∈ V := by
  obtain ⟨N, hN⟩ := Model.exists_normal_sub hV
  obtain ⟨N', hN'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (N.isOpen.inter K.isOpen)
    ⟨N.one_mem, K.one_mem⟩
  exact ⟨N', fun x hx => (hN' hx).2, fun d hd => hN d (hN' hd).1⟩

theorem uniform {P : Type} {f : LG K w → P} (hf : IsLocallyConstant f) :
    ∃ U : OpenNormalSubgroup (𝔾 p), ∀ a u : LG K w, (u : 𝔾 p) ∈ U → f (a * u) = f a :=
  (Selmer.uniform_right (T := Unit) (hf.comp_continuous continuous_fst)).imp fun _ h a u hu => h u hu a ()

theorem uniform₂ {P : Type} {f : LG K w → LG K w → P} (hf : IsLocallyConstant (Function.uncurry f)) :
    ∃ U : OpenNormalSubgroup (𝔾 p), ∀ a b u v : LG K w, (u : 𝔾 p) ∈ U → (v : 𝔾 p) ∈ U →
      f (a * u) (b * v) = f a b := by
  obtain ⟨U, hU⟩ := Selmer.uniform_right hf
  obtain ⟨V, hV⟩ := Selmer.uniform_right (hf.comp_continuous continuous_swap)
  exact ⟨U ⊓ V, fun a b u v hu hv => (hU u hu.1 a _).trans (hV v hv.2 b a)⟩

structure Ext (Q : Type) [CommRing Q] (χ : LG K w → Q) where
  L : LimitField p
  le : L.toSubgroup ≤ K.toSubgroup
  D_le : w.D ⊓ K.toSubgroup ≤ L.toSubgroup
  π : Representation ℤ L.toSubgroup Q
  smooth : DiscreteCohomology.Smooth π
  mul : ∀ g : L.toSubgroup, ∃ q : Q, ∀ m, π g m = q * m
  apply : ∀ (g : L.toSubgroup) (h : (g : 𝔾 p) ∈ w.D) (m : Q), π g m = χ ⟨g, h, le g.2⟩ * m

theorem exists_ext {Q : Type} [CommRing Q] (χ : LG K w → Q) (hm : ∀ a b, χ (a * b) = χ a * χ b) (h1 : χ 1 = 1)
    (hc : IsLocallyConstant χ) : Nonempty (Ext Q χ) := by
  classical
  obtain ⟨N, hNK, hN⟩ := exists_N (K := K) (w := w) ((hc.isOpen_fiber 1).mem_nhds h1)
  let L : LimitField p := ⟨w.D ⊓ K.toSubgroup ⊔ N.toSubgroup, Subgroup.isOpen_mono le_sup_right N.isOpen⟩
  have hL : L.toSubgroup ≤ K.toSubgroup := sup_le inf_le_right fun x h => hNK h
  have hD : w.D ⊓ K.toSubgroup ≤ L.toSubgroup := le_sup_left
  have ex : ∀ g : L.toSubgroup, ∃ d : LG K w, ((d : 𝔾 p) : 𝔾 p ⧸ N.toSubgroup) = (g : 𝔾 p) := fun g => by
    obtain ⟨d, hd, n, hn, e⟩ := Subgroup.mem_sup_of_normal_right.1 g.2
    exact ⟨⟨d, hd⟩, by rw [← e, QuotientGroup.mk_mul_of_mem _ hn]⟩
  clear_value L
  choose τ hτ using ex
  have k : ∀ a b : LG K w, ((a : 𝔾 p) : 𝔾 p ⧸ N.toSubgroup) = (b : 𝔾 p) → χ a = χ b := fun a b e => by
    have h2 : χ (a⁻¹ * b) = 1 := hN (a⁻¹ * b) (QuotientGroup.eq.1 e)
    have h3 := hm a (a⁻¹ * b)
    rw [mul_inv_cancel_left, h2, mul_one] at h3
    exact h3.symm
  have t1 : χ (τ 1) = 1 := (k _ 1 (by rw [hτ]; rfl)).trans h1
  have tm : ∀ a b, χ (τ (a * b)) = χ (τ a) * χ (τ b) := fun a b =>
    (k _ (τ a * τ b) (by simp [hτ])).trans (hm _ _)
  let π : Representation ℤ L.toSubgroup Q :=
    { toFun := fun g => LinearMap.mulLeft ℤ (χ (τ g))
      map_one' := LinearMap.ext fun m => by simp [t1]
      map_mul' := fun a b => LinearMap.ext fun m => by simp [tm] }
  refine ⟨⟨L, hL, hD, π, fun m => ⟨N, fun g hg => ?_⟩, fun g => ⟨χ (τ g), fun m => rfl⟩, fun g h m => ?_⟩⟩
  · show χ (τ g) * m = m
    rw [k _ 1 (by rw [hτ g]; exact (QuotientGroup.eq_one_iff _).2 hg), h1, one_mul]
  · show χ (τ g) * m = _
    rw [k (τ g) ⟨g, h, hL g.2⟩ (hτ g)]

namespace Ext
variable {Q : Type} [CommRing Q] {χ : LG K w → Q} (X : Ext Q χ)

open Classical in
def σ (g : X.L.toSubgroup) : LG K w := if h : (g : 𝔾 p) ∈ w.D then ⟨g, h, X.le g.2⟩ else 1
def ι (d : LG K w) : X.L.toSubgroup := ⟨d, X.D_le d.2⟩

theorem σ_of {g : X.L.toSubgroup} (h : (g : 𝔾 p) ∈ w.D) : X.σ g = ⟨g, h, X.le g.2⟩ := dif_pos h
theorem ι_mem (d : LG K w) : ((X.ι d : X.L.toSubgroup) : 𝔾 p) ∈ w.D := d.2.1
theorem σ_ι (d : LG K w) : X.σ (X.ι d) = d := (X.σ_of (X.ι_mem d)).trans rfl
theorem ι_mul (a b : LG K w) : X.ι (a * b) = X.ι a * X.ι b := rfl
theorem σ_mul {a b : X.L.toSubgroup} (ha : (a : 𝔾 p) ∈ w.D) (hb : (b : 𝔾 p) ∈ w.D) :
    X.σ (a * b) = X.σ a * X.σ b := by
  rw [X.σ_of ha, X.σ_of hb, X.σ_of (w.D.mul_mem ha hb)]; rfl
theorem π_ι (d : LG K w) (m : Q) : X.π (X.ι d) m = χ d * m := by rw [X.apply _ (X.ι_mem d)]; rfl
theorem π_of {g : X.L.toSubgroup} (h : (g : 𝔾 p) ∈ w.D) (m : Q) : X.π g m = χ (X.σ g) * m := by
  rw [X.apply g h, X.σ_of h]

end Ext

theorem level {Q : Type} [CommRing Q] [Finite Q] {n₀ : ℕ} (hQ : (p : Q) ^ n₀ = 0)
    (χ : LG K w → Q) (hm : ∀ a b, χ (a * b) = χ a * χ b) (h1 : χ 1 = 1) (hχ : IsLocallyConstant χ)
    (c : LG K w → LG K w → Q) (hc : IsLocallyConstant (Function.uncurry c))
    (hcoc : ∀ a b d, χ a * c b d - c (a * b) d + c a (b * d) - c a b = 0)
    (g₀ : LG K w) (u : Q) (hu : ∀ m : Q, pmul (eps p (g₀ : 𝔾 p) : ℤ_[p]) m = u * m) :
    ∃ y : LG K w → Q, IsLocallyConstant y ∧ ∀ a b, (χ g₀ - u) * c a b = χ a * y b - y (a * b) + y a := by
  obtain ⟨X⟩ := exists_ext χ hm h1 hχ
  have hT : IsTorsionKilledByPow p Q := ⟨n₀, fun m => by rw [nsmul_eq_mul, Nat.cast_pow, hQ, zero_mul]⟩
  let c' : X.L.toSubgroup → X.L.toSubgroup → Q := fun a b => c (X.σ a) (X.σ b)
  have hz : c' ∈ DiscreteCohomology.Z2 X.π w.D := by
    refine ⟨?_, fun a b d ha hb hd => ?_⟩
    · obtain ⟨U, hU⟩ := uniform₂ hc
      refine ⟨U, fun a b u v ha hb hu hv hU' hV' => ?_⟩
      simp only [c', X.σ_mul ha hu, X.σ_mul hb hv]
      exact hU _ _ _ _ (by rw [X.σ_of hu]; exact hU') (by rw [X.σ_of hv]; exact hV')
    · simp only [c', X.σ_mul ha hb, X.σ_mul hb hd, X.π_of ha]
      linear_combination -1 * hcoc (X.σ a) (X.σ b) (X.σ d)
  obtain ⟨m₀, hm₀⟩ := Submodule.Quotient.mk_surjective _ (Dual.trace X.π w c')
  let f : Q →+ Q := AddMonoidHom.mulLeft (χ g₀ - u)
  have hf : ∀ g : X.L.toSubgroup, (g : 𝔾 p) ∈ w.D → ∀ m, f (X.π g m) = X.π g (f m) := fun g _ m => by
    obtain ⟨q, hq⟩ := X.mul g
    simp only [f, AddMonoidHom.coe_mulLeft, hq]; ring
  have ht := Dual.trace_map hT hT f hf hz hm₀.symm
  have hz' : (fun a b => f (c' a b)) ∈ DiscreteCohomology.Z2 X.π w.D :=
    ⟨hz.1.comp₂ hz.1 fun x _ => f x, fun a b d ha hb hd => by
      rw [← map_add, hz.2 a b d ha hb hd, map_add, hf a ha]⟩
  have h0 : Dual.trace X.π w (fun a b => f (c' a b)) = 0 := by
    rw [ht, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine Submodule.subset_span ⟨X.ι g₀, m₀, X.ι_mem g₀, ?_⟩
    show (χ g₀ - u) * m₀ = X.π (X.ι g₀) m₀ - pmul (eps p (g₀ : 𝔾 p) : ℤ_[p]) m₀
    rw [X.π_ι, hu]; ring
  obtain ⟨uL, suL, huL⟩ := (Dual.trace_eq_zero_iff X.smooth hT hz').1 h0
  refine ⟨fun d => uL (X.ι d), ?_, fun a b => ?_⟩
  · obtain ⟨U, hU⟩ := suL
    refine (IsLocallyConstant.iff_exists_open _).2 fun a =>
      ⟨(fun b : LG K w => ((a⁻¹ * b : LG K w) : 𝔾 p)) ⁻¹' U, U.isOpen.preimage (by fun_prop), by simp, fun b hb => ?_⟩
    have := hU (X.ι a) (X.ι (a⁻¹ * b)) (X.ι_mem a) (X.ι_mem _) hb
    rwa [← X.ι_mul, mul_inv_cancel_left] at this
  · have := huL (X.ι a) (X.ι b) (X.ι_mem a) (X.ι_mem b)
    simp only [f, c', X.σ_ι, AddMonoidHom.coe_mulLeft, X.π_ι, ← X.ι_mul] at this
    exact this

theorem finite_cocycles {Q : Type} [CommRing Q] [Finite Q] {n₀ : ℕ} (hQ : (p : Q) ^ n₀ = 0)
    (χ : LG K w → Q) (hm : ∀ a b, χ (a * b) = χ a * χ b) (h1 : χ 1 = 1) (hχ : IsLocallyConstant χ) :
    Finite {z : LG K w → Q // IsLocallyConstant z ∧ ∀ a b, z (a * b) = z a + χ a * z b} := by
  classical
  obtain ⟨X⟩ := exists_ext χ hm h1 hχ
  have ht : ∀ m : Q, p ^ n₀ • m = 0 := fun m => by rw [nsmul_eq_mul, Nat.cast_pow, hQ, zero_mul]
  obtain ⟨ρ', hd⟩ := Dual.exists_dual (K := X.L) ⟨inferInstance, X.smooth, n₀, ht⟩ ht
  have := hd.right.finite
  have hfin : Finite {h // h ∈ DiscreteCohomology.Z1 X.π w.D ∧ ∀ g : X.L.toSubgroup, (g : 𝔾 p) ∉ w.D → h g = 0} :=
    Nat.finite_of_card_ne_zero ((Dual.card_Z1_local_euler_characteristic hd w).trans_ne
      (mul_pos (pow_pos Nat.card_pos _) Nat.card_pos).ne')
  have mem : ∀ z : {z : LG K w → Q // IsLocallyConstant z ∧ ∀ a b, z (a * b) = z a + χ a * z b},
      (fun g : X.L.toSubgroup => if (g : 𝔾 p) ∈ w.D then z.1 (X.σ g) else 0) ∈ DiscreteCohomology.Z1 X.π w.D := fun z => by
    obtain ⟨U, hU⟩ := uniform z.2.1
    refine ⟨⟨U, fun a u ha hu hU' => ?_⟩, fun a b ha hb => ?_⟩
    · have hau : ((a * u : X.L.toSubgroup) : 𝔾 p) ∈ w.D := w.D.mul_mem ha hu
      simp only [if_pos hau, if_pos ha, X.σ_mul ha hu]
      exact hU (X.σ a) (X.σ u) (by rw [X.σ_of hu]; exact hU')
    · have hab : ((a * b : X.L.toSubgroup) : 𝔾 p) ∈ w.D := w.D.mul_mem ha hb
      simp only [if_pos hab, if_pos ha, if_pos hb, X.σ_mul ha hb, X.π_of ha]
      exact z.2.2 (X.σ a) (X.σ b)
  let Φ : {z : LG K w → Q // IsLocallyConstant z ∧ ∀ a b, z (a * b) = z a + χ a * z b} →
      {h // h ∈ DiscreteCohomology.Z1 X.π w.D ∧ ∀ g : X.L.toSubgroup, (g : 𝔾 p) ∉ w.D → h g = 0} := fun z =>
    ⟨_, mem z, fun g hg => if_neg hg⟩
  refine Finite.of_injective Φ fun z z' e => Subtype.ext (funext fun d => ?_)
  have := congrFun (congrArg Subtype.val e) (X.ι d)
  simpa [Φ, X.ι_mem, X.σ_ι] using this

end ArtinAllFieldsProofs.LocalSecondCohomologyAnnihilator
