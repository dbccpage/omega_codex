import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Endomorphisms.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open K
variable {I J : Type}

theorem IsClusterTwist.mem {A : Set I} {a : M I} {g : G (M I)} (h : IsClusterTwist A a g) : g ∈ ProfiniteFundamentalGroup a := by
  obtain ⟨b, γ, -, t, ht, rfl⟩ := h
  exact mem_Pi.2 (P.mul (P.mul ht (P.map mk (cls_mem γ))) (P.inv ht))

theorem IsClusterTwist.conj {A : Set I} {a a' : M I} {g c : G (M I)} (h : IsClusterTwist A a g) (hc : c ∈ P a a') :
    IsClusterTwist A a' (c * g * c⁻¹) := by
  obtain ⟨b, γ, hγ, t, ht, rfl⟩ := h
  exact ⟨b, γ, hγ, c * t, P.mul hc ht, by group⟩

theorem IsClusterTwist.fg {A : Set I} {a : M I} {g : G (M I)} (h : IsClusterTwist A a g) (j : J ↪ I) :
    IsClusterTwist (j ⁻¹' A) (fg j a) (profinitePathMap (fg j) g) := by
  obtain ⟨b, γ, ⟨z, r, h1, h2, h3⟩, t, ht, rfl⟩ := h
  refine ⟨forgetConfiguration j b, γ.map (forgetConfiguration j).continuous, ⟨z, r, fun i hi => h1 _ hi, fun i hi => h2 _ hi,
    fun s => ⟨fun i hi => (h3 s).1 _ hi, fun i hi => (h3 s).2 _ hi⟩⟩, profinitePathMap (PadicSections.GrothendieckTeichmullerTheory.fg j) t, P.map (PadicSections.GrothendieckTeichmullerTheory.fg j) ht, ?_⟩
  rw [map_mul, map_mul, map_inv, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]
  rfl

theorem ProfiniteFundamentalGroup.map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x : X} {g : G X}
    (h : g ∈ ProfiniteFundamentalGroup x) : profinitePathMap f g ∈ ProfiniteFundamentalGroup (f x) := mem_Pi.2 (P.map f (mem_Pi.1 h))

theorem ProfiniteFundamentalGroup.closed {X : Type} [TopologicalSpace X] (x : X) : IsClosed (ProfiniteFundamentalGroup x : Set (G X)) :=
  Subgroup.isClosed_topologicalClosure _

theorem exists_inc (a : M (Option I)) : ∃ (b : PlaneConfiguration I) (x : PuncturedLine b), a = inc b x := by
  obtain ⟨a⟩ := a
  refine ⟨forgetConfiguration .some a, ⟨a.1 none, fun ⟨i, h⟩ => ?_⟩, ?_⟩
  · exact Option.some_ne_none i (a.2 h)
  · refine congrArg (Quotient.mk (affineSetoid _)) (Subtype.ext (funext fun o => ?_))
    cases o <;> rfl

theorem fg_inc_one (b : PlaneConfiguration I) (p : G (PuncturedLine b)) : profinitePathMap (fg .some) (profinitePathMap (inc b) p) = 1 := by
  rw [← profinitePathMap_comp]; exact gmap_eq_one_of_const _ (mk b) (fun _ => rfl) p

theorem IsClusterTwist.one (B : Base) [Finite I] {i : I} {a : M (Option I)} {g : G (M (Option I))}
    (h : IsClusterTwist {none, some i} a g) : profinitePathMap (PadicSections.GrothendieckTeichmullerTheory.fg .some) g = 1 := by
  obtain ⟨b, x, rfl⟩ := exists_inc a
  obtain ⟨g0, -, h0⟩ := (B.on (Option I)).1 {none, some i} (inc b x)
  obtain ⟨h1, -, h3, -⟩ := (B.on I).2 b x
  obtain ⟨g1, -, h1⟩ := h1 i
  obtain ⟨c, -, e⟩ := (h0 _).1 (h3 i g1 ((h1 g1).2 ⟨1, one_mem _, by group⟩))
  obtain ⟨c', -, rfl⟩ := (h0 _).1 h
  have := fg_inc_one b g1
  rw [e, map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left] at this
  rw [map_mul, map_mul, this, map_inv]; group

theorem IsClusterTwist.split (B : Base) [Finite I] {i : I} {a : M (Option I)} {x g : G (M (Option I))}
    (h : IsClusterTwist {none, some i} a x) (hg : g ∈ ProfiniteFundamentalGroup a) :
    ∃ p ∈ ProfiniteFundamentalGroup a, profinitePathMap (PadicSections.GrothendieckTeichmullerTheory.fg .some) p = 1 ∧ ∃ d ∈ ProfiniteFundamentalGroup a, Commute d x ∧ g = p * d := by
  obtain ⟨d, hd, hc, e⟩ := (B.cx I i a x h).2.2 _ (ProfiniteFundamentalGroup.map (PadicSections.GrothendieckTeichmullerTheory.fg .some) hg)
  exact ⟨g * d⁻¹, mul_mem hg (inv_mem hd), by rw [map_mul, map_inv, e, mul_inv_cancel], d, hd, hc, by group⟩

namespace TowerInjectivity
variable {a : M (Option I)} {β : G (M (Option I)) → G (M (Option I))}

theorem Hy.one (h : Hy a β) : β 1 = 1 := by
  have := h.mul 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem Hy.inv (h : Hy a β) {g} (hg : g ∈ ProfiniteFundamentalGroup a) : β g⁻¹ = (β g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← h.mul _ (inv_mem hg) _ hg, inv_mul_cancel, h.one]

theorem Hy.gen (h : Hy a β) {H : Type} [Group H] [TopologicalSpace H] [T2Space H]
    (u v : G (M (Option I)) →ₜ* H) {S : Set (G (M (Option I)))} (hS : ∀ s ∈ S, s ∈ ProfiniteFundamentalGroup a ∧ u (β s) = v s) :
    ∀ g ∈ (Subgroup.closure S).topologicalClosure, u (β g) = v g := by
  let K : Subgroup (G (M (Option I))) :=
    { carrier := {g | g ∈ ProfiniteFundamentalGroup a ∧ u (β g) = v g}
      one_mem' := ⟨one_mem _, by rw [h.one, map_one, map_one]⟩
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [h.mul _ hx.1 _ hy.1, map_mul, map_mul, hx.2, hy.2]⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by rw [h.inv hx.1, map_inv, map_inv, hx.2]⟩ }
  have hc : IsClosed (K : Set (G (M (Option I)))) :=
    (ProfiniteFundamentalGroup.closed a).isClosed_eq (u.continuous.comp_continuousOn h.cont) v.continuous.continuousOn
  intro g hg
  exact (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le K).2 hS) hc hg).2

theorem Hy.conj (h : Hy a β) {p} (hp : p ∈ ProfiniteFundamentalGroup a) (h1 : profinitePathMap (fg .some) p = 1) :
    Hy a fun g => p⁻¹ * β g * p where
  maps := fun g hg => mul_mem (mul_mem (inv_mem hp) (h.maps hg)) hp
  cont := (continuousOn_const.mul h.cont).mul continuousOn_const
  mul := fun g hg k hk => by rw [h.mul g hg k hk]; group
  bel := fun g hg => by rw [map_mul, map_mul, map_inv, h1, h.bel g hg]; group
  cuspCondition₂ := fun i g hg => by
    obtain ⟨c, hc, e⟩ := h.cuspCondition₂ i g hg
    exact ⟨p⁻¹ * c, mul_mem (inv_mem hp) hc, by rw [e]; group⟩

theorem Hy.pre (B : Base) [Finite I] (h : Hy a β) {i x} (hx : IsClusterTwist {none, some i} a x) :
    ∃ p ∈ ProfiniteFundamentalGroup a, profinitePathMap (fg .some) p = 1 ∧ ∀ d ∈ ProfiniteFundamentalGroup a, Commute d x → ∃ n, β d = p * (zp x n * d) * p⁻¹ := by
  obtain ⟨c, hc, e⟩ := h.cuspCondition₂ i x hx
  obtain ⟨p, hp, h1, d0, -, hd0, rfl⟩ := hx.split B hc
  have e' : β x = p * x * p⁻¹ := by
    rw [e]; calc _ = p * (d0 * x * d0⁻¹) * p⁻¹ := by group
      _ = _ := by rw [hd0.eq]; group
  refine ⟨p, hp, h1, fun d hd hdx => ?_⟩
  have c1 : β d * β x = β x * β d := by rw [← h.mul _ hd _ hx.mem, ← h.mul _ hx.mem _ hd, hdx.eq]
  have c2 : Commute (p⁻¹ * β d * p) x := by
    rw [e'] at c1
    calc p⁻¹ * β d * p * x = p⁻¹ * (β d * (p * x * p⁻¹)) * p := by group
      _ = _ := by rw [c1]; group
  obtain ⟨n, hn⟩ := (B.cx I i a x hx).2.1 (p⁻¹ * β d * p * d⁻¹)
    (mul_mem (mul_mem (mul_mem (inv_mem hp) (h.maps hd)) hp) (inv_mem hd)) (c2.mul_left hdx.inv_left).eq
    (by simp only [map_mul, map_inv, h1, h.bel d hd]; group)
  exact ⟨n, by rw [← hn]; group⟩

theorem chi_conj (χ : G (M (Option I)) →ₜ* ProfiniteInt₃) (c g : G (M (Option I))) : χ (c * g * c⁻¹) = χ g := by
  rw [map_mul, map_mul, map_inv, (profiniteInt_commute (χ c) (χ g)).eq]; group

theorem i1_holds : I1 := by
  intro B wn st I _ h3 a β h i x hx
  have nt : Nontrivial I := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨χ, hχ⟩ := wn I i
  obtain ⟨c, T, hc, -, -, hg⟩ := st I h3 a
  obtain ⟨k, hk⟩ := exists_ne i
  obtain ⟨p', hp', -, H'⟩ := h.pre B (hc k)
  have key : ∀ g ∈ ProfiniteFundamentalGroup a, χ (β g) = χ g := by
    intro g hg'
    obtain ⟨q, hq, q1, d, hd, hdc, rfl⟩ := (hc k).split B hg'
    obtain ⟨n, hn⟩ := H' d hd hdc
    have : χ (β q) = χ q := h.gen χ χ (by
      rintro _ ⟨l, rfl⟩
      obtain ⟨u, -, e⟩ := h.cuspCondition₂ l _ (hc l)
      exact ⟨(hc l).mem, by rw [e, chi_conj]⟩) q (hg q hq q1)
    rw [h.mul q hq d hd, map_mul, map_mul, this, hn, chi_conj, map_mul, map_profinitePow, (hχ _ _ _ (hc k)).2 hk, one_profinitePow,
      one_mul]
  obtain ⟨p, hp, p1, H⟩ := h.pre B hx
  refine ⟨p, hp, p1, fun d hd hdx => ?_⟩
  obtain ⟨n, hn⟩ := H d hd hdx
  have := key d hd
  rw [hn, chi_conj, map_mul, map_profinitePow, (hχ _ _ _ hx).1 rfl, mul_eq_right] at this
  have n1 : n = 1 := (generator_profinitePow n).symm.trans this
  rw [hn, n1, profinitePow_one, one_mul]
end TowerInjectivity
end PadicSections.GrothendieckTeichmullerTheory
