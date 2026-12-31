import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.Boundedness.ShapiroMayerVietoris
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.Boundedness.GroupExtension
import Gln.ArtinConjecture.AllFields.Chains.Basic
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.SphereSpectrum.SmithTheory.Bd
open Ch
open ArtinSoluble.Z.K hiding cob
variable {p : ℕ} [hp : Fact p.Prime] {R Γ₀ Γ I Z Ω Q Y : Type} [CommRing R] [Group Γ₀] [Group Γ] [MulAction Γ I] [TopologicalSpace Z]
  [MulAction Γ Z] [MulAction Γ Ω] [MulAction Γ Q] [AddCommGroup Y] [Module R Y] (pt : Ω → Q → Z) (𝒮 : Submodule R (Ω → Q → R))

def mv : Representation R Γ (Ω → Q → R) where
  toFun γ := ⟨⟨fun f a q => f (γ⁻¹ • a) (γ⁻¹ • q), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_smul]

theorem mv_apply (γ : Γ) (f : Ω → Q → R) (a q) : mv γ f a q = f (γ⁻¹ • a) (γ⁻¹ • q) := rfl

def cutFn (U : Set Z) : Module.End R (Ω → Q → R) := LinearMap.mulLeft R fun a q => U.indicator 1 (pt a q)

theorem cutFn_apply (U) (f : Ω → Q → R) (a q) : cutFn pt U f a q = if pt a q ∈ U then f a q else 0 := by simp [cutFn, Set.indicator_apply]

variable (Γ) in
structure IsSec : Prop where
  eqv : ∀ (γ : Γ) a q, γ • pt a q = pt (γ • a) (γ • q)
  mv_mem : ∀ γ : Γ, ∀ f ∈ 𝒮, mv γ f ∈ 𝒮
  cut_mem : ∀ {U}, IsClopen U → ∀ f ∈ 𝒮, cutFn pt U f ∈ 𝒮
  compact : ∀ f ∈ 𝒮, ∃ W, IsCompact W ∧ ∀ a q, f a q ≠ 0 → pt a q ∈ W

namespace IsSec
variable {pt 𝒮} (h : IsSec Γ pt 𝒮) {δ : Γ →* Multiplicative (ZMod p)} {P : Set (Set Z)} {b b' : ℕ}
include h

theorem mv_cut (γ : Γ) (U) (f : Ω → Q → R) : mv γ (cutFn pt U f) = cutFn pt (γ • U) (mv γ f) := by
  ext; simp [mv_apply, cutFn_apply, Set.mem_smul_set_iff_inv_smul_mem, h.eqv]

def cut (U : Set Z) : Module.End R 𝒮 := if u : IsClopen U then (cutFn pt U).restrict (h.cut_mem u) else 0

theorem coe_cut {U} (u : IsClopen U) (f) : (h.cut U f).1 = cutFn pt U f.1 := by simp [cut, u]

def rep : Representation R Γ 𝒮 := (mv (Γ := Γ)).subrepresentation 𝒮 h.mv_mem

theorem coe_rep (γ f) : (h.rep γ f).1 = mv γ f.1 := rfl

theorem exists_cut (T : Tile I δ P b) (τ : Representation R Γ Y) [DistribMulAction Γ (𝒮 →ₗ[R] Y)]
    (act : ∀ (γ : Γ) (x : 𝒮 →ₗ[R] Y) f, (γ • x) (h.rep γ f) = τ γ (x f)) :
    ∃ C : Cut Γ (𝒮 →ₗ[R] Y) Z, IsProd C P ∧ ∀ U x f, C.cut U x f = x (h.cut U f) := by
  have := T.cont
  have fin (f : 𝒮) : ∃ F : Finset P, (∀ W ∉ F, h.cut W.1 f = 0) ∧ ∑ W ∈ F, h.cut W.1 f = f := by
    obtain ⟨K, cp, le⟩ := h.compact f f.2
    obtain ⟨F, cov⟩ := cp.elim_finite_subcover (fun W : P => W.1) (fun W => (T.clopen _ W.2).2) fun z _ => by simpa using (T.part z).exists
    have key (a q) : f.1 a q = 0 ∨ ∃ V ∈ F, ∀ W : P, pt a q ∈ W.1 ↔ V = W := (em _).imp_right fun n => by
      obtain ⟨V, m, k⟩ := Set.mem_iUnion₂.1 (cov (le a q n))
      exact ⟨V, m, fun W => ⟨fun m => Subtype.ext ((T.part _).unique ⟨V.2, k⟩ ⟨W.2, m⟩), (· ▸ k)⟩⟩
    have c (W : P) := h.coe_cut (T.clopen _ W.2)
    refine ⟨F, fun W n => ?_, ?_⟩ <;> ext a q <;> obtain k | ⟨V, m, k⟩ := key a q <;> simp [c, cutFn_apply, k] <;> grind
  refine ⟨⟨fun U => (LinearMap.lcomp R Y (h.cut U)).toAddMonoidHom, fun u v x => LinearMap.ext fun f => congrArg x ?_,
    fun u v dj x => LinearMap.ext fun f => (congrArg x ?_).trans (map_add x _ _), fun {U} u γ x => LinearMap.ext ?_⟩, ⟨fun x => ?_, fun x y e => ?_⟩, fun _ _ _ => rfl⟩
  · ext; simp [h.coe_cut, u, v, u.inter v, cutFn_apply]; grind
  · have := Set.disjoint_left.1 dj
    ext; simp [h.coe_cut, u, v, u.union v, cutFn_apply]; grind
  · refine (h.rep.apply_bijective γ).2.forall.2 fun f => (act ..).trans ((act γ x (h.cut U f)).symm.trans (congrArg (γ • x : 𝒮 →ₗ[R] Y) (Subtype.ext ?_)))
    simp only [coe_rep, h.coe_cut u, h.coe_cut (clopen_smul u γ), h.mv_cut]
  · have fs (f) : Function.HasFiniteSupport fun W : P => x W (h.cut W f) := by
      obtain ⟨F, z, -⟩ := fin f
      exact F.finite_toSet.subset (Function.support_subset_iff'.2 fun W n => by rw [z W n, map_zero])
    refine ⟨⟨⟨fun f => ∑ᶠ W : P, x W (h.cut W f), fun f g => ?_⟩, fun r f => ?_⟩, fun V m => LinearMap.ext fun f =>
      (finsum_eq_single (fun W : P => x W (h.cut W (h.cut V f))) ⟨V, m⟩ fun W ne => (congrArg _ ?_).trans (map_zero _)).trans (congrArg (x V) ?_)⟩
    · simpa only [map_add] using finsum_add_distrib (fs f) (fs g)
    · simpa only [map_smul, RingHom.id_apply] using (smul_finsum' r (fs f)).symm
    · ext; simp [h.coe_cut, T.clopen _ m, T.clopen _ W.2, cutFn_apply]
      exact fun a b => (ne (Subtype.ext ((T.part _).unique ⟨W.2, a⟩ ⟨m, b⟩))).elim
    · ext; simp +contextual [h.coe_cut, T.clopen _ m, cutFn_apply]
  · ext f
    obtain ⟨F, -, s⟩ := fin f
    rw [← s, map_sum, map_sum]
    exact Finset.sum_congr rfl fun W _ => LinearMap.congr_fun (e W W.2) f

theorem bdd (char : (p : R) = 0) {φ : Γ₀ →* Γ₀} (E : Ext p Γ φ) (T : Tile I E.δ P b') {𝒰} (th : Thin p Γ P 𝒰 b) {Φ : Sys R Γ₀ I (Ω → Q → R)} (v : Φ.Valid)
    (act : ∀ γ i, E.ι γ • i = Φ.act γ i) (ρ : ∀ γ f, mv (E.ι γ) f = Φ.ρ γ f)
    (sub : ∀ s, s ≠ [] → ∀ f, f ∈ Φ.sub s ↔ f ∈ 𝒮 ∧ ∀ a q, f a q ≠ 0 → pt a q ∈ 𝒰 s) (null : ∀ s, ∀ f ∈ Φ.null s, f = 0)
    {π u} (hπ : ∀ i, E.g • i = π i) (hu : ∀ f, mv E.g f = u f) : Bdd (Φ.map Φ π u) b := by
  obtain rfl := funext hπ; obtain rfl := funext hu
  have act' (γ) := (funext (act γ)).symm
  have im : Φ.IsMap Φ φ (E.g • ·) (mv E.g) := ⟨fun γ i => by simp only [← act, ← mul_smul, E.conj], fun _ _ => ⟨by simp, by simp⟩,
    fun γ _ _ f _ => by simp only [← ρ, ← Module.End.mul_apply, ← map_mul, E.conj], fun s ne f m => by
      rw [sub _ (by simpa)] at m ⊢
      exact ⟨h.mv_mem _ _ m.1, fun a q n => by rw [th.eqv _ ne, Set.mem_smul_set_iff_inv_smul_mem, h.eqv]; exact m.2 _ _ n⟩,
    fun s _ f _ m => by simp [null s f m]⟩
  refine bdd_of_cocycles v.isDifferentialGraded₂ (im.isHom v v) fun n le Y _ _ τ F su eqv cl => ?_
  have hg (s f) (m : f ∈ Φ.sub s) : F (Φ.of (s.map (E.g • ·)) (mv E.g f)) = τ (F (Φ.of s f)) := by rw [← eqv]; exact congrArg F (im.map_of m).symm
  obtain ⟨t, ht⟩ := exists_cyc (p := p) (c := τ) (by
    refine (LinearMap.cancel_right su).1 (Sys.hom_ext fun s ne f m => ?_)
    suffices ∀ k, (τ ^ k) (F (Φ.of s f)) = F (Φ.of (s.map (E.g ^ k • ·)) (mv (E.g ^ k) f)) by simpa [E.pow] using this p
    intro k
    induction k generalizing s f with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, ← hg s f m, ih _ (by simpa) _ (im.sub s ne f m)]
      simp [pow_succ, mul_smul, Function.comp_def])
  obtain ⟨_, smul⟩ : ∃ _ : DistribMulAction Γ (𝒮 →ₗ[R] Y), ∀ (γ : Γ) (x : 𝒮 →ₗ[R] Y) f, (γ • x) (h.rep γ f) = t.comp E.δ γ (x f) :=
    ⟨.compHom _ (h.rep.linHom (t.comp E.δ)), fun γ x f => congrArg (fun f => t.comp E.δ γ (x f)) (h.rep.inv_self_apply γ f)⟩
  obtain ⟨C, pr, cut⟩ := h.exists_cut T _ smul
  have mem {s} (ne : s ≠ []) (f) : (h.cut (𝒰 s) f).1 ∈ Φ.sub s := (sub s ne _).2 ⟨SetLike.coe_mem _, by simp +contextual [h.coe_cut (th.clopen ne), cutFn_apply]⟩
  have fix {s} (ne : s ≠ []) (f : 𝒮) (m : f.1 ∈ Φ.sub s) : h.cut (𝒰 s) f = f := by
    have := ((sub s ne _).1 m).2
    ext; simp [h.coe_cut (th.clopen ne), cutFn_apply]; grind
  obtain ⟨c, hc⟩ : ∃ c : List I → 𝒮 →ₗ[R] Y, ∀ s f, c s f = F (Φ.of s (h.cut (𝒰 s) f)) :=
    ⟨fun s => if ne : s = [] then 0 else F ∘ₗ (Φ.isCo_of.lin s).lm ∘ₗ (𝒮.subtype ∘ₗ h.cut (𝒰 s)).codRestrict _ (mem ne), fun s f => by
      beta_reduce; split_ifs with k; exacts [by simp [k], rfl]⟩
  have char : ∀ x : 𝒮 →ₗ[R] Y, p • x = 0 := fun x => by rw [← Nat.cast_smul_eq_nsmul R, char, zero_smul]
  obtain ⟨e, he, sol⟩ := th.good _ C pr char n le c ⟨by simp, fun γ _ => by
    have key (γ : Γ) (k : ∀ s f, f ∈ Φ.sub s → F (Φ.of (s.map (γ • ·)) (mv γ f)) = t.comp E.δ γ (F (Φ.of s f))) (s : List I) (ne : s ≠ []) :
        c (s.map (γ • ·)) = γ • c s := LinearMap.ext ((h.rep.apply_bijective γ).2.forall.2 fun f => by
      rw [smul, hc, hc, ← k _ _ (mem ne f), h.coe_cut (th.clopen ne), h.coe_cut (th.clopen (by simpa)), h.mv_cut, th.eqv γ ne, coe_rep])
    refine E.ind (fun γ => ∀ s, s ≠ [] → c (s.map (γ • ·)) = γ • c s) (fun γ => key _ fun s f m => ?_) (key _ (by simpa [E.gen, ht] using hg)) (fun a b u w s ne => ?_) γ
    · simp [act, ρ, Φ.isCo_of.inv γ s f m (v.sub_act γ s f m)]
    · rw [mul_smul, ← w s ne, ← u _ (by simpa)]; simp [mul_smul, Function.comp_def]⟩ fun s l => LinearMap.ext fun f => by
    have m := mem (List.ne_nil_of_length_eq_add_one l) f
    rw [cut, LinearMap.zero_apply, ← cl (Φ.of s (h.cut (𝒰 s) f)), v.d_of m, map_cob F]
    refine (map_cob (LinearMap.applyₗ (R := R) (h.cut (𝒰 s) f)) c s).trans (cob_congr fun u le _ => (hc _ _).trans ?_)
    obtain rfl | ne := eq_or_ne u []
    · simp
    · rw [fix ne _ (v.sub_anti ne le m)]
  obtain ⟨η, nil, hη⟩ : ∃ η : List I → (Ω → Q → R) → Y, (∀ f, η [] f = 0) ∧ ∀ {s}, s ≠ [] → ∀ f : 𝒮, η s f = e s f :=
    ⟨fun s f => if k : s ≠ [] ∧ f ∈ 𝒮 then e s ⟨f, k.2⟩ else 0, by simp, by simp +contextual⟩
  have up {s f} (ne : s ≠ []) (m : f ∈ Φ.sub s) : ∃ g : 𝒮, g.1 = f := ⟨⟨f, ((sub s ne f).1 m).1⟩, rfl⟩
  have ηe (γ : Γ) (s f) (m : f ∈ Φ.sub s) : η (s.map (γ • ·)) (mv γ f) = t.comp E.δ γ (η s f) := by
    obtain rfl | ne := eq_or_ne s []
    · simp [nil]
    obtain ⟨f, rfl⟩ := up ne m
    rw [← h.coe_rep, hη ne, hη (by simpa), he.eqv γ trivial s ne, smul]
  have lin (s) : LinOn (Φ.sub s) (η s) := by
    obtain rfl | ne := eq_or_ne s []
    · constructor <;> simp [nil]
    refine ⟨fun f m g k => ?_, fun r f m => ?_⟩ <;> obtain ⟨f, rfl⟩ := up ne m
    · obtain ⟨g, rfl⟩ := up ne k
      simp only [← Submodule.coe_add, hη ne, map_add]
    · simp only [← Submodule.coe_smul, hη ne, map_smul]
  have co : Φ.IsCo η := ⟨nil, lin, fun s f _ m => null s f m ▸ (lin s).zero, fun γ s f m _ => by simpa [act, ρ] using ηe (E.ι γ) s f m⟩
  refine ⟨Φ.desc η, LinearMap.congr_fun (Sys.hom_ext (f := Φ.desc η ∘ₗ Φ.map Φ (E.g • ·) (mv E.g)) (g := τ ∘ₗ Φ.desc η) fun s ne f m => ?_),
    fun x m => sub_eq_zero.1 (Sys.mem_of_deg (Φ.desc η ∘ₗ Φ.D - F) (S := ⊥) (fun s f m l => ?_) m)⟩
  · simp [im.map_of m, co.desc_of m, co.desc_of (im.sub s ne f m), ηe _ s f m, E.gen, ht]
  replace l : s.length = n + 2 := by omega
  have ne := List.ne_nil_of_length_eq_add_one l
  obtain ⟨f, rfl⟩ := up ne m
  have := LinearMap.congr_fun (AddMonoidHom.mem_ker.1 (sol s l)) f
  simp only [cut, LinearMap.sub_apply, hc, fix ne f m, LinearMap.zero_apply, sub_eq_zero] at this
  refine sub_eq_zero.2 ((co.desc_d v m).trans ?_)
  exact (cob_congr fun u _ k => hη (by rintro rfl; simp [l] at k) f).trans (this.trans (map_cob (LinearMap.applyₗ (R := R) f) e s)).symm

end ArtinAllFields.SphereSpectrum.SmithTheory.Bd.IsSec
