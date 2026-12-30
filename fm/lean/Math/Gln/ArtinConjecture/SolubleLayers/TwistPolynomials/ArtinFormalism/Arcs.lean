import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism.DualGroup
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main

namespace ArtinSoluble.G
open R Function
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' : LimitField p} {ι ι' σ : Type} [Fintype σ]
  {χ : C.UnitValuedFunctions} {η : σ → C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {π : ι' → ι} {v : Place p} {S T : Set (Place p)}
open Iwasawa System IsLocalRing Char

theorem Artin.exists_cl (x : Cl L.toSubgroup S) : ∃ g ∈ L, cl L.toSubgroup S g = x := by
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ x
  exact ⟨g, g.2, by simp⟩

set_option maxHeartbeats 800000 in
theorem Ctx.Dual.exists_twists (h : C.Dual L L' η) {f} (hf : C.IsPoint L false S χ f) (un : ∀ v ∉ S, v.Unram L L') :
    ∃ (R : Subalgebra C.X.Λ C.O) (_ : C.Small R) (g : Iwasawa R (Cl L.toSubgroup S) →+* R) (ψ : σ → Cl L.toSubgroup S →* Rˣ) (b : σ → Bool),
      (∀ s, b s = true → L = D.K) ∧ (∀ a, g (algebraMap R _ a) = a) ∧ (∀ x, (g (of _ x) : C.O) = f (of _ x)) ∧
      (∀ s, ∀ x ∈ L, (((ψ s (cl L.toSubgroup S x) : R) : C.O)) = (cond (b s) (η s * C.om) (η s)) x) ∧
      ∀ T (k : S ⊆ T), IsLevel L T → ∃ tw : σ → Iwasawa C.X.Λ (Cl L.toSubgroup T) →+* Iwasawa R (Cl L.toSubgroup T),
        (∀ s a, tw s (algebraMap C.X.Λ _ a) = algebraMap R _ (algebraMap _ R a)) ∧
        (∀ s x, tw s (of _ x) = algebraMap R _ (ψ s (Cl.map le_rfl k x) : R) * of _ x) ∧ ∀ e,
        Associated (mapCoeff _ (algebraMap C.X.Λ R) (push C.X.Λ (Cl.map (K := L.toSubgroup) (L := L'.toSubgroup) h.le (subset_refl T))
          (C.I.Θ e false L' T))) (∏ s, tw s (C.I.Θ e (b s) L T)) := by
  have := System.zpFinite hf.level
  obtain ⟨R₀, h₀, m₀⟩ := hf.small
  have ex : ∀ R, C.Small R → R₀ ≤ R → ∃ g : Iwasawa R (Cl L.toSubgroup S) →+* R,
      (∀ a, g (algebraMap R _ a) = a) ∧ ∀ x, (g (of _ x) : C.O) = f (of _ x) := fun R hR le => by
    have := C.cnl hR
    obtain ⟨g, h1, h2⟩ := exists_ringHom (.id R) (maximalIdeal R) (p_nonunit hR)
      ((f.codRestrict R fun x => le (m₀ x)).toMonoidHom.comp (of _)) (Char.of_sub_one hR (f.codRestrict R fun x => le (m₀ x)))
    exact ⟨g, h1, fun x => congrArg Subtype.val (h2 x)⟩
  rcases h.degree with ⟨rfl, rfl⟩ | ⟨n, hn⟩
  · obtain ⟨g, h1, h2⟩ := ex R₀ h₀ le_rfl
    obtain ⟨b, hb⟩ := h.exists_bool
    refine ⟨R₀, h₀, g, 1, b, fun _ _ => rfl, h1, h2, fun s x hx => by rw [hb s x hx]; rfl, fun T k hT =>
      ⟨fun _ => mapCoeff _ (algebraMap _ R₀), fun _ _ => mapCoeff_algebraMap .., fun _ _ => by simp, fun e => ?_⟩⟩
    rw [← map_prod, b.prod_comp fun b => C.I.Θ e b D.K T, Fintype.prod_bool, C.I.Θ_K, C.I.Θ_K, mul_comm]
    have := C.I.laws.Z2 e T ⟨hT, hf.R_subset.trans k⟩
    rw [← C.I.Θ_layer e ⊤ Setting.Layer.safe_top] at this
    exact this.map _
  have pw : ∀ s, ∀ g ∈ L, η s g ^ p ^ n = 1 := fun s g hg => by
    obtain ⟨m, hm⟩ := Subgroup.index_dvd_of_le (H := L'.toSubgroup.subgroupOf L) (K := (h.toHom s).ker) fun x hx => h.triv s x hx
    have : η s g ^ _ = 1 := (map_pow _ _ _).symm.trans ((h.toHom s).ker.pow_index_mem ⟨g, hg⟩)
    rw [← hn, Subgroup.relIndex, hm, pow_mul, this, one_pow]
  have lev : ∀ s, Lev L (η s) S := fun s =>
    let ⟨_, a, b⟩ := isChar_iff.1 (Ctx.isChar_of_finite (le_K h.lower) (h.mul s) (h.triv s) (pw s))
    b.of_unr a hf.level.1 fun v hv g a b => h.triv s g (un v hv ⟨a, b⟩)
  choose φ _ hφ using lev
  obtain ⟨R₁, h₁, m₁⟩ := HasSmallOneUnitValues.of_pow (V := C.toValues) (u := uncurry fun s x => φ s x) (k := n) fun ⟨s, x⟩ => by
    obtain ⟨x, hx, rfl⟩ := Artin.exists_cl x
    exact (congrArg (· ^ p ^ n) (hφ s x hx)).trans (pw s x hx)
  obtain ⟨R, hR, l₀, l₁⟩ := C.directed h₀ h₁
  have := C.cnl hR
  obtain ⟨g, h1, h2⟩ := ex R hR l₀
  choose ψ h3 h4 using fun s => Char.exists_lift hR (.id _) (.id R) R.val.toRingHom Subtype.val_injective (fun _ => rfl)
    ((Units.coeHom _).comp (φ s)) fun x => ⟨_, ones_mono h₁ hR l₁ (m₁ (s, x)), rfl⟩
  have val : ∀ s, ∀ x ∈ L, ((ψ s (cl L.toSubgroup S x) : R) : C.O) = η s x := fun s x hx => (h4 s _).trans (congrArg Units.val (hφ s x hx))
  refine ⟨R, hR, g, ψ, fun _ => false, nofun, h1, h2, val, fun T k hT => ?_⟩
  have := System.zpFinite hT
  let ψ' s := (ψ s).comp (Cl.map (le_refl L.toSubgroup) k).toMonoidHom
  have val' : ∀ s, ∀ x ∈ L, ((ψ' s (cl L.toSubgroup T x) : R) : C.O) = η s x := fun s x hx => by rw [← val s x hx, ← System.map_cl k]; rfl
  have ct : ∀ s, AdicCont (maximalIdeal R) (ψ' s) := fun s => .of_sub_one_mem (p := p) (p_nonunit hR) fun _ => h3 s _
  refine ⟨fun s => (twist (maximalIdeal R) (p_nonunit hR) _ (ct s)).toAlgHom.toRingHom.comp (mapCoeff _ (algebraMap _ R)),
    fun s a => ?_, fun s x => ?_, fun e => .of_eq (C.I.artin e L L' h.le h.lower h.upper T hT (hf.R_subset.trans k) R _ _ (p_nonunit hR) σ ψ' ct
      (fun a b e => C.injective (congrArg Subtype.val e)) (fun s t e => h.inj s t fun x hx => Units.ext ?_) h.card
      fun s x hx => Units.ext (Subtype.ext ((val' s x (h.le hx)).trans (congrArg Units.val (h.triv s x hx)))))⟩
  · rw [RingHom.comp_apply, mapCoeff_algebraMap]; exact AlgHom.commutes ..
  · rw [RingHom.comp_apply, mapCoeff_of]; exact twist_of (maximalIdeal R) (p_nonunit hR) (ψ' s) (ct s) x
  · rw [← val' s x hx, e, val' t x hx]

theorem Ctx.Dual.exists_arcs (h : C.Dual L L' η) {f} (hf : C.IsPoint L false S χ f) (un : ∀ v ∉ S, v.Unram L L') :
    ∃ (b : σ → Bool) (fs : σ → _), (∀ s, C.IsPoint L (b s) S (χ * η s) (fs s)) ∧ ∀ T (k : S ⊆ T), IsLevel L T → ∀ e, ∃ u : C.Oˣ,
      ∀ (ι : Type) [Finite ι] (Q : ι → Marked p), IsFree L T Q → ∀ x y, ∃ (F : _) (Fs : σ → _) (U : _), IsArc Q f.toRingHom k F x y ∧
        (∀ s, IsArc Q (fs s).toRingHom k (Fs s) x y) ∧ PowerSeries.constantCoeff U = u.1 ∧
        F (push C.X.Λ (Cl.map (K := L.toSubgroup) (L := L'.toSubgroup) h.le (subset_refl T)) (C.I.Θ e false L' T)) * U =
          ∏ s, Fs s (C.I.Θ e (b s) L T) := by
  obtain ⟨R, hR, g, ψ, b, hb, g1, g2, hψ, H⟩ := h.exists_twists hf un
  have := C.cnl hR
  have : PComplete p R := .of_mem (maximalIdeal R) (p_nonunit hR)
  have ex : ∀ s, ∃ fs, C.IsPoint L (b s) S (χ * η s) fs ∧ ∀ x, fs (of _ x) = ((ψ s x : R) : C.O) * f (of _ x) := fun s => by
    obtain ⟨tw, t1, t2, -⟩ := H S subset_rfl hf.level
    have e : ∀ x, (g (tw s (of _ x)) : C.O) = ((ψ s x : R) : C.O) * f (of _ x) := fun x => by
      obtain ⟨x, hx, rfl⟩ := Artin.exists_cl x
      rw [t2, g.map_mul, g1, ← g2, System.map_cl]; rfl
    refine ⟨R.val.comp ⟨g.comp (tw s), fun a => (congrArg g (t1 s a)).trans (g1 _)⟩,
      ⟨hf.level, hf.R_subset, hb s, ⟨R, hR, fun _ => Subtype.prop _⟩, fun x hx => (e _).trans ?_⟩, e⟩
    rw [hψ s x hx, hf.eq x hx]
    cases b s <;> simp <;> ring
  choose fs hfs efs using ex
  refine ⟨b, fs, hfs, fun T k hT e => ?_⟩
  have := System.zpFinite hT
  obtain ⟨tw, t1, t2, t3⟩ := H T k hT
  obtain ⟨U, hU⟩ := t3 e
  refine ⟨Units.map ((R.val.toRingHom.comp g).comp (System.lower L.toSubgroup R k).toRingHom).toMonoidHom U, fun ι _ Q hQ x y => ?_⟩
  obtain ⟨F, hF, -⟩ := hQ.exists_arc hT k (R.val.toRingHom.comp g) x y
  have arc : ∀ (t : Iwasawa C.X.Λ (Cl L.toSubgroup T) →+* Iwasawa R (Cl L.toSubgroup T)) (ψ : Cl L.toSubgroup S → R)
      (f' : Iwasawa C.X.Λ (Cl L.toSubgroup S) →ₐ[C.X.Λ] C.O), (∃ R, C.Small R ∧ ∀ x, f' x ∈ R) →
      (∀ a, t (algebraMap C.X.Λ _ a) = algebraMap R _ (algebraMap _ R a)) → (∀ x, t (of _ x) = algebraMap R _ (ψ (Cl.map le_rfl k x)) * of _ x) →
      (∀ x, f' (of _ x) = (ψ x : C.O) * f (of _ x)) → IsArc Q f'.toRingHom k (F.comp t) x y := fun t ψ f' sm t1 t2 e => by
    have al : ∀ a, g (System.lower L.toSubgroup R k (t (algebraMap C.X.Λ _ a))) = algebraMap _ R a := fun a => by rw [t1, AlgHom.commutes, g1]
    have := Char.algHom_ext (V := C.toValues) (f := R.val.comp ⟨g.comp ((System.lower L.toSubgroup R k).toRingHom.comp t), al⟩)
      (f' := f'.comp (System.lower L.toSubgroup _ k)) ⟨R, hR, fun _ => Subtype.prop _⟩ (sm.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩)
      fun x => by simp [t2, g1, g2, e]
    refine ⟨fun r => (hF.const _).trans (DFunLike.congr_fun this r), fun a => ?_, fun i => ?_, fun i => ?_⟩
    · simp [t1, hF.alg, g1]
    · simp [t2, hF.alg, hF.tau, g1, g2, e, mul_assoc]
    · simp [t2, hF.alg, hF.phi, g1, g2, e, mul_assoc]
  exact ⟨_, _, F U, arc (mapCoeff _ (algebraMap _ R)) 1 f hf.small (fun _ => mapCoeff_algebraMap ..) (by simp) (by simp),
    fun s => arc (tw s) (ψ s ·) _ (hfs s).small (t1 s) (t2 s) (efs s), hF.const _,
    (F.map_mul ..).symm.trans ((congrArg F hU).trans (map_prod ..))⟩

end ArtinSoluble.G
