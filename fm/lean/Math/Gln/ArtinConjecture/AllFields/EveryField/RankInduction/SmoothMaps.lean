import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Smoothness.Flat
namespace ArtinAllFields.EF
open IsLocalRing ArtinSoluble.CA Ideal.Quotient
variable {O ρ σ τ B : Type} [CommRing O] [CommRing B] [Algebra O B] {f : Ser O σ →ₐ[O] Ser O τ} {𝔠 𝔠' : Ideal (Ser O σ)}
  {I I' 𝔭 𝔮 : Ideal (Ser O τ)}

namespace Smo
variable {C : Type} [CommRing C] [Algebra O C] {f : B →ₐ[O] Ser O τ} {𝔠 : Ideal B} {g : B →ₐ[O] C}
theorem sat_cancel {𝔭 : Ideal B} [pr : 𝔭.IsPrime] {u r} (hu : u ∉ 𝔭) (m : u * r ∈ sat 𝔠 𝔭) : r ∈ sat 𝔠 𝔭 :=
  let ⟨v, hv, m⟩ := sat_iff.1 m; sat_iff.2 ⟨v * u, pr.mul_notMem hv hu, by rwa [mul_assoc]⟩
theorem isCompleteNoetherianLocal_quotient_of_le {J 𝔭 : Ideal B} [IsCNL (B ⧸ 𝔠)] (l : 𝔠 ≤ J) (l' : J ≤ 𝔭) (q : 𝔭.IsPrime) : IsCNL (B ⧸ J) :=
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top q.ne_top l'); isCNL_of_surjective_of_nontrivial _ (factor_surjective l)
theorem map_quot (l : 𝔠 ≤ I.comap f) (J : Ideal B) : (J.map (Ideal.Quotient.mk 𝔠)).map (Ideal.quotientMap I f.toRingHom l) = (J.map f).map (Ideal.Quotient.mk I) := by
  rw [Ideal.map_map, Ideal.quotientMap_comp_mk (f := f.toRingHom) l, ← Ideal.map_map]; rfl
theorem codim_quot (I J 𝔭 : Ideal B) : codim (J.map (Ideal.Quotient.mk I)) (𝔭.map (Ideal.Quotient.mk I)) = codim (I ⊔ J) 𝔭 := by
  rw [codim, ← RingEquiv.height_map (DoubleQuot.quotQuotEquivQuotSup I J), ← Ideal.map_coe (DoubleQuot.quotQuotEquivQuotSup I J), Ideal.map_map, Ideal.map_map]; rfl
theorem of_mem_tan {d} (h : d ∈ Tan g 𝔠) (φ : B ⧸ 𝔠 →+* C) (e : ∀ x, φ (Ideal.Quotient.mk 𝔠 x) = g x) : ∃ δ, Der φ δ ∧ ∀ x, δ (Ideal.Quotient.mk 𝔠 x) = d x :=
  Der.desc (ψ := g.toRingHom) ⟨d.map_add, h.1⟩ _ mk_surjective e fun x z => h.2 x (eq_zero_iff_mem.1 z)
theorem Der.tan {δ} {s : Set B} (h : Der g.toRingHom δ) (o : ∀ a, δ (algebraMap O B a) = 0) (z : ∀ x ∈ s, δ x = 0) : ∃ d ∈ Tan g s, ∀ x, d x = δ x :=
  ⟨⟨⟨δ, h.add⟩, by simp [Algebra.smul_def, h.mul, o]⟩, ⟨h.mul, z⟩, fun _ => rfl⟩
theorem pres [IsCNL O] [IsCNL (Ser O τ ⧸ I)] (l : 𝔠 ≤ I.comap f) :
    ∃ (n : ℕ) (π : PS n (B ⧸ 𝔠) →+* Ser O τ ⧸ I), Function.Surjective π ∧ ∀ a, π (.C (Ideal.Quotient.mk 𝔠 a)) = Ideal.Quotient.mk I (f a) := by
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) mk_surjective
  obtain ⟨n, π, s, c⟩ := exists_pres (Ideal.quotientMap I f.toRingHom l) (mk_surjective.forall.2 fun r => ⟨Ideal.Quotient.mk 𝔠 (algebraMap O B (Ser.const O r)), by
    have := map_nonunit (Ideal.Quotient.mk I) _ (Ideal.span_le.2 (Set.range_subset_iff.2 Ser.X_mem) (Ser.sub_const_mem r))
    rwa [← f.commutes, map_sub] at this⟩)
  exact ⟨n, π, s, fun _ => c _⟩
theorem of_pres [IsCNL (B ⧸ 𝔠)] [IsCNL (Ser O τ ⧸ I)] (q : 𝔭.IsPrime) (m : I ≤ 𝔭) (l : 𝔠 ≤ I.comap f) {n} (π : PS n (B ⧸ 𝔠) →+* Ser O τ ⧸ I) (s : Function.Surjective π)
    (c : ∀ a, π (.C (Ideal.Quotient.mk 𝔠 a)) = Ideal.Quotient.mk I (f a))
    (h : ∀ l, Fn ((factor m).comp π) (RingHom.ker π) l → ∃ u ≠ 0, ∃ d, Der ((factor m).comp π) d ∧ (∀ a, d (.C a) = 0) ∧ ∀ x, π x = 0 → d x = u * l x) : SmoothAt f 𝔠 I 𝔭 :=
  have := isCompleteNoetherianLocal_quotient_of_le m le_rfl q; have := Ideal.isPrime_map_quotientMk_of_isPrime m
  ⟨‹_›, q, m, l, of_weak (factor_surjective m) (factor_ker m) π s (mk_surjective.forall.2 c) h⟩
end Smo

namespace SmoothAt
open Smo
section
variable [IsCNL O] {f : B →ₐ[O] Ser O τ} {𝔠 𝔠' : Ideal B} (h : SmoothAt f 𝔠 I 𝔭)
include h
theorem prime_map : (𝔭.map (Ideal.Quotient.mk I)).IsPrime := have := h.prime; Ideal.isPrime_map_quotientMk_of_isPrime h.mem
theorem isCompleteNoetherianLocal_quotient₄ : IsCNL (Ser O τ ⧸ I) := by
  obtain ⟨_, _, π, _, _, s, -⟩ := h.jac
  have := h.cnl
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top h.prime.ne_top h.mem)
  exact isCNL_of_surjective_of_nontrivial π s
theorem strong {D : Type} [CommRing D] [IsCNL D] (φ : Ser O τ ⧸ I →+* D) [IsLocalHom φ] (k : ∀ x, φ (Ideal.Quotient.mk I x) = 0 → x ∈ 𝔭) :
    ∃ u ≠ 0, Strong (Ideal.quotientMap I f.toRingHom h.le) φ u := by
  have := h.cnl; have := h.isCompleteNoetherianLocal_quotient₄; have := h.prime_map
  obtain ⟨u, hu, s⟩ := Smo.strong h.jac
  obtain ⟨u, rfl⟩ := mk_surjective u
  exact ⟨_, fun e => hu (Ideal.mem_map_of_mem _ (k u e)), s φ⟩
theorem strong' : ∃ u ≠ 0, Strong (Ideal.quotientMap I f.toRingHom h.le) (factor h.mem) u :=
  have := h.isCompleteNoetherianLocal_quotient₄; have := isCompleteNoetherianLocal_quotient_of_le h.mem le_rfl h.prime
  have := IsLocalHom.of_surjective _ (factor_surjective h.mem)
  h.strong _ fun _ => eq_zero_iff_mem.1
theorem isOpen : ∃ u ∉ 𝔭, ∀ 𝔮 : Ideal _, 𝔮.IsPrime → I ≤ 𝔮 → u ∉ 𝔮 → SmoothAt f 𝔠 I 𝔮 := by
  have := h.cnl; have := h.prime_map
  obtain ⟨a, c, π, e, d, s, hc, z, le, det⟩ := h.jac
  obtain ⟨v, hv, le⟩ := sat_fg le
  obtain ⟨u, q⟩ := mk_surjective (π v * π (Matrix.of fun i k => d i (e k)).det)
  refine ⟨u, fun m => this.mul_notMem hv det (q ▸ Ideal.mem_map_of_mem _ m), fun 𝔮 pr l hu => ?_⟩
  rw [← Ideal.mem_quotient_iff_mem l, q] at hu
  exact ⟨h.cnl, pr, l, h.le, a, c, π, e, d, s, hc, z, fun x m => Ideal.subset_span ⟨v, fun k => hu (Ideal.mul_mem_right _ _ k), le x m⟩, fun k => hu (Ideal.mul_mem_left _ _ k)⟩
theorem mono (q : 𝔮.IsPrime) (l : I ≤ 𝔮) (l' : 𝔮 ≤ 𝔭) : SmoothAt f 𝔠 I 𝔮 := let ⟨_, a, b⟩ := h.isOpen; b 𝔮 q l fun m => a (l' m)
theorem congr [IsNoetherianRing (Ser O τ ⧸ I')] (l : I ≤ sat I' 𝔭) (l' : I' ≤ sat I 𝔭) (c : 𝔠 ≤ I'.comap f) : SmoothAt f 𝔠 I' 𝔭 := by
  have := h.cnl; have := h.isCompleteNoetherianLocal_quotient₄; have pr := h.prime
  have mem := l'.trans (sat_le pr h.mem le_rfl)
  have := noeth_inf I I'
  have := Ser.isCompleteNoetherianLocal_series_quotient (I := I ⊓ I') (ne_top_of_le_ne_top pr.ne_top (inf_le_right.trans mem))
  have := isCompleteNoetherianLocal_quotient_of_le (inf_le_right (a := I)) mem pr
  obtain ⟨n, π, s, hc⟩ := pres (f := f) (I := I ⊓ I') (𝔠 := 𝔠) (le_inf h.le c)
  let φ := (factor (inf_le_right.trans mem)).comp π
  have den {J J' : Ideal (Ser O τ)} (a : I ⊓ I' ≤ J) (b : I ⊓ I' ≤ J') (l : J ≤ sat J' 𝔭) :
      ∃ v ∉ RingHom.ker φ, ∀ x ∈ RingHom.ker ((factor a).comp π), v * x ∈ RingHom.ker ((factor b).comp π) := sat_fg (pr := RingHom.ker_isPrime φ) fun x m => by
    obtain ⟨y, e⟩ := mk_surjective (π x)
    obtain ⟨u, hu, k⟩ := sat_iff.1 (l (x := y) (by simpa [← e, eq_zero_iff_mem] using m))
    obtain ⟨v, q⟩ := s (Ideal.Quotient.mk _ u)
    exact Ideal.subset_span ⟨v, by simpa [φ, q, eq_zero_iff_mem], by simpa [q, ← e] using eq_zero_iff_mem.2 k⟩
  obtain ⟨v, hv, mv⟩ := den inf_le_left inf_le_right l
  obtain ⟨w, hw, mw⟩ := den inf_le_right inf_le_left l'
  obtain ⟨u, hu, st⟩ := h.strong'
  have wk := fun l => Strong.weak (l := l) st MvPowerSeries.C ((factor inf_le_left).comp π) ((factor_surjective inf_le_left).comp s) (mk_surjective.forall.2 fun a => by simp [hc])
  refine of_pres pr mem c ((factor inf_le_right).comp π) ((factor_surjective inf_le_right).comp s) (by simp [hc]) ?_
  rw [← RingHom.comp_assoc, factor_comp] at wk ⊢
  intro t (ht : Fn φ _ t)
  obtain ⟨d, hd : Der φ d, dc, q⟩ := wk (fun x => t (v * x)) ⟨fun x a y b => by rw [mul_add, ht.add _ (mv x a) _ (mv y b)],
    fun x y b => by rw [mul_left_comm, ht.mul _ _ (mv y b)], fun x a => (mul_eq_zero.1 ((map_mul φ v x).symm.trans (ht.le _ (mv x a)))).resolve_left hv⟩
  refine ⟨u * φ v, mul_ne_zero hu hv, d, hd, dc, fun x m => mul_left_cancel₀ (a := φ w) hw ?_⟩
  have := q _ (mw x m)
  rw [hd.mul, ht.le x m, ← mul_assoc, ht.mul _ _ m, map_mul] at this
  linear_combination this
theorem sup (l : 𝔠' ≤ 𝔭.comap f) : SmoothAt f (𝔠 ⊔ 𝔠') (I ⊔ 𝔠'.map f) 𝔭 := by
  have := h.cnl; have := h.isCompleteNoetherianLocal_quotient₄
  have mem := sup_le h.mem (Ideal.map_le_iff_le_comap.2 l)
  have le : 𝔠 ⊔ 𝔠' ≤ (I ⊔ 𝔠'.map f).comap f := (sup_le_sup h.le Ideal.le_comap_map).trans (Ideal.le_comap_sup f)
  have := isCompleteNoetherianLocal_quotient_of_le le_sup_left mem h.prime
  have := isCompleteNoetherianLocal_quotient_of_le le_sup_left (le.trans (Ideal.comap_mono mem)) (h.prime.comap f)
  obtain ⟨n, π, s, hc⟩ := pres h.le
  let q := (factor (le_sup_left (b := 𝔠'.map f))).comp π
  have sq : Function.Surjective q := (factor_surjective le_sup_left).comp s
  obtain ⟨ρ, ρc, ρx⟩ := Smo.ev (Ideal.quotientMap _ f.toRingHom le) _ _ (Smo.X_mem sq)
  let β := MvPowerSeries.map (σ := Fin n) (factor (le_sup_left (a := 𝔠) (b := 𝔠')))
  have e : ∀ x, q x = ρ (β x) := ps_ext q (ρ.comp β) (Smo.X_mem sq) (mk_surjective.forall.2 (by simp [β, ρc, q, hc])) (by simp [β, ρx])
  have e' (x) : (factor mem).comp ρ (β x) = (factor h.mem).comp π x := by simp [← e, q]
  refine of_pres h.prime mem le ρ (sq.forall.2 fun x => ⟨_, (e x).symm⟩) (fun _ => ρc _) fun t ht => ?_
  obtain ⟨u, hu, st⟩ := h.strong'
  have k (x) (m : π x = 0) : ρ (β x) = 0 := by simp [← e, q, m]
  obtain ⟨d, hd, dc, dk⟩ := Strong.weak st MvPowerSeries.C π s (mk_surjective.forall.2 hc) (ht.comp β e' k)
  have F := ((ht.comp β e' (J := (RingHom.ker ρ).comap β) fun _ => id).smul u).sub hd
  have l1 : RingHom.ker π ≤ F.ker := fun x m => ⟨k x m, sub_eq_zero.2 (dk x m).symm⟩
  have l2 : I ⊔ 𝔠'.map f ≤ (F.ker.map π).comap (Ideal.Quotient.mk I) := sup_le (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)) <| Ideal.map_le_iff_le_comap.2 fun a m => by
    have z : β (.C (Ideal.Quotient.mk 𝔠 a)) = 0 := by simp [β, eq_zero_iff_mem.2 (Ideal.mem_sup_right m)]
    rw [Ideal.mem_comap, Ideal.mem_comap, ← hc]
    exact Ideal.mem_map_of_mem _ ⟨by simp [z], by simp [z, dc, ht.ker.zero_mem.2]⟩
  have key (x) (m : ρ (β x) = 0) : d x = u * t (β x) := by
    obtain ⟨y, hy⟩ := mk_surjective (π x)
    have := l2 (x := y) (by simpa [← e, q, ← hy, eq_zero_iff_mem] using m)
    rw [Ideal.mem_comap, hy, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ s, sup_of_le_left l1] at this
    exact (sub_eq_zero.1 this.2).symm
  have sβ : Function.Surjective β := map_surj (factor_surjective _)
  obtain ⟨D, hD, De⟩ := hd.desc β sβ e' fun x z => by rw [key x (by simp [z]), z, ht.ker.zero_mem.2, mul_zero]
  exact ⟨u, hu, D, hD, (factor_surjective le_sup_left).forall.2 fun a => by simpa [β, dc] using De (.C a), sβ.forall.2 fun x m => (De x).trans (key x m)⟩
theorem colon_le (a : B) {r} (hr : f a * r ∈ I) : r ∈ sat (I ⊔ (𝔠.colon {a}).map f) 𝔭 := by
  have := h.cnl; have := h.prime_map
  obtain ⟨v, hv, m⟩ := Smo.flat h.jac (a := Ideal.Quotient.mk 𝔠 a) (r := Ideal.Quotient.mk I r) (𝔞 := (𝔠.colon {a}).map (Ideal.Quotient.mk 𝔠))
    (mk_surjective.forall.2 fun x e => Ideal.mem_map_of_mem _ (Submodule.mem_colon_singleton.2 (by rwa [smul_eq_mul, ← eq_zero_iff_mem, map_mul, mul_comm]))) (eq_zero_iff_mem.2 hr)
  obtain ⟨v, rfl⟩ := mk_surjective v
  rw [map_quot, ← map_mul, Ideal.mem_quotient_iff_mem_sup, sup_comm] at m
  exact Ideal.subset_span ⟨v, fun k => hv (Ideal.mem_map_of_mem _ k), m⟩
theorem cancel {𝔞 : Ideal B} (l : 𝔠 ≤ 𝔠') {a r} (c : ∀ x, a * x ∈ 𝔠' → x ∈ 𝔞) (m : f a * r ∈ sat (I ⊔ 𝔠'.map f) 𝔭) : r ∈ sat (I ⊔ 𝔞.map f) 𝔭 := by
  have pr := h.prime
  have le : 𝔠' ≤ 𝔞 := fun x m => c x (Ideal.mul_mem_left _ _ m)
  by_cases k : 𝔠' ≤ 𝔭.comap f
  · obtain ⟨u, hu, m⟩ := sat_iff.1 m
    refine sat_cancel hu (sat_mono ?_ le_rfl ((h.sup k).colon_le a (r := u * r) (by rwa [mul_left_comm])))
    rw [sup_of_le_right l, sup_assoc, ← Ideal.map_sup]
    exact sup_le_sup_left (Ideal.map_mono (sup_le le fun x m => c x (by simpa [mul_comm] using m))) _
  · obtain ⟨x, a, b⟩ := Set.not_subset.1 k
    exact sat_iff.2 ⟨f x, b, Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem f (le a)))⟩
theorem comap_sat : (sat I 𝔭).comap f = sat 𝔠 (𝔭.comap f) := by
  have pr := h.prime
  ext a
  rw [Ideal.mem_comap, sat_iff, sat_iff]
  refine ⟨fun ⟨u, hu, m⟩ => by_contra fun n => hu ?_, fun ⟨u, hu, m⟩ => ⟨f u, hu, map_mul f u a ▸ h.le m⟩⟩
  exact sat_le pr (sup_le h.mem (Ideal.map_le_iff_le_comap.2 fun x m => by_contra fun k => n ⟨x, k, Submodule.mem_colon_singleton.1 m⟩)) le_rfl (h.colon_le a (mul_comm u _ ▸ m))
theorem goingDown (q : 𝔠'.IsPrime) (l : 𝔠 ≤ 𝔠') (l' : 𝔠' ≤ 𝔭.comap f) : ∃ 𝔮 : Ideal _, 𝔮.IsPrime ∧ I ≤ 𝔮 ∧ 𝔮 ≤ 𝔭 ∧ 𝔮.comap f = 𝔠' := by
  have pr := h.prime
  obtain ⟨𝔮, m, le⟩ := Ideal.exists_minimalPrimes_le (sat_le pr (h.sup l').mem le_rfl)
  have k := sup_le_iff.1 ((le_sat pr).trans m.1.2)
  refine ⟨𝔮, m.1.1, k.1, le, le_antisymm (fun a ha => by_contra fun n => ?_) (Ideal.map_le_iff_le_comap.1 k.2)⟩
  obtain ⟨r, a, b⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes m ha
  exact a (h.cancel l (fun x m => (q.mem_or_mem m).resolve_left n) b)
theorem codim_eq : codim I 𝔭 = codim 𝔠 (𝔭.comap f) + codim (I ⊔ (𝔭.comap f).map f) 𝔭 := by
  have := h.cnl; have := h.isCompleteNoetherianLocal_quotient₄; have := h.prime_map
  have e {𝔮} (l : I ≤ 𝔮) : (𝔮.map (Ideal.Quotient.mk I)).comap (Ideal.quotientMap I f.toRingHom h.le) = (𝔮.comap f).map (Ideal.Quotient.mk 𝔠) :=
    Ideal.ext (mk_surjective.forall.2 fun x => by rw [Ideal.mem_quotient_iff_mem (h.le.trans (Ideal.comap_mono l))]; exact Ideal.mem_quotient_iff_mem l)
  rw [codim, height_eq (f := Ideal.quotientMap I f.toRingHom h.le), e h.mem, map_quot]
  · rw [codim_quot]; rfl
  intro 𝔮 l q 𝔞 l' a
  obtain ⟨𝔯, r, r1, r2, r3⟩ := (h.mono (q.comap (Ideal.Quotient.mk I)) (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _))
    ((Ideal.comap_mono l).trans (Ideal.comap_map_mk h.mem).le)).goingDown (a.comap (Ideal.Quotient.mk 𝔠)) (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)) fun _ m => l' m
  exact ⟨_, Ideal.map_le_iff_le_comap.2 r2, Ideal.isPrime_map_quotientMk_of_isPrime r1, by rw [e r1, r3, Ideal.map_comap_of_surjective _ mk_surjective]⟩
theorem exists_tan : ∃ u ∉ 𝔭, ∀ {C : Type} [CommRing C] [Algebra O C] [IsCNL C] (g : Ser O τ →ₐ[O] C) [IsLocalHom g], I ≤ RingHom.ker g →
    ∀ d ∈ Tan (g.comp f) 𝔠, ∃ d' ∈ Tan g I, ∀ a, d' (f a) = g u * d a := by
  have := h.cnl; have := h.isCompleteNoetherianLocal_quotient₄; have := h.prime_map
  obtain ⟨u, hu, s⟩ := Smo.strong h.jac
  obtain ⟨u, rfl⟩ := mk_surjective u
  refine ⟨u, fun m => hu (Ideal.mem_map_of_mem _ m), ?_⟩
  intro C _ _ _ g _ k d hd
  let φ := Ideal.Quotient.lift I g.toRingHom k
  let j := Ideal.quotientMap I f.toRingHom h.le
  have : IsLocalHom φ := ⟨mk_surjective.forall.2 fun x u => (isUnit_of_map_unit g x u).map _⟩
  obtain ⟨δ, hδ, e⟩ := of_mem_tan hd (φ.comp j) fun _ => rfl
  obtain ⟨D, hD, q, -⟩ := s φ (.id _) j (.id _) Function.surjective_id Function.surjective_id (fun _ => rfl) hδ (l := fun _ => 0) ⟨by simp, by simp, by simp⟩ (by simpa using e 0)
  replace q (a) : D (Ideal.Quotient.mk I (f a)) = g u * d a := e a ▸ q (Ideal.Quotient.mk 𝔠 a)
  obtain ⟨d', m, e'⟩ := (hD.comp (ψ := g.toRingHom) (Ideal.Quotient.mk I) fun _ => rfl).tan (s := I) (fun a => by
    rw [← f.commutes, q, Algebra.algebraMap_eq_smul_one, d.map_smul, show d 1 = 0 by simpa using hd.1 1 1]; simp) fun x m => by simpa [eq_zero_iff_mem.2 m] using q 0
  exact ⟨d', m, fun a => (e' _).trans (q a)⟩
theorem ribbon {w V J} (r : IsRibbon w V J) (l : ∀ m, 𝔠 ≤ V m) (fl : FlatAt w V (𝔭.comap f)) (q : (sat (I ⊔ J.map f) 𝔭).IsPrime) :
    IsRibbon (f w) (fun m => sat (I ⊔ (V m).map f) 𝔭) (sat (I ⊔ J.map f) 𝔭) ∧ FlatAt (f w) (fun m => sat (I ⊔ (V m).map f) 𝔭) 𝔭 := by
  have pr := h.prime
  obtain rfl := r.one
  let G (m) := sat (I ⊔ (V m).map f) 𝔭
  have gi (m) : I ≤ G m := le_sup_left.trans (le_sat pr)
  have gv {m x} (k : x ∈ V m) : f x ∈ G m := le_sat pr (Ideal.mem_sup_right (Ideal.mem_map_of_mem f k))
  have gl {m} (N : Ideal (Ser O τ)) (a : I ≤ N) (b : V m ≤ N.comap f) {x} (k : x ∈ G m) : ∃ u ∉ 𝔭, u * x ∈ N := sat_iff.1 (sat_mono (sup_le a (Ideal.map_le_iff_le_comap.2 b)) le_rfl k)
  have zero : G 0 = ⊤ := (Ideal.eq_top_iff_one _).2 (map_one f ▸ gv (r.zero.ge trivial))
  have anti : Antitone G := fun _ _ k => sat_mono (sup_le_sup_left (Ideal.map_mono (r.anti k)) _) le_rfl
  have mul (m x) : f w * x ∈ G (m + 1) ↔ x ∈ G m := ⟨h.cancel (l _) fun x => (r.mul m x).1, fun k => by
    obtain ⟨u, hu, k⟩ := gl (Submodule.comap (LinearMap.mulLeft (Ser O τ) (f w)) (G (m + 1))) (fun y k => gi _ (I.mul_mem_left (f w) k))
      (fun y k => by simpa using gv ((r.mul m y).2 k)) k
    exact sat_cancel hu (by rwa [mul_left_comm])⟩
  have flat : FlatAt (f w) G 𝔭 := fun m x k => by
    obtain ⟨u, hu, k⟩ := gl (sat (.span {f w} ⊔ G m) 𝔭) ((gi m).trans (le_sup_right.trans (le_sat pr))) (fun y k =>
      let ⟨u, hu, s, e⟩ := fl m y k; Ideal.mem_comap.2 (sat_iff.2 ⟨f u, hu, Ideal.mem_span_singleton_sup.2 ⟨f s, _, gv e, by simp only [map_sub, map_mul]; ring⟩⟩)) k
    obtain ⟨u, hu, k⟩ := sat_iff.1 (sat_cancel hu k)
    obtain ⟨s, b, k, e⟩ := Ideal.mem_span_singleton_sup.1 k
    exact ⟨u, hu, s, by rwa [← e, mul_comm, add_sub_cancel_left]⟩
  refine ⟨(⟨q, zero, rfl, anti, mul, fun m x u hu k => ?_, flat.mono fun x m => by_contra fun n => q.one_notMem (sat_cancel n (by rwa [mul_one]))⟩ : IsRibbon (f w) G (G 1)), flat⟩
  induction m generalizing x with
  | zero => exact zero.ge trivial
  | succ m ih =>
    obtain ⟨v, hv, s, e⟩ := flat (m + 1) x ((q.mem_or_mem (anti m.succ_pos k)).resolve_left hu)
    exact sat_cancel hv (((G _).sub_mem_iff_left ((mul m s).2 (ih s ((mul ..).1 (by
      convert sub_mem (Ideal.mul_mem_left _ v k) (Ideal.mul_mem_left _ u e) using 1; ring))))).1 e)
end

variable {g : B →ₐ[O] Ser O σ} {𝔟 : Ideal B}
theorem comp [IsCNL O] (h : SmoothAt f 𝔠 I 𝔭) (h' : SmoothAt g 𝔟 𝔠 (𝔭.comap f)) : SmoothAt (f.comp g) 𝔟 I 𝔭 := by
  have := h.cnl; have := h.isCompleteNoetherianLocal_quotient₄; have := h'.cnl; have pr := h.prime; have := isCompleteNoetherianLocal_quotient_of_le h.mem le_rfl pr
  have le : 𝔟 ≤ I.comap (f.comp g) := fun _ m => h.le (h'.le m)
  obtain ⟨n, π, s, hc⟩ := pres le
  obtain ⟨k, α, sα, αc⟩ := pres h'.le
  let F := Ideal.quotientMap I f.toRingHom h.le
  have : IsLocalHom F := ⟨mk_surjective.forall.2 fun x u => (isUnit_of_map_unit f x ((IsLocalHom.of_surjective (Ideal.Quotient.mk I) mk_surjective).1 (f x) u)).map _⟩
  have := IsLocalHom.of_surjective _ (factor_surjective h.mem)
  have mx (i) := map_nonunit F _ (Smo.X_mem sα i)
  choose y hy using fun i => s (F (α (.X i)))
  obtain ⟨j, jc, jx⟩ := Smo.ev MvPowerSeries.C (maximalIdeal _) y fun i u => mx i (hy i ▸ u.map π)
  have e : ∀ x, F (α x) = π (j x) := ps_ext (F.comp α) (π.comp j) mx (mk_surjective.forall.2 (by simp [jc, hc, αc, F])) (by simp [jx, hy])
  refine of_pres pr h.mem le π s hc fun t ht => ?_
  obtain ⟨u, hu, st⟩ := h.strong'
  obtain ⟨v, hv, st'⟩ := h'.strong ((factor h.mem).comp F) fun x => (eq_zero_iff_mem (a := f x)).1
  obtain ⟨δ, hδ, δc, δk⟩ := Strong.weak st' MvPowerSeries.C α sα (mk_surjective.forall.2 αc) (ht.comp j (by simp [e]) (by simp +contextual [← e]))
  obtain ⟨d, hd, a, b⟩ := st α j π sα s (fun x => (e x).symm) (δ := δ) (hδ.comp (.id _) (by simp [e])) (ht.smul v) δk
  exact ⟨u * v, mul_ne_zero hu hv, d, hd, fun x => by rw [← jc, a, δc, mul_zero], fun x m => by rw [b x m, mul_assoc]⟩
theorem of_tan [IsCNL O] (h : SmoothAt (f.comp g) 𝔟 I 𝔭) (h' : SmoothAt g 𝔟 𝔠 (𝔭.comap f)) (l : 𝔠 ≤ I.comap f)
    (H : ∀ d ∈ Tan ((mkₐ O 𝔭).comp f) (𝔠 ∪ Set.range g), ∃ d' ∈ Tan (mkₐ O 𝔭) I, ∃ u ≠ 0, ∀ a, d' (f a) = u * d a) : SmoothAt f 𝔠 I 𝔭 := by
  have := h.cnl; have := h.isCompleteNoetherianLocal_quotient₄; have := h'.isCompleteNoetherianLocal_quotient₄; have pr := h.prime
  obtain ⟨n, π, s, hc⟩ := pres l
  refine of_pres pr h.mem l π s hc fun t ht => ?_
  obtain ⟨u, hu, st⟩ := h.strong'
  obtain ⟨d, hd, dc, dk⟩ := Strong.weak st (MvPowerSeries.C.comp (Ideal.quotientMap 𝔠 g.toRingHom h'.le)) π s (mk_surjective.forall.2 fun a => hc (g a)) ht
  replace dc (a) : d (.C (Ideal.Quotient.mk 𝔠 (g a))) = 0 := dc (Ideal.Quotient.mk 𝔟 a)
  obtain ⟨δ, m, e⟩ := (hd.comp (ψ := ((mkₐ O 𝔭).comp f).toRingHom) (MvPowerSeries.C.comp (Ideal.Quotient.mk 𝔠)) (by simp [hc])).tan (s := 𝔠 ∪ Set.range g)
    (fun a => by rw [← g.commutes]; exact dc _) (by rintro x (m | ⟨a, rfl⟩); exacts [by simpa [eq_zero_iff_mem.2 m] using dc 0, dc a])
  obtain ⟨δ', m', v, hv, q⟩ := H δ m
  obtain ⟨D, hD, e'⟩ := of_mem_tan m' (factor h.mem) fun _ => rfl
  exact ⟨v * u, mul_ne_zero hv hu, _, hd.lin (hD.comp π fun _ => rfl) v (-1), mk_surjective.forall.2 (by simp [hc, e', q, e]),
    fun x z => by simp [dk x z, z, show D 0 = 0 by simpa using e' 0, mul_assoc]⟩
theorem regAt' [IsCNL O] {f : B →ₐ[O] Ser O τ} {𝔠 : Ideal B} (r : IsRegularLocalRing (B ⧸ 𝔠)) (h : SmoothAt f 𝔠 I 𝔭) : RegAt I 𝔭 :=
  have pr := h.prime; have := h.prime_map; have := Smo.regular h.jac
  ⟨pr, .of_ringEquiv (loc_equiv _ mk_surjective (Ideal.comap_map_mk h.mem).symm Ideal.mk_ker.ge (Ideal.mk_ker.le.trans (le_sat pr))).some.symm⟩
theorem regAt [IsCNL O] {𝔬 : Ideal O} (r : IsRegularLocalRing (O ⧸ 𝔬)) (h : SmoothAt (Algebra.ofId O _) 𝔬 I 𝔭) : RegAt I 𝔭 := h.regAt' r
end SmoothAt
end ArtinAllFields.EF
