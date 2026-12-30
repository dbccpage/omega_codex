import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmoothAdjoinEquations
open ArtinAllFields.EF ArtinAllFields.EF.Smo ArtinSoluble ArtinSoluble.CA IsLocalRing Ideal.Quotient

variable {O σ τ : Type} [CommRing O] {B : Type} [CommRing B] [Algebra O B] {f : B →ₐ[O] Ser O τ} {𝔠 : Ideal B}
  {I I' 𝔭 : Ideal (Ser O τ)}

theorem adjoin [IsCNL O] (h : SmoothAt f 𝔠 I 𝔭) (l : I ≤ I') (m : I' ≤ 𝔭)
    (H : ∀ lf : Ser O τ → Ser O τ ⧸ 𝔭, Fn (Ideal.Quotient.mk 𝔭) I' lf → (∀ x ∈ I, lf x = 0) →
      ∃ u ≠ 0, ∃ d, Der (Ideal.Quotient.mk 𝔭) d ∧ (∀ a, d (f a) = 0) ∧ (∀ x ∈ I, d x = 0) ∧ ∀ x ∈ I', d x = u * lf x) :
    SmoothAt f 𝔠 I' 𝔭 := by
  have := h.cnl
  have := h.isCompleteNoetherianLocal_quotient₄
  have pr := h.prime
  have := isCompleteNoetherianLocal_quotient_of_le l m pr
  obtain ⟨n, π, s, hc⟩ := pres h.le
  have c' : 𝔠 ≤ I'.comap f := h.le.trans (Ideal.comap_mono l)
  refine of_pres pr m c' ((factor l).comp π) ((factor_surjective l).comp s) (fun a => by simp [hc]) ?_
  rw [← RingHom.comp_assoc, factor_comp]
  intro t (ht : Fn ((factor h.mem).comp π) _ t)
  obtain ⟨u₀, hu₀, st⟩ := h.strong'
  have sub : RingHom.ker π ≤ RingHom.ker ((factor l).comp π) := fun x e => by
    simp [RingHom.mem_ker.1 e]
  obtain ⟨d₀, hd₀, dc₀, k₀⟩ := Strong.weak st MvPowerSeries.C π s (mk_surjective.forall.2 hc)
    (show Fn ((factor h.mem).comp π) (RingHom.ker π) t from
      ⟨fun x a y b => ht.add x (sub a) y (sub b), fun x y b => ht.mul x y (sub b), fun x a => ht.le x (sub a)⟩)
  have F := (ht.smul u₀).sub hd₀
  choose rep hrep using fun x : Ser O τ => s (Ideal.Quotient.mk I x)
  have mem {x} (a : x ∈ I') : rep x ∈ RingHom.ker ((factor l).comp π) := by
    simp [RingHom.mem_ker, hrep, eq_zero_iff_mem.2 a]
  have z {x} (a : π x = 0) : u₀ * t x - d₀ x = 0 := sub_eq_zero.2 (k₀ x a).symm
  have eq {x y} (a : y ∈ RingHom.ker ((factor l).comp π)) (e : π x = π y) : u₀ * t x - d₀ x = u₀ * t y - d₀ y :=
    F.eq a ⟨sub (by simp [RingHom.mem_ker, e]), z (by simp [e])⟩
  have ev (x) : (factor h.mem).comp π (rep x) = Ideal.Quotient.mk 𝔭 x := by simp [hrep]
  obtain ⟨u₁, hu₁, d, hd, df, dI, dk⟩ := H (fun x => u₀ * t (rep x) - d₀ (rep x))
    ⟨fun x a y b => by rw [eq (add_mem (mem a) (mem b)) (by simp [hrep]), F.add _ (mem a) _ (mem b)],
      fun x y b => by rw [eq (Ideal.mul_mem_left _ (rep x) (mem b)) (by simp [hrep]), F.mul _ _ (mem b), ev],
      fun x a => eq_zero_iff_mem.2 (m a)⟩
    fun x a => z (by rw [hrep, eq_zero_iff_mem.2 a])
  obtain ⟨δ, hδ, eδ⟩ := Der.desc (φ := factor h.mem) hd (Ideal.Quotient.mk I) mk_surjective (fun _ => factor_mk _ _)
    fun x e => dI x (eq_zero_iff_mem.1 e)
  have hD : Der ((factor h.mem).comp π) fun x => δ (π x) := hδ.comp π fun _ => rfl
  refine ⟨u₁ * u₀, mul_ne_zero hu₁ hu₀, fun x => u₁ * d₀ x + 1 * δ (π x), hd₀.lin hD u₁ 1, ?_, fun x e => ?_⟩
  · refine mk_surjective.forall.2 fun a => ?_
    have d0 : d₀ (.C (Ideal.Quotient.mk 𝔠 a)) = 0 := dc₀ _
    simp [d0, hc, eδ, df]
  · obtain ⟨y, hy⟩ := mk_surjective (π x)
    have my : y ∈ I' := eq_zero_iff_mem.1 (by rw [← factor_mk l, hy]; exact e)
    have := dk y my
    rw [← eq (mem my) (by rw [hrep, hy] : π x = π (rep y))] at this
    simp only [one_mul, ← hy, eδ, this]
    ring

theorem fn_cont [IsCNL (Ser O τ ⧸ I)] (l : I ≤ I') (m : I' ≤ 𝔭) (q : 𝔭.IsPrime) {lf : Ser O τ → Ser O τ ⧸ 𝔭}
    (F : Fn (Ideal.Quotient.mk 𝔭) I' lf) (z : ∀ x ∈ I, lf x = 0) {G : Type} [TopologicalSpace G] (r : G → Ser O τ)
    (hr : ∀ g, r g ∈ I') (c : IsCont (Ser O τ ⧸ I) fun g => Ideal.Quotient.mk I (r g)) :
    IsCont (Ser O τ ⧸ 𝔭) fun g => lf (r g) := by
  have := isCompleteNoetherianLocal_quotient_of_le (l.trans m) le_rfl q
  let _ := (factor (l.trans m)).toAlgebra
  have := IsLocalHom.of_surjective _ (factor_surjective (l.trans m))
  let N : Ideal (Ser O τ ⧸ I) := I'.map (Ideal.Quotient.mk I)
  choose rep hm he using fun y : N => (Ideal.mem_map_iff_of_surjective _ mk_surjective).1 y.2
  have eq {x y} (a : x ∈ I') (b : y ∈ I') (e : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y) : lf x = lf y := by
    have h := F.add _ (I'.sub_mem a b) _ b
    rwa [sub_add_cancel, z _ (Ideal.Quotient.eq.1 e), zero_add] at h
  let ψ : N →ₗ[Ser O τ ⧸ I] Ser O τ ⧸ 𝔭 :=
    { toFun := fun y => lf (rep y)
      map_add' := fun x y => by
        rw [eq (hm _) (I'.add_mem (hm x) (hm y)) (by simp [he]), F.add _ (hm x) _ (hm y)]
      map_smul' := fun a y => by
        obtain ⟨a, rfl⟩ := mk_surjective a
        rw [eq (hm _) (I'.mul_mem_left a (hm y)) (by simp [he]), F.mul _ _ (hm y)]
        rfl }
  let z' : G → N := fun g => ⟨Ideal.Quotient.mk I (r g), Ideal.mem_map_of_mem _ (hr g)⟩
  have c' : IsCont (Ser O τ ⧸ I) z' := IsCont.of_injective N.subtype N.injective_subtype c
  exact ((c'.map ψ).congr fun g => eq (hm _) (hr g) (he _)).extend (IsCont.jacobson_le _)

end ArtinAllFieldsProofs.SmoothAdjoinEquations
