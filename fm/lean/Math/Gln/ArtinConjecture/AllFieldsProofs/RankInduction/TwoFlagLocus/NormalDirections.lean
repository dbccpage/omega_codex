import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.L
open ArtinAllFields ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA IsLocalRing Ideal.Quotient

theorem smooth_of_normal' {O τ B : Type} [CommRing O] [IsCNL O] [CommRing B] [Algebra O B] {f : B →ₐ[O] Ser O τ}
    {𝔠 : Ideal B} {IA I 𝔭 : Ideal (Ser O τ)} (hA : SmoothAt f 𝔠 IA 𝔭) (hI : IA ≤ I) (hm : I ≤ 𝔭)
    (H : ∀ Λ : Ser O τ → Ser O τ ⧸ 𝔭, Smo.Fn (Ideal.Quotient.mk 𝔭) I Λ → (∀ x ∈ IA, Λ x = 0) →
      ∃ u : Ser O τ ⧸ 𝔭, u ≠ 0 ∧ ∃ d : Ser O τ → Ser O τ ⧸ 𝔭, Smo.Der (Ideal.Quotient.mk 𝔭) d ∧ (∀ x ∈ IA, d x = 0) ∧
        (∀ a, d (f a) = 0) ∧ ∀ x ∈ I, d x = u * Λ x) :
    SmoothAt f 𝔠 I 𝔭 := by
  have := hA.cnl
  have dom := (Ideal.Quotient.isDomain_iff_prime 𝔭).2 hA.prime
  have := hA.isCompleteNoetherianLocal_quotient₄
  have q := hA.prime
  have : IsCNL (Ser O τ ⧸ I) := Smo.isCompleteNoetherianLocal_quotient_of_le hI hm q
  obtain ⟨n, πA, sA, cA⟩ := Smo.pres (I := IA) hA.le
  let fac : Ser O τ ⧸ IA →+* Ser O τ ⧸ I := Ideal.Quotient.factor hI
  let π := fac.comp πA
  have sπ : Function.Surjective π := (Ideal.Quotient.factor_surjective hI).comp sA
  have cπ : ∀ a, π (MvPowerSeries.C (Ideal.Quotient.mk 𝔠 a)) = Ideal.Quotient.mk I (f a) := fun a => by
    simp [π, fac, cA]
  have l𝔠 : 𝔠 ≤ I.comap f := hA.le.trans (Ideal.comap_mono hI)
  have hφ : (Ideal.Quotient.factor hm).comp π = (Ideal.Quotient.factor hA.mem).comp πA := by
    ext x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (πA x)
    simp [π, fac, ← hy]
  refine Smo.of_pres q hm l𝔠 π sπ cπ fun l hl => ?_
  obtain ⟨uA, huA, st⟩ := hA.strong'
  have hl' : Smo.Fn ((Ideal.Quotient.factor hA.mem).comp πA) (RingHom.ker πA) l := by
    rw [← hφ]
    refine ⟨fun x hx y hy => hl.add x ?_ y ?_, fun x y hy => hl.mul x y ?_, fun x hx => hl.le x ?_⟩ <;>
      simp_all [π, RingHom.mem_ker]
  have cA' : ∀ a, πA (MvPowerSeries.C a) = Ideal.quotientMap IA f.toRingHom hA.le a := by
    intro a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp [cA]
  have : IsCNL (Smo.PS n (B ⧸ 𝔠)) := ⟨⟩
  obtain ⟨dA, hdA, dAc, dAk⟩ := Smo.Strong.weak st MvPowerSeries.C πA sA cA' hl'
  rw [← hφ] at hdA
  let g : Smo.PS n (B ⧸ 𝔠) → Ser O τ ⧸ 𝔭 := fun x => uA * l x - dA x
  have kπ {x} (hx : x ∈ RingHom.ker πA) : x ∈ RingHom.ker π := by
    simp_all [π, RingHom.mem_ker]
  have gfib {a b} (ha : a ∈ RingHom.ker π) (hb : b ∈ RingHom.ker π) (e : πA a = πA b) : g a = g b := by
    have hab : a - b ∈ RingHom.ker πA := by simp [RingHom.mem_ker, e]
    have h1 : l a = l b + l (a - b) := by
      have := hl.add b hb (a - b) (kπ hab); rwa [add_sub_cancel] at this
    have h2 : dA a = dA b + dA (a - b) := by
      have := hdA.add b (a - b); rwa [add_sub_cancel] at this
    simp only [g, h1, h2, dAk _ hab]; ring
  let xy : Ser O τ → Smo.PS n (B ⧸ 𝔠) := fun y => Classical.choose (sA (Ideal.Quotient.mk IA y))
  have hxy (y) : πA (xy y) = Ideal.Quotient.mk IA y := Classical.choose_spec (sA (Ideal.Quotient.mk IA y))
  have kxy {y} (hy : y ∈ I) : xy y ∈ RingHom.ker π := by
    simp [RingHom.mem_ker, π, fac, hxy, Ideal.Quotient.eq_zero_iff_mem.2 hy]
  let Λ : Ser O τ → Ser O τ ⧸ 𝔭 := fun y => g (xy y)
  have φx (x : Smo.PS n (B ⧸ 𝔠)) (y : Ser O τ) (e : πA x = Ideal.Quotient.mk IA y) :
      ((Ideal.Quotient.factor hm).comp π) x = Ideal.Quotient.mk 𝔭 y := by
    rw [hφ]; simp [e]
  have hΛ : Smo.Fn (Ideal.Quotient.mk 𝔭) I Λ := by
    refine ⟨fun x hx y hy => ?_, fun x y hy => ?_, fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 (hm hx)⟩
    · have e : πA (xy (x + y)) = πA (xy x + xy y) := by simp [hxy]
      have := gfib (kxy (I.add_mem hx hy)) ((RingHom.ker π).add_mem (kxy hx) (kxy hy)) e
      simp only [Λ, this, g, hl.add _ (kxy hx) _ (kxy hy), hdA.add]; ring
    · obtain ⟨x', hx'⟩ := sA (Ideal.Quotient.mk IA x)
      have e : πA (xy (x * y)) = πA (x' * xy y) := by simp [hxy, hx']
      have := gfib (kxy (I.mul_mem_left x hy)) ((RingHom.ker π).mul_mem_left x' (kxy hy)) e
      have z : ((Ideal.Quotient.factor hm).comp π) (xy y) = 0 := hl.le _ (kxy hy)
      simp only [Λ, this, g, hl.mul _ _ (kxy hy), hdA.mul, z, φx x' x hx']; ring
  have hΛA : ∀ x ∈ IA, Λ x = 0 := fun x hx => by
    have k : xy x ∈ RingHom.ker πA := by simp [RingHom.mem_ker, hxy, Ideal.Quotient.eq_zero_iff_mem.2 hx]
    simp [Λ, g, dAk _ k]
  obtain ⟨u, hu, d, hd, dI, df, hdΛ⟩ := H Λ hΛ hΛA
  obtain ⟨dB, hdB, edB⟩ := Smo.Der.desc hd (Ideal.Quotient.mk IA) Ideal.Quotient.mk_surjective (φ := Ideal.Quotient.factor hA.mem)
    (fun x => by simp) (fun x hx => dI x (Ideal.Quotient.eq_zero_iff_mem.1 hx))
  have hd' := Smo.Der.comp hdB πA (ψ := (Ideal.Quotient.factor hA.mem).comp πA) (fun x => rfl)
  rw [← hφ] at hd'
  refine ⟨u * uA, mul_ne_zero hu huA, fun x => u * dA x + 1 * dB (πA x), Smo.Der.lin hdA hd' u 1, fun a => ?_, fun x hx => ?_⟩
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    show u * dA _ + 1 * dB (πA _) = 0
    rw [dAc, cA, edB, df]; ring
  · obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (πA x)
    have yI : y ∈ I := by
      have : π x = 0 := hx
      simp only [π, fac, RingHom.comp_apply, ← hy, Ideal.Quotient.factor_mk] at this
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    have e := gfib hx (kxy yI) (by rw [hxy, hy])
    have := hdΛ y yI
    simp only [Λ] at this
    rw [← e] at this
    simp only [g] at this
    show u * dA x + 1 * dB (πA x) = u * uA * l x
    rw [← hy, edB]
    linear_combination this

end ArtinAllFieldsProofs.TwoFlagLocus.L
