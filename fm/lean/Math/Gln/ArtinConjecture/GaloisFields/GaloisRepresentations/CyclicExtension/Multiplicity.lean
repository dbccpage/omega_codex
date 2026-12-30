import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CyclicExtension.PolarisedExtension
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

namespace ArtinGaloisProofs.r14_2
open ArtinGalois.ReciprocityTheoremAssembly

theorem mult {p : ℕ} [Fact p.Prime] {𝓦 : FamilySystem p} (hA : Alg) (hr : CompletedRepresentationExists) (halg : FiniteOrderMatrixSum) (hL : 𝓦.Laws)
    (𝔰 : CyclicExtensionSetting 𝓦) (hX : 𝔰.UniquePolarisedExtension) : 𝔰.Mult := by
  let I := Ideal.span (Set.range fun a => 𝔰.γh a - a)
  let mk : Hat 𝔰.a'.P →+* 𝔰.𝔻 := Ideal.Quotient.mk I
  have hbg : ∀ a, 𝔰.bh (𝔰.γh a) = 𝔰.bh a := fun a => RingHom.congr_fun (bh_comp_gamma_eq_bh hA 𝔰) a
  have hI : ∀ {L : Type} [CommRing L] (y : Hat 𝔰.a'.P →+* L), y.comp 𝔰.γh = y → ∀ a ∈ I, y a = 0 := by
    intro L _ y hy a ha
    refine (Ideal.span_le (I := RingHom.ker y)).2 ?_ ha
    rintro _ ⟨b, rfl⟩
    simp [RingHom.mem_ker, ← RingHom.comp_apply, hy]
  let bD : 𝔰.𝔻 →+* Hat (𝓦.ax 𝔰.i 𝔰.k).P := Ideal.Quotient.lift I 𝔰.bh (hI _ (bh_comp_gamma_eq_bh hA 𝔰))
  have hbD : ∀ a, bD (mk a) = 𝔰.bh a := fun a => rfl
  have hbl : IsLocalHom bD := ⟨fun a ha => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (𝔰.hbh.1.map_nonunit a ha).map mk⟩
  have hmk : IsLocalHom mk := ⟨fun a ha => 𝔰.hbh.1.map_nonunit a (hbD a ▸ ha.map bD)⟩
  have hB : HatBasic := hA.2.2.1
  have := noeth hA 𝔰.i 𝔰.k
  have := noeth hA 𝔰.i' 𝔰.k
  have hP := (hB (𝓦.Y 𝔰.i 𝔰.k).T (𝓦.ax 𝔰.i 𝔰.k).P).1
  have hP' := (hB (𝓦.Y 𝔰.i' 𝔰.k).T 𝔰.a'.P).1
  have hne : I ≠ ⊤ := fun h => by
    have h0 := hI _ (bh_comp_gamma_eq_bh hA 𝔰) 1 (h ▸ Submodule.mem_top)
    obtain ⟨-, _, -⟩ := hP
    exact one_ne_zero ((map_one 𝔰.bh).symm.trans h0)
  have hD : IsCompleteNoetherianLocal₆ 𝔰.𝔻 := cnl_quotient hB hA.2.2.2.1 hP' I hne
  have hfix : mk.comp 𝔰.γh = mk := RingHom.ext fun a =>
    Ideal.Quotient.eq.2 (Ideal.subset_span ⟨a, rfl⟩)
  obtain ⟨r, hrE, hru⟩ := hX 𝔰.𝔻 hD mk hmk hfix
  obtain ⟨rh, hhE, hhτ⟩ := exists_hat hA hr hL 𝔰
  have hbcomp : bD.comp mk = 𝔰.bh := RingHom.ext hbD
  have hone : (r 𝔰.τ).map bD = 1 := by
    have h1 := extn_comp_push_of_isLocalHom 𝔰 mk bD r hrE
    rw [hbcomp] at h1
    have h2 := (hX _ hP 𝔰.bh 𝔰.hbh.1 (bh_comp_gamma_eq_bh hA 𝔰)).unique h1 hhE
    rw [← push_apply bD r, h2, hhτ]
  have hun : ∀ (y : Hat 𝔰.a'.P →+* 𝔰.Φ.𝕂) (yD : 𝔰.𝔻 →+* 𝔰.Φ.𝕂), yD.comp mk = y →
      (𝔰.Unram y ↔ (r 𝔰.τ).map yD = 1) := by
    intro y yD hy
    have hm : ∀ x : Matrix (ZMod p) (ZMod p) (Hat 𝔰.a'.P), (x.map mk).map yD = x.map y := fun x => by
      rw [Matrix.map_map, ← hy]; rfl
    constructor
    · intro h
      choose x hx using fun i j => Ideal.Quotient.mk_surjective (r 𝔰.τ i j)
      have hx' : (Matrix.of x).map mk = r 𝔰.τ := by ext i j; exact hx i j
      rw [← hx', hm]
      exact h r hrE _ hx'
    · intro h r' hr' x hx
      have e : r' = r := hru r' hr'
      subst e
      have hx' : x.map mk = r' 𝔰.τ := hx
      rw [← hm, hx', h]
  refine ⟨?_, ?_⟩
  · refine (hun 𝔰.y₀ (𝔰.Φ.e.comp bD) (by rw [RingHom.comp_assoc, hbcomp]; rfl)).2 ?_
    have e : (r 𝔰.τ).map (𝔰.Φ.e.comp bD) = ((r 𝔰.τ).map bD).map 𝔰.Φ.e := by
      rw [Matrix.map_map]; rfl
    rw [e, hone]
    simp
  obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective (∑ l ∈ Finset.range (p ^ 𝔰.n), r 𝔰.τ ^ l).det
  refine ⟨e, fun y hy => ?_⟩
  let yD : 𝔰.𝔻 →+* 𝔰.Φ.𝕂 := Ideal.Quotient.lift I y (hI y hy.2)
  have hyD : yD.comp mk = y := RingHom.ext fun _ => rfl
  have hu := hun y yD hyD
  have hX1 : yD.mapMatrix (r 𝔰.τ) ^ p ^ 𝔰.n = 1 := by
    rw [← map_pow, pow_prime_pow_eq_one_of_extn hL 𝔰 mk r hrE, map_one]
  have := charZero_K hA 𝔰
  have hd := halg (ZMod p) 𝔰.Φ.𝕂 (p ^ 𝔰.n) (yD.mapMatrix (r 𝔰.τ))
    (pow_pos (Fact.out : p.Prime).pos _) hX1
  have e1 : y e = (∑ l ∈ Finset.range (p ^ 𝔰.n), yD.mapMatrix (r 𝔰.τ) ^ l).det := by
    have h1 : y e = yD (mk e) := rfl
    rw [h1]
    show yD (Ideal.Quotient.mk I e) = _
    rw [he, RingHom.map_det, map_sum]
    simp only [map_pow]
  rw [e1, hd]
  simp only [ZMod.card, Nat.cast_pow, RingHom.mapMatrix_apply]
  by_cases h : 𝔰.Unram y
  · rw [if_pos h, if_pos (hu.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (hu.2 h'))]

end ArtinGaloisProofs.r14_2

theorem ArtinGalois.ReciprocityTheoremAssembly.r14_2_holds : ArtinGalois.ReciprocityTheoremAssembly.R14_2 := by
  intro hA hr halg p _ 𝓦 hL 𝔰 hX
  exact ArtinGaloisProofs.r14_2.mult hA hr halg hL 𝔰 hX
