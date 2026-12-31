import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.UniversalProperty
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.TorsionFree
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinGaloisProofs.AdicCompletionFacts
open IsLocalRing ArtinGalois.ReciprocityTheoremAssembly

variable {S T : Type} [CommRing S] [CommRing T] [IsNoetherianRing S] [IsNoetherianRing T] [Algebra S T]
  [Module.Finite S T] {𝔮 : Ideal S} [𝔮.IsPrime] {𝔭 : Ideal T} [𝔭.IsPrime]

theorem idem_eq_one {B : Type} [CommRing B] [IsLocalRing B] {x : B} (hx : IsIdempotentElem x)
    (hm : x ∉ maximalIdeal B) : x = 1 := by
  have hu : IsUnit x := by simpa [mem_maximalIdeal, mem_nonunits_iff] using hm
  obtain ⟨u, rfl⟩ := hu
  have : (u : B) * u = u * 1 := by rw [mul_one]; exact hx.eq
  exact u.isUnit.mul_left_cancel this

theorem core (F : Hat 𝔮 →+* Hat 𝔭) (hF : IsHatMap (algebraMap S T) 𝔮 𝔭 F) :
    ∃ (e : TensorProduct S (Hat 𝔮) T), IsIdempotentElem e ∧ e ≠ 0 ∧
    ∃ (G : Hat 𝔭 →+* (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e})) (H' : (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}) →+* Hat 𝔭),
      (∀ t, G (toHat 𝔭 t) = Ideal.Quotient.mk _ (Algebra.TensorProduct.includeRight t)) ∧
      G.comp F = algebraMap (Hat 𝔮) (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}) ∧ H'.comp G = RingHom.id _ ∧ G.comp H' = RingHom.id _ ∧
      (∀ t, H' (Ideal.Quotient.mk _ (Algebra.TensorProduct.includeRight t)) = toHat 𝔭 t) ∧
      ∀ r, H' (Ideal.Quotient.mk _ (algebraMap (Hat 𝔮) (TensorProduct S (Hat 𝔮) T) r)) = F r := by
  have hsc : ∀ s : S, algebraMap S (Hat 𝔭) s = toHat 𝔭 (algebraMap S T s) := fun s =>
    IsScalarTower.algebraMap_apply S T (Hat 𝔭) s
  let F' : Hat 𝔮 →ₐ[S] Hat 𝔭 := { F with commutes' := fun s => (hF.2 s).trans (hsc s).symm }
  let H : TensorProduct S (Hat 𝔮) T →ₐ[S] Hat 𝔭 :=
    Algebra.TensorProduct.lift F' (IsScalarTower.toAlgHom S T (Hat 𝔭)) (fun _ _ => Commute.all _ _)
  have hHL : ∀ r, H (algebraMap (Hat 𝔮) (TensorProduct S (Hat 𝔮) T) r) = F r := by
    intro r; rw [Algebra.TensorProduct.algebraMap_apply]; simp [H, F']
  have hHR : ∀ t, H (Algebra.TensorProduct.includeRight t) = toHat 𝔭 t := by
    intro t; simp [H, F']
  set M := (maximalIdeal (Hat 𝔭)).comap H.toRingHom with hMdef
  haveI : M.IsPrime := Ideal.comap_isPrime _ _
  have hIM : (maximalIdeal (Hat 𝔮)).map (algebraMap (Hat 𝔮) (TensorProduct S (Hat 𝔮) T)) ≤ M := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, hMdef, Ideal.mem_comap]
    change H (algebraMap (Hat 𝔮) (TensorProduct S (Hat 𝔮) T) r) ∈ _
    rw [hHL]
    have h := ((local_hom_TFAE F).out 1 4).1 hF.1
    exact h hr
  haveI hM : M.IsMaximal := isMaximal_of_le (R := Hat 𝔮) M hIM
  obtain ⟨e, he, heM, jumpPattern_of_ne⟩ := exists_idem (R := Hat 𝔮) M
  haveI : IsLocalRing (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}) := isLocalRing_quot M he heM jumpPattern_of_ne
  haveI : Module.Finite (Hat 𝔮) (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (Hat 𝔮) _).toLinearMap Ideal.Quotient.mk_surjective
  haveI := complete_of_finite (R := Hat 𝔮) (A := (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}))
  have hcm : (maximalIdeal (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e})).comap (Ideal.Quotient.mk _) = M := comap_eq_of_max M he heM jumpPattern_of_ne _
  have hmk : ∀ x, Ideal.Quotient.mk (Ideal.span {1 - e}) x ∈ maximalIdeal (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}) ↔ H x ∈ maximalIdeal (Hat 𝔭) := by
    intro x
    rw [← Ideal.mem_comap, hcm, hMdef, Ideal.mem_comap]; rfl
  let gT : T →+* (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}) := (Ideal.Quotient.mk _).comp (Algebra.TensorProduct.includeRight : T →ₐ[S] _).toRingHom
  let gR : Hat 𝔮 →+* (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}) := algebraMap _ _
  have hST : ∀ s : S, gT (algebraMap S T s) = gR (toHat 𝔮 s) := by
    intro s
    simp only [gT, gR, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    rw [IsScalarTower.algebraMap_apply S (Hat 𝔮) (TensorProduct S (Hat 𝔮) T)]
    rfl
  obtain ⟨G, hGl, hG⟩ := exists_lift_hat (B := (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e})) 𝔭 gT (fun t => by
    rw [← not_iff_not, not_not, ← toHat_mem_iff 𝔭 t, ← hHR]
    exact ((mem_maximalIdeal _).trans mem_nonunits_iff).symm.trans (hmk (Algebra.TensorProduct.includeRight t)))
  haveI := hGl
  haveI := hF.1
  haveI : IsLocalHom gR := ⟨fun a ha => by
    by_contra h
    exact (le_of_max (R := Hat 𝔮) (A := (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e})) (maximalIdeal (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}))
      (Ideal.mem_map_of_mem (algebraMap (Hat 𝔮) _) (show a ∈ maximalIdeal (Hat 𝔮) from h))) ha⟩
  have hGF : G.comp F = gR := hom_ext_hat (C := (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e})) 𝔮 (G.comp F) gR (fun a => by
    rw [RingHom.comp_apply, hF.2, hG, hST])
  have hHe : H (1 - e) = 0 := by
    have h1 : H e = 1 := idem_eq_one (he.map H) (fun h => heM (by rw [hMdef, Ideal.mem_comap]; exact h))
    rw [map_sub, map_one, h1, sub_self]
  let H' : (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}) →+* Hat 𝔭 := Ideal.Quotient.lift _ H.toRingHom (fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      change H (c * (1 - e)) = 0
      rw [map_mul, hHe, mul_zero])
  have hH'mk : ∀ x, H' (Ideal.Quotient.mk _ x) = H x := fun x => rfl
  haveI : IsLocalHom H' := ⟨fun x hx => by
    by_contra h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have : Ideal.Quotient.mk (Ideal.span {1 - e}) a ∈ maximalIdeal (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}) := h
    rw [hmk] at this
    exact this (by rw [hH'mk] at hx; exact hx)⟩
  have hH'G : H'.comp G = RingHom.id _ := hom_ext_hat (C := Hat 𝔭) 𝔭 (H'.comp G) (RingHom.id _) (fun t => by
    rw [RingHom.comp_apply, hG]; exact hHR t)
  have hGH' : G.comp H' = RingHom.id _ := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x => ?_)
    induction x using CompatibilityTheory.TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at hx hy ⊢; rw [hx, hy]
    | tmul r t =>
      have : r ⊗ₜ[S] t = algebraMap (Hat 𝔮) (TensorProduct S (Hat 𝔮) T) r * Algebra.TensorProduct.includeRight t := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]; rfl
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [this, map_mul, map_mul, hH'mk, hH'mk, map_mul, hHL, hHR, hG]
      congr 1
      exact RingHom.congr_fun hGF r
  refine ⟨e, he, fun h0 => heM (h0 ▸ zero_mem M), G, H', hG, hGF, hH'G, hGH', hHR, hHL⟩

end ArtinGaloisProofs.AdicCompletionFacts
