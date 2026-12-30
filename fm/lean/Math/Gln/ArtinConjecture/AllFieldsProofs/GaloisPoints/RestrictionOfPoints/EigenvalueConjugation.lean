import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.RestrictionOfPoints.ModuloPolynomial
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.RestrictionOfPoints.Evaluation
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.RestrictionOfPoints.EigenvalueInertia

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YRes2
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal IsLocalRing Polynomial

variable {n : ℕ} {R : Type} [CommRing R] {c : R[X]}

theorem charpoly_dvd_comp {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (d : ℕ) :
    M.charpoly ∣ (M ^ d).charpoly.comp (X ^ d) := by
  have e : (M ^ d).charpoly.comp (X ^ d) = (Matrix.scalar ι (X ^ d : R[X]) - (M.map C) ^ d).det := by
    rw [Matrix.charpoly, ← coe_compRingHom_apply, RingHom.map_det]
    congr 1
    rw [← Matrix.map_pow]
    ext i j
    by_cases h : i = j <;> simp [Matrix.charmatrix_apply, h]
  have cm : Commute (Matrix.scalar ι (X : R[X])) (M.map C) := Matrix.scalar_commute _ (fun r => Commute.all _ _) _
  obtain ⟨q, hq⟩ : ∃ q, Matrix.scalar ι (X ^ d : R[X]) - (M.map C) ^ d = (Matrix.scalar ι (X : R[X]) - M.map C) * q :=
    ⟨_, by rw [map_pow]; exact (cm.mul_geom_sum₂ d).symm⟩
  rw [e, hq, Matrix.det_mul, Matrix.charpoly]
  exact dvd_mul_of_dvd_left (by rfl) _

variable [IsLocalRing R]

theorem VanishingModuloIdeal.near (hc : c.Monic) (hn : c.natDegree = n + 1) {I : Ideal R} (e : Fin (n + 1) → R[X])
    (he : ∀ i : Fin (n + 1), e i - (X - 1) ^ (i : ℕ) ∈ VanishingModuloIdeal c (maximalIdeal R)) {f : R[X]} (hf : f ∈ VanishingModuloIdeal c I) :
    ∃ η : Fin (n + 1) → R, (∀ i, η i ∈ I) ∧ c ∣ f - ∑ i : Fin (n + 1), C (η i) * e i := by
  have basis : ∀ {J : Ideal R} {g : R[X]}, g ∈ VanishingModuloIdeal c J →
      ∃ a : Fin (n + 1) → R, (∀ i, a i ∈ J) ∧ c ∣ ∑ i : Fin (n + 1), C (a i) * (X - 1) ^ (i : ℕ) - g := by
    intro J g hg
    have hr : g %ₘ c ∈ VanishingModuloIdeal c J := by
      rw [modByMonic_eq_sub_mul_div g c]; exact sub_mem hg (VanishingModuloIdeal.dvd (dvd_mul_right _ _) _)
    obtain ⟨a, ha, q, hq⟩ := exists_basis hc hn J (f := g %ₘ c) (Polynomial.ext fun j => by
      rw [coeff_map, coeff_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 (VanishingModuloIdeal.coeff hc hr (degree_modByMonic_lt _ hc) j))
    refine ⟨a, ha, q - g /ₘ c, ?_⟩
    rw [modByMonic_eq_sub_mul_div g c] at hq
    linear_combination hq
  choose ε hε hε' using fun i => basis (he i)
  obtain ⟨a, ha, ha'⟩ := basis hf
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) R, M = 1 + Matrix.of fun j i => ε i j := ⟨_, rfl⟩
  have hu : IsUnit M.det := by
    refine (isUnit_map_iff (residue R) _).1 ?_
    have : M.map (residue R) = 1 := by
      ext j i
      simp [hM, (residue_eq_zero_iff _).2 (hε i j), Matrix.one_apply, apply_ite (residue R)]
    rw [RingHom.map_det]; simp [RingHom.mapMatrix_apply, this]
  refine ⟨M⁻¹.mulVec a, fun i => ?_, ?_⟩
  · show ∑ j, M⁻¹ i j * a j ∈ I
    exact Ideal.sum_mem _ fun j _ => I.mul_mem_left _ (ha j)
  obtain ⟨η, hη⟩ : ∃ η, η = M⁻¹.mulVec a := ⟨_, rfl⟩
  rw [← hη]
  have Ma : ∀ j, a j = η j + ∑ i, ε i j * η i := fun j => by
    have : M.mulVec η = a := by rw [hη, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rw [← this, hM, Matrix.add_mulVec, Matrix.one_mulVec]
    rfl
  have key : f - ∑ i : Fin (n + 1), C (η i) * e i = -(∑ i : Fin (n + 1), C (a i) * (X - 1) ^ (i : ℕ) - f) +
      ∑ i : Fin (n + 1), C (η i) * (∑ j : Fin (n + 1), C (ε i j) * (X - 1) ^ (j : ℕ) - (e i - (X - 1) ^ (i : ℕ))) := by
    simp only [Ma, map_add, map_sum, map_mul, add_mul, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i => C (ε i j) * C (η i) * (X - 1 : R[X]) ^ ((j : Fin (n + 1)) : ℕ))]
    simp only [mul_comm (C (ε _ _)) (C (η _)), mul_assoc]
    ring
  rw [key]
  exact dvd_add ha'.neg_right (Finset.dvd_sum fun i _ => (hε' i).mul_left _)

omit [IsLocalRing R] in
def PowerPolynomialValues (c cd : R[X]) (I : Ideal R) (d : ℕ) : Submodule R R[X] :=
  ((VanishingModuloIdeal cd I).restrictScalars R).map (aeval (X ^ d : R[X])).toLinearMap ⊔ (Ideal.span {c}).restrictScalars R

omit [IsLocalRing R] in
theorem exists_dvd_iff_modByMonic_mem_Nsub {cd : R[X]} {I : Ideal R} {d : ℕ} {a : R[X]} :
    (∃ s, s - 1 ∈ VanishingModuloIdeal cd I ∧ c ∣ a - s.comp (X ^ d)) ↔ a %ₘ c - 1 ∈ PowerPolynomialValues c cd I d := by
  rw [PowerPolynomialValues, Submodule.mem_sup, modByMonic_eq_sub_mul_div a c]
  constructor
  · rintro ⟨s, hs, q, hq⟩
    refine ⟨_, Submodule.mem_map_of_mem (show s - 1 ∈ (VanishingModuloIdeal cd I).restrictScalars R from hs), c * (q - a /ₘ c),
      Ideal.mem_span_singleton.2 (dvd_mul_right _ _), ?_⟩
    rw [AlgHom.toLinearMap_apply, ← comp_eq_aeval, sub_comp, one_comp]; linear_combination -hq
  · rintro ⟨_, hb, z, hz, hq⟩
    obtain ⟨b, hb', rfl⟩ := Submodule.mem_map.1 hb
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hz
    rw [AlgHom.toLinearMap_apply, ← comp_eq_aeval] at hq
    exact ⟨b + 1, by simpa using hb', q + a /ₘ c, by rw [add_comp, one_comp]; linear_combination -hq⟩

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime} {u : F.G → R[X]} {I : Ideal R}

theorem eig_inertia_comp [IsNoetherianRing R] (hmul : ∀ g ∈ Dec v, ∀ h ∈ Dec v, c ∣ u (g * h) - u g * u h)
    (hcont : IsCont R fun g : Dec v => u g %ₘ c) (h1 : c ∣ u 1 - 1) (hd : v.place.IsMoving)
    (ht : v.place.IsTau F.G (tau v)) (hτ : tau v ∈ Dec v) {d : ℕ} {cd : R[X]} (hcd : cd.Monic) (hn : cd.natDegree = n + 1)
    (hdvd : c ∣ cd.comp (X ^ d)) (hI : I ≤ maximalIdeal R) {s₀ : R[X]} (hs₀ : s₀ - 1 ∈ VanishingModuloIdeal cd I)
    (htau : c ∣ u (tau v) - s₀.comp (X ^ d)) {g : F.G} (hg : (g : 𝔾 p) ∈ v.place.I) :
    ∃ s, s - 1 ∈ VanishingModuloIdeal cd I ∧ c ∣ u g - s.comp (X ^ d) := by
  have key {a : R[X]} (h : cd ∣ a) : c ∣ a.comp (X ^ d) := by
    obtain ⟨q, rfl⟩ := h; rw [mul_comp]; exact hdvd.mul_right _
  let T : Subgroup (Dec v) :=
    { carrier := {x | ∃ s, s - 1 ∈ VanishingModuloIdeal cd I ∧ c ∣ u x.1 - s.comp (X ^ d)}
      one_mem' := ⟨1, by simp, by simpa using h1⟩
      mul_mem' := fun {a b} ⟨s, hs, ha⟩ ⟨t, ht, hb⟩ => by
        refine ⟨s * t, ?_, ?_⟩
        · rw [show s * t - 1 = (s - 1) * t + (t - 1) by ring]; exact add_mem (Ideal.mul_mem_right _ _ hs) ht
        · show c ∣ u (a.1 * b.1) - (s * t).comp (X ^ d)
          rw [show u (a.1 * b.1) - (s * t).comp (X ^ d) = (u (a.1 * b.1) - u a.1 * u b.1) +
            ((u a.1 - s.comp (X ^ d)) * u b.1 + s.comp (X ^ d) * (u b.1 - t.comp (X ^ d))) by rw [mul_comp]; ring]
          exact dvd_add (hmul _ a.2 _ b.2) (dvd_add (ha.mul_right _) (hb.mul_left _))
      inv_mem' := fun {a} ⟨s, hs, ha⟩ => by
        obtain ⟨η, -, hη⟩ := VanishingModuloIdeal.near hcd hn (fun i : Fin (n + 1) => s * (X - 1) ^ (i : ℕ)) (fun i => by
          rw [show s * (X - 1) ^ (i : ℕ) - (X - 1) ^ (i : ℕ) = (s - 1) * (X - 1) ^ (i : ℕ) by ring]
          exact Ideal.mul_mem_right _ _ (VanishingModuloIdeal.mono hI hs)) (I := ⊤) (f := 1) (Ideal.mem_sup_right (by simp [Ideal.map_top]))
        obtain ⟨t, ht⟩ : ∃ t, t = ∑ i : Fin (n + 1), C (η i) * (X - 1 : R[X]) ^ (i : ℕ) := ⟨_, rfl⟩
        have st : cd ∣ 1 - s * t := by
          rw [ht, Finset.mul_sum]; simpa [mul_left_comm] using hη
        refine ⟨t, ?_, ?_⟩
        · rw [show t - 1 = -(1 - s * t) - (s - 1) * t by ring]
          exact sub_mem (neg_mem (VanishingModuloIdeal.dvd st _)) (Ideal.mul_mem_right _ _ hs)
        · show c ∣ u a.1⁻¹ - t.comp (X ^ d)
          rw [show u a.1⁻¹ - t.comp (X ^ d) = (1 - s * t).comp (X ^ d) * u a.1⁻¹ + t.comp (X ^ d) * ((u 1 - 1) -
              (u (a.1 * a.1⁻¹) - u a.1 * u a.1⁻¹) - (u a.1 - s.comp (X ^ d)) * u a.1⁻¹) by
            rw [sub_comp, one_comp, mul_comp, mul_inv_cancel]; ring]
          exact dvd_add ((key st).mul_right _)
            ((dvd_sub (dvd_sub h1 (hmul _ a.2 _ (inv_mem a.2))) (ha.mul_right _)).mul_left _) }
  have cl : IsClosed (T : Set (Dec v)) := by
    have e : (T : Set (Dec v)) = {x | u x.1 %ₘ c - 1 ∈ PowerPolynomialValues c cd I d} := Set.ext fun x => exists_dvd_iff_modByMonic_mem_Nsub
    rw [e]
    exact (hcont.sub (IsCont.const _)).isClosed_mem _
  let φ : Dec v →* 𝔾 p := F.G.subtype.comp (Dec v).subtype
  have clH : IsClosed ((T.map φ : Subgroup (𝔾 p)) : Set (𝔾 p)) := by
    rw [Subgroup.coe_map]
    have hF : IsClosed (F.G : Set (𝔾 p)) := Subgroup.isClosed_of_isOpen _ F.K.isOpen
    have hD : IsClosed ((Dec v : Subgroup F.G) : Set F.G) := v.place.isClosed_D.preimage continuous_subtype_val
    exact (hF.isClosedEmbedding_subtypeVal.comp hD.isClosedEmbedding_subtypeVal).isClosedMap _ cl
  have tH : (tau v : 𝔾 p) ∈ T.map φ := ⟨⟨tau v, hτ⟩, ⟨s₀, hs₀, htau⟩, rfl⟩
  obtain ⟨x, hx, e⟩ := ht.I_le hd clH tH ⟨hg, g.2⟩
  have : (x : F.G) = g := Subtype.ext e
  exact this ▸ hx

omit [IsLocalRing R] in
theorem eig_conj (hmul : ∀ g ∈ Dec v, ∀ h ∈ Dec v, c ∣ u (g * h) - u g * u h) (h1 : c ∣ u 1 - 1) {h x : F.G}
    (hh : h ∈ Dec v) (hx : x ∈ Dec v) : c ∣ u (h⁻¹ * x * h) - u x := by
  have a := hmul _ (mul_mem (inv_mem hh) hx) _ hh
  have b := hmul _ (inv_mem hh) _ hx
  have e := hmul _ (inv_mem hh) _ hh
  rw [inv_mul_cancel] at e
  rw [show u (h⁻¹ * x * h) - u x = (u (h⁻¹ * x * h) - u (h⁻¹ * x) * u h) + (u (h⁻¹ * x) - u h⁻¹ * u x) * u h +
    u x * ((u 1 - 1) - (u 1 - u h⁻¹ * u h)) by ring]
  exact dvd_add (dvd_add a (b.mul_right _)) ((dvd_sub h1 e).mul_left _)

end ArtinAllFieldsProofs.YRes2
end
