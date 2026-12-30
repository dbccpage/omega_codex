import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.LocalCoordinates
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.Basic
import Gln.ArtinConjecture.AllFields.GaloisPoints.ContributingFamilies
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)} {A B R R' : Type} [CommRing A] [IsCNL A] [CommRing B] [IsCNL B] [CommRing R] [CommRing R']

section
variable {v : S.primes} (deep : Deep v.1) (hU : S.HasSplitArtinAndInjectiveUnits) (l1 : HomsTrivialOffAreMultiples S {v.1})
include deep hU l1

theorem exists_twist (x y : ZMod p) : ∃ a : S.U₀, S.kummerClass a (tau v.1) = x ∧ S.kummerClass a (frob v.1) = y := by
  obtain ⟨c, cτ, cφ, -⟩ := deep.marked.exists_coords (K := F.K)
  have : IsCNL ℤ_[p] := {}
  have co := continuous_toAdd.comp c.continuous
  obtain ⟨χ, e⟩ := Mx.exists_desc (A := ℤ_[p]) PadicInt.p_nonunit (K := v.1.D) Set.univ (f := fun g => x.val * (c g).toAdd.1 + y.val * (c g).toAdd.2)
    (fun g h => by simp only [map_mul, toAdd_mul, Prod.fst_add, Prod.snd_add]; ring)
    (IsCont.padic PadicInt.p_nonunit (.id _) ((co.fst.const_mul _).add (co.snd.const_mul _))) (by simp [inertiaOff])
  obtain ⟨η, m, H⟩ := BaseChange₃.exists_hom (S := S) (V := {w | (w ∈ S ∧ w.IsDeep F.G) ∧ F.prime w ≠ v})
    (fun g hg w h => ⟨⟨(S.smul_mem_iff hg).2 h.1.1, h.1.2.smul hg⟩, F.prime_eq_iff.2 ⟨g, hg, Eq.refl (g • w)⟩ ▸ h.2⟩) (fun _ h => h.1)
    (fun η m h => l1 η m fun w hw d => h w.place ⟨⟨S.mem_primes.1 (Finset.mem_sdiff.1 hw).1, d⟩, by simpa using (Finset.mem_sdiff.1 hw).2⟩)
    (χ.comp (S.proj v).toMonoidHom)
  obtain ⟨a, k⟩ := SelmerMatrixPencil.exists_unit hU m
  have key (g) (h : g ∈ Dec v.1) : η g = (χ (toCl _ _ ⟨g, h, g.2⟩)).toAdd := by
    rw [H _ (S.mem_primes.1 v.2) (by simp) g h, S.loc_place, cl_of_mem (show ↑g ∈ v.1.D from ⟨h, g.2⟩)]; simp
  refine ⟨a, ?_, ?_⟩
  · rw [k, key _ (tau_mem deep.not_wild), ← e, cτ _ rfl]; simp [-ZMod.natCast_val, ZMod.natCast_zmod_val]
  · rw [k, key _ (frob_mem _), ← e, cφ _ rfl]; simp [-ZMod.natCast_val, ZMod.natCast_zmod_val]

theorem frob_mem_of_units (N : Subgroup v.1.H) (pow : ∀ x, x ^ p ∈ N) (un : ∀ a ∈ S.U₀, S.proj v a ∈ N) : cl _ _ (frob v.1) ∈ N := by
  set τ : v.1.H := cl _ _ (tau v.1)
  set φ : v.1.H := cl _ _ (frob v.1)
  have gen (h : v.1.H) : ∃ (i k : ℤ) (x : _), h = τ ^ i * φ ^ k * x ^ p := by
    let K : Subgroup v.1.H := .closure {τ, φ} ⊔ (powMonoidHom (p ^ 1)).range
    have c := K.isClosed_of_isOpen (Subgroup.isOpen_mono le_sup_right (IsFiniteZpModule.isOpen_range_pow _ 1))
    have mem {g} (h : g ∈ v.1.D) (e : cl v.1.D .univ g ∈ ({τ, φ} : Set _)) : g ∈ (K.comap (toCl _ _).toMonoidHom).map (Subgroup.subtype _) :=
      ⟨⟨g, h⟩, show toCl v.1.D .univ ⟨g, h⟩ ∈ K from cl_of_mem (S := .univ) h ▸ Subgroup.mem_sup_left (Subgroup.subset_closure e), rfl⟩
    obtain ⟨g, rfl⟩ := toCl_surjective _ _ h
    obtain ⟨g', m, e⟩ := deep.marked.toIsOver.D_le (K := F.K) (H := (K.comap (toCl _ _).toMonoidHom).map (Subgroup.subtype _))
      ((v.1.place.isClosed_D.inter F.K.isClosed).isClosedMap_subtype_val _ (c.preimage (toCl v.1.D _).continuous))
      (mem ⟨tau_mem deep.not_wild, (tau v.1).2⟩ (.inl rfl)) (mem ⟨frob_mem v.1, (frob v.1).2⟩ (.inr rfl)) g.2
    obtain rfl := Subtype.ext e
    obtain ⟨y, hy, _, ⟨x, rfl⟩, e⟩ := Subgroup.mem_sup.1 m
    obtain ⟨i, k, rfl⟩ := Subgroup.mem_closure_pair.1 hy
    exact ⟨i, k, x, by simpa using e.symm⟩
  choose a a1 a2 using fun x : ZMod p × ZMod p => exists_twist deep hU l1 x.1 x.2
  choose i k r e using fun x => gen (S.proj v (a x))
  have cast {i k : ℤ} (h : (i : ZMod p) = k) : ∃ r, i = k + r * p := ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 h.symm).imp fun _ _ => by linarith
  have inj : Function.Injective fun x => ((i x : ZMod p), (k x : ZMod p)) := fun x y h => by
    obtain ⟨⟨s, hs⟩, t, ht⟩ := (Prod.mk.inj h).imp cast cast
    have m := div_mem (a x).2.1 (a y).2.1
    have z := (BaseChange₃.van_kummerClass_iff_of_hypU hU m v).2 ⟨τ ^ s * φ ^ t * r x / r y, Additive.ofMul.injective <| by
      simp only [map_div, e, hs, ht, ofMul_pow, ofMul_zpow, ofMul_mul, ofMul_div]; module⟩
    have := BaseChange₃.kummerClass_mul_of_hypU hU m (a y).2.1
    rw [div_mul_cancel] at this
    exact Prod.ext (by simpa [a1, z _ (tau_mem deep.not_wild)] using congrFun this (tau v.1)) (by simpa [a2, z _ (frob_mem _)] using congrFun this (frob v.1))
  obtain ⟨x, h⟩ := Finite.surjective_of_injective inj ((0 : ℤ), (1 : ℤ))
  obtain ⟨⟨s, hs⟩, t, ht⟩ := (Prod.mk.inj h).imp cast cast
  convert div_mem (un _ (a x).2) (pow (τ ^ s * φ ^ t * r x)) using 1
  exact Additive.ofMul.injective <| by simp only [e, hs, ht, ofMul_pow, ofMul_zpow, ofMul_mul, ofMul_div]; module
end

variable {Λ U : Type} [CommRing Λ] (𝓔 : Eis Λ U) {Y Z : Λ}

theorem prime_pair [IsLocalRing Λ] (sm : IsCoord ![(p : Λ)]) (mY : Y ∈ maximalIdeal Λ) (mZ : Z ∈ maximalIdeal Λ) {a c}
    (aY : IsUnit (𝓔.der a Y)) (cY : (p : Λ) ∣ 𝓔.der c Y) (cZ : IsUnit (𝓔.der c Z)) : (Ideal.span {Y, Z}).IsPrime ∧ (p : Λ) ∉ Ideal.span {Y, Z} := by
  have mp : (p : Λ) ∈ maximalIdeal Λ := sm.2.1 0
  have key {x y z} (h : x * p + (y * Y + z * Z) ∈ maximalIdeal Λ ^ 2) : y ∈ maximalIdeal Λ ∧ z ∈ maximalIdeal Λ := by
    have d (a) : 𝓔.der a (x * p + (y * Y + z * Z)) ∈ maximalIdeal Λ := by
      rw [pow_two] at h
      refine Submodule.mul_induction_on h (fun x hx y hy => ?_) fun _ _ x y => map_add (𝓔.der a) _ _ ▸ add_mem x y
      rw [Derivation.leibniz]; exact add_mem (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_right _ _ hy)
    replace cY := Ideal.mem_of_dvd _ cY mp
    simp only [← residue_eq_zero_iff, ← residue_ne_zero_iff_isUnit, map_natCast] at *
    have : residue Λ z = 0 := by simpa [mp, mY, mZ, cY, cZ, -residue_eq_zero_iff] using d c
    simpa [mp, mY, mZ, aY, this, -residue_eq_zero_iff] using d a
  refine ⟨?_, fun h => ?_⟩
  · rw [← range_cons_cons_empty Y Z ![]]
    exact ConeAux.coord_prime ⟨sm.1, Fin.forall_fin_two.2 ⟨mY, mZ⟩, fun c h => Fin.forall_fin_two.2 (key (x := 0) (by simpa using h))⟩
  obtain ⟨y, z, e⟩ := Ideal.mem_span_pair.1 h
  have := key (x := -1) (y := y) (z := z) (by simp [e])
  exact sm.2.2 1 (by simpa [e, pow_two] using add_mem (Ideal.mul_mem_mul this.1 mY) (Ideal.mul_mem_mul this.2 mZ)) 0 isUnit_one

theorem crossing_alg [IsDomain R] (h : Λ →+* R) (hp : (p : R) = 0) {y : Ideal R} [y.IsPrime] (sm : IsCoord ![(p : Λ)])
    (mL : 𝓔.L ∈ Ideal.span {Y, Z}) (mL' : 𝓔.L' ∈ Ideal.span {Y, Z}) (hL : h 𝓔.L = 0) (hL' : h 𝓔.L' = 0) (ne : h Y ≠ 0) (mY : h Y ∈ y) (dvd : h Y ∣ h Z)
    {a c a₀ a₁ a₂} (aY : IsUnit (𝓔.der a Y)) (cY : (p : Λ) ∣ 𝓔.der c Y) (cZ : IsUnit (𝓔.der c Z)) (h₀ : h (𝓔.dL a₀) ∉ y)
    (h₁ : (p : Λ) ∣ 𝓔.der a₁ Y ∧ (p : Λ) ∣ 𝓔.der a₁ Z) (h₂ : (p : Λ) ∣ 𝓔.der a₂ Y ∧ (p : Λ) ∣ 𝓔.der a₂ Z)
    (wr : ∀ r, h (𝓔.dL a₁) * h (𝓔.der a₂ 𝓔.L') - h (𝓔.dL a₂) * h (𝓔.der a₁ 𝓔.L') = h Y ^ 2 * r → IsUnit r) :
    (∃ s ∉ y.comap h, ∃ g, s * 𝓔.L' - Y * g ∈ Ideal.span {(p : Λ), 𝓔.L} ∧ CoordAt (y.comap h) ![(p : Λ), 𝓔.L, Y, g] ∧
      ∃ a b, 𝓔.dL a * 𝓔.der b g - 𝓔.dL b * 𝓔.der a g ∉ y.comap h) ∧
    ∀ a, (p : Λ) ∣ 𝓔.der a Y ∧ (p : Λ) ∣ 𝓔.der a Z → (∀ r, h (𝓔.dL a) = h Y * r → IsUnit r) →
      ∃ c ∉ y.comap h, ∃ c' ∉ y.comap h, c * 𝓔.dL a - c' * Y ∈ Ideal.span {(p : Λ), 𝓔.L} := by
  obtain ⟨s, hs⟩ := dvd
  have p0 {x} (d : (p : Λ) ∣ x) : h x = 0 := by simpa [hp] using map_dvd h d
  have dec {L} (m : L ∈ Ideal.span {Y, Z}) (z : h L = 0) : ∃ u w, L = u * Y + w * Z ∧ h u = -s * h w ∧
      ∀ a, (p : Λ) ∣ 𝓔.der a Y ∧ (p : Λ) ∣ 𝓔.der a Z → h (𝓔.der a L) = h Y * (h (𝓔.der a u) + s * h (𝓔.der a w)) := by
    obtain ⟨u, w, rfl⟩ := Ideal.mem_span_pair.1 m
    exact ⟨u, w, rfl, mul_left_cancel₀ ne (by simp [hs] at z; linear_combination z), fun a t => by simp [p0 t.1, p0 t.2, hs]; ring⟩
  obtain ⟨u, w, e, hu, d⟩ := dec mL hL
  obtain ⟨u', w', e', hu', d'⟩ := dec mL' hL'
  let q := Ideal.Quotient.mk y
  have Q {x} : x ∈ y ↔ q x = 0 := Ideal.Quotient.eq_zero_iff_mem.symm
  have Q' {x} : x ∈ y.comap h ↔ q (h x) = 0 := Q
  replace aY := ((aY.map h).map q).ne_zero
  replace cZ := ((cZ.map h).map q).ne_zero
  simp only [Eis.dL, Q, Q'] at mY h₀ wr ⊢
  have hw : q (h w) ≠ 0 := fun z => h₀ (by simp [e, hu, hs, mY, z])
  refine ⟨⟨w, hw, w * u' - u * w', Ideal.mem_span_pair.2 ⟨0, w', by rw [e, e']; ring⟩, ?_⟩,
    fun a t H => ⟨w, hw, w * 𝓔.der a u - u * 𝓔.der a w, ?_, ?_⟩⟩
  · obtain ⟨k, t, kg⟩ : ∃ k, ((p : Λ) ∣ 𝓔.der k Y ∧ (p : Λ) ∣ 𝓔.der k Z) ∧ q (h (𝓔.der k (w * u' - u * w'))) ≠ 0 := by
      by_contra! H
      let T (a u w) := h (𝓔.der a u) + s * h (𝓔.der a w)
      refine mul_ne_zero hw ((wr (T a₁ u w * T a₂ u' w' - T a₂ u w * T a₁ u' w') (by rw [d _ h₁, d _ h₂, d' _ h₁, d' _ h₂]; ring)).map q).ne_zero ?_
      linear_combination (norm := (simp only [T, map_sub, map_add, map_mul, map_neg, Derivation.leibniz, smul_eq_mul, hu, hu']; ring1))
        q (T a₁ u w) * H _ h₂ - q (T a₂ u w) * H _ h₁
    have hg : h (w * u' - u * w') = 0 := by simp [hu, hu']; ring
    generalize w * u' - u * w' = g at *
    have cL : q (h (𝓔.der c 𝓔.L)) ≠ 0 := by simp [e, p0 cY, hs, mY, hw, cZ]
    refine ⟨ConeAux.Ind.coordAt (der := 𝓔.der) ⟨fun i => Q'.2 (by fin_cases i <;> simp [hL, mY, hg]), fun r => ?_⟩ (SelmerMatrixPencil.coordAt_of_isCoord sm (by simp [hp])),
      c, k, by simp [d _ t, mY, cL, kg]⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left r
    simp only [Function.comp, Fin.sum_univ_three, ← map_mul, ← map_add, Ideal.Quotient.eq_zero_iff_mem (I := y.comap h), Q']
    intro H i
    have r2 : q (h (r 2)) = 0 := by simpa [d _ t, mY, p0 t.1, kg] using H k
    have r0 : q (h (r 0)) = 0 := by simpa [r2, p0 cY, cL] using H c
    have r1 : q (h (r 1)) = 0 := by simpa [r2, r0, aY] using H a
    fin_cases i <;> assumption
  · exact ne_of_eq_of_ne (by simp [hu]; ring) (mul_ne_zero hw ((H _ (d a t)).map q).ne_zero)
  obtain ⟨⟨x, hx⟩, z, hz⟩ := t
  exact Ideal.mem_span_pair.2 ⟨w * (u * x + w * z), 𝓔.der a w, by simp [e, hx, hz]; ring⟩

end ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
