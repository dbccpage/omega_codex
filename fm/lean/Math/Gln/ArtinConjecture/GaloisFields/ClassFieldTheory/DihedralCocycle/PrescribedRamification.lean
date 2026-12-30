import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.PoitouTate
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.LocalNonPower
set_option autoImplicit false
open scoped NumberField Pointwise
open CharactersWithLocalConditions IsDedekindDomain NumberField

noncomputable section
namespace ArtinGaloisProofs.DihedralFieldConstruction

lemma plc_eq_iff₂ {k : Fld} [NumberField k] {P Q : Ideal Zb} [P.IsMaximal] [Q.IsMaximal] :
    placeUnderMaximalIdeal₃ k P = placeUnderMaximalIdeal₃ k Q ↔ P.under (𝓞 k) = Q.under (𝓞 k) :=
  ⟨fun h => congrArg HeightOneSpectrum.asIdeal h, fun h => HeightOneSpectrum.ext h⟩

lemma ord_dvd_of_pow {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) {r : ℕ} (u : kˣ)
    (w : (v.adicCompletion k)ˣ) (hw : loc v u = w ^ r) : (r : ℤ) ∣ ord v u := by
  rw [ord_eq, hw, Units.val_pow_eq_pow_val, map_pow, WithZero.log_pow, dvd_neg, nsmul_eq_mul]
  exact dvd_mul_right _ _

theorem exists_xi (hC : Chebotarev) {k₀ k N : Fld} [NumberField k₀] [NumberField k]
    [FiniteDimensional ℚ N] (hk₀ : k₀ ≤ k) (hkN : k ≤ N) {r : ℕ} (hr : r.Prime)
    (hμ : ∀ z : Qb, z ^ r = 1 → z ∈ N) (Bad : Finset ℕ) (hBad : ∀ p ∈ Bad, p.Prime) (hrB : r ∈ Bad)
    (P₀ : Ideal Zb) [P₀.IsMaximal] (hrP₀ : (r : Zb) ∉ P₀) (ℓ₀ : ℕ) (hℓB : ℓ₀ ∈ Bad)
    (hℓP : (ℓ₀ : Zb) ∈ P₀) (hs0 : Dec P₀ ⊓ Gal k ≤ Gal N) :
    ∃ (ξ : Gal k →* Multiplicative (ZMod r)) (N' : Fld) (T : Finset (Ideal Zb)),
      FiniteDimensional ℚ N' ∧ (∀ g : Gal k, (g : G) ∈ Gal N' → ξ g = 1) ∧
      (∀ Q ∈ T, Q.IsMaximal ∧ (∀ p ∈ Bad, (p : Zb) ∉ Q) ∧ Dec Q ⊓ Gal k₀ ≤ Gal N) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (r : Zb) ∈ P → ∀ g : Gal k, (g : G) ∈ Dec P → ξ g = 1) ∧
      (∃ g : Gal k, (g : G) ∈ Ine P₀ ∧ ξ g ≠ 1) ∧
      (∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) ≠ P₀.under (𝓞 k) →
        (∀ Q ∈ T, P.under (𝓞 k) ≠ Q.under (𝓞 k)) → ∀ g : Gal k, (g : G) ∈ Ine P → ξ g = 1) := by
  classical
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨Sr, hSr⟩ := exists_places k {r} (by simpa using hr)
  have hSr' : ∀ (P : Ideal Zb) [P.IsMaximal], placeUnderMaximalIdeal₃ k P ∈ Sr ↔ (r : Zb) ∈ P := fun P _ => by
    rw [hSr]; simp only [Finset.mem_singleton, exists_eq_left]; exact nat_mem_under k P r
  obtain ⟨U, hU⟩ := vFinite k r hr.pos (insert (placeUnderMaximalIdeal₃ k P₀) Sr)
  choose y hy using fun u : kˣ => IsAlgClosed.exists_pow_nat_eq ((u : k) : Qb) hr.pos
  choose Q hQ hQB hQs hQy using fun u : kˣ => exists_t hC (hk₀.trans hkN) Bad hBad (y u)
  let T := U.image Q
  let Tk := U.image fun u => placeUnderMaximalIdeal₃ k (Q u)
  obtain ⟨ψ, hψ1, x₀, hx₀, hψx⟩ := exists_psi (k := k) (P := P₀) hr hrP₀ hs0 hμ
  have hQr : ∀ u, (r : Zb) ∉ Q u := fun u => hQB u r hrB
  have hTv₀ : placeUnderMaximalIdeal₃ k P₀ ∉ Tk := fun h => by
    obtain ⟨u, -, e⟩ := Finset.mem_image.1 h
    have := hQ u
    have e' : (Q u).under (𝓞 k) = P₀.under (𝓞 k) := congrArg HeightOneSpectrum.asIdeal e
    exact hQB u ℓ₀ hℓB ((nat_mem_under k (Q u) ℓ₀).1 (by rw [e']; exact (nat_mem_under k P₀ ℓ₀).2 hℓP))
  have hTSr : ∀ t ∈ Tk, t ∉ Sr := fun t ht h => by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ht
    have := hQ u
    exact hQr u ((hSr' (Q u)).1 h)
  have hv₀Sr : placeUnderMaximalIdeal₃ k P₀ ∉ Sr := fun h => hrP₀ ((hSr' P₀).1 h)
  have hd : Disjoint (insert (placeUnderMaximalIdeal₃ k P₀) Sr) Tk := Finset.disjoint_left.2 fun v hv hT => by
    rcases Finset.mem_insert.1 hv with rfl | h
    · exact hTv₀ hT
    · exact hTSr v hT h
  let S := insert (placeUnderMaximalIdeal₃ k P₀) Sr ∪ Tk
  let A : Subgroup kˣ :=
    { carrier := {u | ∀ v ∉ S, (r : ℤ) ∣ ord v u}
      mul_mem' := fun {a b} ha hb v hv => by rw [ord_mul]; exact (ha v hv).add (hb v hv)
      one_mem' := fun v _ => by simp [ord]
      inv_mem' := fun {a} ha v hv => by rw [ord_inv]; exact (ha v hv).neg_right }
  let f : A →* (∀ t : Tk, (t.1.adicCompletion k)ˣ) := MonoidHom.pi fun t => (loc t.1).comp A.subtype
  let l : A →* Multiplicative (ZMod r) := (ψ.comp (loc (placeUnderMaximalIdeal₃ k P₀))).comp A.subtype
  obtain ⟨m, hm⟩ := extend_mul hr f l (by
    rintro ⟨u, hu⟩ ⟨z, hz⟩
    have hz' : ∀ t ∈ Tk, ∃ w, loc t u = w ^ r := fun t ht => ⟨z ⟨t, ht⟩, congrFun hz ⟨t, ht⟩⟩
    have hV : ∀ v ∉ insert (placeUnderMaximalIdeal₃ k P₀) Sr, (r : ℤ) ∣ ord v u := fun v hv => by
      by_cases hT : v ∈ Tk
      · obtain ⟨w, hw⟩ := hz' v hT; exact ord_dvd_of_pow v u w hw
      · exact hu v (by simp only [S, Finset.mem_union, not_or]; exact ⟨hv, hT⟩)
    obtain ⟨u₀, hu₀, b, rfl⟩ := hU u hV
    have hyN : y u₀ ∈ N := by
      by_contra hc
      have := hQ u₀
      obtain ⟨φ, hφ, hne⟩ := hQy u₀ hc
      have hφN : φ ∈ Gal N := hQs u₀ hφ
      obtain ⟨w, hw⟩ := hz' _ (Finset.mem_image_of_mem _ hu₀)
      refine hne (fix_of_loc (hQr u₀) u₀ (w / loc _ b) ?_ (hy u₀) (Gal_anti hkN hφN) hφ.1
        fun e he => NumberField.RingOfIntegers.ext (mem_Gal.1 hφN _ (hμ _ ?_)))
      · rw [div_pow, ← hw, map_mul, map_pow, mul_div_cancel_right]
      · exact congrArg Subtype.val he
    change ψ (loc (placeUnderMaximalIdeal₃ k P₀) (u₀ * b ^ r)) = 1
    exact hψ1 _ (y u₀ * ((b : k) : Qb)) (N.mul_mem hyN (hkN (b : k).2)) (by rw [mul_pow, hy]; simp))
  let χ : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ →* Multiplicative (ZMod r) := fun v =>
    if h : v ∈ Tk then (m.comp (MonoidHom.mulSingle (fun t : Tk => (t.1.adicCompletion k)ˣ) ⟨v, h⟩))⁻¹
    else Pi.mulSingle (M := fun v : HeightOneSpectrum (𝓞 k) => (v.adicCompletion k)ˣ →* Multiplicative (ZMod r)) (placeUnderMaximalIdeal₃ k P₀) ψ v
  have hχ1 : ∀ v, v ∉ Tk → v ≠ placeUnderMaximalIdeal₃ k P₀ → χ v = 1 := fun v h1 h2 => by
    simp only [χ, dif_neg h1]; exact Pi.mulSingle_eq_of_ne h2 _
  have hχ0 : χ (placeUnderMaximalIdeal₃ k P₀) = ψ := by simp only [χ, dif_neg hTv₀]; exact Pi.mulSingle_eq_same _ _
  obtain ⟨ξ, N', hN', h1, hun, hdec, hine⟩ := ptr hr S χ (by
    intro u hu
    rw [Finset.prod_union hd, Finset.prod_insert hv₀Sr, hχ0,
      Finset.prod_eq_one (fun v hv => by
        rw [hχ1 v (fun h => hTSr v h hv) (fun e => hv₀Sr (e ▸ hv))]; rfl), mul_one,
      ← Finset.prod_coe_sort Tk]
    have e1 : ψ (loc (placeUnderMaximalIdeal₃ k P₀) u) = m (f ⟨u, hu⟩) := (hm ⟨u, hu⟩).symm
    have e2 : ∀ t : Tk, χ t (loc t u) = (m (Pi.mulSingle t (f ⟨u, hu⟩ t)))⁻¹ := fun t => by
      simp only [χ, dif_pos t.2]; rfl
    simp_rw [e2]
    rw [e1, Finset.prod_inv_distrib, ← map_prod, Finset.univ_prod_mulSingle, mul_inv_cancel])
  refine ⟨ξ, N', T, hN', h1, fun Q' hQ' => ?_, fun P hP hrP g hg => ?_, ?_, fun P hP h0 hT g hg => ?_⟩
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hQ'
    exact ⟨hQ u, hQB u, hQs u⟩
  · have hv : placeUnderMaximalIdeal₃ k P ∈ Sr := (hSr' P).2 hrP
    obtain ⟨x, hx⟩ := hdec (placeUnderMaximalIdeal₃ k P) (Finset.mem_union_left _ (Finset.mem_insert_of_mem hv)) P hP rfl g hg
    rw [hx, hχ1 _ (fun h => hTSr _ h hv) (fun e => hv₀Sr (e ▸ hv))]; simp
  · obtain ⟨g, hg, hgx⟩ := hine (placeUnderMaximalIdeal₃ k P₀) (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) P₀
      inferInstance rfl x₀ hx₀
    refine ⟨g, hg, ?_⟩
    rw [hgx, hχ0]; exact fun h => hψx (inv_eq_one.1 h)
  · have hv0 : placeUnderMaximalIdeal₃ k P ≠ placeUnderMaximalIdeal₃ k P₀ := fun e => h0 (plc_eq_iff₂.1 e)
    have hvT : placeUnderMaximalIdeal₃ k P ∉ Tk := fun h => by
      obtain ⟨u, hu, e⟩ := Finset.mem_image.1 h
      have := hQ u
      exact hT (Q u) (Finset.mem_image_of_mem _ hu) (plc_eq_iff₂.1 e).symm
    by_cases hv : placeUnderMaximalIdeal₃ k P ∈ Sr
    · obtain ⟨x, hx⟩ := hdec (placeUnderMaximalIdeal₃ k P) (Finset.mem_union_left _ (Finset.mem_insert_of_mem hv)) P hP rfl
        g (Ine_le_Dec P hg)
      rw [hx, hχ1 _ hvT hv0]; simp
    · exact hun (placeUnderMaximalIdeal₃ k P) (by simp only [S, Finset.mem_union, Finset.mem_insert, not_or]; exact ⟨⟨hv0, hv⟩, hvT⟩)
        P hP rfl g hg
end ArtinGaloisProofs.DihedralFieldConstruction
