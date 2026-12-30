import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.Defs
open ArtinSoluble ArtinAllFields.Gal Filter
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem exists_inert (D₁ : Setting p) (T : Finset ℕ) :
    ∃ inert : Finset (Place p), 4 * D₁.F.toSubgroup.index < inert.card ∧
      (inert : Set (Place p)).InjOn (·.prime D₁.F) ∧ ∀ w ∈ inert, InertPrimeConditions D₁ D₁.F T w := by
  obtain ⟨h, hL, he⟩ := D₁.eps_onto (eps p (complexConjugation p))⁻¹
  have hg : complexConjugation p * h ∈ D₁.F := mul_mem D₁.c_mem (D₁.galois.le hL)
  have hgE : complexConjugation p * h ∉ D₁.E.E.toSubgroup := fun m => by
    have := (D₁.E.E.toSubgroup.mul_mem_cancel_right (D₁.L₀_le_E hL)).1 m
    exact D₁.E.complex 1 (by simpa using this)
  let A : Subgroup (𝔾 p) :=
    ((Units.map (PadicInt.toZMod (p := p)).toMonoidHom).comp (eps p).toMonoidHom).ker
  have memA : ∀ x, x ∈ A ↔ (p : ℤ_[p]) ∣ eps p x - 1 := fun x => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    simp [A, MonoidHom.mem_ker, Units.ext_iff]
  let H : Subgroup (𝔾 p) := D₁.F.toSubgroup ⊓ A
  have KH : D₁.K.K.toSubgroup ≤ H := fun x m =>
    ⟨D₁.K_le_F m, (memA x).2 (dvd_trans (dvd_pow_self _ D₁.a_pos.ne') (D₁.K_mu x m))⟩
  have cH : IsClosed (H : Set (𝔾 p)) := H.isClosed_of_isOpen (Subgroup.isOpen_mono KH D₁.K.K.isOpen)
  have gH : complexConjugation p * h ∈ H := ⟨hg, (memA _).2 (by simp [map_mul, he])⟩
  have fK : IsFixedField D₁.K.K.toSubgroup := D₁.fixed_K
  let U : Subgroup GQ := D₁.K.K.toSubgroup.comap (ofAbsGaloisRat p)
  have hU : IsOpen (U : Set GQ) := FixedSeq.isOpen_comap fK
  have one : ∀ b, ∃ w : Place p, InertPrimeConditions D₁ D₁.F T w ∧ ∃ l, b < l ∧ w.char = Germ.const l := fun b => by
    obtain ⟨v, hv, hI, hF⟩ := GQ.chebotarev hU (toAbsoluteGalois p (complexConjugation p * h)) (max b (max p (T.sup id)))
    simp only [max_lt_iff] at hv
    obtain ⟨f, hf⟩ := v.exists_isFrob
    have hc : (Place.ofQ p v).char = Germ.const v.char := Place.char_ofSeq _
    have hIK : (Place.ofQ p v).I ≤ D₁.K.K.toSubgroup := fun x hx => by
      rw [Place.ofQ, Place.I_ofSeq] at hx
      exact (FixedSeq.ofAbsGaloisRat_mem fK).1 (show toAbsoluteGalois p x ∈ U from
        Cheb.toAbsoluteGalois_mem_of_isClosed (U.isClosed_of_isOpen hU) (.of_forall fun _ => hI v rfl) hx)
    have hphi : (ofAbsGaloisRat p f)⁻¹ * (complexConjugation p * h) ∈ D₁.K.K.toSubgroup :=
      (FixedSeq.ofAbsGaloisRat_mem fK).1 (by simpa [map_mul] using (show ofAbsGaloisRat p (f⁻¹ * toAbsoluteGalois p (complexConjugation p * h)) ∈
        D₁.K.K.toSubgroup from hF f hf))
    have hφH : ofAbsGaloisRat p f ∈ H := by
      have := mul_mem gH (inv_mem (KH hphi))
      simpa [mul_assoc] using this
    have hφE : ofAbsGaloisRat p f ∉ D₁.E.E.toSubgroup := fun m => hgE <| by
      simpa using mul_mem m (D₁.K.le hphi)
    have hQ : (Place.ofQ p v).IsFrobQ (ofAbsGaloisRat p f) := Place.isFrobQ_ofSeq (fun _ => hf)
    have hfr := Place.isFrob_top.2 hQ
    have hD : (Place.ofQ p v).D ≤ H := fun x hx =>
      Place.IsFrob.D_le (K := ⊤) hfr cH (fun y k => KH (hIK k.1)) hφH ⟨hx, trivial⟩
    refine ⟨Place.ofQ p v, ⟨⟨_, hc⟩, fun x hx => D₁.K.le (hIK hx), fun hle => hφE (hle ⟨hfr.mem_D, hφH.1⟩),
      fun x hx => (memA x).1 (hD hx.1).2, fun ⟨l, hl, e⟩ => ?_⟩, v.char, hv.1, hc⟩
    have := Germ.const_inj.1 (hc.symm.trans e)
    have : l ≤ T.sup id := Finset.le_sup (f := id) hl
    omega
  have many : ∀ n, ∃ (B : ℕ) (s : Finset (Place p)), s.card = n ∧ (s : Set (Place p)).InjOn Place.char ∧
      ∀ w ∈ s, InertPrimeConditions D₁ D₁.F T w ∧ ∃ l ≤ B, w.char = Germ.const l := fun n => by
    induction n with
    | zero => exact ⟨0, ∅, rfl, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨B, s, hn, hi, hs⟩ := ih
      obtain ⟨w, hw, l, hl, e⟩ := one B
      have new : ∀ u ∈ s, u.char ≠ w.char := fun u hu k => by
        obtain ⟨-, l', hl', e'⟩ := hs u hu
        have := Germ.const_inj.1 (e'.symm.trans (k.trans e))
        omega
      refine ⟨l, insert w s, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem fun m => new w m rfl, hn]
      · rw [Finset.coe_insert, Set.injOn_insert (by simpa using fun m => new w m rfl)]
        exact ⟨hi, fun ⟨u, hu, k⟩ => new u hu k⟩
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | m
        · exact ⟨hw, l, le_rfl, e⟩
        · obtain ⟨ok, l', hl', e'⟩ := hs u m
          exact ⟨ok, l', hl'.trans hl.le, e'⟩
  obtain ⟨_, s, hn, hi, hs⟩ := many (4 * D₁.F.toSubgroup.index + 1)
  refine ⟨s, by omega, fun a ha b hb e => hi ha hb ?_, fun w hw => (hs w hw).1⟩
  simp only at e
  obtain ⟨g, -, rfl⟩ : b ∈ a.prime D₁.F := e ▸ b.mem_prime_self _
  exact (Place.char_smul g a).symm

end ArtinAllFields.EF.LocalAtP.AuxiliaryFields
