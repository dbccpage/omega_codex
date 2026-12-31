import Mathlib
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.FilteredComplement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLattices
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LangTheoremOverTilt
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.Transport
section

open scoped Matrix Pointwise

namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleSubquotient
section ext
variable {R V M : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]

theorem ext_sup (L J : Submodule R V) (π : L →ₗ[R] M) (hπ : ∀ l : L, l.1 ∈ J → π l = 0) :
    ∃ π' : ↥(L ⊔ J) →ₗ[R] M, ∀ (x : ↥(L ⊔ J)) (l : L), x.1 - l.1 ∈ J → π' x = π l := by
  let q : L →ₗ[R] V ⧸ J := J.mkQ ∘ₗ L.subtype
  have hk : LinearMap.ker q ≤ LinearMap.ker π := fun l hl => by
    refine LinearMap.mem_ker.2 (hπ l ?_)
    have : J.mkQ l.1 = 0 := hl
    simpa using this
  let r : ↥(L ⊔ J) →ₗ[R] V ⧸ J := J.mkQ ∘ₗ (L ⊔ J).subtype
  have hr : ∀ (x : ↥(L ⊔ J)) (l : L), x.1 - l.1 ∈ J → r x = q l := fun x l e => by
    change J.mkQ x.1 = J.mkQ l.1
    simpa [Submodule.Quotient.eq] using e
  have hm : ∀ x, r x ∈ LinearMap.range q := fun x => by
    obtain ⟨l, hl, j, hj, e⟩ := Submodule.mem_sup.1 x.2
    exact ⟨⟨l, hl⟩, (hr x ⟨l, hl⟩ (by simpa [← e] using hj)).symm⟩
  refine ⟨(LinearMap.ker q).liftQ π hk ∘ₗ q.quotKerEquivRange.symm.toLinearMap ∘ₗ r.codRestrict _ hm, fun x l e => ?_⟩
  have e1 : r.codRestrict _ hm x = ⟨q l, LinearMap.mem_range_self q l⟩ := Subtype.ext (hr x l e)
  simp only [LinearMap.comp_apply, e1, LinearEquiv.coe_coe]
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  simp
end ext

section lat
variable {R M : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M]
  {m : ℕ}

theorem artin_rees_principal₂ (L : Submodule R (Fin m → R)) (t : R) (ht : t ≠ 0) :
    ∃ s : R, s ≠ 0 ∧ ∀ v ∈ L, (∃ w, v = s • w) → ∃ l ∈ L, v = t • l := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (Ideal.span {t}) L
  refine ⟨t ^ (k + 1), pow_ne_zero _ ht, fun v hv ⟨w, e⟩ => ?_⟩
  have h1 : v ∈ (Ideal.span {t}) ^ (k + 1) • (⊤ : Submodule R (Fin m → R)) ⊓ L := by
    refine ⟨?_, hv⟩
    rw [Ideal.span_singleton_pow, e]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  rw [hk (k + 1) (by omega)] at h1
  simp only [Nat.add_sub_cancel_left, pow_one] at h1
  have h2 : v ∈ Ideal.span {t} • L := Submodule.smul_mono le_rfl inf_le_right h1
  rw [Submodule.ideal_span_singleton_smul] at h2
  obtain ⟨l, hl, e'⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h2
  exact ⟨l, hl, e'.symm⟩

variable {G : Type} [Group G]

theorem lat_main (t : R) (ht : t ≠ 0) (hkill : ∀ x : M, t • x = 0) (σ : G → GL (Fin m) R)
    (hom : ∀ a b, σ (a * b) = σ a * σ b) (L : Submodule R (Fin m → R)) (π : L →ₗ[R] M)
    (hs : Function.Surjective π) (a : G → M → M)
    (hc : ∀ g (v : L), ∃ hv : (σ g).val *ᵥ v.1 ∈ L, π ⟨_, hv⟩ = a g (π v)) :
    ∃ (σ' : G → GL (Fin m) R) (c : Matrix (Fin m) (Fin m) R) (π' : (Fin m → R) →ₗ[R] M),
      c.det ≠ 0 ∧ (∀ g, (σ g).val * c = c * (σ' g).val) ∧ Function.Surjective π' ∧
      ∀ g v, π' ((σ' g).val *ᵥ v) = a g (π' v) := by
  obtain ⟨s, hs0, hAR⟩ := artin_rees_principal₂ L t ht
  let J : Submodule R (Fin m → R) := LinearMap.range (s • (LinearMap.id : (Fin m → R) →ₗ[R] (Fin m → R)))
  have memJ : ∀ v, v ∈ J ↔ ∃ w, v = s • w := fun v =>
    ⟨fun ⟨w, e⟩ => ⟨w, e.symm⟩, fun ⟨w, e⟩ => ⟨w, e.symm⟩⟩
  let L' : Submodule R (Fin m → R) := L ⊔ J
  obtain ⟨π₁, hπ₁⟩ : ∃ π' : ↥L' →ₗ[R] M, ∀ (x : ↥L') (l : L), x.1 - l.1 ∈ J → π' x = π l :=
      ext_sup L J π fun l hl => by
    obtain ⟨l', hl', e⟩ := hAR l.1 l.2 ((memJ _).1 hl)
    have : l = t • (⟨l', hl'⟩ : L) := Subtype.ext e
    rw [this, map_smul, hkill]
  have stJ : ∀ g, ∀ v ∈ J, (σ g).val *ᵥ v ∈ J := fun g v hv => by
    obtain ⟨w, rfl⟩ := (memJ _).1 hv
    exact (memJ _).2 ⟨_, Matrix.mulVec_smul _ _ _⟩
  have st : ∀ g, ∀ v ∈ L', (σ g).val.mulVecLin v ∈ L' := fun g v hv => by
    obtain ⟨l, hl, j, hj, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (hc g ⟨l, hl⟩).1) (Submodule.mem_sup_right (stJ g j hj))
  let Ac : G → (L' →ₗ[R] L') := fun g => (σ g).val.mulVecLin.restrict (st g)
  have h1 : σ 1 = 1 := by
    have := hom 1 1
    rw [one_mul] at this
    exact (left_eq_mul.1 this)
  have Amul : ∀ a b, Ac (a * b) = Ac a ∘ₗ Ac b := fun a b => LinearMap.ext fun x => Subtype.ext (by
    change (σ (a * b)).val *ᵥ x.1 = (σ a).val *ᵥ ((σ b).val *ᵥ x.1)
    rw [hom, Units.val_mul, Matrix.mulVec_mulVec])
  have Aone : Ac 1 = LinearMap.id := LinearMap.ext fun x => Subtype.ext (by
    change (σ 1).val *ᵥ x.1 = x.1
    rw [h1]; simp)
  have sm : ∀ v : Fin m → R, s • v ∈ L' := fun v => Submodule.mem_sup_right ((memJ _).2 ⟨v, rfl⟩)
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin m)) L'
  have hn : n = m := by
    have e1 := Module.finrank_eq_card_basis b
    rw [Fintype.card_fin] at e1
    have e2 : Module.finrank R L' ≤ m := by
      simpa using Submodule.finrank_le L'
    have e3 : m ≤ Module.finrank R L' := by
      let ι : (Fin m → R) →ₗ[R] L' :=
        LinearMap.codRestrict L' (s • LinearMap.id) fun v => sm v
      have inj : Function.Injective ι := fun x y e => by
        have : s • x = s • y := congrArg Subtype.val e
        exact smul_right_injective _ hs0 this
      simpa using LinearMap.finrank_le_finrank_of_injective inj
    omega
  subst hn
  let Φ : L' ≃ₗ[R] (Fin n → R) := b.equivFun
  let c : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => (b j).1 i
  have cv : ∀ x, c *ᵥ x = (Φ.symm x).1 := fun x => by
    funext i
    simp [Φ, c, Matrix.mulVec, dotProduct, Module.Basis.equivFun_symm_apply, mul_comm]
  let Bc : G → ((Fin n → R) →ₗ[R] (Fin n → R)) := fun g => Φ.toLinearMap ∘ₗ Ac g ∘ₗ Φ.symm.toLinearMap
  have Bmul : ∀ a b, Bc (a * b) = Bc a ∘ₗ Bc b := fun a b => LinearMap.ext fun x => by
    simp [Bc, Amul]
  have Bone : Bc 1 = LinearMap.id := LinearMap.ext fun x => by simp [Bc, Aone]
  let σ' : G → GL (Fin n) R := fun g =>
    ⟨LinearMap.toMatrix' (Bc g), LinearMap.toMatrix' (Bc g⁻¹),
      by rw [← LinearMap.toMatrix'_comp, ← Bmul]; simp [Bone],
      by rw [← LinearMap.toMatrix'_comp, ← Bmul]; simp [Bone]⟩
  have σv : ∀ g x, (σ' g).val *ᵥ x = Φ (Ac g (Φ.symm x)) := fun g x => by
    change LinearMap.toMatrix' (Bc g) *ᵥ x = _
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  refine ⟨σ', c, π₁ ∘ₗ Φ.symm.toLinearMap, ?_, fun g => ?_, fun y => ?_, fun g v => ?_⟩
  ·
    let D : Matrix (Fin n) (Fin n) R := Matrix.of fun j i => Φ ⟨s • Pi.single i 1, sm _⟩ j
    have cD : c * D = s • (1 : Matrix (Fin n) (Fin n) R) := by
      ext i k
      have : (c * D) i k = (c *ᵥ (fun j => D j k)) i := rfl
      rw [this, cv]
      have e : (fun j => D j k) = Φ ⟨s • Pi.single k 1, sm _⟩ := rfl
      rw [e, LinearEquiv.symm_apply_apply]
      simp [Matrix.one_apply, Pi.single_apply]
    intro hd
    have := congrArg Matrix.det cD
    rw [Matrix.det_mul, hd, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact pow_ne_zero _ hs0 this.symm
  · refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    simp only [Matrix.toLin'_apply]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, σv, cv, cv, LinearEquiv.symm_apply_apply]
    rfl
  · obtain ⟨l, rfl⟩ := hs y
    refine ⟨Φ ⟨l.1, Submodule.mem_sup_left l.2⟩, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    refine hπ₁ _ l ?_
    change l.1 - l.1 ∈ J
    rw [sub_self]
    exact J.zero_mem
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [σv, LinearEquiv.symm_apply_apply]
    generalize Φ.symm v = w
    obtain ⟨l, hl, j, hj, e⟩ := Submodule.mem_sup.1 w.2
    obtain ⟨hv, e2⟩ := hc g ⟨l, hl⟩
    rw [hπ₁ w ⟨l, hl⟩ (by simpa [← e] using hj), ← e2]
    refine hπ₁ _ _ ?_
    have : (Ac g w).1 = (σ g).val *ᵥ w.1 := rfl
    rw [this, ← e, Matrix.mulVec_add]
    simpa using stJ g j hj
end lat
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleSubquotient
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems IsLocalRing
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleSubquotient
variable {p : ℕ} [Fact p.Prime] {h m : ℕ} {E : PadicCoeffField p}

theorem isFontaineLaffailleRep_lat (fd : FiniteDimensional ℚ_[p] E) (hl : 4 * h + 7 ≤ p) {σ σ' : Γ p → GL (Fin m) (OE E)}
    (H : IsFontaineLaffailleRep h σ) (c : Matrix (Fin m) (Fin m) (OE E)) (hc : c.det ≠ 0)
    (e : ∀ g, (σ g).val * c = c * (σ' g).val) : IsFontaineLaffailleRep h σ' := by
  obtain ⟨X, μ, Y, hf⟩ := H
  obtain ⟨cr, dr, w⟩ := fontaineLaffailleCrystalline_holds p m h E X μ σ Y fd (by omega) hf
  let f : OE E →+* Qp p := (OE E).val.toRingHom
  have hinj : Function.Injective f := Subtype.val_injective
  have hdet : (c.map f).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h0 => hc (hinj (by rw [h0, map_zero]))
  let C : GL (Fin m) (Qp p) := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet
  have hC : ∀ g, toL σ' g = C⁻¹ * toL σ (1⁻¹ * g * 1) * C⁻¹⁻¹ := fun g => by
    have e1 : toL σ g * C = C * toL σ' g := Units.ext (by
      have := congrArg (fun M => M.map f) (e g)
      simp only [Matrix.map_mul] at this
      exact this)
    simp only [inv_one, one_mul, mul_one, inv_inv]
    rw [mul_assoc, e1, inv_mul_cancel_left]
  have R := (local_admissibility_laws p).res m ⊤ ⊤ (toL σ) (toL σ') C⁻¹ 1 isOpen_univ (fun _ _ => trivial) fun g _ => hC g
  have cr' : Crys ⊤ (toL σ') := R.1 cr
  have w' : ∀ γ, HasHT ⊤ (toL σ') γ (Finset.univ.val.map fun i => (μ i : ℤ)) := fun γ =>
    ((R.2.2.2.1 ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ dr)).2 γ _).1 (by rw [mul_one]; exact TameTaylorWilesSystems.Fr.ht_all w γ)
  have ad : BreuilKisin.IsCrystallineWithBasis ⊤ σ' h := (BreuilKisin.int' p E m h ⊤ σ' fd cr'.1).2 ⟨cr', fun γ i hi => by
    have hc' : (Finset.univ.val.map fun i => (μ i : ℤ)).count i ≠ 0 := by rw [w' γ i]; exact hi
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 (Multiset.count_ne_zero.1 hc')
    exact ⟨by positivity, by exact_mod_cast hf.le j⟩⟩
  exact fLess' p m h E σ' fd hl cr'.1 ad

theorem sq_fin (fd : FiniteDimensional ℚ_[p] E) (hl : 4 * h + 7 ≤ p) {M : Type} [AddCommGroup M]
    [Module (OE E) M] (a : Γ p → M → M) (fin : Finite M) (H : IsFontaineLaffailleSubquotient h E M a) : IsFontaineLaffailleQuotient h E M a := by
  obtain ⟨m, σ, L, π, F, hs, hc⟩ := H
  have := TameTaylorWilesSystems.FB.isDiscreteValuationRing_integers₄ (p := p) E
  have F' := F
  obtain ⟨X, μ, Y, hf⟩ := F'
  have ht : ((Nat.card M : ℕ) : OE E) ≠ 0 := fun h0 => by
    have h1 : ((Nat.card M : ℕ) : Qp p) = 0 := congrArg Subtype.val h0
    exact Nat.card_pos.ne' (Nat.cast_eq_zero.1 h1)
  obtain ⟨σ', c, π', hd, e, hs', hc'⟩ := lat_main (G := Γ p) _ ht (fun x => by
    rw [Nat.cast_smul_eq_nsmul, card_nsmul_eq_zero']) σ (fun a b => TameTaylorWilesSystems.AinfFrobeniusEquations.IsFontaineLaffaille.hom (by omega) hf a b) L π hs a hc
  exact ⟨m, σ', π', isFontaineLaffailleRep_lat fd hl F c hd e, hs', hc'⟩
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleSubquotient
end
end
section

namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂
variable (p : ℕ) [Fact p.Prime]

theorem subquotientClosure_holds : SubquotientClosure p := fun h E => ⟨fun _ _ H => FontaineLaffailleSubquotient.sq_self H,
  fun _ _ _ _ _ _ a b f cm => ⟨fun hf H => FontaineLaffailleSubquotient.sq_sub f cm hf H, fun hf H => FontaineLaffailleSubquotient.sq_quot f cm hf H⟩,
  fun ι _ M _ _ a H => FontaineLaffailleSubquotient.sq_pi ι M a H⟩

theorem finiteSubquotientIsQuotient_holds : FiniteSubquotientIsQuotient p := fun _ _ _ _ _ a fd hl fin H => FontaineLaffailleSubquotient.sq_fin fd hl a fin H
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂

end
