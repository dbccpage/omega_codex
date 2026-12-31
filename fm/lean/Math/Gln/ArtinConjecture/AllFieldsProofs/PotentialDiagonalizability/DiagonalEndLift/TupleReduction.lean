import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.SubdivisionDefs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DiagonalEndLift.Tuples
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalDatumLift
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def IsInvertibleOverSubalgebra {E : PadicCoeffField p} (S : Subalgebra (OE E) (IntegersTensorAinf E)) (g : GL (Fin n) (IntegersTensorAinf E)) : Prop :=
  (∀ i j, g.val i j ∈ S) ∧ ∀ i j, (g⁻¹).val i j ∈ S

theorem mulIn {E : PadicCoeffField p} (S : Subalgebra (OE E) (IntegersTensorAinf E)) {A B : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)}
    (hA : ∀ i j, A i j ∈ S) (hB : ∀ i j, B i j ∈ S) (i j) : (A * B) i j ∈ S := by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (hA i k) (hB k j)

theorem IsInvertibleOverSubalgebra.mul {E : PadicCoeffField p} {S : Subalgebra (OE E) (IntegersTensorAinf E)} {g h : GL (Fin n) (IntegersTensorAinf E)} (hg : IsInvertibleOverSubalgebra S g) (hh : IsInvertibleOverSubalgebra S h) :
    IsInvertibleOverSubalgebra S (g * h) :=
  ⟨by rw [Units.val_mul]; exact mulIn S hg.1 hh.1, by rw [mul_inv_rev, Units.val_mul]; exact mulIn S hh.2 hg.2⟩

theorem IsInvertibleOverSubalgebra.one {E : PadicCoeffField p} {S : Subalgebra (OE E) (IntegersTensorAinf E)} : IsInvertibleOverSubalgebra S (1 : GL (Fin n) (IntegersTensorAinf E)) := by
  constructor <;> intro i j <;> simp only [inv_one, Units.val_one, Matrix.one_apply] <;> split_ifs <;> simp

theorem IsInvertibleOverSubalgebra.dgU {E : PadicCoeffField p} {S : Subalgebra (OE E) (IntegersTensorAinf E)} (v : Fin n → (IntegersTensorAinf E)ˣ) (h : ∀ l, (v l).val ∈ S)
    (h' : ∀ l, (v l)⁻¹.val ∈ S) : IsInvertibleOverSubalgebra S (PadicHodge.dgU v) := by
  constructor <;> intro i j <;> simp only [PadicHodge.dgU, Units.inv_mk, Matrix.diagonal_apply] <;> split_ifs <;>
    first
    | exact h i
    | exact h' i
    | exact zero_mem S

variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {N : ℕ}

theorem red_val (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (hh : ∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u ∧ (h i)⁻¹.val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u) (ψ : SpecialFibreComponents E) (i : Fin (N + 1)) :
    (X.red st h ψ i).val.map X.S.subtype = (h i).val.map (PadicHodge.red ψ) := by
  refine Classical.epsilon_spec (p := fun g : GL (Fin n) X.S => g.val.map X.S.subtype = (h i).val.map (PadicHodge.red ψ)) ?_
  have inj : Function.Injective fun A : Matrix (Fin n) (Fin n) X.S => A.map X.S.subtype :=
    Matrix.map_injective Subtype.val_injective
  let a : Matrix (Fin n) (Fin n) X.S := fun x y => ⟨_, X.redS ψ _ (hh i x y).1⟩
  let b : Matrix (Fin n) (Fin n) X.S := fun x y => ⟨_, X.redS ψ _ (hh i x y).2⟩
  have ea : a.map X.S.subtype = (h i).val.map (PadicHodge.red ψ) := rfl
  have eb : b.map X.S.subtype = (h i)⁻¹.val.map (PadicHodge.red ψ) := rfl
  refine ⟨⟨a, b, inj ?_, inj ?_⟩, rfl⟩ <;>
    simp only [Matrix.map_mul, ea, eb, ← Units.val_mul, mul_inv_cancel, inv_mul_cancel] <;>
    rw [← Matrix.map_mul, ← Units.val_mul] <;> simp

theorem mat_sub (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E))
    (hh : ∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u ∧ (h i)⁻¹.val a b ∈ BreuilKisinCoeffSubmodule 𝒦 E X.u) (ψ : SpecialFibreComponents E) :
    ((X.sf n st).mat (X.red st h) ψ).map X.S.subtype = (X.mat st h).map (PadicHodge.red ψ) := by
  show _ = (X.mat st h).map (PadicHodge.red ψ).toRingHom
  simp only [SpecialFibreDatum.mat, DistinguishedElementData.mat, DistinguishedElementData.sf, tupleProduct_map, partialDiagonal_map]
  congr 1
  funext i
  exact red_val X st h hh ψ i

theorem mem_of_mul {F : Type} [CommRing F] [IsDomain F] (S : Subring F) [IsDiscreteValuationRing S] (u : S)
    (hu : Irreducible u) (hu' : ¬ IsUnit (u : F)) {c x : S} (hc : c ≠ 0) {y : F} (e : (x : F) = c * y) : y ∈ S := by
  have hc' : (c : F) ≠ 0 := fun h => hc (Subtype.ext h)
  rcases ValuationRing.cond c x with ⟨s, hs | hs⟩
  · have e' := congrArg Subtype.val hs
    simp only [Subring.coe_mul, e] at e'
    rw [mul_left_cancel₀ hc' e'.symm]
    exact s.2
  · have e' := congrArg Subtype.val hs
    simp only [Subring.coe_mul, e] at e'
    have h1 : (s : F) * y = 1 := mul_left_cancel₀ hc' (by rw [mul_one]; linear_combination e')
    rcases em (IsUnit s) with hs' | hs'
    · obtain ⟨t, rfl⟩ := hs'
      have := congrArg Subtype.val t.inv_mul
      simp only [Subring.coe_mul, Subring.coe_one] at this
      rw [show y = ((t⁻¹ : Sˣ) : S).1 from mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1)
        (h1.trans (by rw [mul_comm]; exact this.symm))]
      exact SetLike.coe_mem _
    · have hm : s ∈ IsLocalRing.maximalIdeal S := hs'
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer u).1 hu, Ideal.mem_span_singleton] at hm
      obtain ⟨r, rfl⟩ := hm
      refine absurd ?_ hu'
      simp only [Subring.coe_mul] at h1
      exact .of_mul_eq_one ((r : F) * y) (by rw [← mul_assoc]; exact h1)

theorem nu (X : DistinguishedElementData 𝒦 E) : ¬ IsUnit X.u := fun hu => by
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have h := congrArg nF hv
  rw [tiltNorm_mul₂, tiltNorm_one₃] at h
  have h1 := X.u1
  have h2 : nF v ≤ 1 := tiltNorm_le_one₃ v
  nlinarith [tiltNorm_nonneg₄ v, tiltNorm_nonneg₄ X.u]

variable {𝒦₁ E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦₁] [FiniteDimensional ℚ_[p] E₁] {N₁ : ℕ}

theorem prevComponent_injective {E : PadicCoeffField p} : Function.Injective (frobeniusInvComponent : SpecialFibreComponents E → SpecialFibreComponents E) := fun a b e =>
  AlgHom.ext fun x => (frobeniusEquiv (Fl p) p).symm.injective (by exact DFunLike.congr_fun e x)

theorem isUnbrokenTuple_transfer (X : DistinguishedElementData 𝒦 E) (X₁ : DistinguishedElementData 𝒦₁ E₁) (hEE : E ≤ E₁) (hS : X.S ≤ X₁.S)
    (st : Fin N → SgK 𝒦 E × ℕ) (st₁ : Fin N₁ → SgK 𝒦₁ E₁ × ℕ)
    (z : (X.sf n st).Tp X.S) (z₁ : (X₁.sf n st₁).Tp X₁.S)
    (hz : ∀ ψ : SpecialFibreComponents E₁, ((X₁.sf n st₁).mat z₁ ψ).map X₁.S.subtype =
      ((X.sf n st).mat z (ψ.comp (inc hEE))).map X.S.subtype)
    (hc : ∀ i, ∀ ψ : SpecialFibreComponents E₁, ∃ c : Fl p, ∏ τ, PadicHodge.red (ψ.comp (inc hEE)) (X.ξ τ) ^ sLeast i (lamOfK n st τ) =
      c * ∏ τ, PadicHodge.red ψ (X₁.ξ τ) ^ sLeast i (lamOfK n st₁ τ))
    (hu : X.IsUnbrokenTuple st z) : X₁.IsUnbrokenTuple st₁ z₁ := by
  intro i hi hin
  obtain ⟨Bm, hB, hN⟩ := hu i hi hin
  choose c hc using hc i
  have semi : ∀ ψ : SpecialFibreComponents E₁, (frobeniusInvComponent ψ).comp (inc hEE) = frobeniusInvComponent (ψ.comp (inc hEE)) := fun ψ => AlgHom.ext fun _ => rfl
  refine ⟨fun ψ => c ψ • Bm (ψ.comp (inc hEE)), fun ψ => ?_, fun ψ₁ => ?_⟩
  · show minorsM i (((X₁.sf n st₁).mat z₁ ψ).map X₁.S.subtype) = _
    rw [hz ψ]
    refine (hB _).trans ?_
    rw [hc ψ, mul_comm, ← smul_smul]
  have hBm : ∀ ψ s t, Bm ψ s t ∈ X.S := fun ψ s t => by
    have := X.isDiscreteValuationRing₈
    have hC : (∏ τ, PadicHodge.red ψ (X.ξ τ) ^ sLeast i (lamOfK n st τ)) ∈ X.S :=
      prod_mem fun τ _ => pow_mem (X.redS ψ _ (X.ξS τ)) _
    have hC0 : (∏ τ, PadicHodge.red ψ (X.ξ τ) ^ sLeast i (lamOfK n st τ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ ?_
      by_cases h : ψ = X.j τ
      · subst h; exact fun h0 => X.u0 ((X.act τ).eq_zero_iff.1 h0)
      · exact (X.inact τ ψ h).ne_zero
    have hx : minorsM i (((X.sf n st).mat z ψ).map X.S.subtype) s t ∈ X.S := by
      simp only [minorsM, Matrix.det_apply]
      refine sum_mem fun σ _ => zsmul_mem (prod_mem fun a _ => ?_) _
      exact SetLike.coe_mem _
    refine mem_of_mul X.S ⟨X.u, X.uS⟩ X.unifS (nu X) (c := ⟨_, hC⟩) (x := ⟨_, hx⟩)
      (fun h => hC0 (congrArg Subtype.val h)) ?_
    exact congrFun (congrFun (hB ψ) s) t
  have hcyc : ∀ {E' : PadicCoeffField p} (B' : SpecialFibreComponents E' → Matrix { s : Finset (Fin n) // s.card = i } { s : Finset (Fin n) // s.card = i } (Fl p)) (ψ' : SpecialFibreComponents E'),
      cycProd B' ψ' = cyc (frobenius (Fl p) p) frobeniusInvComponent B' ψ' (Function.minimalPeriod frobeniusInvComponent ψ') := fun B' ψ' => by
    simp [cycProd, cyc, RingHom.coe_pow]
  rw [hcyc]
  rw [cyc_smul (frobenius (Fl p) p) frobeniusInvComponent c (fun ψ : SpecialFibreComponents E₁ => ψ.comp (inc hEE)) frobeniusInvComponent semi]
  set ψ := ψ₁.comp (inc hEE) with hψ
  have := (coeffAinfFacts_holds p).fin E₁ inferInstance
  have h1 : 0 < Function.minimalPeriod frobeniusInvComponent ψ₁ :=
    Function.minimalPeriod_pos_of_mem_periodicPts (Function.Injective.mem_periodicPts prevComponent_injective ψ₁)
  have hper : Function.IsPeriodicPt frobeniusInvComponent (Function.minimalPeriod frobeniusInvComponent ψ₁) ψ := by
    show frobeniusInvComponent^[_] ψ = ψ
    rw [hψ, ← Function.Semiconj.iterate_right (f := fun ψ : SpecialFibreComponents E₁ => ψ.comp (inc hEE)) semi _ ψ₁,
      Function.iterate_minimalPeriod]
  obtain ⟨r, hr⟩ := hper.minimalPeriod_dvd
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => by simp [h] at hr; omega
  have key : ∀ x, pi0 p (frobenius (Fl p) p x) = frobenius (Fl p) p (pi0 p x) := fun x => map_pow (pi0 p) x p
  have hmem : ∀ k, ∀ s t, cyc (frobenius (Fl p) p) frobeniusInvComponent Bm ψ k s t ∈ X.S := by
    intro k
    induction k with
    | zero => intro s t; simp only [cyc, List.range_zero, List.map_nil, List.prod_nil, Matrix.one_apply]; split_ifs <;> simp
    | succ k ih =>
      intro s t
      simp only [cyc, List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, Matrix.mul_apply]
      refine sum_mem fun a _ => mul_mem (ih s a) ?_
      simp only [Matrix.map_apply, RingHom.coe_pow]
      exact Function.Iterate.rec (fun y => y ∈ X.S) (hBm _ a t) (fun y hy => X.frobS y hy) k
  rw [hr]
  set f := Function.minimalPeriod frobeniusInvComponent ψ
  set cs := ∏ j ∈ Finset.range (f * r), ((frobenius (Fl p) p) ^ j : Fl p →+* Fl p) (c (frobeniusInvComponent^[j] ψ₁))
  have e2 := cyc_mul (frobenius (Fl p) p) frobeniusInvComponent Bm ψ f (Function.iterate_minimalPeriod) (pi0 p) ?_
    (fun x y h => by rw [key, key, h]) r
  · have : ((cs • cyc (frobenius (Fl p) p) frobeniusInvComponent Bm ψ (f * r)).map (pi0 p)) =
        pi0 p cs • (cyc (frobenius (Fl p) p) frobeniusInvComponent Bm ψ f).map (pi0 p) ^ r := by
      rw [← e2]; ext s t; simp
    rw [this]
    have hN' := hN ψ
    rw [hcyc] at hN'
    exact (hN'.pow_of_pos hr0.ne').smul _
  · ext s t
    simp only [Matrix.map_apply, RingHom.coe_pow]
    have hk : ∀ k x, pi0 p ((frobenius (Fl p) p)^[k] x) = (frobenius (Fl p) p)^[k] (pi0 p x) := fun k x =>
      (Function.Semiconj.iterate_right key k x)
    rw [hk]
    exact X.cst ψ _ (X.piS _ (hmem f s t)) (O.residueProj_eq_self (O.Fb_pi0_apply _))

end ArtinAllFieldsProofs.DiagonalDatumLift
