import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.Construction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F9_one
open ArtinGalois.Fam

theorem isLim_comp {B : Base} {D D₁ : Datum B} {c : Coef B} (τ : ∀ n, AbstractLevelHeckeAlgebra D₁ c n →+* AbstractLevelHeckeAlgebra D c n)
    (τT : bT D₁ c →+* bT D c) (hτ : ∀ t n, (τT t).at n = τ n (t.at n)) {y : bT D c →+* DworkFamily.St.Ql B.p}
    {f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p} (h : IsLim y f) : IsLim (y.comp τT) fun n => (f n).comp (τ n) := by
  intro t
  have := h (τT t)
  simp only [RingHom.comp_apply]
  refine this.congr fun n => ?_
  have h' := hτ t n
  simp only [bT.at] at h'
  rw [h']

theorem arith_eq_of_rel (hS : WeightRingProperties) {B : Base} {D D₁ : Datum B} (L₁ : DatumLiesOver D D₁) (c : Coef B) {χ : Arith D}
    {χ₁ χ₂ : Arith D₁}
    (h₁ : ∀ g, (χ₁.μ g.1 : DworkFamily.St.Ql B.p) * χ₁.δ g.2 = χ.μ (L₁.ν g).1 * χ.δ (L₁.ν g).2)
    (h₂ : ∀ g, (χ₂.μ g.1 : DworkFamily.St.Ql B.p) * χ₂.δ g.2 = χ.μ (L₁.ν g).1 * χ.δ (L₁.ν g).2) : χ₁ = χ₂ := by
  refine (hS B D₁ c).2.2.2.2.1 χ₁ χ₂ ?_ ?_
  · refine MonoidHom.ext fun g => Units.ext ?_
    have a := h₁ (g, 1); have b := h₂ (g, 1)
    simp only [map_one, Units.val_one, mul_one] at a b
    rw [a, b]
  · refine MonoidHom.ext fun d => Units.ext ?_
    have a := h₁ (1, d); have b := h₂ (1, d)
    simp only [map_one, Units.val_one, one_mul] at a b
    rw [a, b]

theorem finOrder_of_rel {B : Base} {D D₁ : Datum B} (L₁ : DatumLiesOver D D₁) {χ : Arith D} {χ₁ : Arith D₁}
    (hμ : IsOfFinOrder χ.μ)
    (h₁ : ∀ g, (χ₁.μ g.1 : DworkFamily.St.Ql B.p) * χ₁.δ g.2 = χ.μ (L₁.ν g).1 * χ.δ (L₁.ν g).2) : IsOfFinOrder χ₁.μ := by
  obtain ⟨a, ha, hax⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
  obtain ⟨b, hb, hbx⟩ := isOfFinOrder_iff_pow_eq_one.1 χ.fδ
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨a * b, Nat.mul_pos ha hb, ?_⟩
  refine MonoidHom.ext fun g => Units.ext ?_
  have e := h₁ (g, 1)
  simp only [map_one, Units.val_one, mul_one] at e
  have ea : ((χ.μ (L₁.ν (g, 1)).1 : DworkFamily.St.Ql B.p)) ^ a = 1 := by
    have := congrArg (fun m => ((m (L₁.ν (g, 1)).1 : _) : DworkFamily.St.Ql B.p)) hax
    simpa using this
  have eb : ((χ.δ (L₁.ν (g, 1)).2 : DworkFamily.St.Ql B.p)) ^ b = 1 := by
    have := congrArg (fun m => ((m (L₁.ν (g, 1)).2 : _) : DworkFamily.St.Ql B.p)) hbx
    simpa using this
  show ((χ₁.μ g : DworkFamily.St.Ql B.p)) ^ (a * b) = 1
  rw [e, mul_pow, pow_mul, ea, one_pow, one_mul, mul_comm a b, pow_mul, eb, one_pow]

theorem approximants_baseChange [CanP] (hI : AutomorphicInputs) (hTow : BaseChangeTowerProperties) (hS : WeightRingProperties) {B : Base} {D : Datum B} {c : Coef B}
    {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) {D₁ : Datum B} (L₁ : DatumLiesOver D D₁) (hGal : D₁.IsGal)
    (hForm : ∀ᶠ n in NatHyperfilter₂, ∀ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G D₁.K D₁.N → ℂ),
      IsOfFinOrder χ.μ → IsForm n χ φ → (∀ w, Toral w φ) → IsCuspidalBaseChange₃ φ φ' →
      ∃ (χ' : Arith D₁) (ψ : RamanujanSelberg.G D₁.K D₁.N → ℂ), IsCuspidalBaseChange₃ φ ψ ∧
        (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ (L₁.ν g).1 * χ.δ (L₁.ν g).2) ∧
        IsForm n χ' ψ ∧ (∀ w, Toral w ψ) ∧ (D.IsGal → D₁.IsGal → IsInv φ → IsInv ψ))
    (τ : ∀ n, AbstractLevelHeckeAlgebra D₁ c n →+* AbstractLevelHeckeAlgebra D c n) (τT : bT D₁ c →+* bT D c) (hτ : ∀ t n, (τT t).at n = τ n (t.at n))
    (hev : ∀ᶠ n in NatHyperfilter₂, ∀ (χ : Arith D) (χ' : Arith D₁) (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G D₁.K D₁.N → ℂ)
        (f : AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p), χ.Lev n →
        (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ (L₁.ν g).1 * χ.δ (L₁.ν g).2) →
        (∀ (w' : PlaceOutsideLevel D₁ n) (w : PlaceOutsideLevel D n) e a', LiesOverWithResidueDegree w'.1 w.1 e → SatAt w'.1 φ' a' → ∃ a, SatAt w.1 φ a ∧ a' = a.map (· ^ e)) →
        EvF n χ φ f → EvF n χ' φ' (f.comp (τ n)))
    {χ : Arith D} {x : 𝓕.TT →+* DworkFamily.St.Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} (hA : 𝓕.Appr χ x Fs)
    (htor : ∀ᶠ n in NatHyperfilter₂, ∀ w, Toral w (Fs n)) (hbc : ∀ᶠ n in NatHyperfilter₂, ∃ φ' : RamanujanSelberg.G D₁.K D₁.N → ℂ, IsCuspidalBaseChange₃ (Fs n) φ') :
    ∃ (χ' : Arith D₁) (ψ : ℕ → RamanujanSelberg.G D₁.K D₁.N → ℂ) (f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p),
      (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ (L₁.ν g).1 * χ.δ (L₁.ν g).2) ∧ IsOfFinOrder χ'.μ ∧
      IsLim (x.comp 𝓕.πT) f ∧
      (∀ᶠ n in NatHyperfilter₂, IsForm n χ (Fs n) ∧ EvF n χ (Fs n) (f n) ∧ IsCuspidalBaseChange₃ (Fs n) (ψ n) ∧ IsForm n χ' (ψ n) ∧
        ArtinGalois.Aut.Sph (ψ n) ∧ IsInv (ψ n) ∧ EvF n χ' (ψ n) ((f n).comp (τ n))) ∧
      LimOf χ' ((x.comp 𝓕.πT).comp τT) ψ := by
  have := tcD D
  obtain ⟨hCl, ⟨f, hf, hl⟩, hinv⟩ := hA
  have hfin : IsOfFinOrder χ.μ := hCl.2.1
  let P : ℕ → Prop := fun n => ∃ (χ' : Arith D₁) (ψ : RamanujanSelberg.G D₁.K D₁.N → ℂ), IsCuspidalBaseChange₃ (Fs n) ψ ∧
    (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ (L₁.ν g).1 * χ.δ (L₁.ν g).2) ∧
    IsForm n χ' ψ ∧ (∀ w, Toral w ψ) ∧ (D.IsGal → D₁.IsGal → IsInv (Fs n) → IsInv ψ)
  have hP : ∀ᶠ n in NatHyperfilter₂, P n := by
    filter_upwards [hForm, hf, htor, hbc] with n h1 h2 h3 h4
    obtain ⟨φ', hφ'⟩ := h4
    exact h1 χ (Fs n) φ' hfin h2.1 h3 hφ'
  obtain ⟨n0, χ', -, -, hrel, -⟩ := hP.exists
  let ψ : ℕ → RamanujanSelberg.G D₁.K D₁.N → ℂ := fun n => if h : P n then h.choose_spec.choose else 0
  have hψ : ∀ n, P n → IsCuspidalBaseChange₃ (Fs n) (ψ n) ∧ IsForm n χ' (ψ n) ∧ (IsInv (Fs n) → IsInv (ψ n)) := by
    intro n h
    have hs := h.choose_spec.choose_spec
    have he : h.choose = χ' := arith_eq_of_rel hS L₁ c hs.2.1 hrel
    simp only [ψ, dif_pos h]
    refine ⟨hs.1, he ▸ hs.2.2.1, fun hi => hs.2.2.2.2 𝓕.ok.2 hGal hi⟩
  have hN : 0 < D₁.N := B.fp.out.pos
  refine ⟨χ', ψ, f, hrel, finOrder_of_rel L₁ hfin hrel, hl, ?_, ?_⟩
  · filter_upwards [hP, hf, hinv, hev] with n hn hfn hin hevn
    obtain ⟨h1, h2, h3⟩ := hψ n hn
    refine ⟨hfn.1, hfn.2, h1, h2, h1.2.2.2.1, h3 hin, ?_⟩
    refine hevn χ χ' (Fs n) (ψ n) (f n) hfn.1.2.1 hrel ?_ hfn.2
    intro w' w e a' hd ha'
    obtain ⟨a, ha⟩ := satAt_of_unr (hfn.1.2.2.2.1 w.1 w.2)
    refine ⟨a, ha, ?_⟩
    have h2' := (hTow B D.K D₁.K D.N B.fp.out.pos L₁.reach (Fs n) (ψ n) h1).1 w'.1 w.1 e a hd ha
    exact satAt_unique hI hN ⟨h1.2.1, h1.2.2.2.1⟩ ha' h2'
  · refine ⟨fun n => (f n).comp (τ n), ?_, isLim_comp τ τT hτ hl⟩
    filter_upwards [hP, hf, hev] with n hn hfn hevn
    obtain ⟨h1, h2, -⟩ := hψ n hn
    refine ⟨h2, hevn χ χ' (Fs n) (ψ n) (f n) hfn.1.2.1 hrel ?_ hfn.2⟩
    intro w' w e a' hd ha'
    obtain ⟨a, ha⟩ := satAt_of_unr (hfn.1.2.2.2.1 w.1 w.2)
    refine ⟨a, ha, ?_⟩
    have h2' := (hTow B D.K D₁.K D.N B.fp.out.pos L₁.reach (Fs n) (ψ n) h1).1 w'.1 w.1 e a hd ha
    exact satAt_unique hI hN ⟨h1.2.1, h1.2.2.2.1⟩ ha' h2'

theorem alg_inj {A : Type} [CommRing A] [IsDomain A] :
    Function.Injective (algebraMap A (integralClosure A (FractionRing A))) := by
  intro a b h
  have := congrArg (fun z : integralClosure A (FractionRing A) => (z : FractionRing A)) h
  exact IsFractionRing.injective A (FractionRing A) this

theorem toral_appr [CanP] (hUp : Up) (hFk : FamilyThroughAnchorTheorems) {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) {χ : Arith D} {x : 𝓕.TT →+* DworkFamily.St.Ql B.p}
    {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} (hA : 𝓕.Appr χ x Fs) : ∀ᶠ n in NatHyperfilter₂, ∀ w, Toral w (Fs n) := by
  obtain ⟨H, C, hC, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  subst hC
  obtain ⟨hP, -⟩ := (hFk B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨-, -, -, -, -, -, -, -, hd⟩ := hP
  obtain ⟨hCl, hL, hinv⟩ := hA
  have hsph : ∀ᶠ n in NatHyperfilter₂, ArtinGalois.Aut.Sph (Fs n) ∧ IsInv (Fs n) := by
    obtain ⟨f, hf, -⟩ := hL
    filter_upwards [hf, hinv] with n h1 h2
    exact ⟨sph_of_form h1.1, h2⟩
  have := hd.2 χ (x.comp (algebraMap 𝓕.A 𝓕.TT)) Fs hCl ⟨hL, hsph⟩
  filter_upwards [this] with n hn
  exact hn.2.2

theorem dens [CanP] (hUp : Up) (hFk : FamilyThroughAnchorTheorems) (hI : AutomorphicInputs) (hTow : BaseChangeTowerProperties) (hS : WeightRingProperties) {B : Base} {D : Datum B}
    {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) {D₁ : Datum B} (L₁ : DatumLiesOver D D₁)
    (hGal : D₁.IsGal)
    (hForm : ∀ᶠ n in NatHyperfilter₂, ∀ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G D₁.K D₁.N → ℂ),
      IsOfFinOrder χ.μ → IsForm n χ φ → (∀ w, Toral w φ) → IsCuspidalBaseChange₃ φ φ' →
      ∃ (χ' : Arith D₁) (ψ : RamanujanSelberg.G D₁.K D₁.N → ℂ), IsCuspidalBaseChange₃ φ ψ ∧
        (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ (L₁.ν g).1 * χ.δ (L₁.ν g).2) ∧
        IsForm n χ' ψ ∧ (∀ w, Toral w ψ) ∧ (D.IsGal → D₁.IsGal → IsInv φ → IsInv ψ))
    (τ : ∀ n, AbstractLevelHeckeAlgebra D₁ c n →+* AbstractLevelHeckeAlgebra D c n) (τT : bT D₁ c →+* bT D c) (hτ : ∀ t n, (τT t).at n = τ n (t.at n))
    (hev : ∀ᶠ n in NatHyperfilter₂, ∀ (χ : Arith D) (χ' : Arith D₁) (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G D₁.K D₁.N → ℂ)
        (f : AbstractLevelHeckeAlgebra D c n →+* DworkFamily.St.Ql B.p), χ.Lev n →
        (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ (L₁.ν g).1 * χ.δ (L₁.ν g).2) →
        (∀ (w' : PlaceOutsideLevel D₁ n) (w : PlaceOutsideLevel D n) e a', LiesOverWithResidueDegree w'.1 w.1 e → SatAt w'.1 φ' a' → ∃ a, SatAt w.1 φ a ∧ a' = a.map (· ^ e)) →
        EvF n χ φ f → EvF n χ' φ' (f.comp (τ n)))
    {𝔊₁ : Loci D₁ c}
    (hocc : ∀ (χ : Arith D₁) (y : bT D₁ c →+* DworkFamily.St.Ql B.p) Fs, IsOfFinOrder χ.μ → LimOf χ y Fs → 𝔊₁.occ _ y)
    {φ1 : RamanujanSelberg.G D₁.K D₁.N → ℂ} (hBC : IsCuspidalBaseChange₃ φ0 φ1) :
    ∀ r : 𝓕.A, r ≠ 0 → ∃ (L : Type) (_ : Field L) (y : 𝓕.A →+* L), y r ≠ 0 ∧ 𝔊₁.occ L (y.comp (𝓕.π.comp τT)) := by
  obtain ⟨hT, hT0, hTx⟩ := exists_test_element_eventually_baseChange hUp hFk hTow 𝓕 (K' := D₁.K) L₁.reach hBC
  obtain ⟨H, C, hC, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  have hdens : ∀ h : 𝓕.TT, h ≠ 0 → ∃ χ x Fs, 𝓕.Appr χ x Fs ∧ x h ≠ 0 := by
    subst hC
    exact ((hFk B D c H C 𝓕.can h0).2 φ0 𝓕).2.2.2.2.2.2.2.2.2.1
  intro r hr
  have hT1 : hT ≠ 0 := fun h => hT0 (by rw [h, map_zero])
  have hne : algebraMap 𝓕.A 𝓕.TT (r * hT) ≠ 0 := fun h =>
    mul_ne_zero hr hT1 (alg_inj (A := 𝓕.A) (h.trans (map_zero _).symm))
  obtain ⟨χ, x, Fs, hA, hx⟩ := hdens _ hne
  rw [map_mul, map_mul] at hx
  have hxr := left_ne_zero_of_mul hx
  have hxT := right_ne_zero_of_mul hx
  obtain ⟨χ', ψ, f, -, hfin', -, -, hLim⟩ := approximants_baseChange hI hTow hS 𝓕 L₁ hGal hForm τ τT hτ hev hA
    (toral_appr hUp hFk 𝓕 hA) (hTx χ x Fs hA hxT)
  exact ⟨_, inferInstance, x.comp (algebraMap 𝓕.A 𝓕.TT), hxr, hocc χ' _ ψ hfin' hLim⟩

end ArtinGaloisProofs.F9_one
