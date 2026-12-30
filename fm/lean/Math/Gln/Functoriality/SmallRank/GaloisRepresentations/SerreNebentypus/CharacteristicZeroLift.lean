import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Deformations
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.GlobalRingFibre
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Module
open PolarisedDeformation (One AreUniversalLocalLifts Cls Pt V van IsGeometricallyIrreducibleSet quotientKrullDim lam loI IsCop Ad integralCyclotomicChar)
open TotallyRealModularity.Kw (cst_ex tr_eq span_lift map_mul_eq_mul_map_of_mem_span map_cst scal isLift_conj_of_residually_one)
open TotallyRealModularity.SerreNebentypus
noncomputable section
namespace TotallyRealModularity.NebentypusCharZeroLift
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
  {w : G → ℤ_[l]ˣ}

theorem eQ_alg (w : G → ℤ_[l]ˣ) (g : G) : eQ w g = algebraMap (OE E) (Ql l) (eO w E g) := rfl
theorem fixedDetGlobalLift_push_algHom {C A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 C.R} (h : IsNebentypusGlobalLift w F T ρb C r) (f : C.R →ₐ[OE E] A.R) :
    IsNebentypusGlobalLift w F T ρb A (push (f : C.R →+* A.R) r) := by
  refine ⟨lift_push h.lift f fun m hm => map_max f hm, fun g hg => ?_, fun P hP hO g hg => ?_⟩
  · have := congrArg f (h.det g hg)
    rw [map_mul, AlgHom.commutes, map_one] at this
    rw [← this]
    congr 1
    exact (RingHom.map_det (f : C.R →+* A.R) _).symm
  · simp [push, h.unr P hP hO g hg]

theorem fib {C A : CompleteNoetherianLocalAlgebra E} [IsDomain A.R] {r : Rep 2 C.R} {γ : T → GL (Fin 2) C.R}
    (hFr : IsFr w F T ρb C r γ) (hI : Irr (Gal F) ρb) (fd : FiniteDimensional ℚ_[l] E)
    (hA : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ A.R o = 0)
    {N₀ N₁ : Matrix (Fin 2) (Fin 2) C.R}
    (hN₀ : N₀ ∈ Submodule.span (OE E) {X | ∃ g ∈ Gal F, X = (r g).val})
    (hN₁ : N₁ ∈ Submodule.span (OE E) {X | ∃ g ∈ Gal F, X = (r g).val})
    (h₀ : ∀ i j, (N₀ - (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) C.R)) i j ∈ maximalIdeal C.R)
    (h₁ : ∀ i j, (N₁ - (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) C.R)) i j ∈ maximalIdeal C.R)
    (ψ : C.R →ₐ[OE E] A.R) (hint : ∀ g ∈ Gal F, IsIntegral (OE E) (ψ (r g).val.trace))
    (e0 : ψ (N₀ 0 1) = 0) (e1 : ψ (N₀ 1 0) = 0) (e2 : ψ (N₁ 0 1) = 1)
    (eγ : ∀ P i j, ψ (((γ P).val - 1) i j) = 0) : ∀ m ∈ maximalIdeal C.R, ψ m = 0 := by
  obtain ⟨κ, hκ⟩ := cst_ex C A hA
  have gκ := fixedDetGlobalLift_push_algHom (A := A) hFr.1 κ
  obtain ⟨β, hβ, hc⟩ := (PolarisedDeformation.D.schur l 2 E (Gal F) ρb A (push (κ : C.R →+* A.R) r) fd two_pos hI gκ.lift).2.2
    _ (fixedDetGlobalLift_push_algHom (A := A) hFr.1 ψ).lift fun g hg => by
      rw [PolarisedDeformation.df4.tr_push, PolarisedDeformation.df4.tr_push]
      exact tr_eq hA ψ κ hκ _ (hint g hg)
  have c0 := map_mul_eq_mul_map_of_mem_span ψ κ β hc hN₀
  have c1 := map_mul_eq_mul_map_of_mem_span ψ κ β hc hN₁
  rw [map_cst κ hκ h₀] at c0
  rw [map_cst κ hκ h₁] at c1
  have m0 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) C.R).map κ = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have m1 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) C.R).map κ = !![0, 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [m0] at c0
  rw [m1] at c1
  have ne : ∀ i, β.val i i ≠ 0 := fun i h => by
    have := hβ i i
    rw [Matrix.sub_apply, h, Matrix.one_apply_eq, zero_sub, neg_mem_iff] at this
    exact this isUnit_one
  obtain ⟨b01, b10, bd⟩ := scal (ne 0) (ne 1) (X := N₀.map ψ) (Y := N₁.map ψ) e0 e1 e2 c0 c1
  have hcm : ∀ s : GL (Fin 2) A.R, cj β (fun _ => s) 1 = s := fun s => by
    have hb : β.val = Matrix.scalar _ (β.val 0 0) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [b01, b10, bd]
    have : β * s = s * β := Units.ext (by
      rw [Units.val_mul, Units.val_mul, hb]
      exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _))
    simp [cj, this]
  have hr : ∀ g ∈ Gal F, push (ψ : C.R →+* A.R) r g = push (κ : C.R →+* A.R) r g := fun g hg => by
    rw [hc g hg]; exact hcm _
  have hγ : ∀ P, Matrix.GeneralLinearGroup.map (ψ : C.R →+* A.R) (γ P) =
      Matrix.GeneralLinearGroup.map (κ : C.R →+* A.R) (γ P) := fun P => by
    ext i j
    have h1 := eγ P i j
    have h2 := hκ _ (hFr.2.1 P i j)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h1 h2
    change ψ _ = κ _
    rw [h1, h2]
    by_cases e : i = j <;> simp [Matrix.one_apply, e]
  have := (hFr.2.2 A _ _ gκ (fun P => PolarisedDeformation.df4.one_map κ (hFr.2.1 P))).unique
    (y₁ := ψ) (y₂ := κ) ⟨hr, hγ⟩ ⟨fun _ _ => rfl, fun _ => rfl⟩
  intro m hm
  rw [this]; exact hκ m hm


theorem pt_out {C : CompleteNoetherianLocalAlgebra E} {r : Rep 2 C.R} {γ : T → GL (Fin 2) C.R} {Rv : T → CompleteNoetherianLocalAlgebra E}
    {ρv : ∀ P, Rep 2 (Rv P).R} {f : ∀ P, (Rv P).R →ₐ[OE E] C.R} {Z : ∀ P, Set (Pt (Rv P))}
    (fd : FiniteDimensional ℚ_[l] E) (hG : IsNebentypusGlobalLift w F T ρb C r) (hC : Cls F ρv r γ f) (yC : Pt C)
    (hv : ∀ P, ∀ z ∈ van _ (Z P), yC (f P z) = 0) :
    ∃ σ ∈ Lifts (Gal F) ρb, (∀ g ∈ Gal F, eQ w g * (gen σ g).val.det = 1) ∧
      (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → Unram F P σ) ∧ ∀ P : T,
        ∃ (γ : GL (Fin 2) (Ol l)) (y : Pt (Rv P)), y ∈ V _ (van _ (Z P)) ∧
          IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) (cj γ σ) := by
  obtain ⟨-, -, h3⟩ := ptInt l E C yC fd
  obtain ⟨⟨σ, hσ⟩, h4⟩ := h3 2 (Gal F) ρb r hG.lift
  have hσ2 := h4 σ hσ
  let yO : C.R →+* Ol l := (yC : C.R →+* Ql l).codRestrict (Ol l) fun c => mem_padicClosureIntegers_iff_norm_le_one₂.2 (pt_le C yC c)
  refine ⟨σ, hσ2, fun g hg => ?_, fun P hP hO g hg => ?_, fun P =>
    ⟨PolarisedDeformation.df4.gm yO (γ P), yC.comp (f P), fun z hz => ?_, fun g hg => ?_⟩⟩
  · have h1 := congrArg yC (hG.det g hg)
    rw [map_mul, AlgHom.commutes, map_one] at h1
    rw [← hσ g hg, show (push (yC : C.R →+* Ql l) r g).val.det = yC (r g).val.det from
      (RingHom.map_det (yC : C.R →+* Ql l) _).symm]
    rw [eQ_alg (E := E)]
    exact h1
  · have h1 := hσ g hg.2
    rw [push, hG.unr P hP hO g hg, map_one] at h1
    ext i j
    have h2 := congrArg (fun u : GL (Fin 2) (Ql l) => u.val i j) h1
    have h3 : (((σ g).val i j : Ol l) : Ql l) = (1 : Matrix (Fin 2) (Fin 2) (Ql l)) i j := by
      simpa [gen] using h2.symm
    rw [h3]
    by_cases e : i = j <;> simp [e, Matrix.one_apply]
  · rw [RingHom.mem_ker, AlgHom.comp_apply]; exact hv P z hz
  · change PolarisedDeformation.df4.gm (yC : C.R →+* Ql l) (push (f P : (Rv P).R →+* C.R) (ρv P) g) = _
    rw [hC P g hg]
    simp only [cj, gen, map_mul, map_inv]
    rw [show (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l))) (σ g) =
      push (yC : C.R →+* Ql l) r g from (hσ g hg.2).symm]
    rfl

theorem main : TotallyRealModularity.SerreNebentypus.T.KhareWintenbergerNebentypusReduction := by
  intro hGl hAd hPr hCn hOb l _ w E F T ρb hR Rv ρv Z e hL hZ hsum hint
  obtain ⟨C, r, γ, hFr⟩ := hGl l w E F T ρb hR
  obtain ⟨D, a, a', B, hIA, hSet, hrk, hH0, hfr⟩ := hAd l w E F T ρb hR
  have hGL := hFr.1
  have hirr : Irr (Gal F) ρb := fun V hV => hR.irr V fun h hh v hv => hV h hh.1 v hv
  have hlift : ∀ P : T, IsLift E (loc F P.1) ρb (maximalIdeal C.R) (cj (γ P) r) := fun P =>
    isLift_conj_of_residually_one (PolarisedDeformation.df4.lift_mono hGL.lift inf_le_right) (hFr.2.1 P)
  choose f hf _ using fun P : T => (hL P).2 C (cj (γ P) r) (hlift P)
  have hCls : Cls F ρv r γ f := fun P g hg => hf P g hg
  obtain ⟨g, R, f', x, π, hcop, hπ, hπf, hk2, hmx⟩ := hPr l E T Rv C f hR.fd
  have hcn := hCn l w E F T ρb hR D a Rv ρv C r γ f g (fun i => π (x i)) hIA hL hFr hCls hmx
  obtain ⟨n, b, hker, hn⟩ := hOb l w E F T ρb hR D a a' B Rv ρv C r γ f g R f' x π hIA hSet hrk hH0
    hfr hL hFr hCls hcop hπ hπf hk2
  set Zs : Set (Pt R) := {z | ∀ P, z.comp (f' P) ∈ Z P}
  have hkd := (PolarisedDeformation.C.copIrr l E T Rv g R f' x Z hR.fd hcop fun P => (hZ P).1).2 e fun P => (hZ P).2.1
  have hsp := (PolarisedDeformation.D.schur l 2 E (Gal F) ρb C r hR.fd two_pos hirr hGL.lift).2.1
  obtain ⟨N₀, hN₀, h₀⟩ := span_lift (E := E) r hsp !![1, 0; 0, 0]
  obtain ⟨N₁, hN₁, h₁⟩ := span_lift (E := E) r hsp !![0, 1; 0, 0]
  let c : Fin 3 ⊕ (T × Fin 2 × Fin 2) → C.R :=
    Sum.elim ![N₀ 0 1, N₀ 1 0, N₁ 0 1 - 1] fun p => ((γ p.1).val - 1) p.2.1 p.2.2
  have hcm : ∀ i, c i ∈ maximalIdeal C.R := fun i => by
    rcases i with i | p
    · fin_cases i
      · simpa [c] using h₀ 0 1
      · simpa [c] using h₀ 1 0
      · simpa [c] using h₁ 0 1
    · exact hFr.2.1 p.1 p.2.1 p.2.2
  let eq := Fintype.equivFin (Fin 3 ⊕ (T × Fin 2 × Fin 2))
  have hm : Fintype.card (Fin 3 ⊕ (T × Fin 2 × Fin 2)) = 3 + 4 * T.card := by
    simp [Fintype.card_sum, Fintype.card_prod]; ring
  choose X' hX' using fun i => hπ (c i)
  let a₂ : Fin (n + Fintype.card (Fin 3 ⊕ (T × Fin 2 × Fin 2))) → R.R := Fin.append b (X' ∘ eq.symm)
  have hbk : ∀ i, b i ∈ RingHom.ker π := fun i => hker ▸ Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
  have ha₂ : ∀ i, a₂ i ∈ maximalIdeal R.R := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [a₂, Fin.append_left]
      exact PolarisedDeformation.df4.mem_of_map π (by rw [(RingHom.mem_ker).1 (hbk i)]; exact zero_mem _)
    · simp only [a₂, Fin.append_right, Function.comp]
      exact PolarisedDeformation.df4.mem_of_map π (by rw [hX']; exact hcm _)
  have mv : ∀ {A : CompleteNoetherianLocalAlgebra E} {Z : Set (Pt A)} {r}, r ∈ van A Z ↔ ∀ x ∈ Z, x r = 0 := by
    intro A Z r; simp [van]
  have hD : ∀ P : T, ∀ z ∈ van _ (Z P), f' P z ∈ van R Zs := fun P z hz =>
    mv.2 fun y hy => mv.1 hz _ (hy P)
  set I := van R Zs ⊔ Ideal.span (Set.range a₂)
  have hkI : RingHom.ker π ≤ I := by
    rw [hker]
    refine sup_le (iSup_le fun P => Ideal.map_le_iff_le_comap.2 fun z hz =>
      Ideal.mem_sup_left (hD P z ((hZ P).2.2 hz))) ((Ideal.span_le).2 ?_)
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨Fin.castAdd _ i, Fin.append_left _ _ _⟩)
  have hXI : ∀ i, X' i ∈ I := fun i => Ideal.mem_sup_right (Ideal.subset_span
    ⟨Fin.natAdd _ (eq i), by simp [a₂, Fin.append_right]⟩)
  have hfin : Module.Finite (OE E) (R.R ⧸ I) := PolarisedDeformation.ca1.fin_quot hR.fd fun q hq hIq => by
    have hqm : q ≤ maximalIdeal R.R := le_maximalIdeal hq.ne_top
    let Bq := quotientCompleteLocal R q hqm
    have : IsDomain Bq.R := Ideal.Quotient.isDomain q
    let mq : R.R →ₐ[OE E] Bq.R := Ideal.Quotient.mkₐ (OE E) q
    have hmq : ∀ y, mq y = 0 ↔ y ∈ q := fun y => Ideal.Quotient.eq_zero_iff_mem
    obtain ⟨ψ, hψ⟩ := PolarisedDeformation.df4.fac_ex π hπ mq fun j hj => (hmq j).2 (le_sup_left.trans hIq (hkI hj))
    have hB : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ Bq.R o = 0 := fun o h => by
      rw [← mq.commutes]; exact (hmq _).2 (le_sup_right.trans hIq (Ideal.subset_span ⟨o, h, rfl⟩))
    have hq0 : ∀ y, ψ (π y) = 0 → y ∈ q := fun y h => (hmq y).1 ((hψ y).symm.trans h)
    have hl : (l : Bq.R) = 0 := by
      have := hB (l : OE E) (by simpa using norm_l)
      simpa using this
    have hc0 : ∀ i, ψ (c i) = 0 := fun i => by
      rw [← hX', hψ]; exact (hmq _).2 (hIq (Ideal.mem_sup_left (hXI i)))
    have hint' := hint Bq _ _ _ inferInstance hl (fixedDetGlobalLift_push_algHom hGL ψ)
      (fun P => PolarisedDeformation.df4.one_map ψ (hFr.2.1 P)) (PolarisedDeformation.df4.push_cls hCls ψ) fun P z hz => by
        rw [RingHom.mem_ker, AlgHom.comp_apply, ← hπf P, AlgHom.comp_apply, hψ]
        exact (hmq _).2 (hIq (Ideal.mem_sup_left (Ideal.mem_sup_left (hD P z hz))))
    have hmC := fib hFr hirr hR.fd hB hN₀ hN₁ h₀ h₁ ψ
      (fun g hg => by simpa [PolarisedDeformation.df4.tr_push] using hint' g hg) (hc0 (Sum.inl 0)) (hc0 (Sum.inl 1))
      (by have := hc0 (Sum.inl 2); simpa [c, sub_eq_zero] using this)
      fun P i j => hc0 (Sum.inr (P, i, j))
    exact fun m hm => hq0 m (hmC _ (map_max π hm))
  have hkd' : ((n + Fintype.card (Fin 3 ⊕ (T × Fin 2 × Fin 2)) + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim R (van R Zs) := by
    refine le_trans ?_ hkd
    have : n + Fintype.card (Fin 3 ⊕ (T × Fin 2 × Fin 2)) + 1 ≤ g + ∑ v, e v + 1 := by
      rw [hm]
      generalize finrank D.k (Submodule.span D.k (PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) = M at hcn hn
      omega
    exact_mod_cast this
  obtain ⟨y, hy⟩ := PolarisedDeformation.C.ptEx l E R (van R Zs) _ a₂ hR.fd ha₂ hkd' hfin
  obtain ⟨yC, hyC⟩ := PolarisedDeformation.df4.fac_ex π hπ y fun j hj => hy (hkI hj)
  refine pt_out hR.fd hGL hCls yC fun P z hz => ?_
  have := hπf P
  rw [← hπf P, AlgHom.comp_apply, hyC]
  exact (RingHom.mem_ker).1 (hy (Ideal.mem_sup_left (hD P z hz)))
end TotallyRealModularity.NebentypusCharZeroLift
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.df4 Module
open TotallyRealModularity.KhareWintenbergerLifts (M0 IsAd)
open TotallyRealModularity.GlobalRingFibre (dt det_I io dt_io_eq_one dt_gm_val_eq_map pd map_eq_one_iff_mem_range mem_of_ker_eq_range_of_surjective)
open TotallyRealModularity.SerreNebentypus
noncomputable section
namespace TotallyRealModularity.NebentypusCharZeroLift
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {ρb : Rep 2 (kl l)} {T : Finset (Ideal Zb)}
  {w : G → ℤ_[l]ˣ}

def padicIntCoeffHom (E : Cf l) : ℤ_[l] →+* OE E where
  toFun := zE E
  map_one' := Subtype.ext (by simp [zE])
  map_mul' a b := Subtype.ext (by simp [zE])
  map_zero' := Subtype.ext (by simp [zE])
  map_add' a b := Subtype.ext (by simp [zE])
def cw (w : G → ℤ_[l]ˣ) (E : Cf l) (A : Type) [CommRing A] [Algebra (OE E) A] (g : G) : Aˣ :=
  chi E 2 A g * Units.map ((algebraMap (OE E) A).comp (padicIntCoeffHom E)).toMonoidHom (w g)
section
variable {A : Type} [CommRing A] [Algebra (OE E) A]
theorem twistedCyclotomicAlgebra_val (g : G) : (cw w E A g).val = algebraMap _ _ (eO w E g) := by
  rw [cw, Units.val_mul, chi_val]
  simp [eO, padicIntCoeffHom]
theorem twistedCyclotomicAlgebra_mul₂ {H : Subgroup G} (h : IsTeichmullerCharacter H w) {x y : G} (hx : x ∈ H) (hy : y ∈ H) :
    cw w E A (x * y) = cw w E A x * cw w E A y := by
  simp only [cw, h.fz.1 x hx y hy, map_mul]
  exact mul_mul_mul_comm _ _ _ _
theorem twistedCyclotomicAlgebra_smooth {N : ℕ} (hw : IsTeichmullerCharacter (Gal F) w) (h : (l : A) ^ N = 0) : Sm (Gal F) (cw w E A) := by
  obtain ⟨K, fd, hK⟩ := hw.fz.2
  exact smooth_of_smooth_pair (smooth_chi (E := E) (a := 2) h) (show Sm (Gal F) w from ⟨K, fd, fun g hg h2 => hK g ⟨hg, h2⟩⟩)
    fun g hg e e' => by simp [cw, e trivial, e' hg]
end
theorem teich {x : ℤ_[l]} (h : x ^ (l - 1) = 1) (h1 : ‖x - 1‖ < 1) : x = 1 := by
  have hx : PadicInt.toZMod x = 1 := by
    have h2 : x - 1 ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by
      rw [PadicInt.ker_toZMod]; exact PadicInt.mem_nonunits.2 h1
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h2
    exact h2
  have e := mul_neg_geom_sum x (l - 1)
  rw [h, sub_self] at e
  rcases mul_eq_zero.1 e with e | e
  · exact (sub_eq_zero.1 e).symm
  · exfalso
    have e2 := congrArg (PadicInt.toZMod (p := l)) e
    simp only [map_sum, map_pow, hx, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, map_zero] at e2
    have p2 := (Fact.out : l.Prime).two_le
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 e2)
    omega
theorem teichmullerCharacter_eq_one_of_mem_inertia (hR : NebentypusResidualData w F T E ρb) {P : Ideal Zb} (hP : P.IsMaximal) (ho : GreenbergWilesCohomology.Out F T P) {g : G}
    (hg : g ∈ Ine P ⊓ Gal F) : w g = 1 := by
  have h1 := hR.det g hg.2
  have e : integralCyclotomicChar E g = 1 := Subtype.ext (LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hP (hR.ell P hP ho) hg.1)
  rw [hR.unr P hP ho g hg, eO, e, one_mul] at h1
  simp only [Units.val_one, Matrix.det_one, mul_one] at h1
  have h2 : rs E (zE E (w g : ℤ_[l]) - 1) = 0 := by rw [map_sub, h1, map_one, sub_self]
  have h3 := residue_eq_zero_iff_norm_lt_one₃.1 h2
  have e3 : ((zE E (w g : ℤ_[l]) - 1 : OE E) : Ql l) =
      algebraMap ℚ_[l] (Ql l) (((w g : ℤ_[l]) - 1 : ℤ_[l]) : ℚ_[l]) := by simp [zE]
  rw [e3, norm_algebraMap'] at h3
  refine Units.ext (teich ?_ h3)
  rw [← Units.val_pow_eq_pow_val, hR.tch.ord g hg.2, Units.val_one]
theorem twistedCyclotomicAlgebra_eq_one_of_mem_inertia₂ {A : Type} [CommRing A] [Algebra (OE E) A] (hR : NebentypusResidualData w F T E ρb) {P : Ideal Zb}
    (hP : P.IsMaximal) (ho : GreenbergWilesCohomology.Out F T P) {g : G} (hg : g ∈ Ine P ⊓ Gal F) : cw w E A g = 1 := by
  simp [cw, teichmullerCharacter_eq_one_of_mem_inertia hR hP ho hg, chi_eq_one_of_mem_inertia hP (hR.ell P hP ho) hg.1]

theorem det_iff {A : Type} [CommRing A] [Algebra (OE E) A] {H} {r : Rep 2 A} :
    Det w E H r ↔ ∀ g ∈ H, dt (r g) = (cw w E A g)⁻¹ := forall₂_congr fun g _ => by
  rw [eq_inv_iff_mul_eq_one, mul_comm, ← Units.val_inj, Units.val_mul, twistedCyclotomicAlgebra_val]
  simp
theorem det_push {A B : Type} [CommRing A] [Algebra (OE E) A] [CommRing B] [Algebra (OE E) B] {H}
    {r : Rep 2 A} (h : Det w E H r) (f : A →ₐ[OE E] B) : Det w E H (push (f : A →+* B) r) := fun g hg => by
  have := congrArg f (h g hg)
  rw [map_mul, map_one, AlgHom.commutes] at this
  rw [← this]; congr 1
  exact (RingHom.map_det (f : A →+* B) (r g).val).symm
theorem gl_push {A B : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R} (h : IsNebentypusGlobalLift w F T ρb A r) (f : A.R →ₐ[OE E] B.R) :
    IsNebentypusGlobalLift w F T ρb B (push (f : A.R →+* B.R) r) :=
  ⟨lift_push h.lift f fun _ hy => Ideal.mem_comap.2 (map_max f hy), det_push h.det f,
    fun P hP ho g hg => by rw [push, h.unr P hP ho g hg, map_one]⟩

open Classical in
theorem exists_lift_of_obstruction_finrank_lt (hOB : GreenbergWilesCohomology.LiftingObstructions) (hR : NebentypusResidualData w F T E ρb) {D : Ad E F F ρb} [Finite D.k] {a a' B} (ha : IsAd D a)
    (hs : GreenbergWilesCohomology.Setup l F D.k (M0 D.k) (M0 D.k) a a' B T) (hc : ∀ c ∈ Gal F, GreenbergWilesCohomology.Conj c → GreenbergWilesCohomology.rk a c ≤ 1)
    (h0 : GreenbergWilesCohomology.H0 F a' ⊆ {0}) (h3 : finrank D.k (M0 D.k) = 3) {R : CompleteNoetherianLocalAlgebra E} {J : Ideal R.R} {n : ℕ}
    (X : SmallExtensionData D R J n) {r₁ : Rep 2 X.A₁.R} (hg : IsNebentypusGlobalLift w F T ρb X.A₁ r₁) (γ : T → GL (Fin 2) X.A₂.R)
    (t : T → Rep 2 X.A₂.R) (ht : ∀ P : T, IsLift E (loc F P.1) ρb (maximalIdeal X.A₂.R) (t P))
    (hd : ∀ P : T, Det w E (loc F P.1) (t P))
    (hp : ∀ P : T, ∀ g ∈ loc F P.1, gm (X.p : X.A₂.R →+* X.A₁.R) (t P g) =
      cj (gm (X.p : X.A₂.R →+* X.A₁.R) (γ P)) r₁ g)
    (hlt : finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) + finrank ℚ F < n + 3) :
    ∃ (u : Fin n → D.k) (s : G → GL (Fin 2) X.A₂.R) (β : Ideal Zb → Fin n → M0 D.k),
      u ≠ 0 ∧ (∀ g ∈ Gal F, gm (X.p : X.A₂.R →+* X.A₁.R) (s g) = r₁ g) ∧ Det w E (Gal F) s ∧ Sm (Gal F) s ∧
      (∀ g ∈ Gal F, ∀ h ∈ Gal F, ∃ v, ∑ i, u i • v i = 0 ∧ s (g * h) = io X.S v * s g * s h) ∧
      (∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → ∀ g ∈ Ine P ⊓ Gal F,
        ∃ v, ∑ i, u i • v i = 0 ∧ s g = io X.S v) ∧
      ∀ P : T, ∀ g ∈ loc F P.1, ∃ v, ∑ i, u i • v i = 0 ∧ s g = io X.S v * (io X.S (β P) *
        ((γ P)⁻¹ * t P g * γ P) * (io X.S (β P))⁻¹) := by
  have nil2 := X.nil
  have nil1 := nil_of_surj X.p X.ps X.nil
  have := X.fin
  let p : X.A₂.R →+* X.A₁.R := X.p
  let τ : Ideal Zb → G → GL (Fin 2) X.A₂.R := fun P g => if h : P ∈ T then
    (γ ⟨P, h⟩)⁻¹ * t ⟨P, h⟩ g * γ ⟨P, h⟩ else 1
  have hρ : (X.S.ρ : X.A₂.R →+* D.k) = (res D X.A₂ : X.A₂.R →+* D.k) := RingHom.ext X.ρ
  have ex : ∀ g, ∃ y : (pd p).range, g ∈ Gal F → y.1 = (r₁ g, (cw w E X.A₂.R g)⁻¹) := fun g => by
    by_cases h : g ∈ Gal F
    · refine ⟨⟨_, mem_of_ker_eq_range_of_surjective X.S p X.ker (GL_surj X.p X.ps) (r₁ g) (cw w E X.A₂.R g)⁻¹ ?_⟩, fun _ => rfl⟩
      rw [det_iff.1 hg.det g h]
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [show (cw w E X.A₁.R g).val = p (cw w E X.A₂.R g).val by simp [twistedCyclotomicAlgebra_val, p], ← map_mul,
        Units.mul_inv, map_one]
    · exact ⟨1, fun h' => (h h').elim⟩
  choose σ hσ using ex
  have σ1 : ∀ g ∈ Gal F, r₁ g = 1 → cw w E X.A₂.R g = 1 → σ g = 1 := fun g h e e' =>
    Subtype.ext (by rw [hσ g h, e, e', inv_one]; rfl)
  obtain ⟨u, hu, s, β, o1, o2, o3, o4, o5⟩ := hOB l F D.k _ _ a a' B T 1 n
    (pd p).range (GL (Fin 2) X.A₂.R) (pd p).rangeRestrict (io X.S) σ τ hs hR.two hc
    (pd p).rangeRestrict_surjective
    (fun v w e => funext fun m => Subtype.ext (congrFun (X.S.I_inj X.inj e) m))
    (fun v w => X.S.I_add _ _) (fun x => Subtype.ext_iff.trans (map_eq_one_iff_mem_range X.S X.inj p X.ker x))
    (fun g h x e v => by
      have e1 : gm p x = r₁ g := congrArg Prod.fst ((congrArg Subtype.val e).trans (hσ g h))
      rw [io, SquareZeroExtension₄.conj_I, hρ, ← show _ = gm (res D X.A₂ : X.A₂.R →+* D.k) x from rg_gm_algHom D X.p x, e1,
        lift_red D le_rfl hg.lift h]
      simp only [io, ha g h])
    (fun x hx y hy => Subtype.ext (by
      rw [Subgroup.coe_mul, hσ _ (mul_mem hx hy), hσ x hx, hσ y hy, hg.lift.hom x hx y hy, twistedCyclotomicAlgebra_mul₂ hR.tch hx hy,
        mul_inv]; rfl))
    (smooth_of_smooth_pair (sm_of_cont_of_pow_eq_bot nil1 hg.lift.cont) (twistedCyclotomicAlgebra_smooth hR.tch (l_pow nil2))
      fun g h e e' => σ1 g h (e h) (e' h))
    (fun P hP ho g h => σ1 g h.2 (hg.unr P hP ho g h) (twistedCyclotomicAlgebra_eq_one_of_mem_inertia₂ hR hP ho h))
    (fun P hP => by
      simp only [τ, hP, dif_pos]
      refine ⟨fun x hx y hy => ?_, ?_, fun g h => Subtype.ext ?_⟩
      · beta_reduce; rw [(ht ⟨P, hP⟩).hom x hx y hy]; group
      · have := sm_of_cont_of_pow_eq_bot nil2 (ht ⟨P, hP⟩).cont
        exact smooth_of_smooth_pair this this fun g hg h _ => by rw [h hg, mul_one, inv_mul_cancel]
      · rw [hσ g h.2]
        refine Prod.ext ?_ ?_
        · change gm p _ = r₁ g
          rw [map_mul, map_mul, map_inv, hp ⟨P, hP⟩ g h, cj]; simp only [p]; group
        · change dt _ = (cw w E X.A₂.R g)⁻¹
          rw [map_mul, map_mul, map_inv, det_iff.1 (hd ⟨P, hP⟩) g h, inv_mul_cancel_comm])
    (by rw [Submodule.span_eq_bot.2 fun m hm => h0 hm, finrank_bot, h3]; omega)
  have o := fun g h => (congrArg Subtype.val (o1 g h)).trans (hσ g h)
  refine ⟨u, s, β, hu, fun g h => congrArg Prod.fst (o g h),
    det_iff.2 fun g h => congrArg Prod.snd (o g h), o2, o3, o4, fun P g hg => ?_⟩
  obtain ⟨v, hv, e⟩ := o5 P.1 P.2 g hg
  exact ⟨v, hv, by rw [e]; simp only [τ, dif_pos P.2]⟩
end TotallyRealModularity.NebentypusCharZeroLift
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.df4 Module TrivSqZeroExt
open TotallyRealModularity.KhareWintenbergerLifts (M0 IsAd)
open TotallyRealModularity.GlobalRingFibre (io)
open TotallyRealModularity.SerreNebentypus
namespace TotallyRealModularity.NebentypusCharZeroLift
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {ρb : Rep 2 (kl l)} {T : Finset (Ideal Zb)}
  {w : G → ℤ_[l]ˣ}

theorem contra (hOB : GreenbergWilesCohomology.LiftingObstructions) (hR : NebentypusResidualData w F T E ρb) {D : Ad E F F ρb} [Finite D.k] {a a' B} (ha : IsAd D a)
    (hs : GreenbergWilesCohomology.Setup l F D.k (M0 D.k) (M0 D.k) a a' B T) (hc : ∀ c ∈ Gal F, GreenbergWilesCohomology.Conj c → GreenbergWilesCohomology.rk a c ≤ 1)
    (h0 : GreenbergWilesCohomology.H0 F a' ⊆ {0}) (h3 : finrank D.k (M0 D.k) = 3) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv} {C : CompleteNoetherianLocalAlgebra E} {r γ f}
    (hL : AreUniversalLocalLifts F ρb Rv ρv) (hF : IsFr w F T ρb C r γ) (hC : Cls F ρv r γ f) {R : CompleteNoetherianLocalAlgebra E}
    {f' : ∀ P, (Rv P).R →ₐ[OE E] R.R} {π : R.R →ₐ[OE E] C.R} (hπ : Function.Surjective π)
    (hπf : ∀ P, π.comp (f' P) = f P)
    (hd : ∀ P : T, Det w E (loc F P.1) (push (f' P : (Rv P).R →+* R.R) (ρv P))) {n : ℕ}
    (X : SmallExtensionData D R (RingHom.ker π) n)
    (hU : ∀ d : R.R →ₐ[OE E] (DualNumberObject D).R, (∀ P m, snd (d (f' P m) : DualNumber D.k) = 0) →
        ∀ j ∈ RingHom.ker π, d j = 0)
    (hlt : finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) + finrank ℚ F < n + 3) :
    False := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (R₁ := OE E) (A := R.R) (B := C.R) (f := π) hπ
  have hk : RingHom.ker π ≤ RingHom.ker (X.p.comp X.m₂) := fun j hj =>
    (X.ker1 j).2 (Submodule.mem_sup_left hj)
  let ψ₁ : C.R →ₐ[OE E] X.A₁.R := (Ideal.Quotient.liftₐ (RingHom.ker π) (X.p.comp X.m₂)
    fun j hj => hk hj).comp e.symm.toAlgHom
  have hψ : ∀ r, ψ₁ (π r) = X.p (X.m₂ r) := fun r => by
    change Ideal.Quotient.liftₐ (RingHom.ker π) (X.p.comp X.m₂) (fun j hj => hk hj) (e.symm (π r)) = _
    rw [show e.symm (π r) = Ideal.Quotient.mk _ r from e.symm_apply_eq.2 rfl]; rfl
  clear_value ψ₁
  have hg1 := gl_push hF.1 ψ₁
  choose γ' hγ' using fun P => GL_surj X.p X.ps (gm (ψ₁ : C.R →+* X.A₁.R) (γ P))
  have lp : ∀ (P : T) {A : CompleteNoetherianLocalAlgebra E} (φ : (Rv P).R →ₐ[OE E] A.R), IsLift E (loc F P.1) ρb (maximalIdeal A.R)
      (push (φ : (Rv P).R →+* A.R) (ρv P)) := fun P A φ =>
    lift_push (hL P).1 φ fun y hy => Ideal.mem_comap.2 (map_max φ hy)
  obtain ⟨u, s, β, hu, o1, od, o2, o3, o4, o5⟩ := exists_lift_of_obstruction_finrank_lt hOB hR ha hs hc h0 h3 X hg1 γ' _
    (fun P => lp P (X.m₂.comp (f' P))) (fun P => det_push (hd P) X.m₂) (fun P g hg => by
      rw [hγ']
      refine Eq.trans ?_ (push_cls hC ψ₁ P g hg)
      ext i j
      change X.p (X.m₂ (f' _ _)) = ψ₁ (f _ _)
      rw [← hψ, ← AlgHom.comp_apply π, hπf]) hlt
  obtain ⟨Au, mu, pu, S', hmu, hpu, hρ', hinj', hker', hform, hnil⟩ := auxiliaryRing_ex X u hu
  have kill : ∀ v : Fin n → M0 D.k, ∑ i, u i • v i = 0 →
      gm (mu : X.A₂.R →+* Au.R) (io X.S v) = 1 := fun v hv => by
    ext i j
    change mu ((1 + X.S.KernelMatrixMap fun m => (v m).1) i j) = (1 : Matrix (Fin 2) (Fin 2) Au.R) i j
    have h0 : (fun _ : Unit => ∑ m, u m * (v m).1 i j) = 0 := funext fun _ => by
      have := congrFun (congrFun (congrArg Subtype.val hv) i) j
      simpa [Matrix.sum_apply] using this
    rw [Matrix.add_apply, map_add, SquareZeroExtension₄.KM_apply_eq_kappa, hform, h0, map_zero, add_zero]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have pm : ∀ x : GL (Fin 2) X.A₂.R, gm (pu : Au.R →+* X.A₁.R) (gm (mu : X.A₂.R →+* Au.R) x) =
      gm (X.p : X.A₂.R →+* X.A₁.R) x := fun x => by rw [← hpu]; rfl
  let ru : Rep 2 Au.R := push (mu : X.A₂.R →+* Au.R) s
  have hru : IsNebentypusGlobalLift w F T ρb Au ru := by
    refine ⟨lift_of D le_rfl (fun x hx y hy => ?_) (smooth_of_smooth_pair o2 o2 fun g hg h _ => ?_) fun g hg => ?_,
      det_push od mu, fun P hP ho g hg => ?_⟩
    · obtain ⟨v, hv, e⟩ := o3 x hx y hy
      simp only [ru, push, e, map_mul, kill v hv, one_mul]
    · simp only [ru, push, h hg, map_one]
    · rw [← rg_gm_algHom D pu, show gm _ (ru g) = _ from pm _, o1 g hg, lift_red D le_rfl hg1.lift hg]
    · obtain ⟨v, hv, e⟩ := o4 P hP ho g hg
      simp only [ru, push, e, kill v hv]
  let Γu : T → GL (Fin 2) Au.R := fun P => gm (mu : X.A₂.R →+* Au.R) (γ' P * (io X.S (β P))⁻¹)
  have pΓ : ∀ P, gm (pu : Au.R →+* X.A₁.R) (Γu P) = gm (ψ₁ : C.R →+* X.A₁.R) (γ P) := fun P => by
    rw [pm, map_mul, map_inv, hγ', show gm (X.p : X.A₂.R →+* X.A₁.R) (io X.S (β P)) = 1 from
      (X.S.ker_I _ X.ker _).2 ⟨_, rfl⟩, inv_one, mul_one]
  have o1' : ∀ P, One X.A₁ (gm (ψ₁ : C.R →+* X.A₁.R) (γ P)) := fun P =>
    (one_iff D).2 (by rw [rg_gm_algHom, (one_iff D).1 (hF.2.1 P)])
  obtain ⟨Fu, ⟨e1, e2⟩, -⟩ := hF.2.2 Au ru Γu hru fun P => (one_iff D).2 (by
    rw [← rg_gm_algHom D pu, pΓ, (one_iff D).1 (o1' P)])
  have FP : ∀ P, Fu.comp (f P) = mu.comp (X.m₂.comp (f' P)) := fun P => by
    refine ((hL P).2 Au _ (lp P (mu.comp (X.m₂.comp (f' P))))).unique (fun g hg => ?_) fun _ _ => rfl
    obtain ⟨v, hv, e⟩ := o5 P g hg
    rw [push_cls hC Fu P g hg]
    simp only [cj]
    rw [e2 P, e1 g hg.2]
    change _ = gm (mu : X.A₂.R →+* Au.R) (push (X.m₂.comp (f' P) : (Rv P).R →+* X.A₂.R) (ρv P) g)
    simp only [Γu, ru, push, e, map_mul, map_inv, kill v hv]
    group
  have puF : pu.comp Fu = ψ₁ := by
    refine (hF.2.2 X.A₁ _ _ hg1 o1').unique ⟨fun g hg => ?_, fun P => ?_⟩ ⟨fun _ _ => rfl, fun _ => rfl⟩
    · rw [← o1 g hg, ← pm]
      exact congrArg (gm (pu : Au.R →+* X.A₁.R)) (e1 g hg)
    · rw [← pΓ]
      exact congrArg (gm (pu : Au.R →+* X.A₁.R)) (e2 P)
  obtain ⟨d, hw⟩ := der S' hρ' hinj' pu hker' (Fu.comp π) (mu.comp X.m₂) (by
    rw [← AlgHom.comp_assoc, puF, ← AlgHom.comp_assoc, hpu]
    exact AlgHom.ext fun r => hψ r)
  have k0 : S'.κ (fun _ : Unit => (0 : D.k)) = 0 := map_zero S'.κ
  have wU : ∀ P m, snd (d (f' P m) : DualNumber D.k) = 0 := fun P m => by
    have := hw (f' P m)
    rw [AlgHom.comp_apply, ← AlgHom.comp_apply π, hπf, ← AlgHom.comp_apply Fu, FP,
      show (mu.comp (X.m₂.comp (f' P))) m - (mu.comp X.m₂) ((f' P) m) = 0 from sub_self _, ← k0] at this
    exact congrFun (hinj' this) ()
  refine hu (funext fun i => ?_)
  have hb : X.b i ∈ RingHom.ker π := (SetLike.ext_iff.1 X.hb _).2 (Ideal.subset_span ⟨i, rfl⟩)
  have := hw (X.b i)
  rw [hU d wU _ hb, AlgHom.comp_apply, (RingHom.mem_ker).1 hb, map_zero, AlgHom.comp_apply, X.bi,
    hform, zero_sub] at this
  change S'.κ (fun _ => (0 : D.k)) = _ at this
  have e3 : (fun _ : Unit => ∑ j, u j * (Pi.single i (1 : D.k) : Fin n → D.k) j) = fun _ => u i := by
    simp [Pi.single_apply]
  rw [e3, k0, eq_comm, neg_eq_zero, ← k0] at this
  exact congrFun (hinj' this) ()

theorem obs : TotallyRealModularity.SerreNebentypus.T.NebentypusRelationBoundReduction := by
  intro hOB l _ w E F T ρb hR D a a' B Rv ρv C r γ f g R f' x π ha hs hc h0 h3 hL hF hC _ hπ hπf hJ
  have : Finite D.k := hs.fin
  set I := loI f' fun P => dI w (loc F P.1) (Rv P) (ρv P) with hI
  have dC : ∀ P : T, Det w E (loc F P.1) (push (f P : (Rv P).R →+* C.R) (ρv P)) := fun P =>
    det_iff.2 fun g hg => by
      rw [hC P g hg, cj, map_mul, map_mul, map_inv, det_iff.1 hF.1.det g hg.2, mul_inv_cancel_comm]
  have ev : ∀ (P : T) {A : CompleteNoetherianLocalAlgebra E} (φ : (Rv P).R →ₐ[OE E] A.R) g,
      φ (algebraMap _ _ (eO w E g) * (ρv P g).val.det - 1) =
        algebraMap _ _ (eO w E g) * (push (φ : (Rv P).R →+* A.R) (ρv P) g).val.det - 1 := fun P A φ g => by
    rw [map_sub, map_mul, map_one, AlgHom.commutes]
    exact congrArg (fun y => _ * y - 1) (RingHom.map_det (φ : (Rv P).R →+* A.R) (ρv P g).val)
  have IJ : I ≤ RingHom.ker π := iSup_le fun P => Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (by
    rintro _ ⟨g, hg, rfl⟩
    change π (f' P _) = 0
    rw [← AlgHom.comp_apply π, hπf, ev, dC P g hg, sub_self]))
  have km : ∀ {A : CompleteNoetherianLocalAlgebra E} (φ : A.R →ₐ[OE E] C.R), RingHom.ker φ ≤ maximalIdeal A.R := fun φ j hj =>
    (res_zero D).1 (by rw [← res_map D φ, (RingHom.mem_ker).1 hj, map_zero])
  let R' := quotientCompleteLocal R I (IJ.trans (km π))
  let q : R.R →ₐ[OE E] R'.R := Ideal.Quotient.mkₐ (OE E) I
  have qs : Function.Surjective q := Ideal.Quotient.mk_surjective
  have q0 : ∀ y, q y = 0 ↔ y ∈ I := fun y => Ideal.Quotient.eq_zero_iff_mem
  let π' : R'.R →ₐ[OE E] C.R := Ideal.Quotient.liftₐ I π fun j hj => IJ hj
  have πq : ∀ y, π' (q y) = π y := fun _ => rfl
  obtain ⟨n, ⟨X⟩⟩ := exists_nonempty_SX D hR.fd R' _ (km π')
  choose b hb using fun i => qs (X.b i)
  refine ⟨n, b, le_antisymm (fun j hj => ?_) (sup_le IJ (Ideal.span_le.2 ?_)), ?_⟩
  · have h1 : q j ∈ Ideal.span (Set.range X.b) := (SetLike.ext_iff.1 X.hb _).1 hj
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    choose c' hc' using fun i => qs (c i)
    rw [← sub_add_cancel j (∑ i, c' i * b i)]
    refine Submodule.add_mem_sup ((q0 _).1 ?_) (Ideal.mem_span_range_iff_exists_fun.2 ⟨c', rfl⟩)
    simp only [map_sub, map_sum, map_mul, hb, hc', hc, sub_self]
  · rintro _ ⟨i, rfl⟩
    change π (b i) = 0
    rw [← πq, hb]
    exact (SetLike.ext_iff.1 X.hb _).2 (Ideal.subset_span ⟨i, rfl⟩)
  · by_contra h
    refine contra hOB hR ha hs hc h0 h3 hL hF hC (f' := fun P => q.comp (f' P)) (π := π')
      (fun y => let ⟨z, hz⟩ := hπ y; ⟨q z, hz⟩) (fun P => hπf P) (fun P g hg => ?_) X
      (fun d hw j hj => ?_) (not_le.1 h)
    · rw [← sub_eq_zero, ← ev]
      exact (q0 _).2 (le_iSup (fun P : T => (dI w (loc F P.1) (Rv P) (ρv P)).map (f' P)) P
        (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨g, hg, rfl⟩)))
    · obtain ⟨j, rfl⟩ := qs j
      have k := ker_u f' (d.comp q) hw
      refine sup_le (sup_le (le_sup_right.trans k) (Ideal.span_le.2 ?_)) (le_sup_left.trans k) (hJ hj)
      rintro _ ⟨o, ho, rfl⟩
      change (d.comp q) _ = 0
      rw [AlgHom.commutes]
      change inl (algebraMap _ D.k o) = (0 : DualNumber D.k)
      rw [lam_k D o ho, inl_zero]
end TotallyRealModularity.NebentypusCharZeroLift
end
section
namespace TotallyRealModularity.SerreNebentypus
theorem obsOf : T.NebentypusRelationBoundReduction := NebentypusCharZeroLift.obs
theorem khareWintenberger_implication₂ : T.KhareWintenbergerNebentypusReduction := NebentypusCharZeroLift.main
end TotallyRealModularity.SerreNebentypus
end
