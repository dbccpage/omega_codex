import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.ExtendingHomomorphisms
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation.df4
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem one_inv {a : ℕ} {A : CompleteNoetherianLocalAlgebra E} {β : GL (Fin a) A.R} (h : One A β) : One A β⁻¹ := by
  have h1 : Cong (maximalIdeal A.R) β 1 := fun i j => h i j
  have h2 : Cong (maximalIdeal A.R) β⁻¹ 1 := cong_mk.2 (by rw [map_inv, cong_mk.1 h1, map_one, inv_one])
  exact fun i j => h2 i j
theorem one_map {a : ℕ} {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) {β : GL (Fin a) A.R} (h : One A β) :
    One B (gm (f : A.R →+* B.R) β) := fun i j => by
  have := map_max f (h i j)
  simpa [Matrix.sub_apply, Matrix.one_apply, apply_ite f] using this
theorem lift_mono {a : ℕ} {ρb : Rep a (kl l)} {A : Type} [CommRing A] [Algebra (OE E) A] {𝔞 : Ideal A}
    {r : Rep a A} {H H' : Subgroup G} (h : IsLift E H ρb 𝔞 r) (e : H' ≤ H) : IsLift E H' ρb 𝔞 r :=
  ⟨fun x hx y hy => h.hom x (e hx) y (e hy), fun N => (h.cont N).imp fun _ ⟨hU, h'⟩ =>
    ⟨hU, fun g hg hg' => h' g hg (e hg')⟩, fun g hg => h.red g (e hg)⟩
theorem mem_of_map {A B : CompleteNoetherianLocalAlgebra E} (π : A.R →ₐ[OE E] B.R) {y} (h : π y ∈ maximalIdeal B.R) :
    y ∈ maximalIdeal A.R := by
  rw [← ker_residueMap, RingHom.mem_ker, ← residueMap_algHom₂ π, ← RingHom.mem_ker, ker_residueMap]; exact h
theorem fac_ex {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra (OE E) A]
    [Algebra (OE E) B] [Algebra (OE E) C] (π : A →ₐ[OE E] C) (hπ : Function.Surjective π)
    (y : A →ₐ[OE E] B) (hy : RingHom.ker π ≤ RingHom.ker y) : ∃ y' : C →ₐ[OE E] B, ∀ r, y' (π r) = y r := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (R₁ := OE E) (A := A) (B := C) (f := π) hπ
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker π) y fun j hj => hy hj).comp e.symm.toAlgHom, fun r => ?_⟩
  change Ideal.Quotient.liftₐ (RingHom.ker π) y (fun j hj => hy hj) (e.symm (π r)) = _
  rw [show e.symm (π r) = Ideal.Quotient.mk _ r from e.symm_apply_eq.2 rfl]; rfl
theorem tr_push {a : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (r : Rep a A) (g : G) :
    (push f r g).val.trace = f (r g).val.trace := by
  simp [Matrix.trace, push_val, map_sum]
end PolarisedDeformation.df4
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation
open df4 in
theorem kW0 (hU : D.Univ) (hFr : D.Frm) (hRel : D.Rel) (hW : D.TWb) (hCop : C.Cop)
    (hCI : C.CopIrr) (hPt : C.PtEx) : KhareWintenbergerGaloisForm := by
  intro l a _ E F L T ρb Rv ρv Z e hR hl2 hcyc hL hZ hsum hint
  have hnilValid : (TaylorWilesData₂.nil E).Ok F L T ρb 0 := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨⟨R₀, r₀, hR₀⟩, hgen⟩ := hU l a E F L T ρb 0 0 (TaylorWilesData₂.nil E) hR hnilValid
  have ha := hR.odd.pos
  have hT : 0 < T.card := Finset.card_pos.2 hR.ne
  have hh : a ^ 2 * T.card - 1 + 1 = a ^ 2 * T.card :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))
  obtain ⟨Γ, hΓ⟩ := hFr a T _ ha hh
  obtain ⟨⟨C, jf, X, hcC⟩, hC2⟩ := hCop l E Unit (fun _ => R₀) (a ^ 2 * T.card - 1) hR.fd
  have hmC := (hC2 C jf X hcC).1
  have hcC' : IsCop (fun _ : Unit => R₀) _ C (fun _ => jf ()) X := by
    have : (fun _ : Unit => jf ()) = jf := funext fun _ => rfl
    rw [this]; exact hcC
  obtain ⟨γ, -, hFm⟩ := hΓ l E F L ρb 0 0 (TaylorWilesData₂.nil E) R₀ r₀ C (jf ()) X hR hnilValid hR₀ hcC'
  set rC := push (jf () : R₀.R →+* C.R) r₀
  have hW0 := (hW l a E F L T ρb 0 0 (TaylorWilesData₂.nil E) C rC hR hnilValid).1 hFm.1
  have hlift : ∀ P : T, IsLift E (loc L P.1) ρb (maximalIdeal C.R) (cj (γ P) rC) := fun P =>
    lift_mono (hW0.2.1 C (AlgHom.id _ _) (γ P)⁻¹ _ (one_inv (hFm.2.1 P)) fun g _ => by
      simp only [cj, inv_inv]; group; rfl).lift inf_le_right
  choose f hf _ using fun P : T => (hL P).2 C (cj (γ P) rC) (hlift P)
  have hCls : Cls L ρv rC γ f := fun P g hg => hf P g hg
  obtain ⟨g, n, R, f', x, π, b, hcop, hπ, hπf, hker, hn⟩ :=
    hRel l a E F L T ρb Rv ρv C rC γ f hR hl2 hcyc hL hFm hCls
  set Zs : Set (Pt R) := {z | ∀ P, z.comp (f' P) ∈ Z P}
  have hkd := (hCI l E T Rv g R f' x Z hR.fd hcop fun P => (hZ P).1).2 e fun P => (hZ P).2
  choose X' hX' using fun i => hπ (X i)
  let a' : Fin (n + (a ^ 2 * T.card - 1)) → R.R := Fin.append b X'
  have hbk : ∀ i, b i ∈ RingHom.ker π := fun i => hker ▸ Ideal.subset_span ⟨i, rfl⟩
  have ha' : ∀ i, a' i ∈ maximalIdeal R.R := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [a', Fin.append_left]; exact mem_of_map π (by rw [(RingHom.mem_ker).1 (hbk i)]; exact zero_mem _)
    · simp only [a', Fin.append_right]; exact mem_of_map π (by rw [hX']; exact hcC.mem i)
  have mv : ∀ {A : CompleteNoetherianLocalAlgebra E} {Z : Set (Pt A)} {r}, r ∈ van A Z ↔ ∀ x ∈ Z, x r = 0 := by
    intro A Z r; simp [van]
  have hD : ∀ P : T, ∀ z ∈ van _ (Z P), f' P z ∈ van R Zs := fun P z hz =>
    mv.2 fun y hy => mv.1 hz _ (hy P)
  set I := van R Zs ⊔ Ideal.span (Set.range a')
  have hkI : RingHom.ker π ≤ I := by
    rw [hker, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨Fin.castAdd _ i, Fin.append_left _ _ _⟩)
  have hXI : ∀ i, X' i ∈ I := fun i =>
    Ideal.mem_sup_right (Ideal.subset_span ⟨Fin.natAdd _ i, Fin.append_right _ _ _⟩)
  have hfin : Module.Finite (OE E) (R.R ⧸ I) := PolarisedDeformation.ca1.fin_quot hR.fd fun q hq hIq => by
    have hqm : q ≤ maximalIdeal R.R := le_maximalIdeal hq.ne_top
    let Bq := quotientCompleteLocal R q hqm
    have : IsDomain Bq.R := Ideal.Quotient.isDomain q
    let mq : R.R →ₐ[OE E] Bq.R := Ideal.Quotient.mkₐ (OE E) q
    have hmq : ∀ y, mq y = 0 ↔ y ∈ q := fun y => Ideal.Quotient.eq_zero_iff_mem
    obtain ⟨ψ, hψ⟩ := fac_ex π hπ mq fun j hj => (hmq j).2 (le_sup_left.trans hIq (hkI hj))
    have hB : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ Bq.R o = 0 := fun o h => by
      rw [← mq.commutes]; exact (hmq _).2 (le_sup_right.trans hIq (Ideal.subset_span ⟨o, h, rfl⟩))
    have hq0 : ∀ y, ψ (π y) = 0 → y ∈ q := fun y h =>
      (hmq y).1 ((hψ y).symm.trans h)
    have hgl := (hW0.2.1 Bq ψ 1 (push (ψ : C.R →+* Bq.R) rC) (fun i j => by simp) fun g _ => by simp [cj])
    have hint' := hint Bq _ _ _ hgl (fun P => one_map ψ (hFm.2.1 P)) (push_cls hCls ψ) fun P z hz => by
      rw [RingHom.mem_ker, AlgHom.comp_apply, ← hπf P, AlgHom.comp_apply, hψ]
      exact (hmq _).2 (hIq (Ideal.mem_sup_left (Ideal.mem_sup_left (hD P z hz))))
    have h0 := map_maximalIdeal_eq_zero_of_isIntegral hB (ψ.comp (jf ())) _ (hgen R₀ r₀ hR₀) fun s ⟨g, hg, hs⟩ => by
      rw [hs, AlgHom.comp_apply]
      convert hint' g hg using 1
      rw [tr_push, tr_push]; rfl
    have hmC' : maximalIdeal C.R ≤ RingHom.ker ψ := by
      rw [hmC]
      refine sup_le (sup_le (iSup_le fun _ => Ideal.map_le_iff_le_comap.2 fun m hm => h0 m hm)
        ((Ideal.span_le).2 ?_)) ((Ideal.span_le).2 ?_)
      · rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, ← hX', hψ]
        exact (hmq _).2 (hIq (Ideal.mem_sup_left (hXI i)))
      · rintro _ ⟨o, h, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.commutes]; exact hB o h
    exact fun m hm => hq0 m (hmC' (map_max π hm))
  have hkd' : ((n + (a ^ 2 * T.card - 1) + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim R (van R Zs) := by
    refine le_trans ?_ hkd
    have : n + (a ^ 2 * T.card - 1) + 1 ≤ g + ∑ v, e v + 1 := by
      generalize a ^ 2 * T.card = K at hh hsum
      generalize Module.finrank ℚ F * (a * (a - 1) / 2) = M at hn hsum
      omega
    exact_mod_cast this
  obtain ⟨y, hy⟩ := hPt l E R (van R Zs) _ a' hR.fd ha' hkd' hfin
  obtain ⟨yC, hyC⟩ := fac_ex π hπ y fun j hj => hy (hkI hj)
  obtain ⟨σ, hσ1, hσ2⟩ := hW0.2.2 yC
  let yO : C.R →+* Ol l := (yC : C.R →+* Ql l).codRestrict (Ol l) fun c => mem_padicClosureIntegers_iff_norm_le_one₂.2 (pt_le C yC c)
  refine ⟨σ, hσ2, fun P => ⟨gm yO (γ P), yC.comp (f P), fun z hz => ?_, fun g hg => ?_⟩⟩
  · rw [RingHom.mem_ker, AlgHom.comp_apply, ← hπf P, AlgHom.comp_apply, hyC]
    exact (RingHom.mem_ker).1 (hy (Ideal.mem_sup_left (hD P z hz)))
  · change gm (yC : C.R →+* Ql l) (push (f P : (Rv P).R →+* C.R) (ρv P) g) = _
    rw [hCls P g hg]
    simp only [cj, gen, map_mul, map_inv]
    rw [show (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l))) (σ g) =
      push (yC : C.R →+* Ql l) rC g from (hσ1 g hg.2).symm]
    rfl
end PolarisedDeformation
end
