import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.InertiaTransport

noncomputable section

namespace PadicSections
namespace G

open ConstantsUnderRingMaps TameExtensionInertiaTransport in
theorem kummerPowerMatchMoebius_of_parts (hCo : CompatibleConstantMapExists) (hEx : ConstantExtensionIsFunctionField) (hAb : ValuationRingsAboveFinsetFinite)
    (hMV : MobiusCoordinateExtensionNormal) : KummerPowerMatchMoebius := by
  intro h0 p l _ hl hpl F K' _ _ _ _ _ hKf th a hin ha hO F₁ hfin hsub hc₁ a₀ ha₀ b₀ hb₀ c₀ hc₀ d₀ hd₀ hdet
  haveI := hfin
  have hp : p.Prime := Fact.out
  haveI : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  haveI : CharP F₁ p := RingHom.charP F₁.subtype Subtype.val_injective p
  obtain ⟨j₀, hj₀, hj₀eq⟩ := hCo p l hl hpl F K' hKf th a hin ha
  have hk0 : (0 : HE.Cl (RatFunc (ZMod p))) ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
    ⟨1, le_rfl, by simp [hp.pos.ne']⟩
  have hj0 : j₀ 0 = 0 := by
    have := (hj₀.2.2 0 hk0 0 hk0).1
    rw [add_zero] at this
    linear_combination -this
  let ι : F₁ →+* HE.Cl K' :=
    { toFun := fun x => j₀ x
      map_one' := by simpa using hj₀.2.1
      map_mul' := fun x y => by simpa using (hj₀.2.2 x (hsub x x.2) y (hsub y y.2)).2
      map_zero' := by simpa using hj0
      map_add' := fun x y => by simpa using (hj₀.2.2 x (hsub x x.2) y (hsub y y.2)).1 }
  have hιk : ∀ x, ι x ∈ HE.kSet (K := K') p := fun x => hj₀.1.mapsTo (hsub x x.2)
  obtain ⟨K'', _, _, ka, _, _, _, hKf'', M, e, ψ, hψa, hψι, hMle, hMfd, Ψ, hΨc, hΨ⟩ :=
    hEx p F K' hKf F₁ ι hιk
  let A₀ : F₁ := ⟨a₀, ha₀⟩
  let B₀ : F₁ := ⟨b₀, hb₀⟩
  let C₀ : F₁ := ⟨c₀, hc₀⟩
  let D₀ : F₁ := ⟨d₀, hd₀⟩
  have hdet' : A₀ * D₀ ≠ B₀ * C₀ := fun h => hdet (by simpa [A₀, B₀, C₀, D₀] using congrArg Subtype.val h)
  obtain ⟨φ, hφF, hφz, Φ, hΦc, hΦc', hΦ⟩ := moebius_coordinate_closure p F₁ hsub A₀ B₀ C₀ D₀ hdet'
  obtain ⟨c₁, hc₁F, hc₁d⟩ := hc₁
  let C₁ : F₁ := ⟨c₁, hc₁F⟩
  have hC₁ : ∀ i, 1 ≤ i → i < p → C₁ ^ (p ^ i) ≠ C₁ := fun i hi hip h =>
    hc₁d i hi hip (by simpa [C₁] using congrArg Subtype.val h)
  obtain ⟨hNorm, ⟨T, hT, hMVT⟩, apply_eq_root_pow_mul⟩ := hMV p F₁ hfin hsub C₁ hC₁ φ hφF A₀ B₀ C₀ D₀ hdet' hφz
  haveI := hNorm
  obtain ⟨⟨L, hLle, hLfd, hL⟩, ⟨S, hSf, hS⟩⟩ := hO T hT
  have hιM : ∀ x, ι x ∈ M := fun x => by rw [← hψι x]; exact (e _).2
  have hfixF : ∀ g ∈ M.fixingSubgroup, ∀ x ∈ F₁, th g x = x := by
    intro g hg x hx
    have h1 : g (ι ⟨x, hx⟩) = ι ⟨x, hx⟩ :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _ (hιM _)
    have h2 := hj₀eq g x (hsub x hx)
    have hk : th g x ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
      obtain ⟨n, hn, h⟩ := hsub x hx
      exact ⟨n, hn, by rw [← map_pow, h]⟩
    apply hj₀.1.injOn hk (hsub x hx)
    rw [h2]
    exact h1
  have hfixA : ∀ g ∈ M.fixingSubgroup,
      th g ∈ (IntermediateField.adjoin (RatFunc (ZMod p)) (F₁ : Set (HE.Cl (RatFunc (ZMod p))))).fixingSubgroup := by
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    exact fix_adjoin (th g) _ (fun x hx => hfixF g hg x hx) y hy
  let thH : M.fixingSubgroup →*
      (IntermediateField.adjoin (RatFunc (ZMod p)) (F₁ : Set (HE.Cl (RatFunc (ZMod p))))).fixingSubgroup :=
    (th.comp M.fixingSubgroup.subtype).codRestrict _ (fun g => hfixA g g.2)
  let th'' : HE.GK K'' →* (HE.MaximalSolvablePrimeToPExtension₂ p C₁ ≃ₐ[RatFunc F₁] HE.MaximalSolvablePrimeToPExtension₂ p C₁) :=
    (AlgEquiv.restrictNormalHom (HE.MaximalSolvablePrimeToPExtension₂ p C₁)).comp ((Φ.symm.toMonoidHom.comp thH).comp Ψ.toMonoidHom)
  have hth'' : ∀ σ (y : HE.MaximalSolvablePrimeToPExtension₂ p C₁), ((th'' σ y : HE.MaximalSolvablePrimeToPExtension₂ p C₁) : HE.Cl (RatFunc F₁)) =
      (Φ.symm (thH (Ψ σ)) : HE.GK (RatFunc F₁)) y := fun σ y =>
    AlgEquiv.restrictNormalHom_apply _ _ y
  have hkey : ∀ (g : M.fixingSubgroup) (y : HE.Cl (RatFunc F₁)),
      φ ((Φ.symm (thH g) : HE.GK (RatFunc F₁)) y) = th g (φ y) := by
    intro g y
    rw [hΦ, MulEquiv.apply_symm_apply]
    rfl
  have hbarM : ∀ g ∈ HE.barPart (K := K') p ⊤, g ∈ M.fixingSubgroup := by
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact fix_adjoin g _ hg.2 x (hMle hx)
  have hbar'' : ∀ g : M.fixingSubgroup, (g : HE.GK K') ∈ HE.barPart (K := K') p ⊤ →
      Ψ.symm g ∈ HE.barPart (K := K'') p ⊤ := by
    intro g hg
    refine ⟨Subgroup.mem_top _, fun x hx => ?_⟩
    apply ψ.injective
    rw [hΨ, MulEquiv.apply_symm_apply]
    exact hg.2 _ ((kSet_equiv ψ x).2 hx)
  have hcont : Continuous th'' := by
    have h1 : Continuous (fun σ : HE.GK K'' => thH (Ψ σ)) := by
      have := (Continuous.subtype_mk (hin.cont.comp continuous_subtype_val)
        (fun g : M.fixingSubgroup => hfixA g g.2)).comp hΨc
      exact this
    exact (InfiniteGalois.restrictNormalHom_continuous (HE.MaximalSolvablePrimeToPExtension₂ p C₁)).comp (hΦc'.comp h1)
  let j : HE.Cl (RatFunc F₁) → HE.Cl K'' := fun x => ψ.symm (j₀ (φ x))
  have hjI : HE.ConstIso p j := constIso_comp φ j₀ ψ.symm hj₀
  have hjF : ∀ a : F₁, j (algebraMap F₁ (HE.Cl (RatFunc F₁)) a) =
      algebraMap K'' (HE.Cl K'') (algebraMap F₁ K'' a) := by
    intro a
    show ψ.symm (j₀ (φ _)) = _
    rw [hφF, ψ.symm_apply_eq, hψa, hψι]
    rfl
  have hjE : ∀ g (x : HE.MaximalSolvablePrimeToPExtension₂ p C₁), (x : HE.Cl (RatFunc F₁)) ∈ HE.kSet (K := RatFunc F₁) p →
      j (th'' g x) = g (j x) := by
    intro g x hx
    show ψ.symm (j₀ (φ _)) = g (ψ.symm (j₀ (φ x)))
    rw [hth'', hkey, hj₀eq _ _ ((kSet_equiv φ _).2 hx), ψ.symm_apply_eq, hΨ, ψ.apply_symm_apply]
  haveI := hLfd
  have hOpen : ∃ U : Set (HE.MaximalSolvablePrimeToPExtension₂ p C₁ ≃ₐ[RatFunc F₁] HE.MaximalSolvablePrimeToPExtension₂ p C₁), IsOpen U ∧ 1 ∈ U ∧
      ∀ s ∈ U, (∀ x : HE.MaximalSolvablePrimeToPExtension₂ p C₁, (x : HE.Cl (RatFunc F₁)) ∈ HE.kSet (K := RatFunc F₁) p → s x = x) →
        ∃ g ∈ HE.barPart (K := K'') p ⊤, th'' g = s := by
    let b := Module.finBasis (RatFunc (ZMod p)) L
    have hbM : ∀ i, φ.symm (b i : HE.Cl (RatFunc (ZMod p))) ∈ HE.MaximalSolvablePrimeToPExtension₂ p C₁ := fun i =>
      (hMVT _).2 (by rw [φ.apply_symm_apply]; exact hLle (b i).2)
    let bz : Fin (Module.finrank (RatFunc (ZMod p)) L) → HE.MaximalSolvablePrimeToPExtension₂ p C₁ := fun i => ⟨_, hbM i⟩
    let Lz : IntermediateField (RatFunc F₁) (HE.MaximalSolvablePrimeToPExtension₂ p C₁) :=
      IntermediateField.adjoin (RatFunc F₁) (Set.range bz)
    haveI : FiniteDimensional (RatFunc F₁) Lz := IntermediateField.finiteDimensional_adjoin
      (fun x _ => (IntermediateField.isIntegral_iff).mpr (Algebra.IsIntegral.isIntegral _))
    refine ⟨(Lz.fixingSubgroup : Set _), Lz.fixingSubgroup_isOpen, Lz.fixingSubgroup.one_mem, ?_⟩
    intro s hs hsk
    let s₁ : HE.GK (RatFunc F₁) := s.liftNormal (HE.Cl (RatFunc F₁))
    have hs₁ : ∀ y : HE.MaximalSolvablePrimeToPExtension₂ p C₁, s₁ (y : HE.Cl (RatFunc F₁)) = (s y : HE.Cl (RatFunc F₁)) :=
      fun y => AlgEquiv.liftNormal_commutes s _ y
    let s' : HE.GK (RatFunc (ZMod p)) := (Φ s₁ : HE.GK (RatFunc (ZMod p)))
    have hs'φ : ∀ y, s' (φ y) = φ (s₁ y) := fun y => (hΦ s₁ y).symm
    have hs'k : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, s' x = x := by
      intro x hx
      have hxk : φ.symm x ∈ HE.kSet (K := RatFunc F₁) p := (kSet_equiv φ _).1 (by simpa using hx)
      have hy : φ.symm x ∈ HE.MaximalSolvablePrimeToPExtension₂ p C₁ := kSet_mem_MV p C₁ _ hxk
      have h2 := hsk ⟨_, hy⟩ hxk
      calc s' x = s' (φ (φ.symm x)) := by rw [φ.apply_symm_apply]
        _ = φ (s₁ (φ.symm x)) := hs'φ _
        _ = φ ((s ⟨_, hy⟩ : HE.MaximalSolvablePrimeToPExtension₂ p C₁) : HE.Cl (RatFunc F₁)) := by rw [← hs₁ ⟨_, hy⟩]
        _ = x := by rw [h2, φ.apply_symm_apply]
    have hs'L : ∀ x ∈ L, s' x = x := by
      have hb : ∀ i, s' (b i : HE.Cl (RatFunc (ZMod p))) = b i := by
        intro i
        have hmem : bz i ∈ Lz := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        have hfix : s (bz i) = bz i := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hs _ hmem
        calc s' (b i : HE.Cl (RatFunc (ZMod p))) = s' (φ (φ.symm (b i))) := by rw [φ.apply_symm_apply]
          _ = φ (s₁ (φ.symm (b i))) := hs'φ _
          _ = φ ((s (bz i) : HE.MaximalSolvablePrimeToPExtension₂ p C₁) : HE.Cl (RatFunc F₁)) := by rw [← hs₁ (bz i)]
          _ = b i := by rw [hfix]; exact φ.apply_symm_apply _
      intro x hx
      have hsum := b.sum_repr ⟨x, hx⟩
      have hx' : x = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : HE.Cl (RatFunc (ZMod p))) := by
        have := congrArg (fun y : L => (y : HE.Cl (RatFunc (ZMod p)))) hsum
        simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
        exact this.symm
      rw [hx', map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, hb]
    obtain ⟨g, hg, hgs⟩ := hL s' hs'k hs'L
    refine ⟨Ψ.symm ⟨g, hbarM g hg⟩, hbar'' _ hg, ?_⟩
    ext y
    apply φ.injective
    rw [hth'', MulEquiv.apply_symm_apply, hkey]
    show th g (φ y) = φ (s y)
    rw [hgs _ ((hMVT _).1 y.2), hs'φ, hs₁]
  have hInert : ∃ S'' : Set (ValuationSubring K''), S''.Finite ∧
      ∀ w : ValuationSubring (HE.Cl K''), w ≠ ⊤ → HE.below w ∉ S'' → ∀ g, HE.InertAt g w → th'' g = 1 := by
    have hAfin := hAb K' M hMfd S hSf
    refine ⟨{u : ValuationSubring K'' | u.comap (e.symm : M →+* K'') ∈
      {u : ValuationSubring M | u.comap (algebraMap K' M) ∈ S}}, ?_, ?_⟩
    · refine hAfin.preimage (fun u _ v _ h => ?_)
      ext x
      have h' := SetLike.ext_iff.mp h (e x)
      simpa [ValuationSubring.mem_comap] using h'
    · intro w hw hwS g hg
      have hw' : w.comap (ψ.symm : HE.Cl K' →+* HE.Cl K'') ≠ ⊤ := by
        intro h
        apply hw
        refine top_unique (fun x _ => ?_)
        have : ψ x ∈ w.comap (ψ.symm : HE.Cl K' →+* HE.Cl K'') := by rw [h]; trivial
        simpa [ValuationSubring.mem_comap] using this
      have hbelow : HE.below (w.comap (ψ.symm : HE.Cl K' →+* HE.Cl K'')) ∉ S := by
        intro hmem
        apply hwS
        show ((HE.below w).comap (e.symm : M →+* K'')).comap (algebraMap K' M) ∈ S
        convert hmem using 1
        ext x
        simp only [ValuationSubring.mem_comap, HE.below]
        have : algebraMap K'' (HE.Cl K'') (e.symm (algebraMap K' M x)) =
            ψ.symm (algebraMap K' (HE.Cl K') x) := by
          rw [eq_comm, ψ.symm_apply_eq, hψa, RingEquiv.apply_symm_apply]
          rfl
        simp only [RingEquiv.coe_toRingHom] at this ⊢
        rw [this]
      have hI := inert_transport ψ w g (Ψ g) (fun a => hΨ g a) hg.1 hg.2
      have hdie := hS _ hw' hbelow (Ψ g) hI
      refine AlgEquiv.ext (fun y => Subtype.ext ?_)
      rw [AlgEquiv.one_apply]
      apply φ.injective
      have hy' : φ (y : HE.Cl (RatFunc F₁)) ∈ MaximalSolvablePrimeToPExtension (F := ZMod p) p (T : Set _) := (hMVT _).1 y.2
      rw [hth'', hkey]
      exact hdie _ hy'
  obtain ⟨j', N, f, hj', hN, hf0, hfadj, hk⟩ :=
    h0 p hp F₁ C₁ hC₁ ka K'' hKf'' th'' hcont ⟨j, hjI, hjF, hjE⟩ hOpen hInert
  refine ⟨fun x => ψ (j' (φ.symm x)), N, ψ f, constIso_comp φ.symm j' ψ hj', hN,
    by simpa using hf0, ?_, ?_⟩
  · let Q : IntermediateField K'' (HE.Cl K'') :=
      ((IntermediateField.adjoin K' (HE.kSet (K := K') p)).toSubfield.comap
        (ψ : HE.Cl K'' →+* HE.Cl K')).toIntermediateField (fun x => by
          rw [Subfield.mem_comap]
          show ψ (algebraMap K'' (HE.Cl K'') x) ∈ IntermediateField.adjoin K' (HE.kSet (K := K') p)
          rw [hψa]
          exact hMle (e x).2)
    have hle : IntermediateField.adjoin K'' (HE.kSet (K := K'') p) ≤ Q :=
      IntermediateField.adjoin_le_iff.mpr (fun x hx => by
        show ψ x ∈ IntermediateField.adjoin K' (HE.kSet (K := K') p)
        exact IntermediateField.subset_adjoin _ _ ((kSet_equiv ψ x).2 hx))
    exact hle hfadj
  · intro n hn hpn w hw w' hw' g hg
    have hyn : (φ.symm w) ^ n = HE.ratFuncVariableInClosure := by
      apply φ.injective
      rw [map_pow, φ.apply_symm_apply, hw, hφz]
    have hy := apply_eq_root_pow_mul n hn hpn _ hyn
    have hw₀ : (ψ.symm w') ^ n = f := by rw [← map_pow, hw', ψ.symm_apply_apply]
    have hgM := hbarM g hg
    have h1 := hk n hpn ⟨_, hy⟩ hyn (ψ.symm w') hw₀ (Ψ.symm ⟨g, hgM⟩) (hbar'' ⟨g, hgM⟩ hg)
    have h2 : ((th'' (Ψ.symm ⟨g, hgM⟩) ⟨_, hy⟩ : HE.MaximalSolvablePrimeToPExtension₂ p C₁) : HE.Cl (RatFunc F₁)) =
        φ.symm (th g w) := by
      rw [hth'', MulEquiv.apply_symm_apply, RingEquiv.eq_symm_apply, hkey, φ.apply_symm_apply]
    rw [h2] at h1
    show ψ (j' (φ.symm (th g w / w))) ^ N = g w' / w'
    rw [map_div₀ φ.symm, ← map_pow, h1, map_div₀, hΨ, MulEquiv.apply_symm_apply, ψ.apply_symm_apply]

end G
end PadicSections
