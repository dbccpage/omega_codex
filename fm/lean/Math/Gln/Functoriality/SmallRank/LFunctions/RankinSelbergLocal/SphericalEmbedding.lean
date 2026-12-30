import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InductionInStages
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.IrreducibleSubquotients
section
open NumberField IsDedekindDomain Matrix Filter Topology Finset
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GammaVerticalStrips
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph LocalHarmonicAnalysis.GelfandKazhdan AutomorphicRepresentationsGL LocalHarmonicAnalysis.WeilRepresentationPresentation AutomorphicRepresentationsGL.Lc PiTensorProduct
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding ext GG
open AutomorphicComparison (Rp GLv ParabolicInducedSpace IsSubquotientRep Quo)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem hecke_emb {ρ : Rp (GLv (Fin n) v)} (g : ρ.Good) (s : ρ.Sph) : ∃ z : Fin n → ℂ,
    HeckeM ρ (fun a => (qv v : ℂ) ^ (-z a)) ∧ Emb (ParabolicInducedSpace (borel n) (fun i => AutomorphicRepresentationsGL.triv (GLv ((borel n).B i) v)) z) ρ := by
  obtain ⟨𝔤, U, z, T, inj, hT, e⟩ := sph_emb g s
  obtain ⟨χ, hχ⟩ := exists_sat U.1
  obtain ⟨e1⟩ := exists_equiv U.1
  choose w hw using fun a => exists_log v (y_ne U.1 hχ z a)
  have ew : 𝔤.y χ z = fun a => (qv v : ℂ) ^ (-(-w a)) := funext fun a => by rw [neg_neg, hw]
  let E : 𝔤.Y ≃ₗ[ℂ] PiTensorProduct ℂ fun i => (AutomorphicRepresentationsGL.triv (GLv ((borel n).B i) v)).Y :=
    e1.trans (PiTensorProduct.constantBaseRingEquiv (Fin n) ℂ).toLinearEquiv.symm
  let S := (LinearMap.compLeft E.toLinearMap (GLv (Fin n) v)) ∘ₗ T
  have si : Function.Injective S := fun x y h => inj (funext fun g => E.injective (congrFun h g))
  have se : ∀ g x, S (ρ.π g x) = rt g (S x) := fun g x => funext fun u => congrArg E (congrFun (e g x) u)
  have mem : ∀ x, S x ∈ ParabolicInducedSpace (borel n) (fun i => AutomorphicRepresentationsGL.triv (GLv ((borel n).B i) v)) (fun a => -w a) := fun x => by
    obtain ⟨a, b⟩ := (mem_Pi' U hχ).1 (hT x)
    refine AutomorphicComparison.mem_parabolicInducedSpace.2 ⟨a.comp E, fun l p g h => ?_⟩
    refine (congrArg E (b p (fun a b c => h.1 a b c) g)).trans ((map_smul _ _ _).trans ?_)
    rw [ew, ← borel_char h]
    exact congrArg _ (LinearMap.congr_fun PiTensorProduct.map_one _).symm
  have em : Emb (ParabolicInducedSpace (borel n) (fun i => AutomorphicRepresentationsGL.triv (GLv ((borel n).B i) v)) (fun a => -w a)) ρ := ⟨S, si, mem, se⟩
  exact ⟨fun a => -w a, ⟨s, _, em.subquotient_of_embedding, fun _ => rfl⟩, em⟩
theorem sph_ind (β : Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)) (z : Fin β.r → ℂ) (h : ∀ i, (π i).Good)
    (hs : ∀ i, (π i).Sph) : ∃ f ∈ ParabolicInducedSpace β π z, f ≠ 0 ∧ ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k f = f := by
  classical
  choose y hy hk using hs
  have fix : ∀ l p, β.HasLeviComponent l p → p ∈ PrincipalCongruenceSubgroupGL v (Fin n) 0 → AutomorphicRepresentationsGL.Lc.act β π z l (tprod ℂ y) = tprod ℂ y := fun l p e hp => by
    have c : ∀ {l : ∀ i, GLv (β.B i) v} {p : GLv (Fin n) v}, β.HasLeviComponent l p → Cong v 0 p.val → ∀ i, Cong v 0 (l i).val :=
      fun e hp i a b => by simpa [← e.2, one_apply, Subtype.ext_iff] using hp a.1 b.1
    have k : ∀ i, l i ∈ PrincipalCongruenceSubgroupGL v _ 0 := fun i => ⟨c e hp.1 i, c e.inv hp.2 i⟩
    have k2 : ∀ i, (π i).π (l i) (y i) = y i := fun i => hk i _ (principalCongruenceSubgroupGL_le₄ 0 (k i))
    simp [AutomorphicRepresentationsGL.Lc.act, fun i => norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ 0 (k i)), k2]
  let D : GLv (Fin n) v → Prop := fun g => ∃ l, ∃ p, β.HasLeviComponent l p ∧ p⁻¹ * g ∈ PrincipalCongruenceSubgroupGL v (Fin n) 0
  let f : GLv (Fin n) v → ⨂[ℂ] i, (π i).Y := fun g => if h : D g then AutomorphicRepresentationsGL.Lc.act β π z h.choose (tprod ℂ y) else 0
  have hf : ∀ g l p, β.HasLeviComponent l p → p⁻¹ * g ∈ PrincipalCongruenceSubgroupGL v (Fin n) 0 → f g = AutomorphicRepresentationsGL.Lc.act β π z l (tprod ℂ y) := fun g l p e hp => by
    have d : D g := ⟨l, p, e, hp⟩
    obtain ⟨p', e', hp'⟩ := d.choose_spec
    simp only [f, dif_pos d]
    rw [← fix _ _ (e'.inv.mul e) (by simpa [mul_assoc] using mul_mem hp' (inv_mem hp)), ← AutomorphicRepresentationsGL.Lc.act_mul,
      fix _ _ (e'.inv.mul e) (by simpa [mul_assoc] using mul_mem hp' (inv_mem hp)), mul_inv_cancel_left]
  have inv : ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) 0, rt j f = f := fun j hj => funext fun g => by
    by_cases d : D g
    · obtain ⟨l, p, e, hp⟩ := d
      rw [hf g l p e hp]; exact hf _ l p e (by rw [← mul_assoc]; exact mul_mem hp hj)
    · simp only [rt, f, dif_neg d]
      exact dif_neg fun ⟨l, p, e, hp⟩ => d ⟨l, p, e, by simpa [mul_assoc] using mul_mem hp (inv_mem hj)⟩
  refine ⟨f, AutomorphicRepresentationsGL.Lc.mem_I.2 ⟨smooth_iff_exists_open_subgroup.2 ⟨_, principalCongruenceSubgroupGL_open 0, inv⟩, fun l p g e => ?_⟩, fun e => tprod_ne hy ?_,
    fun k hk => inv k (by rw [principalCongruenceSubgroupGL_zero]; exact hk)⟩
  · by_cases d : D g
    · obtain ⟨l', p', e', hp⟩ := d
      rw [hf g l' p' e' hp, hf _ _ _ (e.mul e') (by simpa [mul_assoc] using hp), AutomorphicRepresentationsGL.Lc.act_mul]
    · simp only [f, dif_neg d, map_zero]
      exact dif_neg fun ⟨l', p', e', hp⟩ => d ⟨_, _, e.inv.mul e', by simpa [mul_assoc] using hp⟩
  · rw [← AutomorphicRepresentationsGL.Lc.act_one β π z (tprod ℂ y), ← hf 1 1 1 Blocks.HasLeviComponent.one (by simp), e]; rfl
theorem exists_spherical_subquotient_induced (β : Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)) (z : Fin β.r → ℂ) (h : ∀ i, (π i).Good)
    (hs : ∀ i, (π i).Sph) : ∃ τ : Rp (GLv (Fin n) v), τ.Good ∧ τ.Sph ∧ IsSubquotientRep (ParabolicInducedSpace β π z) τ := by
  obtain ⟨f0, h0, n0, hK⟩ := sph_ind β π z h hs
  have hP := AutomorphicComparison.rightInvariant_parabolicInducedSpace (v := v) β π z
  let A : Submodule ℂ (GLv (Fin n) v → ⨂[ℂ] i, (π i).Y) := Submodule.span ℂ (Set.range fun g => rt g f0)
  have hAP : A ≤ ParabolicInducedSpace β π z := Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hP g f0 h0)
  have hA : IsRightInvariantSpace A := fun g y hy => by
    have : A ≤ A.comap (AutomorphicComparison.rtR _ _ g) := Submodule.span_le.2 (by
      rintro _ ⟨g', rfl⟩
      show rt g (rt g' f0) ∈ A
      rw [AutomorphicComparison.rightTranslate_rightTranslate₂]; exact Submodule.subset_span ⟨_, rfl⟩)
    exact this hy
  have hsm : ∀ f ∈ A, FSmooth f := fun f hf => (AutomorphicRepresentationsGL.Lc.mem_I.1 (hAP hf)).1
  let x : (AutomorphicComparison.invariantSubrepresentation A hA).Y := (⟨f0, Submodule.subset_span ⟨1, AutomorphicComparison.rt_one f0⟩⟩ : A)
  have x0 : x ≠ 0 := fun e => n0 (congrArg Subtype.val e)
  obtain ⟨ρ, p, g, ps, pe⟩ := AutomorphicComparison.irr_quot (AutomorphicComparison.invariantSubrepresentation A hA) (AutomorphicComparison.smooth_sub hA hsm) x x0 fun W hW hx => by
    refine eq_top_iff.2 fun a _ => ?_
    have : A ≤ W.map A.subtype := Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩
      exact ⟨(AutomorphicComparison.invariantSubrepresentation A hA).π g x, hW g x hx, rfl⟩)
    obtain ⟨b, hb, e⟩ := this a.2
    rwa [show b = a from Subtype.ext e] at hb
  have px : p x ≠ 0 := fun e => by
    have : ∀ a : A, p a = 0 := by
      have hk : A ≤ (LinearMap.ker p).map A.subtype := Submodule.span_le.2 (by
        rintro _ ⟨g, rfl⟩
        refine ⟨(AutomorphicComparison.invariantSubrepresentation A hA).π g x, ?_, rfl⟩
        show p ((AutomorphicComparison.invariantSubrepresentation A hA).π g x) = 0
        rw [pe, e, map_zero])
      intro a
      obtain ⟨b, hb, e'⟩ := hk a.2
      rwa [show b = a from Subtype.ext e'] at hb
    obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
    obtain ⟨a, rfl⟩ := ps y
    exact hy (this a)
  refine ⟨ρ, g, ⟨p x, px, fun k hk => ?_⟩, A, hAP, hA, AutomorphicComparison.quo_of hA p ps pe⟩
  rw [← pe]; congr 1; exact Subtype.ext (hK k hk)
end RankinSelbergTheory.GammaVerticalStrips
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Finset
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GammaVerticalStrips
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace IsSubquotientRep Quo)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem reidx_tw {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) (c : ℂ) :
    reidx e ((AutomorphicRepresentationsGL.triv (GLv ι v)).tw c) = (AutomorphicRepresentationsGL.triv (GLv ι' v)).tw c := by
  unfold reidx AutomorphicComparison.Rp.tw AutomorphicRepresentationsGL.triv
  congr 1
  ext g y
  simp [Matrix.det_reindex_self]
theorem iso_reidx {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
    (ρ : Rp (GLv ι' v)) : IsIsomorphicRep ρ (reidx e (reidx e.symm ρ)) :=
  ⟨LinearEquiv.refl ℂ _, fun g y => by
    show ρ.π g y = ρ.π _ y
    congr 2
    apply Units.ext; ext a b; simp⟩
theorem borel_eq (γ : Blocks n) (h : ∀ k, Subsingleton (γ.B k)) : γ = borel n := by
  obtain ⟨r, blk, mono, surj⟩ := γ
  have inj : Function.Injective blk := fun a b e => by
    have := h (blk b)
    exact congrArg Subtype.val (Subsingleton.elim (⟨a, e⟩ : {x // blk x = blk b}) ⟨b, rfl⟩)
  have hr : r = n := by simpa using (Fintype.card_of_bijective ⟨inj, surj⟩).symm
  subst hr
  have sm : StrictMono blk := mono.strictMono_of_injective inj
  have : blk = id := by
    have := Subsingleton.elim (sm.orderIsoOfSurjective blk surj) (OrderIso.refl _)
    funext a; exact congrArg (fun e : Fin r ≃o Fin r => e a) this
  subst this
  rfl
theorem satake_of_spherical_subquotient_induced {β : Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i)
    (ρ : ∀ i, Rp (GLv (Fin (m i)) v)) (hg : ∀ i, (ρ i).Good) (zz : ∀ i, Fin (m i) → ℂ)
    (he : ∀ i, Emb (ParabolicInducedSpace (borel (m i)) (fun j => AutomorphicRepresentationsGL.triv (GLv ((borel (m i)).B j) v)) (zz i)) (ρ i))
    {τ : Rp (GLv (Fin n) v)} (hτ : τ.Sph) (hq : IsSubquotientRep (ParabolicInducedSpace β (fun i => reidx (o i).symm.toEquiv (ρ i)) 0) τ) :
    ∃ Z : Fin n → ℂ, HeckeM τ (fun a => (qv v : ℂ) ^ (-Z a)) ∧
      ms (fun a => (qv v : ℂ) ^ (-Z a)) = ∑ i, ms (fun j => (qv v : ℂ) ^ (-zz i j)) := by
  let σ : ∀ i j, Rp (GLv ((borel (m i)).B j) v) := fun i j => (AutomorphicRepresentationsGL.triv _).tw (zz i j)
  have hst : ∀ i, Emb (ParabolicInducedSpace (borel (m i)) (σ i) 0) (reidx (o i).toEquiv (reidx (o i).symm.toEquiv (ρ i))) := fun i => by
    have e1 : ParabolicInducedSpace (borel (m i)) (σ i) 0 = ParabolicInducedSpace (borel (m i)) (fun j => AutomorphicRepresentationsGL.triv (GLv ((borel (m i)).B j) v)) (zz i) :=
      (ind_tw (β := borel (m i)) (π := fun j => AutomorphicRepresentationsGL.triv (GLv ((borel (m i)).B j) v)) (z := zz i) 0).trans
        (congrArg _ (add_zero _))
    rw [e1]
    exact emb_iso (he i) (iso_reidx (o i).toEquiv (ρ i))
  obtain ⟨γ, o', f, hle⟩ := stage (fun i => good_reidx _ (hg i)) o (fun i => borel (m i)) σ hst
  have hq' := hle.subquotient_mono hq
  have ss : ∀ k, Subsingleton (γ.B k) := fun k => by
    have : Subsingleton ((borel (m (o' k).1)).B (o' k).2) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
    exact (f k).subsingleton
  have hγ := borel_eq γ ss
  subst hγ
  let Z : Fin (borel n).r → ℂ := fun k => zz (o' k).1 (o' k).2
  have e2 : (fun k => reidx (f k) (σ (o' k).1 (o' k).2)) = fun k => (AutomorphicRepresentationsGL.triv (GLv ((borel n).B k) v)).tw (Z k) :=
    funext fun k => reidx_tw _ _
  have tr : ∀ π₁ π₂ : ∀ k, Rp (GLv ((borel n).B k) v), π₁ = π₂ → IsSubquotientRep (ParabolicInducedSpace (borel n) π₁ 0) τ →
      IsSubquotientRep (ParabolicInducedSpace (borel n) π₂ 0) τ := by rintro _ _ rfl h; exact h
  replace hq' := tr _ _ e2 hq'
  rw [ind_tw (β := borel n) (π := fun k => AutomorphicRepresentationsGL.triv (GLv ((borel n).B k) v)) (z := Z) 0] at hq'
  replace hq' : IsSubquotientRep (ParabolicInducedSpace (borel n) (fun k => AutomorphicRepresentationsGL.triv (GLv ((borel n).B k) v)) Z) τ := by
    have hz : (Z + 0 : Fin (borel n).r → ℂ) = Z := funext fun a => add_zero (Z a)
    exact hz ▸ hq'
  refine ⟨Z, ⟨hτ, Z, hq', fun _ => rfl⟩, ?_⟩
  let G : (Σ i, Fin (borel (m i)).r) → ℂ := fun s => (qv v : ℂ) ^ (-zz s.1 s.2)
  have h1 : ms (fun a => (qv v : ℂ) ^ (-Z a)) = (Finset.univ : Finset (Σ i, Fin (borel (m i)).r)).val.map G :=
    (Multiset.map_map G o' _).symm.trans (congrArg (Multiset.map G) (Multiset.map_univ_val_equiv o'))
  refine h1.trans ?_
  rw [← Finset.univ_sigma_univ]
  show (Multiset.sigma Finset.univ.val fun i => (Finset.univ : Finset (Fin (borel (m i)).r)).val).map G = _
  rw [Multiset.sigma, Multiset.map_bind, Finset.sum_eq_multiset_sum, Multiset.bind, Multiset.join]
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  rw [Multiset.map_map]; rfl
end RankinSelbergTheory.GammaVerticalStrips
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GammaVerticalStrips
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace IsSubquotientRep Quo)
theorem sph_reidx' {F : Type} [Field F] [NumberField F] {v : Pl F} {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) {ρ : Rp (GLv ι v)} (h : ρ.Sph) : (reidx e ρ).Sph := by
  obtain ⟨y, a, b⟩ := h
  exact ⟨y, a, fun k hk => b _ (mem_integralGLSubgroup.2 ⟨fun _ _ => (mem_integralGLSubgroup.1 hk).1 _ _, fun _ _ => (mem_integralGLSubgroup.1 hk).2 _ _⟩)⟩
theorem cuspidalDatum_blockSize_pos {K : Type} [Field K] [NumberField K] {n : ℕ} (x : EssentiallyCuspidalLeviDatum K n) (i : Fin x.β.r) : 0 < x.m i := by
  obtain ⟨a, ha⟩ := x.β.surj i
  have : Nonempty (Fin (x.m i)) := ⟨(x.o i).symm ⟨a, ha⟩⟩
  simpa using Fintype.card_pos (α := Fin (x.m i))
theorem cuspidalDatum_sum_blockSize {K : Type} [Field K] [NumberField K] {n : ℕ} (x : EssentiallyCuspidalLeviDatum K n) : ∑ i, x.m i = n := by
  have e : ∀ i, x.m i = Fintype.card (x.β.B i) := fun i => by
    simpa using Fintype.card_congr (x.o i).toEquiv
  simp only [e]
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv x.β.blk), Fintype.card_fin]
theorem cuspidalDatum_satake_multiset {K : Type} [Field K] [NumberField K] {n : ℕ} (x : EssentiallyCuspidalLeviDatum K n) (v : Pl K)
    (hs : ∀ i, ((x.f i).loc v).Sph) : ∃ t : ∀ i, Fin (x.m i) → ℂ, (∀ i, HeckeM ((x.f i).loc v) (t i)) ∧
      (∃ τ, x.IsUnramifiedSubquotient v τ) ∧ ∀ τ, x.IsUnramifiedSubquotient v τ → ∃ γ : Fin n → ℂ, HeckeM τ γ ∧ ms γ = ∑ i, ms (t i) := by
  choose zz hz he using fun i => hecke_emb (good (x.f i) v) (hs i)
  refine ⟨fun i j => (qv v : ℂ) ^ (-zz i j), hz, ?_, fun τ ⟨_, hτ, hq⟩ => ?_⟩
  · obtain ⟨τ, g, s, q⟩ := exists_spherical_subquotient_induced x.β (fun i => reidx (x.o i).symm.toEquiv ((x.f i).loc v)) 0
      (fun i => good_reidx _ (good (x.f i) v)) (fun i => sph_reidx' _ (hs i))
    exact ⟨τ, g, s, q⟩
  · obtain ⟨Z, h1, h2⟩ := satake_of_spherical_subquotient_induced x.o (fun i => (x.f i).loc v) (fun i => good (x.f i) v) zz he hτ hq
    exact ⟨_, h1, h2⟩
theorem cuspidalSupportUniqueness_of_part (hP : Part) : AutomorphicRepresentationsGL.CuspidalSupportUniqueness := by
  intro K _ _ n x y V hn H
  refine isobaricStrongMultiplicityOne_of_partial hP K x.β.r y.β.r x.m y.m x.f y.f (cuspidalDatum_blockSize_pos x) (cuspidalDatum_blockSize_pos y) ((cuspidalDatum_sum_blockSize x).trans (cuspidalDatum_sum_blockSize y).symm) ?_
  have hV : ∀ᶠ v in cofinite, v ∉ V := V.finite_toSet.compl_mem_cofinite
  filter_upwards [hV] with v hv
  obtain ⟨h1, h2, h3⟩ := H v hv
  obtain ⟨t, ht, ⟨τ, hτ⟩, hx⟩ := cuspidalDatum_satake_multiset x v h1
  obtain ⟨t', ht', ⟨τ', hτ'⟩, hy⟩ := cuspidalDatum_satake_multiset y v h2
  obtain ⟨γ, g1, g2⟩ := hx τ hτ
  obtain ⟨γ', g1', g2'⟩ := hy τ' hτ'
  obtain ⟨e, he⟩ := h3 τ τ' hτ hτ'
  have := satakeMultiset_twist_absDet g1 hτ.1.1 g1' hτ'.1.1 e 0 fun g w => by simp [he]
  refine ⟨t, t', ht, ht', ?_⟩
  rw [← g2, ← g2']
  simpa using this
end RankinSelbergTheory.GammaVerticalStrips
end
end
