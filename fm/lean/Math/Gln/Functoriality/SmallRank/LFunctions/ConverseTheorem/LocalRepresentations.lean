import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Statement
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.ConverseTheoremClasses
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.WhittakerFamily
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.C2
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)
variable {k : Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)} {v : AutomorphicTensorProduct.Pl k} {n : ℕ}
theorem rho_spec (φ : CD S (n + 1)) (hv : v ∉ S) : (rho φ v).Good ∧ AutomorphicRepresentationsGL.Generic (rho φ v) (ψv v) ∧
    supp (cl (x := ptV k v) (rho φ v)) = (φ.D v).bind supp := by
  have hg := φ.gen v hv
  obtain ⟨a, ⟨m, ρ, g, c, gn⟩, sq⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_isGenericClass_subquotient (x := ptV k v) (ψ := ψv v) (L := (φ.D v).toList) (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v)
    (fun a ha => (hg.1 a (Multiset.mem_toList.1 ha)).1) (fun a ha => (hg.1 a (Multiset.mem_toList.1 ha)).2)
  have d1 : dm a = n + 1 := by
    have e : ((φ.D v).toList.map dm).sum = ((φ.D v).map dm).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [sq.dim.1]
    exact e.trans hg.2
  have d2 : dm a = m := by rw [← c]; simpa using LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g
  obtain rfl : m = n + 1 := d2.symm.trans d1
  have s : supp a = (φ.D v).bind supp := by
    rw [sq.supp, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]; rfl
  exact Classical.epsilon_spec (p := fun ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (n + 1)) v) =>
    ρ.Good ∧ AutomorphicRepresentationsGL.Generic ρ (ψv v) ∧ supp (cl (x := ptV k v) ρ) = (φ.D v).bind supp)
    ⟨ρ, g, LocalHarmonicAnalysis.Ja.gen_of gn, by rw [c]; exact s⟩
theorem wf_of_mem {n : ℕ} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} {ψ Λ} (Sw : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) {W : AutomorphicComparison.GLv (Fin n) v → ℂ}
    (h : W ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.Wh ρ ψ)) : ∃ y, W = LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ y := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Sw.wh.1 hx
  | zero => exact ⟨0, by funext g; simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf]⟩
  | add x y _ _ a b =>
    obtain ⟨y1, rfl⟩ := a
    obtain ⟨y2, rfl⟩ := b
    exact ⟨y1 + y2, by funext g; simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf]⟩
  | smul c x _ a =>
    obtain ⟨y, rfl⟩ := a
    exact ⟨c • y, by funext g; simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf]⟩
theorem span_whittakerModel_eq {n : ℕ} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} {ψ Λ} (Sw : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData ρ.π ψ Λ) :
    (Submodule.span ℂ (AutomorphicRepresentationsGL.Wh ρ ψ) : Set _) = AutomorphicRepresentationsGL.Wh ρ ψ :=
  Set.Subset.antisymm (fun _ h => let ⟨y, e⟩ := wf_of_mem Sw h; Sw.wh.2 ⟨y, e⟩) Submodule.subset_span
theorem rightTranslate_mem_whittakerModel₂ {n : ℕ} (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)) (ψ : AddChar (AdelicSymplecticBasics.Fv k v) Circle) (h : AutomorphicComparison.GLv (Fin n) v)
    {W} (hW : W ∈ AutomorphicRepresentationsGL.Wh ρ ψ) : SymplecticTransfer.rt h W ∈ AutomorphicRepresentationsGL.Wh ρ ψ := by
  obtain ⟨Λ, hΛ, y, rfl⟩ := hW
  refine ⟨Λ, hΛ, ρ.π h y, funext fun g => ?_⟩
  simp only [SymplecticTransfer.rightTranslate_apply₂, map_mul, Module.End.mul_apply]
theorem localWhittakerSpaces_rightInvariant (φ : CD S (n + 1)) (v : SymplecticTransfer.Pf k S) : SymplecticTransfer.IsRightInvariantSpace (LocalWhittakerSpaces φ v) := fun h W hW => by
  induction hW using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (rightTranslate_mem_whittakerModel₂ _ _ h hx)
  | zero => exact (show SymplecticTransfer.rt h (0 : AutomorphicComparison.GLv (Fin (n + 1)) v.1 → ℂ) = 0 from rfl) ▸ zero_mem _
  | add x y _ _ a b => exact (show SymplecticTransfer.rt h (x + y) = SymplecticTransfer.rt h x + SymplecticTransfer.rt h y from rfl) ▸ add_mem a b
  | smul c x _ a => exact (show SymplecticTransfer.rt h (c • x) = c • SymplecticTransfer.rt h x from rfl) ▸ Submodule.smul_mem _ c a
theorem exists_spherical_whittaker_one_eq_one {n : ℕ} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} {ψ : AddChar (AdelicSymplecticBasics.Fv k v) Circle} (g : ρ.Good) (w : AutomorphicRepresentationsGL.Generic ρ ψ)
    (s : ρ.Sph) (hc : Continuous ψ) (h1 : ψ ≠ 1) (hψ : SymplecticTransfer.Unram v ψ) :
    ∃ W, UnitaryConverseTheorem.IsSphericalGenerator (Submodule.span ℂ (AutomorphicRepresentationsGL.Wh ρ ψ)) W ∧ W 1 = 1 := by
  obtain ⟨Λ, Sw⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic hc h1 g w
  obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex g s
  obtain ⟨y, hy, cs⟩ := RankinSelbergTheory.sph_vec Sw hα hψ
  have one := RankinSelbergTheory.cs_one cs
  have mem : ∀ y', LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ y' ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.Wh ρ ψ) := fun y' =>
    Submodule.subset_span (Sw.wh.2 ⟨y', rfl⟩)
  have y0 : y ≠ 0 := fun e => by
    rw [e] at one
    simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf] at one
  refine ⟨LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ y, ⟨mem y, fun e => ?_, fun k₀ hk => RankinSelbergTheory.isCasselmanShalika_rightTranslate cs hk, fun W' hW' hK => ?_, ?_⟩, one⟩
  · rw [e] at one
    simp at one
  · obtain ⟨y', rfl⟩ := wf_of_mem Sw hW'
    have hK' : ∀ k₀ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ρ.π k₀ y' = y' := fun k₀ hk => sub_eq_zero.1 (RankinSelbergTheory.eq_zero_of_whittakerFunctional_eq_zero Sw fun h => by
      have := congrFun (hK k₀ hk) h
      simp only [SymplecticTransfer.rightTranslate_apply₂, LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, map_mul, Module.End.mul_apply] at this
      rw [map_sub, map_sub, this, sub_self])
    refine ⟨Λ y', funext fun h => ?_⟩
    simpa [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf] using RankinSelbergTheory.hecke_cs Sw.s hα hψ Sw.w hK' cs h
  · refine le_antisymm (Submodule.span_le.2 ?_) fun W' hW' => ?_
    · rintro _ ⟨h, rfl⟩
      show SymplecticTransfer.rt h (LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ y) ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.Wh ρ ψ)
      rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.rt_Wf_eq_Wf_apply]
      exact mem _
    obtain ⟨y', rfl⟩ := wf_of_mem Sw hW'
    let A : Submodule ℂ ρ.Y := Submodule.span ℂ (Set.range fun h => ρ.π h y)
    have inv : ∀ h, ∀ ξ ∈ A, ρ.π h ξ ∈ A := fun h ξ hξ => by
      induction hξ using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        exact Submodule.subset_span ⟨h * a, by simp [map_mul]⟩
      | zero => simp
      | add x y _ _ a b => rw [map_add]; exact add_mem a b
      | smul c x _ a => rw [map_smul]; exact Submodule.smul_mem _ c a
    have top : A = ⊤ := (Sw.i.2 A inv).resolve_left fun e => y0 ((Submodule.eq_bot_iff _).1 e y
      (Submodule.subset_span ⟨1, by simp⟩))
    have : y' ∈ A := top ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact Submodule.subset_span ⟨a, LocalHarmonicAnalysis.MirabolicRankinSelberg.rt_Wf_eq_Wf_apply _ _⟩
    | zero =>
      rw [show LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ 0 = 0 from funext fun g => by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf]]
      exact zero_mem _
    | add x y _ _ a b =>
      rw [show LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ (x + y) = LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ x + LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ y from funext fun g => by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf]]
      exact add_mem (a (mem _)) (b (mem _))
    | smul c x _ a =>
      rw [show LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ (c • x) = c • LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ x from funext fun g => by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf]]
      exact Submodule.smul_mem _ c (a (mem _))
end UnitaryConverseTheorem.Cp.C2
end
end
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct ClassEmbedsInProduct Dat)
theorem locF : LocalWhittakerFamilyProperties := fun _ k _ n D => by
  have WS : ∀ v : SymplecticTransfer.Pf k D.S, ∃ Λ, LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData (rho D.φ v.1).π (ψv v.1) Λ := fun v =>
    LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1).1 (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1).2 (C2.rho_spec D.φ v.2).1 (C2.rho_spec D.φ v.2).2.1
  refine ⟨⟨fun v => C2.localWhittakerSpaces_rightInvariant D.φ v, fun v W hW => ?_, fun v => ?_, ?_⟩, fun v hv => ?_⟩
  · obtain ⟨Λ, Sw⟩ := WS v
    obtain ⟨y, rfl⟩ := C2.wf_of_mem Sw hW
    exact SymplecticTransfer.smooth_of_eventually_rightTranslate_eq ((LocalHarmonicAnalysis.Jac.smooth_iff.1 Sw.s y).mono fun j e => by rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.rt_Wf_eq_Wf_apply, e])
  · obtain ⟨Λ, Sw⟩ := WS v
    obtain ⟨y, hy⟩ := Sw.one
    exact ⟨_, Submodule.subset_span (Sw.wh.2 ⟨y, rfl⟩), by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, hy]⟩
  · obtain ⟨b, hb⟩ := D.φ.unr
    have hu : ∀ᶠ v : SymplecticTransfer.Pf k D.S in cofinite, SymplecticTransfer.Unram v.1 (ψv v.1) ∧
        ∀ a ∈ D.φ.D v.1, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z) :=
      Subtype.val_injective.tendsto_cofinite.eventually ((RankinSelbergTheory.psi_unr k).and hb)
    filter_upwards [hu] with v ⟨un, hv⟩
    obtain ⟨g, w, sp⟩ := C2.rho_spec D.φ v.2
    have e : (D.φ.D v.1).bind supp = D.φ.D v.1 := BaseChangeAndInduction.LocalWhittakerBounds₃.bind_self _ fun a ha => by
      obtain ⟨z, -, rfl⟩ := hv a ha
      exact (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont z)).supp
    have s : (rho D.φ v.1).Sph := AutomorphicTensorProduct.sph_of_irr (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1) (D.φ.gen v.1 v.2).1 (D.loc v.1 v.2).1
      (fun a ha => let ⟨z, _, h⟩ := hv a ha; ⟨z, h⟩) g (by rw [sp, e])
    exact C2.exists_spherical_whittaker_one_eq_one g w s (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1).1 (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1).2 un
  · obtain ⟨g, w, sp⟩ := C2.rho_spec D.φ hv
    refine ⟨g, w, sp, ?_, ?_⟩
    · have c := BaseChangeAndInduction.cc_spec (x := ptV k v) g
      have d : 0 < dm (cl (x := ptV k v) (rho D.φ v)) := by
        rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := ptV k v) g]; simp
      rwa [← BaseChangeAndInduction.multisetCentralChar_support d, sp, (D.loc v hv).2] at c
    · obtain ⟨Λ, Sw⟩ := WS ⟨v, hv⟩
      exact C2.span_whittakerModel_eq Sw
open AutomorphicTensorProduct.Xc in
theorem classE : ClassE := by
  intro _ k _ n D hC
  obtain ⟨l, ρ, z, -, hT⟩ := hC
  have pos : ∀ i, 0 < l.m i := fun i => by
    have := Fintype.card_congr (l.e i).toEquiv
    rw [Fintype.card_fin] at this
    rw [← this]; exact Fintype.card_pos_iff.2 (AutomorphicRepresentationsGL.Lc.ne_B l.β i)
  let A : Isob k := (Finset.univ.val : Multiset (Fin l.β.r)).map fun i => cf ((ρ i).twAbs (z i)) (pos i)
  refine ⟨A, ?_, fun v hv => ?_⟩
  · have : AutomorphicTensorProduct.rank A = ∑ i, l.m i := by
      simp only [AutomorphicTensorProduct.rank, A, Multiset.map_map]; rfl
    exact this.trans ((Finset.sum_congr rfl fun i _ => by
      have := Fintype.card_congr (l.e i).toEquiv
      rw [Fintype.card_fin] at this; exact this.symm).trans (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sum_card l.β))
  obtain ⟨T, hT⟩ := hT ⟨v, hv⟩
  have sp := C2.rho_spec D.φ hv
  have emb : AutomorphicRepresentationsGL.Lc.Emb (l.I ρ z v) (rho D.φ v) := emb_nz sp.1 hT
  let π' : ∀ i, AutomorphicComparison.Rp (AutomorphicComparison.GLv (l.β.B i) v) := fun i => reidx (l.e i).toEquiv ((ρ i).loc v)
  have dat : LocalHarmonicAnalysis.LinkedSegments.Dat (x := ptV k v) l.β (fun i => (π' i).tw (z i)) (List.ofFn fun i => localComponentClass ((ρ i).twAbs (z i)) v) :=
    ⟨fun i => AutomorphicRepresentationsGL.Lc.good_tw (x := ptV k v) (AutomorphicRepresentationsGL.Lc.good_reidx _ (LocalCoefficients.locF_holds k _ (ρ i) v).1.1) _,
      congrArg List.ofFn (funext fun i => cl_blk (ρ i) v (z i) _)⟩
  have e0 : AutomorphicComparison.ParabolicInducedSpace l.β (fun i => (π' i).tw (z i)) 0 = l.I ρ z v := AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq (x := ptV k v) π' z
  have emb' : AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace l.β (fun i => (π' i).tw (z i)) 0) (rho D.φ v) := by rw [e0]; exact emb
  have el : ClassEmbedsInProduct (x := ptV k v) (cl (x := ptV k v) (rho D.φ v)) (List.ofFn fun i => localComponentClass ((ρ i).twAbs (z i)) v) :=
    ⟨n + 1, rho D.φ v, l.β, _, sp.1, rfl, dat, emb'⟩
  have hs := (LocalHarmonicAnalysis.LinkedSegments.ClassEmbedsInProduct.sq el).supp
  have hI : isobaricSupport A v = (D.φ.D v).bind supp := by
    rw [← sp.2.2, hs, List.map_ofFn, List.sum_ofFn]
    simp only [isobaricSupport, A, Multiset.bind, Multiset.map_map]; rfl
  refine ⟨hI, fun u π hπ => ?_⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
  have e1 : (D.φ.D v).bind supp = D.φ.D v := by
    have : ∀ a ∈ D.φ.D v, supp a = {a} := fun a ha => by
      obtain ⟨w, rfl⟩ := u a ha
      exact LocalHarmonicAnalysis.LinkedSegments.Cu.supp (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont w))
    rw [Multiset.bind_congr this, Multiset.bind_singleton, Multiset.map_id']
  obtain ⟨y, y0, hy⟩ := AutomorphicTensorProduct.sph_of_irr (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v) (D.φ.gen v hv).1 (D.loc v hv).1 u sp.1 (le_of_eq (sp.2.2.trans e1))
  obtain ⟨U, iU, mU, eU⟩ := emb
  have s := UnitaryConverseTheorem.ind_unr (mU y) (fun h => y0 (iU (h.trans (map_zero U).symm))) (fun κ hκ => (eU κ y).symm.trans (congrArg U (hy κ hκ))) i
  exact AutomorphicTensorProduct.Sl.sph_abs (z i) ((AutomorphicRepresentationsGL.Red.sph_reidx (x := ptV k v) _).1 s)
end UnitaryConverseTheorem.Cp
end
end
