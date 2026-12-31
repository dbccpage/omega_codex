import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.ConjugatePlace
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IwahoriLevel
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
section
open scoped Classical Pointwise
open NumberField
noncomputable section
namespace PolarisedDeformation
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open AutomorphicRepresentationsGL (Cusp Fixes)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
namespace kb
variable {K : Fld} [NumberField K] {n : ℕ}

def PSv (π : Cusp K (Fin n)) (w : AutomorphicTensorProduct.Pl K) (Y : Multiset (BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV K w))) : Prop :=
  supp (AutomorphicTensorProduct.localComponentClass π w) = Y.map BaseChangeAndInduction.ch ∧ ∀ χ ∈ Y, Continuous χ ∧ ∃ z : ℂ, |z.re| < 1 / 2 ∧
    ∀ a, ‖(χ a : ℂ)‖ = ‖(BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K w) z a : ℂ)‖

variable {π : Cusp K (Fin n)} {P : Ideal Zb}

theorem exists_psv_of_psu {X : Multiset (G → ℂ)} (h : IsUnlinkedPrincipalSeries π P X) : ∃ hP : P.IsMaximal, ∃ Y, PSv π (pt K P hP).v Y ∧
    Multiset.Rel (fun χ ξ => ∀ g ∈ Ine P ⊓ Gal K, chQ (pt K P hP) χ g = ξ g) Y X := by
  obtain ⟨hP, Y, hs, hY, hr⟩ := h
  refine ⟨hP, Y, ⟨hs, fun χ hχ => ?_⟩, hr⟩
  obtain ⟨c, z, hz, hn⟩ := hY χ hχ
  exact ⟨c, z, hz, fun a => (hn a).trans (by rw [nu_eq]; exact rfl)⟩

theorem psu_of_psv_of_rel (hP : P.IsMaximal) {Y} (h : PSv π (pt K P hP).v Y) {X : Multiset (G → ℂ)}
    (hr : Multiset.Rel (fun χ ξ => ∀ g ∈ Ine P ⊓ Gal K, chQ (pt K P hP) χ g = ξ g) Y X) : IsUnlinkedPrincipalSeries π P X := by
  refine ⟨hP, Y, h.1, fun χ hχ => ?_, hr⟩
  obtain ⟨c, z, hz, hn⟩ := h.2 χ hχ
  exact ⟨c, z, hz, fun a => (hn a).trans (by rw [nu_eq]; exact rfl)⟩

theorem exists_psu_of_psv (hP : P.IsMaximal) {Y} (h : PSv π (pt K P hP).v Y) : ∃ X, IsUnlinkedPrincipalSeries π P X :=
  ⟨_, psu_of_psv_of_rel hP h (Multiset.rel_map_right.2 (Multiset.rel_refl_of_refl_on fun _ _ _ _ => rfl))⟩

section tr
variable {u v : AutomorphicTensorProduct.Pl K} {e : (WeilDeligneTheory.ptV K u).K ≃+* (WeilDeligneTheory.ptV K v).K}

theorem dual_pull_charClass (χ : BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV K v)) : mirrorClass (BaseChangeAndInduction.pull e.toRingHom (BaseChangeAndInduction.ch χ)) = BaseChangeAndInduction.ch (BaseChangeAndInduction.cU e χ)⁻¹ := by
  rw [BaseChangeAndInduction.pull_character_class, BaseChangeAndInduction.classDual_character]

theorem T_nu (he : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e) (z : ℂ) :
    mirrorClass (BaseChangeAndInduction.pull e.toRingHom (BaseChangeAndInduction.ch (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K v) z))) = BaseChangeAndInduction.ch (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K u) (-z)) := by
  rw [dual_pull_charClass, BaseChangeAndInduction.nu_pull he, BaseChangeAndInduction.nu_neg]

theorem supp_T (he : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e) {a : Cl (WeilDeligneTheory.ptV K v)} (ha : 0 < dm a) :
    supp (mirrorClass (BaseChangeAndInduction.pull e.toRingHom a)) = (supp a).map fun b => mirrorClass (BaseChangeAndInduction.pull e.toRingHom b) := by
  rw [BaseChangeAndInduction.support_classDual (by rw [BaseChangeAndInduction.rank_pull_class he]; exact ha), BaseChangeAndInduction.supp_pull he ha, Multiset.map_map]; rfl

theorem principalSeries_transport (he : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e) (hπ : AutomorphicTensorProduct.localComponentClass π u = mirrorClass (BaseChangeAndInduction.pull e.toRingHom (AutomorphicTensorProduct.localComponentClass π v)))
    (hd : 0 < dm (AutomorphicTensorProduct.localComponentClass π v)) {Y} (h : PSv π v Y) : PSv π u (Y.map fun χ => (BaseChangeAndInduction.cU e χ)⁻¹) := by
  have hs : supp (AutomorphicTensorProduct.localComponentClass π u) = (Y.map fun χ => (BaseChangeAndInduction.cU e χ)⁻¹).map BaseChangeAndInduction.ch := by
    rw [hπ, supp_T he hd, h.1, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun χ _ => dual_pull_charClass χ
  refine ⟨hs, fun χ' hχ' => ?_⟩
  obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 hχ'
  obtain ⟨c, z, hz, hn⟩ := h.2 χ hχ
  refine ⟨?_, -z, by rwa [Complex.neg_re, abs_neg], fun a => ?_⟩
  · exact (c.comp (Units.continuous_map he.cont)).inv
  · rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv, BaseChangeAndInduction.nu_neg, MonoidHom.inv_apply,
      Units.val_inv_eq_inv_val, norm_inv, ← BaseChangeAndInduction.nu_pull he z]
    exact congrArg (·⁻¹) (hn _)

end tr
end kb
end PolarisedDeformation
end
end
section
open scoped Classical Pointwise
open NumberField
noncomputable section
namespace PolarisedDeformation
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open AutomorphicRepresentationsGL (Cusp Fixes)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
namespace kb
variable {K : Fld} [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}

def Tr (π : Cusp K (Fin n)) (u v : AutomorphicTensorProduct.Pl K) : Prop := u = v ∨
  ∃ e : (WeilDeligneTheory.ptV K u).K ≃+* (WeilDeligneTheory.ptV K v).K, AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e ∧ AutomorphicTensorProduct.localComponentClass π u = mirrorClass (BaseChangeAndInduction.pull e.toRingHom (AutomorphicTensorProduct.localComponentClass π v))

theorem sph_supp (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (hn : 0 < n) (hu : π.Unitary) {v : AutomorphicTensorProduct.Pl K}
    (hs : (π.loc v).Sph) : ∃ Z : Multiset ℂ, supp (AutomorphicTensorProduct.localComponentClass π v) = Z.map (fun z => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K v) z)) ∧
      ∀ z ∈ Z, |z.re| < 1 / 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hsph, -, -, -⟩ := hG K n π v hn
  obtain ⟨-, Z, hsat, hsupp⟩ := hsph hs
  have hb := ((hE K n π v hn hu).1 hs).1
  exact ⟨Z, hsupp, fun z hz => re_bound (SymplecticTransfer.one_lt_residueCard₇ _) (hb _ (hsat ▸ Multiset.mem_map_of_mem _ hz))⟩

theorem sph_tr (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) (hn : 0 < n) (hu : π.Unitary) {u v : AutomorphicTensorProduct.Pl K} (H : Tr π u v)
    (hs : (π.loc v).Sph) : (π.loc u).Sph := by
  rcases H with rfl | ⟨e, he, hc⟩
  · exact hs
  obtain ⟨Z, hZ, hb⟩ := sph_supp hG hE hn hu hs
  have hd : 0 < dm (AutomorphicTensorProduct.localComponentClass π v) := by rw [(hG K n π v hn).2.2.2.1]; exact hn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsph', -, -⟩ := hG K n π u hn
  refine (hsph' (Z.map Neg.neg) ?_ fun z hz z' hz' => ?_).1
  · rw [hc, supp_T he hd, hZ, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => T_nu he z
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.1 hz'
    have a := hb y hy
    have b := hb y' hy'
    rw [abs_lt] at a b ⊢
    simp only [Complex.sub_re, Complex.neg_re]
    constructor <;> linarith

theorem unr_tr (hG : BaseChangeAndInduction.Glob) (hn : 0 < n) {u v : AutomorphicTensorProduct.Pl K} (H : Tr π u v)
    (h : BaseChangeAndInduction.UnrS (supp (AutomorphicTensorProduct.localComponentClass π v))) : BaseChangeAndInduction.UnrS (supp (AutomorphicTensorProduct.localComponentClass π u)) := by
  rcases H with rfl | ⟨e, he, hc⟩
  · exact h
  have hd : 0 < dm (AutomorphicTensorProduct.localComponentClass π v) := by rw [(hG K n π v hn).2.2.2.1]; exact hn
  intro a ha
  rw [hc, supp_T he hd] at ha
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨z, rfl⟩ := h b hb
  exact ⟨-z, T_nu he z⟩

theorem fixes_iw_of_tr (hG : BaseChangeAndInduction.Glob) (hn : 0 < n) {u v : AutomorphicTensorProduct.Pl K} (H : Tr π u v)
    (h : Fixes (π.loc v) (AutomorphicRepresentationsGL.Iw v n)) : Fixes (π.loc u) (AutomorphicRepresentationsGL.Iw u n) :=
  (hG K n π u hn).2.2.2.2.2.2.2.2.2.2.2.1.1 (unr_tr hG hn H ((hG K n π v hn).2.2.2.2.2.2.2.2.2.2.2.1.2 h))

theorem supercuspidal_of_transport {u v : AutomorphicTensorProduct.Pl K} (H : Tr π u v) (h : Cu (AutomorphicTensorProduct.localComponentClass π v)) : Cu (AutomorphicTensorProduct.localComponentClass π u) := by
  rcases H with rfl | ⟨e, he, hc⟩
  · exact h
  rw [hc]; exact (BaseChangeAndInduction.cuspidal_pull_class he h).dualClass_supercuspidal

theorem exists_psv_of_tr (hG : BaseChangeAndInduction.Glob) (hn : 0 < n) {u v : AutomorphicTensorProduct.Pl K} (H : Tr π u v) {Y} (h : PSv π v Y) :
    ∃ Y', PSv π u Y' := by
  rcases H with rfl | ⟨e, he, hc⟩
  · exact ⟨Y, h⟩
  have hd : 0 < dm (AutomorphicTensorProduct.localComponentClass π v) := by rw [(hG K n π v hn).2.2.2.1]; exact hn
  exact ⟨_, principalSeries_transport he hc hd h⟩

end kb
end PolarisedDeformation
end
end
section
open scoped Classical Pointwise
open NumberField
noncomputable section
namespace PolarisedDeformation
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open AutomorphicRepresentationsGL (Cusp Fixes)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
namespace kb
variable {K : Fld} [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} {P : Ideal Zb} {g : G}

theorem conj_mem_gal_of_fd (fd : Fd K) {s h : G} (hs : s ∈ Gal (kp K)) (hh : h ∈ Gal K) : s * h * s⁻¹ ∈ Gal K := by
  by_cases h0 : s ∈ Gal K
  · exact mul_mem (mul_mem h0 hh) (inv_mem h0)
  · have h1 : h * s⁻¹ ∉ Gal K := fun m => h0 (by simpa using inv_mem ((mul_mem_cancel_left hh).1 m))
    simpa [mul_assoc] using fd.1.two s hs (h * s⁻¹) (mul_mem (Gal_anti fd.1.le hh) (inv_mem hs)) h0 h1

theorem split_smul_of_mem_gal_maximalReal (fd : Fd K) (hg : g ∈ Gal (kp K)) (h : Spl K P) : Spl K (g • P) := by
  intro x hx
  obtain ⟨hD, hF⟩ := Subgroup.mem_inf.1 hx
  have h1 : g⁻¹ * x * g ∈ Dec P := by
    rw [mem_Dec] at hD ⊢
    rw [mul_smul, mul_smul, hD, inv_smul_smul]
  have h2 : g⁻¹ * x * g ∈ Gal (kp K) := mul_mem (mul_mem (inv_mem hg) hF) hg
  have := conj_mem_gal_of_fd fd hg (h ⟨h1, h2⟩)
  simpa [mul_assoc] using this

theorem transport_smul_of_conjSelfDual (hG : BaseChangeAndInduction.Glob) (hn : 0 < n) (conjSelfDual₂ : IsUnitaryConjSelfDual π) (hg : g ∈ Gal (kp K)) (hP : P.IsMaximal)
    (h' : (g • P).IsMaximal) : Tr π (pt K (g • P) h').v (pt K P hP).v := by
  by_cases hk : g ∈ Gal K
  · exact Or.inl (place_smul_of_mem_gal hk P hP h')
  · obtain ⟨-, cm, hc⟩ := conjSelfDual₂
    right
    rw [@place_smul_eq_conj_of_not_mem_gal K _ cm g hg hk P hP h']
    exact localComponentClass_conjPlace hG hn hc _

variable (hG : BaseChangeAndInduction.Glob) (hn : 0 < n) (conjSelfDual₂ : IsUnitaryConjSelfDual π) (hg : g ∈ Gal (kp K))
include hG hn conjSelfDual₂ hg

theorem spherical_smul (hE : BaseChangeAndInduction.LocalExponentBounds) (h : Sph π P) : Sph π (g • P) := by
  obtain ⟨hP, hs⟩ := h
  exact ⟨WeilDeligneTheory.max_smul g hP, sph_tr hG hE hn conjSelfDual₂.1 (transport_smul_of_conjSelfDual hG hn conjSelfDual₂ hg hP (WeilDeligneTheory.max_smul g hP)) hs⟩

theorem isSupercuspidalAt_smul (h : IsSupercuspidalAt₂ π P) : IsSupercuspidalAt₂ π (g • P) := by
  obtain ⟨hP, c⟩ := h
  exact ⟨WeilDeligneTheory.max_smul g hP, supercuspidal_of_transport (transport_smul_of_conjSelfDual hG hn conjSelfDual₂ hg hP (WeilDeligneTheory.max_smul g hP)) c⟩

theorem iwa_smul (h : HasIwahoriFixedVector π P) : HasIwahoriFixedVector π (g • P) := by
  obtain ⟨hP, c⟩ := h
  exact ⟨WeilDeligneTheory.max_smul g hP, fixes_iw_of_tr hG hn (transport_smul_of_conjSelfDual hG hn conjSelfDual₂ hg hP (WeilDeligneTheory.max_smul g hP)) c⟩

theorem exists_psu_smul {X : Multiset (G → ℂ)} (h : IsUnlinkedPrincipalSeries π P X) : ∃ X', IsUnlinkedPrincipalSeries π (g • P) X' := by
  obtain ⟨hP, Y, hY, -⟩ := exists_psv_of_psu h
  obtain ⟨Y', hY'⟩ := exists_psv_of_tr hG hn (transport_smul_of_conjSelfDual hG hn conjSelfDual₂ hg hP (WeilDeligneTheory.max_smul g hP)) hY
  exact exists_psu_of_psv (WeilDeligneTheory.max_smul g hP) hY'

end kb
end PolarisedDeformation
end
end
section
open scoped Classical Pointwise
open NumberField
noncomputable section
namespace PolarisedDeformation
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open AutomorphicRepresentationsGL (Cusp Fixes)
open AutomorphicTensorProduct.ParahoricSubgroups (ParahoricSubgroup₂ mem_parahoricSubgroup₂)
namespace kb
variable {K : Fld} [NumberField K] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem it_mem_PJ_neg {v : AutomorphicTensorProduct.Pl K} {μ : ι → ℤ} {g : AutomorphicComparison.GLv ι v} (h : g ∈ ParahoricSubgroup₂ v μ) : AutomorphicRepresentationsGL.Red.it g ∈ ParahoricSubgroup₂ v (-μ) := by
  have hi := inv_mem h
  rw [mem_parahoricSubgroup₂] at hi ⊢
  obtain ⟨k1, k2⟩ := hi
  rw [SymplecticTransfer.mem_integralGLSubgroup] at k1
  refine ⟨SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => k1.1 j i, fun i j => ?_⟩, fun a b hab => k2 b a (by simp at hab; omega)⟩
  have := k1.2 j i
  rwa [inv_inv] at this

theorem fixes_dual_parahoric_of_neg {v : AutomorphicTensorProduct.Pl K} {μ : ι → ℤ} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι v)} (h : Fixes ρ (ParahoricSubgroup₂ v (-μ))) :
    Fixes (AutomorphicRepresentationsGL.Red.du ρ) (ParahoricSubgroup₂ v μ) :=
  let ⟨y, hy, hf⟩ := h; ⟨y, hy, fun k hk => hf _ (it_mem_PJ_neg hk)⟩

theorem generalLinearGroup_map_mem_parahoric {u v : AutomorphicTensorProduct.Pl K} {e : (WeilDeligneTheory.ptV K u).K ≃+* (WeilDeligneTheory.ptV K v).K} (he : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e) {μ : ι → ℤ}
    {g : AutomorphicComparison.GLv ι u} (h : g ∈ ParahoricSubgroup₂ u μ) : Matrix.GeneralLinearGroup.map e.toRingHom g ∈ ParahoricSubgroup₂ v μ := by
  obtain ⟨k, s⟩ := h
  rw [SymplecticTransfer.mem_integralGLSubgroup] at k
  refine ⟨(SymplecticTransfer.mem_integralGLSubgroup (g := (Matrix.GeneralLinearGroup.map e.toRingHom g : AutomorphicComparison.GLv ι v))).2
    ⟨fun i j => ?_, fun i j => ?_⟩, fun a b hab => ?_⟩
  · exact (he.nrm (g.val i j)).le.trans (k.1 i j)
  · exact (he.nrm ((g⁻¹).val i j)).le.trans (k.2 i j)
  · exact (he.nrm (g.val a b)).trans_lt (s a b hab)

theorem fixes_pullback_parahoric {u v : AutomorphicTensorProduct.Pl K} {e : (WeilDeligneTheory.ptV K u).K ≃+* (WeilDeligneTheory.ptV K v).K} (he : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e) {μ : ι → ℤ}
    {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι v)} (h : Fixes ρ (ParahoricSubgroup₂ v μ)) : Fixes (BaseChangeAndInduction.pR e.toRingHom ρ) (ParahoricSubgroup₂ u μ) :=
  let ⟨y, hy, hf⟩ := h; ⟨y, hy, fun k hk => hf _ (generalLinearGroup_map_mem_parahoric he hk)⟩

def revB (β : SymplecticTransfer.Blocks n) : SymplecticTransfer.Blocks n where
  r := β.r
  blk a := Fin.rev (β.blk (Fin.rev a))
  mono a b h := Fin.rev_le_rev.2 (β.mono (Fin.rev_le_rev.2 h))
  surj i := let ⟨a, ha⟩ := β.surj (Fin.rev i); ⟨Fin.rev a, by simp [ha]⟩

theorem sz_revB (β : SymplecticTransfer.Blocks n) (i : Fin β.r) : AutomorphicTensorProduct.sz (revB β) i = AutomorphicTensorProduct.sz β (Fin.rev i) := by
  unfold AutomorphicTensorProduct.sz
  refine Finset.card_bij (fun a _ => Fin.rev a) (fun a ha => ?_) (fun a _ b _ e => Fin.rev_inj.1 e)
    (fun b hb => ⟨Fin.rev b, ?_, by simp⟩)
  · have h := (Finset.mem_filter.1 ha).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h' : Fin.rev (β.blk (Fin.rev a)) = i := Fin.val_inj.1 h
    rw [Fin.rev_eq_iff] at h'
    rw [h']
  · have h := (Finset.mem_filter.1 hb).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h' : β.blk b = Fin.rev i := Fin.val_inj.1 h
    show ((Fin.rev (β.blk (Fin.rev (Fin.rev b))) : Fin β.r) : ℕ) = i
    rw [Fin.rev_rev, h', Fin.rev_rev]

end kb
end PolarisedDeformation
end
end
section
open scoped Classical Pointwise
open NumberField
noncomputable section
namespace PolarisedDeformation
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open AutomorphicRepresentationsGL (Cusp Fixes)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open AutomorphicTensorProduct.ParahoricSubgroups (ParahoricSubgroup₂ mem_parahoricSubgroup₂)
namespace kb
variable {K : Fld} [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}

theorem mem_rev {k : ℕ} {m : Finset (Fin k)} {i : Fin k} : i ∈ m.map Fin.revPerm.toEmbedding ↔ Fin.rev i ∈ m := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 h
    rw [Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.rev_rev]; exact ha
  · intro h
    exact Finset.mem_map.2 ⟨Fin.rev i, h, by simp⟩

theorem rev_fix {v : AutomorphicTensorProduct.Pl K} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} (hn : 0 < n) (g : ρ.Good)
    (w : AutomorphicRepresentationsGL.Generic ρ (AutomorphicTensorProduct.ψv v)) {β : SymplecticTransfer.Blocks n} (h : Fixes ρ (AutomorphicTensorProduct.Par v β)) : Fixes ρ (AutomorphicTensorProduct.Par v (revB β)) := by
  obtain ⟨r, l, s⟩ := AutomorphicTensorProduct.exists_segments_of_generic hn g w
  have f : Fixes ρ (AutomorphicRepresentationsGL.Iw v n) := fixes_mono (iwahori_le_parahoric₃ v β) h
  obtain ⟨M, hM1, hM2⟩ := (AutomorphicTensorProduct.iwahori_segment_product_holds K v n r ρ l β hn g s f).1 h
  refine (AutomorphicTensorProduct.iwahori_segment_product_holds K v n r ρ l (revB β) hn g s f).2 ⟨fun j => (M j).map Fin.revPerm.toEmbedding,
    fun j => (Finset.card_map _).trans (hM1 j), fun i => ?_⟩
  rw [sz_revB β i, ← hM2 (Fin.rev i)]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_rev

theorem par_rev {v : AutomorphicTensorProduct.Pl K} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} {β : SymplecticTransfer.Blocks n}
    (h : Fixes ρ (AutomorphicTensorProduct.Par v (revB β))) : Fixes ρ (ParahoricSubgroup₂ v (-(AutomorphicRepresentationsGL.Red.mu β))) := by
  rw [AutomorphicTensorProduct.ParahoricSubgroups.par_eq] at h
  refine AutomorphicTensorProduct.ParahoricSubgroups.fix_mono (AutomorphicTensorProduct.ParahoricSubgroups.parahoricSubgroup_mono fun a b hab => ?_) (AutomorphicTensorProduct.ParahoricSubgroups.fixes_parahoricSubgroup_comp_perm Fin.revPerm h)
  have ha := (β.blk a).2
  have hb := (β.blk b).2
  simp only [Function.comp_apply, AutomorphicRepresentationsGL.Red.mu, revB, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, Pi.neg_apply,
    neg_neg] at hab ⊢
  all_goals omega

theorem T1 {u v : AutomorphicTensorProduct.Pl K} {e : (WeilDeligneTheory.ptV K u).K ≃+* (WeilDeligneTheory.ptV K v).K} (he : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e)
    (hc : AutomorphicTensorProduct.localComponentClass π u = mirrorClass (BaseChangeAndInduction.pull e.toRingHom (AutomorphicTensorProduct.localComponentClass π v))) (ν : Fin n → ℤ)
    (h : Fixes (π.loc v) (ParahoricSubgroup₂ v (-ν))) : Fixes (π.loc u) (ParahoricSubgroup₂ u ν) := by
  have e1 : LocalHarmonicAnalysis.LinkedSegments.cl (AutomorphicRepresentationsGL.Red.du (BaseChangeAndInduction.pR e.toRingHom (π.loc v))) = AutomorphicTensorProduct.localComponentClass π u := by
    rw [hc]
    exact ((congrArg mirrorClass (BaseChangeAndInduction.pull_cl (x := WeilDeligneTheory.ptV K v) (y := WeilDeligneTheory.ptV K u) e.toRingHom (π.loc v))).trans
      (LocalHarmonicAnalysis.ClassTwistDual.mirrorClass_cl _)).symm
  obtain ⟨σ, hσ⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 e1
  refine AutomorphicTensorProduct.ParahoricSubgroups.fix_iso hσ ?_
  have h1 := AutomorphicTensorProduct.ParahoricSubgroups.fixes_parahoricSubgroup_comp_perm σ.symm h
  have h2 := fixes_dual_parahoric_of_neg (μ := ν ∘ σ.symm) (fixes_pullback_parahoric he h1)
  have h3 := (AutomorphicTensorProduct.ParahoricSubgroups.fixes_reindex_parahoricSubgroup_iff σ (μ := ν ∘ σ.symm)).2 h2
  have e2 : (ν ∘ σ.symm) ∘ σ = ν := funext fun a => by simp
  rwa [e2] at h3

theorem fixes_blockParahoric_of_transport (hG : BaseChangeAndInduction.Glob) (hn : 0 < n) {u v : AutomorphicTensorProduct.Pl K} (H : Tr π u v) {β : SymplecticTransfer.Blocks n}
    (h : Fixes (π.loc v) (AutomorphicTensorProduct.Par v β)) : Fixes (π.loc u) (AutomorphicTensorProduct.Par u β) := by
  rcases H with rfl | ⟨e, he, hc⟩
  · exact h
  obtain ⟨gv, wv, -⟩ := hG K n π v hn
  have h2 := par_rev (rev_fix hn gv wv h)
  rw [AutomorphicTensorProduct.ParahoricSubgroups.par_eq]
  exact T1 he hc _ h2

variable {P : Ideal Zb} {g : G} (hG : BaseChangeAndInduction.Glob) (hn : 0 < n) (conjSelfDual₂ : IsUnitaryConjSelfDual π) (hg : g ∈ Gal (kp K))
include hG hn conjSelfDual₂ hg

theorem hookFixed_smul {d : ℕ} (h : HasHookParahoricFixedVector π P d) : HasHookParahoricFixedVector π (g • P) d := by
  obtain ⟨hP, β, hk, f⟩ := h
  exact ⟨WeilDeligneTheory.max_smul g hP, β, hk, fixes_blockParahoric_of_transport hG hn (transport_smul_of_conjSelfDual hG hn conjSelfDual₂ hg hP (WeilDeligneTheory.max_smul g hP)) f⟩

theorem parahoricFixed_smul₂ {s : ℕ} {b : Fin s → ℕ} (h : HasParahoricFixedVector π P b) : HasParahoricFixedVector π (g • P) b := by
  obtain ⟨hP, β, hr, hsz, f⟩ := h
  exact ⟨WeilDeligneTheory.max_smul g hP, β, hr, hsz, fixes_blockParahoric_of_transport hG hn (transport_smul_of_conjSelfDual hG hn conjSelfDual₂ hg hP (WeilDeligneTheory.max_smul g hP)) f⟩

end kb
end PolarisedDeformation
end
end
