import Gln.Functoriality.Statements.LocalFields.WeilDeligneConductor.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
section
open Matrix
noncomputable section
namespace WeilDeligneDictionary.TraceSumInvariants

def rep {F : Type} [Group F] {n : ℕ} (π : F →* Matrix (Fin n) (Fin n) ℂ) : Representation ℂ F (Fin n → ℂ) where
  toFun g := (π g).mulVecLin
  map_one' := by simp; rfl
  map_mul' a b := by simp [Matrix.mulVecLin_mul]; rfl

theorem sum_trace {F : Type} [Group F] [Fintype F] {n : ℕ} (π : F →* Matrix (Fin n) (Fin n) ℂ) :
    ∑ g, (π g).trace = (Fintype.card F : ℂ) *
      (Module.finrank ℂ (⨅ g, LinearMap.ker (π g - 1).mulVecLin : Submodule ℂ (Fin n → ℂ)) : ℂ) := by
  have hinv : (rep π).invariants = (⨅ g, LinearMap.ker (π g - 1).mulVecLin : Submodule ℂ (Fin n → ℂ)) := by
    ext v
    simp [Representation.mem_invariants, rep, sub_eq_zero, Submodule.mem_iInf]
  have hp := Representation.isProj_averageMap (rep π)
  have ht := hp.trace
  rw [hinv] at ht
  rw [← ht]
  have hc : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : (rep π).averageMap = (⅟(Fintype.card F : ℂ)) • ∑ g, (π g).mulVecLin := by
    simp only [Representation.averageMap, GroupAlgebra.average, map_smul, map_sum, MonoidAlgebra.of_apply,
      Representation.asAlgebraHom_single_one]
    rfl
  have tr1 : ∀ g, LinearMap.trace ℂ (Fin n → ℂ) (π g).mulVecLin = (π g).trace := fun g => by
    rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]
  rw [e, map_smul, map_sum]
  simp only [tr1, smul_eq_mul, invOf_eq_inv]
  field_simp

theorem sum_sub {Q : Type} [Group Q] [Finite Q] {n : ℕ} (π : Q →* Matrix (Fin n) (Fin n) ℂ) (F : Subgroup Q) :
    ∑ᶠ q ∈ (F : Set Q), ((n : ℂ) - (π q).trace) = (Nat.card F : ℂ) * ((n : ℂ) -
      (Module.finrank ℂ (⨅ g : F, LinearMap.ker (π g.1 - 1).mulVecLin : Submodule ℂ (Fin n → ℂ)) : ℂ)) := by
  cases nonempty_fintype F
  rw [← finsum_set_coe_eq_finsum_mem (s := (F : Set Q)) (f := fun q => (n : ℂ) - (π q).trace)]
  have e : ∑ᶠ j : (F : Set Q), ((n : ℂ) - (π j.1).trace) = ∑ j : F, ((n : ℂ) - (π j.1).trace) :=
    finsum_eq_sum_of_fintype _
  rw [e, Finset.sum_sub_distrib]
  have := sum_trace (π.comp F.subtype)
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply] at this
  rw [this]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  rw [mul_sub]
  first | done | rfl

end WeilDeligneDictionary.TraceSumInvariants

open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions
noncomputable section
namespace WeilDeligneDictionary.InertiaKernelNormal
variable {x : LF} {n : ℕ}

theorem mem_map_out {A : Type} [Group A] {T S : Subgroup A} [T.Normal] (hTS : T ≤ S) (q : A ⧸ T) :
    q ∈ S.map (QuotientGroup.mk' T) ↔ q.out ∈ S := by
  constructor
  · rintro ⟨h, hh, e⟩
    have e2 : (QuotientGroup.mk h : A ⧸ T) = QuotientGroup.mk q.out := by
      rw [QuotientGroup.out_eq']; exact e
    have h2 := QuotientGroup.eq.1 e2
    have h3 := S.mul_mem hh (hTS h2)
    simpa using h3
  · intro h
    exact ⟨q.out, h, QuotientGroup.out_eq' q⟩

def pre (M : LocalFieldModel x) (g : WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P) : x.W := M.θ.symm ⟨g.1, (WeilDeligneTheory.weil.le M.pt).1 g.2⟩

theorem th_pre (M : LocalFieldModel x) (g : WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P) : (M.θ (pre M g) : CharactersWithLocalConditions.G) = g.1 := by
  simp [pre]

theorem deg_iff (M : LocalFieldModel x) (w : x.W) : (M.θ w : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P ↔ deg w = 0 := by
  rw [← M.deg w]
  exact (WeilDeligneTheory.weil.ker M.pt _ (M.θ w).2).1.symm

theorem deg_pre (M : LocalFieldModel x) (g : WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P) : deg (pre M g) = 0 := by
  rw [← deg_iff M, th_pre]
  exact g.2

theorem pre_mul (M : LocalFieldModel x) (a b : WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P) : pre M (a * b) = pre M a * pre M b := by
  simp only [pre]
  rw [← map_mul]
  rfl

theorem pre_one (M : LocalFieldModel x) : pre M 1 = 1 := by
  simp only [pre]
  rw [← map_one M.θ.symm]
  rfl

theorem pre_inv (M : LocalFieldModel x) (a : WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P) : pre M a⁻¹ = (pre M a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← pre_mul, inv_mul_cancel, pre_one]

theorem pre_th (M : LocalFieldModel x) (w : x.W) (h : (M.θ w : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P) : pre M ⟨_, h⟩ = w := by
  simp [pre]

def inertiaRepresentation (M : LocalFieldModel x) (V : WD x n) : WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P →* Mat n where
  toFun g := V.ρ (pre M g)
  map_one' := by rw [pre_one, map_one]
  map_mul' a b := by rw [pre_mul, map_mul]

variable {M : LocalFieldModel x} {N : Fld} {L : IntermediateField x.K x.Kb}

theorem fix_of (hg : Glue M N L) {g : WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P} (h : g.1 ∈ Gal N) : ∀ u ∈ L, (pre M g).1.1 u = u :=
  (hg.fix _).2 (by rwa [th_pre])

theorem rho_one (hg : Glue M N L) {V : WD x n} (ht : Through V L) {g : WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P} (h : g.1 ∈ Gal N) :
    inertiaRepresentation M V g = 1 :=
  ht.2.2 _ (deg_pre M g) (fix_of hg h)

theorem normal_of (hg : Glue M N L) : ((Gal N).subgroupOf (WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P)).Normal := by
  refine ⟨fun a ha g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at ha ⊢
  exact hg.lev.2.2 _ g.2.2 _ ha

end WeilDeligneDictionary.InertiaKernelNormal

open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions
noncomputable section
namespace WeilDeligneDictionary.RestrictionToFiniteGalois
open WeilDeligneDictionary.InertiaKernelNormal
variable {x : LF} {n : ℕ} {M : LocalFieldModel x} {N : Fld} {L : IntermediateField x.K x.Kb}

def RamificationRestrictionProperties (M : LocalFieldModel x) (N : Fld) (L : IntermediateField x.K x.Kb) : Prop := (∀ w, ∃ σ : L ≃ₐ[x.K] L, Rst σ w) ∧
  (∀ σ ∈ ramGroup L 0, ∃ w, deg w = 0 ∧ Rst σ w) ∧ (∀ i, ramGroup L i ⊆ ramGroup L 0) ∧
  ∀ i w (σ : L ≃ₐ[x.K] L), deg w = 0 → Rst σ w → (σ ∈ ramGroup L i ↔ EpsilonArtinConductor.InRam N M.pt.P i (M.θ w))

theorem restriction_unique {σ τ : L ≃ₐ[x.K] L} {w : x.W} (a : Rst σ w) (b : Rst τ w) : σ = τ := by
  refine AlgEquiv.ext fun z => Subtype.ext ?_
  rw [a z, b z]

def rr (hk : RamificationRestrictionProperties M N L) (w : x.W) : L ≃ₐ[x.K] L := (hk.1 w).choose

theorem chosen_restriction_spec (hk : RamificationRestrictionProperties M N L) (w : x.W) : Rst (rr hk w) w := (hk.1 w).choose_spec

def em (hk : RamificationRestrictionProperties M N L) (q : EpsilonArtinConductor.InertiaQuotient M.pt N) : L ≃ₐ[x.K] L := rr hk (pre M q.out)

theorem fix_inv_mul {w w' : x.W} {u : x.Kb} (h : w'.1.1 u = w.1.1 u) : (w⁻¹ * w').1.1 u = u := by
  show (w.1.1)⁻¹ (w'.1.1 u) = u
  rw [h]
  exact (w.1.1).symm_apply_apply u

theorem em_inj (hg : Glue M N L) (hk : RamificationRestrictionProperties M N L) : Function.Injective (em hk) := by
  intro a b e
  have ha : Rst (em hk a) (pre M a.out) := chosen_restriction_spec hk _
  have hb : Rst (em hk b) (pre M b.out) := chosen_restriction_spec hk _
  rw [e] at ha
  rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have key := (hg.fix (pre M (a.out⁻¹ * b.out))).1 (fun u hu => by
    rw [pre_mul, pre_inv]
    exact fix_inv_mul ((hb ⟨u, hu⟩).symm.trans (ha ⟨u, hu⟩)))
  rwa [th_pre] at key

def RamificationGroupInQuotient (M : LocalFieldModel x) (N : Fld) (i : ℕ) : Set (EpsilonArtinConductor.InertiaQuotient M.pt N) := {g | EpsilonArtinConductor.InRam N M.pt.P i g.out}

theorem mk_ram (hg : Glue M N L) (hf : EpsilonArtinConductor.RamificationGroupProperties₂) (i : ℕ) (g : WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P) (hi : EpsilonArtinConductor.InRam N M.pt.P i g.1) :
    (QuotientGroup.mk g : EpsilonArtinConductor.InertiaQuotient M.pt N) ∈ RamificationGroupInQuotient M N i := by
  obtain ⟨H, hH, hle, -⟩ := hf.grp M.pt N i hg.lev
  have hq : g⁻¹ * (QuotientGroup.mk g : EpsilonArtinConductor.InertiaQuotient M.pt N).out ∈ (Gal N).subgroupOf (WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P) :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
  have h1 : g.1 ∈ H := (hH _).2 ⟨g.2, hi⟩
  have h2 := hle ⟨(g⁻¹ * (QuotientGroup.mk g : EpsilonArtinConductor.InertiaQuotient M.pt N).out).2, Subgroup.mem_subgroupOf.1 hq⟩
  have h3 : (QuotientGroup.mk g : EpsilonArtinConductor.InertiaQuotient M.pt N).out.1 ∈ H := by simpa using H.mul_mem h1 h2
  exact ((hH _).1 h3).2

theorem em_image (hg : Glue M N L) (hk : RamificationRestrictionProperties M N L) (hf : EpsilonArtinConductor.RamificationGroupProperties₂) (i : ℕ) : em hk '' RamificationGroupInQuotient M N i = ramGroup L i := by
  ext σ
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (hk.2.2.2 i (pre M q.out) _ (deg_pre M _) (chosen_restriction_spec hk _)).2 (by rw [th_pre]; exact hq)
  · intro hσ
    obtain ⟨w, hw, hr⟩ := hk.2.1 σ (hk.2.2.1 i hσ)
    have hi := (hk.2.2.2 i w σ hw hr).1 hσ
    have hII := (deg_iff M w).2 hw
    refine ⟨QuotientGroup.mk ⟨_, hII⟩, mk_ram hg hf i ⟨_, hII⟩ hi, ?_⟩
    have hq : (⟨_, hII⟩ : WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P)⁻¹ * (QuotientGroup.mk ⟨_, hII⟩ : EpsilonArtinConductor.InertiaQuotient M.pt N).out ∈
        (Gal N).subgroupOf (WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P) := QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
    refine restriction_unique (chosen_restriction_spec hk _) fun z => ?_
    rw [hr z]
    have hc := fix_of hg (Subgroup.mem_subgroupOf.1 hq) z z.2
    rw [pre_mul, pre_inv, pre_th] at hc
    have h2 := congrArg w.1.1 hc
    exact h2.symm.trans (by
      show w.1.1 ((w.1.1)⁻¹ _) = _
      exact (w.1.1).apply_symm_apply _)

theorem card_ram (hg : Glue M N L) (hk : RamificationRestrictionProperties M N L) (hf : EpsilonArtinConductor.RamificationGroupProperties₂) (i : ℕ) :
    Nat.card (ramGroup L i) = Nat.card (RamificationGroupInQuotient M N i) := by
  rw [← em_image hg hk hf i]
  exact Nat.card_image_of_injective (em_inj hg hk) _

theorem ramificationSet_zero_eq_univ (hg : Glue M N L) (hf : EpsilonArtinConductor.RamificationGroupProperties₂) : RamificationGroupInQuotient M N 0 = Set.univ :=
  Set.eq_univ_of_forall fun q => hf.zero M.pt N hg.lev _ q.out.2

theorem finite_q (hg : Glue M N L) (hk : RamificationRestrictionProperties M N L) : Finite (EpsilonArtinConductor.InertiaQuotient M.pt N) := by
  have := hg.fd
  exact Finite.of_injective (em hk) (em_inj hg hk)

end WeilDeligneDictionary.RestrictionToFiniteGalois
end
end
end
end
section
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions
noncomputable section
namespace WeilDeligneDictionary.ConductorTermComparison
open WeilDeligneDictionary.InertiaKernelNormal WeilDeligneDictionary.RestrictionToFiniteGalois
variable {x : LF} {n : ℕ} {M : LocalFieldModel x} {N : Fld} {L : IntermediateField x.K x.Kb}

def tm (V : WD x n) (L : IntermediateField x.K x.Kb) (i : ℕ) : ℚ :=
  (Nat.card (ramGroup L i) : ℚ) / Nat.card (ramGroup L 0) * (n - Module.finrank ℂ (ramFix V L i))

theorem ch_eq_trace_rho0 (M : LocalFieldModel x) (V : WD x n) (a : WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P) : M.ch V.tr a.1 = (inertiaRepresentation M V a).trace := by
  simp only [LocalFieldModel.ch, WeilDeligneTheory.subgroupExtendByZero₃]
  rw [dif_pos ((WeilDeligneTheory.weil.le M.pt).1 a.2)]
  rfl

theorem model_character_trace_one (M : LocalFieldModel x) (V : WD x n) : M.ch V.tr 1 = n := by
  have := ch_eq_trace_rho0 M V 1
  rw [map_one, Matrix.trace_one, Fintype.card_fin] at this
  exact this

theorem fac (hg : Glue M N L) {V : WD x n} (ht : Through V L) : EpsilonArtinConductor.Fac M.pt N (M.ch V.tr) := by
  intro g hgI h hh
  have e := ch_eq_trace_rho0 M V (⟨g, hgI⟩ * ⟨h, hh.1⟩)
  rw [map_mul, rho_one hg ht (g := ⟨h, hh.1⟩) hh.2, mul_one, ← ch_eq_trace_rho0 M V ⟨g, hgI⟩] at e
  exact e

def piQ [((Gal N).subgroupOf (WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P)).Normal] (hg : Glue M N L) {V : WD x n} (ht : Through V L) :
    EpsilonArtinConductor.InertiaQuotient M.pt N →* Mat n :=
  QuotientGroup.lift _ (inertiaRepresentation M V) fun _ h => rho_one hg ht (Subgroup.mem_subgroupOf.1 h)

section
variable [((Gal N).subgroupOf (WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P)).Normal] (hg : Glue M N L) {V : WD x n} (ht : Through V L)

theorem inertiaQuotientRep_mk (g : WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P) : piQ hg ht (QuotientGroup.mk g) = V.ρ (pre M g) := rfl

theorem inertiaQuotientRep_eq_out (q : EpsilonArtinConductor.InertiaQuotient M.pt N) : piQ hg ht q = V.ρ (pre M q.out) := by
  rw [← inertiaQuotientRep_mk hg ht, QuotientGroup.out_eq']

theorem ch_out_eq_trace_piQ (q : EpsilonArtinConductor.InertiaQuotient M.pt N) : M.ch V.tr q.out = (piQ hg ht q).trace := by
  rw [ch_eq_trace_rho0, inertiaQuotientRep_eq_out hg ht]
  rfl

theorem fix_eq (hk : RamificationRestrictionProperties M N L) (hf : EpsilonArtinConductor.RamificationGroupProperties₂) (i : ℕ) (F : Subgroup (EpsilonArtinConductor.InertiaQuotient M.pt N))
    (hF : ∀ q, q ∈ F ↔ q ∈ RamificationGroupInQuotient M N i) :
    ramFix V L i = ⨅ g : F, LinearMap.ker (piQ hg ht g.1 - 1).mulVecLin := by
  apply le_antisymm
  · refine le_iInf fun g => ?_
    rw [inertiaQuotientRep_eq_out hg ht]
    refine (iInf_le _ (pre M g.1.out)).trans (iInf_le _ ⟨deg_pre M _, rr hk _, ?_, chosen_restriction_spec hk _⟩)
    exact (hk.2.2.2 i _ _ (deg_pre M _) (chosen_restriction_spec hk _)).2 (by rw [th_pre]; exact (hF _).1 g.2)
  · refine le_iInf fun w => le_iInf fun hw => ?_
    obtain ⟨h0, σ, hσ, hr⟩ := hw
    have hi := (hk.2.2.2 i w σ h0 hr).1 hσ
    have hII := (deg_iff M w).2 h0
    have hq := (hF _).2 (mk_ram hg hf i ⟨_, hII⟩ hi)
    have := iInf_le (fun g : F => LinearMap.ker (piQ hg ht g.1 - 1).mulVecLin) ⟨_, hq⟩
    simp only [inertiaQuotientRep_mk hg ht, pre_th] at this
    exact this

end

theorem term_eq (hg : Glue M N L) (hk : RamificationRestrictionProperties M N L) (hf : EpsilonArtinConductor.RamificationGroupProperties₂) {V : WD x n} (ht : Through V L) (i : ℕ) :
    (∑ᶠ g ∈ {g : EpsilonArtinConductor.InertiaQuotient M.pt N | EpsilonArtinConductor.InRam N M.pt.P i g.out}, (M.ch V.tr 1 - M.ch V.tr g.out)) /
      Nat.card (EpsilonArtinConductor.InertiaQuotient M.pt N) = ((tm V L i : ℚ) : ℂ) := by
  have := normal_of hg
  have := finite_q hg hk
  obtain ⟨H, hH, hle, -⟩ := hf.grp M.pt N i hg.lev
  have hTS : (Gal N).subgroupOf (WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P) ≤ H.subgroupOf (WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P) := fun a ha =>
    Subgroup.mem_subgroupOf.2 (hle ⟨a.2, Subgroup.mem_subgroupOf.1 ha⟩)
  obtain ⟨F, hF⟩ : ∃ F : Subgroup (EpsilonArtinConductor.InertiaQuotient M.pt N), ∀ q, q ∈ F ↔ q ∈ RamificationGroupInQuotient M N i :=
    ⟨(H.subgroupOf (WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P)).map (QuotientGroup.mk' ((Gal N).subgroupOf (WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P))), fun q => by
      rw [mem_map_out hTS, Subgroup.mem_subgroupOf, hH]
      exact ⟨fun h => h.2, fun h => ⟨q.out.2, h⟩⟩⟩
  have hS : {g : EpsilonArtinConductor.InertiaQuotient M.pt N | EpsilonArtinConductor.InRam N M.pt.P i g.out} = (F : Set _) := by
    ext q
    exact (hF q).symm
  have c0 : Nat.card (ramGroup L 0) = Nat.card (EpsilonArtinConductor.InertiaQuotient M.pt N) := by
    rw [card_ram hg hk hf 0, ramificationSet_zero_eq_univ hg hf]
    exact Nat.card_congr (Equiv.Set.univ _)
  have ci : Nat.card (ramGroup L i) = Nat.card F := by
    rw [card_ram hg hk hf i]
    exact Nat.card_congr (CompatibilityTheory.Equiv.setCongr (by rw [← hS]; rfl))
  rw [hS]
  simp only [model_character_trace_one, ch_out_eq_trace_piQ hg ht]
  rw [WeilDeligneDictionary.TraceSumInvariants.sum_sub, ← fix_eq hg ht hk hf i F hF, tm, ci, c0]
  push_cast
  ring

end WeilDeligneDictionary.ConductorTermComparison

open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions
noncomputable section
namespace WeilDeligneDictionary.ArtinConductorSum
open WeilDeligneDictionary.InertiaKernelNormal WeilDeligneDictionary.RestrictionToFiniteGalois WeilDeligneDictionary.ConductorTermComparison
variable {x : LF} {n : ℕ} {M : LocalFieldModel x} {N : Fld} {L : IntermediateField x.K x.Kb}

theorem inv_le (V : WD x n) (L : IntermediateField x.K x.Kb) (i : ℕ) : V.inv ≤ ramFix V L i :=
  le_iInf fun w => le_iInf fun h => (iInf_le _ w).trans (iInf_le _ h.1)

theorem fix_zero (hg : Glue M N L) (hk : RamificationRestrictionProperties M N L) (hf : EpsilonArtinConductor.RamificationGroupProperties₂) (V : WD x n) : ramFix V L 0 ≤ V.inv := by
  refine le_iInf fun w => le_iInf fun hw => ?_
  refine (iInf_le _ w).trans (iInf_le _ ⟨hw, rr hk w, ?_, chosen_restriction_spec hk w⟩)
  exact (hk.2.2.2 0 w _ hw (chosen_restriction_spec hk w)).2 (hf.zero M.pt N hg.lev _ ((deg_iff M w).2 hw))

theorem fix_top (hg : Glue M N L) (hk : RamificationRestrictionProperties M N L) (hf : EpsilonArtinConductor.RamificationGroupProperties₂) {V : WD x n} (ht : Through V L) :
    ∃ b, ∀ i, b ≤ i → ramFix V L i = ⊤ := by
  obtain ⟨b, hb⟩ := hf.fin M.pt N hg.lev
  refine ⟨b, fun i hi => top_unique (le_iInf fun w => le_iInf fun hw => ?_)⟩
  obtain ⟨h0, σ, hσ, hr⟩ := hw
  have h1 := (hk.2.2.2 i w σ h0 hr).1 hσ
  have h2 := hb _ ((deg_iff M w).2 h0) (hf.mono N M.pt.P b i _ hi h1)
  have h3 := ht.2.2 w h0 ((hg.fix w).2 h2)
  simp [h3]

theorem conductorTerm_eq_zero_of_ramFix_top {V : WD x n} {i : ℕ} (h : ramFix V L i = ⊤) : tm V L i = 0 := by
  rw [tm, h, finrank_top, Module.finrank_fin_fun]
  simp

theorem zero_le_tm (V : WD x n) (L : IntermediateField x.K x.Kb) (i : ℕ) : 0 ≤ tm V L i := by
  refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
  have := (ramFix V L i).finrank_le
  rw [Module.finrank_fin_fun] at this
  exact_mod_cast this

theorem sum_zero (hg : Glue M N L) (hk : RamificationRestrictionProperties M N L) (hf : EpsilonArtinConductor.RamificationGroupProperties₂) {V : WD x n}
    {b : ℕ} (hb : ∀ i, b ≤ i → ramFix V L i = ⊤) : ramSum V L = 0 ↔ V.inv = ⊤ := by
  have hsup : Function.support (tm V L) ⊆ ↑(Finset.range (b + 1)) := fun i hi => by
    by_contra h
    have : b ≤ i := by simp at h; omega
    exact hi (conductorTerm_eq_zero_of_ramFix_top (hb i this))
  constructor
  · intro h0
    have e : ramSum V L = ∑ i ∈ Finset.range (b + 1), tm V L i := finsum_eq_sum_of_support_subset _ hsup
    rw [e, Finset.sum_eq_zero_iff_of_nonneg fun i _ => zero_le_tm V L i] at h0
    have t0 := h0 0 (by simp)
    have := finite_q hg hk
    have c0 : (Nat.card (ramGroup L 0) : ℚ) ≠ 0 := by
      rw [card_ram hg hk hf 0, ramificationSet_zero_eq_univ hg hf, Nat.cast_ne_zero]
      exact Nat.card_pos.ne'
    rw [tm, div_self c0, one_mul, sub_eq_zero] at t0
    have t1 : Module.finrank ℂ (ramFix V L 0) = Module.finrank ℂ (Fin n → ℂ) := by
      rw [Module.finrank_fin_fun]
      exact_mod_cast t0.symm
    exact top_unique ((Submodule.eq_top_of_finrank_eq t1).ge.trans (fix_zero hg hk hf V))
  · intro h
    exact finsum_eq_zero_of_forall_eq_zero fun i => conductorTerm_eq_zero_of_ramFix_top (top_unique (h.ge.trans (inv_le V L i)))

end WeilDeligneDictionary.ArtinConductorSum

namespace WeilDeligneDictionary
open WeilDeligneDictionary.InertiaKernelNormal WeilDeligneDictionary.RestrictionToFiniteGalois WeilDeligneDictionary.ConductorTermComparison WeilDeligneDictionary.ArtinConductorSum

theorem kSum : RamificationGroupCompatibility → EpsilonArtinConductor.RamificationGroupProperties₂ → ArtinConductorSumComparison := by
  intro hr hf x M N L n V hg ht
  have hk : RamificationRestrictionProperties M N L := hr x M N L hg
  obtain ⟨b, hb⟩ := fix_top hg hk hf ht
  have hfin : (Function.support (tm V L)).Finite := (Finset.range b).finite_toSet.subset fun i hi => by
    by_contra h
    have : b ≤ i := by simpa using h
    exact hi (conductorTerm_eq_zero_of_ramFix_top (hb i this))
  refine ⟨fac hg ht, ?_, finsum_nonneg (zero_le_tm V L), sum_zero hg hk hf hb⟩
  rw [hf.sum M.pt N _ hg.lev (fac hg ht)]
  simp only [term_eq hg hk hf ht]
  exact ((Rat.castHom ℂ).toAddMonoidHom.map_finsum hfin).symm

end WeilDeligneDictionary
end
end
end
