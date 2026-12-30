import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PlacesAboveP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SupercuspidalMonodromyVanishing
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime]

theorem gal_norm (s : PadicAbsoluteGaloisGroup₂ p) (x : PadicAlgCl p) : ‖s x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv s x).symm

theorem irr_N0 {x : LocalCorrespondence.LF} {n : ℕ} {V : LocalCorrespondence.WD x n} (h : V.Irr) : V.N = 0 := by
  have inv : ∀ (w : x.W), ∀ a ∈ LinearMap.ker (Matrix.mulVecLin V.N), V.ρ w *ᵥ a ∈ LinearMap.ker (Matrix.mulVecLin V.N) := by
    intro w a ha
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha ⊢
    have e := congrArg (· *ᵥ a) (V.rel w)
    simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero] at e
    rcases smul_eq_zero.1 e.symm with hz | hz
    · simp [LocalCorrespondence.LF.nrm] at hz
      exact absurd hz (zpow_ne_zero _ (ArtinSoluble.Z.Form.FC.q_ne x))
    · exact hz
  rcases h.2 _ inv with hb | ht
  · exfalso
    obtain ⟨m, hm⟩ := V.nil
    have inj : Function.Injective (Matrix.mulVecLin V.N) := LinearMap.ker_eq_bot.1 hb
    have hu : IsUnit V.N := Matrix.mulVec_injective_iff_isUnit.1 inj
    have hz : IsUnit (0 : LocalCorrespondence.Mat n) := hm ▸ hu.pow m
    have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
    exact not_isUnit_zero hz
  · exact Matrix.ext_iff_mulVec.2 fun a => by
      have : a ∈ LinearMap.ker (Matrix.mulVecLin V.N) := ht ▸ Submodule.mem_top
      simpa using this

theorem exists_same {k : DworkFamily.St.Fld} [NumberField k] {v : RamanujanSelberg.Pl k} {P : Ideal DworkFamily.St.Zb} (hP : P.IsMaximal)
    (hv : v.asIdeal = P.under (𝓞 k)) (hp : (p : DworkFamily.St.Zb) ∈ P) {j' : DworkFamily.St.Qb →+* DworkFamily.St.Ql p} (hj : DworkFamily.St.Ind j' P) :
    ∃ i, RegularReciprocity.St.Over v i ∧ RegularReciprocity.St.InduceSamePrime i j' P := by
  obtain ⟨-, ⟨i₀, hi₀⟩, -, -, hL⟩ := RegularReciprocity.LocalGlobal₂.locSan.2 k v
  have hpv : (p : 𝓞 k) ∈ v.asIdeal := by
    rw [hv, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hp
  obtain ⟨j₀, P₀, hS₀, hv₀, -⟩ := hL p i₀ hi₀ hpv
  have : P₀.IsPrime := (PadicHodge.Ind.max hS₀.1).isPrime
  have := hP.isPrime
  obtain ⟨g, hg, hgP⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F k P₀ P (hv₀.symm.trans hv)
  refine ⟨i₀.comp (g⁻¹ : DworkFamily.St.AbsGaloisRat).toAlgHom.toRingHom, fun a => ?_, hj, fun z => ?_⟩
  · show i₀ (g⁻¹ (a : DworkFamily.St.Qb)) = _
    rw [ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.1 (inv_mem hg) _ a.2]
    exact hi₀ a
  · rw [hgP, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    exact hS₀.2 (g⁻¹ • z)

theorem wd_zero {k : DworkFamily.St.Fld} [NumberField k] (ι : PadicAlgCl p ≃+* ℂ) {f : RamanujanSelberg.Form k} {ρ : DworkFamily.St.Rep p f.n}
    (hb : ArtinGalois.Aut.Belongs ι f ρ) {v : RamanujanSelberg.Pl k} (hsc : ArtinGalois.Aut.IsSupercuspidalAt v f.φ) {P : Ideal DworkFamily.St.Zb} (hP : P.IsMaximal)
    (hv : v.asIdeal = P.under (𝓞 k)) (hp : (p : DworkFamily.St.Zb) ∈ P) {j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p} (hj : DworkFamily.St.Ind j P) :
    ∃ r, PadicHodge.IsWeilDeligneRepOf (DworkFamily.St.localGaloisSubgroup j k P) (DworkFamily.St.pullbackToLocalGalois j ρ) r 0 := by
  obtain ⟨σ, hσ, hs⟩ := hsc
  obtain ⟨a, ε, rc, hL⟩ := ArtinSoluble.Z.Form.FC.llc.2.2.1
  obtain ⟨i, hi, hS⟩ := exists_same hP hv hp hj
  have hpv : (p : 𝓞 k) ∈ v.asIdeal := by
    rw [hv, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hp
  obtain ⟨r, N, hwd, -, hfull⟩ := (hb.2.2.2 a ε rc hL v σ i hσ hi).2 hpv j P hS
  obtain ⟨u, X, -, -, -, hN, -⟩ := hfull trivial
  rw [irr_N0 ((hL.2.2.sc _ _ σ f.pos).1 hs), mul_zero] at hN
  have h0 : N.map ι = 0 := X.mul_left_eq_zero.1 hN
  obtain rfl : N = 0 := Matrix.ext fun a b => ι.injective (by simpa using congrFun₂ h0 a b)
  exact ⟨r, hwd⟩

theorem exists_normal {H : Subgroup (PadicAbsoluteGaloisGroup₂ p)} (h : IsOpen (H : Set (PadicAbsoluteGaloisGroup₂ p))) :
    ∃ E : PField p, Normal ℚ_[p] E ∧ IsOpen (E.fixingSubgroup : Set (PadicAbsoluteGaloisGroup₂ p)) ∧ E.fixingSubgroup ≤ H := by
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).1 (h.mem_nhds H.one_mem)
  refine ⟨IntermediateField.normalClosure ℚ_[p] E (PadicAlgCl p), inferInstance, IntermediateField.fixingSubgroup_isOpen _,
    le_trans (IntermediateField.fixingSubgroup_le (IntermediateField.le_normalClosure E)) hE⟩

theorem exists_tower_crystalline_of_monodromy_zero {n : ℕ} {K : PField p} {V : PadicHodge.LRep p n} {r : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)}
    (h : PadicHodge.IsWeilDeligneRepOf K.fixingSubgroup V r 0) :
    ∃ 𝒦 : PField p, IsGaloisTower₂ K 𝒦 ∧ 𝒦.fixingSubgroup ≤ K.fixingSubgroup ∧ PadicHodge.Crys 𝒦.fixingSubgroup V := by
  obtain ⟨⟨hKo, hmul, hcont⟩, -⟩ := id h
  obtain ⟨H', W, ho, hle, hfix, -⟩ := PadicHodge.Z.N_zero h
  obtain ⟨E, hn, hEo, le_preimage_slice_box⟩ := exists_normal ho
  have e : (K ⊔ E).fixingSubgroup = K.fixingSubgroup ⊓ E.fixingSubgroup := IntermediateField.fixingSubgroup_sup
  have le : (K ⊔ E).fixingSubgroup ≤ K.fixingSubgroup := e ▸ inf_le_left
  refine ⟨K ⊔ E, Relation.ReflTransGen.single ⟨le_sup_left, fun s hs x hx => ?_⟩, le, ⟨?_, fun a ha b hb => hmul a (le ha) b (le hb),
    hcont.mono le⟩, W, fun g hg => hfix g (le_preimage_slice_box (e.le hg).2)⟩
  · have hK : K.map s.toAlgHom = K := le_antisymm
      (fun y ⟨z, hz, hy⟩ => hy ▸ by simpa [IntermediateField.mem_fixingSubgroup_iff] using
        ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hs z hz).symm ▸ hz)
      (fun y hy => ⟨y, hy, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs y hy⟩)
    have hE : E.map s.toAlgHom = E := IntermediateField.normal_iff_forall_map_eq.1 hn s.toAlgHom
    have : s x ∈ (K ⊔ E).map s.toAlgHom := ⟨x, hx, rfl⟩
    rwa [IntermediateField.map_sup, hK, hE] at this
  · rw [e]; exact hKo.inter hEo

theorem ht_res {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} {V : PadicHodge.LRep p n} {M : PadicHodge.Γ p → Multiset ℤ} (hV : PadicHodge.IsRepL H V)
    (ho : IsOpen (H' : Set (PadicHodge.Γ p))) (le : H' ≤ H) (hM : ∀ γ, PadicHodge.HasHT H V γ (M γ)) (hc : ∀ γ, (M γ).card = n) (γ : PadicHodge.Γ p) :
    PadicHodge.HasHT H' V γ (M γ) :=
  (((PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws p) ho le (X := 1) (ρ := V) (ρ' := V) fun g _ => by simp).2.2.2.1 ⟨hV, fun γ => ⟨_, hc γ, hM γ⟩⟩).2 γ _).1 (hM γ)

theorem cast_pull {m n : ℕ} (h : m = n) (r : DworkFamily.St.Rep p n) (j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p)
    {Q : ∀ {a : ℕ}, PadicHodge.LRep p a → Prop} : Q (DworkFamily.St.pullbackToLocalGalois j (ArtinGalois.BMid.castRepDimension h r)) → Q (DworkFamily.St.pullbackToLocalGalois j r) := by
  subst h; exact id

end ArtinAllFieldsProofs.SupercuspidalMonodromyVanishing
