import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisabilityDefs
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.KisinCrystallineRing.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FinitelyManyComponents.GenericFibreComponents

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
namespace ArtinAllFieldsProofs.GenericFibreComponents
open IsLocalRing ArtinAllFields ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L CharactersWithLocalConditions AutomorphyLiftingStatement

variable {p : ℕ} [Fact p.Prime]

theorem map_one_entry {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ} (a b : Fin n) :
    f ((1 : Matrix (Fin n) (Fin n) A) a b) = (1 : Matrix (Fin n) (Fin n) B) a b := by
  rw [Matrix.one_apply, Matrix.one_apply]; split <;> simp

theorem eq_of_comp (j : CharactersWithLocalConditions.Qb →+* PadicHodge.Qp p) {γ γ' : PadicHodge.Γ p}
    (h : (γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j = (γ' : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j) : γ = γ' :=
  LarsenPink.res_inj j (AlgEquiv.ext fun x => j.injective (by rw [PadicHodge.res_spec, PadicHodge.res_spec]; exact RingHom.congr_fun h x))

open Classical in
def hOf {n : ℕ} (j : CharactersWithLocalConditions.Qb →+* PadicHodge.Qp p) (m : PadicHodge.Γ p → Fin n → ℤ) : LocalLiftingRing.HodgeTateWeightFamily p := fun j' =>
  if h : ∃ γ : PadicHodge.Γ p, (γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j = j' then Finset.univ.val.map (m h.choose) else 0

theorem wt_hOf {n : ℕ} (j : CharactersWithLocalConditions.Qb →+* PadicHodge.Qp p) (m : PadicHodge.Γ p → Fin n → ℤ) (γ : PadicHodge.Γ p) :
    BreuilKisin.PointClosedness.wt (hOf j m) j γ = Finset.univ.val.map (m γ) := by
  have h : ∃ γ' : PadicHodge.Γ p, (γ' : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j = (γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j := ⟨γ, rfl⟩
  rw [BreuilKisin.PointClosedness.wt, hOf, dif_pos h, eq_of_comp j h.choose_spec]

theorem exists_classes (n : ℕ) (𝒦 : PField p) (fd : FiniteDimensional ℚ_[p] 𝒦) (m : PadicHodge.Γ p → Fin (n + 1) → ℤ)
    {ι : Type} (U : ι → PadicHodge.LRep p (n + 1))
    (hU : ∀ i, IsLiftQ (fun s : 𝒦.fixingSubgroup => (U i s).val) ∧ IsCrys 𝒦 m (U i)) :
    ∃ (k : ℕ) (j : Fin k → ι), ∀ i, ∃ l, Connects 𝒦 m (U i) (U (j l)) := by
  classical
  obtain ⟨j, P, hP, hp, hind⟩ := PadicHodge.exists_place (p := p)
  obtain ⟨k, fk, hH⟩ := PadicHodge.every_local_field hind 𝒦 fd
  obtain ⟨E₁, fE, hE⟩ := LocalLiftingRing.largeEx p k P fk
  obtain ⟨⟨R, ρu, I, hC⟩, -⟩ := ArtinGalois.Loc.kisinCrystallineLiftingRings_holds p (n + 1) k P (hOf j m) E₁ ⟨fk, hP, hp⟩ fE hE
  have := R.complete
  have : CA.IsCNL R.R := {}
  have memH : ∀ {γ : PadicHodge.Γ p}, γ ∈ 𝒦.fixingSubgroup → γ ∈ PadicHodge.localGaloisComap j k P := fun h => hH.symm ▸ h
  have crys_iff : ∀ (τ : PadicHodge.LRep p (n + 1)) (σ : Rep (n + 1) (Ol p)), (∀ g ∈ PadicHodge.localGaloisComap j k P, τ g = PadicHodge.localPullbackRep j σ g) →
      (IsCrys 𝒦 m τ ↔ PadicHodge.D.S k k P (hOf j m) σ) := fun τ σ e => by
    rw [BreuilKisin.PointClosedness.S_iff hind fk fk le_rfl e, IsCrys, ← hH]
    simp only [BreuilKisin.PointClosedness.SL, wt_hOf]
    exact ⟨fun h => ⟨h.1, (PadicHodge.local_admissibility_laws p).cris_dR _ _ _ h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hpt : ∀ i, ∃ x : R.R →ₐ[LocalLiftingRing.OE E₁] Ql p, I ≤ RingHom.ker x ∧
      ∀ s : 𝒦.fixingSubgroup, (ρu (PadicHodge.res j s)).val.map x = (U i s).val := fun i => by
    have rep : PadicHodge.IsRepL (PadicHodge.localGaloisComap j k P) (U i) := hH.symm ▸ (hU i).2.1.1
    obtain ⟨σ, hσ⟩ := PadicHodge.push_ex j rep fun g hg a b => by
      have h1 := (hU i).1.res ⟨g, hH ▸ hg⟩ a b
      rw [show (U i g).val a b = ((U i g).val - 1) a b + (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Ql p)) a b by simp]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le ?_)
      rw [Matrix.one_apply]; split <;> simp
    have hrep : IsRep (loc k P) σ := PadicHodge.isRep_of hind ⟨rep.1,
      fun a ha b hb => by rw [hσ a ha, hσ b hb, hσ _ (mul_mem ha hb)]; exact rep.2.1 a ha b hb,
      rep.2.2.congr fun g hg => by rw [hσ g hg]⟩
    have lifts : σ ∈ LocalLiftingRing.Lifts (loc k P) (fun _ => 1) := ⟨hrep, fun g hg => by
      rw [← SetLike.mem_coe, PadicHodge.loc_image hind] at hg
      obtain ⟨γ, hγ, rfl⟩ := hg
      refine Units.ext (Matrix.ext fun a b => ?_)
      change residue (Ol p) ((σ (PadicHodge.res j γ)).val a b) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (kl p)) a b
      have h1 := (hU i).1.res ⟨γ, hH ▸ hγ⟩ a b
      have h2 : ((σ (PadicHodge.res j γ)).val a b : Ql p) = (U i γ).val a b := by rw [← hσ γ hγ]; rfl
      rw [← sub_eq_zero, ← map_one_entry (residue (Ol p)) a b, ← map_sub, LocalLiftingRing.res_iff]
      convert h1 using 2
      rw [Matrix.sub_apply, ← map_one_entry (Ol p).subtype a b]
      exact congrArg (· - _) h2⟩
    obtain ⟨x, hx⟩ := LocalLiftingRing.A.alg.pt_ex fE (LocalLiftingRing.goodLoc p k P Fact.out fk hP) hC.univ lifts
    exact ⟨x, (hC.quot.pts x σ hx).2 ((crys_iff (U i) σ fun g hg => (hσ g hg).symm).1 (hU i).2), fun s =>
      (congrArg Units.val (hx (PadicHodge.res j s) (memH s.2))).trans (congrArg Units.val (hσ _ (memH s.2)))⟩
  choose x hxI hxU using hpt
  obtain ⟨c, e, he⟩ := exists_components fE R I x hxI (fun i => (LocalLiftingRing.A.alg.ptInt p E₁ R (x i) fE).1)
    fun i r hr => by
      obtain ⟨c, hc, hN⟩ := (LocalLiftingRing.A.alg.ptInt p E₁ R (x i) fE).2.1
      exact ((hN 1 r (by rwa [pow_one])).trans_eq (pow_one c)).trans_lt hc
  refine ⟨c, e, fun i => ?_⟩
  obtain ⟨l, hl⟩ := he i
  refine ⟨l, fun E₀ hE₀ => ?_⟩
  obtain ⟨E, le, B, φ, hφ, hφI, hφo, hb⟩ := hl E₀ hE₀
  have hu := hC.univ.1
  have lift : IsLift fun s : 𝒦.fixingSubgroup => (ρu (PadicHodge.res j s)).val := by
    refine ⟨fun a b => ?_, DomainFamilyAlgebra.isCont_mat.2 fun a b => ArtinSoluble.isCont_self_iff.2 fun N t => ?_, fun s a b => ?_⟩
    · change (ρu (PadicHodge.res j (a.1 * b.1))).val = _
      rw [map_mul, hu.hom _ (memH a.2) _ (memH b.2), Units.val_mul]
    · obtain ⟨V, hV, hVN⟩ := hu.cont N
      have cont : Continuous fun t' : 𝒦.fixingSubgroup => PadicHodge.res j (t⁻¹ * t').1 :=
        (LarsenPink.res_cont j).comp (continuous_subtype_val.comp (continuous_const.mul continuous_id))
      filter_upwards [cont.continuousAt.preimage_mem_nhds (x := t) (by simpa using hV)] with t' ht'
      have mt := memH (t⁻¹ * t').2
      have e1 : ρu (PadicHodge.res j t'.1) = ρu (PadicHodge.res j t.1) * ρu (PadicHodge.res j (t⁻¹ * t').1) := by
        rw [← hu.hom _ (memH t.2) _ mt, ← map_mul, ← Subgroup.coe_mul, mul_inv_cancel_left]
      have e2 : ((ρu (PadicHodge.res j t'.1)).val - (ρu (PadicHodge.res j t.1)).val) =
          (ρu (PadicHodge.res j t.1)).val * ((ρu (PadicHodge.res j (t⁻¹ * t').1)).val - 1) := by
        rw [e1, Units.val_mul, mul_sub, mul_one]
      rw [show (ρu (PadicHodge.res j t'.1)).val a b - (ρu (PadicHodge.res j t.1)).val a b =
          ((ρu (PadicHodge.res j t.1)).val * ((ρu (PadicHodge.res j (t⁻¹ * t').1)).val - 1)) a b from congrFun (congrFun e2 a) b,
        Matrix.mul_apply]
      exact Ideal.sum_mem _ fun z _ => Ideal.mul_mem_left _ _ (hVN _ ht' mt z b)
    · obtain ⟨o, ho, ho'⟩ := hu.red _ (memH s.2) a b
      refine fun h => (IsLocalRing.mem_maximalIdeal _).1 ?_ h
      rw [Matrix.sub_apply, show (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R) a b =
        algebraMap (LocalLiftingRing.OE E₁) R.R ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (LocalLiftingRing.OE E₁)) a b) from (map_one_entry _ a b).symm,
        ← sub_add_sub_cancel _ (algebraMap (LocalLiftingRing.OE E₁) R.R o) _, ← map_sub]
      refine Ideal.add_mem _ ho (R.lam _ ?_)
      have hz : LocalLiftingRing.rs E₁ (o - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (LocalLiftingRing.OE E₁)) a b) = 0 := by
        rw [map_sub, ho', map_one_entry (LocalLiftingRing.rs E₁) a b]; exact sub_self _
      exact LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃.1 hz
  refine ⟨E, le, B, fun s => ((ρu (PadicHodge.res j s)).val).map φ, lift.map φ hφ, fun b => ?_, ?_⟩
  · let xb : R.R →ₐ[LocalLiftingRing.OE E₁] Ql p := ⟨b.f.comp φ, hφo b⟩
    obtain ⟨σ, hσ⟩ := ((LocalLiftingRing.A.alg.ptInt p E₁ R xb fE).2.2 (n + 1) _ _ ρu hu).1
    refine ⟨PadicHodge.localPullbackRep j σ, (crys_iff _ σ fun _ _ => rfl).2 ((hC.quot.pts xb σ hσ).1 fun r hr =>
      show b.f (φ r) = 0 by rw [hφI r hr, map_zero]), fun s => ?_⟩
    rw [Matrix.map_map]
    exact congrArg Units.val (hσ (PadicHodge.res j s) (memH s.2))
  · rintro V (rfl | rfl)
    · obtain ⟨b, hb⟩ := hb i (Or.inl rfl)
      exact ⟨b, fun s => by rw [Matrix.map_map, show b.f ∘ φ = x i from funext hb]; exact hxU i s⟩
    · obtain ⟨b, hb⟩ := hb (e l) (Or.inr rfl)
      exact ⟨b, fun s => by rw [Matrix.map_map, show b.f ∘ φ = x (e l) from funext hb]; exact hxU (e l) s⟩

end ArtinAllFieldsProofs.GenericFibreComponents
