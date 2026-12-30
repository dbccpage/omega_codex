import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineSemisimplification.DirectSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.LatticesAndTraceLimits
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace UnitarySimilitudeShimura.Cr
variable {l : ℕ} [Fact l.Prime] {d n : ℕ} {k : Fld} {P : Ideal Zb}

theorem loc_of {r r' : AutomorphyLiftingStatement.Rep n (Ol l)} (hl : PadicHodge.Loc l k P r) (hr' : IsRep (Gal k) r') :
    PadicHodge.Loc l k P r' :=
  ⟨hl.1, hl.2.1, hl.2.2.1, fun a ha b hb => hr'.1 a (loc_le ha) b (loc_le hb), hr'.2.mono loc_le⟩

theorem partI {r r' : AutomorphyLiftingStatement.Rep n (Ol l)} (hr : IsRep (Gal k) r) (hr' : IsRep (Gal k) r')
    (hc : CrisBox d k P r) (hs : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r'))
    (ht : ∀ g ∈ Gal k, (r g).val.trace = (r' g).val.trace) : CrisBox d k P r' := by
  have hl := hc.1.1
  have fd := hl.1
  have hl' := loc_of hl hr'
  refine boxOf hl' fun j hj => ?_
  let C : ∀ m : ℕ, (Gal k →* WeilDeligneTheory.Mat m (Ql l)) → Prop := fun m σ =>
    PerfectRingCohomology.IsCrystallineWithWeights (localGaloisComap j k P) (LocalRestrictionRep j σ) (Set.Icc 0 (d : ℤ))
  have hsub : ∀ {n a} (ρ : Gal k →* WeilDeligneTheory.Mat n (Ql l)) (σ : Gal k →* WeilDeligneTheory.Mat a (Ql l))
      (R : Matrix (Fin a) (Fin n) (Ql l)) (I : Matrix (Fin n) (Fin a) (Ql l)),
      C n ρ → R * I = 1 → (∀ g, ρ g * I = I * σ g) → C a σ :=
    fun ρ σ R I c h1 h2 => PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_subrep (ι := I) (l := R) h1
      (fun g hg => by rw [Lr_val j ρ hg, Lr_val j σ hg]; exact h2 _) c
  have hquo : ∀ {n a} (ρ : Gal k →* WeilDeligneTheory.Mat n (Ql l)) (σ : Gal k →* WeilDeligneTheory.Mat a (Ql l))
      (q : Matrix (Fin a) (Fin n) (Ql l)) (s : Matrix (Fin n) (Fin a) (Ql l)),
      C n ρ → q * s = 1 → (∀ g, q * ρ g = σ g * q) → C a σ :=
    fun ρ σ q s c h1 h2 => PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_quotient (q := q) (s := s) h1
      (fun g hg => by rw [Lr_val j ρ hg, Lr_val j σ hg]; exact h2 _) c
  have c0 : C n (galoisMonoidHom (genHom hr.1)) := PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_subrep (ι := 1) (l := 1) (Matrix.one_mul 1)
    (fun g hg => by rw [Lr_val j _ hg, Matrix.mul_one, Matrix.one_mul]; rfl) (crystallineWeights_at_embedding hc hj)
  have ss : AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep (galoisMonoidHom (genHom hr'.1)) := fun U hU => by
    obtain ⟨V, h1, h2⟩ := hs U fun g hg v hv => hU ⟨g, hg⟩ v hv
    exact ⟨V, fun g v hv => h1 g g.2 v hv, h2⟩
  have tr : WeilDeligneTheory.trc (galoisMonoidHom (genHom hr.1)) = WeilDeligneTheory.trc (galoisMonoidHom (genHom hr'.1)) := funext fun g => by
    show (gen r g).val.trace = (gen r' g).val.trace
    rw [UnitarySimilitudeShimura.IdempotentLifting₂.tr_gen, UnitarySimilitudeShimura.IdempotentLifting₂.tr_gen, ht g g.2]
  obtain ⟨ι, _, mm, σ, R, I, hC, he, h1, h0, hsum⟩ := bnC C hsub hquo c0 ss tr
  have hρ' : IsRepL (localGaloisComap j k P) (LocalRestrictionRep j (galoisMonoidHom (genHom hr'.1))) :=
    PerfectRingCohomology.PhiModuleAlgebra.rep_congr (((PadicHodge.trans l).rep n P j k r' hj fd).1 hl'.2.2.2) fun g hg => by
      rw [Lr_val j _ hg]; rfl
  have := crystallineWeights_directSum R I hρ' (fun i g hg => by rw [Lr_val j _ hg, Lr_val j _ hg]; exact he i _) h1 h0 hsum hC
  exact PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_subrep (ι := 1) (l := 1) (Matrix.one_mul 1)
    (fun g hg => by rw [Lr_val j _ hg, Matrix.mul_one, Matrix.one_mul]; rfl) this

end UnitarySimilitudeShimura.Cr
end
end
section

open scoped Matrix Classical Kronecker
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace UnitarySimilitudeShimura.Cr
variable {l : ℕ} [Fact l.Prime] {d n : ℕ} {k : Fld} {P : Ideal Zb}

theorem smul_cancel {c c' : Ql l} {M : GL (Fin n) (Ql l)} (hn : 0 < n) (h : c • M.val = c' • M.val) :
    c = c' := by
  have := congrArg (· * M⁻¹.val) h
  simp only [Matrix.smul_mul, Units.mul_inv] at this
  simpa using congrFun (congrFun this ⟨0, hn⟩) ⟨0, hn⟩

def localUnitCharacter (j : Qb →+* Ql l) (χ : G → Ol l) (γ : Γ l) : (Ql l)ˣ :=
  if h : IsUnit ((χ (res j γ) : Ol l) : Ql l) then h.unit else 1

theorem partII {r r' : AutomorphyLiftingStatement.Rep n (Ol l)} (hr' : IsRep (Gal k) r') (hc : CrisBox d k P r)
    (χ : G → Ol l) (m : ℕ) (hm : 0 < m) (h : ∀ g ∈ Gal k, χ g ^ m = 1 ∧ (r' g).val = χ g • (r g).val)
    (hu : ∀ g ∈ Ine P ⊓ Gal k, χ g = 1) : CrisBox d k P r' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : r' = r := funext fun g => Units.ext (Subsingleton.elim _ _)
    exact hc
  have hl := hc.1.1
  have fd := hl.1
  have hl' := loc_of hl hr'
  refine boxOf hl' fun j hj => ?_
  have hρ : IsRepL (localGaloisComap j k P) (localPullbackRep j r) := ((PadicHodge.trans l).rep n P j k r hj fd).1 hl.2.2.2
  have hρ' : IsRepL (localGaloisComap j k P) (localPullbackRep j r') := ((PadicHodge.trans l).rep n P j k r' hj fd).1 hl'.2.2.2
  have un : ∀ γ ∈ localGaloisComap j k P, IsUnit ((χ (res j γ) : Ql l)) := fun γ hγ => by
    have hp : ((χ (res j γ) : Ql l)) ^ m = 1 := by
      simpa using congrArg (fun x : Ol l => (x : Ql l)) (h _ (gal_of hγ)).1
    exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, zero_pow hm.ne'] at hp; exact zero_ne_one hp
  have hv : ∀ γ ∈ localGaloisComap j k P, ((localUnitCharacter j χ γ : (Ql l)ˣ) : Ql l) = χ (res j γ) := fun γ hγ => by
    rw [localUnitCharacter, dif_pos (un γ hγ), IsUnit.unit_spec]
  have rel : ∀ γ ∈ localGaloisComap j k P,
      (localPullbackRep j r' γ).val = ((localUnitCharacter j χ γ : (Ql l)ˣ) : Ql l) • (localPullbackRep j r γ).val := fun γ hγ => by
    ext a b
    simp [localPullbackRep, gen, hv γ hγ, (h _ (gal_of hγ)).2]
  have hom : ∀ a ∈ localGaloisComap j k P, ∀ b ∈ localGaloisComap j k P, localUnitCharacter j χ (a * b) = localUnitCharacter j χ a * localUnitCharacter j χ b :=
    fun a ha b hb => Units.ext (smul_cancel (M := localPullbackRep j r (a * b)) hn (by
      calc ((localUnitCharacter j χ (a * b) : (Ql l)ˣ) : Ql l) • (localPullbackRep j r (a * b)).val = (localPullbackRep j r' (a * b)).val :=
            (rel _ (mul_mem ha hb)).symm
        _ = (localPullbackRep j r' a).val * (localPullbackRep j r' b).val := by rw [hρ'.2.1 a ha b hb, Units.val_mul]
        _ = ((localUnitCharacter j χ a : Ql l) * (localUnitCharacter j χ b : Ql l)) • ((localPullbackRep j r a).val * (localPullbackRep j r b).val) := by
            rw [rel a ha, rel b hb, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = ((localUnitCharacter j χ a * localUnitCharacter j χ b : (Ql l)ˣ) : Ql l) • (localPullbackRep j r (a * b)).val := by
            rw [hρ.2.1 a ha b hb, Units.val_mul, Units.val_mul]))
  have ev : ∀ γ ∈ localGaloisComap j k P, ((localUnitCharacter j χ γ : (Ql l)ˣ) : Ql l) =
      ((localPullbackRep j r' γ).val * (localPullbackRep j r γ⁻¹).val) ⟨0, hn⟩ ⟨0, hn⟩ := fun γ hγ => by
    rw [rel γ hγ, Matrix.smul_mul, ← Units.val_mul, ← hρ.2.1 γ hγ _ (inv_mem hγ), mul_inv_cancel, hρ.one]
    simp
  have cont : ContinuousOn (fun γ => ((localUnitCharacter j χ γ : (Ql l)ˣ) : Ql l)) (localGaloisComap j k P) :=
    ContinuousOn.congr ((continuous_id.matrix_elem _ _).comp_continuousOn
      (hρ'.2.2.mul (hρ.2.2.comp continuous_inv.continuousOn fun γ hγ => inv_mem hγ))) ev
  have hc1 : IsRepL (localGaloisComap j k P) (c1 (localUnitCharacter j χ)) := isLocalRep_diagonal_iff.2 ⟨hρ.1, fun _ => ⟨hom, cont⟩⟩
  have unr := (local_admissibility_laws l).unr 1 (localGaloisComap j k P) (c1 (localUnitCharacter j χ)) hc1 fun g hg hdeg => by
    have h1 : localUnitCharacter j χ g = 1 := Units.ext (by
      rw [hv g hg, hu _ (Subgroup.mem_inf.2 ⟨((PadicHodge.trans l).ine P j g hj).2 hdeg, gal_of hg⟩)]
      simp)
    exact Units.ext (by simp [dgL, h1])
  have cwρ := crystallineWeights_at_embedding hc hj
  let e : Fin (n * 1) ≃ Fin n := finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin n) (Fin 1))
  let τ₁ : LRep l (n * 1) := fun γ =>
    Units.map (Matrix.reindexAlgEquiv (Ql l) (Ql l) e.symm).toMonoidHom (localPullbackRep j r' γ)
  have hτv : ∀ γ, (τ₁ γ).val = (localPullbackRep j r' γ).val.submatrix e e := fun γ => by
    simp [τ₁, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply]
  have he : ∀ g ∈ localGaloisComap j k P, (τ₁ g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((localPullbackRep j r g).val ⊗ₖ (c1 (localUnitCharacter j χ) g).val) := fun g hg => by
    rw [hτv, rel g hg]
    ext a b
    obtain ⟨⟨a1, a2⟩, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨b1, b2⟩, rfl⟩ := finProdFinEquiv.surjective b
    fin_cases a2; fin_cases b2
    simp [e, dgL, mul_comm]
  have t := (local_admissibility_laws l).tens n 1 (localGaloisComap j k P) (localPullbackRep j r) (c1 (localUnitCharacter j χ)) τ₁ he
  have hLρ : IsHodgeTateLocal (localGaloisComap j k P) (localPullbackRep j r) := (local_admissibility_laws l).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws l).cris_dR _ _ _ cwρ.1)
  have hLc : IsHodgeTateLocal (localGaloisComap j k P) (c1 (localUnitCharacter j χ)) := (local_admissibility_laws l).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws l).cris_dR _ _ _ unr.1)
  have cwτ : PerfectRingCohomology.IsCrystallineWithWeights (localGaloisComap j k P) τ₁ (Set.Icc 0 (d : ℤ)) := ⟨t.1 cwρ.1 unr.1, fun γ i hi => by
    obtain ⟨M, -, hM⟩ := hLρ.2 γ
    have hT := (t.2.2 hLρ hLc).2 γ M _ hM (unr.2 γ)
    rw [← hT i] at hi
    simp only [Multiset.replicate_one, Multiset.map_singleton, add_zero] at hi
    have hb : (M.bind fun a => ({a} : Multiset ℤ)) = M := by
      simpa using Multiset.bind_singleton M (fun a => a)
    rw [hb, hM i] at hi
    exact cwρ.2 γ i hi⟩
  exact CW_reindex e (fun g _ => hτv g) cwτ

end UnitarySimilitudeShimura.Cr
end
end
