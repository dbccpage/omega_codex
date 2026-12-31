import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Rigidity.CrystallineConjugation
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.PairCrystalline
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.FieldConditions

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
open scoped Matrix
open IsLocalRing LocalLiftingRing CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BNodes33
noncomputable section
namespace ArtinGaloisProofs.SquareZeroLineRigidity

theorem th_one_one {n : ℕ} {R : Type} [CommRing R] (u : ℤˣ) : th u (1 : GL (Fin n) R) = 1 := by
  unfold th; split_ifs
  · rfl
  · ext i j; simp [inverseTranspose₆]

theorem main (hPairStatement : ArtinGaloisProofs.PairRingCrystallinity.PairCrys) : ArtinGaloisProofs.RigidityModEta.ConjugateOnConstants := by
  intro C _hPrem hSel p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hEmb
  obtain ⟨E₀, hfd0, hE⟩ := hSel p d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hEmb
  refine ⟨E₀, hfd0, ?_⟩
  intro d10 S x₀ x₁ r₀ r₁ hE0 hAt d11 Q hQ auxDataAdmissible hFull A _ _ _ hJet d hd ρ ρ' hρ hρ' η hη0 hηm hηk X hX z hz hcont hunr
  have hF : S.F = d9.F := hAt.F
  haveI : FiniteDimensional S.E A := hJet.fin
  obtain ⟨dq, -, hdq⟩ := S.mod.ok.im
  let L : Line S.E A := lineEta η hη0 hηm hηk
  let Le : Line S.E (DualNumber S.E) := lineEps S.E
  choose res hres using hJet.res
  let xb : Matrix (Fin p) (Fin p) S.E := X.val.map res
  let xbi : Matrix (Fin p) (Fin p) S.E := (X⁻¹).val.map res
  have hMX : CongruentOnLine L X.val xb := Md_lineEta_of_sub_mem_maximalIdeal η hη0 hηm hηk (fun i j => hres _)
  have hMXi : CongruentOnLine L (X⁻¹).val xbi := Md_lineEta_of_sub_mem_maximalIdeal η hη0 hηm hηk (fun i j => hres _)
  let rE : Rep p S.E := fun g => Matrix.GeneralLinearGroup.map (toE S.E) (r₀ g)
  let w : G → Matrix (Fin p) (Fin p) S.E := fun g => xbi * z g * xb
  let U : G → Matrix (Fin p) (Fin p) S.E := fun g => w g * (rE g).val
  let Rε : Rep p (DualNumber S.E) := fun g => Matrix.GeneralLinearGroup.map (algebraMap S.E (DualNumber S.E)) (rE g)
  have hMRe : ∀ g, CongruentOnLine Le (Rε g).val (rE g).val := fun g => Md_map_algebraMap Le _
  have hMRei : ∀ g, CongruentOnLine Le (Rε g)⁻¹.val (rE g)⁻¹.val := fun g => by
    have : (Rε g)⁻¹ = Matrix.GeneralLinearGroup.map (algebraMap S.E (DualNumber S.E)) (rE g)⁻¹ := (map_inv _ _).symm
    rw [this]; exact Md_map_algebraMap Le _
  have hrr : ∀ g, (rE g).val * (rE g)⁻¹.val = 1 := fun g => by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hrr' : ∀ g, (rE g)⁻¹.val * (rE g).val = 1 := fun g => by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hMr : ∀ g ∈ Gal d9.F, CongruentOnLine L (ρ fun _ => g).val (rE g).val := fun g hg =>
    Md_lineEta_of_sub_mem_maximalIdeal η hη0 hηm hηk (tameTypeDeformation_const_sub_mem_maximalIdeal hρ hg)
  have hMri : ∀ g ∈ Gal d9.F, CongruentOnLine L (ρ fun _ => g)⁻¹.val (rE g)⁻¹.val := fun g hg =>
    Md_of_mul_eq_one L (hMr g hg) (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) (hrr' g)
  let ρ1 : Rep p A := fun g => X⁻¹ * ρ' (fun _ => g) * th (chi S.δ g) X
  have hρ1 : ∀ g ∈ Gal d9.F, (ρ1 g).val = (ρ fun _ => g).val + K L (U g) := by
    intro g hg
    have e := hz g hg
    rw [seqChi_const] at e
    have hk : ((z g).map fun x => η * algebraMap S.E A x) = K L (z g) := rfl
    rw [hk] at e
    have hT : (th (chi S.δ g) X⁻¹).val * (th (chi S.δ g) X).val = 1 := by
      rw [← Units.val_mul, th_inv, inv_mul_cancel, Units.val_one]
    have hXX : (X⁻¹).val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    show (X⁻¹ * ρ' (fun _ => g) * th (chi S.δ g) X).val = _
    rw [Units.val_mul, Units.val_mul, e, Units.val_mul, Units.val_mul]
    calc (X⁻¹).val * ((1 + K L (z g)) * (X.val * (ρ fun _ => g).val * (th (chi S.δ g) X⁻¹).val)) *
          (th (chi S.δ g) X).val
        = ((X⁻¹).val * X.val) * (ρ fun _ => g).val * ((th (chi S.δ g) X⁻¹).val * (th (chi S.δ g) X).val) +
          (X⁻¹).val * K L (z g) * X.val * (ρ fun _ => g).val *
            ((th (chi S.δ g) X⁻¹).val * (th (chi S.δ g) X).val) := by noncomm_ring
      _ = _ := by
        rw [hT, hXX, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, mul_K L hMXi, K_mul L hMX, K_mul L (hMr g hg)]
  have hone : (1 : G) ∈ Gal d9.F := one_mem _
  have hz1 : z 1 = 0 := by
    have e := hz 1 hone
    rw [tameTypeDeformation_const_one hρ' hone, tameTypeDeformation_const_one hρ hone, seqChi_const] at e
    have h1 : chi S.δ (1 : G) = 1 := by simp [chi]
    rw [h1, th_one, mul_one, mul_inv_cancel, Units.val_one, Matrix.mul_one] at e
    have e2 : K L (z 1) = K L 0 := by
      rw [K_zero]
      have : (1 : Matrix (Fin p) (Fin p) A) + K L (z 1) = 1 + 0 := by rw [add_zero]; exact e.symm
      exact add_left_cancel this
    exact K_inj L e2
  have hCoc : ∀ a ∈ Gal d9.F, ∀ b ∈ Gal d9.F,
      Coc (chi S.δ a) (rE a).val (rE b).val (rE b)⁻¹.val (U a) (U b) (U (a * b)) = 0 := by
    intro a ha b hb
    have hom1 : ρ1 (a * b) = ρ1 a * th (chi S.δ a) (ρ1 b) := by
      show X⁻¹ * ρ' (fun _ => a * b) * th (chi S.δ (a * b)) X =
        X⁻¹ * ρ' (fun _ => a) * th (chi S.δ a) X * th (chi S.δ a) (X⁻¹ * ρ' (fun _ => b) * th (chi S.δ b) X)
      rw [tameTypeDeformation_const_mul hρ' ha hb, th_mul', th_mul', th_th, th_inv, ← chi_mul' hdq]
      group
    have hc := cocyc L (tameTypeDeformation_const_mul hρ ha hb) (hMr a ha) (hMr b hb) (hMri b hb) (hrr b)
      (hρ1 a ha) (hρ1 b hb) (hρ1 (a * b) (mul_mem ha hb))
    rw [← hom1, sub_self, ← K_zero L] at hc
    exact (K_inj L hc).symm
  let ρε : Rep p (DualNumber S.E) := fun g => oneAddLineUnit Le (w g) * Rε g
  have hρεv : ∀ g, (ρε g).val = (Rε g).val + K Le (U g) := fun g => by
    show (oneAddLineUnit Le (w g) * Rε g).val = _
    rw [Units.val_mul, oneAddLineUnit_val, Matrix.add_mul, Matrix.one_mul, K_mul Le (hMRe g)]
  have htwistedHom : IsTwistedGroupHom (chi S.δ) (Gal d9.F) r₀ := hF ▸ hAt.l0.hom
  have hRhom : ∀ a ∈ Gal d9.F, ∀ b ∈ Gal d9.F, Rε (a * b) = Rε a * th (chi S.δ a) (Rε b) := by
    intro a ha b hb
    show Matrix.GeneralLinearGroup.map _ (Matrix.GeneralLinearGroup.map _ (r₀ (a * b))) = _
    rw [htwistedHom a ha b hb, map_mul, map_mul, map_th, map_th]
  have hGε : IsTwistedGroupHom (chi S.δ) (Gal d9.F) ρε := by
    intro a ha b hb
    have hc := cocyc Le (hRhom a ha b hb) (hMRe a) (hMRe b) (hMRei b) (hrr b) (hρεv a) (hρεv b) (hρεv (a * b))
    rw [hCoc a ha b hb, K_zero] at hc
    exact Units.ext (sub_eq_zero.1 hc)
  have hsnd : ∀ g, (ρε g).val.map (fun x => ((x.snd : S.E) : Ql p)) =
      xbi.map (algebraMap S.E (Ql p)) * (z g).map (fun x : S.E => (x : Ql p)) * xb.map (algebraMap S.E (Ql p)) *
        (r₀ g).val.map (fun o : OE S.E => (o : Ql p)) := by
    intro g
    have e1 : (ρε g).val.map (fun x => ((x.snd : S.E) : Ql p)) = (U g).map (algebraMap S.E (Ql p)) := by
      ext i j
      rw [hρεv]
      simp [K_apply, Le, lineEps_k, Rε, Matrix.GeneralLinearGroup.map, TrivSqZeroExt.algebraMap_eq_inl]
    rw [e1]
    simp only [U, w, Matrix.map_mul]
    rfl
  have hr0c : ContinuousOn (fun g => (r₀ g).val.map fun o : OE S.E => (o : Ql p)) (Gal d9.F) := by
    have := contOn S.fd hAt.l0.hom hAt.l0.cont
    rwa [hF] at this
  have hContε : ContinuousOn (fun g => (ρε g).val.map fun x => ((x.snd : S.E) : Ql p)) (Gal d9.F) := by
    refine ContinuousOn.congr ?_ (fun g _ => hsnd g)
    exact ((continuousOn_const.mul hcont).mul continuousOn_const).mul hr0c
  have hfst : ∀ g ∈ Gal d9.F, (ρε g).val.map TrivSqZeroExt.fst =
      (r₀ g).val.map fun o => (⟨o, o.2.1⟩ : S.E) := by
    intro g _
    ext i j
    rw [hρεv]
    simp [K_apply, Le, lineEps_k, Rε, rE, Matrix.GeneralLinearGroup.map, integersToField_apply, TrivSqZeroExt.algebraMap_eq_inl]
  have hUnrε : UnrOff S.δ d9.F (fun P => (p : Zb) ∈ P) ρε := by
    intro P hP hpP g hg
    have hg' : g ∈ Ine P ⊓ Gal S.F := by rw [hF]; exact hg
    obtain ⟨hr1, hgd⟩ := S.unr P hP hpP g hg'
    refine ⟨?_, hgd⟩
    have hr0 : r₀ g = 1 := by
      apply Units.ext
      ext i j
      have h1 := hAt.pts.at0 g hg'.2 i j (if i = j then 1 else 0) (by
        rw [hr1]; by_cases hij : i = j <;> simp [hij, Matrix.one_apply])
      rw [← h1]
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    have hzg : z g = 0 := by
      have := hunr P hP hpP g hg 1 hone
      rw [one_mul] at this
      rw [this, hz1]
    apply Units.ext
    rw [hρεv]
    have hU0 : U g = 0 := by simp [U, w, hzg]
    have hR1 : Rε g = 1 := by simp [Rε, rE, hr0]
    rw [hU0, K_zero, hR1, add_zero, Units.val_one]
  have hloc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ x ∈ AutomorphyLiftingStatement.loc d9.F P, x S.δ = S.δ := by
    intro P hP hp
    obtain ⟨P₀, hP₀, g₀, hg₀, rfl⟩ := S.pl.cov P hP hp
    rw [← hF]
    exact ArtinGaloisProofs.LiftingIterationStep.fixes_generator_of_mem_loc_smul S hP₀ hg₀
  have hCrysε : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → CrysAAt S.E (DualNumber S.E) d9.F P ρε := by
    intro P hP hp
    refine hPairStatement p S.E A S.fd hJet.fin hJet.res d9.F P (ArtinGaloisProofs.B3setup.fd_F d9) hP hp η hη0 hηm hηk ρ1
      (fun g => ρ fun _ => g) rE w (crys_conj X (hloc P hP hp) (hρ'.crys P hP hp)) (hρ.crys P hP hp)
      (fun g hg => ?_) (fun g hg => tameTypeDeformation_const_sub_mem_maximalIdeal hρ hg) ρε (fun g _ => ?_)
    · rw [hρ1 g hg]
      show _ = (1 + K L (w g)) * _
      rw [Matrix.add_mul, Matrix.one_mul, K_mul L (hMr g hg)]
    · show (oneAddLineUnit Le (w g) * Rε g).val = _
      rw [Units.val_mul, oneAddLineUnit_val]
      rfl
  obtain ⟨Xε, hX1, hXε⟩ := hE d10 S x₀ x₁ r₀ r₁ hE0 hAt d11 Q hQ auxDataAdmissible hFull ρε hGε hContε hfst hUnrε hCrysε
  let M : Matrix (Fin p) (Fin p) S.E := Xε.val.map TrivSqZeroExt.snd
  have hXv : Xε.val = 1 + K Le M := by
    refine Matrix.ext fun i j => ?_
    have h1 := congrFun (congrFun hX1 i) j
    simp only [Matrix.map_apply] at h1
    apply TrivSqZeroExt.ext
    · rw [h1]
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply, K_apply, Le, lineEps_k]
    · by_cases hij : i = j <;> simp [hij, Matrix.one_apply, K_apply, Le, lineEps_k, M]
  have hUM : ∀ g ∈ Gal d9.F, U g = M * (rE g).val - (rE g).val * twistedConjDeriv (chi S.δ g) M := by
    intro g hg
    have e1 := hXε g hg
    have e2 := conj_pert Le (chi S.δ g) (hMRe g) hXv
    rw [Units.val_mul, Units.val_mul] at e2
    have e3 : (Rε g).val + K Le (U g) = (Rε g).val + K Le (M * (rE g).val - (rE g).val * twistedConjDeriv (chi S.δ g) M) := by
      rw [← hρεv, e1, ← e2]
      rfl
    exact K_inj Le (add_left_cancel e3)
  refine ⟨X * oneAddLineUnit L M, fun a b => ?_, fun c hc => ?_⟩
  · rw [Units.val_mul, oneAddLineUnit_val, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, add_sub_cancel_left,
      Matrix.mul_apply]
    refine Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ ?_
    show η * algebraMap S.E A (M k b) ∈ _
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self η)
  · rw [seqChi_const]
    set u := chi S.δ c
    have hkey : oneAddLineUnit L M * (ρ fun _ => c) * th u (oneAddLineUnit L M)⁻¹ = X⁻¹ * ρ' (fun _ => c) * th u X := by
      apply Units.ext
      rw [conj_pert L u (hMr c hc) (oneAddLineUnit_val L M), ← hUM c hc]
      exact (hρ1 c hc).symm
    calc ρ' (fun _ => c) = X * (X⁻¹ * ρ' (fun _ => c) * th u X) * (th u X)⁻¹ := by group
      _ = X * (oneAddLineUnit L M * (ρ fun _ => c) * th u (oneAddLineUnit L M)⁻¹) * (th u X)⁻¹ := by rw [hkey]
      _ = X * oneAddLineUnit L M * (ρ fun _ => c) * th u (X * oneAddLineUnit L M)⁻¹ := by
        rw [mul_inv_rev, th_mul', th_inv u X]
        group

end ArtinGaloisProofs.SquareZeroLineRigidity
