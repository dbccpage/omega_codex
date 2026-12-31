import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineConnection.Reflexivity
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.EmbeddingExponents
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineDeterminant
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.B3approx
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem isHodgeTateLocal_res_of_potentiallyCrystalline {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {U : Rep n (Ql p)}
    (hU : ArtinGalois.Loc.IsPotentiallyCrystallineAt k P U) {j : Qb →+* Ql p} (hj : PadicHodge.Ind j P) :
    PadicHodge.IsHodgeTateLocal (PadicHodge.localGaloisComap j k P) (fun γ => U (PadicHodge.res j γ)) := by
  obtain ⟨hU, k₁, le, f₁, c⟩ := hU
  have d := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ (c j hj))
  exact ((PadicHodge.local_admissibility_laws p).desc n _ _ _ (fun g hg => loc_mono le hg) (isRepL_pull t hj hU)).2 d

theorem ht_trans {k k₃ : Fld} {P : Ideal Zb} (t₃ : ArtinGalois.Loc.IsPadicPlace p k₃ P) (le : k ≤ k₃) {U : Rep n (Ql p)}
    {ρ : Rep n (Ol p)} {j : Qb →+* Ql p} (hj : PadicHodge.Ind j P) (l : ArtinGalois.Loc.Lat k₃ P U ρ)
    (d : PadicHodge.IsHodgeTateLocal (PadicHodge.localGaloisComap j k P) (fun γ => U (PadicHodge.res j γ))) (M : Multiset ℤ) :
    PadicHodge.HasHT (PadicHodge.localGaloisComap j k P) (fun γ => U (PadicHodge.res j γ)) 1 M ↔
      PadicHodge.HasHT (PadicHodge.localGaloisComap j k₃ P) (PadicHodge.localPullbackRep j ρ) 1 M := by
  obtain ⟨X, e⟩ := l
  have := ((PadicHodge.local_admissibility_laws p).res n _ _ (fun γ => U (PadicHodge.res j γ)) (PadicHodge.localPullbackRep j ρ) X 1
    ((PadicHodge.trans p).op P j k₃ hj t₃.1).1
    (fun g hg => by simp only [inv_one, one_mul, mul_one]; exact loc_mono le hg)
    (fun g hg => by simp only [inv_one, one_mul, mul_one]; exact e _ hg)).2.2.2.1 d
  simpa using this.2 1 M

theorem c1_det (ρ : Rep 1 (Ol p)) : PolarisedDeformation.c1 (fun g => Matrix.GeneralLinearGroup.det (ρ g)) = ρ := by
  funext g
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [PolarisedDeformation.c1, TensorProductLifting.dg, Matrix.det_unique]

theorem repAt_mono {k k' : Fld} {P : Ideal Zb} {U : Rep n (Ql p)} (h : ArtinGalois.Loc.RepAt k P U)
    (le : loc k' P ≤ loc k P) : ArtinGalois.Loc.RepAt k' P U :=
  ⟨fun a ha b hb => h.1 a (le ha) b (le hb), h.2.mono le⟩

theorem crysAt_mono {k k' : Fld} {P : Ideal Zb} (f' : FiniteDimensional ℚ k') {U : Rep n (Ql p)}
    (h : ArtinGalois.Loc.CrysAt k P U) (le : loc k' P ≤ loc k P) : ArtinGalois.Loc.CrysAt k' P U := fun j hj =>
  ((PadicHodge.local_admissibility_laws p).res n _ _ _ _ 1 1 ((PadicHodge.trans p).op P j k' hj f').1
    (fun g hg => by simp only [inv_one, one_mul, mul_one]; exact le hg)
    (fun g _ => by simp)).1 (h j hj)

theorem unramified_of_weight_zero {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {ψ : G → (Ol p)ˣ}
    (h : DworkFamily.CyclotomicEmbeddingExponent.IsCrystallineCharOfWeight k P ψ fun _ => 0) : ∀ g ∈ Ine P ⊓ Gal k, ψ g = 1 := by
  obtain ⟨j, hj⟩ := (PadicHodge.trans p).ex P t.2.1 t.2.2
  intro g hg
  obtain ⟨γ, rfl, dγ⟩ := TotallyRealModularity.FontaineLaffaille.w.exists_res_eq_of_mem_inertia t.2.1 hj hg.1
  have m : γ ∈ PadicHodge.localGaloisComap j k P := ⟨Ine_le_Dec P hg.1, hg.2⟩
  have d := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (h.2.2 j hj).1
  have hT : ∀ γ', PadicHodge.HasHT (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 ψ)) γ' {0} := fun γ' =>
    TotallyRealModularity.H.i.ht_at ((PadicHodge.trans p).op P _ k (TotallyRealModularity.H.i.induces_conjEmbedding γ' hj) t.1).1 d
      (h.2.2 _ (TotallyRealModularity.H.i.induces_conjEmbedding γ' hj)).2
  have u := TotallyRealModularity.H.i.crystalline_weight_zero_unramified (h.1.2 j hj) hT m dγ
  apply Units.ext; apply Subtype.ext
  simpa [PadicHodge.localPullbackRep, gen, PolarisedDeformation.c1, TensorProductLifting.dg] using u

open ArtinGalois.Loc in
theorem approx_chars {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {χ χ' : Rep 1 (Ql p)}
    (h : IsPotentiallyCrystallineAt k P χ) (h' : IsPotentiallyCrystallineAt k P χ') (sw : SameWt k P χ χ') : Approx k P χ χ' := by
  obtain ⟨hU, k₁, le₁, f₁, c₁⟩ := id h
  obtain ⟨hU', k₂, le₂, f₂, c₂⟩ := id h'
  have f₃ := fd_sup f₁ f₂
  have t₃ : ArtinGalois.Loc.IsPadicPlace p (k₁ ⊔ k₂) P := ⟨f₃, t.2⟩
  have le₃ : k ≤ k₁ ⊔ k₂ := le₁.trans le_sup_left
  have r₃ := repAt_mono hU (loc_mono le₃)
  have r₃' := repAt_mono hU' (loc_mono le₃)
  obtain ⟨ρ, l⟩ := exists_lat t₃ r₃
  obtain ⟨ρ', l'⟩ := exists_lat t₃ r₃'
  have cρ := cris_of_lat t₃ r₃ l (crysAt_mono f₃ c₁ (loc_mono le_sup_left))
  have cρ' := cris_of_lat t₃ r₃' l' (crysAt_mono f₃ c₂ (loc_mono le_sup_right))
  have ea : PolarisedDeformation.c1 (fun g => Matrix.GeneralLinearGroup.det (ρ g)) = ρ := c1_det ρ
  have eb : PolarisedDeformation.c1 (fun g => Matrix.GeneralLinearGroup.det (ρ' g)) = ρ' := c1_det ρ'
  have wt : ∀ j, PadicHodge.Ind j P → ∃ w : ℤ, PadicHodge.HasHT (PadicHodge.localGaloisComap j (k₁ ⊔ k₂) P) (PadicHodge.localPullbackRep j ρ) 1 {w} ∧
      PadicHodge.HasHT (PadicHodge.localGaloisComap j (k₁ ⊔ k₂) P) (PadicHodge.localPullbackRep j ρ') 1 {w} := fun j hj => by
    have d := isHodgeTateLocal_res_of_potentiallyCrystalline t h hj
    have d' := isHodgeTateLocal_res_of_potentiallyCrystalline t h' hj
    obtain ⟨M, hc, hM⟩ := d.2 1
    obtain ⟨w, rfl⟩ := Multiset.card_eq_one.1 hc
    exact ⟨w, (ht_trans t₃ le₃ hj l d _).1 hM, (ht_trans t₃ le₃ hj l' d' _).1 ((sw j hj {w}).1 hM)⟩
  let W : (Qb →+* Ql p) → ℤ := fun j => Classical.epsilon fun w : ℤ =>
    PadicHodge.HasHT (PadicHodge.localGaloisComap j (k₁ ⊔ k₂) P) (PadicHodge.localPullbackRep j ρ) 1 {w} ∧
      PadicHodge.HasHT (PadicHodge.localGaloisComap j (k₁ ⊔ k₂) P) (PadicHodge.localPullbackRep j ρ') 1 {w}
  have hW := fun j (hj : PadicHodge.Ind j P) => Classical.epsilon_spec (wt j hj)
  have ca : DworkFamily.CyclotomicEmbeddingExponent.IsCrystallineCharOfWeight (k₁ ⊔ k₂) P (fun g => Matrix.GeneralLinearGroup.det (ρ g)) W := by
    rw [DworkFamily.CyclotomicEmbeddingExponent.IsCrystallineCharOfWeight, ea]
    exact ⟨cρ, cρ.1, fun j hj => ⟨(PadicHodge.local_admissibility_laws p).cris_dR _ _ _ (cρ.2 j hj), (hW j hj).1⟩⟩
  have cb : DworkFamily.CyclotomicEmbeddingExponent.IsCrystallineCharOfWeight (k₁ ⊔ k₂) P (fun g => Matrix.GeneralLinearGroup.det (ρ' g)) W := by
    rw [DworkFamily.CyclotomicEmbeddingExponent.IsCrystallineCharOfWeight, eb]
    exact ⟨cρ', cρ'.1, fun j hj => ⟨(PadicHodge.local_admissibility_laws p).cris_dR _ _ _ (cρ'.2 j hj), (hW j hj).2⟩⟩
  have u := unramified_of_weight_zero t₃ ((cb.mul ca.inv).charWeight_congr fun j _ => by simp)
  have e : ∀ g ∈ Ine P ⊓ Gal (k₁ ⊔ k₂), Matrix.GeneralLinearGroup.det (ρ g) =
      Matrix.GeneralLinearGroup.det (ρ' g) := fun g hg => (mul_inv_eq_one.1 (u g hg)).symm
  have iρ := isRep_of_lat r₃ l
  have iρ' := isRep_of_lat r₃' l'
  obtain ⟨E, -, -, o⟩ := padicHodge_properties.a.over_lift (good t₃) (σ := ρ) ⟨iρ, fun _ _ => rfl⟩
  obtain ⟨E', -, -, o'⟩ := padicHodge_properties.a.over_lift (good t₃) (σ := ρ') ⟨iρ', fun _ _ => rfl⟩
  obtain ⟨N, fN, hN⟩ := o.2.1
  obtain ⟨N', fN', hN'⟩ := o'.2.1
  have f₄ : FiniteDimensional ℚ ((k₁ ⊔ k₂ ⊔ (N ⊔ N') : Fld)) := fd_sup f₃ (fd_sup fN fN')
  have e₄ : loc (k₁ ⊔ k₂ ⊔ (N ⊔ N')) P ≤ loc (k₁ ⊔ k₂) P := loc_mono le_sup_left
  have g₄ : ∀ g ∈ loc (k₁ ⊔ k₂ ⊔ (N ⊔ N')) P, g ∈ Gal N ∧ g ∈ Gal N' := fun g hg =>
    ⟨Gal_anti (le_sup_left.trans le_sup_right) hg.2, Gal_anti (le_sup_right.trans le_sup_right) hg.2⟩
  have s := padicHodge_properties.dg (fun _ => fun g => Matrix.GeneralLinearGroup.det (ρ g))
    (fun _ => fun g => Matrix.GeneralLinearGroup.det (ρ' g)) f₄ t.2.1
    (by rw [show TensorProductLifting.dg (fun _ : Fin 1 => fun g => Matrix.GeneralLinearGroup.det (ρ g)) = ρ from ea]
        exact iρ.mono e₄)
    (by rw [show TensorProductLifting.dg (fun _ : Fin 1 => fun g => Matrix.GeneralLinearGroup.det (ρ' g)) = ρ' from eb]
        exact iρ'.mono e₄)
    (fun _ g hg => e g ⟨hg.1, Gal_anti le_sup_left hg.2⟩)
    (fun g hg => by
      rw [show TensorProductLifting.dg (fun _ : Fin 1 => fun g => Matrix.GeneralLinearGroup.det (ρ g)) = ρ from ea,
        show TensorProductLifting.dg (fun _ : Fin 1 => fun g => Matrix.GeneralLinearGroup.det (ρ' g)) = ρ' from eb,
        hN g (e₄ hg) (g₄ g hg).1, hN' g (e₄ hg) (g₄ g hg).2])
    (fun _ => by
      rw [show TensorProductLifting.dg (fun _ : Fin 1 => fun g => Matrix.GeneralLinearGroup.det (ρ g)) = ρ from ea]
      exact cris_res t₃ f₄ e₄ iρ cρ)
  rw [show TensorProductLifting.dg (fun _ : Fin 1 => fun g => Matrix.GeneralLinearGroup.det (ρ g)) = ρ from ea,
    show TensorProductLifting.dg (fun _ : Fin 1 => fun g => Matrix.GeneralLinearGroup.det (ρ' g)) = ρ' from eb] at s
  exact approx_of_simB t (le₃.trans le_sup_left) f₄ (l.mono e₄) (l'.mono e₄) s

end ArtinGaloisProofs.B3approx
