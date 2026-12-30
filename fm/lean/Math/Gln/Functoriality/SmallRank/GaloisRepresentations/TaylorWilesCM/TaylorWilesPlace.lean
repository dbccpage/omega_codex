import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesCM.AdjointRepresentation
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.QuadraticExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclicMatrices
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.AdjointTraceZeroCM
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}

lemma residualRep_map_inv (ho : IsHom (Gal F) ρb) {g : G} (hg : g ∈ Gal F) : ρb g⁻¹ = (ρb g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← ho _ ((Gal F).inv_mem hg) _ hg, inv_mul_cancel, ho.one])

lemma split2 {K : Type} [Field K] [IsAlgClosed K] (M : Matrix (Fin 2) (Fin 2) K) (h : M.trace ^ 2 ≠ 4 * M.det) :
    ∃ a b : K, a ≠ b ∧ M.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
  have hdeg : M.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim]; simp
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hdeg
  have e : a ^ 2 - M.trace * a + M.det = 0 := by
    have := ha
    rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two] at this
    simpa using this
  refine ⟨a, M.trace - a, fun hab => h ?_, ?_⟩
  · have : M.trace = 2 * a := by linear_combination -hab
    rw [this] at e ⊢
    linear_combination (-4 : K) * e
  · rw [Matrix.charpoly_fin_two]
    have : M.det = a * (M.trace - a) := by linear_combination e
    rw [this]
    simp only [map_mul, map_sub]
    ring

variable (D : AdjointTraceZero₂ E F ρb) (hR : Rsi F T E ρb)
include hR

lemma exists_regular_of_hasDistinctEigenvalues {P : Ideal Zb} (hP : P.IsMaximal) (hO : GreenbergWilesCohomology.Out F T P) {φ : G} (hφ : IsFrob F P φ) (hd : HasDistinctEigenvalues (D.ρ φ)) :
    ∃ α β : OE E, Rgl F ρb P α β := by
  have hi := (Gal F).inv_mem hφ.1
  have hm : (D.ρ φ⁻¹).val.map D.ι = (ρb φ⁻¹).val := by rw [← D.ρ_eq _ hi]; rfl
  have hd' : HasDistinctEigenvalues (D.ρ φ⁻¹) := by rw [rho_inv D hR hφ.1]; exact hasDistinctEigenvalues_inv hd
  have hk : (ρb φ⁻¹).val.trace ^ 2 ≠ 4 * (ρb φ⁻¹).val.det := fun e => hd' (D.ι.injective (by
    have t : D.ι (D.ρ φ⁻¹).val.trace = (ρb φ⁻¹).val.trace := by rw [← hm]; exact (AddMonoidHom.map_trace D.ι.toAddMonoidHom _)
    have d : D.ι (D.ρ φ⁻¹).val.det = (ρb φ⁻¹).val.det := by rw [← hm]; exact RingHom.map_det _ _
    have h4 : D.ι 4 = 4 := map_ofNat D.ι 4
    simpa [t, d, h4] using e))
  haveI : IsAlgClosed (kl l) := ValuationSubring.isAlgClosed_residueField _
  obtain ⟨a, b, hab, hc⟩ := split2 _ hk
  obtain ⟨α, rfl⟩ := hR.eig _ hi a (by rw [hc]; simp)
  obtain ⟨β, rfl⟩ := hR.eig _ hi b (by rw [hc]; simp)
  refine ⟨α, β, hab, fun φ' hφ' => ?_⟩
  rw [residualRep_map_inv hR.ovr.1 hφ'.1, rho_frob hR hP hO hφ hφ', ← residualRep_map_inv hR.ovr.1 hφ.1, hc]

lemma rep_eq_frobenius_pow_of_mem_loc {P : Ideal Zb} (hP : P.IsMaximal) (hO : GreenbergWilesCohomology.Out F T P) {φ g : G} (hφ : IsFrob F P φ) (hg : g ∈ loc F P) :
    ∃ b : ℕ, D.ρ g = D.ρ φ ^ b := by
  obtain ⟨b, hb⟩ := rho_loc hR hP hO hφ hg
  refine ⟨b, df3.generalLinearGroup_map_injective₂ D.ι ?_⟩
  have e1 : Matrix.GeneralLinearGroup.map D.ι (D.ρ g) = ρb g := D.ρ_eq g hg.2
  have e2 : Matrix.GeneralLinearGroup.map D.ι (D.ρ φ) = ρb φ := D.ρ_eq φ hφ.1
  rw [map_pow, e1, e2, hb]

lemma prj_ex {P : Ideal Zb} (hP : P.IsMaximal) (hO : GreenbergWilesCohomology.Out F T P) {φ : G} (hφ : IsFrob F P φ) (hd : HasDistinctEigenvalues (D.ρ φ)) :
    (∀ g ∈ loc F P, D.a g (evE (two_k D hR) (D.ρ φ)) = evE (two_k D hR) (D.ρ φ)) ∧
      ∀ X, (∀ g ∈ loc F P, D.a g X = X) → ∃ t : D.k, X = t • evE (two_k D hR) (D.ρ φ) := by
  have hn : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hR.cm.fd }
  refine ⟨fun g hg => ?_, fun X hX => comm_ev _ _ hd X ?_⟩
  · obtain ⟨b, hb⟩ := rep_eq_frobenius_pow_of_mem_loc D hR hP hO hφ hg
    rw [a_eq D hR hg.2, hb]
    apply Subtype.ext
    show ((D.ρ φ) ^ b).val * (evE _ (D.ρ φ)).1 * ((D.ρ φ) ^ b)⁻¹.val = (evE _ (D.ρ φ)).1
    have hc : Commute ((D.ρ φ) ^ b).val (evE (two_k D hR) (D.ρ φ)).1 := by
      rw [Units.val_pow_eq_pow_val]
      refine Commute.pow_left ?_ b
      simp only [evE]
      exact (Commute.refl _).sub_right ((Commute.one_right _).smul_right _)
    rw [hc.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · have h1 := congrArg Subtype.val (hX φ (LocalLiftingRing.B.frob_loc hR.cm.fd hP hφ))
    rw [a_eq D hR hφ.1] at h1
    have h2 : (D.ρ φ).val * X.1 * (D.ρ φ)⁻¹.val = X.1 := h1
    calc (D.ρ φ).val * X.1 = (D.ρ φ).val * X.1 * ((D.ρ φ)⁻¹.val * (D.ρ φ).val) := by rw [Units.inv_mul, Matrix.mul_one]
      _ = X.1 * (D.ρ φ).val := by rw [← Matrix.mul_assoc, h2]

end DerivedPatching.AdjointTraceZeroCM
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.AdjointTraceZeroCM
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}

lemma exists_complexConjugation₃ (h : CM (kp F) F) : ∃ s, ModularityOverCMFields.InducesComplexConjugation F s := by
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c, hc⟩ := exists_conj φ
  refine ⟨c, mem_Gal.2 fun x hx => φ.injective ?_, h.cx c ⟨φ, hc⟩⟩
  have := h.tr.2
  haveI := h.tr.1
  rw [hc]
  exact RingHom.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal
    (φ.comp (kp F).val.toRingHom)) ⟨x, hx⟩

theorem chebotarev_realSubfield_place (hR : Rsi F T E ρb) {s : G} (hs : ModularityOverCMFields.InducesComplexConjugation F s) (N : ℕ) {σ : G} (hσ : σ ∈ Gal F ⊓ Gal (cyc (l ^ (N + 2))))
    (Nc : Fld) [FiniteDimensional ℚ Nc] (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ (∀ p ∈ B, (p : Zb) ∉ P) ∧ Spl F P ∧ loc F P ≤ Gal (cyc (l ^ (N + 2))) ∧
      IsFrob (kp F) P φ ∧ φ ∈ Gal F ∧ σ⁻¹ * φ ∈ Gal Nc ∧ ρb φ = ρb σ ∧ ρb (s * φ * s⁻¹) = ρb (s * σ * s⁻¹) := by
  obtain ⟨N₀, hN₀, hN₁⟩ := hR.ovr.2.1
  haveI := hR.cm.fd; haveI := hN₀
  haveI := fd_cyc (n := l ^ (N + 2)) (pow_pos hl.out.pos _)
  obtain ⟨N', hN'fd, hle, hnorm⟩ := exists_normal (F ⊔ N₀ ⊔ Nc ⊔ AutomorphyLiftingStatement.cyc (l ^ (N + 2)))
  have hL : Gal N' ≤ Gal F := Gal_anti (le_trans (le_sup_left.trans (le_sup_left.trans le_sup_left)) hle)
  have hN0 : Gal N' ≤ Gal N₀ := Gal_anti (le_trans (le_sup_right.trans (le_sup_left.trans le_sup_left)) hle)
  have hNc : Gal N' ≤ Gal Nc := Gal_anti (le_trans (le_sup_right.trans le_sup_left) hle)
  have hcy : Gal N' ≤ Gal (AutomorphyLiftingStatement.cyc (l ^ (N + 2))) := Gal_anti (le_trans le_sup_right hle)
  have hH : Gal N' ≤ Gal F ⊓ Gal (cyc (l ^ (N + 2))) := le_inf hL hcy
  have hFN : kp F ≤ N' := le_trans hR.cm.le (le_trans (le_sup_left.trans (le_sup_left.trans le_sup_left)) hle)
  obtain ⟨P, hP, hPB, hIne, φ, hφ, hφg⟩ :=
    WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ (kp F) N' hN'fd ⟨hFN, fun x _ h hh => hnorm x h hh⟩ σ (gal_le_gal_realSubfield hR.cm hσ.1) B hB
  have hgφ : σ⁻¹ * φ ∈ Gal N' := by simpa using (Gal N').inv_mem hφg
  have hφH : φ ∈ Gal F ⊓ Gal (cyc (l ^ (N + 2))) := by simpa using (Gal F ⊓ Gal (cyc (l ^ (N + 2)))).mul_mem hσ (hH hgφ)
  have ho := hR.ovr.1
  have triv : ∀ g, g ∈ Gal F → ∀ n ∈ Gal N', ρb (g * n) = ρb g := fun g hg n hn => by
    rw [ho _ hg _ (hL hn), hN₁ _ (hL hn) (hN0 hn), mul_one]
  have hρ : ρb φ = ρb σ := by
    have := triv σ hσ.1 _ hgφ
    rwa [mul_inv_cancel_left] at this
  have hρ' : ρb (s * φ * s⁻¹) = ρb (s * σ * s⁻¹) := by
    have := triv _ (df3.cm_conj hR.cm hs.1 hσ.1) _ (hnorm s _ hgφ)
    rwa [show s * σ * s⁻¹ * (s * (σ⁻¹ * φ) * s⁻¹) = s * φ * s⁻¹ by group] at this
  haveI : NumberField (kp F) := { to_charZero := inferInstance, to_finiteDimensional := hR.cm.tr.1 }
  haveI := hP
  have hloc : loc (kp F) P ≤ Gal F ⊓ Gal (cyc (l ^ (N + 2))) := fun x hx => by
    obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc N' hFN hφ hx.2 hx.1
    exact mul_mem (mul_mem (pow_mem hφH j) (hH (hIne hi))) (hH hn)
  refine ⟨P, φ, hP, hPB, fun x hx => (hloc hx).1, fun x hx => (hloc ⟨hx.1, gal_le_gal_realSubfield hR.cm hx.2⟩).2, hφ, hφH.1,
    hNc hgφ, hρ, hρ'⟩

def IsTaylorWilesPlace₂ (D : AdjointTraceZero₂ E F ρb) (N : ℕ) (B : Finset ℕ) (P : Ideal Zb) (w w' : TameTaylorWilesSystems.Pl F) (α β α' β' : OE E) (ev : sl2 D.k) : Prop :=
  TameTaylorWilesSystems.Ov w P ∧ (∀ s, ModularityOverCMFields.InducesComplexConjugation F s → TameTaylorWilesSystems.Ov w' (s • P)) ∧ w ≠ w' ∧ loc F P ≤ Gal (cyc (l ^ (N + 2))) ∧ Rgl F ρb P α β ∧
    (∀ s, ModularityOverCMFields.InducesComplexConjugation F s → Rgl F ρb (s • P) α' β') ∧ Spl F P ∧ (∀ p ∈ B, (p : Zb) ∉ P) ∧
    (∀ g ∈ loc F P, D.a g ev = ev) ∧ ∀ X, (∀ g ∈ loc F P, D.a g X = X) → ∃ t : D.k, X = t • ev

variable (D : AdjointTraceZero₂ E F ρb) (hR : Rsi F T E ρb)
include hR

theorem place {s : G} (hs : ModularityOverCMFields.InducesComplexConjugation F s) (N : ℕ) {σ : G} (hσ : σ ∈ Gal F ⊓ Gal (cyc (l ^ (N + 2)))) (hd : HasDistinctEigenvalues (D.ρ σ))
    (hd' : HasDistinctEigenvalues (D.ρ (s * σ * s⁻¹))) (Nc : Fld) [FiniteDimensional ℚ Nc] (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (hT : ∀ P ∈ T, df3.pr P ∈ B) :
    ∃ P φ w w' α β α' β', IsTaylorWilesPlace₂ D N B P w w' α β α' β' (evE (two_k D hR) (D.ρ σ)) ∧ IsFrob F P φ ∧ σ⁻¹ * φ ∈ Gal Nc := by
  obtain ⟨P, φ, hP, hPB, hS, hcy, hφ0, hφF, hNc, hρ, hρ'⟩ := chebotarev_realSubfield_place hR hs N hσ Nc B hB
  haveI : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hR.cm.fd }
  haveI : NumberField (kp F) := { to_charZero := inferInstance, to_finiteDimensional := hR.cm.tr.1 }
  let cu : ModularityOverCMFields.UnramifiedQuadraticCMExtension.IsUnramifiedQuadraticExtension (kp F) F := ⟨⟨hR.cm.le, hR.cm.fd, hR.cm.two, ⟨s, hs.1, hs.2⟩⟩, hR.cm.unr⟩
  have f1 : IsFrob F P φ := (ModularityOverCMFields.UnramifiedQuadraticCMExtension.frob_spl cu hP hφ0 hφF).2
  have hO : GreenbergWilesCohomology.Out F T P := fun P' hP' h => (df3.not_same (hR.reps.1 P' hP') (hT P' hP') hPB).1 h
  have hsF := df3.cm_conj hR.cm hs.1 hφF
  have hsσ := df3.cm_conj hR.cm hs.1 hσ.1
  have hPs := WeilDeligneTheory.max_smul s hP
  have f2 : IsFrob F (s • P) (s * φ * s⁻¹) := (ModularityOverCMFields.UnramifiedQuadraticCMExtension.frob_spl cu hPs (WeilDeligneTheory.IsFrob.conj hφ0 hs.1) hsF).2
  have hOs := out_smul hR hO hs.1
  have eρ : ∀ {x y : G}, x ∈ Gal F → y ∈ Gal F → ρb x = ρb y → D.ρ x = D.ρ y := fun hx hy h =>
    df3.generalLinearGroup_map_injective₂ D.ι ((D.ρ_eq _ hx).trans (h.trans (D.ρ_eq _ hy).symm))
  have eφ := eρ hφF hσ.1 hρ
  have eφ' := eρ hsF hsσ hρ'
  obtain ⟨α, β, hr⟩ := exists_regular_of_hasDistinctEigenvalues D hR hP hO f1 (by rw [eφ]; exact hd)
  obtain ⟨α', β', hr'⟩ := exists_regular_of_hasDistinctEigenvalues D hR hPs hOs f2 (by rw [eφ']; exact hd')
  have hsi : s⁻¹ ∉ Gal F := fun h => hs.2 (by simpa using (Gal F).inv_mem h)
  have hh : ∀ s', ModularityOverCMFields.InducesComplexConjugation F s' → s' * s⁻¹ ∈ Gal F ∧ s' • P = (s' * s⁻¹) • (s • P) := fun s' h' =>
    ⟨hR.cm.two _ h'.1 _ ((Gal (kp F)).inv_mem hs.1) h'.2 hsi, by rw [smul_smul, inv_mul_cancel_right]⟩
  obtain ⟨hp1, hp2⟩ := prj_ex D hR hP hO f1 (by rw [eφ]; exact hd)
  rw [eφ] at hp1 hp2
  refine ⟨P, φ, (PolarisedDeformation.pt F P hP).v, (PolarisedDeformation.pt F (s • P) hPs).v, α, β, α', β', ⟨TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hP, fun s' h' => ?_, fun e => ?_, hcy, hr,
    fun s' h' => ?_, hS, hPB, hp1, hp2⟩, f1, hNc⟩
  · rw [(hh s' h').2]; exact liesOver_galois_smul (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hPs) (hh s' h').1
  · have o2 : TameTaylorWilesSystems.Ov (PolarisedDeformation.pt F P hP).v (s • P) := e ▸ TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hPs
    obtain ⟨g, hg, eg⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver (TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hP) o2
    have hm : g⁻¹ * s ∈ loc (kp F) P := ⟨MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, eg, inv_smul_smul]),
      (Gal (kp F)).mul_mem ((Gal (kp F)).inv_mem (gal_le_gal_realSubfield hR.cm hg)) hs.1⟩
    exact hs.2 (by simpa using (Gal F).mul_mem hg (hS hm))
  · rw [(hh s' h').2]; exact regular_galois_smul hR.ovr.1 hr' (hh s' h').1

end DerivedPatching.AdjointTraceZeroCM
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.AdjointTraceZeroCM
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}

def taylorWilesDataSnoc {m : ℕ} (Q : TaylorWilesData F E m) (P : Ideal Zb) (w w' : TameTaylorWilesSystems.Pl F) (α β α' β' : OE E) : TaylorWilesData F E (m + 1) :=
  ⟨Fin.snoc (α := fun _ => Ideal Zb) Q.P P, Fin.snoc (α := fun _ => TameTaylorWilesSystems.Pl F) Q.w w, Fin.snoc (α := fun _ => TameTaylorWilesSystems.Pl F) Q.w' w',
    Fin.snoc (α := fun _ => OE E) Q.α α, Fin.snoc (α := fun _ => OE E) Q.β β, Fin.snoc (α := fun _ => OE E) Q.α' α',
    Fin.snoc (α := fun _ => OE E) Q.β' β'⟩

lemma snoc_inj {X : Type} {m : ℕ} {a b : Fin m → X} {u v : X} (h : Function.Injective (Sum.elim a b))
    (hu : ∀ i, u ≠ a i ∧ u ≠ b i) (hv : ∀ i, v ≠ a i ∧ v ≠ b i) (huv : u ≠ v) :
    Function.Injective (Sum.elim (Fin.snoc (α := fun _ => X) a u) (Fin.snoc (α := fun _ => X) b v)) := by
  have h1 : ∀ {i j}, a i = a j → i = j := fun e => Sum.inl_injective (h e)
  have h2 : ∀ {i j}, b i = b j → i = j := fun e => Sum.inr_injective (h e)
  have h3 : ∀ {i j}, a i ≠ b j := fun e => Sum.inl_ne_inr (h e)
  rintro (i | i) (j | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;>
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at e
  · rfl
  · exact absurd e (hu _).1
  · exact absurd e.symm (hu _).1
  · rw [h1 e]
  · exact absurd e huv
  · exact absurd e (hu _).2
  · exact absurd e.symm (hv _).1
  · exact absurd e h3
  · exact absurd e.symm huv
  · exact absurd e (hv _).1
  · exact absurd e.symm (hu _).2
  · exact absurd e.symm h3
  · rfl
  · exact absurd e (hv _).2
  · exact absurd e.symm (hv _).2
  · rw [h2 e]

lemma nat_smul (g : G) (P : Ideal Zb) (p : ℕ) : (p : Zb) ∈ g • P ↔ (p : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    show g⁻¹ • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p]

lemma place_ne_of_prime_mem_not_mem [NumberField F] {v v' : TameTaylorWilesSystems.Pl F} {A A' : Ideal Zb} {p : ℕ} (o : TameTaylorWilesSystems.Ov v A) (o' : TameTaylorWilesSystems.Ov v' A') (hp : (p : Zb) ∈ A')
    (hn : (p : Zb) ∉ A) : v ≠ v' := fun e => hn ((TameTaylorWilesSystems.UnitaryFormTowers.same_nat (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver o (e ▸ o')) p).2 hp)

variable (D : AdjointTraceZero₂ E F ρb) (hR : Rsi F T E ρb)
include hR

lemma taylorWilesDataSnoc_spec {N m : ℕ} {B B₀ : Finset ℕ} (Q : TaylorWilesData F E m) (e : Ideal Zb → sl2 D.k) (hQ : Q.In T ρb N)
    (hoff : ∀ i, Off B₀ (Q.P i)) (hP : D.Prj Q.P e) {P : Ideal Zb} {w w' : TameTaylorWilesSystems.Pl F} {α β α' β' : OE E} {ev : sl2 D.k}
    (hpl : IsTaylorWilesPlace₂ D N B P w w' α β α' β' ev) (hB : ∀ i, df3.pr (Q.P i) ∈ B) (hT : ∀ P ∈ T, df3.pr P ∈ B)
    (hB₀ : ∀ p ∈ B₀, p.Prime → p ∈ B) :
    (taylorWilesDataSnoc Q P w w' α β α' β').In T ρb N ∧ (∀ i, Off B₀ ((taylorWilesDataSnoc Q P w w' α β α' β').P i)) ∧
      D.Prj (taylorWilesDataSnoc Q P w w' α β α' β').P (Function.update e P ev) ∧ P ∉ Finset.univ.image Q.P := by
  haveI : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hR.cm.fd }
  obtain ⟨o1, o2, hww, hcy, hr, hr', hS, hPB, hp1, hp2⟩ := hpl
  obtain ⟨s, hs⟩ := exists_complexConjugation₃ hR.cm
  have hm : ∀ i, (df3.pr (Q.P i) : Zb) ∈ Q.P i := fun i => df3.proj_mem₂ (hQ.1.ov i).1
  have hn : ∀ i, (df3.pr (Q.P i) : Zb) ∉ P := fun i => hPB _ (hB i)
  have hne : ∀ i, Q.P i ≠ P := fun i h => hn i (h ▸ hm i)
  have hO : GreenbergWilesCohomology.Out F T P := fun P' hP' h => (df3.not_same (hR.reps.1 P' hP') (hT P' hP') hPB).1 h
  refine ⟨⟨⟨fun i => ?_, fun i s' => ?_, fun i => ⟨trivial, trivial⟩, snoc_inj hQ.1.inj (fun i => ⟨?_, ?_⟩) (fun i => ⟨?_, ?_⟩) hww,
    fun i => ?_, fun i => ?_, fun i s' => ?_⟩, fun i => ?_⟩, fun i => ?_, fun i => ?_, fun h => ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa [taylorWilesDataSnoc] using o1
    | cast i => simpa [taylorWilesDataSnoc] using hQ.1.ov i
  · intro h'
    induction i using Fin.lastCases with
    | last => simpa [taylorWilesDataSnoc] using o2 s' h'
    | cast i => simpa [taylorWilesDataSnoc] using hQ.1.ov' i s' h'
  · exact place_ne_of_prime_mem_not_mem o1 (hQ.1.ov i) (hm i) (hn i)
  · exact place_ne_of_prime_mem_not_mem o1 (hQ.1.ov' i s hs) ((nat_smul _ _ _).2 (hm i)) (hn i)
  · exact place_ne_of_prime_mem_not_mem (o2 s hs) (hQ.1.ov i) (hm i) (fun h => hn i ((nat_smul _ _ _).1 h))
  · exact place_ne_of_prime_mem_not_mem (o2 s hs) (hQ.1.ov' i s hs) ((nat_smul _ _ _).2 (hm i)) (fun h => hn i ((nat_smul _ _ _).1 h))
  · induction i using Fin.lastCases with
    | last => simpa [taylorWilesDataSnoc] using hcy
    | cast i => simpa [taylorWilesDataSnoc] using hQ.1.cyc i
  · induction i using Fin.lastCases with
    | last => simpa [taylorWilesDataSnoc] using hr
    | cast i => simpa [taylorWilesDataSnoc] using hQ.1.reg i
  · intro h'
    induction i using Fin.lastCases with
    | last => simpa [taylorWilesDataSnoc] using hr' s' h'
    | cast i => simpa [taylorWilesDataSnoc] using hQ.1.reg' i s' h'
  · induction i using Fin.lastCases with
    | last => simpa [taylorWilesDataSnoc] using And.intro hO hS
    | cast i => simpa [taylorWilesDataSnoc] using hQ.2 i
  · intro p hp hpp
    induction i using Fin.lastCases with
    | last => simpa [taylorWilesDataSnoc] using hPB p (hB₀ p hp hpp)
    | cast i => simpa [taylorWilesDataSnoc] using hoff i p hp hpp
  · induction i using Fin.lastCases with
    | last => simpa [taylorWilesDataSnoc] using And.intro hp1 hp2
    | cast i =>
      have := hP i
      simpa [taylorWilesDataSnoc, Function.update_of_ne (hne i)] using this
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    exact hne i rfl

end DerivedPatching.AdjointTraceZeroCM
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module PolarisedDeformation PolarisedDeformation.th1

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DerivedPatching.AdjointTraceZeroCM
variable {l : ℕ} [hl : Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}

def dl (D : AdjointTraceZero₂ E F ρb) : sl2 D.k →ₗ[D.k] (Gal F → sl2 D.k) where
  toFun X g := D.a' g X - X
  map_add' X Y := funext fun g => by simp only [map_add, Pi.add_apply]; abel
  map_smul' c X := funext fun g => by simp [smul_sub]

lemma mem_snoc {m : ℕ} {Q : TaylorWilesData F E m} {P P' : Ideal Zb} {w w' : TameTaylorWilesSystems.Pl F} {α β α' β' : OE E} :
    P ∈ Finset.univ.image (taylorWilesDataSnoc Q P' w w' α β α' β').P ↔ P ∈ Finset.univ.image Q.P ∨ P = P' := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', taylorWilesDataSnoc, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro (h | h)
    · exact .inl h
    · exact .inr h.symm
  · rintro (h | h)
    · exact .inl h
    · exact .inr h.symm

variable (D : AdjointTraceZero₂ E F ρb) (hR : Rsi F T E ρb) (hE : D.HasEnormousImage) (N : ℕ) (B : Finset ℕ)
include hR hE

theorem claim (hfin : Module.Finite D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T ∅ fun _ => 0))) (m : ℕ) :
    ∃ (Q : TaylorWilesData F E m) (e : Ideal Zb → sl2 D.k), Q.In T ρb N ∧ (∀ i, Off B (Q.P i)) ∧ D.Prj Q.P e ∧
      (finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T (Finset.univ.image Q.P) fun P => D.B (e P))) ≤ 3 ∨
        finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T (Finset.univ.image Q.P) fun P => D.B (e P))) + m ≤
          finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T ∅ fun _ => 0))) := by
  set V0 := Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T ∅ fun _ => 0)
  haveI : Module.Finite D.k V0 := hfin
  have hV : ∀ (Q' : Finset (Ideal Zb)) (u : Ideal Zb → sl2 D.k →ₗ[D.k] D.k), Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T Q' u) ≤ V0 :=
    fun Q' u => Submodule.span_mono (df3.ZD_subset_of_subset (Finset.empty_subset _) (fun _ h => absurd h (Finset.notMem_empty _)))
  obtain ⟨s, hs⟩ := exists_complexConjugation₃ hR.cm
  induction m with
  | zero =>
    refine ⟨⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩, fun _ => 0,
      ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun x => x.elim (·.elim0) (·.elim0), fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0, Or.inr ?_⟩
    rw [add_zero]; exact Submodule.finrank_mono (hV _ _)
  | succ m ih =>
    obtain ⟨Q, e, hQ, hoff, hP, hd⟩ := ih
    let Bc := B.filter Nat.Prime ∪ (T ∪ Finset.univ.image Q.P).image df3.pr
    have hB : ∀ p ∈ Bc, p.Prime := fun p hp => by
      rcases Finset.mem_union.1 hp with h | h
      · exact (Finset.mem_filter.1 h).2
      · obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 h; exact df3.prime_pr P
    have hBm : ∀ P ∈ T ∪ Finset.univ.image Q.P, df3.pr P ∈ Bc := fun P hP =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP)
    have hBT : ∀ P ∈ T, df3.pr P ∈ Bc := fun P hP => hBm P (Finset.mem_union_left _ hP)
    have hBQ : ∀ i, df3.pr (Q.P i) ∈ Bc := fun i =>
      hBm _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hB0 : ∀ p ∈ B, p.Prime → p ∈ Bc := fun p hp hpp => Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, hpp⟩)
    haveI := Submodule.finiteDimensional_of_le (hV (Finset.univ.image Q.P) fun P => D.B (e P))
    have hmono : ∀ {P' : Ideal Zb} {w w' α β α' β' ev}, P' ∉ Finset.univ.image Q.P →
        Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T (Finset.univ.image (taylorWilesDataSnoc Q P' w w' α β α' β').P)
          fun P => D.B (Function.update e P' ev P)) ≤
        Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T (Finset.univ.image Q.P) fun P => D.B (e P)) := fun {P' _ _ _ _ _ _ _} hn =>
      Submodule.span_mono (df3.ZD_subset_of_subset (fun P hP => mem_snoc.2 (Or.inl hP))
        (fun P hP => by rw [Function.update_of_ne (fun h : P = P' => hn (h ▸ hP))]))
    by_cases hs3 : finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T (Finset.univ.image Q.P) fun P => D.B (e P))) ≤ 3
    · obtain ⟨σ, hσ, d1, d2⟩ := (hE (N + 2) s hs).1
      obtain ⟨P', φ', w, w', α, β, α', β', hpl, -, -⟩ := place D hR hs N hσ d1 d2 ⊥ Bc hB hBT
      obtain ⟨hQ', ho', hP', hn⟩ := taylorWilesDataSnoc_spec D hR Q e hQ hoff hP hpl hBQ hBT hB0
      exact ⟨_, _, hQ', ho', hP', Or.inl ((Submodule.finrank_mono (hmono hn)).trans hs3)⟩
    have h2 := hd.resolve_left hs3
    obtain ⟨c, hcz, hnc⟩ : ∃ c ∈ GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T (Finset.univ.image Q.P) (fun P => D.B (e P)),
        ¬ ∃ m, ∀ g : Gal F, c g = D.a' g m - m := by
      by_contra hcon
      push Not at hcon
      have hle : Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T (Finset.univ.image Q.P) fun P => D.B (e P)) ≤ LinearMap.range (dl D) :=
        Submodule.span_le.2 fun c hc => by
          obtain ⟨m, hm⟩ := hcon c hc
          exact ⟨m, funext fun g => (hm g).symm⟩
      exact hs3 ((Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le _).trans finrank_sl.le))
    obtain ⟨σ, hσc, d1, d2, htr⟩ := (hE (N + 2) s hs).2 c hcz.1 hnc
    obtain ⟨Nc, hNc, hcN⟩ := hcz.1.2
    haveI := hNc
    obtain ⟨P', φ', w, w', α, β, α', β', hpl, hfr, hσφ⟩ := place D hR hs N ⟨σ.2, hσc⟩ d1 d2 Nc Bc hB hBT
    obtain ⟨hQ', ho', hP', hn⟩ := taylorWilesDataSnoc_spec D hR Q e hQ hoff hP hpl hBQ hBT hB0
    refine ⟨_, _, hQ', ho', hP', Or.inr ?_⟩
    have hcφ : c ⟨φ', hfr.1⟩ = c σ := by
      have h1 : (⟨φ', hfr.1⟩ : Gal F) = σ * ⟨(σ : G)⁻¹ * φ', (Gal F).mul_mem ((Gal F).inv_mem σ.2) hfr.1⟩ :=
        Subtype.ext (by simp)
      rw [h1, hcz.1.1, hcN ⟨(σ : G)⁻¹ * φ', (Gal F).mul_mem ((Gal F).inv_mem σ.2) hfr.1⟩ hσφ, map_zero, add_zero]
    have hlt : Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T (Finset.univ.image (taylorWilesDataSnoc Q P' w w' α β α' β').P)
          fun P => D.B (Function.update e P' (evE (two_k D hR) (D.ρ σ)) P)) <
        Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T (Finset.univ.image Q.P) fun P => D.B (e P)) := by
      refine lt_of_le_of_ne (hmono hn) fun heq => ?_
      have hc : c ∈ Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T (Finset.univ.image Q.P) fun P => D.B (e P)) :=
        Submodule.subset_span hcz
      rw [← heq] at hc
      let f : (Gal F → sl2 D.k) →ₗ[D.k] D.k :=
        D.B (evE (two_k D hR) (D.ρ σ)) ∘ₗ LinearMap.proj (R := D.k) (φ := fun _ : Gal F => sl2 D.k) ⟨φ', hfr.1⟩
      have hle : Submodule.span D.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F D.a' T (Finset.univ.image (taylorWilesDataSnoc Q P' w w' α β α' β').P)
          fun P => D.B (Function.update e P' (evE (two_k D hR) (D.ρ σ)) P)) ≤ LinearMap.ker f := by
        refine Submodule.span_le.2 fun c' hc' => ?_
        have := hc'.2.2 P' (mem_snoc.2 (Or.inr rfl)) ⟨φ', hfr.1⟩ hfr
        simpa [f, Function.update_self] using this
      have h0 : D.B (evE (two_k D hR) (D.ρ σ)) (c ⟨φ', hfr.1⟩) = 0 := by simpa [f] using hle hc
      apply htr
      rw [hcφ, D.B_eq] at h0
      have e1 : (evE (two_k D hR) (D.ρ σ)).1 = (D.ρ σ).val - ((D.ρ σ).val.trace / 2) • 1 := rfl
      rw [e1, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, mem_sl.1 (c σ).2,
        smul_zero, sub_zero] at h0
      exact h0
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega

end DerivedPatching.AdjointTraceZeroCM

namespace DerivedPatching.G
open AdjointTraceZeroCM in
theorem adjoint_data_exists : AdEx := fun _ _ _ _ _ _ hR =>
  ⟨nonemptyZ hR, fun D => ⟨galoisCohomologySetupCM_adjoint D hR, finrank_sl, fun q N Q hQ => tw_clause D hR q N Q hQ⟩⟩
open AdjointTraceZeroCM in
theorem exists_taylorWiles_place : TaylorWilesDataExist₄ := fun _ _ _ _ _ _ D q N B hR hE hfin hq => by
  obtain ⟨Q, e, hQ, ho, hP, hd⟩ := claim D hR hE N B hfin q
  refine ⟨Q, e, hQ, ho, hP, ?_⟩
  rcases hd with h | h
  · exact h
  · omega
end DerivedPatching.G
end
end
