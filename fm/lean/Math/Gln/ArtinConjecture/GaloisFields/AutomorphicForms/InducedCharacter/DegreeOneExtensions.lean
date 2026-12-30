import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.InducedCharacterStatements
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducedCharacterIsobaricSum
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

theorem nrm_zero {x : LocalCorrespondence.LF} (w : x.W) : LocalCorrespondence.LF.nrm 0 w = 1 := by simp [LocalCorrespondence.LF.nrm]

theorem nrm_ne {x : LocalCorrespondence.LF} (s : ℂ) (w : x.W) : LocalCorrespondence.LF.nrm s w ≠ 0 := by
  have hq : (x.q : ℂ) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero]
    exact fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  simp [LocalCorrespondence.LF.nrm, Complex.cpow_eq_zero_iff, hq]

theorem tr_conj {n : ℕ} {A B X : Matrix (Fin n) (Fin n) ℂ} (hX : IsUnit X) (h : A * X = X * B) : A.trace = B.trace := by
  obtain ⟨u, rfl⟩ := hX
  rw [← Matrix.trace_units_conj u B, ← h, Units.mul_inv_cancel_right]

section one
variable {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y)

theorem f_surj (hd : e.deg = 1) : Function.Surjective e.f := fun a => by
  letI := e.f.toAlgebra
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : y.K) one_ne_zero).1 hd a
  exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]; rfl⟩

theorem im_surj (hd : e.deg = 1) (hq : y.q = x.q) (w : x.W) : ∃ w' : y.W, e.Im w' w := by
  have hs := f_surj e hd
  let c : (x.Kb ≃ₐ[x.K] x.Kb) →* (y.Kb ≃ₐ[y.K] y.Kb) :=
    { toFun := fun σ => AlgEquiv.ofRingEquiv (f := e.b.symm.trans (σ.toRingEquiv.trans e.b)) fun a => by
        obtain ⟨a, rfl⟩ := hs a
        show e.b (σ (e.b.symm (algebraMap y.K y.Kb (e.f a)))) = _
        rw [← e.comm, RingEquiv.symm_apply_apply, AlgEquiv.commutes, e.comm]
      map_one' := AlgEquiv.ext fun z => e.b.apply_symm_apply z
      map_mul' := fun σ τ => AlgEquiv.ext fun z => by
        show e.b (σ (τ (e.b.symm z))) = e.b (σ (e.b.symm (e.b (τ (e.b.symm z)))))
        rw [RingEquiv.symm_apply_apply] }
  let P := c.prodMap (MonoidHom.id (Multiplicative ℤ))
  have hP : x.W ≤ Subgroup.comap P y.W := by
    refine (Subgroup.closure_le _).2 ?_
    rintro ⟨σ, d⟩ ⟨h1, h2⟩
    refine Subgroup.subset_closure ⟨h1, fun ζ m hm hζ => ?_⟩
    show e.b (σ (e.b.symm ζ)) = ζ ^ y.q
    have hz : (e.b.symm ζ) ^ x.q ^ m = e.b.symm ζ := by
      rw [← map_pow, ← hq, hζ]
    rw [h2 _ m hm hz, map_pow, RingEquiv.apply_symm_apply, hq]
  refine ⟨⟨P w.1, hP w.2⟩, fun z => ?_⟩
  show e.b (w.1.1 z) = e.b (w.1.1 (e.b.symm (e.b z)))
  rw [RingEquiv.symm_apply_apply]

end one

theorem res_local {x y : LocalCorrespondence.LF} {n m : ℕ} (e : LocalCorrespondence.Ext x y) (V : WD x n) (U : WD y m) (h : n = m)
    (hR : WD.IsRes e (h ▸ V : WD x m) U) (w' : y.W) (w : x.W) (hw : e.Im w' w) : U.tr w' = V.tr w := by
  subst h
  obtain ⟨X, -, hX⟩ := hR
  exact tr_conj X.isUnit (hX w' w hw)

theorem ind_local {x y : LocalCorrespondence.LF} {n m : ℕ} (e : LocalCorrespondence.Ext x y) (hd : e.deg = 1) (hq : y.q = x.q) (V : WD y m) (U : WD x n)
    (hI : WD.IsInd (fun _ : Unit => e) (fun _ => V) U) (w' : y.W) (w : x.W) (hw : e.Im w' w) : U.tr w = V.tr w' := by
  obtain ⟨hn, j, hs, hj⟩ := hI
  have hnm : n = m := by simpa [hd] using hn
  subst hnm
  have hle : (⊤ : Submodule ℂ (Fin n → ℂ)) ≤ LinearMap.range (j ()).mulVecLin := by
    rw [← hs]
    refine iSup_le fun i => iSup_le fun a => ?_
    obtain ⟨b, hb⟩ := im_surj e hd hq a
    rw [(hj i).2 b a hb, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hu : IsUnit (j ()) := Matrix.mulVec_surjective_iff_isUnit.1
    fun z => hle (Submodule.mem_top : z ∈ ⊤)
  exact tr_conj hu ((hj ()).2 w' w hw)

theorem ind_N {x : LocalCorrespondence.LF} {n m : ℕ} {ι : Type} [Fintype ι] {y : ι → LocalCorrespondence.LF} {e : ∀ i, LocalCorrespondence.Ext x (y i)}
    {V : ∀ i, WD (y i) m} {U : WD x n} (hI : WD.IsInd e V U) (h : ∀ i, (V i).N = 0) : U.N = 0 := by
  obtain ⟨-, j, hs, hj⟩ := hI
  have h0 : ∀ i a, U.N * (U.ρ a * j i) = 0 := fun i a => by
    have e1 : U.ρ a * U.N * j i = 0 := by rw [Matrix.mul_assoc, (hj i).1, h i, Matrix.mul_zero, Matrix.mul_zero]
    rw [U.rel, Matrix.smul_mul, Matrix.mul_assoc] at e1
    exact (smul_eq_zero.1 e1).resolve_left (nrm_ne 1 a)
  have hk : (⊤ : Submodule ℂ (Fin n → ℂ)) ≤ LinearMap.ker U.N.mulVecLin := by
    rw [← hs]
    refine iSup_le fun i => iSup_le fun a => LinearMap.range_le_ker_iff.2 ?_
    rw [← Matrix.mulVecLin_mul, h0, Matrix.mulVecLin_zero]
  refine Matrix.toLin'.injective ?_
  rw [map_zero]
  exact LinearMap.ext fun z => hk (Submodule.mem_top : z ∈ ⊤)

section fields
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem over_one (hD : ArtinGalois.AbelianUnramifiedComparison.Deg) (h1 : Module.finrank F K = 1) (w : RamanujanSelberg.Pl K) :
    ∃ e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w), e.Over ∧ e.deg = 1 ∧ (lf w).q = (lf (w.under (𝓞 F))).q ∧
      ∀ w' : RamanujanSelberg.Pl K, w'.under (𝓞 F) = w.under (𝓞 F) → w' = w := by
  obtain ⟨⟨e, he⟩, hall⟩ := hD F K w
  obtain ⟨hd, hq⟩ := hall e he
  have hs := ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) (w.under (𝓞 F))
  rw [h1] at hs
  have hp : ∀ x : RamanujanSelberg.Pl K, 0 < x.asIdeal.ramificationIdx (𝓞 F) * ArtinGaloisProofs.e_adj.fd F x := fun x =>
    Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (ArtinGaloisProofs.e_adj.fd_pos x)
  have hm : ∀ x : RamanujanSelberg.Pl K, x.under (𝓞 F) = w.under (𝓞 F) →
      x ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) (w.under (𝓞 F))).toFinset := fun x hx => (Set.Finite.mem_toFinset _).2 hx
  have hle := (Finset.single_le_sum (f := fun x : RamanujanSelberg.Pl K => x.asIdeal.ramificationIdx (𝓞 F) * ArtinGaloisProofs.e_adj.fd F x)
    (fun _ _ => Nat.zero_le _) (hm w rfl)).trans hs.le
  have he1 := Nat.eq_one_of_mul_eq_one_right (le_antisymm hle (hp w))
  have hf1 : w.asIdeal.inertiaDeg (𝓞 F) = 1 := Nat.eq_one_of_mul_eq_one_left (le_antisymm hle (hp w))
  refine ⟨e, he, by rw [hd, he1, hf1], by rw [hq, hf1, pow_one], fun w' hw' => by_contra fun hne => ?_⟩
  have h2 := Finset.add_le_sum (f := fun x : RamanujanSelberg.Pl K => x.asIdeal.ramificationIdx (𝓞 F) * ArtinGaloisProofs.e_adj.fd F x)
    (fun _ _ => Nat.zero_le _) (hm w' hw') (hm w rfl) hne
  have h3 := h2.trans hs.le
  have := hp w
  have := hp w'
  omega

theorem over_surj (h1 : Module.finrank F K = 1) (v : RamanujanSelberg.Pl F) : ∃ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v := by
  have hs := ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) v
  rw [h1] at hs
  rcases (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).toFinset.eq_empty_or_nonempty with h | ⟨w, hw⟩
  · rw [h] at hs
    simp at hs
  · exact ⟨w, (Set.Finite.mem_toFinset (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v)).1 hw⟩

theorem ind_tr (hD : ArtinGalois.AbelianUnramifiedComparison.Deg) (h1 : Module.finrank F K = 1) {φ' : Fam K} {φ : Fam F} (h : Ind φ' φ) (w : RamanujanSelberg.Pl K)
    (e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w)) (he : e.Over) (b : (lf w).W) (a : (lf (w.under (𝓞 F))).W) (hab : e.Im b a) :
    (φ.fin (w.under (𝓞 F))).tr a = (φ'.fin w).tr b := by
  obtain ⟨e', -, -, hq, hu⟩ := over_one hD h1 w
  obtain ⟨hd, -⟩ := (hD F K w).2 e he
  have hd' : e.deg = 1 := by
    obtain ⟨e'', he'', hd'', -, -⟩ := over_one hD h1 w
    rw [hd, ← ((hD F K w).2 e'' he'').1, hd'']
  let W : Unit ≃ {x : RamanujanSelberg.Pl K // x.under (𝓞 F) = w.under (𝓞 F)} :=
    ⟨fun _ => ⟨w, rfl⟩, fun _ => (), fun _ => rfl, fun x => Subtype.ext (hu x.1 x.2).symm⟩
  exact ind_local e hd' hq _ _ (h.1 (w.under (𝓞 F)) Unit W (fun _ => e) fun _ => he) b a hab

theorem res_tr {φ : Fam F} {φ' : Fam K} (h : Res φ φ') (w : RamanujanSelberg.Pl K)
    (e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w)) (he : e.Over) (b : (lf w).W) (a : (lf (w.under (𝓞 F))).W) (hab : e.Im b a) :
    (φ'.fin w).tr b = (φ.fin (w.under (𝓞 F))).tr a := by
  obtain ⟨hn, hf, -⟩ := h
  exact res_local e _ _ hn (hf w e he) b a hab

theorem ind_mono_N (hD : ArtinGalois.AbelianUnramifiedComparison.Deg) {φ' : Fam K} {φ : Fam F} (h : Ind φ' φ) (h0 : ∀ w, (φ'.fin w).N = 0) (v : RamanujanSelberg.Pl F) :
    (φ.fin v).N = 0 := by
  haveI : Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).fintype
  have ex : ∀ i : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}, ∃ e : LocalCorrespondence.Ext (lf v) (lf i.1), e.Over := fun ⟨w, hw⟩ => by
    subst hw
    exact (hD F K w).1
  choose e he using ex
  exact ind_N (h.1 v _ (Equiv.refl _) e he) fun i => h0 _

end fields
end ArtinGaloisProofs.InducedCharacterIsobaricSum
