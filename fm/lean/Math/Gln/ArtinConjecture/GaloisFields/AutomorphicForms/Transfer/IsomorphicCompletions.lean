import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.TwistComparison
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinGaloisProofs.DegreeOneInductionRestriction
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

section loc
variable {x y : LocalCorrespondence.LF} {n : ℕ}

theorem isRes_congr (e : LocalCorrespondence.Ext x y) {V V' : WD x n} {U : WD y n} (h : V.Iso V')
    (hU : WD.IsRes e V U) : WD.IsRes e V' U := by
  obtain ⟨Z, hN, hρ⟩ := h
  obtain ⟨X, hXN, hXρ⟩ := hU
  refine ⟨X * Z⁻¹, ?_, fun w' w hi => ?_⟩
  · have h1 : (Z⁻¹ : GL (Fin n) ℂ).val * V'.N = V.N * (Z⁻¹ : GL (Fin n) ℂ).val := by
      calc (Z⁻¹ : GL (Fin n) ℂ).val * V'.N
          = (Z⁻¹ : GL (Fin n) ℂ).val * (V'.N * Z.val) * (Z⁻¹ : GL (Fin n) ℂ).val := by simp [mul_assoc]
        _ = (Z⁻¹ : GL (Fin n) ℂ).val * Z.val * V.N * (Z⁻¹ : GL (Fin n) ℂ).val := by rw [hN]; simp only [mul_assoc]
        _ = _ := by simp
    rw [Units.val_mul, ← mul_assoc, hXN, mul_assoc, ← h1, mul_assoc]
  · have h1 : (Z⁻¹ : GL (Fin n) ℂ).val * V'.ρ w = V.ρ w * (Z⁻¹ : GL (Fin n) ℂ).val := by
      calc (Z⁻¹ : GL (Fin n) ℂ).val * V'.ρ w
          = (Z⁻¹ : GL (Fin n) ℂ).val * (V'.ρ w * Z.val) * (Z⁻¹ : GL (Fin n) ℂ).val := by simp [mul_assoc]
        _ = (Z⁻¹ : GL (Fin n) ℂ).val * Z.val * V.ρ w * (Z⁻¹ : GL (Fin n) ℂ).val := by rw [hρ]; simp only [mul_assoc]
        _ = _ := by simp
    rw [Units.val_mul, ← mul_assoc, hXρ w' w hi, mul_assoc, ← h1, mul_assoc]

theorem isInd_of_isRes {ι : Type} [Fintype ι] [Unique ι] {z : ι → LocalCorrespondence.LF} (e : ∀ i, LocalCorrespondence.Ext x (z i))
    (hd : (e default).deg = 1) {V : WD x n} (U : ∀ i, WD (z i) n) (h : WD.IsRes (e default) V (U default)) :
    WD.IsInd e U V := by
  obtain ⟨X, hN, hρ⟩ := h
  have conj : ∀ A B : Matrix (Fin n) (Fin n) ℂ, A * X.val = X.val * B →
      B * (X⁻¹ : GL (Fin n) ℂ).val = (X⁻¹ : GL (Fin n) ℂ).val * A := fun A B hh => by
    calc B * (X⁻¹ : GL (Fin n) ℂ).val
        = (X⁻¹ : GL (Fin n) ℂ).val * (X.val * B) * (X⁻¹ : GL (Fin n) ℂ).val := by simp [← mul_assoc]
      _ = (X⁻¹ : GL (Fin n) ℂ).val * (A * X.val) * (X⁻¹ : GL (Fin n) ℂ).val := by rw [hh]
      _ = _ := by simp [mul_assoc]
  refine ⟨by rw [Fintype.sum_unique, hd, one_mul], fun _ => (X⁻¹ : GL (Fin n) ℂ).val, ?_, fun i => ?_⟩
  · refine eq_top_iff.2 fun c _ => Submodule.mem_iSup_of_mem default (Submodule.mem_iSup_of_mem 1 ⟨X.val.mulVec c, ?_⟩)
    simp [Matrix.mulVec_mulVec]
  · obtain rfl : i = default := Subsingleton.elim _ _
    exact ⟨conj _ _ hN, fun w' w hi => conj _ _ (hρ w' w hi)⟩

theorem isSum_res (e : LocalCorrespondence.Ext x y) (hex : ∀ w' : y.W, ∃ w, e.Im w' w) {ι : Type} [Fintype ι] {d : ι → ℕ}
    {V : ∀ i, WD x (d i)} {U : WD x n} {V' : ∀ i, WD y (d i)} {U' : WD y n} {s : ι → ℂ} (hs : ∀ i, s i = 0)
    (h : WD.IsSum V s U) (hV : ∀ i, WD.IsRes e (V i) (V' i)) (hU : WD.IsRes e U U') : WD.IsSum V' s U' := by
  obtain ⟨hn, j, hj, hj'⟩ := h
  obtain ⟨X, hXN, hXρ⟩ := hU
  choose Xi hiN hiρ using hV
  have tr : ∀ (i : ι) (A' : Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
      (B' B : Matrix (Fin (d i)) (Fin (d i)) ℂ), A' * X.val = X.val * A → B' * (Xi i).val = (Xi i).val * B →
      A * j i = j i * B →
      A' * (X.val * j i * ((Xi i)⁻¹ : GL _ ℂ).val) = X.val * j i * ((Xi i)⁻¹ : GL _ ℂ).val * B' := by
    intro i A' A B' B h1 h2 h3
    have h4 : B * ((Xi i)⁻¹ : GL _ ℂ).val = ((Xi i)⁻¹ : GL _ ℂ).val * B' := by
      calc B * ((Xi i)⁻¹ : GL _ ℂ).val
          = ((Xi i)⁻¹ : GL _ ℂ).val * ((Xi i).val * B) * ((Xi i)⁻¹ : GL _ ℂ).val := by simp [← Matrix.mul_assoc]
        _ = ((Xi i)⁻¹ : GL _ ℂ).val * (B' * (Xi i).val) * ((Xi i)⁻¹ : GL _ ℂ).val := by rw [h2]
        _ = _ := by simp [Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc]
    rw [h1, Matrix.mul_assoc X.val A, h3]
    simp only [Matrix.mul_assoc]
    rw [h4]
  refine ⟨hn, fun i => X.val * j i * ((Xi i)⁻¹ : GL _ ℂ).val, ?_, fun i => ⟨?_, fun w' => ?_⟩⟩
  · refine eq_top_iff.2 fun c _ => ?_
    have hm : ∀ a ∈ (⊤ : Submodule ℂ (Fin n → ℂ)),
        X.val.mulVec a ∈ ⨆ i, LinearMap.range (X.val * j i * ((Xi i)⁻¹ : GL _ ℂ).val).mulVecLin := by
      rw [← hj]
      intro a ha
      induction ha using Submodule.iSup_induction' with
      | mem i a ha =>
        obtain ⟨b, rfl⟩ := ha
        refine Submodule.mem_iSup_of_mem i ⟨(Xi i).val.mulVec b, ?_⟩
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      | zero => simp
      | add a b _ _ ha hb => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ ha hb
    have := hm ((X⁻¹ : GL (Fin n) ℂ).val.mulVec c) Submodule.mem_top
    simpa [Matrix.mulVec_mulVec] using this
  · exact tr i _ _ _ _ hXN (hiN i) (hj' i).1
  · obtain ⟨w, hw⟩ := hex w'
    have h3 := (hj' i).2 w
    have h0 : ∀ (z : LocalCorrespondence.LF) (u : z.W), LocalCorrespondence.LF.nrm (0 : ℂ) u = 1 := fun z u => by simp [LocalCorrespondence.LF.nrm]
    rw [hs i, h0, one_smul] at h3
    rw [hs i, h0, one_smul]
    exact tr i _ _ _ _ (hXρ w' w hw) (hiρ i w' w hw) h3

theorem iso_of_isRes_refl {V U : WD x n}
    (h : WD.IsRes (⟨RingHom.id _, continuous_id, RingEquiv.refl _, fun _ => rfl⟩ : LocalCorrespondence.Ext x x) V U) : V.Iso U := by
  obtain ⟨X, hN, hρ⟩ := h
  exact ⟨X, hN, fun w => hρ w w fun _ => rfl⟩

end loc

section places
variable {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B] [Algebra B A]

theorem under_under (h : ∀ a : A, algebraMap B A (algebraMap A B a) = a) (v : RamanujanSelberg.Pl A) :
    (v.under (𝓞 B)).under (𝓞 A) = v := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  show algebraMap (𝓞 B) (𝓞 A) (algebraMap (𝓞 A) (𝓞 B) x) ∈ v.asIdeal ↔ _
  rw [show algebraMap (𝓞 B) (𝓞 A) (algebraMap (𝓞 A) (𝓞 B) x) = x from RingOfIntegers.ext (h x)]

theorem comap_comap (h : ∀ a : A, algebraMap B A (algebraMap A B a) = a) (v : InfinitePlace A) :
    (v.comap (algebraMap B A)).comap (algebraMap A B) = v := by
  refine Subtype.ext (AbsoluteValue.ext fun a => ?_)
  show v (algebraMap B A (algebraMap A B a)) = v a
  rw [h]

theorem isReal_comap (h : ∀ a : A, algebraMap B A (algebraMap A B a) = a)
    (h' : ∀ b : B, algebraMap A B (algebraMap B A b) = b) (w : InfinitePlace B) :
    (w.comap (algebraMap A B)).IsReal ↔ w.IsReal :=
  InfinitePlace.isReal_comap_iff (RingEquiv.ofRingHom (algebraMap A B) (algebraMap B A)
    (RingHom.ext h') (RingHom.ext h))

omit [Algebra B A] in
theorem orient_orient (v : InfinitePlace A) (w : InfinitePlace B) (P : Multiset (ℤ × ℂ)) :
    orient v w (orient v w P) = P := by
  unfold orient
  split_ifs <;> simp [Multiset.map_map]

omit [Algebra A B] [Algebra B A] in
theorem coe_dense (v : RamanujanSelberg.Pl A) : DenseRange (algebraMap A (lf v).K) :=
  HeightOneSpectrum.denseRange_algebraMap A v

theorem deg_one (hsan : LocalCorrespondence.LocalDataNonempty) (h : ∀ a : A, algebraMap B A (algebraMap A B a) = a)
    (h' : ∀ b : B, algebraMap A B (algebraMap B A b) = b) {v : RamanujanSelberg.Pl A} {w : RamanujanSelberg.Pl B} (hv : w.under (𝓞 A) = v)
    (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : e.Over) : e.deg = 1 := by
  have hw : v.under (𝓞 B) = w := by rw [← hv]; exact under_under h' w
  subst hw
  obtain ⟨e', he'⟩ := hsan.2.2 B A v
  have hs : Function.Surjective e.f := by
    intro c
    refine ⟨e'.f c, ?_⟩
    have := congrFun ((coe_dense (v.under (𝓞 B))).equalizer (e.cont.comp e'.cont) continuous_id (funext fun b => ?_)) c
    · exact this
    · show e.f (e'.f (algebraMap B (lf (v.under (𝓞 B))).K b)) = algebraMap B (lf (v.under (𝓞 B))).K b
      rw [he' b, he, h']
  letI := e.f.toAlgebra
  show Module.finrank (lf v).K (lf (v.under (𝓞 B))).K = 1
  exact finrank_eq_one 1 one_ne_zero fun c => (hs c).imp fun d hd => by rw [Algebra.smul_def, mul_one]; exact hd

end places

end ArtinGaloisProofs.DegreeOneInductionRestriction
