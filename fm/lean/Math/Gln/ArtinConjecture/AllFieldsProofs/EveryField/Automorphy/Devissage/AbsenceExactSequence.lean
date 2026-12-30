import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.AbsenceShortExact
open ArtinAllFields.Ch ArtinAllFieldsProofs.EfAuto.CohomologyComparison

variable {R Γ I A : Type} [CommRing R] [AddCommGroup A] [Module R A]

def proj (Φ : Sys R Γ I A) (n : ℤ) : Φ.Ch →ₗ[R] Φ.Ch := Φ.scale fun i => if i = n then 1 else 0

theorem of_deg (Φ : Sys R Γ I A) (s : List I) (a : A) : Φ.of s a ∈ DifferentialGrading.X (M := Φ.Ch) ((s.length : ℤ) - 1) :=
  Sys.of_mem (Φ := Φ) (s := s) (a := a) (by omega)

theorem proj_of (Φ : Sys R Γ I A) (n : ℤ) (s : List I) (a : A) :
    proj Φ n (Φ.of s a) = (if (s.length : ℤ) - 1 = n then 1 else 0 : R) • Φ.of s a :=
  Sys.scale_apply _ (of_deg Φ s a)

theorem proj_mem (Φ : Sys R Γ I A) (n : ℤ) (x : Φ.Ch) : proj Φ n x ∈ DifferentialGrading.X (M := Φ.Ch) n := by
  induction x using Sys.Ch.ind with
  | of s a _ =>
    rw [proj_of]
    split_ifs with e
    · rw [one_smul]; exact e ▸ of_deg Φ s a
    · rw [zero_smul]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem proj_self (Φ : Sys R Γ I A) {n : ℤ} {x : Φ.Ch} (hx : x ∈ DifferentialGrading.X (M := Φ.Ch) n) : proj Φ n x = x := by
  unfold proj
  rw [Sys.scale_apply _ hx]
  simp

theorem map_proj {Φ Ψ : Sys R Γ I A} (hm : Φ.IsMap Ψ id id id) (n : ℤ) (x : Φ.Ch) :
    Φ.map Ψ id id (proj Φ n x) = proj Ψ n (Φ.map Ψ id id x) := by
  induction x using Sys.Ch.ind with
  | of s a ha =>
    rw [proj_of, map_smul, hm.map_of ha, proj_of]
    simp
  | add x y hx hy => simp only [map_add, hx, hy]

variable [Group Γ]

theorem d_proj {Φ : Sys R Γ I A} (v : Φ.Valid) (n : ℤ) (x : Φ.Ch) : d (proj Φ n x) = proj Φ (n - 1) (d x) := by
  induction x using Sys.Ch.ind with
  | of s a _ =>
    have hd := v.isDifferentialGraded₂.d_mem (of_deg Φ s a)
    rw [proj_of, Sys.d_smul]
    unfold proj
    rw [Sys.scale_apply _ hd]
    rcases eq_or_ne ((s.length : ℤ) - 1) n with e | e
    · have e' : (s.length : ℤ) - 1 - 1 = n - 1 := by omega
      simp [e]
    · have e' : (s.length : ℤ) - 1 - 1 ≠ n - 1 := fun k => e (by omega)
      simp [e, e']
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Group Γ] in
theorem act_ι (Φ : Sys R Γ I A) {ι : Type} (h : ι → A → A) (j : ι) :
    act Φ h (FreeAlgebra.ι R j) = Φ.map Φ id (h j) := by
  unfold act
  exact FreeAlgebra.lift_ι_apply _ _

theorem act_deg {Φ : Sys R Γ I A} (v : Φ.Valid) {ι : Type} {h : ι → A → A} (hs : HStable Φ h)
    (T : FreeAlgebra R ι) : ∀ {n : ℤ} {x : Φ.Ch}, x ∈ DifferentialGrading.X (M := Φ.Ch) n → act Φ h T x ∈ DifferentialGrading.X (M := Φ.Ch) n := by
  refine FreeAlgebra.induction R ι (motive := fun T => ∀ {n : ℤ} {x : Φ.Ch}, x ∈ DifferentialGrading.X (M := Φ.Ch) n →
    act Φ h T x ∈ DifferentialGrading.X (M := Φ.Ch) n) ?_ ?_ ?_ ?_ T
  · intro r n x hx
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact v.isDifferentialGraded₂.smul_mem r hx
  · intro j n x hx
    rw [act_ι]
    have k := ((hs j).isHom v v).deg hx
    rwa [add_zero] at k
  · intro a b ha hb n x hx
    rw [map_mul]
    exact ha (hb hx)
  · intro a b ha hb n x hx
    rw [map_add, LinearMap.add_apply]
    exact add_mem (ha hx) (hb hx)

theorem act_d {Φ : Sys R Γ I A} (v : Φ.Valid) {ι : Type} {h : ι → A → A} (hs : HStable Φ h)
    (T : FreeAlgebra R ι) : ∀ x : Φ.Ch, d (act Φ h T x) = act Φ h T (d x) := by
  refine FreeAlgebra.induction R ι (motive := fun T => ∀ x : Φ.Ch, d (act Φ h T x) = act Φ h T (d x)) ?_ ?_ ?_ ?_ T
  · intro r x
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply, Sys.d_smul]
  · intro j x
    rw [act_ι]
    exact ((hs j).isHom v v).comm x
  · intro a b ha hb x
    rw [map_mul]
    change d (act Φ h a (act Φ h b x)) = act Φ h a (act Φ h b (d x))
    rw [ha, hb]
  · intro a b ha hb x
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]

omit [Group Γ] in
theorem map_act {Φ Ψ : Sys R Γ I A} (hm : Φ.IsMap Ψ id id id) {ι : Type} {h : ι → A → A}
    (hΦ : HStable Φ h) (hΨ : HStable Ψ h) (T : FreeAlgebra R ι) :
    ∀ x : Φ.Ch, Φ.map Ψ id id (act Φ h T x) = act Ψ h T (Φ.map Ψ id id x) := by
  refine FreeAlgebra.induction R ι (motive := fun T => ∀ x : Φ.Ch, Φ.map Ψ id id (act Φ h T x) = act Ψ h T (Φ.map Ψ id id x))
    ?_ ?_ ?_ ?_ T
  · intro r x
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
  · intro j x
    rw [act_ι, act_ι]
    induction x using Sys.Ch.ind with
    | of s a ha =>
      by_cases e : s = []
      · subst e
        simp
      have hb : a ∈ Ψ.sub s := by simpa using hm.sub s e a ha
      have hh : h j a ∈ Φ.sub s := by simpa using (hΦ j).sub s e a ha
      rw [(hΦ j).map_of ha, hm.map_of ha]
      simp only [List.map_id, id_eq]
      rw [hm.map_of hh, (hΨ j).map_of hb]
      simp
    | add x y hx hy => simp only [map_add, hx, hy]
  · intro a b ha hb x
    rw [map_mul, map_mul]
    change Φ.map Ψ id id (act Φ h a (act Φ h b x)) = act Ψ h a (act Ψ h b (Φ.map Ψ id id x))
    rw [ha, hb]
  · intro a b ha hb x
    rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, LinearMap.add_apply]

end ArtinAllFieldsProofs.EfAuto.AbsenceShortExact

open ArtinAllFields.Ch ArtinAllFieldsProofs.EfAuto.CohomologyComparison ArtinAllFieldsProofs.EfAuto.AbsenceShortExact in
theorem ArtinAllFieldsProofs.EfAuto.absentSES_holds : ArtinAllFieldsProofs.EfAuto.CohomologyComparison.AbsentSES := by
  intro R Γ I A _ _ _ _ _ Φa Φb Φc ι h θ va vb vc fab fbc ha hb hc inj surj ex absA absB n
  obtain ⟨Ta, θa, ka⟩ := absA (n - 1)
  obtain ⟨Tb, θb, kb⟩ := absB n
  refine ⟨Tb * Ta, by rw [map_mul]; exact mul_ne_zero θb θa, ?_⟩
  intro z hz dz
  have hgf : ∀ x, Φb.map Φc id id (Φa.map Φb id id x) = 0 := fun x =>
    LinearMap.mem_ker.1 (ex ▸ LinearMap.mem_range_self _ x)
  obtain ⟨y0, hy0⟩ := surj z
  have hgy : Φb.map Φc id id (proj Φb n y0) = z := by rw [map_proj fbc, hy0, proj_self _ hz]
  have hy : proj Φb n y0 ∈ DifferentialGrading.X (M := Φb.Ch) n := proj_mem _ _ _
  have hdy : d (proj Φb n y0) ∈ LinearMap.range (Φa.map Φb id id) := by
    rw [ex, LinearMap.mem_ker, ← (fbc.isHom vb vc).comm, hgy, dz]
  obtain ⟨a0, ha0⟩ := hdy
  have hfa : Φa.map Φb id id (proj Φa (n - 1) a0) = d (proj Φb n y0) := by
    rw [map_proj fab, ha0, proj_self _ (vb.isDifferentialGraded₂.d_mem hy)]
  have hda : d (proj Φa (n - 1) a0) = 0 := by
    apply inj
    rw [map_zero, ← (fab.isHom va vb).comm, hfa, vb.isDifferentialGraded₂.dd]
  obtain ⟨a', ha'⟩ := ka _ (proj_mem _ _ _) hda
  have hdw0 : d (act Φb h Ta (proj Φb n y0) - Φa.map Φb id id a') = 0 := by
    rw [map_sub, act_d vb hb, ← hfa, ← map_act fab ha hb, ha', (fab.isHom va vb).comm, sub_self]
  have hdw : d (proj Φb n (act Φb h Ta (proj Φb n y0) - Φa.map Φb id id a')) = 0 := by
    rw [d_proj vb, hdw0, map_zero]
  obtain ⟨v, hv⟩ := kb _ (proj_mem _ _ _) hdw
  refine ⟨Φb.map Φc id id v, ?_⟩
  rw [(fbc.isHom vb vc).comm, ← hv, map_act fbc hb hc, map_proj fbc, map_sub, map_act fbc hb hc, hgy, hgf,
    sub_zero, proj_self _ (act_deg vc hc Ta hz), map_mul]
  rfl
