import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.CyclicStep
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8T_tower
open ArtinGalois.Fam
open DworkFamily.St (Fld)

variable {K A C : Fld} [NumberField K] [NumberField A] [NumberField C] {n : ℕ}

def SameSatakeAE (φ ψ : RamanujanSelberg.G K n → ℂ) : Prop := ∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v φ a ↔ RamanujanSelberg.Sat v ψ a

theorem eventually_satake_pow_of_baseChange {φ : RamanujanSelberg.G A n → ℂ} {φ' : RamanujanSelberg.G C n → ℂ} (h : A ≤ C) (hb : IsCuspidalBaseChange₃ φ φ') :
    ∀ᶠ w : RamanujanSelberg.Pl C in cofinite, ∀ a, RamanujanSelberg.Sat (pu h w) φ a → RamanujanSelberg.Sat w φ' (a.map (· ^ dg h w)) := by
  filter_upwards [hb.2.2.2.2] with w hw a ha
  exact hw _ _ a (liesOverWithResidueDegree_pu h w) ha

theorem baseChange_of_eventually_satake_pow {φ : RamanujanSelberg.G A n → ℂ} {φ' : RamanujanSelberg.G C n → ℂ} (h : A ≤ C) (h1 : IsAlmostSphericalCuspForm φ) (h2 : IsAlmostSphericalCuspForm φ')
    (hev : ∀ᶠ w : RamanujanSelberg.Pl C in cofinite, ∀ a, RamanujanSelberg.Sat (pu h w) φ a → RamanujanSelberg.Sat w φ' (a.map (· ^ dg h w))) : IsCuspidalBaseChange₃ φ φ' := by
  refine ⟨h1.1, h2.1, h1.2, h2.2, ?_⟩
  filter_upwards [hev] with w hw v f a hov ha
  obtain ⟨rfl, rfl⟩ := ovDeg_eq h hov
  exact hw a ha

theorem cu_and_cu_of_baseChange {φ : RamanujanSelberg.G A n → ℂ} {φ' : RamanujanSelberg.G C n → ℂ} (hb : IsCuspidalBaseChange₃ φ φ') : IsAlmostSphericalCuspForm φ ∧ IsAlmostSphericalCuspForm φ' :=
  ⟨⟨hb.1, hb.2.2.1⟩, hb.2.1, hb.2.2.2.1⟩

theorem baseChange_trans₅ {φ : RamanujanSelberg.G K n → ℂ} {φ1 : RamanujanSelberg.G A n → ℂ} {φ2 : RamanujanSelberg.G C n → ℂ} (h : K ≤ A) (h' : A ≤ C)
    (hb : IsCuspidalBaseChange₃ φ φ1) (hb' : IsCuspidalBaseChange₃ φ1 φ2) : IsCuspidalBaseChange₃ φ φ2 := by
  refine baseChange_of_eventually_satake_pow (h.trans h') (cu_and_cu_of_baseChange hb).1 (cu_and_cu_of_baseChange hb').2 ?_
  filter_upwards [eventually_satake_pow_of_baseChange h' hb', under_ae h' (eventually_satake_pow_of_baseChange h hb)] with w h2 h1 a ha
  rw [← (pu_pu_and_dg_mul_dg h h' w).1] at ha
  have := h2 _ (h1 a ha)
  simp only [Multiset.map_map, Function.comp_def, ← pow_mul, (pu_pu_and_dg_mul_dg h h' w).2] at this
  exact this

theorem sameSatakeAE_of_baseChange {φ ψ : RamanujanSelberg.G K n → ℂ} (hb : IsCuspidalBaseChange₃ φ ψ) : SameSatakeAE φ ψ := by
  filter_upwards [eventually_satake_pow_of_baseChange le_rfl hb, hb.2.2.1] with w hw hs a
  have key : ∀ b, RamanujanSelberg.Sat w φ b → RamanujanSelberg.Sat w ψ b := fun b hb' => by
    have := hw b (by rwa [(placeUnder_refl_and_residueDegree_refl w).1])
    simpa [(placeUnder_refl_and_residueDegree_refl w).2] using this
  refine ⟨key a, fun ha => ?_⟩
  obtain ⟨b, hb'⟩ := hs
  rwa [ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hb.2.1.ne ha (key b hb')]

theorem sp_eq_of_sameSatakeAE {φ ψ : RamanujanSelberg.G K n → ℂ} (h : SameSatakeAE φ ψ) : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan ψ := by
  refine congrArg (Submodule.span ℂ) (Set.ext fun χ => ⟨?_, ?_⟩) <;> rintro ⟨hs, hc, hev⟩ <;>
    refine ⟨?_, hc, ?_⟩
  · filter_upwards [hs, h] with u ⟨a, h1⟩ h2
    exact ⟨a, (h2 a).1 h1⟩
  · filter_upwards [hev, h] with u h1 h2 a ha
    exact h1 a ((h2 a).2 ha)
  · filter_upwards [hs, h] with u ⟨a, h1⟩ h2
    exact ⟨a, (h2 a).2 h1⟩
  · filter_upwards [hev, h] with u h1 h2 a ha
    exact h1 a ((h2 a).1 ha)

theorem satakeAt_iff_of_sameSatakeAE {φ ψ : RamanujanSelberg.G K n → ℂ} (h : SameSatakeAE φ ψ) (w : RamanujanSelberg.Pl K) (a : Multiset ℂ) :
    SatAt w φ a ↔ SatAt w ψ a := by
  simp only [SatAt, sp_eq_of_sameSatakeAE h]

theorem embeddingParameter_iff_of_sameSatakeAE {φ ψ : RamanujanSelberg.G K n → ℂ} (h : SameSatakeAE φ ψ) (e : K →+* ℂ) (P : Multiset (ℤ × ℂ)) :
    HasEmbeddingParameter e φ P ↔ HasEmbeddingParameter e ψ P := by
  simp only [HasEmbeddingParameter, ArtinGalois.Aut.HasComplexLocalParameter, sp_eq_of_sameSatakeAE h]

theorem localParameter_of_sameSatakeAE {φ ψ : RamanujanSelberg.G K n → ℂ} (h : SameSatakeAE φ ψ) (hs : ArtinGalois.Aut.Sph ψ) {r}
    {w : RamanujanSelberg.Pl K} {V : LocalCorrespondence.WD (LocalCorrespondence.lf w) n} (hV : ArtinGalois.Aut.HasFiniteLocalParameter r w φ V) :
    ArtinGalois.Aut.HasFiniteLocalParameter r w ψ V := by
  obtain ⟨σ, ⟨-, T, hT, hi, hy⟩, hiso⟩ := hV
  refine ⟨σ, ⟨hs, T, hT, hi, fun y h0 => ⟨(hy y h0).1, ?_⟩⟩, hiso⟩
  filter_upwards [(hy y h0).2, h] with u h1 h2 a ha
  exact h1 a ((h2 a).2 ha)

def IsWeakIsobaricBaseChange (h : K ≤ A) (φ : RamanujanSelberg.G K n → ℂ) (S : RamanujanSelberg.RealIsobaricSum A) : Prop :=
  S.Unitary ∧ S.rank = n ∧ (∀ i, ArtinGalois.Aut.Sph (S.f i).φ) ∧
    ∀ᶠ w : RamanujanSelberg.Pl A in cofinite, ∀ a, RamanujanSelberg.Sat (pu h w) φ a → S.HasIsobaricSatakeParameters w (a.map (· ^ dg h w))

def cat (S : RamanujanSelberg.RealIsobaricSum A) (T : Fin S.r → RamanujanSelberg.RealIsobaricSum C) : RamanujanSelberg.RealIsobaricSum C where
  r := ∑ i, (T i).r
  f := fun j => (T (finSigmaFinEquiv.symm j).1).f (finSigmaFinEquiv.symm j).2
  x := fun _ => 0

theorem sum_cat {M : Type} [AddCommMonoid M] (S : RamanujanSelberg.RealIsobaricSum A) (T : Fin S.r → RamanujanSelberg.RealIsobaricSum C) (F : RamanujanSelberg.Form C → M) :
    ∑ j, F ((cat S T).f j) = ∑ i, ∑ k, F ((T i).f k) := by
  rw [← Fintype.sum_sigma' (fun i k => F ((T i).f k))]
  exact Fintype.sum_equiv finSigmaFinEquiv.symm _ _ fun j => rfl

theorem isWeakIsobaricBaseChange_trans (h : K ≤ A) (h' : A ≤ C) {φ : RamanujanSelberg.G K n → ℂ} {S : RamanujanSelberg.RealIsobaricSum A} (hS : IsWeakIsobaricBaseChange h φ S)
    {T : Fin S.r → RamanujanSelberg.RealIsobaricSum C} (hT : ∀ i, IsWeakIsobaricBaseChange h' (S.f i).φ (T i)) : IsWeakIsobaricBaseChange (h.trans h') φ (cat S T) := by
  have hU : (cat S T).Unitary := fun _ => rfl
  refine ⟨hU, ?_, fun j => (hT _).2.2.1 _, ?_⟩
  · rw [← hS.2.1]
    exact (sum_cat S T fun f => f.n).trans (Finset.sum_congr rfl fun i _ => (hT i).2.1)
  filter_upwards [under_ae h' hS.2.2.2, eventually_all.2 fun i => (hT i).2.2.2] with w h1 h2 a ha
  rw [← (pu_pu_and_dg_mul_dg h h' w).1] at ha
  obtain ⟨hm, he⟩ := (ArtinGaloisProofs.WeakTransferDataEquality.isobaric_satake_iff hS.1 _ _).1 (h1 a ha)
  have h3 := fun i => (ArtinGaloisProofs.WeakTransferDataEquality.isobaric_satake_iff (hT i).1 _ _).1 (h2 i _ (ArtinGaloisProofs.WeakTransferDataEquality.sat_spec (hm i)))
  refine (ArtinGaloisProofs.WeakTransferDataEquality.isobaric_satake_iff hU w _).2 ⟨fun j => (h3 _).1 _, ?_⟩
  rw [← (pu_pu_and_dg_mul_dg h h' w).2]
  simp only [pow_mul]
  have e1 := congrArg (Multiset.map (· ^ dg h' w)) he
  simp only [Multiset.map_map, Function.comp_def] at e1
  rw [e1, ArtinGaloisProofs.WeakTransferDataEquality.tot, ← Multiset.coe_mapAddMonoidHom, map_sum]
  simp only [Multiset.coe_mapAddMonoidHom]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => (h3 i).2) ?_
  exact (sum_cat S T fun f => ArtinGalois.Pair.sat f.φ w).symm

theorem exists_weakIsobaricBaseChange_cyclic (hI : BaseChangeIsobaricSum) [IsTotallyComplex A] {l : ℕ} (hl : l.Prime) (hc : ArtinGalois.Data.CycExt l A C) (f : RamanujanSelberg.Form A)
    (hf : ArtinGalois.Aut.Sph f.φ) : ∃ T : RamanujanSelberg.RealIsobaricSum C, IsWeakIsobaricBaseChange hc.1 f.φ T := by
  obtain ⟨σ, η, h1, h2, h3⟩ := step_data hl hc
  obtain ⟨T, hU, hr, hs, hev⟩ := hI A C hc.1 l σ η hl hc h1 h2 h3 f.n f.pos f.φ ⟨f.cusp, hf⟩
  refine ⟨T, hU, hr, hs, ?_⟩
  filter_upwards [hev] with w hw a ha
  exact hw _ _ a (liesOverWithResidueDegree_pu hc.1 w) ha

theorem exists_weakIsobaricBaseChange_refl {φ : RamanujanSelberg.G K n → ℂ} (hn : 0 < n) (hφ : IsAlmostSphericalCuspForm φ) : ∃ S : RamanujanSelberg.RealIsobaricSum K, IsWeakIsobaricBaseChange le_rfl φ S := by
  refine ⟨⟨1, fun _ => ⟨n, hn, φ, hφ.1⟩, fun _ => 0⟩, fun _ => rfl, by simp [RamanujanSelberg.RealIsobaricSum.rank], fun _ => hφ.2, ?_⟩
  filter_upwards with w a ha
  rw [(placeUnder_refl_and_residueDegree_refl w).1] at ha
  exact ⟨fun _ => a, fun _ => ha, by simp [(placeUnder_refl_and_residueDegree_refl w).2]⟩

theorem exists_weakIsobaricBaseChange_tower (hI : BaseChangeIsobaricSum) [IsTotallyComplex K] {C : Fld} (ht : PrimeDegreeTower K C)
    {φ : RamanujanSelberg.G K n → ℂ} (hn : 0 < n) (hφ : IsAlmostSphericalCuspForm φ) : ∀ [NumberField C], ∃ S : RamanujanSelberg.RealIsobaricSum C, IsWeakIsobaricBaseChange ht.le φ S := by
  induction ht with
  | refl => intro _; exact exists_weakIsobaricBaseChange_refl hn hφ
  | tail hA hs ih =>
    intro _
    obtain ⟨l, hl, hc⟩ := hs
    haveI := numberField_of hA.fd
    haveI := isTotallyComplex_of_le₉ hA.le
    obtain ⟨S, hS⟩ := @ih (numberField_of hA.fd)
    choose T hT using fun i => exists_weakIsobaricBaseChange_cyclic hI hl hc (S.f i) (hS.2.2.1 i)
    exact ⟨cat S T, isWeakIsobaricBaseChange_trans hA.le hc.1 hS hT⟩

theorem exists_baseChange_factorization (hI : BaseChangeIsobaricSum) (hJ : ArtinGalois.CuspidalCohomologyInputs.L1b) [IsTotallyComplex K] {l : ℕ} (hl : l.Prime) (ht : PrimeDegreeTower K A)
    (hc : ArtinGalois.Data.CycExt l A C) (hn : 0 < n) {φ : RamanujanSelberg.G K n → ℂ} {φ' : RamanujanSelberg.G C n → ℂ} (hb : IsCuspidalBaseChange₃ φ φ') :
    ∃ φ1 : RamanujanSelberg.G A n → ℂ, IsCuspidalBaseChange₃ φ φ1 ∧ IsCuspidalBaseChange₃ φ1 φ' := by
  have hφ := (cu_and_cu_of_baseChange hb).1
  haveI := isTotallyComplex_of_le₉ ht.le
  obtain ⟨S, hS⟩ := exists_weakIsobaricBaseChange_tower hI ht hn hφ
  choose T hT using fun i => exists_weakIsobaricBaseChange_cyclic hI hl hc (S.f i) (hS.2.2.1 i)
  have hW := isWeakIsobaricBaseChange_trans ht.le hc.1 hS hT
  have hsph : ∀ᶠ w : RamanujanSelberg.Pl C in cofinite, ∃ a, RamanujanSelberg.Sat (pu (ht.le.trans hc.1) w) φ a := under_ae _ hφ.2
  have hr : (cat S T).r < 2 := by
    by_contra hcon
    refine hJ C ⟨n, hn, φ', hb.2.1⟩ (cat S T) hb.2.2.2.1 hW.2.2.1 (not_lt.1 hcon) ?_
    filter_upwards [hW.2.2.2, eventually_satake_pow_of_baseChange (ht.le.trans hc.1) hb, hsph] with w h1 h2 ⟨a0, h3⟩ a ha
    rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hb.2.1.ne ha (h2 a0 h3)]
    exact h1 a0 h3
  have hT1 : ∀ i, 1 ≤ (T i).r := fun i => by
    by_contra h0
    have h0' : (T i).r = 0 := by omega
    haveI : IsEmpty (Fin (T i).r) := by rw [h0']; infer_instance
    have := (hT i).2.1
    simp [RamanujanSelberg.RealIsobaricSum.rank] at this
    exact absurd this.symm (S.f i).pos.ne'
  have hS1 : S.r ≤ 1 := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hT1 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    change ∑ i, (T i).r < 2 at hr
    omega
  obtain ⟨r, f, x⟩ := S
  have hr1 : r = 1 := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · have := hS.2.1
      simp [RamanujanSelberg.RealIsobaricSum.rank] at this
      omega
    · exact le_antisymm hS1 h
  subst hr1
  obtain ⟨hU, hrk, hsp, hev⟩ := hS
  obtain ⟨⟨m, hm, ψ, hψ⟩, hf⟩ : ∃ F0, f 0 = F0 := ⟨f 0, rfl⟩
  have hmn : m = n := by
    rw [← hrk]
    simp [RamanujanSelberg.RealIsobaricSum.rank, hf]
  subst hmn
  have h1 : IsAlmostSphericalCuspForm ψ := by
    have := hsp 0
    dsimp only at this
    rw [hf] at this
    exact ⟨hψ, this⟩
  have hsat : ∀ᶠ w : RamanujanSelberg.Pl A in cofinite, ∀ a, RamanujanSelberg.Sat (pu ht.le w) φ a → RamanujanSelberg.Sat w ψ (a.map (· ^ dg ht.le w)) := by
    filter_upwards [hev] with w hw a ha
    obtain ⟨b, hb1, hb2⟩ := hw a ha
    have := hb1 0
    dsimp only at this hb2
    rw [hf] at this
    have hx : x 0 = 0 := hU 0
    simp only [Fin.sum_univ_one, hx] at hb2
    rw [hb2]
    simpa using this
  refine ⟨ψ, baseChange_of_eventually_satake_pow ht.le hφ h1 hsat, baseChange_of_eventually_satake_pow hc.1 h1 (cu_and_cu_of_baseChange hb).2 ?_⟩
  filter_upwards [eventually_satake_pow_of_baseChange (ht.le.trans hc.1) hb, under_ae hc.1 hsat, hsph] with w h2 h3 ⟨a0, h4⟩ a ha
  rw [← (pu_pu_and_dg_mul_dg ht.le hc.1 w).1] at h4
  rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hψ.ne ha (h3 a0 h4)]
  rw [(pu_pu_and_dg_mul_dg ht.le hc.1 w).1] at h4
  have := h2 a0 h4
  simp only [Multiset.map_map, Function.comp_def, ← pow_mul, (pu_pu_and_dg_mul_dg ht.le hc.1 w).2]
  exact this

end ArtinGaloisProofs.F8T_tower
end
