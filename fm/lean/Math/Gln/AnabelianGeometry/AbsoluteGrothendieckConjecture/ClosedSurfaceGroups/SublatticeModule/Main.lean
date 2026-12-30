import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.SublatticeModule.FoxMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Clusters.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.CuspVectorSpan

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.SublatticeModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Filter Topology
open AbsoluteGrothendieck.L0 (Hol KK onS onZ val es Eqv)
noncomputable section

theorem is_rk_le {k A B : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (f : A →ₗ[k] B) (S : Submodule k A) (T : Submodule k B) [FiniteDimensional k T] (h1 : ∀ u ∈ S, f u ∈ T)
    (h2 : ∀ u ∈ S, f u = 0 → u = 0) : Module.finrank k S ≤ Module.finrank k T :=
  LinearMap.finrank_le_finrank_of_injective (f := (f.domRestrict S).codRestrict T fun w => h1 w.1 w.2)
    ((injective_iff_map_eq_zero _).2 fun a ha => Subtype.ext (h2 a.1 a.2 (congrArg Subtype.val ha)))

theorem is_rk_eq {k A B : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (f : A →ₗ[k] B) (S : Submodule k A) (T : Submodule k B) (h1 : ∀ u ∈ S, f u ∈ T)
    (h2 : ∀ u ∈ S, f u = 0 → u = 0) (h3 : ∀ w ∈ T, ∃ u ∈ S, w = f u) :
    Module.finrank k S = Module.finrank k T :=
  (LinearEquiv.ofBijective ((f.domRestrict S).codRestrict T fun w => h1 w.1 w.2)
    ⟨(injective_iff_map_eq_zero _).2 fun a ha => Subtype.ext (h2 a.1 a.2 (congrArg Subtype.val ha)),
      fun w => by
        obtain ⟨u, hu, e⟩ := h3 w.1 w.2
        exact ⟨⟨u, hu⟩, Subtype.ext e.symm⟩⟩).finrank_eq

variable (p : ℕ) [Fact p.Prime]

theorem is_up {X : Ctx p} (M M' : Mod X) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B) (hV : M.IsModPowerKernel k M'.V)
    (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) :
    M.up.IsModPowerKernel k M'.up.V ∧ ∀ v ∈ M'.up.V, M.up.ab v = π (M'.up.ab v) := by
  constructor
  · intro v
    rw [M'.hV, hV, ← M.hV]
    exact and_congr_right fun hv => by rw [M.hab v hv]
  · intro v hv
    have h1 := (M'.hV v).1 hv
    rw [M.hab v ((M.hV v).2 ((hV _).1 h1).1), M'.hab v hv, hπ _ h1]

theorem is_cl {X : Ctx p} (M M' : Mod X) (z : Pt M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B)
    (hV : M.IsModPowerKernel k M'.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) (β0 : M'.B → z.G.CC)
    (hβ0 : β0 = fun a => z.β (π a)) (K0 : z.G.CC → Submodule z.G.CC (Fin M'.FreeModuleRank → PowerSeries z.G.CC))
    (hK0d : K0 = KK β0 (M'.T.map (onS z.G.io β0)) M'.δ) :
    ∃ Φ : Matrix (Fin M.FreeModuleRank) (Fin M'.FreeModuleRank) (PowerSeries z.G.CC),
      (∀ u, (∀ l, Hol β0 (u l)) → ∀ u', (∀ l, Hol β0 (u' l)) → Φ.mulVec u = Φ.mulVec u' → u = u') ∧
      (∀ y, ∀ u ∈ K0 y, (∀ l, Hol β0 (u l)) ∧ Φ.mulVec u ∈ z.K y) ∧
      (∀ y, ∀ w ∈ z.K y, ∃ u ∈ K0 y, w = Φ.mulVec u) ∧
      (∀ v ∈ M'.up.V, (∀ l, Hol β0 (onZ z.G.io β0 (M'.D v l))) ∧
        Φ.mulVec (fun l => onZ z.G.io β0 (M'.D v l)) = fun r => onZ z.G.io z.β (M.D v r)) ∧
      ∀ ψ : AddChar M.B z.G.CC, (∀ a, ψ a ^ p ^ k = 1) → ∃ Λ : Matrix (Fin M.FreeModuleRank) (Fin M'.FreeModuleRank) z.G.CC,
        ∀ u, (∀ l, Hol β0 (u l)) → (fun r => val z.β ψ (Φ.mulVec u r)) = Λ.mulVec (AbsoluteGrothendieck.W72.ev0 u) :=
  exists_sublattice_fox_matrix p M.up M'.up z.up k π (is_up p M M' k π hV hπ).1 (is_up p M M' k π hV hπ).2 β0 hβ0 K0 hK0d

theorem is_Iso (hCu : CuspStatement p) : KernelClassesInvariant p := by
  intro X M M' z k π hV hπ y K C hK hC
  obtain ⟨Φ, hinj, hin, hon, hnat, -⟩ := is_cl p M M' z k π hV hπ _ rfl _ rfl
  subst hK
  have hz : ∀ u ∈ KK (fun a => z.β (π a)) (M'.T.map (onS z.G.io fun a => z.β (π a))) M'.δ y,
      Φ.mulVec u = 0 → u = 0 := fun u hu e =>
    hinj u (hin y u hu).1 0 (fun _ => AbsoluteGrothendieck.W72.Iso.hol_zero_series) (by rw [e, Matrix.mulVec_zero])
  refine ⟨is_rk_eq (Φ.mulVecLin.restrictScalars z.G.CC) _ _ (fun u hu => (hin y u hu).2) hz (hon y), ?_⟩
  refine is_rk_eq (Φ.mulVecLin.restrictScalars z.G.CC) _ _ (fun u hu => ⟨(hin y u hu.1).2, ?_⟩)
    (fun u hu => hz u hu.1) ?_
  · have h2 := hu.2
    rw [hC] at h2
    have : Submodule.map Φ.mulVecLin (Submodule.span (PowerSeries z.G.CC) ((fun (v : X.P.F) (r : Fin M'.FreeModuleRank) =>
        onZ z.G.io (fun a => z.β (π a)) (M'.D v r)) '' (Up.L0.Rad X.P.x : Set X.P.F))) ≤ z.C := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨v, hv, (hnat v (M'.up.cap.1 hv)).2.symm⟩
    exact this (Submodule.mem_map_of_mem h2)
  · obtain ⟨⟨g, n, α, β, yy, hM, hy⟩, hall⟩ := hCu X M
    obtain ⟨-, -, -, -, hrad, -, -, hz'⟩ := hall g n α β yy hM hy
    obtain ⟨a, t, H, xc, w, -, -, hw, -, -, -, -, -, hx⟩ := hz' z
    have hsp := (hx y).1
    have hlin := (Up.markedGroups_classesOfPoint p X.P M.up z.up).2.2.1
    have hth : ∀ a, onZ z.G.io z.β (th p a) = es (z.β a) :=
      (AbsoluteGrothendieck.W71.discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm hlin).2.2.2.2.2.2.2.2.1
    obtain ⟨-, -, act, -, -, -, hP, -⟩ := M.up.ex
    have key : z.CuspSectionSpace y ≤ Submodule.map (Φ.mulVecLin.restrictScalars z.G.CC)
        (KK (fun a => z.β (π a)) (M'.T.map (onS z.G.io fun a => z.β (π a))) M'.δ y ⊓ C) := by
      rw [hsp, Submodule.span_le]
      intro v hv
      have hvK : v ∈ z.K y := (hsp.ge (Submodule.subset_span hv)).1
      obtain ⟨f, ⟨b, hb⟩, rfl⟩ := hv
      obtain ⟨u, hu, e⟩ := hon y _ hvK
      obtain ⟨s, hs, rfl⟩ := hP.2.2.2.1 b
      have hr : s * yy f * s⁻¹ ∈ Up.L0.Rad X.P.x := (CuspSections.rad_normal₂ X.P.x).conj_mem _ (hrad f) s
      obtain ⟨hH, e1⟩ := hnat _ (M'.up.cap.1 hr)
      have e2 : es (y - xc f) • w f = fun r => onZ z.G.io z.β (M.up.D (s * yy f * s⁻¹) r) := by
        funext r
        rw [CuspSections.foxDerivative_conj_of_mem_rad M.up hs (hrad f), Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hw f r, hb,
          add_sub_cancel_left, ← hth, ← AbsoluteGrothendieck.W72.Th.th_J_eq, ← AbsoluteGrothendieck.W72.Th.th_J_eq, ← AbsoluteGrothendieck.W72.Th.th_J_eq, map_mul]
      have e3 := hinj u (hin y u hu).1 _ hH (e.symm.trans (e2.trans e1.symm))
      refine ⟨u, ⟨hu, ?_⟩, e.symm⟩
      rw [hC, e3]
      exact Submodule.subset_span (R := PowerSeries z.G.CC) ⟨_, hr, rfl⟩
    intro w hw
    obtain ⟨u, hu, e⟩ := key hw
    exact ⟨u, hu, e.symm⟩

theorem sublattice_module_classes_iso : KernelBoundedByPowerSpace p := by
  intro X M M' z k π hV hπ L hL y
  obtain ⟨Φ, hinj, hin, -, hnat, hval⟩ := is_cl p M M' z k π hV hπ _ rfl _ rfl
  have : FiniteDimensional z.G.CC (z.K y) := ((Up.markedGroups_classesOfPoint p X.P M.up z.up).2.2.2.2.2.2.1 y).1
  have hJ : z.TorsionCuspidalSections k y ≤ z.K y := Submodule.span_le.2 fun w hw => hw.1
  have : FiniteDimensional z.G.CC (z.TorsionCuspidalSections k y) := Submodule.finiteDimensional_of_le hJ
  have hY : ClosedEigensectionsKilledAtZero p (fun a => z.β (π a)) (M'.T.map (onS z.G.io fun a => z.β (π a))) M'.δ (L.map z.G.io) y ≤
      KK (fun a => z.β (π a)) (M'.T.map (onS z.G.io fun a => z.β (π a))) M'.δ y :=
    Submodule.span_le.2 fun w hw => hw.1
  have hmap : Submodule.map (Φ.mulVecLin.restrictScalars z.G.CC)
      (ClosedEigensectionsKilledAtZero p (fun a => z.β (π a)) (M'.T.map (onS z.G.io fun a => z.β (π a))) M'.δ (L.map z.G.io) y) ≤
      z.TorsionCuspidalSections k y := by
    unfold ClosedEigensectionsKilledAtZero
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨u, ⟨hu, h0⟩, rfl⟩
    refine Submodule.subset_span ⟨(hin y u hu).2, fun ψ hψ => ?_⟩
    obtain ⟨Λ, hΛ⟩ := hval ψ hψ
    have h1 := (hL z.G.CC z.G.io _).1 h0
    have h2 : Submodule.map Λ.mulVecLin (Submodule.span z.G.CC ((fun (y : X.P.F) (r : Fin M'.FreeModuleRank) =>
        z.G.io (GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff (M'.D y r)))) '' (Up.L0.Rad X.P.x : Set X.P.F))) ≤
        z.Cv ψ := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨hH, e1⟩ := hnat v (M'.up.cap.1 hv)
      refine Submodule.subset_span ⟨v, hv, ?_⟩
      have e2 := hΛ _ hH
      rw [e1] at e2
      refine e2.trans (congrArg Λ.mulVec (funext fun l => ?_))
      exact AbsoluteGrothendieck.W71.Ch.onZ_const _
    have h3 := h2 (Submodule.mem_map_of_mem h1)
    have e := hΛ u (hin y u hu).1
    exact e.symm ▸ h3
  exact is_rk_le (Φ.mulVecLin.restrictScalars z.G.CC) _ _ (fun u hu => hmap (Submodule.mem_map_of_mem hu))
    fun u hu e => hinj u (hin y u (hY hu)).1 0 (fun _ => AbsoluteGrothendieck.W72.Iso.hol_zero_series)
      (e.trans (Matrix.mulVec_zero _).symm)

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.SublatticeModule
