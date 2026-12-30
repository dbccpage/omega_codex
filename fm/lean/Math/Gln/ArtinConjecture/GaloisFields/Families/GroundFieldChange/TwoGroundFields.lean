import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemTheorems
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.FiniteExtensions
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.LocalGroups
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R Filter Pointwise
noncomputable section

namespace ArtinGaloisProofs.rk_ext
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum F0 Lies)
open ArtinSoluble.R.Construct (mem_k mem_cyc quadChar_eq_one base_le field_le_largerField)
variable {B : Base} {Δ : FamilySystemData B}

theorem ground_le {F Ω F' : DworkFamily.St.Fld} (h : ArtinGalois.Data.Ground F Ω F') : F ≤ F' := by
  obtain ⟨m, t, h0, hm, h⟩ := h
  have : ∀ i ≤ m, F ≤ t i := fun i => by
    induction i with
    | zero => exact fun _ => h0.ge
    | succ i ih =>
      intro hi
      obtain ⟨-, e, he⟩ := h i (by omega)
      exact (ih (by omega)).trans he.1
  exact hm ▸ this m le_rfl

theorem primes_iff {D : Datum B} {A : F0 D} (hA : BelongsToGroundField Δ A) (v : ℕ → QPlace) :
    (∃ i, ∀ᶠ n in NatHyperfilter, Lies (v n).ideal (D.q i n)) ↔
      ∀ᶠ n in NatHyperfilter, ∃ g ∈ Δ.d11.gs, ∃ σ ∈ DworkFamily.St.Gal Δ.d9.F, (v n).ideal = σ • Δ.d11.q g n := by
  obtain ⟨-, -, -, -, -, -, -, -, g, hg, H⟩ := hA.1
  constructor
  · rintro ⟨i, hi⟩
    filter_upwards [hi, H] with n h k
    exact ⟨g i, hg i, k.1 i _ h⟩
  · intro h
    have h' : ∀ᶠ n in NatHyperfilter, ∃ i, Lies (v n).ideal (D.q i n) := by
      filter_upwards [h, H] with n ⟨g', hg', σ, hσ, e⟩ k
      obtain ⟨i, -, hi⟩ := k.2 g' hg' σ hσ
      exact ⟨i, e ▸ hi⟩
    exact Ultrafilter.eventually_exists_iff.1 h'

theorem ofSeq_R_iff {D D' : Datum B} {A : F0 D} {A' : F0 D'} {S S' : Setting B.p} (hA : BelongsToGroundField Δ A) (hA' : BelongsToGroundField Δ A')
    (f : Fits Δ A S) (f' : Fits Δ A' S') (v : ℕ → QPlace) :
    Place.ofSeq B.p v ∈ S'.R ↔ Place.ofSeq B.p v ∈ S.R :=
  ((f'.R v).trans (primes_iff hA' v)).trans ((f.R v).trans (primes_iff hA v)).symm

theorem stable_iff {p : ℕ} {F : Subgroup (𝔾 p)} {R : Set (Place p)} (hR : IsStable F R) {g : 𝔾 p} (hg : g ∈ F)
    (w : Place p) : g • w ∈ R ↔ w ∈ R :=
  ⟨fun h => by simpa using hR g⁻¹ (inv_mem hg) _ h, hR g hg w⟩

theorem R_eq {p : ℕ} [Fact p.Prime] {S S' : Setting p}
    (h : ∀ v, Place.ofSeq p v ∈ S'.R ↔ Place.ofSeq p v ∈ S.R) : S'.R = S.R := by
  ext w
  obtain ⟨g, v, rfl⟩ := w.exists_eq_smul_ofSeq
  obtain ⟨s, hs⟩ := LimitField.exists_ofSeq (S.F ⊓ S'.F) g⁻¹
  rw [inv_inv] at hs
  have e : (g * ofSeq p s)⁻¹ • g • Place.ofSeq p v = Place.ofSeq p fun m => s⁻¹ m • v m := by
    rw [smul_smul, ← Place.ofSeq_smul]
    simp [mul_assoc]
  rw [← stable_iff S'.R_primeSet.stable (inv_mem hs.2) (g • Place.ofSeq p v),
    ← stable_iff S.R_primeSet.stable (inv_mem hs.1) (g • Place.ofSeq p v), e]
  exact h _

theorem imagQuad_eq {p : ℕ} {E E' : ImagQuad p} (h : E'.E = E.E) (h' : E'.v = E.v) : E' = E := by
  cases E; cases E'; cases h; cases h'; rfl

theorem ext_holds {D D' : Datum B} {A : F0 D} {A' : F0 D'} {S S' : Setting B.p} (hA : BelongsToGroundField Δ A) (hA' : BelongsToGroundField Δ A')
    (le : D.F ≤ D'.F) (f : Fits Δ A S) (f' : Fits Δ A' S') : Ext S S' := by
  have hFF : ∀ x, x ∈ S'.F → x ∈ S.F := fun x h =>
    (f.F x).2 (ArtinSoluble.FrobeniusInertiaGalois₂.Gal_anti le ((f'.F x).1 h))
  refine ⟨?_, hFF, ?_, ?_, ?_, ?_, R_eq (ofSeq_R_iff hA hA' f f')⟩
  · obtain ⟨v, hv, e⟩ := f.P
    obtain ⟨v', hv', e'⟩ := f'.P
    refine imagQuad_eq (SetLike.ext fun x => (f'.E x).trans (f.E x).symm) ?_
    rw [e, e', QPlace.ext (hv'.trans hv.symm)]
  · refine SetLike.ext fun x => ?_
    have key : ∀ (L k C F F' : FrobeniusInertiaGalois₂.Fld), F ≤ F' → ∀ g : GQ, g ∈ FrobeniusInertiaGalois₂.Gal (L ⊔ k ⊔ F' ⊔ C) ↔
        g ∈ FrobeniusInertiaGalois₂.Gal (L ⊔ k ⊔ F ⊔ C) ∧ g ∈ FrobeniusInertiaGalois₂.Gal F' := fun L k C F F' h g => by
      have h' := @ArtinSoluble.FrobeniusInertiaGalois₂.Gal_anti _ _ h g
      simp only [Construct.mem_sup]
      tauto
    rw [OpenSubgroup.mem_inf, f.K, f'.K, f'.F, hA.1.2.1, hA'.1.2.1]
    exact key Δ.d1.L Δ.d2.k (DworkFamily.St.cyc B.p) D.F D'.F le _
  · refine MonoidHom.ext fun x => Units.ext ?_
    rw [f.ω, f'.ω, hA.2.1.2.1, hA'.2.1.2.1]
  · intro x hx
    rw [f.rot x (hFF x hx), f'.rot x hx, hA.2.1.2.2.1, hA'.2.1.2.2.1]
  · have hF : toAbsoluteGalois B.p (S.c⁻¹ * S'.c) ∈ ArtinSoluble.FrobeniusInertiaGalois₂.Gal D.F :=
      (f.F _).1 (mul_mem (inv_mem S.c_mem_F) (hFF _ S'.c_mem_F))
    have hE : S.c⁻¹ * S'.c ∈ S.E.E := by
      refine (Subgroup.mul_mem_iff_of_index_two S.E.index_eq).2 ?_
      refine iff_of_false (fun h => S.c_notMem_E (by simpa using inv_mem h)) fun h => S'.c_notMem_E ?_
      exact (f'.E _).2 ((f.E _).1 h)
    have hkp : toAbsoluteGalois B.p (S.c⁻¹ * S'.c) ∈ ArtinSoluble.FrobeniusInertiaGalois₂.Gal Δ.d2.kp :=
      ArtinSoluble.FrobeniusInertiaGalois₂.Gal_anti ((((field_le_largerField Δ.d7).trans le_sup_left).trans (base_le Δ.d9)).trans (ground_le hA.1.1)) hF
    have hE' : toAbsoluteGalois B.p (S.c⁻¹ * S'.c) ∈ ArtinSoluble.FrobeniusInertiaGalois₂.Gal B.E := (f.E _).1 hE
    rw [Δ.base.2.2.2.2] at hE'
    have hk : toAbsoluteGalois B.p (S.c⁻¹ * S'.c) ∈ ArtinSoluble.FrobeniusInertiaGalois₂.Gal Δ.d2.k := (mem_k hkp).2 (quadChar_eq_one.2 hE')
    have hL : toAbsoluteGalois B.p (S.c⁻¹ * S'.c) ∈ ArtinSoluble.FrobeniusInertiaGalois₂.Gal Δ.d1.L := by
      rw [map_mul, map_inv]; exact mul_mem (inv_mem f.c_L) f'.c_L
    have hcyc : toAbsoluteGalois B.p (S.c⁻¹ * S'.c) ∈ ArtinSoluble.FrobeniusInertiaGalois₂.Gal (DworkFamily.St.cyc B.p) := by
      have he : eps B.p (S.c⁻¹ * S'.c) = 1 := by simp
      rw [ArtinSoluble.Cheb.eps_apply] at he
      have := (mem_cyc (p := B.p) (n := 1) (g := toAbsoluteGalois B.p (S.c⁻¹ * S'.c))).2 (by
        rw [he]; simp)
      simpa using this
    rw [f.K, hA.1.2.1]
    exact Construct.mem_sup.2 ⟨Construct.mem_sup.2 ⟨Construct.mem_sup.2 ⟨hL, hk⟩, hF⟩, hcyc⟩

end ArtinGaloisProofs.rk_ext

namespace ArtinGalois.ReciprocityTheoremAssembly

theorem k_ext_holds : ArtinGalois.ReciprocityTheoremAssembly.K_ext := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.K_ext
  exact fun B Δ D D' A A' S S' hA hA' le f f' => ArtinGaloisProofs.rk_ext.ext_holds hA hA' le f f'

theorem n_K_top_holds : ArtinGalois.ReciprocityTheoremAssembly.N_K_top := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.N_K_top ArtinGalois.ReciprocityTheoremAssembly.K_top
  intro inst fin sin r02 conjugateFrobenius sk ext coord fam ax enl bc world l1 l2 l3 l4 l5 l6 out B Δ setEx rec five x big hF
  obtain ⟨𝓦, ⟨R⟩⟩ := world fin sin sk ext coord fam ax conjugateFrobenius enl bc B Δ x.D x.A x.gr hF setEx rec
  obtain ⟨lev, r01, hext, hbc, hrho⟩ := l1 fin sin ext coord bc B Δ rec x.D 𝓦 R
  obtain ⟨et, und, smo⟩ := l2 fin sin ext coord bc B Δ rec x.D 𝓦 R
  obtain ⟨cyc, deg⟩ := l3 fin sin ext coord bc B Δ rec x.D 𝓦 R
  have henl := l4 fin sin ext coord bc B Δ rec x.D 𝓦 R et
  have laws : 𝓦.Laws :=
    { lev := lev, r01 := r01, et := et, und := und, ext := hext, cyc := cyc, deg := deg, bc := hbc, smo := smo
      rho := hrho, enl := henl
      f12 := l5 fin sin ext coord bc B Δ rec x.D 𝓦 R henl
      existsMonicPolynomial := l6 fin sin ext coord bc B Δ rec x.D 𝓦 R henl }
  obtain ⟨cong, down⟩ := five x.D 𝓦 R laws
  exact out fin sin ext bc B Δ rec x big hF 𝓦 R (r02 B.p 𝓦 laws cong down)

end ArtinGalois.ReciprocityTheoremAssembly
