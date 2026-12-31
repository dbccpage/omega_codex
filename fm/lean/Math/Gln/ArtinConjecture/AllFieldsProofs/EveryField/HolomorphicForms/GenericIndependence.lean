import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.GenericDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.CochainLinearForms
open ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}

def diagRep {V : MatRep K.fixingSubgroup (Fin N) C} {w : Fin N → ℤ} (o : IsOrd V w) (j : Fin N) : MatRep K.fixingSubgroup Unit C where
  toFun g := RigidExponentials.one (fun g => (LocalAtP.CriticalPoints₂.chG o j g : C)) g
  map_one' := Matrix.ext fun _ _ => by simp [RigidExponentials.one]
  map_mul' a b := Matrix.ext fun _ _ => by simp [RigidExponentials.one, Matrix.mul_apply]

omit [Fact (7 ≤ p)] [NeZero N] [HasQuad K] in
theorem diagRep_apply {V : MatRep K.fixingSubgroup (Fin N) C} {w : Fin N → ℤ} (o : IsOrd V w) (j : Fin N) (g : K.fixingSubgroup) (u v : Unit) :
    diagRep o j g u v = V g j j :=
  (LocalAtP.CriticalPoints₂.diag_eq_chG o j g).symm

omit [Fact (7 ≤ p)] [NeZero N] [HasQuad K] in
theorem isOrd_diagRep {V : MatRep K.fixingSubgroup (Fin N) C} {w : Fin N → ℤ} (o : IsOrd V w) (j : Fin N) :
    IsOrd (diagRep o j) fun _ : Unit => w j where
  cont := continuous_matrix fun u v => by simpa only [diagRep_apply] using o.cont.matrix_elem j j
  gap := fun u v h => absurd (Subsingleton.elim u v) h
  tri := fun g u v h => absurd h (lt_irrefl _)
  wt := fun s h u => by rw [diagRep_apply]; exact o.wt s h j

omit [NeZero N] in
theorem isExps_diagRep {V : MatRep K.fixingSubgroup (Fin N) C} {Fr : Blk.Frame K} {w : Fin N → ℤ}
    {e : Chars 𝒯.G C → cmType K t × Fin N → K.fixingSubgroup → Fin N → C} (he : IsExps t m V Fr w e) (o : IsOrd V w)
    (anti : StrictAnti w) (hi : High t m w) (j : Fin N) :
    IsExps t m (diagRep o j) Fr (fun _ : Unit => w j) fun χ a g _ => e χ (a.1, j) g j := by
  have dg : ∀ χ ∈ 𝒯.hyp t C m, ∀ (σ : cmType K t) (δ : Kˣ →ₜ* Cˣ), (∀ s, (δ (recip s) : C) = χ (𝒯.π (weilToGalois s)) * V (weilToGalois s) j j) →
      CharacterCase.cl δ (fun g => e χ (σ, j) g j) = Fr.exp δ σ.1 := fun χ hχ σ δ hδ => he.diag χ hχ (σ, j) δ hδ
  refine ⟨fun a g _ => he.hol (a.1, j) g j, fun χ hχ a => ⟨?_, fun ρ hρ => ?_⟩, fun χ a g u h => absurd h (lt_irrefl _), ?_⟩
  · obtain ⟨hc, hm⟩ := (he.pos χ hχ (a.1, j)).1
    refine ⟨continuous_pi fun _ => (continuous_apply j).comp hc, fun g g' => funext fun u => ?_⟩
    have h := congrFun (hm g g') j
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply] at h
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun l _ ne => ?_] at h
    · simpa [Matrix.mulVec, dotProduct, diagRep_apply] using h
    · rcases lt_or_gt_of_ne ne with hl | hl
      · simp [o.tri g j l (anti hl)]
      · simp [he.tri χ (a.1, j) g' l (anti hl)]
  · let δ : Kˣ →ₜ* Cˣ := LocalAtP.CriticalPoints₂.ch o j * χ.comp 𝒯.S.π
    have hδ : ∀ s, (δ (recip s) : C) = χ (𝒯.π (weilToGalois s)) * V (weilToGalois s) j j := fun s => by
      rw [LocalAtP.CriticalPoints₂.diag_galK_eq_ch o, ← 𝒯.π_recip, mul_comm]
      rfl
    obtain rfl : ρ = Blk.ofChar δ := DFunLike.ext _ _ fun s => by
      rw [← hρ s]
      exact Matrix.ext fun u v => by simp only [Matrix.smul_apply, diagRep_apply, smul_eq_mul]; exact (hδ s).symm
    have pos := Fr.exp_mem_pos (R := C) RigidExponentials.odd (δ := δ) (σ := a.1.1) ⟨_, RigidExponentials.wt_hyp (β := LocalAtP.CriticalPoints₂.ch o j) (σ := a.1) (k := w j)
      (RigidExponentials.weight_ordinary_character o j a.1) (hi _ a.1.2 j) hχ⟩
    have hs := a.1.2
    simp only [cmType, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [hs, ← dg χ hχ a.1 δ hδ] at pos
    exact pos
  · intro χ hχ a δ hδ
    exact dg χ hχ a.1 δ fun s => by simpa [diagRep_apply] using hδ s

theorem gen_indep (γ : Path 𝒯 t C m) {ι : Λ →+* C} (pt : IsPoint ι) {Fr : Blk.Frame K} {r : MatRep K.fixingSubgroup (Fin N) Λ}
    {w : Fin N → ℤ} (cont : r.Cont Λ) (one : ∀ g i k, (r g - 1) i k ∈ maximalIdeal Λ)
    {e : Chars 𝒯.G C → cmType K t × Fin N → K.fixingSubgroup → Fin N → C} (he : IsExps t m (r.map ι) Fr w e)
    (o : IsOrd (r.map ι) w) (anti : StrictAnti w) (hi : High t m w) (k : Type) [Field k] (f : C⟦X⟧ →+* k) (inj : Function.Injective f)
    (j : Fin N) (a : cmType K t → k) (b : k)
    (rel : ∀ g, ∑ s, a s * genJet γ e f (s, j) g j + b * ((f.comp (γ.tay pt)) (locTw 𝒯.π r g j j) - 1) = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨g, hg⟩ := IsExps.order (isExps_diagRep he o anti hi j) (isOrd_diagRep o j) (fun σ h _ => hi σ h j) γ
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have evd : ∀ (χ : Chars 𝒯.G C) (x : K.fixingSubgroup), ev ι (locTw 𝒯.π r x j j) χ = (χ (𝒯.π x) : C) * (r.map ι) x j j := fun χ x => by
    have e1 : ev ι (Iwasawa.of Λ (𝒯.π x)) χ = (χ (𝒯.π x) : C) := (ev_of (p := p) ι (𝒯.π x) χ).trans (by simp)
    have e2 : ev ι (algebraMap Λ (Iwasawa Λ 𝒯.G) (r x j j)) χ = ι (r x j j) := ev_algebraMap (p := p) ι _ χ
    have h := map_mul (pt.evHom χ) (Iwasawa.of Λ (𝒯.π x)) (algebraMap Λ (Iwasawa Λ 𝒯.G) (r x j j))
    simp only [IsPoint.evHom_apply, e1, e2] at h
    rw [locTw_apply, Iwasawa.coe_univChar]
    exact h
  let H : Matrix (Option (cmType K t)) (Option (cmType K t)) (𝒯.hol t C m C) := .of fun x y => y.elim
    (⟨ev ι (locTw 𝒯.π r (g x) j j), Torus.holOn_ev pt _⟩ - 1) fun σ => ⟨fun χ => e χ (σ, j) (g x) j, he.hol (σ, j) (g x) j⟩
  have val : (fun χ : Chars 𝒯.G C => (Matrix.of fun (x y : Option (cmType K t)) => y.elim ((χ (𝒯.π (g x)) : C) * diagRep o j (g x) () () - 1) fun σ => e χ (σ, j) (g x) j).det) =
      (H.det : Chars 𝒯.G C → C) := funext fun χ => by
    show _ = (Pi.evalRingHom (fun _ => C.C) χ).comp (𝒯.hol t C m C).val.toRingHom H.det
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun x y => ?_)
    rcases y with _ | σ
    · simp [H, diagRep_apply, evd]
    · simp [H]
  have ne : f (γ.jetHom C H.det) ≠ 0 := (map_ne_zero_iff f inj).2 fun z => hg <| by
    have e0 : γ.jet (H.det : Chars 𝒯.G C → C) = 0 := z
    rw [← val] at e0
    exact e0 ▸ dvd_zero _
  have nd : Matrix.det ((f.comp (γ.jetHom C).toRingHom).mapMatrix H) ≠ 0 := by
    rw [← RingHom.map_det]; exact ne
  have z : (fun y : Option (cmType K t) => y.elim b a) = 0 := Matrix.eq_zero_of_mulVec_eq_zero nd <| funext fun x => by
    have := rel (g x)
    rw [add_comm] at this
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, RingHom.mapMatrix_apply, Matrix.map_apply, Option.elim, Pi.zero_apply]
    refine .trans ?_ this
    congr 1
    · rw [mul_comm b]; congr 1
      simp only [H, Matrix.of_apply, Option.elim, map_sub, map_one]
      rfl
    · exact Finset.sum_congr rfl fun σ _ => mul_comm _ _
  exact ⟨funext fun s => congrFun z (some s), congrFun z none⟩

end ArtinAllFieldsProofs.CochainLinearForms
