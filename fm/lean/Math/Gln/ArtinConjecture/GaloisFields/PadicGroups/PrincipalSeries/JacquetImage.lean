import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.InducedSubquotients
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Module
open scoped Pointwise NNReal
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesFiniteLength₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}

def mu (n : ℕ) : Fin n → ℤ := fun a => -(a : ℤ)

theorem mu_inj : Function.Injective (mu n) := fun a b h => by simpa [mu, Fin.ext_iff] using h

abbrev GG (v : Pl F) (n : ℕ) := GL (Fin n) (Fv F v)
abbrev MM (v : Pl F) (n : ℕ) := ((glD v (Fin n)).L (mu n))
abbrev PrincipalLeviDatum (v : Pl F) (n : ℕ) := (glD v (Fin n)).levi (mu n) trivial

theorem lv0 : IsLeviIdentification (glD v (Fin n)) (PrincipalLeviDatum v n) (MM v n).subtype 0 (mu n) (mu n) :=
  ⟨gt_gl, gt_gl.levi _ (by simp), fun _ => rfl, fun a b => by simp⟩

theorem cuspidal_of_oneDimensional (σ : Representation ℂ (MM v n) ℂ) : (PrincipalLeviDatum v n).Cusp σ :=
  fun κ _ h => absurd (fun a b r => by rw [mu_inj r.2]) h

abbrev XX (σ : Representation ℂ (MM v n) ℂ) :=
  (lv0 (v := v) (n := n)).X σ

abbrev NormalizedInductionSpace (σ : Representation ℂ (MM v n) ℂ) : Submodule ℂ (GG v n → ℂ) :=
  leviInductionSpace (MM v n).subtype ((glD v (Fin n)).U (mu n)) (nS (PrincipalLeviDatum v n) 0 (mu n) σ)

theorem fd {σ : Representation ℂ (MM v n) ℂ} (hs : Smooth σ) :
    FiniteDimensional ℂ (NormalizedInductionSpace σ ⧸ LB.cv (XX σ) ((glD v (Fin n)).U (mu n))) := by
  have := locallyCompactSpace_closed_subgroup ((glD v (Fin n)).L_closed (mu n))
  obtain ⟨N, A, s, a0, aN, mono, hA, -, -, -, -, H⟩ := (lv0 (v := v) (n := n)).exists_jacquet_filtration_leviInduced lv0 hs (cuspidal_of_oneDimensional σ)
  have key : (A N).FG := by
    refine ind_fin (p := fun i => (A i).FG) (by rw [a0]; exact Submodule.fg_bot) fun i ih => ?_
    rcases H i with ⟨-, h | ⟨h, -⟩⟩ | ⟨g, S, e, k, -⟩
    · rw [← le_antisymm (mono i) h]; exact ih
    · exact absurd rfl h
    · refine Submodule.fg_of_fg_map_of_fg_inf_ker S (IsNoetherian.noetherian _) ?_
      have : A (i + 1) ⊓ LinearMap.ker S = A i := by
        ext y
        exact ⟨fun hy => (k y hy.1).1 hy.2, fun hy => ⟨mono i hy, (k y (mono i hy)).2 hy⟩⟩
      rw [this]; exact ih
  exact ⟨aN ▸ key⟩

theorem rad_perm {μ' : Fin n → ℤ} (h : Function.Injective μ') :
    ∃ s : Equiv.Perm (Fin n), unipotentRadicalGL μ' (Fv F v) = unipotentRadicalGL (mu n ∘ s) (Fv F v) := by
  let e := Tuple.sort (-μ')
  have hm : StrictMono ((-μ') ∘ e) :=
    (Tuple.monotone_sort (-μ')).strictMono_of_injective ((neg_injective.comp h).comp e.injective)
  have hle : ∀ a b, μ' a ≤ μ' b ↔ mu n (e.symm a) ≤ mu n (e.symm b) := fun a b => by
    have := hm.le_iff_le (a := e.symm b) (b := e.symm a)
    simp only [Function.comp, Pi.neg_apply, Equiv.apply_symm_apply, neg_le_neg_iff] at this
    rw [this]; simp [mu]
  refine ⟨e.symm, SetLike.ext fun g => ?_⟩
  rw [mem_unipotentRadicalGL, mem_unipotentRadicalGL]
  exact forall_congr' fun a => forall_congr' fun b => imp_congr_left (hle a b)

theorem borel_jacquetModule_ne_zero_of_subquotient {σ : Representation ℂ (MM v n) ℂ} (hs : Smooth σ) {V : Type} [AddCommGroup V] [Module ℂ V]
    [Nontrivial V] {τ : Representation ℂ (GG v n) V} (h : SubQ (XX σ) τ) :
    LB.cv τ ((glD v (Fin n)).U (mu n)) ≠ ⊤ := by
  intro e
  have := locallyCompactSpace_closed_subgroup ((glD v (Fin n)).L_closed (mu n))
  have sX : Smooth (XX σ) := smooth_leviInducedRepresentation _
  obtain ⟨Y, _, _, τ', hi, q⟩ := exists_irreducible_subquotient τ
  obtain ⟨μ', L', hne⟩ := (lv0 (v := v) (n := n)).exists_coinvariantKernel_ne_top_of_subquotient hs (cuspidal_of_oneDimensional σ) hi (h.trans q)
  have hinj : Function.Injective μ' := fun a b c => mu_inj ((L'.e a b).2 ⟨rfl, c⟩)
  obtain ⟨s, hr⟩ := rad_perm (v := v) hinj
  obtain ⟨A, S, -, su, -⟩ := (glD v (Fin n)).subquotient_jacquetModule (μ := mu n) (h.smooth sX) trivial q
  have : Subsingleton (V ⧸ LB.cv τ ((glD v (Fin n)).U (mu n))) := Submodule.Quotient.subsingleton_iff.2 e
  have e' : LB.cv τ' ((glD v (Fin n)).U (mu n)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y => (Submodule.Quotient.mk_eq_zero _).1 ?_
    obtain ⟨z, -, hz⟩ := su.ge (Submodule.mem_top (x := Submodule.Quotient.mk y))
    rw [← hz, Subsingleton.elim z 0, map_zero]
  exact hne (show LB.cv τ' (unipotentRadicalGL μ' (Fv F v)) = ⊤ from hr ▸ cv_radGL_comp_perm_eq_top s e')

def Phi (σ : Representation ℂ (MM v n) ℂ) (W : Submodule ℂ (GG v n → ℂ)) :
    Submodule ℂ (NormalizedInductionSpace σ ⧸ LB.cv (XX σ) ((glD v (Fin n)).U (mu n))) :=
  (W.comap (NormalizedInductionSpace σ).subtype).map (LB.cv (XX σ) ((glD v (Fin n)).U (mu n))).mkQ

theorem image_eq_absurd {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ G V} (hs : Smooth π) {U : Subgroup G} (hU : IsExhaustedByCompactSubgroups U)
    {A B : Submodule ℂ V} (hA : Inv π A) (hB : Inv π B) (hle : B ≤ A) (hne : ¬ A ≤ B)
    (he : A.map (LB.cv π U).mkQ ≤ B.map (LB.cv π U).mkQ) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (τ : Representation ℂ G W),
      Nontrivial W ∧ SubQ π τ ∧ LB.cv τ U = ⊤ := by
  let B' : Submodule ℂ A := B.comap A.subtype
  have hB' : Inv (sub π A hA) B' := fun g (f : A) hf => hB g f.1 hf
  refine ⟨A ⧸ B', inferInstance, inferInstance, quo (sub π A hA) B' hB', ?_,
    SubQ.trans (subquotient_subrepresentation hA) (subquotient_quotient hB'), ?_⟩
  · refine Submodule.Quotient.nontrivial_iff.2 fun e => hne fun f hf => ?_
    exact e.ge (Submodule.mem_top (x := (⟨f, hf⟩ : A)))
  refine Submodule.eq_top_iff'.2 fun y => ?_
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨w, hw, hw'⟩ := he ⟨a.1, a.2, rfl⟩
  have hd : a.1 - w ∈ LB.cv π U := (Submodule.Quotient.eq _).1 hw'.symm
  have hd' : a - ⟨w, hle hw⟩ ∈ LB.cv (sub π A hA) U := hU.inter hs hA (x := a - ⟨w, hle hw⟩) hd
  have h2 := (eqOn_mkQ hB').cv U hd'
  rwa [map_sub, show B'.mkQ ⟨w, hle hw⟩ = 0 from (Submodule.Quotient.mk_eq_zero _).2 hw, sub_zero] at h2

theorem phi_lt {σ : Representation ℂ (MM v n) ℂ} (hs : Smooth σ) {W1 W2 : Submodule ℂ (GG v n → ℂ)}
    (hlt : W1 < W2) (hle : W2 ≤ NormalizedInductionSpace σ) (i1 : ∀ g, ∀ f ∈ W1, rt g f ∈ W1) (i2 : ∀ g, ∀ f ∈ W2, rt g f ∈ W2) :
    Phi σ W1 < Phi σ W2 := by
  refine lt_of_le_of_ne (Submodule.map_mono (Submodule.comap_mono hlt.le)) fun he => ?_
  obtain ⟨W, a, b, τ, hn, sq, htop⟩ := image_eq_absurd (π := XX σ) (smooth_leviInducedRepresentation _) ((glD v (Fin n)).exh (μ := mu n) trivial)
    (A := W2.comap (NormalizedInductionSpace σ).subtype) (B := W1.comap (NormalizedInductionSpace σ).subtype)
    (fun g (f : NormalizedInductionSpace σ) hf => i2 g f.1 hf) (fun g (f : NormalizedInductionSpace σ) hf => i1 g f.1 hf)
    (Submodule.comap_mono hlt.le) (fun h => hlt.not_ge fun f hf => h (x := ⟨f, hle hf⟩) hf) he.ge
  exact borel_jacquetModule_ne_zero_of_subquotient hs sq htop

end ArtinGaloisProofs.PrincipalSeriesFiniteLength₂
