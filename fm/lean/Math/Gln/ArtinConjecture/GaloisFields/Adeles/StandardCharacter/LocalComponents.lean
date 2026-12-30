import Gln.ArtinConjecture.GaloisFields.Adeles.StandardCharacter.LocalTrace
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.StandardAdditiveCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StandardCharacterTrace₂
open SymplecticTransfer AdelicSymplecticBasics ArtinGalois.Par
open LocalCorrespondence (lf)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem norm_le_one_iff_mem_integers {L : Type} [Field L] [NumberField L] {w : RamanujanSelberg.Pl L} (x : w.adicCompletion L) :
    ‖x‖ ≤ 1 ↔ x ∈ w.adicCompletionIntegers L := by
  rw [mem_adicCompletionIntegers]
  exact Valued.toNormedField.norm_le_one_iff

def localTraceCharacter (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (v : RamanujanSelberg.Pl F) (u : v.Extension (𝓞 K))
    (b : u.1.adicCompletion K) : Circle :=
  (D v).ψ (Algebra.trace (v.adicCompletion F) (u.1.adicCompletion K) b)

abbrev uw (w : RamanujanSelberg.Pl K) : (w.under (𝓞 F)).Extension (𝓞 K) := ⟨w, rfl⟩

theorem localTraceCharacter_add (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (v : RamanujanSelberg.Pl F) (u : v.Extension (𝓞 K))
    (a b : u.1.adicCompletion K) : localTraceCharacter D v u (a + b) = localTraceCharacter D v u a * localTraceCharacter D v u b := by
  unfold localTraceCharacter
  rw [map_add, AddChar.map_add_eq_mul]

theorem localTraceCharacter_eq_one_near_zero (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (v : RamanujanSelberg.Pl F) (u : v.Extension (𝓞 K)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : u.1.adicCompletion K, ‖x‖ ≤ δ → localTraceCharacter D v u x = 1 := by
  obtain ⟨δ0, h0, hδ0⟩ := ArtinGaloisProofs.EpsilonGammaBounds.stdPsi_ker (D := D) v
  have hc := tr_cont (F := F) (K := K) v u
  have hm : {x : u.1.adicCompletion K | ‖Algebra.trace (v.adicCompletion F) (u.1.adicCompletion K) x‖ < δ0} ∈
      𝓝 (0 : u.1.adicCompletion K) := by
    refine (isOpen_lt (continuous_norm.comp hc) continuous_const).mem_nhds ?_
    simp [h0]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hm
  refine ⟨ε / 2, by linarith, fun x hx => ?_⟩
  have hx' : x ∈ Metric.ball (0 : u.1.adicCompletion K) ε := mem_ball_zero_iff.2 (by linarith)
  exact hδ0 _ (le_of_lt (hball hx'))

theorem localTraceCharacter_eq_one_of_norm_le (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (v : RamanujanSelberg.Pl F) (u : v.Extension (𝓞 K))
    (hv : ∀ y : (lf v).K, ‖y‖ ≤ 1 → (D v).ψ y = 1) (x : u.1.adicCompletion K) (hx : ‖x‖ ≤ 1) :
    localTraceCharacter D v u x = 1 :=
  hv _ ((norm_le_one_iff_mem_integers (w := v) _).2 (tr_int v u x ((norm_le_one_iff_mem_integers (w := u.1) x).1 hx)))

theorem addChar_map_sum₂ {A M : Type} [AddCommMonoid A] [CommMonoid M] (ψ : AddChar A M) {ι : Type}
    (s : Finset ι) (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem prod_tr (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (hD : StdPsi D) (w0 : RamanujanSelberg.Pl K) (q : K)
    (h : ∀ w : RamanujanSelberg.Pl K, w ≠ w0 → localTraceCharacter D _ (uw w) (algebraMap K _ q) = 1) :
    (localTraceCharacter D _ (uw w0) (algebraMap K _ q) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ K q : ℚ)) = 1 := by
  have hloc : ∀ v : RamanujanSelberg.Pl F, (D v).ψ (algebraMap F (lf v).K (Algebra.trace F K q)) =
      ∏ u : v.Extension (𝓞 K), localTraceCharacter D v u (algebraMap K _ q) := by
    intro v
    show (D v).ψ (algebraMap F (v.adicCompletion F) (Algebra.trace F K q)) = _
    rw [tr_sum, addChar_map_sum₂]
    rfl
  have hone : ∀ v : RamanujanSelberg.Pl F, ∀ u : v.Extension (𝓞 K), u.1 ≠ w0 → localTraceCharacter D v u (algebraMap K _ q) = 1 := by
    rintro v ⟨w, rfl⟩ hw
    exact h w hw
  have e : (∏ᶠ v, ((D v).ψ (algebraMap F (lf v).K (Algebra.trace F K q)) : ℂ)) =
      (localTraceCharacter D _ (uw w0) (algebraMap K _ q) : ℂ) := by
    rw [finprod_eq_single _ (w0.under (𝓞 F))]
    · rw [hloc, Finset.prod_eq_single (uw w0)]
      · intro u _ hu
        exact hone _ u (fun c => hu (Subtype.ext c))
      · simp
    · intro v hv
      rw [hloc, Finset.prod_eq_one]
      · simp
      intro u _
      exact hone v u (fun c => hv (by rw [← u.2, c]))
  have := hD.2 (Algebra.trace F K q)
  rw [e, Algebra.trace_trace] at this
  exact this

theorem main (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (D' : ∀ w : RamanujanSelberg.Pl K, LocalCorrespondence.Ms (lf w)) (hD : StdPsi D)
    (hD' : StdPsi D') (w0 : RamanujanSelberg.Pl K) (x : (lf w0).K) : (D' w0).ψ x = localTraceCharacter D _ (uw w0) x := by
  let good : RamanujanSelberg.Pl K → Prop := fun w => (∀ y : (lf w).K, ‖y‖ ≤ 1 → (D' w).ψ y = 1) ∧
    ∀ y : (lf (w.under (𝓞 F))).K, ‖y‖ ≤ 1 → (D _).ψ y = 1
  have hfin : {w | ¬ good w}.Finite := by
    have h1 := eventually_cofinite.1 hD'.1
    have h2 := preimage_comap_finite (𝓞 F) F K (𝓞 K) _ (eventually_cofinite.1 hD.1)
    refine (h1.union h2).subset fun w hw => ?_
    by_contra c
    simp only [Set.mem_union, Set.mem_preimage, not_or, not_not, Set.mem_ofPred_eq] at c
    exact hw ⟨c.1, c.2⟩
  let T := insert w0 hfin.toFinset
  have hT : ∀ w ∉ T, good w := fun w hw => by
    by_contra h
    exact hw (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 h))
  choose δ h0 hδ using ArtinGaloisProofs.EpsilonGammaBounds.stdPsi_ker (D := D')
  choose δ' h0' hδ' using fun w : RamanujanSelberg.Pl K => localTraceCharacter_eq_one_near_zero D _ (uw (F := F) w)
  have hne : T.Nonempty := ⟨w0, Finset.mem_insert_self _ _⟩
  let e := T.inf' hne fun w => min (δ w) (δ' w)
  have he : 0 < e := (Finset.lt_inf'_iff _).2 fun w _ => lt_min (h0 w) (h0' w)
  have le : ∀ w ∈ T, e ≤ min (δ w) (δ' w) := fun w hw => Finset.inf'_le _ hw
  obtain ⟨q, h1, h2⟩ := SymplecticTransfer.IteratedFiniteDifferences.strong_approx (Pi.single (M := fun v => Fv K v) w0 x)
    ((Set.finite_singleton w0).subset fun w hw => by
      by_contra c
      exact hw (by
        show ‖Pi.single (M := fun v => Fv K v) w0 x w‖ ≤ 1
        rw [Pi.single_eq_of_ne (by simpa using c)]; simp)) T he
  have a : ‖x - toV w0 q‖ ≤ e := by simpa using h1 w0 (Finset.mem_insert_self _ _)
  have b : ∀ w ∈ T, w ≠ w0 → ‖toV w q‖ ≤ e := fun w hw c => by
    simpa [Pi.single_eq_of_ne c] using h1 w hw
  have c : ∀ w ∉ T, ‖toV w q‖ ≤ 1 := fun w hw => by
    have : w ≠ w0 := fun c => hw (c ▸ Finset.mem_insert_self _ _)
    simpa [Pi.single_eq_of_ne this] using h2 w hw
  have hv : w0 ∈ T := Finset.mem_insert_self _ _
  have p' := ArtinGaloisProofs.EpsilonGammaBounds.stdPsi_val hD' T (fun w hw => (hT w hw).1) hv x δ hδ q
    (a.trans ((le w0 hv).trans (min_le_left _ _)))
    (fun w hw d => (b w hw d).trans ((le w hw).trans (min_le_left _ _))) c
  have hq : ∀ w : RamanujanSelberg.Pl K, w ≠ w0 → localTraceCharacter D _ (uw w) (algebraMap K _ q) = 1 := by
    intro w hw
    by_cases hwT : w ∈ T
    · exact hδ' w _ ((b w hwT hw).trans ((le w hwT).trans (min_le_right _ _)))
    · exact localTraceCharacter_eq_one_of_norm_le D _ (uw w) (hT w hwT).2 _ (c w hwT)
  have p := prod_tr D hD w0 q hq
  have hx : localTraceCharacter D _ (uw w0) x = localTraceCharacter D _ (uw w0) (algebraMap K _ q) := by
    have := localTraceCharacter_add D _ (uw w0) (x - toV w0 q) (toV w0 q)
    rw [sub_add_cancel, hδ' w0 _ (a.trans ((le w0 hv).trans (min_le_right _ _))), one_mul] at this
    exact this
  rw [hx]
  exact Subtype.ext (mul_right_cancel₀ (Complex.exp_ne_zero _) (p'.trans p.symm))

end ArtinGaloisProofs.StandardCharacterTrace₂
