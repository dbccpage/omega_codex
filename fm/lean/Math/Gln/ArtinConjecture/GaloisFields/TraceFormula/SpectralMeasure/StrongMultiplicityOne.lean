import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.CountableForms
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGaloisProofs.SliceSpectralMeasureAssembly ArtinGalois.PW DworkFamily.St ArtinGalois.Pair ArtinGalois.Aut

theorem roots_eq {k : Fld} [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) (v : RamanujanSelberg.Pl k) (h : ∃ a, RamanujanSelberg.Sat v f.φ a) :
    roots f v = sat f.φ v := by
  unfold roots sat
  rw [dif_pos h, dif_pos h]

theorem cancel_tw {k : Fld} [NumberField k] (v : RamanujanSelberg.Pl k) (d d' : ℂ) (X X' : ℂ)
    (E : d' * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ X' = d * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ X) :
    d' = d * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (X - X') := by
  have hq := q_ne_zero' v
  calc d' = d' * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ X' * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-X') := by
        rw [mul_assoc, ← Complex.cpow_add _ _ hq, add_neg_cancel, Complex.cpow_zero, mul_one]
    _ = d * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ X * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-X') := by rw [E]
    _ = d * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (X - X') := by rw [mul_assoc, ← Complex.cpow_add _ _ hq, sub_eq_add_neg]

theorem configuration_strong_multiplicity_one : ConfigurationStrongMultiplicityOne := by
  intro hT hNP hFO k _ _ Sg m m' π π' t t' hu hu' heq
  have tw : ∀ (g0 : RamanujanSelberg.Form k), Sph g0.φ → ∀ s : ℝ, ∃ g : RamanujanSelberg.Form k, Sph g.φ ∧ g.n = g0.n ∧
      EqAtAlmostAllPlaces (cuspFormDatum g) fun v j => cuspFormDatum g0 v j * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (s * I * j) := fun g0 hg s => (hFO k g0 hg).2 s
  choose g hgs hgn hgae using fun a => tw (π a).out.1 (π a).out.2.1 (-(t a))
  choose g' hgs' hgn' hgae' using fun b => tw (π' b).out.1 (π' b).out.2.1 (-(t' b))
  let S : RamanujanSelberg.RealIsobaricSum k := ⟨m, g, fun _ => 0⟩
  let S' : RamanujanSelberg.RealIsobaricSum k := ⟨m', g', fun _ => 0⟩
  have hSg : ∀ᶠ v in cofinite, v ∉ Sg := Sg.finite_toSet.compl_mem_cofinite
  have hA : ∀ᶠ v in cofinite, ∀ a, ∀ j, 0 < j →
      cuspFormDatum (g a) v j = cuspFormDatum (π a).out.1 v j * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((-(t a) : ℝ) * I * j) :=
    Filter.eventually_all.2 fun a => hgae a
  have hA' : ∀ᶠ v in cofinite, ∀ b, ∀ j, 0 < j →
      cuspFormDatum (g' b) v j = cuspFormDatum (π' b).out.1 v j * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((-(t' b) : ℝ) * I * j) :=
    Filter.eventually_all.2 fun b => hgae' b
  have hR : ∀ᶠ v in cofinite, ∀ a, ∃ c, RamanujanSelberg.Sat v (π a).out.1.φ c :=
    Filter.eventually_all.2 fun a => (π a).out.2.1
  have hR' : ∀ᶠ v in cofinite, ∀ b, ∃ c, RamanujanSelberg.Sat v (π' b).out.1.φ c :=
    Filter.eventually_all.2 fun b => (π' b).out.2.1
  have hAE : EqAtAlmostAllPlaces (isobaricSumDatum S) (isobaricSumDatum S') := by
    filter_upwards [hSg, hA, hA', hR, hR'] with v hv h1 h2 h3 h4
    intro j hj
    have e := congrFun (congrFun heq v) j
    simp only [configurationDatum, hv, Nat.pos_iff_ne_zero.1 hj, ↓reduceIte] at e
    have hr1 : ∀ a, roots (π a).out.1 v = sat (π a).out.1.φ v := fun a => roots_eq _ v (h3 a)
    have hr2 : ∀ b, roots (π' b).out.1 v = sat (π' b).out.1.φ v := fun b => roots_eq _ v (h4 b)
    simp only [hr1, hr2] at e
    simp only [isobaricSumDatum, S, S', zero_mul, neg_zero, Real.rpow_zero, Complex.ofReal_one, one_mul]
    rw [Finset.sum_congr rfl (fun a _ => h1 a j hj)]
    rw [Finset.sum_congr rfl (fun b _ => h2 b j hj)]
    have c1 : ∀ a, ArtinGalois.Pair.cuspFormDatum (π a).out.1 v j * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((-(t a) : ℝ) : ℂ) * I * j) =
        ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((t a : ℂ) * I * j)) * ps (sat (π a).out.1.φ v) j := fun a => by
      rw [mul_comm, show ((-(t a) : ℝ) : ℂ) * I * (j : ℂ) = -((t a : ℂ) * I * (j : ℂ)) by push_cast; ring]; rfl
    have c2 : ∀ b, ArtinGalois.Pair.cuspFormDatum (π' b).out.1 v j * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((-(t' b) : ℝ) : ℂ) * I * j) =
        ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((t' b : ℂ) * I * j)) * ps (sat (π' b).out.1.φ v) j := fun b => by
      rw [mul_comm, show ((-(t' b) : ℝ) : ℂ) * I * (j : ℂ) = -((t' b : ℂ) * I * (j : ℂ)) by push_cast; ring]; rfl
    simp only [c1, c2]
    exact e
  obtain ⟨e, he⟩ := hT.smo k S S' hgs hgs' hAE
  have key : ∀ a, t' (e a) = t a ∧ π' (e a) = π a := by
    intro a
    have hnear := (he a).2
    have htw : ArtinGalois.AutomorphicAnalyticInputs.Tw (π a).out.1 (π' (e a)).out.1 (t a - t' (e a)) := by
      filter_upwards [hnear, hA, hA'] with v hv h1 h2
      intro j hj
      have E := hv j hj
      simp only [S, S'] at E
      rw [h1 a j hj, h2 (e a) j hj] at E
      rw [cancel_tw v _ _ _ _ E.symm]
      congr 2; push_cast; ring
    have h0 := ArtinGaloisProofs.a12_l1d.tw_shift hT _ _ (π a).out.2 (π' (e a)).out.2 _ htw
    refine ⟨by linarith, ?_⟩
    rw [← Quotient.out_eq (π a), ← Quotient.out_eq (π' (e a))]
    apply Quotient.sound
    show ArtinGalois.Pair.Near (π' (e a)).out.1 (π a).out.1
    filter_upwards [htw] with v hv
    intro j hj
    rw [hv j hj, h0]
    simp
  exact ⟨e, funext fun a => (key a).2, funext fun a => (key a).1⟩
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
