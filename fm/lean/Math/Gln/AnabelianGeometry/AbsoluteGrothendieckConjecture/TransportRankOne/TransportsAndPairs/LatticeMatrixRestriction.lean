import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.Basic

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem step_proj_symmetry_q_comm {X : Ctx p} {M M' M1 M1' : Mod X} {z : Pt M} {z' : Pt M'} {z1 : Pt M1} {z1' : Pt M1'}
    (s : Step z z') (s1 : Step z1 z1') (t : Tr z z1) (y' : Sym M' M1')
    (hφ : ∀ v ∈ M'.V, y'.φ v = t.y.φ v) (a : M'.B) : s1.π (y'.q a) = t.y.q (s.π a) := by
  obtain ⟨-, -, act', c', up', U', hP', -, -⟩ := M'.ex
  obtain ⟨v, hv, rfl⟩ := hP'.2.2.2.1 a
  have hvM : v ∈ M.V := ((s.hV v).1 hv).1
  rw [← y'.hq v hv, ← s1.hπ _ (y'.bij.mapsTo hv), ← s.hπ v hv, ← t.y.hq v hvM, hφ v hv]

theorem sum_eq_sum_embedding_of_eq_zero {α : Type} [AddCommMonoid α] {m n : ℕ} (ι : Fin m ↪ Fin n) (f : Fin n → α)
    (hf : ∀ x, x ∉ Set.range ι → f x = 0) : ∑ x, f x = ∑ j, f (ι j) := by
  calc ∑ x, f x = ∑ x ∈ Finset.univ.map ι, f x :=
        (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hf x (by
          rintro ⟨j, rfl⟩
          exact hx (Finset.mem_map_of_mem _ (Finset.mem_univ j)))).symm
    _ = ∑ j, f (ι j) := Finset.sum_map _ _ _

theorem chi_ne_zero₂ (σ : padicAbsGaloisGroup p) : chi p σ ≠ 0 := by
  intro h
  have h1 : ((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p]) = 0 :=
    (AddMonoidHomClass.isometry_of_norm (GaussFieldAbelConverse.zc p)
      (fun a : ℤ_[p] => padicComplex_norm_algebraMap (a : ℚ_[p]))).injective (by rw [map_zero]; exact h)
  exact (padicCyclotomicChar σ).ne_zero h1

theorem form_pi_single_one {h : ℕ} (c : Fin h → ℂ_[p]) (i : Fin h) : form c (Pi.single i 1) = c i := by
  simp [form, Pi.single_apply]

theorem latticeMatrix_block_eq {X : Ctx p} {M M' M1 M1' : Mod X} {z : Pt M} {z' : Pt M'} {z1 : Pt M1}
    {z1' : Pt M1'} (s : Step z z') (s1 : Step z1 z1') (t : Tr z z1) (y' : Sym M' M1')
    (N' : Matrix (Fin (M1'.d + 1)) (Fin (M'.d + 1)) ℂ_[p]) (hσ : y'.σ = t.y.σ)
    (hφ : ∀ v ∈ M'.V, y'.φ v = t.y.φ v) (hL' : y'.Lat z' z1' N') (hB : s.Blk s1 N')
    (l : Fin (M1.d + 1)) (j : Fin (M.d + 1)) : N' (s1.ι l) (s.ι j) = t.N l j := by
  set d : Fin (M.d + 1) → ℂ_[p] := fun j => t.N l j - N' (s1.ι l) (s.ι j) with hd
  have key : ∀ a' : M'.B, ∑ j, d j * t.y.σ • form (z'.c (s.ι j)) a' = 0 := by
    intro a'
    have h1 := hL'.2.2 (s1.ι l) a'
    rw [s1.hc, step_proj_symmetry_q_comm s s1 t y' hφ, t.lat.2.2, hσ] at h1
    simp only [← s.hc] at h1
    rw [sum_eq_sum_embedding_of_eq_zero s.ι (fun j' => N' (s1.ι l) j' * t.y.σ • form (z'.c j') a') (fun j' hj' => by
      rw [hB (s1.ι l) j' ⟨fun _ => hj', fun _ => ⟨l, rfl⟩⟩, zero_mul])] at h1
    have h2 := mul_left_cancel₀ (chi_ne_zero₂ t.y.σ) h1
    simp only [hd, sub_mul, Finset.sum_sub_distrib]
    rw [h2, sub_self]
  let g : ℂ_[p] →+* ℂ_[p] := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] t.y.σ⁻¹
  have hg1 : ∀ x : ℂ_[p], g (t.y.σ • x) = x := fun x => inv_smul_smul t.y.σ x
  have hlin := Fintype.linearIndependent_iff.1 (z'.c_ind.comp s.ι s.ι.injective) (fun j => g (d j)) (by
    funext i
    have h3 := congrArg g (key (Pi.single i 1))
    simp only [form_pi_single_one, map_sum, map_mul, hg1, map_zero] at h3
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h3) j
  have h4 : d j = 0 := (map_eq_zero g).1 hlin
  simp only [hd] at h4
  exact (sub_eq_zero.1 h4).symm

end
end AbsoluteGrothendieck.TransportRankOne.Pair
