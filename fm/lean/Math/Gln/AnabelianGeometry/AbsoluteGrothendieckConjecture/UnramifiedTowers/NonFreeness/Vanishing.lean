import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Hypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.TowerNonFreeness
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Du Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem map_eq_one_of_mem_cyc_conj {F Q : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group Q] [TopologicalSpace Q]
    [T2Space Q] {f : F →* Q} (hf : Continuous f) {x t y : F} (hx : f x = 1) (hy : y ∈ Cyc (t * x * t⁻¹)) :
    f y = 1 := by
  have h1 : Cyc (t * x * t⁻¹) ≤ f.ker := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.2 (by simp [MonoidHom.mem_ker, hx])) (isClosed_singleton.preimage hf)
  exact h1 hy

theorem rescale_neg_one_rescale_neg_one {K : Type} [CommRing K] (f : PowerSeries K) :
    PowerSeries.rescale (-1 : K) (PowerSeries.rescale (-1 : K) f) = f := by
  rw [PowerSeries.rescale_rescale]; simp

theorem exists_not_eqv_point {X : Ctx p} {M : Mod X} (z : Pt M) (x : z.G.CC) : ∃ x', ¬ Eqv z.β x x' := by
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm z.G.CC (∑ i, ‖z.β (Pi.single i 1)‖)
  refine ⟨x + t, fun ⟨a, ha⟩ => ht.not_ge ?_⟩
  rw [add_left_cancel ha, (classesOfPoint_holds₂ p X M z).2.2.1]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, z.G.io_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) ((W71.Fn.norm_zc_eq (a i)).trans_le (a i).2)

theorem eq_zero_of_mulVec_eq_zero_of_rank_one {X : Ctx p} {M : Mod X} (z : Pt M) {r : ℕ} {Φ : Matrix (Fin r) (Fin M.R) (PowerSeries z.G.CC)}
    {x y : z.G.CC} {w v : Fin M.R → PowerSeries z.G.CC} (hm : z.m x = 1) (hw : w ∈ z.K x) (hne : Φ *ᵥ w ≠ 0)
    (hv : v ∈ z.K y) (h0 : Φ *ᵥ v = 0) (hE : Eqv z.β x y) : v = 0 := by
  have hcl := classesOfPoint_holds₂ p X M z
  obtain ⟨hops, -⟩ := discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm hcl.2.2.1
  obtain ⟨l0, l1, l2, -⟩ := Ch.pointMap_padicInt_linear hcl.2.2.1
  have hc : Ch.holomorphicClosureProperties z.β := ⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩
  obtain ⟨a, rfl⟩ := Ch.exponentEqv_symm hc hE
  obtain ⟨h1, h2⟩ := (Ch.mem_KK_iff_isEig_and_dd_eq_zero hc _ _ _ _).mp hv
  have h3 : es (z.β a) • v ∈ z.K (y + z.β a) := (Ch.mem_KK_iff_isEig_and_dd_eq_zero hc _ _ _ _).mpr ⟨Ch.isEig_es_smul hc h1 a, by
    rw [← mul_zero (es (z.β a)), ← h2, dd, dd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _⟩
  have hw0 : (⟨w, hw⟩ : z.K (y + z.β a)) ≠ 0 := fun e => hne (by
    rw [show w = 0 from congrArg Subtype.val e, mulVec_zero])
  obtain ⟨c, hc'⟩ := (finrank_eq_one_iff_of_nonzero' _ hw0).mp hm ⟨_, h3⟩
  have h4 : c • w = es (z.β a) • v := congrArg Subtype.val hc'
  have h5 : c • (Φ *ᵥ w) = 0 := by rw [← mulVec_smul, h4, mulVec_smul, h0, smul_zero]
  rw [(smul_eq_zero.mp h5).resolve_right hne, zero_smul] at h4
  exact (smul_eq_zero.mp h4.symm).resolve_left (expSeriesUnit (z.β a)).ne_zero

theorem vanishing_of_kernel_orthogonality (hA : Alg_Cut) (hK : Ker_Cut p) (hO : Orth_Cut p) (hI : Iso_Cut p) (hQ : Quo_Cut p) :
    Van_Cut p := by
  classical
  intro X A M z Q _ _ _ _ _ _ f hf hP hSt hKl hx hFr x hm w hw i
  obtain ⟨r, e, ξ, T', he, hv, hT⟩ := hQ X A M z Q f hf hP hSt hKl hFr
  obtain ⟨g, n, α, β, y, hM, hCu, -⟩ := GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p X.F X.g X.n X.α X.β X.x X.hyp.1.2.2.1 X.hyp.2.1 M.V
    M.ex.1 ⟨0, X.hyp.2.1.1⟩
  have hy : ∀ c, f (y c) = 1 := fun c => by
    obtain ⟨c', t, ht⟩ := hCu.1 c
    exact map_eq_one_of_mem_cyc_conj hf (hx c') ((ht ▸ TowerFormsPoints.KY.self_cyc (y c : X.F) :) : _ ∈ _ ⊓ _).1
  let s := gens α β y
  have hs : ∀ t, s t ∈ M.V := by rintro (t | t | t) <;> exact Subtype.mem _
  let u : ProPSurfaceGroupDuality.Gen g (n + 1) → (PowerSeries z.G.CC)ˣ := fun t => expSeriesUnit (z.β (M.ab (s t)))
  obtain ⟨hrel, hl1, hl2, hor⟩ := hO X M z g (n + 1) α β y u hM hCu fun _ => rfl
  let Φ : Matrix (Fin r) (Fin M.R) (PowerSeries z.G.CC) := Matrix.of fun j l => onZ z.G.io z.β (ξ j (M.b l))
  let a : Fin r → ProPSurfaceGroupDuality.Gen g (n + 1) → PowerSeries z.G.CC := fun j t => onZ z.G.io z.β (ξ j (s t))
  let ι := PowerSeries.rescale (-1 : z.G.CC)
  have hcl := classesOfPoint_holds₂ p X M z
  have hb0 : z.β 0 = 0 := by rw [hcl.2.2.1]; simp
  have ha : ∀ h v, Lift p z s h v → ∀ j, a j ⬝ᵥ h = (Φ *ᵥ v) j := fun h v hl j => by
    simp only [a, Φ, dotProduct, mulVec, of_apply, hl _, (hv _ (hs _)).1 j, ← restrictToSigmaHom_apply, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hdd : ∀ v, Φ *ᵥ v = 0 → dd z.β (fun l => M.ab (M.b l)) v = 0 := fun v h0 => by
    have e1 : ∀ l, es (z.β (M.ab (M.b l))) - 1 = ∑ j, Φ j l * (es (z.β (M.ab (e j))) - 1) := fun l => by
      have q := congrArg (restrictToSigmaHom z) (hv _ (M.b l).2).2.1
      simp only [map_sub, map_one, map_sum, map_mul, restrictToSigmaHom_th (discFunctionProperties_holds₃ p)] at q
      simpa only [restrictToSigmaHom_apply, Φ, of_apply] using q
    simp only [dd, e1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have q := congrFun h0 j
    simp only [mulVec, dotProduct, Pi.zero_apply] at q
    rw [← zero_mul (es (z.β (M.ab (e j))) - 1), ← q, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hw0 : Φ *ᵥ w = 0 := by
    by_contra hne
    obtain ⟨h, hh⟩ := hl1 w
    have hlin : ∀ (c : PowerSeries z.G.CC) k k' v v', Lift p z s k v → Lift p z s k' v' →
        Lift p z s (k + c • k') (v + c • v') := fun c k k' v v' q q' l => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q l, q' l, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hbf : ∀ (c : PowerSeries z.G.CC) (k k' : ProPSurfaceGroupDuality.Gen g (n + 1) → PowerSeries z.G.CC),
        ProPSurfaceGroupDuality.bf u h (fun t => ι ((k + c • k') t)) = ProPSurfaceGroupDuality.bf u h (fun t => ι (k t)) + ι c * ProPSurfaceGroupDuality.bf u h fun t => ι (k' t) :=
      fun c k k' => by
        simp only [ProPSurfaceGroupDuality.bf, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have hz0 : Lift p z s 0 0 := fun l => by simp
    have hsp : ∀ v ∈ Submodule.span (PowerSeries z.G.CC) {v | (∃ y, v ∈ z.K y) ∧ Φ *ᵥ v = 0}, ∀ k, Lift p z s k v →
        ProPSurfaceGroupDuality.bf u h (fun t => ι (k t)) = 0 := by
      obtain ⟨x', hx'⟩ := exists_not_eqv_point z x
      have h00 : ∀ k, Lift p z s k 0 → ProPSurfaceGroupDuality.bf u h (fun t => ι (k t)) = 0 := fun k hk =>
        hor x x' w hw 0 (Submodule.zero_mem _) hx' h k hh hk
      intro v hv'
      induction hv' using Submodule.span_induction with
      | mem v hv' =>
        obtain ⟨⟨y', hy'⟩, h0⟩ := hv'
        intro k hk
        by_cases hE : Eqv z.β x y'
        · obtain rfl := eq_zero_of_mulVec_eq_zero_of_rank_one z hm hw hne hy' h0 hE
          exact h00 k hk
        · exact hor x y' w hw v hy' hE h k hh hk
      | zero => exact h00
      | add v v' _ _ q q' =>
        intro k hk
        obtain ⟨k', hk'⟩ := hl1 v'
        have e1 := hlin (-1) _ _ _ _ hk hk'
        have e2 := hbf 1 (k + (-1 : PowerSeries z.G.CC) • k') k'
        rw [show v + v' + (-1 : PowerSeries z.G.CC) • v' = v by simp] at e1
        rw [q _ e1, q' _ hk'] at e2
        simpa using e2
      | smul c v _ q =>
        intro k hk
        obtain ⟨k', hk'⟩ := hl1 v
        have e1 := hlin (-c) _ _ _ _ hk hk'
        have e2 := hbf c (k + (-c) • k') k'
        rw [show c • v + (-c) • v = 0 by simp] at e1
        rw [h00 _ e1, q _ hk'] at e2
        simpa using e2
    have hz : ∀ j c, a j (ProPSurfaceGroupDuality.gx c) = 0 := fun j c => by
      simp only [a, s, gens, Sum.elim_inr, (he j).2.2.2 _ (hy c), ← restrictToSigmaHom_apply, map_zero]
    refine hne (funext fun j => (ha h w hh j).symm.trans (hA _ g (n + 1) r u a (fun k t => ι (a k t)) h hrel
      (fun c => ?_) (fun j c => ⟨hz j c, by simp only [hz, map_zero]⟩) (fun j k => hI X M z Q f g (n + 1) α β y u (ξ j)
        (ξ k) hf hP hKl hFr hM hy (fun _ => rfl) (he j).2 (he k).2) (fun h' hh' => ?_) j))
    · refine Units.ext ?_
      simp only [u, s, gens, Sum.elim_inr, (hKl _ (hy c)).2, hb0, expSeriesUnit, expSeries_zero₅, Units.val_one]
    · let k : ProPSurfaceGroupDuality.Gen g (n + 1) → PowerSeries z.G.CC := fun t => ι (h' t)
      let v : Fin M.R → PowerSeries z.G.CC := fun l => ∑ t, k t * onZ z.G.io z.β (M.D (s t) l)
      have hk : Lift p z s k v := fun _ => rfl
      have h0 : Φ *ᵥ v = 0 := funext fun j => by
        have q := congrArg ι (hh' j)
        simp only [dotProduct, map_sum, map_mul, map_zero, ι, rescale_neg_one_rescale_neg_one] at q
        rw [← ha k v hk j]
        exact q
      obtain ⟨Δ, hΔ, hmem⟩ := hK X M z r Φ T' (fun j l => by
        simpa only [restrictToSigmaHom_apply, Φ, of_apply] using EigensectionDuality₂.hol_restrictToSigmaHom (discFunctionProperties_holds₃ p) z (ξ j (M.b l))) hT v (hdd v h0) h0
      have e1 := hlin Δ _ _ _ _ hz0 hk
      have e2 := hbf Δ 0 k
      rw [zero_add, zero_add] at e1
      rw [zero_add, hsp _ hmem _ e1] at e2
      simp only [Pi.zero_apply, map_zero, k, ι, rescale_neg_one_rescale_neg_one] at e2
      have e3 : ProPSurfaceGroupDuality.bf u h (fun _ => 0) = 0 := by simp [ProPSurfaceGroupDuality.bf, dotProduct]
      rw [e3, zero_add] at e2
      exact (mul_eq_zero.mp e2.symm).resolve_left (EigensectionDuality₂.rescale_neg_one_ne_zero hΔ)
  have e1 : ∀ l, z.G.zp (M.ab (M.b l) i) = ∑ j, PowerSeries.constantCoeff (Φ j l) * z.G.zp (M.ab (e j) i) := fun l => by
    rw [(hv _ (M.b l).2).2.2 i, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    simp only [Φ, of_apply, Ch.onZ_const]
    rfl
  simp only [yB, W72.ev0, e1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have q := congrArg PowerSeries.constantCoeff (congrFun hw0 j)
  simp only [mulVec, dotProduct, Pi.zero_apply, map_sum, map_mul, map_zero] at q
  rw [← zero_mul (z.G.zp (M.ab (e j) i)), ← q, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.TowerNonFreeness
