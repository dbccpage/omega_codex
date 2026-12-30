import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.ConstantClassStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.EigensectionMultiplication

namespace AbsoluteGrothendieck.ConstantClassPlane.Top
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem antitone_torsionVanishingSubspace_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) : Antitone fun k => z.TorsionVanishingSections k x := by
  intro k l hkl
  refine Submodule.span_mono fun w hw => ⟨hw.1, fun ψ hψ => hw.2 ψ fun a => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [pow_add, pow_mul, hψ, one_pow]

theorem mem_and_val_eq_zero_of_mem_torsionVanishing_atEveryPrime (hF : FunAuxiliaryStatement p) (hC : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) (k : ℕ)
    {w : Fin M.R → PowerSeries z.G.CC} (hw : w ∈ z.TorsionVanishingSections k x) :
    w ∈ z.K x ∧ ∀ ψ : AddChar M.B z.G.CC, (∀ a, ψ a ^ p ^ k = 1) → ∀ r, val z.β ψ (w r) = 0 := by
  have hc := hC X M z
  have hf := hF z.G.CC z.G.io M.h z.β z.G.io_norm hc.2.2.1
  have hH : ∀ v ∈ z.K x, ∀ r, Hol z.β (v r) := fun v hv => (((hc.2.2.2.2.2.2.1 x).2.1 v).mp hv).1.1
  have hCc : ∀ c : z.G.CC, Hol z.β (PowerSeries.C c) := fun c r _ =>
    ⟨{0}, fun _ => PowerSeries.C c, by simp [PtAtEveryPrime.β, form, expSeries_zero₅], fun _ _ => convergent_C r c⟩
  induction hw using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨zero_mem _, fun ψ hψ r => by
      simpa using (hf.2.1 ψ (tors_of_pow_prime_pow_eq_one_atEveryPrime z hC hψ)).2.2.2.1 0⟩
  | add a b _ _ ha hb => exact ⟨add_mem ha.1 hb.1, fun ψ hψ r => by
      rw [Pi.add_apply, ((hf.2.1 ψ (tors_of_pow_prime_pow_eq_one_atEveryPrime z hC hψ)).2.2.1 _ _ (hH a ha.1 r) (hH b hb.1 r)).1, ha.2 ψ hψ,
        hb.2 ψ hψ, add_zero]⟩
  | smul c a _ ha => exact ⟨Submodule.smul_mem _ _ ha.1, fun ψ hψ r => by
      rw [Pi.smul_apply, PowerSeries.smul_eq_C_mul,
        ((hf.2.1 ψ (tors_of_pow_prime_pow_eq_one_atEveryPrime z hC hψ)).2.2.1 _ _ (hCc c) (hH a ha.1 r)).2, ha.2 ψ hψ, mul_zero]⟩

theorem constantClassDimensionBound_of_parts_atEveryPrime (hF : FunAuxiliaryStatement p) (hC : ClassesOfPointAtEveryPrime p) (hB : BaseChangeStatement p) (hBu : Build_Cut_atEveryPrime p) (hI : Inv_Cut_atEveryPrime p)
    (hK : GramInverseNormBoundAtEveryPrime p) (hL : Line_Cut_atEveryPrime p) : ConstantClassDimensionBoundAtEveryPrime p := by
  intro X M z x hfull hperf hx hη
  obtain ⟨D, φ, hφ, hβ, hT, hδ, hxx⟩ := hBu X M z x hfull hperf hx hη
  obtain ⟨h1, h2⟩ := dim_eq_two_mul_finrank_kerY_atEveryPrime hI hK hL _ _ D
  have hc := hC X M z
  have hf := hF z.G.CC z.G.io M.h z.β z.G.io_norm hc.2.2.1
  obtain ⟨xs, ws, i0, he, -⟩ := hc.1
  have hbc := (hB z.G.CC D.K z.G.io φ M.h M.R z.β z.T xs ws z.G.io_norm hφ hc.2.2.1 he).2
    (fun r => M.ab (M.b r)) x
  have hβ' : D.β = fun a => φ (z.β a) := funext hβ
  have hKx : D.Kx = KK (fun a => φ (z.β a)) (z.T.map (PowerSeries.map φ)) (fun r => M.ab (M.b r)) (φ x) := by
    rw [PlaneClassDataAtEveryPrime.Kx, hT, hβ', hxx, funext hδ]
  have hm : D.m = z.m x := by rw [PlaneClassDataAtEveryPrime.m, hKx]; exact hbc.2
  have hsp : D.Kx = Submodule.span D.K (mapSeriesVector φ '' (z.K x : Set (Fin M.R → PowerSeries z.G.CC))) := hKx.trans hbc.1
  have := (hc.2.2.2.2.2.2.1 x).1
  have hYK : z.KY x ≤ z.K x := Submodule.span_le.mpr fun _ h => h.1
  have : FiniteDimensional z.G.CC (z.KY x) := Submodule.finiteDimensional_of_le hYK
  have hY0 : ∀ w ∈ z.KY x, ∀ r, PowerSeries.constantCoeff (w r) = 0 := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem x hx => exact hx.2
    | zero => simp
    | add a b _ _ ha hb => exact fun r => by simp [ha r, hb r]
    | smul c a _ ha => exact fun r => by simp [ha r]
  have hKY : D.KernelZeroConstantTerm = Submodule.span D.K (mapSeriesVector φ '' (z.KY x : Set (Fin M.R → PowerSeries z.G.CC))) := by
    refine le_antisymm (fun w hw => ?_) (Submodule.span_le.mpr ?_)
    · obtain ⟨a, b⟩ := (mem_kerY_iff_atEveryPrime D w).mp hw
      exact Submodule.span_mono (Set.image_mono Submodule.subset_span) (mem_span_mapSeriesVector_of_constantCoeff φ (z.K x) w (hsp ▸ a) b)
    · rintro _ ⟨v, hv, rfl⟩
      refine (mem_kerY_iff_atEveryPrime D _).mpr ⟨hsp ▸ Submodule.subset_span ⟨v, hYK hv, rfl⟩, fun r => ?_⟩
      rw [mapSeriesVector, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0 v hv r, map_zero]
  have hr : Module.finrank D.K D.KernelZeroConstantTerm = Module.finrank z.G.CC (z.KY x) := by rw [hKY]; exact (finrank_span_mapSeriesVector φ _).2
  rw [hm, hr] at h1
  refine ⟨h1.le, ?_⟩
  by_contra hne
  push Not at hne
  have hJY : ∀ k, z.TorsionVanishingSections k x ≤ z.KY x := fun k w hw => by
    obtain ⟨a, b⟩ := mem_and_val_eq_zero_of_mem_torsionVanishing_atEveryPrime hF hC z x k hw
    refine Submodule.subset_span ⟨a, fun r => ?_⟩
    rw [← hf.2.2.2.2.1 _ ((((hc.2.2.2.2.2.2.1 x).2.1 w).mp a).1.1 r)]
    exact b 1 (fun _ => by simp) r
  have hall : ∀ k, z.KY x ≤ z.TorsionVanishingSections k x := fun k => by
    obtain ⟨l, hl, hl'⟩ := hne k
    have : z.TorsionVanishingSections l x = z.KY x := Submodule.eq_of_le_of_finrank_le (hJY l) (by omega)
    exact this ▸ antitone_torsionVanishingSubspace_atEveryPrime z x hl
  have hs : ∀ w ∈ z.KY x, ∀ r, ∃ v', Hol z.β v' ∧ w r = PowerSeries.X * v' := fun w hw r =>
    hf.2.2.2.2.2.1 _ ((((hc.2.2.2.2.2.2.1 x).2.1 w).mp (hYK hw)).1.1 r) fun ψ hψ => by
      obtain ⟨k, hk⟩ := hψ.1
      exact (mem_and_val_eq_zero_of_mem_torsionVanishing_atEveryPrime hF hC z x k (hall k hw)).2 ψ hk r
  have hf' := D.hFun D.K D.io M.h D.β D.io_norm D.β_lin
  have hCc : ∀ c : D.K, Hol D.β (PowerSeries.C c) := fun c r _ =>
    ⟨{0}, fun _ => PowerSeries.C c, by simp [hβ, PtAtEveryPrime.β, form, expSeries_zero₅], fun _ _ => convergent_C r c⟩
  have h0 := h2 fun w hw r => by
    rw [hKY] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨v', a, b⟩ := hs v hv r
      exact ⟨_, hβ' ▸ hol_map_of_isometry φ hφ z.β a, by rw [mapSeriesVector, b, map_mul, PowerSeries.map_X]⟩
    | zero => exact ⟨_, hCc 0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, a1, a2⟩ := ha
      obtain ⟨u', b1, b2⟩ := hb
      exact ⟨u + u', fun t ht => (hf'.1 t ht _ _ (a1 t ht) (b1 t ht)).1, by rw [Pi.add_apply, a2, b2, mul_add]⟩
    | smul c a _ ha =>
      obtain ⟨u, a1, a2⟩ := ha
      exact ⟨PowerSeries.C c * u, fun t ht => (hf'.1 t ht _ _ (hCc c t ht) (a1 t ht)).2.1, by
        rw [Pi.smul_apply, a2, PowerSeries.smul_eq_C_mul]; ring⟩
  rw [hm] at h0
  exact absurd hx (by rw [PtAtEveryPrime.Cl, h0]; exact lt_irrefl 0)

end

end AbsoluteGrothendieck.ConstantClassPlane.Top
