import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.WeilGroupDegree
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.ResidueDegrees
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.LocallyCompact

open NumberField Filter Topology
open QuaternionForms (WeilGroup)
open QuaternionForms.Weil.Numbers

namespace GeneralLinearForms.LocalLanglandsComparisonSteps
open LocalLanglandsTheory (Qb GQ)
open GeneralLinearForms.Local GeneralLinearForms.LocalBijection
open GeneralLinearForms.Deligne (Weil)
open GeneralLinearForms.LanglandsGroupStatements (primeDegreeK)

theorem s_weil : St_weil := by
  intro x p i h
  have T := LocalCoefficients.wlf.weil
  let ι := i.toRatAlgHom
  obtain ⟨inj, dg, -⟩ := Langlands.s_deg' p ι
  have hP : x.P = place ι := Ideal.ext fun a => (h a).trans (mem_place (τ := ι)).symm
  have pl : PlaceOf (emb x i) x.v := fun a => by rw [← x.ov]; exact h _
  have ov (w σ) : Over i w σ ↔ σ = res ι w :=
    ⟨fun k => AlgEquiv.ext fun a => i.injective ((k a).trans (res_apply ι w a).symm), fun k a => k ▸ res_apply ι w a⟩
  have fx (w) : w ∈ Weil (emb x i) ↔ res ι w ∈ CharactersWithLocalConditions.Gal x.k := by
    simp only [Weil, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff, CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff, Subtype.forall]
    exact forall₂_congr fun a _ => by rw [← i.injective.eq_iff, (ov w _).2 rfl a]; rfl
  set f := primeDegreeK x.v
  have hq : GaloisComparison.qq x.k x.P = (p : ℕ) ^ f := (T.phi x).2.2.2.trans (Twisted.DecompositionGroups₂.norm_eq pl)
  have f0 : 0 < f := Nat.pos_of_ne_zero fun z => (T.phi x).2.2.1.ne' (hq.trans (by rw [z, pow_zero]))
  have isDeg (σ n) : WeilDeligneTheory.IsDeg x.k x.P σ n ↔ σ ∈ CharactersWithLocalConditions.Gal x.k ∧ ∃ w, WeilGroup.deg w = f * n ∧ res ι w = σ := by
    rw [← dg f σ n f0, ← hq, ← hP]; rfl
  have dv (w : Weil (emb x i)) : ∃ n, WeilGroup.deg w.1 = f * n ∧ WeilDeligneTheory.IsDeg x.k x.P (res ι w) n := by
    obtain ⟨n, hn⟩ := (@Pairs.s_degrees x.k _ _ (Proofs₂.AdeleRingTopology.main _) p _ _ pl).1 (w, 1) w.2
    exact ⟨n, hn, (isDeg _ _).2 ⟨(fx _).1 w.2, w, hn, rfl⟩⟩
  have de (w : Weil (emb x i)) : WeilGroup.deg w.1 = f * WeilDeligneTheory.deg x.k x.P (res ι w) := by
    obtain ⟨n, a, b⟩ := dv w
    rw [T.uniq x _ n b, a]
  let r : Weil (emb x i) →* x.W := ((res ι).comp (Weil (emb x i)).subtype).codRestrict _ fun w => (T.mem x _).2 ((dv w).imp fun _ => And.right)
  have bij : Function.Bijective r := ⟨fun a b k => Subtype.ext (inj (congrArg Subtype.val k)), fun σ => by
    obtain ⟨n, k⟩ := (T.mem x _).1 σ.2
    obtain ⟨g, w, -, e⟩ := (isDeg _ _).1 k
    exact ⟨⟨w, (fx w).2 (e ▸ g)⟩, Subtype.ext e⟩⟩
  refine ⟨pl, MulEquiv.ofBijective r bij, fun w σ => ov w σ, fun g s => ?_, fun n ρ ⟨N, _, k⟩ => ?_⟩
  · change Complex.exp (-s * (-WeilGroup.deg (toWeil g).1 : ℤ) * _) = WeilDeligneTheory.nrm x.k x.P s (res ι (toWeil g))
    rw [WeilDeligneTheory.nrm, hq, de, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (pow_pos p.2.pos f).ne'), ← Complex.natCast_log, Nat.cast_pow, Real.log_pow]
    congr 1; push_cast; ring
  ·
    have o : IsOpen {w : Weil (emb x i) | WeilGroup.deg w.1 = 0 ∧ res ι w ∈ CharactersWithLocalConditions.Gal N} :=
      ((isOpen_discrete {0}).preimage (continuous_deg.comp continuous_subtype_val)).inter
        (N.fixingSubgroup_isOpen.preimage ((continuous_res ι).comp continuous_subtype_val))
    refine continuous_of_continuousAt_one (ρ.comp r) ((continuousAt_const (y := 1)).congr (eventually_of_mem (o.mem_nhds ⟨rfl, ?_⟩) fun w ⟨a, b⟩ => (k (r w) ?_ b).symm))
    · simp
    · exact (T.ker x _ (r w).2).1.1 ((mul_eq_zero.1 ((de w).symm.trans a)).resolve_left (by omega))

end GeneralLinearForms.LocalLanglandsComparisonSteps
