import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Steps

open NumberField Filter RamanujanSelberg
open GeneralLinearForms.Link GeneralLinearForms.SatakeSystemBackground
open scoped ComplexConjugate
namespace GeneralLinearForms.MainStatements₂
namespace Sato
variable {K : Type} [Field K] [NumberField K]

theorem good (l : CuspidalRepLevelProperties K) (π : CuspidalRep K) : ∀ᶠ v in cofinite, Sat v π.form.φ (π.roots v) ∧ Satake {π} v (π.roots v) :=
  (l.invariants π).unramified.mono fun v h => ⟨(l.sat π v _).2 ⟨h.1, rfl⟩, by simpa [Isobaric.conductor] using h.1, by simp [Isobaric.roots]⟩

theorem release (l : CuspidalRepLevelProperties K) (π : CuspidalRep K) : ∃ c : ModelCorollaries.Statement.CuspFormAnyRank K, c.params =ᶠ[cofinite] π.roots ∧ (∃ f S, Par f S c.params) ∧ ∀ v, (c.params v).card = π.n := by
  have s := (good l π).mono fun _ h => h.1
  obtain ⟨F, h⟩ := (LanglandsGroupStatements.s_eig K).1 π.form (eventually_cofinite.1 s).toFinset π.roots fun v hv => by simpa using hv
  exact ⟨⟨π.n, π.pos, toReleaseK F⟩, (Finset.eventually_cofinite_notMem _).mono h, ⟨π.form, _, fun v hv => show Sat v _ (F.params v) from (h v hv).symm ▸ (by simpa using hv : Sat v π.form.φ (π.roots v))⟩,
    fun v => by simp [ModelCorollaries.Statement.CuspFormAnyRank.params]⟩

theorem sum_tensorMultiset (a b : Multiset ℂ) : (ten a b).sum = a.sum * b.sum := by
  have h (z : ℂ) : (b.map (z * ·)).sum = z * b.sum := by simpa using Multiset.sum_map_mul_left (s := b) (f := id) (a := z)
  simpa [ten, Multiset.sum_bind, h] using Multiset.sum_map_mul_right (s := a) (f := id) (a := b.sum)

theorem exp_neg_log_absNorm_eq_wave (t : ℝ) (v : Pl K) : Complex.exp (-(t * Real.log v.asIdeal.absNorm : ℝ) * Complex.I) = expImaginaryMul₂ (-t) (Real.log (q v)) := by simp [expImaginaryMul₂, q]

theorem core (l : CuspidalRepLevelProperties K) (s : IsobaricSumProperties K) (li : Lifts K) (r : LFunctionPoles₂.Rules (K := K) LanglandsGroupStatements.IsWeaklyAutomorphic (fun a => ∃ f S, Par f S a) LFunctionPoles₂.Complete)
    (a : ST.AllRanks K) (x : ST.Exponents K) (m : ℕ) (π : Fin m → CuspidalRep K) : ∃ t Γ, SatoTate π t Γ := by
  choose c e p n using release l
  have all : ∀ᶠ v in cofinite, ∀ i, (c (π i)).params v = (π i).roots v := eventually_all.2 fun i => e (π i)
  obtain ⟨t, Γ, tw, law, full⟩ := r.group (Fin m) (fun i => (π i).n) (fun i => (c (π i)).params) fun i => ⟨p _, .of_forall (n _)⟩
  obtain ⟨z, hz, po⟩ := r.lifts _ _ _ t Γ (fun i => r.cusp _ (p _)) law
  obtain ⟨co, g, hg, eq⟩ := law
  refine ⟨t, Γ, co, fun i ⟨k, k0, h⟩ => tw i ⟨k, k0, ?_⟩, ⟨g, ?_, eq.1, eq.2⟩, fun h d => (full (fun i => ⟨?_, ?_⟩) fun i j ij => ?_).1, fun d ρ P u h => ?_⟩
  · filter_upwards [h, all] with v h e using (e i).symm ▸ h
  · filter_upwards [hg, all] with v h e i
    rw [← e i, ← exp_neg_log_absNorm_eq_wave]
    exact h i
  · obtain ⟨α, h⟩ := (h i).1
    refine a.fourth _ (c α) ?_
    filter_upwards [e α, all, good l (π i)] with v e1 e2 ⟨_, k⟩
    have := congrArg Multiset.sum (li.of_tensor _ _ v _ _ k (li.of_dual _ v _ k)).2
    rw [← tensorDual₂, h, sum_tensorMultiset, ← map_multiset_sum, Complex.mul_conj'] at this
    have o := (li.of_one v).2
    simp only [Isobaric.roots, Multiset.add_bind, Multiset.singleton_bind] at o this
    rw [e1, e2, ← this, o]
    simp
  · obtain ⟨Y, y, j⟩ := (s.has {π i}).2.2
    refine (x _ _ ⟨Y, ?_, j⟩).2 (by simpa [Isobaric.exponents, CuspidalRep.HasDistinctExponents] using (h i).2)
    filter_upwards [y, all, good l (π i)] with v y e k using (e i).symm ▸ k.2.2 ▸ y
  · exact ((d ij).and_eventually all).mono fun v h => by simpa only [h.2] using h.1
  · have U : ∀ᶠ v in cofinite, ∀ i, ((z (LFunctionPoles₂.lg v) * (g v).1) i).1.charpoly.roots = (c (π i)).params v := hg.mono fun v h i => by
      rw [Pi.mul_apply, Submonoid.coe_mul, hz, Matrix.smul_mul, one_mul, ST.roots_smul, h i]
      simp only [ST.tw, Multiset.map_map]
      refine (Multiset.map_congr rfl fun w _ => ?_).trans (Multiset.map_id _)
      simp [LFunctionPoles₂.expImaginary, LFunctionPoles₂.lg, ← mul_assoc, ← Complex.exp_add]
    obtain ⟨T, ⟨-, -, L, -, w⟩, ct, -⟩ := po d ρ _ U
    rw [← s.pole P _ _ T ?_ w u, ct]
    · refine congrArg (Set.finrank ℂ) (Set.ext fun y => and_congr_right fun _ => forall_congr' fun b => ⟨fun k z' h' => ?_, fun k => k _ (hz b)⟩)
      rwa [show z' = z b from funext fun i => Subtype.ext ((h' i).trans (hz b i).symm)]
    · filter_upwards [U, all, eventually_all.2 fun i => good l (π i)] with v U e k
      exact (h v _ fun i => by rw [unitaryMatrixEigenvalues, U i, e i]; exact (k i).2).2

end Sato
theorem s_sato : St_sato := fun S li F _ _ =>
  Sato.core (S.level F) (S.sum F) (li F) ((LFunctionPoles₂.final.2 S.t).2 F) (S.par.satoTate F).1 (S.par.satoTate F).2
end GeneralLinearForms.MainStatements₂
