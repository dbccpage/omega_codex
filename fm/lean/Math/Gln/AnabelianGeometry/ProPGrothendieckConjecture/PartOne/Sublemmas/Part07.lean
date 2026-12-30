import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Part05
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.LocalPower
import Gln.AnabelianGeometry.Foundations.Curves.LocalPowerRoots.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField Module
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
open ProPGrothendieck.AbsoluteGenusZero.N.Pf
theorem c1_fin {k L : Type} [Field k] [Field L] [Algebra k L] (h : IsFunField k L) {x : L} (t : Transcendental k x) : FiniteDimensional k⟮x⟯ L :=
  let ⟨_, t0, a0⟩ := h.2.1; finiteDimensional_adjoin_of_isAlgebraic h (c1_alg t0 a0 t)
theorem c1_f0 {k L L' : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field L'] [Algebra k L'] [Algebra L L'] [IsScalarTower k L L'] (h : IsFunField k L) {q : ℕ}
    (c : PadicSections.O.CycCov (k := k) (F := L) q L') : c.f ≠ 0 := fun e => by
  obtain ⟨-, u, -, -, inf, -⟩ := PadicSections.V.CBaseT_base k L h
  obtain ⟨V⟩ := inf.nonempty
  obtain ⟨t, ht⟩ := u V
  have := c.div V t ht
  rw [e, map_zero] at this
  exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) this.symm
variable {l : ℕ} [Fact l.Prime] {Ω κ F F' : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] [Field F'] [Algebra Ω F'] [Algebra F F'] [IsScalarTower Ω F F'] {b : ConstantFieldWithResidueMap l Ω κ}
theorem gauss_algebraMap_iff_comap (t : F) (V' : ValuationSubring F') : LiesOverGaussPoint₂ b (algebraMap F F' t) V' ↔ LiesOverGaussPoint₂ b t (V'.comap (algebraMap F F')) := by
  unfold PadicSections.G.LocalCurveModels.LiesOverGaussPoint₂
  simp only [ValuationSubring.mem_comap, valuation_comap_eq_one_iff₂, map_sub, ← IsScalarTower.algebraMap_apply]
theorem c1_rc (M : GaussModel b F) (i : Fin M.n) (c : b.O) : algebraMap Ω F c ∈ M.V i ∧ M.red i (algebraMap Ω F c) = algebraMap κ (M.Fb i) (b.r c) := by
  have cm : algebraMap Ω F c.1 ∈ M.V i := (((M.ff.2.2.2 _).2 ⟨i, rfl⟩ : LiesOverGaussPoint₂ b M.t (M.V i)).1 _).2 c.2
  refine ⟨cm, ?_⟩
  unfold GaussModel.red
  rw [dif_pos cm]
  exact (M.rd i).2.2.2 c cm
theorem c1_tr (M : GaussModel b F) (i : Fin M.n) : Transcendental κ (M.red i M.t) := fun alg => by
  obtain ⟨cb, e⟩ := (M.rd i).1.2.2 _ alg
  obtain ⟨c, rfl⟩ := b.ok.2.1 cb
  have gs : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 _).2 ⟨i, rfl⟩
  have tm : M.t ∈ M.V i := by
    have := gs.2 0 b.O.zero_mem
    rw [map_zero, sub_zero] at this
    exact mem_V_of_valuation_eq_one M i this
  refine red_ne_zero_of_valuation_eq_one₂ M i _ (gs.2 c.1 c.2) ?_
  rw [gaussModel_red_sub M i _ _ tm (c1_rc M i c).1, ← e, (c1_rc M i c).2, sub_self]
theorem c1_or (M : GaussModel b F) {f : F} (f0 : f ≠ 0) : ∃ (c0 : Fin M.n → Ω) (E : ∀ i, HDiv κ (M.Fb i)), (∀ i, (M.V i).valuation (algebraMap Ω F (c0 i) * f) = 1) ∧
    ∀ i, IsPrincipalDivisorOf (M.red i (algebraMap Ω F (c0 i) * f)) (E i) := by
  have : IsAlgClosed κ := b.ok.1.2.1
  choose c0 h0 using fun i => (hM1 l Ω κ F b M M.t (Or.inl rfl)).2.1 i f f0
  choose E hE using fun i => (PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1).2.2.1 _ (red_ne_zero_of_valuation_eq_one₂ M i _ (h0 i))
  exact ⟨c0, E, h0, fun i => ⟨red_ne_zero_of_valuation_eq_one₂ M i _ (h0 i), hE i⟩⟩
theorem c1_loc (M : GaussModel b F) (M' : GaussModel b F') {q : ℕ} (hq : q.Prime) (ql : q ≠ l) (c : PadicSections.O.CycCov (k := Ω) (F := F) q F') (ur : IsUnramifiedOnSpecialFibres b F q) (ht : M'.t = algebraMap F F' M.t)
    {w : Fin M'.n} {i : Fin M.n} (ov : (M'.V w).comap (algebraMap F F') = M.V i) : ∃ n : ℕ, 0 < n ∧
    finrank κ⟮M'.red w M'.t⟯ (M'.Fb w) = finrank κ⟮M.red i M.t⟯ (M.Fb i) * n ∧ ((¬ ∃ h, (M.V i).valuation (h ^ q / c.f - 1) < 1) → q ≤ n) ∧
    ((n = 1 ∨ (n = q ∧ ¬ ∃ h, (M.V i).valuation (h ^ q / c.f - 1) < 1)) → ∀ g g' : ℕ, IsGenus κ (M.Fb i) g → IsGenus κ (M'.Fb w) g' → (g' : ℤ) - 1 = n * ((g : ℤ) - 1)) := by
  have aΩ : IsAlgClosed Ω := b.ok.1.1
  have aκ : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨q', hq', -⟩ := (hM7 l Ω κ F' b M' F M (IsScalarTower.toAlgHom Ω F F') w).2 i ov
  letI : Algebra (M.Fb i) (M'.Fb w) := q'.toRingHom.toAlgebra
  have tw : IsScalarTower κ (M.Fb i) (M'.Fb w) := IsScalarTower.of_algebraMap_eq fun x => (q'.commutes x).symm
  have fdF : FiniteDimensional F F' := Module.finite_of_finrank_pos (c.deg ▸ hq.pos)
  have hV : ∀ x, x ∈ M.V i → algebraMap F F' x ∈ M'.V w := fun x m => by rw [← ov] at m; exact m
  have rd : ∀ a, M'.red w (algebraMap F F' a) = algebraMap (M.Fb i) (M'.Fb w) (M.red i a) := hq'
  have fd : FiniteDimensional (M.Fb i) (M'.Fb w) := c1_fd (M.V i) (M'.V w) hV (M.R i) (M'.R w) (M'.rd w).2.2.1 fun x h => by
    have := rd x.1
    unfold GaussModel.red at this
    rwa [dif_pos h, dif_pos x.2] at this
  have f0 : c.f ≠ 0 := c1_f0 M.ff.1 c
  obtain ⟨c0, E, h0, hE⟩ := c1_or M f0
  have dv : ∀ W, (q : ℤ) ∣ E i W := fun W => ur M c.f (fun w => E w.1 w.2) ⟨c.D, f0, c.div⟩ (fun j => ⟨c0 j, E j, hE j, fun _ => rfl⟩) ⟨i, W⟩
  obtain ⟨c1, hc1⟩ := IsAlgClosed.exists_pow_nat_eq (c0 i) hq.pos
  have py : (algebraMap Ω F' c1 * c.y) ^ q = algebraMap F F' (algebraMap Ω F (c0 i) * c.f) := by
    rw [mul_pow, c.pow, ← map_pow, hc1, map_mul, ← IsScalarTower.algebraMap_apply]
  have vy : (M'.V w).valuation (algebraMap Ω F' c1 * c.y) = 1 := valuation_eq_one_of_pow_eq_one₄ _ hq.ne_zero (by rw [← map_pow, py, ← valuation_comap_eq_one_iff₂, ov]; exact h0 i)
  have ry : M'.red w (algebraMap Ω F' c1 * c.y) ^ q = algebraMap (M.Fb i) (M'.Fb w) (M.red i (algebraMap Ω F (c0 i) * c.f)) := by
    rw [← gaussModel_red_pow₂ M' w _ (mem_V_of_valuation_eq_one M' w vy), py, rd]
  have np : (¬ ∃ h, (M.V i).valuation (h ^ q / c.f - 1) < 1) → ∀ η, η ^ q ≠ M.red i (algebraMap Ω F (c0 i) * c.f) := fun no η e => no (by
    obtain ⟨hh, rfl⟩ := (M.rd i).2.2.1 η
    have r1 : M.red i hh.1 = M.R i hh := by unfold GaussModel.red; rw [dif_pos hh.2]
    have n1 := (c1_v1 _).1 (h0 i)
    have lt : (M.V i).valuation (hh.1 ^ q - algebraMap Ω F (c0 i) * c.f) < 1 := valuation_lt_one_of_red_eq_zero₂ M i _ (sub_mem (pow_mem hh.2 q) n1.2.1) (by
      rw [gaussModel_red_sub M i _ _ (pow_mem hh.2 q) n1.2.1, gaussModel_red_pow₂ M i _ hh.2, r1, e, sub_self])
    refine ⟨hh.1 / algebraMap Ω F c1, ?_⟩
    have a0 : algebraMap Ω F (c0 i) ≠ 0 := (mul_ne_zero_iff.1 n1.1).1
    have e1 : (hh.1 / algebraMap Ω F c1) ^ q / c.f - 1 = (hh.1 ^ q - algebraMap Ω F (c0 i) * c.f) / (algebraMap Ω F (c0 i) * c.f) := by
      rw [div_pow, ← map_pow, hc1]; field_simp
    rw [e1, map_div₀, h0 i, div_one]
    exact lt)
  refine ⟨finrank (M.Fb i) (M'.Fb w), finrank_pos, ?_, fun no => (c1_np hq ry (np no)).1, ?_⟩
  · have := c1_tw (k := κ) (E := M.Fb i) (E' := M'.Fb w) (M.red i M.t)
    rw [← rd, ← ht] at this
    exact this
  · rintro (e | ⟨e, no⟩) g g' hg hg'
    · have := PadicSections.V.hurwitz_cyclic_cover κ (M.Fb i) (M'.Fb w) (M.rd i).1 (M'.rd w).1 1 (by simp) ⟨1, 1, 0, by simp, fun V t ht => by simp, c1_one e, e⟩ g g' hg hg'
      rw [e]; exact this
    · have cp : CharP κ l := ((hM0 l Ω F).2 κ b).1
      have qκ : (q : κ) ≠ 0 := fun z => ql ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 ((CharP.cast_eq_zero_iff κ l q).1 z)).symm
      have eD : q • (E i).mapRange (· / (q : ℤ)) (by simp) = E i := Finsupp.ext fun W => by
        rw [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]; exact Int.mul_ediv_cancel' (dv W)
      have := PadicSections.V.hurwitz_cyclic_cover κ (M.Fb i) (M'.Fb w) (M.rd i).1 (M'.rd w).1 q qκ ⟨_, _, (E i).mapRange (· / (q : ℤ)) (by simp), ry, eD.symm ▸ (hE i).2, (c1_np hq ry (np no)).2 e, e⟩ g g' hg hg'
      rw [e]; exact this
end ProPGrothendieck.PlaceModelReduction.L.K
