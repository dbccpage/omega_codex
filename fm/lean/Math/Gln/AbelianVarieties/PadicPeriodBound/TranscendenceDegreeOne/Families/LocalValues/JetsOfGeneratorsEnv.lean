import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.FrameLeftInverseEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.LinkedEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.Tameness

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
open MumfordTateTateForms.LU (PadicSubfieldElementCondition)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S MumfordTateTateForms.LG TranscendenceDegreeOne.E.Cx TranscendenceDegreeOne.E.Cx.Pt
open MumfordTateTateForms.LU (ExtendsOnConstants RelatedPadicPoints ExtendsTaylorMap exists_extendsTaylorMap_X_eq vlift exists_algebraic_approximation_coeff exists_separated_branches exists_left_inverse_up_to_prime_pow exists_lagrange_interpolation_mod_ideal exists_mul_factorial_eq_p_pow)
open MvPowerSeries (coeff constantCoeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
variable {ι κ Sh : ExponentialSizeIndexSets c.b} {e e' : BoxSides c.b c.V} {m m' : ℕ → ℕ} {u : c.S.X ((ι.mul c.β).mul e.ix)} {u' : c.S.X ((ι.mul c.β).mul e'.ix)} {Λ : π.Loc} {z z' : π.w.S.X (Λ.I ι)}
namespace Cx.Pt.Loc
variable (Λ) (Ψ : ∀ j, Sh.ι j → (c.X j).S →+* ℂ_[p])
def χ (j : ℕ) (q : (Sh.mul Λ.a.ix).ι j) : ChW p Λ.o.ix c.cov j := (jH _).comp (π.TT (Ψ j q.1) (sf (Λ.w j) q.2))
def ph (j : ℕ) (x : Λ.Sh.ι j) := sg (π.φ j) (Λ.sh j x)
variable (m ι e) in
def cM : Mat π.o.O ((ι.mul Λ.o.ix).mul (Sh.mul Λ.a.ix)) ((ι.mul c.β).mul e.ix) := fun j y s =>
  coeff (mon y.1.2) (π.o.rs j (π.TT (Ψ j y.2.1) (sf (Λ.w j) y.2.2) (gn p c j (m j) (e.e j) _ y.1.1 s)))
variable (m) in
def Tm : Prop := (∀ᶠ j in c.UU, Λ.N j * ∑ u, Λ.a.e j u ≤ m j) ∧ Lil c.b (m ·) (π.r ·)
variable (m) in
abbrev bs (x : c.S.SubobjectSequence ((ι.mul c.β).mul e.ix)) (j q) := ReducedImageSubmodule π.w (Λ.χ Ψ j q) (gn p c j (m j) (e.e j) _) (x j)
abbrev V (u : c.S.X ((ι.mul c.β).mul e.ix)) (z : π.w.S.X (Λ.I ι)) := Vw u (Λ.χ Λ.ph) z
theorem iw : ∀ᶠ j in c.UU, π.FrameCondition₂ j (Λ.N j) (Λ.w j) := Λ.eq.mono fun _ h u β => p_coeff (p := p) _ β ▸ (h.2 u).2 β
theorem gp : ∀ᶠ j in c.UU, ∀ x, π.PointHomLaws (Λ.ph j x) := π.tot.mono fun _ h _ => (h.1.sg _).1
theorem tm : Λ.Tm fun j => (Λ.N j + 1) * ∑ u, Λ.a.e j u := ⟨.of_forall fun _ => Nat.mul_le_mul_right _ (Nat.le_succ _), by
  simpa [Lil, Finset.mul_sum, Finset.sum_div] using tendsto_finset_sum Finset.univ fun u _ => Λ.tame u⟩
theorem psi : ∀ᶠ j in c.UU, ∀ (e : c.V → ℕ) x (y : ExponentBox₅ e), Λ.ψ j (c.cov.fr j x * c.cov.y j (.monomial (mon y) 1)) =
    blockDiagonal fun q => Λ.χ Λ.ph j q (c.cov.fr j x * c.cov.y j (.monomial (mon y) 1)) := (Λ.eq.and π.tot).mono fun j ⟨h, G, _⟩ e x y => by
  obtain ⟨T, hT⟩ : ∃ T : c.cov.S j →+* Matrix ((Λ.o.ix.mul Λ.B).ι j) ((Λ.o.ix.mul Λ.B).ι j) ℂ_[p], ∀ s, T s = blockDiagonal fun q => Λ.χ Λ.ph j q s :=
    ⟨(blockDiagonalRingHom (Λ.o.ix.ι j) (Λ.B.ι j) ℂ_[p]).comp (Pi.ringHom (Λ.χ Λ.ph j)), fun _ => rfl⟩
  have a : ∀ f, c.embedIntoCoverHom j f ∈ (Λ.ψ j).eqLocus T := fun f => show _ = _ by
    rw [hT, ← c.em_eq, h.1 f, c.em_eq]
    exact congrArg blockDiagonal (funext fun q => congrArg (jm (Λ.o.e j)) (((G.sg (Λ.sh j q.1)).1.T_em (w := sf (Λ.w j) q.2) f).trans ((G.sg _).2 f)).symm)
  have a' : ∀ u, c.cov.y j (.X (Sum.inr u)) ∈ (Λ.ψ j).eqLocus T := fun u => show _ = _ by
    rw [hT, (h.2 u).1]
    exact congrArg blockDiagonal (funext fun q => congrArg (jm (Λ.o.e j)) ((G.sg (Λ.sh j q.1)).1.T_X (w := sf (Λ.w j) q.2) u).symm)
  rw [← hT, c.gen_eq]
  exact (mul_mem (mul_mem (a _) (prod_mem fun u _ => pow_mem (a' u) _)) (prod_mem fun _ _ => pow_mem (a _) _) : _ ∈ (Λ.ψ j).eqLocus T)
variable {Λ Ψ}
theorem Tm.add (h : Λ.Tm m) (l : Lil c.b (m' ·) (π.r ·)) : Λ.Tm (m + m') := ⟨h.1.mono fun _ a => a.trans (Nat.le_add_right _ _), by simpa [Lil, add_div] using Tendsto.add h.2 l⟩
theorem nearModuleBound_of_has_generators (G : ∀ᶠ j in c.UU, ∀ x, π.PointHomLaws (Ψ j x)) (T : Λ.Tm m) (l : ∀ᶠ j in c.UU, ∀ u, e.e j (Sum.inr u) ≤ Λ.a.e j u) {F : c.cov.FamiliesOverIndex c.S ι} {x}
    (h : ∀ᶠ j in c.UU, (F j).Has (c.cov.gen j _ (e.e j)) (x j)) : UnB F (Λ.χ Ψ) (Λ.bs m Ψ x) := by
  filter_upwards [G, T.1, l, h, Λ.iw] with j G T l h i q
  exact ⟨(G _).frame_leftInverse_condition (i.sf _), nearModule_condition_of_has (h.smul _) fun _ _ => Pw.jetMatrix_integral ((G _).generator_mem_integralSeries (i.sf _) l T _ _) _ _⟩
theorem mon_z {o : Fin n → ℕ} (h : ∀ i, 0 < o i) {R : Type} [CommRing R] (F : PS n R) (y) : jm o F y (fun i => ⟨0, h i⟩) = coeff (mon y) F := by
  rw [jetMatrix_apply₂, show mon (fun i => ⟨0, h i⟩ : ExponentBox₅ o) = 0 from Finsupp.ext fun _ => rfl, if_pos zero_le, tsub_zero]
theorem cM_le (x : c.S.SubobjectSequence ((ι.mul c.β).mul e.ix)) (j) : (π.w.D.r j _ (x j)).map (Λ.cM ι e m Ψ j) ≤ Sub.pi (Λ.bs m Ψ x j) := map_le_pi fun q => by
  refine le_trans (le_of_eq ?_) (le_pi_map (S := fun _ => π.w.D.r j _ (x j)) ((via (Λ.χ Ψ j q) (gn p c j (m j) (e.e j) (ι.ι j))).map (π.o.rd j)) fun i => ⟨0, Λ.o.pos j i⟩)
  congr 1; ext y s
  exact ((Pw.residue_jetMatrix (F := π.TT (Ψ j q.1) (sf (Λ.w j) q.2) (gn p c j (m j) (e.e j) _ y.1 s)) y.2 _).trans (mon_z (Λ.o.pos j) _ _)).symm
abbrev LocalJetData (Λ : π.Loc) (e) := Λ.SidesAgreeExceptOrderOne e fun _ => False
theorem SidesAgreeExceptOrderOne.le (X : Λ.LocalJetData e) : ∀ᶠ j in c.UU, ∀ u, e.e j (Sum.inr u) ≤ Λ.a.e j u := X.2.mono fun _ h u => (h.1 u).ge
variable {Ψ : ∀ j, c.β.ι j → (c.X j).S →+* ℂ_[p]} {f : ∀ j, (c.X j).G ↪ c.β.ι j} (R : Le' (c := c) 4 1 (π.r ·))
variable (Λ f) in
def emb (j : ℕ) : Λ.B.ι j ↪ (c.β.mul Λ.a.ix).ι j := ((Λ.sh j).trans (f j)).prodMap (.refl _)
variable (π) in
theorem ex_tot : ∃ (Ψ : ∀ j, c.β.ι j → (c.X j).S →+* ℂ_[p]) (f : ∀ j, (c.X j).G ↪ c.β.ι j), ∀ᶠ j in c.UU, π.Tot j (Ψ j) (f j) := by
  have : ∀ j, ∃ Ψ f, (∃ Ψ f, π.Tot j Ψ f) → π.Tot j Ψ f := fun j => (Classical.em _).elim (fun ⟨Ψ, f, h⟩ => ⟨Ψ, f, fun _ => h⟩) fun h =>
    ⟨fun _ => π.φ j, ⟨fun σ => (c.eβ j).symm (σ, (c.eβ j (Classical.arbitrary _)).2), fun _ _ h => by simpa using h⟩, fun a => (h a).elim⟩
  choose Ψ f h using this
  exact ⟨Ψ, f, π.tot.mono fun j a => h j a.2⟩
variable (Λ) in
theorem exists_card_index_le_const_mul : ∃ C : ℝ, ∀ᶠ j in c.UU, (card ((c.β.mul Λ.a.ix).ι j) : ℝ) ≤ C * card (Λ.B.ι j) := let ⟨C, h⟩ := Λ.share
  ⟨(C * c.d₀ : ℕ), h.mono fun j h => by
    rw [card_prod, card_prod, card_congr (c.eβ j), card_prod, Fintype.card_fin]
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)).trans_eq (by ring)⟩
theorem χ_emb (H : ∀ᶠ j in c.UU, π.Tot j (Ψ j) (f j)) : ∀ᶠ j in c.UU, (fun q => Λ.χ Ψ j (Λ.emb f j q)) = Λ.χ Λ.ph j :=
  H.mono fun j H => funext fun q => congrArg (fun φ => (jH _).comp (π.TT φ _)) (H.2.1 _)
include R
theorem nearlyInvertible_of_total (X : Λ.LocalJetData e) (H : ∀ᶠ j in c.UU, π.Tot j (Ψ j) (f j)) (T : Λ.Tm m) {t : Mat π.o.O ((ι.mul Λ.o.ix).mul (c.β.mul Λ.a.ix)) ((ι.mul c.β).mul e.ix)}
    (h : ∀ᶠ j in c.UU, ∃ (x : Fin n → π.o.O j) (τ : PS n (π.o.O j) → PS n (π.o.O j)), (∀ F, constantCoeff (τ F) = constantCoeff F) ∧ ∀ y s, t j y s = if y.1.1 = s.1.1 then coeff (mon y.1.2)
      (τ (π.o.rs j (FrameSeries (m j) (Ψ j y.2.1) (sf (Λ.w j) y.2.2) s.1.2 fun u => s.2 (Sum.inr u))) * ∏ i, (.C (x i) + .X i) ^ (s.2 (Sum.inl i) : ℕ)) else 0) : π.w.S.AsymptoticMatrixCondition t := by
  have E : ∀ᶠ j in c.UU, ∃ ε : ((ι.mul c.β).mul e.ix).ι j ≃ (ι.ι j × c.β.ι j × ExponentBox₅ (Λ.a.e j)) × ExponentBox₅ (Λ.o.e j), ∀ s, (ε s).1.1 = s.1.1 ∧ (ε s).1.2.1 = s.1.2 ∧
      (∀ u, ((ε s).1.2.2 u : ℕ) = s.2 (Sum.inr u)) ∧ ∀ i, ((ε s).2 i : ℕ) = s.2 (Sum.inl i) := X.2.mono fun j ⟨a, b⟩ =>
    have b : ∀ i, Λ.o.e j i = e.e j (Sum.inl i) := fun i => (b i).trans (if_neg id)
    ⟨⟨fun s => ((s.1.1, s.1.2, fun u => (s.2 _).cast (a u).symm), fun i => (s.2 _).cast (b i).symm), fun s => ((s.1.1, s.1.2.1), fun v => match v with
      | .inl i => (s.2 i).cast (b i) | .inr u => (s.1.2.2 u).cast (a u)), fun s => Prod.ext rfl (funext fun v => by cases v <;> rfl), fun _ => rfl⟩,
      fun _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩⟩
  have L : Lil c.b (fun j => (c.C₀ * c.ν j ^ 2 : ℕ)) (π.r ·) := by
    refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ ((tendsto_const_div_atTop_nhds_zero_nat (c.C₀ * (4 * (3 * c.lam)) ^ 2 : ℝ)).comp c.τ_top)
    filter_upwards [R, c.N_two, c.τ_pos] with j a b d
    have := (π.o.fin j).2.1
    rw [Function.comp, div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [Pi.one_apply, one_mul] at a
    norm_cast at a ⊢
    calc _ ≤ c.C₀ * (4 * (3 * c.lam) * c.τ j) ^ 2 * c.τ j := by gcongr; exact b.2
      _ = c.C₀ * (4 * (3 * c.lam)) ^ 2 * c.τ j ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right d (by norm_num)).trans a)
  refine nearlyInvertible_of_rank_ge (.of_eq (E.mono fun j ⟨ε, _⟩ => by rw [card_congr ε]; simp only [card_prod]; ring)) ((T.add Λ.tm.2).add L).2 ?_
  filter_upwards [E, h, H, T.1, Λ.iw] with j ⟨ε, a⟩ ⟨x, τ, b, h⟩ H T i
  obtain ⟨I, d⟩ := H.inv i T
  refine π.w.rk_jet (.of fun q y => τ (π.o.rs j (FrameSeries (m j) (Ψ j q.1) (sf (Λ.w j) q.2) y.1 fun u => y.2 u))) x (I := I) ?_ ε fun y s => by simp only [h, a, of_apply]
  rw [Pi.add_apply, add_comm _ (c.C₀ * c.ν j ^ 2)]; exact (congrArg _ (Matrix.ext fun _ _ => b _)).trans d
theorem quasiInvertible_cyclicMatrix (X : Λ.LocalJetData e) (H : ∀ᶠ j in c.UU, π.Tot j (Ψ j) (f j)) (T : Λ.Tm m) : π.w.S.AsymptoticMatrixCondition (Λ.cM ι e m Ψ) := nearlyInvertible_of_total R X H T (by
  filter_upwards [H, T.1, X.le, Λ.iw] with j H T l i
  exact ⟨_, id, fun _ => rfl, fun y s => by rw [cM, (H.1 _).residueSeries_generator (i.sf _) l T, apply_ite (coeff _), map_zero]; rfl⟩)
theorem stepwiseImage_jets_of_generators (X : Λ.LocalJetData e') (H : ∀ᶠ j in c.UU, π.Tot j (Ψ j) (f j)) (T : Λ.Tm m) (L : IsLinked₂ u u') : Vw u (Λ.χ Ψ) (π.w.S.op (Λ.cM ι e' m Ψ) (π.w.D.red u')) := stepwiseImage_of_steps fun t =>
  let ⟨F, g⟩ := L.cg t; let ⟨x, _, a, _, b⟩ := L.gd t F g; have q := quasiInvertible_cyclicMatrix (ι := ι) R X H T
  ⟨((val_op q).trans ((LengthPreservingMonotoneMap.hv _ _).trans (L.val t))).ge, F, _, g, nearModuleBound_of_has_generators (H.mono fun _ H => H.1) T X.le (b.mono fun _ b => b.1),
    (cl_op q (cl_red a)).ge.trans (UltrafilterModuleSystem.cl_mono (.of_forall (cM_le x)))⟩
theorem ex_V (X : Λ.LocalJetData e') (T : Λ.Tm m) (L : IsLinked₂ u u') : ∃ z, Λ.V u z ∧ Im π.w (Λ.cM ι e' m Λ.ph) (π.w.D.red u') z := by
  obtain ⟨Ψ, f, H⟩ := ex_tot π
  obtain ⟨C, s⟩ := Λ.exists_card_index_le_const_mul
  obtain ⟨z, a, b⟩ := (stepwiseImage_jets_of_generators R X H T L).part (Λ.emb f) s
  refine ⟨z, a.congr (χ_emb H), fun t y h => Eq.trans ?_ (b t _ (cl_op (quasiInvertible_cyclicMatrix R X H T) h))⟩
  have : ∀ᶠ j in c.UU, (y j).map (Λ.cM ι e' m Λ.ph j) = ((y j).map (Λ.cM ι e' m Ψ j) : FiniteLengthSystem.Sub _ _).map (resM π.o (Λ.emb f) _ j) := H.mono fun j H => by
    rw [Sub.map_map]; congr 1; ext y s
    rw [← transpose_apply (_ * _), transpose_mul, transpose_transpose, mul_functionMatrix, cM, ph, ← H.2.1]; rfl
  exact (UltrafilterModuleSystem.cl_mono (this.mono fun _ => Eq.le)).antisymm (UltrafilterModuleSystem.cl_mono (this.mono fun _ => Eq.ge))
theorem V.im (h : Λ.V u z) (X : Λ.LocalJetData e') (T : Λ.Tm m) (L : IsLinked₂ u u') : Im π.w (Λ.cM ι e' m Λ.ph) (π.w.D.red u') z :=
  let ⟨_, a, b⟩ := ex_V R X T L; a.uniq L.nice h ▸ b
theorem src_le (X : Λ.LocalJetData e) : ∃ C : ℝ, ∀ᶠ j in c.UU, (card (((ι.mul c.β).mul e.ix).ι j) : ℝ) ≤ C * card ((Λ.I ι).ι j) :=
  let ⟨_, _, H⟩ := ex_tot π; let ⟨C, s⟩ := Λ.exists_card_index_le_const_mul
  ⟨2 * C, ((quasiInvertible_cyclicMatrix (ι := ι) R X H Λ.tm).sim.le.and (eventually_card_mul_le (κ := ι.mul Λ.o.ix) s)).mono fun _ a => by linarith [a.1.2, a.2]⟩
end Cx.Pt.Loc

end TranscendenceDegreeOne.E
