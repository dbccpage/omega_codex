import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.ArtinLFunctions

open NumberField Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Fields
open GeneralLinearForms.MainTheorems₃ GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top
open GeneralLinearForms.GoodFieldModel (GoodField IsRecAt LocalAt)
variable {K : Type} [Field K] [NumberField K] {R₀ : Family} {A : ArchFamily}

open MeasureTheory QuaternionForms QuaternionForms.Local.Fields GeneralLinearForms.EpsilonFactors₂ in
theorem integralAt (lo : LocalAt K R₀ A) [RankinSelbergDefinitions.AdeleTopologyProperties K] (R : Family) (i : IsRecAt K R) : IntegralConductor K R := fun Y γ h => by
  obtain ⟨ev, -, pr⟩ := lo.constants.2.2.1 Y γ h
  have eq := lo.constants.2.2.2 R i Y γ h
  have a0 : ∀ v, cond Y v = (cond Y v).toNat := fun v => by
    obtain ⟨p, t, ht⟩ := lo.places v
    exact (Int.toNat_of_nonneg (eq p t v ht).1).symm
  have fin := eventually_cofinite.1 (ev.mono fun v x => (by rw [x.1]; rfl : (cond Y v).toNat = 0))
  refine ⟨.ofSupportFinite _ fin, a0, fun p t v ht => ?_, fun μ N ε x => ?_⟩
  · have e : artin (inert t) (R t γ) (lr γ v) = (cond Y v).toNat := by rw [← (eq p t v ht).2]; exact_mod_cast a0 v
    have c := i.char p t Y γ h
    have s : 0 ≤ swanIntegral (inert t) (R t γ) := integral_nonneg (s_codim p _ _ _ ⟨isOpen_inertia.inter ((Uniq.isOpen_embeddingStabilizer t).preimage (.prodMk_left 1)), inf_le_left⟩
      (c.comp (((MonoidHom.inl _ _).comp (inert t).subtype).codRestrict _ fun τ => τ.2.2) ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))).1
    refine ⟨e, ?_⟩
    rw [artin, show R t γ 1 = Y.rank from c.map_one, Complex.natCast_re] at e
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.cast_le (α := ℝ).1 (by push_cast; linarith) : Y.rank ≤ (cond Y v).toNat + (lr γ v).card)
    have := congrArg (Nat.cast (R := ℝ)) hk
    push_cast at this
    exact ⟨k, by linarith, hk⟩
  · obtain ⟨-, -, e, -⟩ := pr μ N ε x
    rw [e, finprod_eq_prod_of_mulSupport_subset (s := fin.toFinset) _ fun v hv => 
      fin.mem_toFinset.2 fun z => hv (by rw [a0 v, z]; simp)]
    push_cast
    rw [Finsupp.prod, Nat.cast_natAbs, Int.cast_abs]
    exact congrArg _ (Finset.prod_congr rfl fun v _ => by rw [a0 v, zpow_natCast]; rfl)

theorem isMotivicAt (an : GlobalAt K) (lo : LocalAt K R₀ A) {j} {a : Sys K} : IsOfWeight j a → IsMotivicAt j a := by
  rintro ⟨Y, u, s, i⟩
  choose L i using i
  obtain ⟨wa, e⟩ := an.systems.sat Y a ⟨u, s⟩
  obtain ⟨T, w⟩ := an.riemann.2.1 a L wa ⟨Y, s, fun τ => (i τ).1⟩
  obtain ⟨r₀, uq, sph, -⟩ := lo.parameters
  obtain ⟨Y', h', k⟩ := sph a wa
  refine ⟨Y, L, T, ⟨u, s⟩, i, s.mono fun v => e v _, w, fun R h => ⟨fun p t => ⟨h.char p t Y a ⟨u, s⟩, fun v => h.factor p t v a wa⟩,
    h'.2.mono fun v m p t o g x n d => (uq R₀ R r₀ h p t a wa g x).trans ((k p t v o _).1 m g x n d), ?_⟩⟩
  obtain ⟨b, b0, b1, μ, ε, q, m⟩ := lo.conductor R h a Y ⟨u, s⟩
  exact ⟨b, b0, fun p t v o => (b1 p t v o).2, μ, ε, m _ T w, q⟩

theorem weakTransfers (lo : LocalAt K R₀ A) (E : Type) [Field E] [NumberField E] [Algebra K E] (g : GoodField E) : WeakInduction K E ∧ WeakBaseChange K E := by
  refine ⟨fun f S b p => (Descent.was K).toI _ (lo.induction E b (IsUnimodularCuspidalOff.wa (S := S) ⟨⟨f, p⟩, fun v hv => Descent.unr E f v _ (p v hv)⟩) (.inl g)).1, fun f hf => ?_⟩
  obtain ⟨S, c, p, cc⟩ := (Descent.was K).eig (Descent.fl K) f hf
  obtain ⟨Y, hY⟩ := (Descent.was E).toI _ (lo.baseChange E g c cc.wa).1
  obtain ⟨S', hS⟩ := (numberFieldPlaces_aux_holds K E).1 S
  refine ⟨Y, ?_⟩
  filter_upwards [hY, S'.eventually_cofinite_notMem] with w h1 h2 a ha
  rw [satake_uniqueness K f _ _ _ ha (p _ fun x => h2 ((hS w).2 x))]
  exact h1

theorem s_added : St_added := fun _ _ K _ _ t m lo =>
  have cl := t.covers.2.2.2.claims fun L _ _ Θ hE α r => lo.equation α ((t.covers.2.1 L Θ hE α).1 r)
  { transfers := fun E _ _ _ g =>
      have w := weakTransfers lo E g
      have c := s_ExactTransfers_St_c16 K E w.1
      ⟨w, c.1, c.2 t.products.1 t.products.2 w.2⟩
    claims := cl
    artin := ⟨polesArtinAt t.systems lo.artin.1 m.poles cl, rootsArtinAt t.systems lo.artin.1⟩
    conductors := integralAt lo
    motivic := fun d c S s α x j l => isMotivicAt t lo (m.automorphic.2 d c S s α x j l) }

end GeneralLinearForms.Fields
