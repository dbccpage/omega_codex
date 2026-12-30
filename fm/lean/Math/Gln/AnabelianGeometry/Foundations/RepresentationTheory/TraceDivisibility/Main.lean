import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.TraceQuotient
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters
open KOfA KOfC KOfE

theorem kOf_holds : KOf := by
  intro descentField1 hdiv h1 h2 h3 h4 p _ G _ _ _ _ _ dg Φ N r d ρ Z a De A E hdg hΦ hx hE hρE hρc ⟨φ, hφ⟩ hDe hsup hid
  let H : Set G := {g | (∀ i, ρ i g = 1) ∧ ∀ n, dg n g = 1}
  have hH : ∀ g ∈ H, HasProfiniteDegree dg g 0 := fun g hg m => by simp [hg.2 m]
  have hx' : ∀ x ∈ Φ, HasProfiniteDegree dg x.1 x.2 := fun x h => (hx x h).2.1
  have hD : Dense {g | ∃ n, HasProfiniteDegree dg g n} := hΦ.mono (by rintro _ ⟨x, h, rfl⟩; exact ⟨_, hx' x h⟩)
  have hO := fun n => (hdg n).2
  obtain ⟨χ, hχ⟩ := chi (p := p) dg hO hD fun u hu ε he => by
    simpa using (h1 p {u} (by simpa using hu)).1 ε he
  have hρ : ∀ i, MatrixRepresentation₂.HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p H) ⟨d i, ρ i⟩ := fun i u v =>
    ⟨hρc i u v, ⟨E, hE, fun g => hρE i g u v⟩, fun g hg => by simp only [hg.1 i, map_one]⟩
  choose ι _ σ σ1 σ2 using fun i => ss _ _ (hρ i)
  obtain ⟨N', τ, c, u, z, n, hn, hz, τ1, τ2, hu⟩ := pres descentField1 hO hD (fun n => (hdg n).1) hχ hH
    (fun t : Σ i, ι i => σ t.1 t.2) fun t => σ1 _ _
  let y : De.coeff.support → (PadicAlgCl p)ˣ := fun k => k.1
  let b : De.coeff.support → Z := fun k => (De.coeff k : ℤ)
  have : Nonempty De.coeff.support := (Finsupp.support_nonempty_iff.mpr (by simpa using hDe)).to_subtype
  have hb : ∀ k, IsUnit (b k) := fun k => (hsup k k.2).2.1.map (Int.castRingHom Z)
  have hy : ∀ k k', IsOfFinOrder (y k / y k') → k = k' := fun k k' h => Subtype.ext ((hsup k k.2).2.2 k' k'.2 h)
  have ny : ∀ k, ‖(y k).1‖ = 1 := fun k => (hsup k k.2).1
  have nu := fun i => (hu i).1
  have id1 : ∀ x ∈ Φ, ∀ j, 1 ≤ j → (∑ k, (b k).1 * χ (y k) (x.1 ^ j)) * ((A x).map (· ^ j)).sum =
      ∑ t, (a t.1).1 * (χ (u t) (x.1 ^ j) * (τ (c t)).tr (x.1 ^ j)) := fun x h j hj => by
    obtain ⟨e1, e2⟩ := (hx x h).2.2 j hj
    have := (hid _ e1).2.2
    rw [e2, Finsupp.sum, ← Finset.sum_coe_sort] at this
    simp only [← (hu _).2, Fintype.sum_sigma, ← Finset.mul_sum, ← σ2, hχ.deg _ (ny _) _ _ (hx' _ e1)]
    exact this
  obtain ⟨dd, hdd⟩ := point h1 h3 hχ y (fun k => (b k).1) u (fun t => (a t.1).1) ny nu (fun t => τ (c t)) z n hn hz
    (fun t => ⟨(τ1 _).1, (τ1 _).2.2⟩)
    (lim (fun g => ∑ k, (b k).1 * (χ (y k) g).1) (fun g => ∑ t, (a t.1).1 * ((χ (u t) g).1 * (τ (c t)).tr g))
      (continuous_finsetSum _ fun k _ => continuous_const.mul (hχ.mem _ (ny k)).1)
      (continuous_finsetSum _ fun t _ => continuous_const.mul ((hχ.mem _ (nu t)).1.mul (MatrixRepresentation₂.tr_mem (τ1 _).1).1))
      E hE r hΦ (by rintro _ ⟨x, h, rfl⟩; exact ⟨A x, (hid x h).1, (hid x h).2.1, id1 x h⟩))
  obtain ⟨M, ω, e, ω1, ω2⟩ := quo hdiv h2 hχ hH Z y b hb hy u (fun t => a t.1) ny nu τ c (fun q => ⟨(τ1 q).1, (τ1 q).2.1⟩) τ2
    dd (hdg dd).1 hdd
  obtain ⟨U, U1, U2⟩ := Has.sum ω ω1 fun l => (φ (e l)).toNat
  obtain ⟨V, V1, V2⟩ := Has.sum ω ω1 fun l => (-φ (e l)).toNat
  obtain ⟨E', f1, f2⟩ := common (ι := (Fin U.1 × Fin U.1) ⊕ (Fin V.1 × Fin V.1)) (H := H)
    (Sum.elim (fun i g => (U.2 g).val i.1 i.2) fun i g => (V.2 g).val i.1 i.2) (by rintro (i | i); exacts [U1 _ _, V1 _ _])
  have one : ∀ W : MatrixRepresentation₂ (PadicAlgCl p) G, W.HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p H) → ∀ g ∈ H, W.2 g = 1 := fun W hW g hg =>
    (Units.ext (Matrix.ext fun s t => (hW s t).2.2 g hg)).trans (map_one W.2)
  refine ⟨U.1, V.1, U.2, V.2, E', f1, fun s t => ⟨(U1 s t).1, f2 (.inl (s, t))⟩, fun s t => ⟨(V1 s t).1, f2 (.inr (s, t))⟩,
    fun g g1 g2 => ⟨one U U1 g ⟨g1, g2⟩, one V V1 g ⟨g1, g2⟩⟩, fun x h => ?_⟩
  change A x + V.charpolyRoots₂ x.1 = U.charpolyRoots₂ x.1
  rw [U2, V2]
  obtain ⟨d0, d1⟩ := KOfF.psi y (fun k => (b k).1) (fun k => (hb k).map Z.subtype) hy x.2 (hx x h).1 _ rfl
  refine h4 _ Z φ _ M e (fun l => (ω l).charpolyRoots₂ x.1) (A x) hφ d0 (fun s hs => (d1 s hs).2)
    (fun h0 => by simpa using ((hid x h).2.1 0 h0).2) (fun l => (ω l).zero_not _) fun j hj => ?_
  have e0 := (hx' x h).pow dg j
  have e1 := id1 x h j hj
  have e2 := KOfF.finsupp_sum_single_mul Finset.univ (fun k => y k ^ x.2) (fun k => (b k).1) (RingHom.id _) fun s => s.1 ^ j
  simp only [RingHom.id_apply, Units.val_pow_eq_pow_val, ← pow_mul] at e2
  simp only [hχ.deg _ (ny _) _ _ e0, hχ.deg _ (nu _) _ _ e0, Units.val_pow_eq_pow_val, ← mul_assoc] at e1
  rw [ω2 _ _ e0] at e1
  simp only [MatrixRepresentation₂.tr_pow] at e1
  rw [ev, e2, mul_sub, e1, sub_self]
end PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters
